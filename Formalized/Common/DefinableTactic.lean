module

public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.LabelAttribute
public meta import Lean.Meta.Tactic.Apply
public import Mathlib.Data.Fin.VecNotation

/-!
# A tactic that shows that a property is definable

A property such as `∀ x, x < a → ∃ y, f x = ⟪y, b⟫` is definable, because it is built from definable
functions and relations with connectives and quantifiers. The tactic `show_definable` finds such a
proof: it looks at the outermost symbol of the property, applies the lemma for this symbol, and
goes on with the parts.

It works for goals `C fun v ↦ …` and `C fun K v ↦ …`, where `C` is any notion of definability and
`v` is the tuple of the variables. The lemmas are the ones with the attribute `definable_rule`. The
conclusion of such a lemma has the form `C fun v ↦ s (f₁ v) … (fₖ v)` for a symbol `s`. Further
lemmas, also hypotheses of the context, can be given in brackets: `show_definable [h₁, h₂.app]`.
Definitions in the brackets are unfolded. What the tactic cannot prove is left as a goal.

The files `Formalized.Common.PeanoDefinable`, `Formalized.Common.RecursiveFormulas` and
`Formalized.Common.MarkedModels` contain three notions of definability with their lemmas.
-/

public meta section

/-- The lemma says how the definability of a property follows from the definability of its parts.
The tactic `show_definable` uses it for all properties with the same outermost symbol. -/
register_label_attr definable_rule

namespace Formalized.DefinableTactic

open Lean Meta Elab Tactic

/-- The outermost symbol of a property or of a function. -/
inductive Head
  /-- A constant. -/
  | const (n : Name)
  /-- A hypothesis or a local definition. -/
  | hyp (x : FVarId)
  /-- An entry of the tuple of variables. -/
  | var
  | all
  | allFin
  | exFin
  | imp
  | other
  deriving BEq, Repr

/-- Is this the type `Fin n` for some `n`? -/
def isFin (t : Expr) : MetaM Bool := return (← whnfR t).isAppOf ``Fin

/-- The outermost symbol of the body of `fun v ↦ …` or `fun K v ↦ …`. The list contains the
variables that are bound by `fun`. -/
partial def head (e : Expr) (bound : List FVarId := []) : MetaM Head := do
  match (← instantiateMVars e).headBeta with
  | .mdata _ e => head e bound
  | .lam n t b bi => withLocalDecl n bi t fun x ↦ head (b.instantiate1 x) (x.fvarId! :: bound)
  | .forallE n t b bi =>
    if ← isFin t then return .allFin
    if ← isProp t then
      if ← withLocalDecl n bi t fun x ↦ isProp (b.instantiate1 x) then
        return if b.hasLooseBVars then .all else .imp
    return .all
  | e =>
    match e.getAppFn with
    | .const c _ =>
      if c == ``Exists then
        return if ← isFin e.appFn!.appArg! then .exFin else .const c
      -- `(v ∘ Fin.succ) i` is an entry of the tuple `v`
      if c == ``Function.comp then return .var
      return .const c
    | .fvar x => return if bound.contains x then .var else .hyp x
    | _ => return .other

/-- The notion `C` and the outermost symbol in `C fun v ↦ …`. -/
def goalKey (t : Expr) : MetaM (Option (Name × Head)) := do
  let t ← whnfR (← instantiateMVars t)
  let .const c _ := t.getAppFn | return none
  if t.getAppNumArgs == 0 then return none
  return some (c, ← head (← etaExpand t.appArg!))

/-- A lemma with the notion and the symbol for which it is used. -/
structure Rule where
  key : Name × Head
  proof : Expr

/-- Reads off for which symbol a lemma is used. -/
def mkRule (proof : Expr) : MetaM (Option Rule) := withNewMCtxDepth do
  let (_, _, t) ← forallMetaTelescope (← inferType proof)
  return (← goalKey t).map (⟨·, proof⟩)

/-- Replaces the outermost symbol of the property in the goal `C fun v ↦ …` by its definition. -/
def unfoldHead (g : MVarId) : MetaM (Option MVarId) := do
  let t ← instantiateMVars (← g.getType)
  let some e ← lambdaTelescope t.appArg! fun xs b ↦ do
      let some b ← unfoldDefinition? b | return none
      return some (← mkLambdaFVars xs (← Core.betaReduce b)) | return none
  return some (← g.change (.app t.appFn! e))

/-- Applies the lemma for the outermost symbol, and goes on with the parts. The definitions in the
list `defs` are unfolded, and also abbreviations without a lemma. -/
partial def solve (rules : List Rule) (defs : List Name) (g : MVarId) : MetaM (List MVarId) :=
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    if t.isForall then
      -- the entries of a tuple `![a, b, …]`, one after the other
      let vector ← forallTelescope t fun _ t ↦ do
        return match ← goalKey t with
          | some (_, .const c) => c == ``Matrix.vecCons || c == ``Matrix.vecEmpty
          | _ => false
      if vector then applyRules g (← forallTelescope t fun _ t ↦ goalKey t)
      else solve rules defs (← g.intro1P).2
    else applyRules g (← goalKey t)
where
  applyRules (g : MVarId) (key : Option (Name × Head)) : MetaM (List MVarId) := do
    let some key := key | return [g]
    if let .const c := key.2 then
      if defs.contains c then
        if let some g ← unfoldHead g then return ← solve rules defs g
    for r in rules do
      if r.key == key then
        if let some gs ← observing? do
            let e ← if r.proof.isConst then mkConstWithFreshMVarLevels r.proof.constName!
              else pure r.proof
            g.apply e { newGoals := .nonDependentOnly } then
          return (← gs.mapM (solve rules defs)).flatten
    match key.2 with
    | .hyp x =>
      -- a local definition is replaced by its value
      if ← x.isLetVar then
        let t ← Core.betaReduce (← zetaDeltaFVars (← instantiateMVars (← g.getType)) #[x])
        return ← solve rules defs (← g.change t)
    | .const c =>
      if ← isReducible c then
        if let some g ← unfoldHead g then return ← solve rules defs g
    | _ => pure ()
    return [g]

/-- `show_definable` shows that a property or a function is definable. It follows the form of the
property and uses for each symbol a lemma with the attribute `definable_rule`. In brackets one can
give further lemmas and hypotheses, and definitions that have to be unfolded:
`show_definable [h₁, h₂, d]`. The parts that cannot be treated are left as goals. -/
syntax (name := showDefinable) "show_definable" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| show_definable $[[$ts,*]]?) => withMainContext do
    let ts : List Term := match ts with
      | some ts => ts.getElems.toList
      | none => []
    let mut defs : List Name := []
    let mut extra : List Expr := []
    for t in ts do
      let c? ← if t.raw.isIdent then observing? (elabTerm (← `(@$(⟨t.raw⟩))) none) else pure none
      match c? with
      | some (.const n _) =>
        if (← getConstInfo n).isDefinition then defs := n :: defs
        else extra := (← mkConstWithFreshMVarLevels n) :: extra
      | _ => extra := (← abstractMVars (← elabTerm t none true)).expr :: extra
    let named ← (← labelled `definable_rule).toList.mapM fun n ↦ mkConstWithFreshMVarLevels n
    let rules ← (extra ++ named).filterMapM fun e ↦ mkRule e
    let g ← getMainGoal
    let t ← Core.betaReduce (← instantiateMVars (← g.getType))
    replaceMainGoal (← solve rules defs (← g.change t))

end Formalized.DefinableTactic
