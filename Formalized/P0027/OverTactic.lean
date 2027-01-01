module

public meta import Formalized.Common.DefinableTactic
public import Formalized.P0027.Submodel

/-!
# P0027: a tactic for definability over a submodel

The tactic `show_over` proves goals of the form `PredOver K fun v ↦ P v` and
`FunOver K fun v ↦ f v` (`Formalized.P0027.Submodel`). It works like `show_definable` in
`Formalized.Common.DefinableTactic`: it follows the form of `P v` or `f v` and applies for every
symbol the lemma with the attribute `definable_rule`. Moreover, everything that does not depend on
the variables `v` is a parameter. A parameter must belong to `K`. This is shown with the hypotheses
of the context, and it is clear if `K = ⊤`. As for `show_definable`, one can give further lemmas and
definitions in brackets.

The file also contains the lemmas for the symbols of arithmetic, and the first applications:

* `P0027.FunOver.exists_code`, `P0027.FunOver.exists_code₂`: a function that is definable over `K`
  has a code in `K` on every interval that is bounded by an element of `K`.
* `P0027.PredOver.exists_code`: a bounded set that is definable over `K` has a code in `K`.
-/

public meta section

namespace Formalized.OverTactic

open Lean Meta Elab Tactic Formalized.DefinableTactic

/-- If the body of `fun v ↦ …` does not depend on `v`, then this is the body. -/
def constBody? (e : Expr) : MetaM (Option Expr) := do
  match ← Core.betaReduce (← etaExpand (← instantiateMVars e)) with
  | .lam _ _ b _ => return if b.hasLooseBVar 0 then none else some (b.lowerLooseBVars 1 1)
  | _ => return none

/-- Tries to prove that a parameter belongs to the submodel. -/
def proveMem (rules : List Rule) (g : MVarId) : MetaM Bool := g.withContext do
  if (← observing? g.assumption).isSome then return true
  if let some [] ← observing? (g.applyConst ``P0027.Submodel.mem_top) then return true
  for r in rules do
    if r.key.1 == ``Membership.mem then
      if let some gs ← observing? (g.apply r.proof) then
        if ← gs.allM fun g ↦ return (← observing? g.assumption).isSome then return true
  return false

/-- Goals that say that a parameter is definable. -/
def solveConst (rules : List Rule) (g : MVarId) (t : Expr) : MetaM Bool := do
  let .const c _ := t.getAppFn | return false
  if t.getAppNumArgs == 0 then return false
  if (← constBody? t.appArg!).isNone then return false
  let lemmas : List Name :=
    if c == ``P0027.PredOver then [``P0027.PredOver.const]
    else if c == ``P0027.FunOver then [``P0027.FunOver.const]
    else [`P0027.RatOver.const]
  for l in lemmas do
    if (← getEnv).contains l then
      if let some true ← observing? do
          let gs ← g.applyConst l
          unless ← gs.allM (proveMem rules) do failure
          return true then return true
  return false

/-- Uses a hypothesis about the same local function. -/
def assumeKey (g : MVarId) (key : Name × Head) : MetaM Bool := g.withContext do
  let t ← g.getType
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if (← goalKey (← instantiateMVars d.type)) == some key then
        if ← withReducible (isDefEq t d.type) then
          g.assign d.toExpr
          return true
  return false

/-- Applies the lemma for the outermost symbol, and goes on with the parts. -/
partial def solveOver (rules : List Rule) (defs : List Name) (g : MVarId) : MetaM (List MVarId) :=
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    if t.isMData then return ← solveOver rules defs (← g.replaceTargetDefEq t.consumeMData)
    if t.isForall then
      let vector ← forallTelescope t fun _ t ↦ do
        return match ← goalKey t with
          | some (_, .const c) => c == ``Matrix.vecCons || c == ``Matrix.vecEmpty
          | _ => false
      if vector then applyRules g (← forallTelescope t fun _ t ↦ goalKey t)
      else solveOver rules defs (← g.intro1P).2
    else if t.isAppOf ``Membership.mem then
      return if ← proveMem rules g then [] else [g]
    else if ← solveConst rules g t then return []
    else
      let key ← goalKey t
      if let some (c, .hyp x) := key then
        if ← assumeKey g (c, .hyp x) then return []
      applyRules g key
where
  applyRules (g : MVarId) (key : Option (Name × Head)) : MetaM (List MVarId) := do
    let some key := key | return [g]
    if let .const c := key.2 then
      if defs.contains c then
        if let some g ← unfoldHead g then return ← solveOver rules defs g
    for r in rules do
      if r.key == key then
        if let some gs ← observing? do
            let e ← if r.proof.isConst then mkConstWithFreshMVarLevels r.proof.constName!
              else pure r.proof
            g.apply e { newGoals := .nonDependentOnly, synthAssignedInstances := false } then
          return (← gs.mapM (solveOver rules defs)).flatten
    match key.2 with
    | .hyp x =>
      -- a local function with one, two or three arguments, and a hypothesis that it is definable
      for l in [key.1.str "app₁'", key.1.str "app₂'", key.1.str "app₃'"] do
        if (← getEnv).contains l then
          if let some gs ← observing? do
              match ← g.applyConst l with
              | [] => failure
              | h :: gs => if ← assumeKey h key then return gs else failure then
            return (← gs.mapM (solveOver rules defs)).flatten
      -- a local definition is replaced by its value
      if ← x.isLetVar then
        let t ← Core.betaReduce (← zetaDeltaFVars (← instantiateMVars (← g.getType)) #[x])
        return ← solveOver rules defs (← g.change t)
    | .const c =>
      if ← isReducible c then
        if let some g ← unfoldHead g then return ← solveOver rules defs g
    | _ => pure ()
    return [g]

/-- `show_over` shows that a property or a function is definable over a submodel. Parameters have to
belong to the submodel. In brackets one can give further lemmas and hypotheses, and definitions that
have to be unfolded: `show_over [h₁, h₂, d]`. The parts that cannot be treated are left as
goals. -/
syntax (name := showOver) "show_over" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| show_over $[[$ts,*]]?) => withMainContext do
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
    replaceMainGoal (← solveOver rules defs (← g.change t))

end Formalized.OverTactic

end

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0027

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K : Submodel V} {k l : ℕ}

/-! ### The functions of arithmetic -/

@[definable_rule]
protected theorem FunOver.natCast (n : ℕ) : FunOver K fun _ : Fin k → V ↦ (n : V) :=
  .const (K.natCast_mem n)

@[definable_rule]
protected theorem FunOver.zero : FunOver K fun _ : Fin k → V ↦ (0 : V) := .const K.zero_mem

@[definable_rule]
protected theorem FunOver.one : FunOver K fun _ : Fin k → V ↦ (1 : V) := .const K.one_mem

@[definable_rule]
protected theorem FunOver.ofNat (n : ℕ) [n.AtLeastTwo] :
    FunOver K fun _ : Fin k → V ↦ (ofNat(n) : V) := .of_defFun (.ofNat n)

variable {f g : (Fin k → V) → V} (hf : FunOver K f) (hg : FunOver K g)

include hf

@[definable_rule]
protected theorem FunOver.pi₁ : FunOver K fun v ↦ π₁ (f v) :=
  .app₁ (f := fun x ↦ π₁ x) (by show_definable) hf

@[definable_rule]
protected theorem FunOver.pi₂ : FunOver K fun v ↦ π₂ (f v) :=
  .app₁ (f := fun x ↦ π₂ x) (by show_definable) hf

@[definable_rule]
protected theorem FunOver.exp : FunOver K fun v ↦ Exp.exp (f v) :=
  .app₁ (f := fun x ↦ Exp.exp x) (by show_definable) hf

@[definable_rule]
protected theorem FunOver.lh : FunOver K fun v ↦ lh (f v) :=
  .app₁ (f := fun x ↦ Arithmetic.lh x) (by show_definable) hf

@[definable_rule]
protected theorem PredOver.seq : PredOver K fun v ↦ Seq (f v) :=
  .app₁ (P := fun x ↦ Seq x) (by show_definable) hf

include hg

@[definable_rule]
protected theorem PredOver.eq : PredOver K fun v ↦ f v = g v :=
  .app₂ (P := fun x y ↦ x = y) (by show_definable) hf hg

@[definable_rule]
protected theorem PredOver.ne : PredOver K fun v ↦ f v ≠ g v := (PredOver.eq hf hg).not

@[definable_rule]
protected theorem PredOver.lt : PredOver K fun v ↦ f v < g v :=
  .app₂ (P := fun x y ↦ x < y) (by show_definable) hf hg

@[definable_rule]
protected theorem PredOver.le : PredOver K fun v ↦ f v ≤ g v :=
  .app₂ (P := fun x y ↦ x ≤ y) (by show_definable) hf hg

@[definable_rule]
protected theorem PredOver.mem : PredOver K fun v ↦ f v ∈ g v :=
  .app₂ (P := fun x y ↦ x ∈ y) (by show_definable) hf hg

@[definable_rule]
protected theorem FunOver.add : FunOver K fun v ↦ f v + g v :=
  .app₂ (f := fun x y ↦ x + y) (by show_definable) hf hg

@[definable_rule]
protected theorem FunOver.mul : FunOver K fun v ↦ f v * g v :=
  .app₂ (f := fun x y ↦ x * y) (by show_definable) hf hg

@[definable_rule]
protected theorem FunOver.sub : FunOver K fun v ↦ f v - g v :=
  .app₂ (f := fun x y ↦ x - y) ⟨“y a b. !subDef y a b”, fun y v ↦ by simp⟩ hf hg

@[definable_rule]
protected theorem FunOver.div : FunOver K fun v ↦ f v / g v :=
  .app₂ (f := fun x y ↦ x / y) ⟨“y a b. !divDef y a b”, fun y v ↦ by simp⟩ hf hg

@[definable_rule]
protected theorem FunOver.mod : FunOver K fun v ↦ f v % g v :=
  .app₂ (f := fun x y ↦ x % y) ⟨“y a b. !remDef y a b”, fun y v ↦ by simp⟩ hf hg

@[definable_rule]
protected theorem FunOver.pair : FunOver K fun v ↦ ⟪f v, g v⟫ :=
  .app₂ (f := fun x y ↦ ⟪x, y⟫) (by show_definable) hf hg

@[definable_rule]
protected theorem FunOver.znth : FunOver K fun v ↦ znth (f v) (g v) :=
  .app₂ (f := fun x y ↦ Arithmetic.znth x y) (by show_definable) hf hg

@[definable_rule]
protected theorem FunOver.seqCons : FunOver K fun v ↦ f v ⁀' g v :=
  .app₂ (f := fun x y ↦ x ⁀' y) (by show_definable) hf hg

@[definable_rule]
protected theorem FunOver.ite {P : (Fin k → V) → Prop} [∀ v, Decidable (P v)]
    (hP : PredOver K P) : FunOver K fun v ↦ if P v then f v else g v := by
  refine PredOver.toFun (.congr (P := fun w : Fin (k + 1) → V ↦
    (P (w ∘ Fin.succ) ∧ w 0 = f (w ∘ Fin.succ)) ∨ (¬P (w ∘ Fin.succ) ∧ w 0 = g (w ∘ Fin.succ)))
      ?_ fun w ↦ ?_)
  · have h : PredOver K fun w : Fin (k + 1) → V ↦ P (w ∘ Fin.succ) :=
      hP.comp (F := fun w : Fin (k + 1) → V ↦ w ∘ Fin.succ) fun j ↦ .proj j.succ
    exact (h.and hf.toPred).or (h.not.and hg.toPred)
  · by_cases h : P (w ∘ Fin.succ) <;> simp [h]

omit hf hg

@[definable_rule]
protected theorem FunOver.min (hf : FunOver K f) (hg : FunOver K g) :
    FunOver K fun v ↦ min (f v) (g v) :=
  (FunOver.ite hf hg (PredOver.le hf hg)).congr fun _ ↦ (_root_.min_def _ _).symm

@[definable_rule]
protected theorem FunOver.max (hf : FunOver K f) (hg : FunOver K g) :
    FunOver K fun v ↦ max (f v) (g v) :=
  (FunOver.ite hg hf (PredOver.le hf hg)).congr fun _ ↦ (_root_.max_def _ _).symm

/-! Relations and functions with one, two or three arguments, after substitution. The tactic uses
these lemmas for local hypotheses. -/

theorem PredOver.app₁' {P : V → Prop} (h : PredOver K fun v : Fin 1 → V ↦ P (v 0))
    (hf : FunOver K f) : PredOver K fun v ↦ P (f v) :=
  h.comp (F := fun v ↦ ![f v]) (.vecCons hf .vecEmpty)

theorem PredOver.app₂' {P : V → V → Prop} (h : PredOver K fun v : Fin 2 → V ↦ P (v 0) (v 1))
    (hf : FunOver K f) (hg : FunOver K g) : PredOver K fun v ↦ P (f v) (g v) :=
  h.comp (F := fun v ↦ ![f v, g v]) (.vecCons hf (.vecCons hg .vecEmpty))

theorem PredOver.app₃' {P : V → V → V → Prop}
    (h : PredOver K fun v : Fin 3 → V ↦ P (v 0) (v 1) (v 2)) {f₃ : (Fin k → V) → V}
    (hf : FunOver K f) (hg : FunOver K g) (hf₃ : FunOver K f₃) :
    PredOver K fun v ↦ P (f v) (g v) (f₃ v) :=
  h.comp (F := fun v ↦ ![f v, g v, f₃ v]) (.vecCons hf (.vecCons hg (.vecCons hf₃ .vecEmpty)))

theorem FunOver.app₁' {F : V → V} (h : FunOver K fun v : Fin 1 → V ↦ F (v 0))
    (hf : FunOver K f) : FunOver K fun v ↦ F (f v) :=
  h.comp (F := fun v ↦ ![f v]) (.vecCons hf .vecEmpty)

theorem FunOver.app₂' {F : V → V → V} (h : FunOver K fun v : Fin 2 → V ↦ F (v 0) (v 1))
    (hf : FunOver K f) (hg : FunOver K g) : FunOver K fun v ↦ F (f v) (g v) :=
  h.comp (F := fun v ↦ ![f v, g v]) (.vecCons hf (.vecCons hg .vecEmpty))

theorem FunOver.app₃' {F : V → V → V → V}
    (h : FunOver K fun v : Fin 3 → V ↦ F (v 0) (v 1) (v 2)) {f₃ : (Fin k → V) → V}
    (hf : FunOver K f) (hg : FunOver K g) (hf₃ : FunOver K f₃) :
    FunOver K fun v ↦ F (f v) (g v) (f₃ v) :=
  h.comp (F := fun v ↦ ![f v, g v, f₃ v]) (.vecCons hf (.vecCons hg (.vecCons hf₃ .vecEmpty)))

/-! ### Codes -/

/-- A function that is definable over `K` has a code in `K` on every interval that is bounded by an
element of `K`. -/
theorem FunOver.exists_code {f : V → V} (hf : FunOver K fun v : Fin 1 → V ↦ f (v 0)) {n : V}
    (hn : n ∈ K) : ∃ s ∈ K, ∀ x < n, znth s x = f x := by
  refine PredOver.exists_mem (P := fun s ↦ ∀ x < n, znth s x = f x) (by show_over) ?_
  obtain ⟨p, -, g, hg, hfg⟩ := hf
  obtain ⟨s, -, -, h⟩ := (hg.comp (F := fun w : Fin 2 → V ↦ w 1 :> w 0 :> ![]) fun j ↦ by
    cases j using Fin.cases with
    | zero => exact .proj 1
    | succ j =>
      cases j using Fin.cases with
      | zero => exact .proj 0
      | succ j => exact j.elim0).exists_code (p := ![p]) n
  exact ⟨s, fun x hx ↦ (h x hx).trans (hfg ![x]).symm⟩

/-- A bounded set that is definable over `K` has a code in `K`. -/
theorem PredOver.exists_code {P : V → Prop} (hP : PredOver K fun v : Fin 1 → V ↦ P (v 0)) {b : V}
    (hb : b ∈ K) : ∃ s ∈ K, ∀ x, x ∈ s ↔ x < b ∧ P x := by
  refine PredOver.exists_mem (P := fun s ↦ ∀ x, x ∈ s ↔ x < b ∧ P x) (by show_over) ?_
  obtain ⟨p, -, Q, hQ, hPQ⟩ := hP
  obtain ⟨s, h⟩ := (hQ.comp (F := fun w : Fin 2 → V ↦ w 1 :> w 0 :> ![]) fun j ↦ by
    cases j using Fin.cases with
    | zero => exact .proj 1
    | succ j =>
      cases j using Fin.cases with
      | zero => exact .proj 0
      | succ j => exact j.elim0).exists_code (p := ![p]) b
  exact ⟨s, fun x ↦ (h x).trans (and_congr_right fun _ ↦ (hPQ ![x]).symm)⟩

/-- A function of two arguments that is definable over `K` has a code in `K` on every product of two
intervals that are bounded by elements of `K`. -/
theorem FunOver.exists_code₂ {f : V → V → V} (hf : FunOver K fun v : Fin 2 → V ↦ f (v 0) (v 1))
    {m n : V} (hm : m ∈ K) (hn : n ∈ K) :
    ∃ σ ∈ K, ∀ i < m, ∀ x < n, znth (znth σ i) x = f i x := by
  refine PredOver.exists_mem (P := fun σ ↦ ∀ i < m, ∀ x < n, znth (znth σ i) x = f i x)
    (by show_over) ?_
  have hf' := hf.mono (le_top (a := K))
  obtain ⟨s, hs, h⟩ := PredOver.exists_least (K := ⊤) (k := 1)
    (P := fun s v ↦ ∀ x < n, znth s x = f (v 0) x) (by show_over)
  obtain ⟨σ, -, hσ⟩ := FunOver.exists_code (K := ⊤) (f := fun i ↦ s ![i]) (n := m)
    (hs.comp (F := fun v : Fin 1 → V ↦ ![v 0]) (.vecCons (.proj 0) .vecEmpty)) (by simp)
  refine ⟨σ, fun i hi x hx ↦ ?_⟩
  rw [hσ i hi]
  obtain ⟨t, -, ht⟩ := FunOver.exists_code (K := ⊤) (f := f i) (n := n) (by show_over) (by simp)
  exact (h ![i] ⟨t, ht⟩).1 x hx

end P0027
