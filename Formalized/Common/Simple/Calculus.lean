module

public import Formalized.Common.Simple.Basic
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Mathlib.Util.AtomM

/-!
# A tactic for the calculus of nonforking

In a simple theory nonforking independence is symmetric, monotone and transitive, and it satisfies
base monotonicity. The tactic `indep` proves goals `L.ForkIndep C A B` that follow from hypotheses
of this form with these rules. All sets are regarded as unions of atoms. Inclusions `X ⊆ Y` between
such unions can be used, too.

* `indep` uses all hypotheses `L.ForkIndep C A B` and `X ⊆ Y` of the local context.
* `indep [h₁, h₂]` uses also the given terms, and `indep only [h₁, h₂]` uses only these.

All sets have to be small. The tactic computes with sets of atoms, which are represented by bit
masks. From two facts `A₁ ⫝ B₁` over `C₁` and `A₂ ⫝ B₂` over `C₂` such that `M = B₁ ∩ B₂` contains
`C₁` and `C₂` it gets that `A₁ ∩ (A₂ ∪ M)` is independent from `B₂` over `C₁`. All consequences of
the facts can be obtained with this rule, symmetry and monotonicity.
-/

public section

universe u v w

open Set

namespace FirstOrder.Language.ForkIndep

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} [BigMonster L κ 𝕄]
  [RegularUncountable κ] [IsSimpleIn L 𝕄]

include κ

omit [IsSimpleIn L 𝕄] in
/-- Elements of the base can be added on the left side. -/
theorem union_base_left {C A B : Set 𝕄} [SmallerThan κ C] [SmallerThan κ A] [SmallerThan κ B]
    (h : L.ForkIndep C A B) : L.ForkIndep C (A ∪ C) B := by
  rw [union_comm]
  exact trans_left (forkIndep_of_subset Subset.rfl B) (by rwa [union_self])

omit [IsSimpleIn L 𝕄] in
/-- A hypothesis in the form that is used by the tactic. -/
theorem calcInit {C A B C' A' B' : Set 𝕄} [SmallerThan κ C] [SmallerThan κ A] [SmallerThan κ B]
    (h : L.ForkIndep C A B) (hC : C ⊆ C') (hC' : C' ⊆ C) (hA : A' ⊆ A ∪ C) (hB : B' ⊆ B ∪ C) :
    L.ForkIndep C' A' B' := by
  obtain rfl := Subset.antisymm hC hC'
  exact h.union_base_left.mono hA (by rwa [union_comm])

/-- Transitivity in the form that is used by the tactic. -/
theorem calcTrans {C₁ A₁ B₁ C₂ A₂ B₂ A M : Set 𝕄} [SmallerThan κ C₁] [SmallerThan κ A]
    [SmallerThan κ A₂] [SmallerThan κ B₂] [SmallerThan κ M] (h₁ : L.ForkIndep C₁ A₁ B₁)
    (h₂ : L.ForkIndep C₂ A₂ B₂) (hC₁ : C₁ ⊆ M) (hC₂ : C₂ ⊆ M) (hM₁ : M ⊆ B₁) (hM₂ : M ⊆ B₂)
    (hA₁ : A ⊆ A₁) (hA₂ : A ⊆ A₂ ∪ M) : L.ForkIndep C₁ A B₂ := by
  have h : L.ForkIndep C₁ A M := h₁.mono hA₁ (hM₁.trans subset_union_right)
  have h' : L.ForkIndep M A B₂ :=
    (h₂.mono_base hC₂ (hM₂.trans subset_union_right)).union_base_left.mono_left hA₂
  exact (h.trans (by rwa [union_eq_right.2 hC₁])).mono_right subset_union_right

omit [IsSimpleIn L 𝕄] in
/-- The last step of the tactic. -/
theorem calcFinal {C A B C' A' B' : Set 𝕄} [SmallerThan κ C'] [SmallerThan κ A] [SmallerThan κ B]
    (h : L.ForkIndep C A B) (hC : C ⊆ C') (hC' : C' ⊆ B) (hA : A' ⊆ A ∪ C') (hB : B' ⊆ B) :
    L.ForkIndep C' A' B' :=
  (h.mono_base hC (hC'.trans subset_union_right)).union_base_left.mono hA
    (hB.trans subset_union_right)

end FirstOrder.Language.ForkIndep

end

public meta section

namespace Formalized.ForkingTactic

open Lean Meta Elab Tactic Mathlib.Tactic

/-- A set, written as a union of atoms. The atoms have numbers. -/
inductive Tree
  | empty (e : Expr)
  | atom (e : Expr) (n : Nat)
  | union (e : Expr) (a b : Tree)
  deriving Inhabited

namespace Tree

/-- The set. -/
def expr : Tree → Expr
  | empty e | atom e _ | union e _ _ => e

/-- The set of the atoms, as a bit mask. -/
def mask : Tree → Nat
  | empty _ => 0
  | atom _ n => 1 <<< n
  | union _ a b => a.mask ||| b.mask

/-- The atoms of a union. -/
partial def parse (e : Expr) : AtomM Tree := do
  let e := (← instantiateMVars e).cleanupAnnotations
  match e.getAppFnArgs with
  | (``Max.max, #[_, _, a, b]) => return union e (← parse a) (← parse b)
  | (``EmptyCollection.emptyCollection, _) => return empty e
  | _ => return atom e (← AtomM.addAtom e).1

end Tree

/-- An inclusion of an atom in a union. -/
structure Rule where
  atom : Nat
  set : Tree
  proof : Expr

/-- How a fact was found. -/
inductive Origin
  | init (n : Nat)
  | symm (n : Nat)
  /-- The base becomes larger, and the two sides are exchanged. -/
  | raise (n : Nat)
  | trans (n m : Nat)
  deriving Inhabited

/-- The sets of atoms in a statement `L.ForkIndep C A B`. Always `C ⊆ A` and `C ⊆ B`. -/
structure Fact where
  c : Nat
  a : Nat
  b : Nat
  origin : Origin
  deriving Inhabited

/-- `s` is a subset of `t`. -/
def sub (s t : Nat) : Bool := s &&& t == s

/-- All atoms that are contained in the union of the atoms of `s`. -/
partial def saturate (rules : Array Rule) (s : Nat) : Nat :=
  let t := rules.foldl (init := s) fun s r =>
    if sub r.set.mask s then s ||| (1 <<< r.atom) else s
  if t == s then s else saturate rules t

/-- The three sets in a statement `L.ForkIndep C A B`. -/
def matchIndep (t : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let t ← whnfR (← instantiateMVars t)
  match t.getAppFnArgs with
  | (``FirstOrder.Language.IndepOf, #[_, _, _, j, c, a, b]) =>
    if j.getAppFn.isConstOf ``FirstOrder.Language.forkSmall then return some (c, a, b)
    else return none
  | _ => return none

/-- The two sets in an inclusion. -/
def matchSubset (t : Expr) : MetaM (Option (Expr × Expr)) := do
  match (← whnfR (← instantiateMVars t)).getAppFnArgs with
  | (``LE.le, #[t, _, a, b]) =>
    if (← whnfR t).isAppOf ``Set then return some (a, b) else return none
  | _ => return none

mutual

/-- A proof that the atom `e` with number `n` is contained in `s`. -/
partial def proveAtom (rules : Array Rule) (fuel : Nat) (e : Expr) (n : Nat) (s : Tree) :
    MetaM (Option Expr) := do
  if let some p ← findIn s then return some p
  if fuel == 0 then return none
  for r in rules do
    if r.atom == n && sub r.set.mask (saturate rules s.mask) then
      if let some p ← proveSubset rules (fuel - 1) r.set s then
        return some (← mkAppM ``Set.Subset.trans #[r.proof, p])
  return none
where
  /-- Looks for the atom in the union. -/
  findIn : Tree → MetaM (Option Expr)
    | .empty _ => return none
    | .atom e' n' => do
      if n' == n then
        return some (← mkExpectedTypeHint (← mkAppM ``Set.Subset.refl #[e'])
          (← mkAppM ``LE.le #[e, e']))
      else return none
    | .union _ a b => do
      if let some p ← findIn a then
        return some (← mkAppM ``Set.subset_union_of_subset_left #[p, b.expr])
      if let some p ← findIn b then
        return some (← mkAppM ``Set.subset_union_of_subset_right #[p, a.expr])
      return none

/-- A proof of `t ⊆ s`. -/
partial def proveSubset (rules : Array Rule) (fuel : Nat) (t s : Tree) : MetaM (Option Expr) := do
  match t with
  | .empty _ => return some (← mkAppM ``Set.empty_subset #[s.expr])
  | .atom e n => proveAtom rules fuel e n s
  | .union _ a b =>
    let some p ← proveSubset rules fuel a s | return none
    let some q ← proveSubset rules fuel b s | return none
    return some (← mkAppM ``Set.union_subset #[p, q])

end

/-- A union of atoms with the given bit mask. -/
def canonical (empty : Expr) (atoms : Array Expr) (m : Nat) : MetaM Tree := do
  let mut t : Option Tree := none
  for h : i in [0:atoms.size] do
    if m.testBit i then
      let a := Tree.atom atoms[i] i
      match t with
      | none => t := some a
      | some t' => t := some (.union (← mkAppM ``Max.max #[t'.expr, a.expr]) t' a)
  return t.getD (.empty empty)

/-- The fact `f` implies the fact `g`. -/
def Fact.implies (rules : Array Rule) (f g : Fact) : Bool :=
  sub f.c g.c && sub g.c f.b && sub g.a (saturate rules (f.a ||| g.c)) && sub g.b f.b

/-- The rule for transitivity. -/
def Fact.combine (rules : Array Rule) (n m : Nat) (f g : Fact) : Option Fact :=
  let i := f.b &&& g.b
  if sub f.c i && sub g.c i then
    some ⟨f.c, f.a &&& saturate rules (g.a ||| i), g.b, .trans n m⟩
  else none

/-- The facts that have been found, and the bases that occur in the hypotheses and the goal. -/
structure State where
  facts : Array Fact := #[]
  found : Option Nat := none

/-- Adds a fact and its mirror image if they are new. -/
def State.add (s : State) (rules : Array Rule) (goal f : Fact) : State := Id.run do
  -- facts of the form `C ⫝ B` over `C` are not interesting
  if f.a == f.c || f.b == f.c then return s
  let mut s := s
  let f' : Fact := ⟨f.c, f.b, f.a, .symm s.facts.size⟩
  let goal' : Fact := ⟨goal.c, goal.b, goal.a, goal.origin⟩
  if s.facts.any (·.implies rules f) && s.facts.any (·.implies rules f') then return s
  if f.implies rules goal || f.implies rules goal' then s := { s with found := some s.facts.size }
  else if f'.implies rules goal || f'.implies rules goal' then
    s := { s with found := some (s.facts.size + 1) }
  return { s with facts := (s.facts.push f).push f' }

/-- The search for a fact that implies the goal or its mirror image. -/
def search (rules : Array Rule) (init : Array Fact) (goal : Fact) (bound : Nat := 2000) :
    State := Id.run do
  let mut s : State := {}
  let bases := (init.map (·.c)).push goal.c
  -- the fact with number `n` over the base `c`, with exchanged sides
  let raise (s : State) (n c : Nat) : State :=
    let f := s.facts[n]!
    if c != f.c && sub f.c c && sub c f.b then
      s.add rules goal ⟨c, f.b, saturate rules (f.a ||| c), .raise n⟩
    else s
  for f in init do s := s.add rules goal f
  let mut i := 0
  while i < s.facts.size && s.facts.size < bound && s.found.isNone do
    for c in bases do s := raise s i (saturate rules (c ||| s.facts[i]!.c))
    for j in [0:i+1] do
      for (n, m) in [(i, j), (j, i)] do
        let f := s.facts[n]!
        let g := s.facts[m]!
        s := raise s m (f.b &&& g.b)
        if let some h := f.combine rules n m g then s := s.add rules goal h
      if s.found.isSome then break
    i := i + 1
  return s

/-- The context of the proof. -/
structure Data where
  rules : Array Rule
  empty : Expr
  atoms : Array Expr
  init : Array (Expr × Tree × Tree × Tree)
  facts : Array Fact

/-- A proof of `t ⊆ s` that must exist. -/
def Data.subset (d : Data) (t s : Tree) : MetaM Expr := do
  let some p ← proveSubset d.rules (d.rules.size + 1) t s
    | throwError "indep: no proof of {t.expr} ⊆ {s.expr}"
  return p

/-- The union of two sets. -/
def union (a b : Tree) : MetaM Tree :=
  return .union (← mkAppM ``Max.max #[a.expr, b.expr]) a b

/-- Applies a lemma to the given explicit arguments, and finds the instances. -/
def applyLemma (n : Name) (t : Expr) (args : Array Expr) : MetaM Expr := do
  let e ← mkAppM n args
  mkExpectedTypeHint e t

/-- A proof of the fact with number `n`. -/
partial def Data.prove (d : Data) (n : Nat) : MetaM Expr := do
  let f := d.facts[n]!
  match f.origin with
  | .init i =>
    let (h, c, a, b) := d.init[i]!
    let c' ← canonical d.empty d.atoms f.c
    let a' ← canonical d.empty d.atoms f.a
    let b' ← canonical d.empty d.atoms f.b
    mkAppM ``FirstOrder.Language.ForkIndep.calcInit #[h, ← d.subset c c', ← d.subset c' c,
      ← d.subset a' (← union a c), ← d.subset b' (← union b c)]
  | .symm i => mkAppM ``FirstOrder.Language.ForkIndep.symm #[← d.prove i]
  | .raise i =>
    let g := d.facts[i]!
    let set (k : Nat) := canonical d.empty d.atoms k
    let c ← set f.c
    -- the symmetric statement over the larger base
    let q ← mkAppM ``FirstOrder.Language.ForkIndep.calcFinal #[← d.prove i,
      ← d.subset (← set g.c) c, ← d.subset c (← set g.b),
      ← d.subset (← set f.b) (← union (← set g.a) c), ← d.subset (← set f.a) (← set g.b)]
    mkAppM ``FirstOrder.Language.ForkIndep.symm #[q]
  | .trans i j =>
    let g := d.facts[i]!
    let g' := d.facts[j]!
    let m ← canonical d.empty d.atoms (g.b &&& g'.b)
    let a ← canonical d.empty d.atoms f.a
    let set (k : Nat) := canonical d.empty d.atoms k
    mkAppM ``FirstOrder.Language.ForkIndep.calcTrans #[← d.prove i, ← d.prove j,
      ← d.subset (← set g.c) m, ← d.subset (← set g'.c) m, ← d.subset m (← set g.b),
      ← d.subset m (← set g'.b), ← d.subset a (← set g.a), ← d.subset a (← union (← set g'.a) m)]

/-- The tactic `indep`. -/
def main (goal : MVarId) (hyps : Array Expr) : MetaM Unit := goal.withContext do
  let some (c, a, b) ← matchIndep (← goal.getType)
    | throwError "indep: the goal is not of the form L.ForkIndep C A B"
  let ((c, a, b), rules, init, atoms) ← AtomM.run .instances do
    let c ← Tree.parse c
    let a ← Tree.parse a
    let b ← Tree.parse b
    let mut rules : Array Rule := #[]
    let mut init : Array (Expr × Tree × Tree × Tree) := #[]
    for h in hyps do
      let t ← inferType h
      if let some (c, a, b) ← matchIndep t then
        init := init.push (h, ← Tree.parse c, ← Tree.parse a, ← Tree.parse b)
      else if let some (x, y) ← matchSubset t then
        let x ← Tree.parse x
        let y ← Tree.parse y
        rules := rules ++ (← split h x y)
    return ((c, a, b), rules, init, (← get).atoms)
  let empty ← mkAppOptM ``EmptyCollection.emptyCollection #[← inferType c.expr, none]
  let sat := saturate rules
  let start := init.mapIdx fun n (_, c, a, b) =>
    (⟨sat c.mask, sat (a.mask ||| c.mask), sat (b.mask ||| c.mask), .init n⟩ : Fact)
  let goalFact : Fact := ⟨sat c.mask, sat (a.mask ||| c.mask), sat (b.mask ||| c.mask), .init 0⟩
  let ⟨facts, some n⟩ := search rules start goalFact
    | throwError "indep: the goal does not follow from the facts"
  let d : Data := ⟨rules, empty, atoms, init, facts⟩
  let f := facts[n]!
  let set (k : Nat) := canonical d.empty d.atoms k
  let final (a b : Tree) : MetaM Expr := do
    mkAppM ``FirstOrder.Language.ForkIndep.calcFinal #[← d.prove n, ← d.subset (← set f.c) c,
      ← d.subset c (← set f.b), ← d.subset a (← union (← set f.a) c), ← d.subset b (← set f.b)]
  let p ← if f.implies rules goalFact then final a b
    else mkAppM ``FirstOrder.Language.ForkIndep.symm #[← final b a]
  goal.assign (← mkExpectedTypeHint p (← goal.getType))
where
  /-- An inclusion of a union gives an inclusion of every atom. -/
  split (h : Expr) (x y : Tree) : MetaM (Array Rule) := do
    match x with
    | .empty _ => return #[]
    | .atom _ n => return #[⟨n, y, h⟩]
    | .union _ a b =>
      return (← split (← mkAppM ``Set.Subset.trans
          #[← mkAppM ``Set.subset_union_left #[a.expr, b.expr], h]) a y) ++
        (← split (← mkAppM ``Set.Subset.trans
          #[← mkAppM ``Set.subset_union_right #[a.expr, b.expr], h]) b y)

/-- `indep` proves `L.ForkIndep C A B` from hypotheses of this form and from inclusions `X ⊆ Y`,
with symmetry, monotonicity, base monotonicity and transitivity. The tactic uses the local
hypotheses and the terms in brackets; `indep only [h₁, h₂]` uses only the terms in brackets. -/
syntax (name := indepTactic) "indep" (&" only")? (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| indep $[only%$o]? $[[$ts,*]]?) => withMainContext do
    let ts : Array Term := match ts with
      | some ts => ts.getElems
      | none => #[]
    let mut hyps ← ts.mapM fun t => do instantiateMVars (← elabTerm t none)
    if o.isNone then
      for x in ← getLCtx do
        unless x.isImplementationDetail do
          if ← isProp x.type then hyps := hyps.push x.toExpr
    main (← getMainGoal) hyps
    replaceMainGoal []

end Formalized.ForkingTactic

end
