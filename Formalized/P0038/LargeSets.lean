module

public import Formalized.P0038.QuasiMinimal

/-!
# P0038: large sets are recognized by the product

Let `φ(x, y)` be a formula of the language of groups. The formula `P0038.prodFormula φ` in the
variables `y` says that every element of the group is a product of two elements that satisfy
`φ(x, y)`. In the paper it is called `δ_φ`. For a group `G` with a homogeneous pregeometry it says
that `φ(x, b)` defines a large subset of `G` (`P0038.IsHomogeneousPregeometry.exists_finset`).

The lemmas on large subsets of `G` in this file are statements about the formulas `prodFormula φ`.
They hold for all tuples in `G`, and so they hold for all tuples in every elementary extension of
`G` (`P0038.forall_realize`). The variables `y` are indexed by an arbitrary type, because a type
over a group `C` is a set of formulas with one variable for each element of `C`. Only finitely many
variables occur in a formula.

* `P0038.IsHomogeneousPregeometry.prodFormula_not`: exactly one of a definable set and its
  complement is large.
* `P0038.IsHomogeneousPregeometry.exists_forall_mem_solutions`: finitely many large sets have a
  common element.
* `P0038.IsHomogeneousPregeometry.prodFormula_ne`: the complement of a point is large.
* `P0038.IsHomogeneousPregeometry.not_prodFormula_exceptions`: let `θ(z, b)` define a small set `Z`,
  and let `ψ(x, z, y)` be a formula. Then only a small set of elements `x` violate `ψ(x, z, b)` for
  some `z` in `Z` such that `ψ(x, z, b)` defines a large set.
* `P0038.IsHomogeneousPregeometry.exists_mem_solutions_iff`: let `b` be an `n`-tuple. Among `n + 1`
  independent elements there is an element `a` such that `φ(a, b)` is true if and only if `φ(x, b)`
  defines a large set.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language Set
open scoped Pointwise

namespace P0038

attribute [local instance] TauCeti.Group.structureOfGroup

/-! ### Transfer to elementary extensions -/

/-- If a formula holds for all tuples in `M`, then it holds for all tuples in an elementary
extension of `M`. The number of the variables may be infinite. -/
theorem forall_realize {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] [Nonempty M] (f : M ↪ₑ[L] N) {β : Type*} {χ : L.Formula β}
    (h : ∀ v : β → M, χ.Realize v) (v : β → N) : χ.Realize v := by
  classical
  by_contra hv
  have hN : N ⊨ χ.not.exClosure := (Formula.realize_exClosure _).2 ⟨fun i => v i,
    (BoundedFormula.realize_restrictFreeVar (φ := χ.not) (f := id) v fun _ => rfl).2 hv⟩
  obtain ⟨v₀, hv₀⟩ := (Formula.realize_exClosure _).1 ((f.map_sentence _).2 hN)
  let v' (i : β) : M := if hi : i ∈ χ.not.freeVarFinset then v₀ ⟨i, hi⟩ else Classical.arbitrary M
  have hv' (i : χ.not.freeVarFinset) : v' i = v₀ i := dite_eq_left i.2
  exact (BoundedFormula.realize_restrictFreeVar (φ := χ.not) (f := id) v'
    fun i => (hv' i).symm).1 hv₀ (h v')

/-! ### The formula for the product -/

section Formulas

variable {β : Type*} {G : Type u} [Group G]

/-- The set of all elements `x` that satisfy the formula `φ(x, b)`. -/
def solutions {L : Language.{u, v}} {M : Type w} [L.Structure M] (φ : L.Formula (Unit ⊕ β))
    (b : β → M) : Set M :=
  {x | φ.Realize (Sum.elim (fun _ => x) b)}

theorem solutions_not {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (φ : L.Formula (Unit ⊕ β)) (b : β → M) : solutions φ.not b = (solutions φ b)ᶜ := rfl

/-- The formula `φ(s, y) ∧ φ(t, y) ∧ s * t = g` in the variables `y`, `g`, `s` and `t`. -/
def prodMatrix (φ : Language.group.Formula (Unit ⊕ β)) :
    Language.group.Formula ((β ⊕ Unit) ⊕ (Unit ⊕ Unit)) :=
  φ.relabel (Sum.elim (fun _ => .inr (.inl ())) fun b => .inl (.inl b)) ⊓
    φ.relabel (Sum.elim (fun _ => .inr (.inr ())) fun b => .inl (.inl b)) ⊓
    Term.equal (Term.var (.inr (.inl ())) * Term.var (.inr (.inr ()))) (Term.var (.inl (.inr ())))

theorem realize_prodMatrix {φ : Language.group.Formula (Unit ⊕ β)} {b : β → G} {g : Unit → G}
    {i : Unit ⊕ Unit → G} :
    (prodMatrix φ).Realize (Sum.elim (Sum.elim b g) i) ↔
      i (.inl ()) ∈ solutions φ b ∧ i (.inr ()) ∈ solutions φ b ∧
        i (.inl ()) * i (.inr ()) = g () := by
  rw [prodMatrix, Formula.realize_inf, Formula.realize_inf, Formula.realize_relabel,
    Formula.realize_relabel, Formula.realize_equal, TauCeti.Group.realize_mul, and_assoc]
  refine and_congr (iff_of_eq (congrArg _ ?_)) (and_congr (iff_of_eq (congrArg _ ?_)) Iff.rfl) <;>
  · ext (j | j) <;> rfl

/-- The formula `δ_φ(y)`: every element is a product of two elements that satisfy `φ(x, y)`. -/
noncomputable def prodFormula (φ : Language.group.Formula (Unit ⊕ β)) :
    Language.group.Formula β :=
  Formula.iAlls Unit (Formula.iExs (Unit ⊕ Unit) (prodMatrix φ))

/-- The formula `prodFormula φ` holds for `b` if and only if every element of the group is a product
of two elements that satisfy `φ(x, b)`. -/
theorem realize_prodFormula {φ : Language.group.Formula (Unit ⊕ β)} {b : β → G} :
    (prodFormula φ).Realize b ↔ solutions φ b * solutions φ b = univ := by
  rw [prodFormula, Formula.realize_iAlls, eq_univ_iff_forall]
  constructor
  · intro h g
    obtain ⟨i, hi⟩ := Formula.realize_iExs.1 (h fun _ => g)
    obtain ⟨h₁, h₂, h₃⟩ := realize_prodMatrix.1 hi
    exact mem_mul.2 ⟨_, h₁, _, h₂, h₃⟩
  · intro h g
    obtain ⟨s, hs, t, ht, hst⟩ := mem_mul.1 (h (g ()))
    exact Formula.realize_iExs.2 ⟨Sum.elim (fun _ => s) fun _ => t,
      realize_prodMatrix.2 ⟨hs, ht, hst⟩⟩

/-- The formula `x ≠ y`. -/
def neFormula : Language.group.Formula (Unit ⊕ Unit) :=
  ((Term.var (.inl ())).equal (Term.var (.inr ()))).not

theorem solutions_neFormula (c : G) : solutions neFormula (fun _ : Unit => c) = {c}ᶜ := by
  ext x
  exact Formula.realize_not.trans (not_congr Formula.realize_equal)

/-- The formula `θ(z, y) ∧ δ_ψ(z, y) ∧ ¬ ψ(x, z, y)` in the variables `x`, `y` and `z`. -/
noncomputable def exceptionsMatrix (θ : Language.group.Formula (Unit ⊕ β))
    (ψ : Language.group.Formula (Unit ⊕ (Unit ⊕ β))) :
    Language.group.Formula ((Unit ⊕ β) ⊕ Unit) :=
  (θ ⊓ prodFormula ψ).relabel (Sum.elim .inr fun b => .inl (.inr b)) ⊓
    (ψ.relabel (Sum.elim (fun _ => .inl (.inl ())) (Sum.elim .inr fun b => .inl (.inr b)))).not

theorem realize_exceptionsMatrix {θ : Language.group.Formula (Unit ⊕ β)}
    {ψ : Language.group.Formula (Unit ⊕ (Unit ⊕ β))} {b : β → G} {x : G} {i : Unit → G} :
    (exceptionsMatrix θ ψ).Realize (Sum.elim (Sum.elim (fun _ => x) b) i) ↔
      i () ∈ solutions θ b ∧ (prodFormula ψ).Realize (Sum.elim (fun _ => i ()) b) ∧
        x ∉ solutions ψ (Sum.elim (fun _ => i ()) b) := by
  rw [exceptionsMatrix, Formula.realize_inf, Formula.realize_not, Formula.realize_relabel,
    Formula.realize_relabel, Formula.realize_inf, and_assoc]
  refine and_congr (iff_of_eq (congrArg _ ?_)) (and_congr (iff_of_eq (congrArg _ ?_))
    (not_congr (iff_of_eq (congrArg _ ?_))))
  · ext (j | j) <;> rfl
  · ext (j | j) <;> rfl
  · ext (j | j | j) <;> rfl

/-- The formula for the exceptions: there is a `z` that satisfies `θ(z, y)` such that `ψ(x, z, y)`
defines a large set, but `x` does not satisfy `ψ(x, z, y)`. In the paper it is called `ε`. -/
noncomputable def exceptions (θ : Language.group.Formula (Unit ⊕ β))
    (ψ : Language.group.Formula (Unit ⊕ (Unit ⊕ β))) : Language.group.Formula (Unit ⊕ β) :=
  Formula.iExs Unit (exceptionsMatrix θ ψ)

theorem mem_solutions_exceptions {θ : Language.group.Formula (Unit ⊕ β)}
    {ψ : Language.group.Formula (Unit ⊕ (Unit ⊕ β))} {b : β → G} {x : G} :
    x ∈ solutions (exceptions θ ψ) b ↔ ∃ z ∈ solutions θ b,
      (prodFormula ψ).Realize (Sum.elim (fun _ => z) b) ∧
        x ∉ solutions ψ (Sum.elim (fun _ => z) b) := by
  refine Formula.realize_iExs.trans ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    exact ⟨i (), realize_exceptionsMatrix.1 hi⟩
  · rintro ⟨z, hz⟩
    exact ⟨fun _ => z, realize_exceptionsMatrix.2 hz⟩

/-- The formula which says that the sets defined by the formulas in the finite set `t` have a common
element if they are all large. -/
noncomputable def commonFormula (t : Finset (Language.group.Formula (Unit ⊕ β))) :
    Language.group.Formula β :=
  (Formula.iInf fun φ : t => prodFormula (φ : Language.group.Formula (Unit ⊕ β))).imp
    (Formula.iExs Unit (Formula.iInf fun φ : t =>
      (φ : Language.group.Formula (Unit ⊕ β)).relabel Sum.swap))

theorem realize_commonFormula {t : Finset (Language.group.Formula (Unit ⊕ β))} {b : β → G} :
    (commonFormula t).Realize b ↔
      ((∀ φ ∈ t, (prodFormula φ).Realize b) → ∃ x, ∀ φ ∈ t, x ∈ solutions φ b) := by
  have key (i : Unit → G) (φ : Language.group.Formula (Unit ⊕ β)) :
      (φ.relabel Sum.swap).Realize (Sum.elim b i) ↔ i () ∈ solutions φ b := by
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    ext (j | j) <;> rfl
  rw [commonFormula, Formula.realize_imp, Formula.realize_iInf, Formula.realize_iExs]
  simp only [Formula.realize_iInf, key, Subtype.forall]
  exact imp_congr Iff.rfl ⟨fun ⟨i, hi⟩ => ⟨i (), hi⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

/-- The formula in the variables `z₀, …, zₘ` which says that for every `m`-tuple `y` there is an
index `i` such that the following two statements are equivalent: `φ(zᵢ, y)` is true, and `φ(x, y)`
defines a large set. -/
noncomputable def testFormula {m : ℕ} (φ : Language.group.Formula (Unit ⊕ Fin m)) :
    Language.group.Formula (Fin (m + 1)) :=
  Formula.iAlls (Fin m) (Formula.iSup fun i : Fin (m + 1) =>
    (φ.relabel (Sum.elim (fun _ => .inl i) .inr)).iff ((prodFormula φ).relabel .inr))

theorem realize_testFormula {m : ℕ} {φ : Language.group.Formula (Unit ⊕ Fin m)}
    {d : Fin (m + 1) → G} : (testFormula φ).Realize d ↔
      ∀ b : Fin m → G, ∃ i, d i ∈ solutions φ b ↔ (prodFormula φ).Realize b := by
  refine Formula.realize_iAlls.trans (forall_congr' fun b => ?_)
  rw [Formula.realize_iSup]
  refine exists_congr fun i => ?_
  rw [Formula.realize_iff, Formula.realize_relabel, Formula.realize_relabel]
  refine iff_congr (iff_of_eq (congrArg _ ?_)) Iff.rfl
  ext (j | j) <;> rfl

/-- A formula in the variables `z₀, …, zₙ` as a formula in `x = zₙ` and `z₀, …, zₙ₋₁`. -/
def splitLast {L : Language.{u, v}} {n : ℕ} (φ : L.Formula (Fin (n + 1))) :
    L.Formula (Unit ⊕ Fin n) :=
  φ.relabel (Fin.lastCases (.inl ()) .inr)

theorem mem_solutions_splitLast {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    {φ : L.Formula (Fin (n + 1))} {d : Fin (n + 1) → M} :
    d (Fin.last n) ∈ solutions (splitLast φ) (d ∘ Fin.castSucc) ↔ φ.Realize d := by
  refine Formula.realize_relabel.trans (iff_of_eq (congrArg _ (funext fun i => ?_)))
  cases i using Fin.lastCases <;> simp

end Formulas

/-! ### Large sets in a group with a homogeneous pregeometry -/

namespace IsHomogeneousPregeometry

variable {β : Type*} {G : Type u} [Group G] {cl : ClosureOperator (Set G)}

/-- **The formula `prodFormula φ` recognizes large sets.** For every formula `φ(x, y)` there is a
finite set of variables, namely those that occur in `φ`, with the following property. If the values
of these variables are in the closure of a finite set `A`, then `prodFormula φ` holds if and only if
the set defined by `φ(x, b)` contains the complement of the closure of `A`, and it does not hold if
and only if this set is contained in the closure of `A`. -/
theorem exists_finset (h : IsHomogeneousPregeometry G cl)
    (φ : Language.group.Formula (Unit ⊕ β)) :
    ∃ s : Finset β, ∀ (b : β → G) (A : Set G), A.Finite → (∀ i ∈ s, b i ∈ cl A) →
      ((prodFormula φ).Realize b ↔ (cl A)ᶜ ⊆ solutions φ b) ∧
        (¬ (prodFormula φ).Realize b ↔ solutions φ b ⊆ cl A) := by
  classical
  refine ⟨φ.freeVarFinset.toRight, fun b A hA hb => ?_⟩
  -- we add the values of the variables to `A`
  let A' : Set G := A ∪ b '' φ.freeVarFinset.toRight
  have hA' : A'.Finite := hA.union ((Finset.finite_toSet _).image b)
  have hcl : cl A' = cl A := by
    refine le_antisymm (cl.closure_min (union_subset (cl.le_closure A) ?_) (cl.isClosed_closure A))
      (cl.monotone subset_union_left)
    rintro _ ⟨i, hi, rfl⟩
    exact hb i hi
  have hX : solutions φ b ⊆ cl A ∨ (cl A)ᶜ ⊆ solutions φ b := by
    rw [← hcl]
    refine h.subset_or_compl_subset_of_forall hA' fun σ hσ x hx => ?_
    have hx' := (StrongHomClass.realize_formula σ.groupLanguageEquiv φ).2 hx
    refine (BoundedFormula.realize_congr_freeVarFinset (fun i hi => ?_) _).1 hx'
    rcases i with i | i
    · exact σ.groupLanguageEquiv_apply x
    · exact (σ.groupLanguageEquiv_apply (b i)).trans
        (hσ _ (.inr (mem_image_of_mem b (Finset.mem_toRight.2 hi))))
  rw [realize_prodFormula]
  exact ⟨⟨fun hXX => hX.resolve_left fun hXA => h.mul_ne_univ hA hXA hXX, h.mul_eq_univ hA⟩,
    fun hXX => hX.resolve_right fun hXA => hXX (h.mul_eq_univ hA hXA), h.mul_ne_univ hA⟩

/-- Exactly one of a definable set and its complement is large. -/
theorem prodFormula_not (h : IsHomogeneousPregeometry G cl)
    (φ : Language.group.Formula (Unit ⊕ β)) (b : β → G) :
    (prodFormula φ.not).Realize b ↔ ¬ (prodFormula φ).Realize b := by
  classical
  obtain ⟨s, hs⟩ := h.exists_finset φ
  obtain ⟨s', hs'⟩ := h.exists_finset φ.not
  have hA : (b '' (s ∪ s' : Finset β)).Finite := (Finset.finite_toSet _).image b
  have hmem {i : β} (hi : i ∈ s ∪ s') : b i ∈ cl (b '' (s ∪ s' : Finset β)) :=
    cl.le_closure _ (mem_image_of_mem b hi)
  rw [(hs b _ hA fun i hi => hmem (Finset.mem_union_left s' hi)).2,
    (hs' b _ hA fun i hi => hmem (Finset.mem_union_right s hi)).1, solutions_not,
    compl_subset_compl]

/-- Finitely many large sets have a common element. -/
theorem exists_forall_mem_solutions (h : IsHomogeneousPregeometry G cl)
    (t : Finset (Language.group.Formula (Unit ⊕ β))) (b : β → G)
    (ht : ∀ φ ∈ t, (prodFormula φ).Realize b) : ∃ x, ∀ φ ∈ t, x ∈ solutions φ b := by
  choose s hs using fun φ : Language.group.Formula (Unit ⊕ β) => h.exists_finset φ
  have hA : (⋃ φ ∈ t, b '' s φ).Finite :=
    t.finite_toSet.biUnion fun φ _ => (s φ).finite_toSet.image b
  obtain ⟨x, hx⟩ := h.exists_notMem hA
  refine ⟨x, fun φ hφ => ((hs φ b _ hA fun i hi => ?_).1.1 (ht φ hφ)) hx⟩
  exact cl.le_closure _ (mem_biUnion (x := φ) hφ (mem_image_of_mem b hi))

/-- The complement of a point is large. -/
theorem prodFormula_ne (h : IsHomogeneousPregeometry G cl) (c : Unit → G) :
    (prodFormula neFormula).Realize c := by
  rw [realize_prodFormula, show c = fun _ => c () from rfl, solutions_neFormula]
  refine h.mul_eq_univ (finite_singleton (c ())) (compl_subset_compl.2 (cl.le_closure _))

/-- The exceptions form a small set: let `θ(z, b)` define a small set. Then the set of all `x` that
violate `ψ(x, z, b)` for some `z` in this set for which `ψ(x, z, b)` defines a large set is
small. -/
theorem not_prodFormula_exceptions (h : IsHomogeneousPregeometry G cl)
    (θ : Language.group.Formula (Unit ⊕ β)) (ψ : Language.group.Formula (Unit ⊕ (Unit ⊕ β)))
    (b : β → G) (hθ : ¬ (prodFormula θ).Realize b) :
    ¬ (prodFormula (exceptions θ ψ)).Realize b := by
  classical
  obtain ⟨s, hs⟩ := h.exists_finset θ
  obtain ⟨s', hs'⟩ := h.exists_finset ψ
  let A : Set G := b '' (s ∪ s'.toRight : Finset β)
  have hA : A.Finite := (Finset.finite_toSet _).image b
  have hmem {i : β} (hi : i ∈ s ∪ s'.toRight) : b i ∈ cl A :=
    cl.le_closure _ (mem_image_of_mem b hi)
  have hθA := (hs b A hA fun i hi => hmem (Finset.mem_union_left _ hi)).2.1 hθ
  rw [realize_prodFormula]
  refine h.mul_ne_univ hA fun x hx => ?_
  obtain ⟨z, hz, hψ, hxψ⟩ := mem_solutions_exceptions.1 hx
  by_contra hxA
  refine hxψ ((hs' _ A hA fun i hi => ?_).1.1 hψ hxA)
  rcases i with i | i
  · exact hθA hz
  · exact hmem (Finset.mem_union_right _ (Finset.mem_toRight.2 hi))

/-- Let `b` be an `n`-tuple, and let `a₀, …, aₙ` be independent elements. Then there is an index `i`
such that the following two statements are equivalent: `φ(aᵢ, b)` is true, and `φ(x, b)` defines a
large set. The reason is that some `aᵢ` is not in the closure of `b`. -/
theorem exists_mem_solutions_iff (h : IsHomogeneousPregeometry G cl) {n : ℕ}
    (φ : Language.group.Formula (Unit ⊕ Fin n)) (b : Fin n → G) {a : Fin (n + 1) → G}
    (ha : Function.Injective a) (hind : cl.IsIndependentOver ∅ (range a)) :
    ∃ i, a i ∈ solutions φ b ↔ (prodFormula φ).Realize b := by
  obtain ⟨s, hs⟩ := h.exists_finset φ
  obtain ⟨hs₁, hs₂⟩ := hs b (range b) (finite_range b) fun i _ =>
    cl.le_closure _ (mem_range_self i)
  -- one of the elements is not in the closure of `b`
  obtain ⟨i, hi⟩ : ∃ i, a i ∉ cl (range b) := by
    by_contra! hcon
    have hex := h.isPregeometry.hasSteinitzExchange
    have := hex.ncard_le_ncard_of_isIndependentOver_of_subset_closure
      (finite_range a) (finite_range b) hind (by
        rw [empty_union]
        rintro _ ⟨i, rfl⟩
        exact hcon i)
    have h₁ : (range a).ncard = n + 1 := by
      rw [← image_univ, ncard_image_of_injective _ ha, ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    have h₂ : (range b).ncard ≤ n := by
      rw [← image_univ]
      exact (ncard_image_le).trans (by simp [ncard_univ])
    omega
  refine ⟨i, fun hφ => ?_, fun hφ => hs₁.1 hφ hi⟩
  by_contra hcon
  exact hi (hs₂.1 hcon hφ)

end IsHomogeneousPregeometry

end P0038
