module

public import Formalized.P0038.Unique

/-!
# P0038: the closure operator of the generic type

Let `G` be a group with a pregeometry `cl` of infinite dimension that has property (H), and let `C`
be an elementary extension of `G` with the generic type `p`. For a subset `A` of `C` let `cl_p(A)`
be the set of all elements of `C` that do not realize `p|_A` (`P0038.genericClosure`). This file
proves that `cl_p` is a pregeometry (`P0038.isPregeometry_genericClosure`), that all automorphisms
of `C` preserve it (`P0038.image_genericClosure`), and that two elements outside of `cl_p(A)`
satisfy the same formulas with parameters from `A` (`P0038.sameTypeOver_of_notMem`).

* That the closure of a closed set is not larger follows from the fact that `p` is strongly regular.
* The exchange axiom follows from the fact that two generic quantifiers commute. For a formula
  `φ(x, z, y)` and parameters `b`, "for almost all `z`, almost all `x` satisfy `φ(x, z, b)`" is
  equivalent to "for almost all `x`, almost all `z` satisfy `φ(x, z, b)`", where "almost all" refers
  to a large set (`P0038.IsHomogeneousPregeometry.prodFormula_prodFormula_swapVars`). In `G` this is
  true by the exchange axiom for `cl`, and it is a statement on formulas.

These are the first statements of Remark 2.7 of the paper, for the group `C` itself and not for its
elementary submodels. That `cl_p` is a pregeometry is quoted there from T. Gogacz and K. Krupiński,
*On regular groups and fields*, J. Symb. Log. 79 (2014), 826–844 (Fact 1.5 (ii) in
arXiv:1211.3852v1).

On `G` itself, the closure operator `cl_p` need not be the same as `cl`: see the example in Remark
2.6 of the paper. The example is not in Lean.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Set
open scoped Cardinal

namespace P0038

attribute [local instance] TauCeti.Group.structureOfGroup

/-! ### Generic quantifiers commute -/

section Commute

variable {β : Type*}

/-- The formula `φ(x, z, y)` as a formula in `z`, `x` and `y`: the first two variables are
exchanged. -/
def swapVars {L : Language.{u, v}} (φ : L.Formula (Unit ⊕ (Unit ⊕ β))) :
    L.Formula (Unit ⊕ (Unit ⊕ β)) :=
  φ.relabel (Sum.elim (fun _ => .inr (.inl ())) (Sum.elim .inl fun i => .inr (.inr i)))

theorem mem_solutions_swapVars {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {φ : L.Formula (Unit ⊕ (Unit ⊕ β))} {b : β → M} {x z : M} :
    z ∈ solutions (swapVars φ) (Sum.elim (fun _ => x) b) ↔
      x ∈ solutions φ (Sum.elim (fun _ => z) b) := by
  refine Formula.realize_relabel.trans (iff_of_eq (congrArg _ ?_))
  ext (i | i | i) <;> rfl

namespace IsHomogeneousPregeometry

variable {G : Type u} [Group G] {cl : ClosureOperator (Set G)}

/-- The elements outside of the closure of the parameters decide whether a set is large. -/
theorem exists_finset_mem_solutions_iff (h : IsHomogeneousPregeometry G cl)
    (φ : Language.group.Formula (Unit ⊕ β)) :
    ∃ s : Finset β, ∀ (b : β → G) (A : Set G), A.Finite → (∀ i ∈ s, b i ∈ cl A) → ∀ x ∉ cl A,
      (x ∈ solutions φ b ↔ (prodFormula φ).Realize b) := by
  obtain ⟨s, hs⟩ := h.exists_finset φ
  refine ⟨s, fun b A hA hb x hx => ⟨fun hxφ => ?_, fun hφ => (hs b A hA hb).1.1 hφ hx⟩⟩
  by_contra hφ
  exact hx ((hs b A hA hb).2.1 hφ hxφ)

/-- **Two generic quantifiers commute.** -/
theorem prodFormula_prodFormula_swapVars (h : IsHomogeneousPregeometry G cl)
    (φ : Language.group.Formula (Unit ⊕ (Unit ⊕ β))) (b : β → G) :
    (prodFormula (prodFormula (swapVars φ))).Realize b ↔
      (prodFormula (prodFormula φ)).Realize b := by
  classical
  obtain ⟨s₁, hs₁⟩ := h.exists_finset_mem_solutions_iff φ
  obtain ⟨s₂, hs₂⟩ := h.exists_finset_mem_solutions_iff (prodFormula φ)
  obtain ⟨t₁, ht₁⟩ := h.exists_finset_mem_solutions_iff (swapVars φ)
  obtain ⟨t₂, ht₂⟩ := h.exists_finset_mem_solutions_iff (prodFormula (swapVars φ))
  -- the parameters
  let s : Finset β := s₁.toRight ∪ s₂ ∪ (t₁.toRight ∪ t₂)
  let A : Set G := b '' s
  have hA : A.Finite := (Finset.finite_toSet s).image b
  have hb {i : β} (hi : i ∈ s) : b i ∈ cl A := cl.le_closure _ (mem_image_of_mem b hi)
  -- two independent elements
  obtain ⟨z, hz⟩ := h.exists_notMem hA
  obtain ⟨x, hx⟩ := h.exists_notMem (hA.insert z)
  have hxA : x ∉ cl A := fun hx' => hx (cl.monotone (subset_insert z A) hx')
  have hzx : z ∉ cl (insert x A) := by
    intro hz'
    rw [← union_singleton] at hz' hx
    exact hx (h.isPregeometry.hasSteinitzExchange A ⟨hz', hz⟩)
  have hpar {c : G} {t : Finset (Unit ⊕ β)} (ht : t.toRight ⊆ s) (i : Unit ⊕ β) (hi : i ∈ t) :
      Sum.elim (fun _ => c) b i ∈ cl (insert c A) := by
    rcases i with i | i
    · exact cl.le_closure _ (mem_insert c A)
    · exact cl.monotone (subset_insert c A) (hb (ht (Finset.mem_toRight.2 hi)))
  have h₁ : x ∈ solutions φ (Sum.elim (fun _ => z) b) ↔ (prodFormula (prodFormula φ)).Realize b :=
    (hs₁ _ _ (hA.insert z) (hpar (by grind)) x hx).trans
      (hs₂ b A hA (fun i hi => hb (by grind)) z hz)
  have h₂ : z ∈ solutions (swapVars φ) (Sum.elim (fun _ => x) b) ↔
      (prodFormula (prodFormula (swapVars φ))).Realize b :=
    (ht₁ _ _ (hA.insert x) (hpar (by grind)) z hzx).trans
      (ht₂ b A hA (fun i hi => hb (by grind)) x hxA)
  rw [← h₁, ← h₂, mem_solutions_swapVars]

end IsHomogeneousPregeometry

end Commute

/-! ### The closure operator -/

variable {G : Type u} [Group G] {cl : ClosureOperator (Set G)} {C : Type w} [Group C]
  (h : IsHomogeneousPregeometry G cl) (f : G ↪ₑ[Language.group] C)

/-- An element of `A` does not realize the restriction of the generic type to `A`. -/
theorem not_realizes_of_mem {A : Set C} {x : C} (hx : x ∈ A) :
    ¬ (genericType h f).Realizes A fun _ => x := by
  intro hA
  have := (hA.realize_iff _ (fun _ : Unit => x) fun _ => hx).1
    ((isStronglyRegular_genericType h f 0).contains_ne x)
  exact this (Formula.realize_equal.2 rfl)

/-- If `x` realizes the restriction of the generic type to `A`, then it realizes the restriction to
the set of all elements that do not realize this restriction. -/
theorem realizes_of_forall_not_realizes {A B : Set C} {x : C}
    (hx : (genericType h f).Realizes A fun _ => x)
    (hB : ∀ y ∈ B, ¬ (genericType h f).Realizes A fun _ => y) :
    (genericType h f).Realizes B fun _ => x := by
  refine realizes_iff_finite.2 fun F hF hFf => ?_
  suffices hAF : (genericType h f).Realizes (A ∪ F) fun _ => x from hAF.mono subset_union_right
  induction F, hFf using Set.Finite.induction_on with
  | empty => rwa [union_empty]
  | @insert c F _ _ ih =>
    rw [union_insert]
    refine (((isStronglyRegular_genericType h f _).realizes_or (A ∪ F) c
      (Order.lt_succ _)).resolve_left fun hc => ?_).realizes
        (ih ((subset_insert c F).trans hF))
    exact hB c (hF (mem_insert c F)) (hc.mono subset_union_left)

/-- **The closure operator of the generic type** `p`. The closure of `A` is the set of all elements
that do not realize `p|_A`. -/
def genericClosure : ClosureOperator (Set C) :=
  ClosureOperator.mk' (fun A => {x | ¬ (genericType h f).Realizes A fun _ => x})
    (fun _ _ hAB _ hx hB => hx (hB.mono hAB)) (fun _ _ hx => not_realizes_of_mem h f hx)
    fun _ _ hx hA => hx (realizes_of_forall_not_realizes h f hA fun _ hy => hy)

theorem notMem_genericClosure {A : Set C} {x : C} :
    x ∉ genericClosure h f A ↔ (genericType h f).Realizes A fun _ => x := not_not

/-- **The closure operator of the generic type is a pregeometry.** -/
theorem isPregeometry_genericClosure : (genericClosure h f).IsPregeometry := by
  classical
  constructor
  · -- finite character
    intro A x hx
    by_contra! hcon
    refine hx (realizes_iff_finite.2 fun B hB hBf => ?_)
    exact (notMem_genericClosure h f).1 (hcon B hB hBf)
  · -- the exchange axiom
    intro A x z hx
    by_contra hz
    obtain ⟨hxz, hxA⟩ := hx
    rw [notMem_genericClosure] at hz hxA
    refine hxz fun φ hφ => ?_
    by_contra hxφ
    -- we write the formula as `ψ(x, z, a)` with parameters `a` from `A`
    let r (c : (A ∪ {z} : Set C)) : Unit ⊕ A := if hc : (c : C) ∈ A then .inr ⟨c, hc⟩ else .inl ()
    have hr : (Sum.elim (fun _ => z) (fun c : A => (c : C))) ∘ r =
        fun c : (A ∪ {z} : Set C) => (c : C) := by
      funext c
      by_cases hc : (c : C) ∈ A
      · simp [r, hc]
      · simpa [r, hc] using (c.2.resolve_left hc).symm
    let ψ : Language.group.Formula (Unit ⊕ (Unit ⊕ A)) := φ.relabel (Sum.map id r)
    have hψ : solutions ψ (Sum.elim (fun _ => z) fun c : A => (c : C)) =
        solutions φ fun c : (A ∪ {z} : Set C) => (c : C) := by
      ext y
      refine Formula.realize_relabel.trans (iff_of_eq (congrArg _ ?_))
      rw [Sum.elim_comp_map, hr]
      rfl
    -- the negation of `ψ`, first for `z`, then for `x`
    have h₁ : (prodFormula (swapVars ψ.not)).Realize
        (Sum.elim (fun _ => x) fun c : A => (c : C)) := by
      have hzψ : z ∈ solutions (swapVars ψ.not) (Sum.elim (fun _ => x) fun c : A => (c : C)) := by
        rw [mem_solutions_swapVars, solutions_not, hψ]
        exact hxφ
      rw [← contains_genericType_iff_realize h f]
      refine (hz.realize_iff _ _ ?_).2 hzψ
      rintro (i | c)
      exacts [.inr rfl, .inl c.2]
    have h₂ : (prodFormula (prodFormula (swapVars ψ.not))).Realize fun c : A => (c : C) := by
      rw [← contains_genericType_iff_realize h f]
      exact (hxA.realize_iff _ _ fun c => c.2).2 h₁
    -- we exchange the generic quantifiers
    have h₃ : (prodFormula (prodFormula ψ.not)).Realize fun c : A => (c : C) := by
      have := forall_realize f (χ := (prodFormula (prodFormula (swapVars ψ.not))).iff
        (prodFormula (prodFormula ψ.not)))
        (fun b => Formula.realize_iff.2 (h.prodFormula_prodFormula_swapVars ψ.not b))
        fun c : A => (c : C)
      exact (Formula.realize_iff.1 this).1 h₂
    have h₄ : (prodFormula ψ.not).Realize (Sum.elim (fun _ => z) fun c : A => (c : C)) := by
      rw [← contains_genericType_iff_realize h f] at h₃
      exact ((hz.mono subset_union_left).realize_iff _ _ fun c => c.2).1 h₃
    rw [← contains_genericType_iff_realize h f, GlobalType.contains_not,
      contains_genericType_iff, hψ, ← contains_genericType_iff h f] at h₄
    exact h₄ hφ

/-- **All automorphisms preserve the closure operator of the generic type.** -/
theorem image_genericClosure (σ : C ≃[Language.group] C) (A : Set C) :
    σ '' genericClosure h f A = genericClosure h f (σ '' A) := by
  have key (x : C) : (genericType h f).Realizes A (fun _ => x) ↔
      (genericType h f).Realizes (σ '' A) fun _ => σ x := by
    have hσ {n : ℕ} (ψ : Language.group.Formula (Unit ⊕ Fin n)) (b : Fin n → C) :
        ψ.Realize (Sum.elim (fun _ => σ x) (σ ∘ b)) ↔ ψ.Realize (Sum.elim (fun _ => x) b) := by
      rw [← StrongHomClass.realize_formula σ ψ (v := Sum.elim (fun _ => x) b)]
      refine iff_of_eq (congrArg _ ?_)
      ext (i | i) <;> rfl
    have hσp {n : ℕ} (ψ : Language.group.Formula (Unit ⊕ Fin n)) (b : Fin n → C) :
        (genericType h f).Contains ψ (σ ∘ b) ↔ (genericType h f).Contains ψ b := by
      rw [contains_genericType_iff_realize, contains_genericType_iff_realize,
        StrongHomClass.realize_formula]
    rw [realizes_iff_fin, realizes_iff_fin]
    constructor
    · intro hx n ψ b hb hψ
      choose b' hb' hbb' using hb
      obtain rfl : b = σ ∘ b' := (funext hbb').symm
      exact (hσ ψ b').2 (hx n ψ b' hb' ((hσp ψ b').1 hψ))
    · intro hx n ψ b hb hψ
      exact (hσ ψ b).1 (hx n ψ (σ ∘ b) (fun i => mem_image_of_mem σ (hb i)) ((hσp ψ b).2 hψ))
  ext y
  obtain ⟨x, rfl⟩ := σ.surjective y
  rw [σ.injective.mem_set_image]
  exact not_congr (key x)

/-- Two elements outside of the closure of `A` satisfy the same formulas with parameters from
`A`. -/
theorem sameTypeOver_of_notMem {A : Set C} {x y : C} (hx : x ∉ genericClosure h f A)
    (hy : y ∉ genericClosure h f A) :
    Language.group.SameTypeOver A (fun _ : Unit => x) fun _ => y := by
  rw [notMem_genericClosure] at hx hy
  exact fun φ => (hx.realize_iff φ _ fun c => c.2).symm.trans (hy.realize_iff φ _ fun c => c.2)

end P0038
