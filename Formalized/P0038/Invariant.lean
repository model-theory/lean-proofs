module

public import Formalized.P0038.Cardinalities
public import Formalized.P0038.Centralizers

/-!
# P0038: a pregeometry that all automorphisms preserve

Let `G` be a non-classical group. The automorphisms in the definition preserve the closure operator,
but other automorphisms of the group `G` need not preserve it. This file proves that `G` has an
elementary extension `N` of the same cardinality with a homogeneous pregeometry of the same
dimension that *all* automorphisms of the group `N` preserve
(`P0038.IsHomogeneousPregeometry.exists_preserves`).

*The proof.* The group `N` is an elementary submodel of a strongly homogeneous elementary extension
`C` of `G`, and its closure operator is the restriction of the closure operator of the generic type
of `C`. This closure operator can be read off inside of the group `N`: an element `x` is outside of
the closure of `A` if and only if it belongs to every subset `X` of `N` that is defined by a formula
with parameters from `A` and that satisfies `X * X = N`
(`P0038.notMem_comapClosure_genericClosure_iff`). So all automorphisms of `N` preserve it
(`P0038.preserves_comapClosure_genericClosure`).

The file also has two lemmas for the last part of Theorem 1.2 of the paper. If any two elements of a
group other than `1` are conjugate, then this is true in all elementary extensions
(`P0038.isConj_of_elementaryEmbedding`). If moreover all automorphisms preserve a homogeneous
pregeometry, then the closure of the empty set is `{1}`
(`P0038.IsHomogeneousPregeometry.closure_empty`).
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Set
open scoped Cardinal Pointwise

namespace P0038

attribute [local instance] TauCeti.Group.structureOfGroup

/-! ### The closure operator of the generic type inside of an elementary submodel -/

section Submodel

variable {G : Type u} [Group G] {cl : ClosureOperator (Set G)} {C : Type w} [Group C]
  (h : IsHomogeneousPregeometry G cl) (f : G ↪ₑ[Language.group] C)
  {N : Type v} [Group N] (j : N ↪ₑ[Language.group] C)

/-- Let `N` be an elementary submodel of the elementary extension `C` of `G`. An element `x` of `N`
is outside of the closure of the subset `A` of `N`, for the closure operator of the generic type, if
and only if it belongs to all subsets `X` of `N` that are defined by a formula with parameters from
`A` and that satisfy `X * X = N`. -/
theorem notMem_comapClosure_genericClosure_iff {A : Set N} {x : N} :
    x ∉ comapClosure (genericClosure h f) j A ↔
      ∀ (n : ℕ) (φ : Language.group.Formula (Unit ⊕ Fin n)) (b : Fin n → N), (∀ i, b i ∈ A) →
        solutions φ b * solutions φ b = univ → x ∈ solutions φ b := by
  have hp {n : ℕ} (φ : Language.group.Formula (Unit ⊕ Fin n)) (b : Fin n → N) :
      (genericType h f).Contains φ (j ∘ b) ↔ solutions φ b * solutions φ b = univ := by
    rw [contains_genericType_iff_realize, j.map_formula, realize_prodFormula]
  have hx {n : ℕ} (φ : Language.group.Formula (Unit ⊕ Fin n)) (b : Fin n → N) :
      φ.Realize (Sum.elim (fun _ => j x) (j ∘ b)) ↔ x ∈ solutions φ b := by
    refine Iff.trans (iff_of_eq (congrArg _ ?_)) (j.map_formula φ _)
    ext (i | i) <;> rfl
  rw [mem_comapClosure, notMem_genericClosure, realizes_iff_fin]
  constructor
  · intro H n φ b hb hφ
    exact (hx φ b).1 (H n φ (j ∘ b) (fun i => mem_image_of_mem j (hb i)) ((hp φ b).2 hφ))
  · intro H n φ b hb hφ
    choose b' hb' hbb' using hb
    obtain rfl : b = j ∘ b' := (funext hbb').symm
    exact (hx φ b').2 (H n φ b' hb' ((hp φ b').1 hφ))

/-- An automorphism `σ` of a group maps the set that a formula defines with the parameters `b` to
the set that it defines with the parameters `σ b`. -/
theorem solutions_comp_mulEquiv {β : Type*} (φ : Language.group.Formula (Unit ⊕ β)) (b : β → N)
    (σ : N ≃* N) : solutions φ (σ ∘ b) = σ '' solutions φ b := by
  ext y
  obtain ⟨x, rfl⟩ := σ.surjective y
  rw [σ.injective.mem_set_image]
  refine Iff.trans (iff_of_eq (congrArg φ.Realize ?_))
    (Language.StrongHomClass.realize_formula σ.groupLanguageEquiv φ)
  ext (i | i)
  · exact (σ.groupLanguageEquiv_apply x).symm
  · exact (σ.groupLanguageEquiv_apply (b i)).symm

/-- **All automorphisms of an elementary submodel preserve the closure operator of the generic
type.** They need not extend to automorphisms of the large group `C`. -/
theorem preserves_comapClosure_genericClosure (σ : N ≃* N) :
    Preserves (comapClosure (genericClosure h f) j) σ := by
  have key (σ : N ≃* N) (A : Set N) (x : N) (hx : σ x ∉ comapClosure (genericClosure h f) j
      (σ '' A)) : x ∉ comapClosure (genericClosure h f) j A := by
    rw [notMem_comapClosure_genericClosure_iff] at hx ⊢
    intro n φ b hb hφ
    have := hx n φ (σ ∘ b) (fun i => mem_image_of_mem σ (hb i))
    rw [solutions_comp_mulEquiv, σ.injective.mem_set_image] at this
    refine this ?_
    rw [← image_mul, hφ, image_univ, σ.surjective.range_eq]
  intro A
  ext y
  obtain ⟨x, rfl⟩ := σ.surjective y
  rw [σ.injective.mem_set_image]
  refine not_iff_not.1 ⟨fun hx => ?_, key σ A x⟩
  refine key σ.symm (σ '' A) (σ x) ?_
  rwa [σ.symm_apply_apply, image_image, image_congr fun a _ => σ.symm_apply_apply a, image_id']

end Submodel

/-! ### An elementary extension with an invariant pregeometry -/

/-- **A pregeometry that all automorphisms preserve.** Let `G` be a group with a pregeometry `cl`
of infinite dimension that has property (H), and suppose that there is an independent set of the
cardinality of `G`. Then `G` has an elementary extension `N` of the same cardinality with a
pregeometry that has property (H) and a basis of the cardinality of `N`, and that is preserved by
all automorphisms of the group `N`. -/
theorem IsHomogeneousPregeometry.exists_preserves {G : Type u} [Group G]
    {cl : ClosureOperator (Set G)} (h : IsHomogeneousPregeometry G cl) {I : Set G}
    (hI : cl.IsIndependentOver ∅ I) (hIG : #I = #G) :
    ∃ (N : Type u) (_ : Group N) (cl' : ClosureOperator (Set N)),
      Nonempty (G ↪ₑ[Language.group] N) ∧ #N = #G ∧ IsHomogeneousPregeometry N cl' ∧
        (∃ B : Set N, cl'.IsBasisOver ∅ univ B ∧ #B = #N) ∧ ∀ σ : N ≃* N, Preserves cl' σ := by
  classical
  obtain ⟨J, hJ, -⟩ := h.exists_infinite
  have hG : ℵ₀ ≤ #G := (Cardinal.infinite_iff.1 hJ.to_subtype).trans (Cardinal.mk_set_le J)
  -- a strongly homogeneous elementary extension `C`
  obtain ⟨C, S, ⟨f⟩, hC⟩ := exists_isMonster.{0, 0, u, u} (L := Language.group) G ℵ₀
  obtain ⟨_, rfl⟩ := exists_structureOfGroup_eq S
    ((f.theory_model_iff _).1 (TauCeti.Group.model_group G))
  -- the elementary submodel `N`
  have hL : Cardinal.lift.{u} Language.group.card ≤ Cardinal.lift.{0} #G :=
    (Cardinal.lift_le_aleph0.2 (Cardinal.mk_le_aleph0_iff.2 inferInstance)).trans
      (Cardinal.aleph0_le_lift.2 hG)
  obtain ⟨N, hfN, hNG, hN⟩ := exists_elementarySubstructure_forall_exists_equiv (C := C)
    (fun n a b hab => by
      obtain ⟨σ, hσ⟩ := hC.exists_equiv (ι := ULift.{u} (Fin n)) (a ∘ ULift.down)
        (b ∘ ULift.down) (Cardinal.mk_lt_aleph0 _) (hab.comp ULift.down)
      exact ⟨σ, fun i => hσ ⟨i⟩⟩) hG hL (X := range f) Cardinal.mk_range_le
  obtain ⟨_, j, hj⟩ := exists_group_elementaryEmbedding N
  have hjN (x : C) : x ∈ range j ↔ x ∈ N :=
    ⟨fun ⟨y, hy⟩ => hy ▸ (hj y).symm ▸ y.2, fun hx => ⟨⟨x, hx⟩, hj _⟩⟩
  -- the embedding of `G` in `N`
  choose k hk using fun g => (hjN (f g)).2 (hfN (mem_range_self g))
  let e : G ↪ₑ[Language.group] N := ⟨k, fun n φ x => by
    rw [← j.map_formula, ← f.map_formula]
    exact iff_of_eq (congrArg _ (funext fun i => hk (x i)))⟩
  have he (g : G) : j (e g) = f g := hk g
  have hcard : #N = #G := le_antisymm hNG (Cardinal.mk_le_of_injective e.injective)
  -- the closure operator, and an independent set
  have hcl := isPregeometry_comapClosure (j := j) (isPregeometry_genericClosure h f)
  have hind : (comapClosure (genericClosure h f) j).IsIndependentOver ∅ (e '' I) := by
    refine isIndependentOver_comapClosure j.injective ?_
    rw [image_image, image_congr fun x _ => he x]
    rintro _ ⟨x, hx, rfl⟩
    rw [empty_union, ← image_singleton, ← image_sdiff f.injective, notMem_genericClosure]
    exact realizes_image_of_notMem h f (by simpa using hI.notMem_closure hx)
  have hIe : #(e '' I) = #N := (Cardinal.mk_image_eq e.injective).trans (hIG.trans hcard.symm)
  refine ⟨N, inferInstance, comapClosure (genericClosure h f) j, ⟨e⟩, hcard,
    ⟨hcl, ⟨e '' I, ?_, hind⟩, fun A hA x y hx hy => ?_⟩, ?_,
    preserves_comapClosure_genericClosure h f j⟩
  · rw [← infinite_coe_iff, Cardinal.infinite_iff, hIe, hcard]
    exact hG
  · -- property (H)
    have : Finite A := hA
    obtain ⟨n, ⟨t⟩⟩ := Finite.exists_equiv_fin (Unit ⊕ A)
    let a (z : N) : Unit ⊕ A → N := Sum.elim (fun _ => z) (↑)
    have hxy : Language.group.SameType (j ∘ a x ∘ t.symm) (j ∘ a y ∘ t.symm) := by
      convert (sameTypeOver_of_notMem h f hx hy).comp
        (Sum.map id (fun c : A => ⟨j c, mem_image_of_mem j c.2⟩) ∘ t.symm) using 1 <;>
      · ext i
        simp only [Function.comp_apply]
        rcases t.symm i with i | i <;> rfl
    obtain ⟨σ, hσ, hσN⟩ := hN n _ _ (fun i => (hjN _).1 (mem_range_self _))
      (fun i => (hjN _).1 (mem_range_self _)) hxy
    obtain ⟨τ, hτ⟩ := P0038.exists_mulEquiv j σ fun x => (hjN _).trans ((hσN x).trans (hjN x).symm)
    refine ⟨τ, fun c hc => j.injective ?_, j.injective ?_⟩
    · rw [hτ]
      simpa [a] using hσ (t (.inr ⟨c, hc⟩))
    · rw [hτ]
      simpa [a] using hσ (t (.inl ()))
  · -- a basis
    obtain ⟨B, hIB, hB⟩ := hcl.exists_isBasisOver_superset (subset_univ _) hind
    exact ⟨B, hB, le_antisymm (Cardinal.mk_set_le B) (hIe ▸ Cardinal.mk_le_mk_of_subset hIB)⟩

/-! ### One conjugacy class -/

/-- The formula `(x = 1 ∨ y = 1) ∨ ∃ z, z * y = x * z`. It says that `x` and `y` are conjugate, if
they are not `1`. -/
noncomputable def oneClassFormula : Language.group.Formula (Unit ⊕ Unit) :=
  (Term.equal (Term.var (.inl ())) 1 ⊔ Term.equal (Term.var (.inr ())) 1) ⊔ conjFormula

theorem realize_oneClassFormula {M : Type u} [Group M] {v : Unit ⊕ Unit → M} :
    oneClassFormula.Realize v ↔ (v (.inl ()) = 1 ∨ v (.inr ()) = 1) ∨
      IsConj (v (.inr ())) (v (.inl ())) := by
  have hv : Sum.elim (fun _ => v (.inl ())) (fun _ => v (.inr ())) = v := by
    ext (i | i) <;> rfl
  have hconj := Set.ext_iff.1 (solutions_conjFormula (v (.inr ()))) (v (.inl ()))
  rw [solutions, mem_ofPred_eq, hv] at hconj
  rw [oneClassFormula, Formula.realize_sup, Formula.realize_sup, Formula.realize_equal,
    Formula.realize_equal, hconj, isConj_iff]
  simp [mul_inv_eq_iff_eq_mul]

/-- If any two elements of `G` other than `1` are conjugate, then this is true in all elementary
extensions of `G`. -/
theorem isConj_of_elementaryEmbedding {G : Type u} [Group G] {N : Type v} [Group N]
    (f : G ↪ₑ[Language.group] N) (hG : ∀ a b : G, a ≠ 1 → b ≠ 1 → IsConj a b) (a b : N)
    (ha : a ≠ 1) (hb : b ≠ 1) : IsConj a b := by
  have := forall_realize f (χ := oneClassFormula) (fun v => realize_oneClassFormula.2 <|
    or_iff_not_imp_left.2 fun hv => hG _ _ (not_or.1 hv).2 (not_or.1 hv).1)
    (Sum.elim (fun _ => b) fun _ => a)
  exact (realize_oneClassFormula.1 this).resolve_left (not_or.2 ⟨hb, ha⟩)

/-- Let `cl` be a pregeometry of infinite dimension on the group `G` that has property (H) and that
all automorphisms preserve, and suppose that any two elements of `G` other than `1` are conjugate.
Then the closure of the empty set is `{1}`. -/
theorem IsHomogeneousPregeometry.closure_empty {G : Type u} [Group G]
    {cl : ClosureOperator (Set G)} (h : IsHomogeneousPregeometry G cl)
    (hcl : ∀ σ : G ≃* G, Preserves cl σ) (hG : ∀ a b : G, a ≠ 1 → b ≠ 1 → IsConj a b) :
    cl ∅ = {1} := by
  obtain ⟨H, hH⟩ := h.exists_subgroup (cl.isClosed_closure ∅)
  refine Subset.antisymm (fun a ha => ?_) (singleton_subset_iff.2 (hH ▸ H.one_mem))
  by_contra ha₁
  obtain ⟨x, hx⟩ := h.exists_notMem finite_empty
  have hx₁ : x ≠ 1 := fun h₁ => hx (hH ▸ h₁ ▸ H.one_mem)
  obtain ⟨c, hc⟩ := isConj_iff.1 (hG a x ha₁ hx₁)
  refine hx ?_
  have := mem_image_of_mem (MulAut.conj c) ha
  rwa [hcl, image_empty, MulAut.conj_apply, hc] at this

end P0038
