module

public import Formalized.Common.DCF.QuantifierElimination
public import Formalized.P0117.Expansion
public import Formalized.P0117.Statement
import Mathlib.RingTheory.Polynomial.Basic

/-!
# P0117: the solutions of a vector field in differentially closed fields

* `P0117.exists_formula_solSet`: the set of solutions of a vector field on an affine variety is
  given by one formula, which is the same for all differential fields.
* `P0117.realize_iff_of_generic`: two solutions that are generic over the field `K` satisfy the same
  formulas with parameters from `K`. This uses quantifier elimination.
* `P0117.exists_isSolution_of_injective`: an injective solution of a vector field on the algebra `A`
  extends to the field of fractions of `A`.
* `P0117.fieldRange_le_of_adjoin_eq_top`: a homomorphism from the field of fractions of `A` has its
  values in the field `K` if it maps the generators of `A` to elements of `K`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language TensorProduct

namespace P0117

universe u

/-! ### The formula for the solutions -/

section Formula

open MvPolynomial

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A polynomial over `k` is given by a term with parameters from `k`. -/
theorem exists_term_aeval {n : ℕ} (r : MvPolynomial (Fin n) k) :
    ∃ t : diffLang.Term (k ⊕ Fin n), ∀ (𝕌 : Type u) [Field 𝕌] [Algebra k 𝕌]
      (δ : Derivation ℤ 𝕌 𝕌) (p : Fin n → 𝕌),
        letI := diffStructure δ
        t.realize (Sum.elim (algebraMap k 𝕌) p) = aeval p r := by
  induction r using MvPolynomial.induction_on with
  | C a => exact ⟨Term.var (Sum.inl a), fun 𝕌 _ _ δ p => (aeval_C _ a).symm⟩
  | add p q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    refine ⟨Term.ofPoly (.of 0 + .of 1) ![s, t], fun 𝕌 _ _ δ x => ?_⟩
    rw [realize_ofPoly, map_add, map_add, FreeCommRing.lift_of, FreeCommRing.lift_of, ← hs 𝕌 δ,
      ← ht 𝕌 δ]
    rfl
  | mul_X p i hp =>
    obtain ⟨s, hs⟩ := hp
    refine ⟨Term.ofPoly (.of 0 * .of 1) ![s, Term.var (Sum.inr i)], fun 𝕌 _ _ δ x => ?_⟩
    rw [realize_ofPoly, map_mul, map_mul, FreeCommRing.lift_of, FreeCommRing.lift_of, aeval_X,
      ← hs 𝕌 δ]
    rfl

/-- **The set of solutions is definable.** Let `D` be a vector field on the affine variety with the
ring of functions `A`, and let `g₁, …, gₙ` generate `A`. There is one formula, with parameters from
`k`, that defines the set of solutions of `D` in every differential field whose constants contain
`k`. -/
theorem exists_formula_solSet (D : Derivation k A A) {n : ℕ} (g : Fin n → A)
    (hg : Algebra.adjoin k (Set.range g) = ⊤) :
    ∃ σ : diffLang.Formula (k ⊕ Fin n), ∀ (𝕌 : Type u) [Field 𝕌] [Algebra k 𝕌]
      (δ : Derivation k 𝕌 𝕌) (p : Fin n → 𝕌),
        letI := diffStructure (δ.restrictScalars ℤ)
        σ.Realize (Sum.elim (algebraMap k 𝕌) p) ↔ p ∈ solSet D δ g := by
  have hsurj : Function.Surjective (aeval g : MvPolynomial (Fin n) k →ₐ[k] A) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, hg]
  -- finitely many relations between the generators
  obtain ⟨s, hs⟩ : (RingHom.ker (aeval g : MvPolynomial (Fin n) k →ₐ[k] A).toRingHom).FG :=
    IsNoetherian.noetherian _
  choose t ht using exists_term_aeval.{u} (k := k) (n := n)
  choose r hr using hsurj
  refine ⟨(Formula.iInf fun q : s => (t q).equal (t 0)) ⊓ Formula.iInf fun i : Fin n =>
    (Term.deriv (Term.var (Sum.inr i))).equal (t (r (D (g i)))), fun 𝕌 _ _ δ p => ?_⟩
  let := diffStructure (δ.restrictScalars ℤ)
  have h1 : ((Formula.iInf fun q : s => (t q).equal (t 0)) ⊓ Formula.iInf fun i : Fin n =>
      (Term.deriv (Term.var (Sum.inr i))).equal (t (r (D (g i))))).Realize
        (Sum.elim (algebraMap k 𝕌) p) ↔
      (∀ q ∈ s, aeval p q = 0) ∧ ∀ i, δ (p i) = aeval p (r (D (g i))) := by
    rw [Formula.realize_inf, Formula.realize_iInf, Formula.realize_iInf]
    refine and_congr ⟨fun h q hq => ?_, fun h q => ?_⟩ (forall_congr' fun i => ?_)
    · have h2 := Formula.realize_equal.1 (h ⟨q, hq⟩)
      rwa [ht _ 𝕌 (δ.restrictScalars ℤ), ht _ 𝕌 (δ.restrictScalars ℤ), map_zero] at h2
    · refine Formula.realize_equal.2 ?_
      rw [ht _ 𝕌 (δ.restrictScalars ℤ), ht _ 𝕌 (δ.restrictScalars ℤ), map_zero]
      exact h q q.2
    · refine Formula.realize_equal.trans ?_
      rw [ht _ 𝕌 (δ.restrictScalars ℤ), realize_deriv (δ.restrictScalars ℤ)]
      rfl
  refine h1.trans ⟨fun ⟨h2, h3⟩ => ?_, ?_⟩
  · have h4 : RingHom.ker (aeval g : MvPolynomial (Fin n) k →ₐ[k] A).toRingHom ≤
        RingHom.ker (aeval p : MvPolynomial (Fin n) k →ₐ[k] 𝕌).toRingHom := by
      rw [← hs, Submodule.span_le]
      exact h2
    let a := AlgHom.liftOfSurjective (aeval g : MvPolynomial (Fin n) k →ₐ[k] A)
      (fun x => ⟨r x, hr x⟩) (aeval p) h4
    have ha (q : MvPolynomial (Fin n) k) : a (aeval g q) = aeval p q :=
      AlgHom.liftOfSurjective_apply _ _ _ _ q
    have hag (i : Fin n) : a (g i) = p i := by
      rw [← aeval_X (R := k) g i, ha, aeval_X]
    refine ⟨a, fun f => ?_, (funext hag).symm⟩
    have hf : f ∈ Algebra.adjoin k (Set.range g) := hg ▸ Algebra.mem_top
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [hag, h3, ← ha, hr]
    | algebraMap c => rw [a.commutes, δ.map_algebraMap, D.map_algebraMap, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | mul x y _ _ hx hy =>
      rw [map_mul, δ.leibniz, hx, hy, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, map_mul, map_mul]
  · rintro ⟨a, ha, rfl⟩
    have h2 (q : MvPolynomial (Fin n) k) : aeval (a ∘ g) q = a (aeval g q) :=
      (MvPolynomial.comp_aeval_apply g a q).symm
    refine ⟨fun q hq => ?_, fun i => ?_⟩
    · have h3 : q ∈ RingHom.ker (aeval g : MvPolynomial (Fin n) k →ₐ[k] A).toRingHom :=
        hs ▸ Submodule.subset_span hq
      rw [h2, show aeval g q = 0 from h3, map_zero]
    · rw [h2, hr]
      exact ha (g i)

end Formula

/-! ### Generic solutions satisfy the same formulas -/

section Generic

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω]
  {D : Derivation k F F} {δ : Derivation k Ω Ω} {K : IntermediateField k Ω}

/-- The derivation of the tensor product of two fields with derivations. -/
theorem exists_tensorDerivation {L : Type*} [Field L] [Algebra k L] (d : Derivation k L L)
    (D : Derivation k F F) :
    ∃ d' : Derivation k (L ⊗[k] F) (L ⊗[k] F), ∀ c f, d' (c ⊗ₜ f) = d c ⊗ₜ f + c ⊗ₜ D f := by
  let T : L ⊗[k] F →ₗ[k] L ⊗[k] F :=
    (d : L →ₗ[k] L).rTensor F + (D : F →ₗ[k] F).lTensor L
  have hT : ∀ c f, T (c ⊗ₜ f) = d c ⊗ₜ f + c ⊗ₜ D f := fun c f => rfl
  refine ⟨Derivation.mk' T fun x y => ?_, hT⟩
  induction x using TensorProduct.inductionOn with
  | tmul c f =>
    induction y using TensorProduct.inductionOn with
    | tmul c' f' =>
      simp only [smul_eq_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, hT, d.leibniz,
        D.leibniz, TensorProduct.add_tmul, TensorProduct.tmul_add, mul_comm f' f, mul_comm c' c]
      abel
    | add y z hy hz =>
      rw [mul_add, map_add, hy, hz, map_add, smul_add, add_smul]
      abel
  | add x z hx hz =>
    rw [add_mul, map_add, hx, hz, map_add, add_smul, smul_add]
    abel

/-- **Two generic solutions satisfy the same formulas.** Let `a` and `a'` be solutions of the vector
field `D` in a differentially closed field, and let both be generic over the stable field `K`. Then
they satisfy the same formulas with parameters from `K`. -/
theorem realize_iff_of_generic (hΩ : IsDifferentiallyClosed (δ.restrictScalars ℤ))
    (hK : Stable δ K) {a a' : F →ₐ[k] Ω} (ha : IsSolution D δ a) (ha' : IsSolution D δ a')
    (hg : Generic a K) (hg' : Generic a' K) {ι α : Type*} (φ : diffLang.Formula (ι ⊕ α))
    (c : ι → K) (x : α → F) :
    letI := diffStructure (δ.restrictScalars ℤ)
    φ.Realize (Sum.elim (fun i => (c i : Ω)) (a ∘ x)) ↔
      φ.Realize (Sum.elim (fun i => (c i : Ω)) (a' ∘ x)) := by
  obtain ⟨d, hd⟩ := exists_tensorDerivation hK.deriv D
  have key {b : F →ₐ[k] Ω} (hb : IsSolution D δ b) (P : K ⊗[k] F) :
      δ (tensorEval b K P) = tensorEval b K (d P) := by
    induction P using TensorProduct.inductionOn with
    | tmul c f =>
      rw [hd, map_add, tensorEval_tmul, tensorEval_tmul, tensorEval_tmul, δ.leibniz, hb f,
        smul_eq_mul, smul_eq_mul, add_comm, mul_comm (b f)]
      rfl
    | add P Q hP hQ => rw [map_add, map_add, map_add, map_add, hP, hQ]
  let := diffStructure (δ.restrictScalars ℤ)
  let := diffStructure (d.restrictScalars ℤ)
  have : Ω ⊨ Theory.dcf := (model_dcf _).2 hΩ
  let e {b : F →ₐ[k] Ω} (hb : IsSolution D δ b) (hbg : Generic b K) : K ⊗[k] F ↪[diffLang] Ω :=
    diffEmbedding (d.restrictScalars ℤ) (δ.restrictScalars ℤ) (tensorEval b K).toRingHom
      (tensorEval_injective hbg) (key hb)
  let v : ι ⊕ α → K ⊗[k] F := Sum.elim (fun i => c i ⊗ₜ 1) fun i => 1 ⊗ₜ x i
  have hv {b : F →ₐ[k] Ω} (hb : IsSolution D δ b) (hbg : Generic b K) :
      Sum.elim (fun i => (c i : Ω)) (b ∘ x) = e hb hbg ∘ v := funext fun i => by
    rcases i with i | i
    · refine Eq.symm ((tensorEval_tmul (c i) 1).trans ?_)
      rw [map_one, mul_one]
      rfl
    · exact ((tensorEval_tmul 1 (x i)).trans (one_mul _)).symm
  rw [hv ha hg, hv ha' hg']
  exact Theory.hasQuantifierElimination_dcf.{0}.realize_comp_iff_realize_comp _ _ φ v

variable {A : Subalgebra k F} [IsFractionRing A F]

/-- An injective solution of a vector field on the algebra `A` extends to a solution on the field of
fractions of `A`. -/
theorem exists_isSolution_of_injective {DA : Derivation k A A} (hDA : ∀ f : A, (DA f : F) = D f)
    {a : A →ₐ[k] Ω} (ha : ∀ f, δ (a f) = a (DA f)) (hinj : Function.Injective a) :
    ∃ a' : F →ₐ[k] Ω, IsSolution D δ a' ∧ ∀ f : A, a' f = a f := by
  have hinj' : Function.Injective a.toRingHom := hinj
  refine ⟨IsFractionRing.liftAlgHom hinj, fun z => ?_, fun f => ?_⟩
  · exact DCF.deriv_lift (δ := DA.restrictScalars ℤ) (δ' := D.restrictScalars ℤ)
      (δM := δ.restrictScalars ℤ) (fun f => (hDA f).symm) hinj' ha z
  · exact IsFractionRing.lift_algebraMap hinj' f

/-- If a homomorphism from the field of fractions of `A` maps the generators of the algebra `A` to
elements of the field `K`, then all its values are in `K`. -/
theorem fieldRange_le_of_adjoin_eq_top {ι : Type*} {g : ι → A}
    (hg : Algebra.adjoin k (Set.range g) = ⊤) {a : F →ₐ[k] Ω} (h : ∀ i, a (g i) ∈ K) :
    a.fieldRange ≤ K := by
  have h1 (f : A) : a f ∈ K := by
    have hf : f ∈ Algebra.adjoin k (Set.range g) := hg ▸ Algebra.mem_top
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h i
    | algebraMap c =>
      rw [show ((algebraMap k A c : A) : F) = algebraMap k F c from rfl, a.commutes]
      exact K.algebraMap_mem c
    | add x y _ _ hx hy => exact (map_add a (x : F) y).symm ▸ K.add_mem hx hy
    | mul x y _ _ hx hy => exact (map_mul a (x : F) y).symm ▸ K.mul_mem hx hy
  rintro _ ⟨z, rfl⟩
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  change a (_ / _) ∈ K
  rw [map_div₀]
  exact K.div_mem (h1 x) (h1 y)

end Generic

end P0117
