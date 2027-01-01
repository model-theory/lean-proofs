module

public import Formalized.P0117.Curves
import Formalized.Common.DCF.Existence
import Formalized.P0117.GenericConstants
import Formalized.P0117.ZeroCurve.GenericType
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# P0117: finitely many invariant curves, for all algebraically closed fields

The theorem `P0117.finite_stable_primes` says that a vector field on a suitable affine surface over
an *uncountable* algebraically closed field `k` of characteristic zero has only finitely many
invariant curves if it has no nonconstant rational first integrals. This file removes the condition
that `k` is uncountable.

* `P0117.finite_stable_primes_of_isAlgClosed`: the theorem for every algebraically closed field of
  characteristic zero.

## The proof

Let `F` be the field of rational functions on the surface, let `w` be the vector field, and let `K`
be an uncountable algebraically closed extension of `k`. Let `L` be the field of fractions of the
tensor product of `K` and `F` over `k`. This tensor product is a domain because `k` is algebraically
closed, and `w` extends to a derivation of `L` over `K`.

* All constants of `L` are in `K` (`P0117.Curves.mem_range_of_deriv_eq_zero`). So the theorem for
  uncountable fields applies to `K` and `L`.
* Let `P` be an invariant prime ideal of the ring `A` of functions on the affine surface. The ring
  of functions after the extension of the base field is the tensor product of `K` and `A`. The
  tensor product of `K` and `A ⧸ P` is a domain, too. So there is an invariant prime ideal of the
  larger ring whose intersection with `A` is `P` (`P0117.Curves.exists_isPrime_extension`).
  Therefore different invariant curves remain different.
-/

@[expose] public section

open scoped TensorProduct

namespace P0117.Curves

universe u v

/-- Every field of characteristic zero has an uncountable algebraically closed extension. -/
theorem exists_uncountable_isAlgClosed (k : Type u) [Field k] [CharZero k] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K), IsAlgClosed K ∧ CharZero K ∧ Uncountable K := by
  let K := AlgebraicClosure (FractionRing (MvPolynomial ℝ k))
  have h1 : Function.Injective fun r : ℝ =>
      algebraMap (FractionRing (MvPolynomial ℝ k)) K (algebraMap _ _ (MvPolynomial.X r)) :=
    (algebraMap (FractionRing (MvPolynomial ℝ k)) K).injective.comp
      ((IsFractionRing.injective (MvPolynomial ℝ k) _).comp (MvPolynomial.X_injective))
  exact ⟨K, inferInstance, inferInstance, inferInstance,
    charZero_of_injective_algebraMap (algebraMap k K).injective, h1.uncountable⟩

section Extension

variable {k : Type v} {K F L : Type*} [Field k] [Field K] [Field F] [Field L] [Algebra k K]
  [Algebra k F] [Algebra k L] [Algebra K L] [IsScalarTower k K L] {a : F →ₐ[k] L}

/-- The homomorphism from `K ⊗ F` to `L` that is given by the embedding of `K` and the embedding `a`
of `F`. -/
noncomputable abbrev prodHom (K : Type*) {R : Type*} [CommRing R] [Algebra k R] [Field K]
    [Algebra k K] [Algebra K L] [IsScalarTower k K L] (a : R →ₐ[k] L) : K ⊗[k] R →ₐ[K] L :=
  Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K L) a

theorem prodHom_tmul {R : Type*} [CommRing R] [Algebra k R] {a : R →ₐ[k] L} (c : K) (f : R) :
    prodHom K a (c ⊗ₜ f) = algebraMap K L c * a f :=
  Algebra.TensorProduct.lift_tmul _ _ _ c f

/-- Elements of `F` that are algebraically independent over `k` are algebraically independent over
`K` in the extension. -/
theorem algebraicIndependent_comp (ha : Function.Injective (prodHom K a)) {ι : Type*} {x : ι → F}
    (hx : AlgebraicIndependent k x) : AlgebraicIndependent K (a ∘ x) := by
  have h1 : Function.Injective (Algebra.TensorProduct.map (AlgHom.id K K) (MvPolynomial.aeval x) :
      K ⊗[k] MvPolynomial ι k →ₐ[K] K ⊗[k] F) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := K) (MvPolynomial.aeval x).toLinearMap hx
  have h2 : (MvPolynomial.aeval (a ∘ x) : MvPolynomial ι K →ₐ[K] L) =
      ((prodHom K a).comp (Algebra.TensorProduct.map (AlgHom.id K K) (MvPolynomial.aeval x))).comp
        (MvPolynomial.algebraTensorAlgEquiv k K).symm.toAlgHom := by
    refine MvPolynomial.algHom_ext fun i => ?_
    change MvPolynomial.aeval (a ∘ x) (MvPolynomial.X i) = prodHom K a
      (Algebra.TensorProduct.map (AlgHom.id K K) (MvPolynomial.aeval x)
        ((MvPolynomial.algebraTensorAlgEquiv k K).symm (MvPolynomial.X i)))
    rw [MvPolynomial.aeval_X, MvPolynomial.algebraTensorAlgEquiv_symm_X,
      Algebra.TensorProduct.map_tmul, prodHom_tmul, map_one, map_one, one_mul, MvPolynomial.aeval_X]
    rfl
  change Function.Injective (MvPolynomial.aeval (a ∘ x) : MvPolynomial ι K →ₐ[K] L)
  rw [h2]
  exact (ha.comp h1).comp (MvPolynomial.algebraTensorAlgEquiv k K).symm.injective

/-- **Constants of the extension.** If all constants of `F` are in `k`, then all constants of the
field of fractions of `K ⊗ F` are in `K`. -/
theorem mem_range_of_deriv_eq_zero
    (hfrac : ∀ z : L, ∃ P Q : K ⊗[k] F, Q ≠ 0 ∧ z * prodHom K a Q = prodHom K a P)
    {w : Derivation k F F} {δ : Derivation K L L} (hδ : ∀ f, δ (a f) = a (w f))
    (hw : ∀ f, w f = 0 → f ∈ (algebraMap k F).range) {z : L} (hz : δ z = 0) :
    z ∈ (algebraMap K L).range := by
  classical
  let b := Module.Basis.ofVectorSpace k F
  let B := Algebra.TensorProduct.basis K b
  let C := constants (δ.restrictScalars k)
  have hgen : Generic a C := IsSolution.generic_constants (D := w) hδ hw
  have hC := linearIndependent_iff'.1 (hgen.linearIndependent b.linearIndependent)
  obtain ⟨P, Q, hQ, hPQ⟩ := hfrac z
  let s := (B.repr P).support ∪ (B.repr Q).support
  have hsum (R : K ⊗[k] F) (hR : (B.repr R).support ⊆ s) :
      prodHom K a R = ∑ i ∈ s, algebraMap K L (B.repr R i) * a (b i) := by
    conv_lhs => rw [← B.linearCombination_repr R, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hR (fun i c => c • B i) (fun i _ => zero_smul K _), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Algebra.TensorProduct.basis_apply, prodHom_tmul, map_one, one_mul,
      Algebra.smul_def]
  have hmem (c : K) : algebraMap K L c ∈ C := δ.map_algebraMap c
  obtain ⟨i, hi⟩ : ∃ i, B.repr Q i ≠ 0 := by
    by_contra! h
    exact hQ (B.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  have h1 := hC s (fun i => ⟨z * algebraMap K L (B.repr Q i) - algebraMap K L (B.repr P i),
    sub_mem (mul_mem hz (hmem _)) (hmem _)⟩) (by
      have h2 : ∑ i ∈ s, (z * algebraMap K L (B.repr Q i) - algebraMap K L (B.repr P i)) * a (b i) =
          0 := by
        simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc]
        rw [← Finset.mul_sum, ← hsum Q Finset.subset_union_right,
          ← hsum P Finset.subset_union_left, hPQ, sub_self]
      exact h2) i (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 hi))
  have h3 : z * algebraMap K L (B.repr Q i) = algebraMap K L (B.repr P i) :=
    sub_eq_zero.1 (congrArg Subtype.val h1)
  refine ⟨B.repr P i / B.repr Q i, ?_⟩
  rw [map_div₀, ← h3, mul_div_assoc, div_self, mul_one]
  exact fun h => hi ((algebraMap K L).injective (h.trans (map_zero _).symm))

/-- If `x`, `y` and `θ` generate the field `F` over `k`, then their images generate the field of
fractions of `K ⊗ F` over `K`. -/
theorem adjoin_eq_top (hfrac : ∀ z : L, ∃ P Q : K ⊗[k] F, Q ≠ 0 ∧ z * prodHom K a Q = prodHom K a P)
    (ha : Function.Injective (prodHom K a)) {x y θ : F}
    (gen : IntermediateField.adjoin k {x, y, θ} = ⊤) :
    IntermediateField.adjoin K {a x, a y, a θ} = ⊤ := by
  set E := IntermediateField.adjoin K {a x, a y, a θ} with hE
  have h1 : IntermediateField.adjoin k {x, y, θ} ≤ (E.restrictScalars k).comap a := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (rfl | rfl | rfl) <;>
      exact IntermediateField.subset_adjoin K _ (by simp)
  have h2 (P : K ⊗[k] F) : prodHom K a P ∈ E := by
    induction P using TensorProduct.inductionOn with
    | tmul c f =>
      rw [prodHom_tmul]
      exact mul_mem (E.algebraMap_mem c) (h1 (gen ▸ IntermediateField.mem_top))
    | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨P, Q, hQ, hz⟩ := hfrac z
  have hQ' : prodHom K a Q ≠ 0 := fun h => hQ (ha (h.trans (map_zero _).symm))
  rw [eq_div_of_mul_eq hQ' hz]
  exact div_mem (h2 P) (h2 Q)

/-! ### Invariant prime ideals of the extension -/

theorem map_mem_adjoin {s : Set F} {f : F} (hf : f ∈ Algebra.adjoin k s) :
    a f ∈ Algebra.adjoin K (a '' s) := by
  have h : Algebra.adjoin k s ≤ ((Algebra.adjoin K (a '' s)).restrictScalars k).comap a :=
    Algebra.adjoin_le fun x hx => Algebra.subset_adjoin ⟨x, hx, rfl⟩
  exact h hf

theorem deriv_mem_adjoin {w : Derivation k F F} {δ : Derivation K L L}
    (hδ : ∀ f, δ (a f) = a (w f)) {s : Set F}
    (hw : ∀ f ∈ Algebra.adjoin k s, w f ∈ Algebra.adjoin k s) {z : L}
    (hz : z ∈ Algebra.adjoin K (a '' s)) : δ z ∈ Algebra.adjoin K (a '' s) := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    rw [hδ]
    exact map_mem_adjoin (hw f (Algebra.subset_adjoin hf))
  | algebraMap c => rw [δ.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [δ.leibniz]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

/-- The ring `K[a(s)]` is the tensor product of `K` and `k[s]`. -/
theorem exists_algEquiv_adjoin (ha : Function.Injective (prodHom K a)) (s : Set F) :
    ∃ e : K ⊗[k] Algebra.adjoin k s ≃ₐ[K] Algebra.adjoin K (a '' s),
      ∀ c f, (e (c ⊗ₜ f) : L) = algebraMap K L c * a f := by
  let A := Algebra.adjoin k s
  let e : K ⊗[k] A →ₐ[K] L := prodHom K (a.comp A.val)
  have he (c : K) (f : A) : e (c ⊗ₜ f) = algebraMap K L c * a f := prodHom_tmul c f
  have h1 : Function.Injective e := by
    have h2 : Function.Injective (A.val.toLinearMap.lTensor K) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := K) A.val.toLinearMap
        Subtype.val_injective
    have h3 (z : K ⊗[k] A) : e z = prodHom K a (A.val.toLinearMap.lTensor K z) := by
      induction z using TensorProduct.inductionOn with
      | tmul c f => rw [he, LinearMap.lTensor_tmul, prodHom_tmul]; rfl
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    intro x y hxy
    rw [h3, h3] at hxy
    exact h2 (ha hxy)
  have h2 : e.range = Algebra.adjoin K (a '' s) := by
    refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | tmul c f =>
        change e (c ⊗ₜ f) ∈ _
        rw [he]
        exact mul_mem (Subalgebra.algebraMap_mem _ c) (map_mem_adjoin f.2)
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    · rintro _ ⟨f, hf, rfl⟩
      exact ⟨1 ⊗ₜ ⟨f, Algebra.subset_adjoin hf⟩, by
        change e _ = _
        rw [he, map_one, one_mul]⟩
  exact ⟨(AlgEquiv.ofInjective e h1).trans (Subalgebra.equivOfEq _ _ h2), he⟩

omit [Field F] [Algebra k F] [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L] in
/-- Let `k` be algebraically closed, and let `P` be a prime ideal of the algebra `A` that is
invariant under the linear map `w`. The elements of `P` generate a prime ideal of `K ⊗ A`, which is
invariant and has the intersection `P` with `A`. -/
theorem exists_isPrime_tensorProduct [IsAlgClosed k] {A : Type*} [CommRing A] [Algebra k A]
    (w : A →ₗ[k] A) (P : Ideal A) [P.IsPrime] (hP : ∀ f ∈ P, w f ∈ P) :
    ∃ Q : Ideal (K ⊗[k] A), Q.IsPrime ∧ (∀ z ∈ Q, w.lTensor K z ∈ Q) ∧
      ∀ f, (1 : K) ⊗ₜ[k] f ∈ Q ↔ f ∈ P := by
  let π : K ⊗[k] A →ₐ[K] K ⊗[k] (A ⧸ P) :=
    Algebra.TensorProduct.map (AlgHom.id K K) (Ideal.Quotient.mkₐ k P)
  let wP : (A ⧸ P) →ₗ[k] (A ⧸ P) :=
    Submodule.mapQ (P.restrictScalars k) (P.restrictScalars k) w hP
  have hπ (z : K ⊗[k] A) : π (w.lTensor K z) = wP.lTensor K (π z) := by
    induction z using TensorProduct.inductionOn with
    | tmul c f => rfl
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  refine ⟨RingHom.ker π.toRingHom, RingHom.ker_isPrime _, fun z hz => ?_, fun f => ?_⟩
  · change π _ = 0
    rw [hπ, show π z = 0 from hz, map_zero]
  · change π _ = 0 ↔ _
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h1 : Function.Injective (Algebra.TensorProduct.includeRight : (A ⧸ P) →ₐ[k] K ⊗[k] _) :=
      Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
    have h2 : π (1 ⊗ₜ f) = Algebra.TensorProduct.includeRight (Ideal.Quotient.mk P f) := rfl
    rw [h2]
    exact map_eq_zero_iff _ h1

/-- **Extension of invariant primes.** Let `k` be algebraically closed. For every invariant prime
ideal `P` of `k[s]` there is an invariant prime ideal of `K[a(s)]` whose intersection with `k[s]` is
`P`. -/
theorem exists_isPrime_extension [IsAlgClosed k] (ha : Function.Injective (prodHom K a))
    {w : Derivation k F F} {δ : Derivation K L L} (hδ : ∀ f, δ (a f) = a (w f)) {s : Set F}
    (hw : ∀ f ∈ Algebra.adjoin k s, w f ∈ Algebra.adjoin k s) (P : Ideal (Algebra.adjoin k s))
    [P.IsPrime] (hP : ∀ f ∈ P, (⟨w f, hw f f.2⟩ : Algebra.adjoin k s) ∈ P) :
    ∃ P' : Ideal (Algebra.adjoin K (a '' s)), P'.IsPrime ∧
      (∀ z ∈ P', (⟨δ z, deriv_mem_adjoin hδ hw z.2⟩ : Algebra.adjoin K (a '' s)) ∈ P') ∧
        ∀ f : Algebra.adjoin k s,
          (⟨a f, map_mem_adjoin f.2⟩ : Algebra.adjoin K (a '' s)) ∈ P' ↔ f ∈ P := by
  obtain ⟨e, he⟩ := exists_algEquiv_adjoin ha s
  let A := Algebra.adjoin k s
  let wA : A →ₗ[k] A := (restrictDerivation w A hw).toLinearMap
  obtain ⟨Q, hQ, hQw, hQP⟩ := exists_isPrime_tensorProduct (K := K) wA P hP
  have hδe (z : K ⊗[k] A) : δ (e z) = e (wA.lTensor K z) := by
    induction z using TensorProduct.inductionOn with
    | tmul c f =>
      rw [LinearMap.lTensor_tmul, he, he, δ.leibniz, δ.map_algebraMap, smul_zero, add_zero, hδ]
      rfl
    | add x y hx hy =>
      rw [map_add, map_add, map_add, Subalgebra.coe_add, map_add, hx, hy, Subalgebra.coe_add]
  refine ⟨Q.comap e.symm, Ideal.comap_isPrime _ _, fun z hz => ?_, fun f => ?_⟩
  · have h1 : (⟨δ z, deriv_mem_adjoin hδ hw z.2⟩ : Algebra.adjoin K (a '' s)) =
        e (wA.lTensor K (e.symm z)) :=
      Subtype.ext (by rw [← hδe, e.apply_symm_apply])
    change e.symm _ ∈ Q
    rw [h1, e.symm_apply_apply]
    exact hQw _ hz
  · have h1 : (⟨a f, map_mem_adjoin f.2⟩ : Algebra.adjoin K (a '' s)) = e (1 ⊗ₜ f) :=
      Subtype.ext (by rw [he, map_one, one_mul])
    change e.symm _ ∈ Q ↔ _
    rw [h1, e.symm_apply_apply, hQP]

end Extension

end P0117.Curves

namespace P0117

open Curves

variable {k : Type*} {F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Finitely many invariant curves in an affine chart, for all algebraically closed fields.** This
is `P0117.finite_stable_primes` without the hypothesis that the field `k` is uncountable. -/
theorem finite_stable_primes_of_isAlgClosed [IsAlgClosed k] [CharZero k] (w : Derivation k F F)
    (x y θ g₀ : F) (indep : AlgebraicIndependent k ![x, y])
    (gen : IntermediateField.adjoin k {x, y, θ} = ⊤)
    (θ_int : IsIntegral (Algebra.adjoin k {x, y}) θ) (hx : w x = 1)
    (const : ∀ f, w f = 0 → f ∈ (algebraMap k F).range)
    (hg₀ : g₀ ∈ Algebra.adjoin k {x, y}) (hg₀' : g₀ ≠ 0)
    (hA : ∀ f ∈ Algebra.adjoin k {x, y, θ, g₀⁻¹}, w f ∈ Algebra.adjoin k {x, y, θ, g₀⁻¹}) :
    {P : Ideal (Algebra.adjoin k {x, y, θ, g₀⁻¹}) | P.IsPrime ∧ P ≠ ⊥ ∧
      ∀ f ∈ P, (⟨w f, hA f f.2⟩ : Algebra.adjoin k {x, y, θ, g₀⁻¹}) ∈ P}.Finite := by
  obtain ⟨K, _, _, _, _, _⟩ := exists_uncountable_isAlgClosed k
  obtain ⟨L, _, _, _, _, δ₀, a, h0, hδ₀, ha, hfrac⟩ :=
    exists_field_of_tensorProduct (M := K) (0 : Derivation k K K) w
  obtain ⟨δ, hδ⟩ : ∃ δ : Derivation K L L, ∀ f, δ (a f) = a (w f) := by
    obtain ⟨δ, h⟩ := DCF.exists_restrictScalars_eq (k := K) (δ₀.restrictScalars ℤ)
      fun c => (h0 c).trans (map_zero _)
    exact ⟨δ, fun f => (DFunLike.congr_fun h (a f)).trans (hδ₀ f)⟩
  have himage : a '' {x, y} = {a x, a y} := by rw [Set.image_insert_eq, Set.image_singleton]
  -- the finiteness theorem over the field `K`
  have key (S : Set L) (hS : S = {a x, a y, a θ, (a g₀)⁻¹})
      (hA : ∀ f ∈ Algebra.adjoin K S, δ f ∈ Algebra.adjoin K S) :
      {P : Ideal (Algebra.adjoin K S) | P.IsPrime ∧ P ≠ ⊥ ∧
        ∀ f ∈ P, (⟨δ f, hA f f.2⟩ : Algebra.adjoin K S) ∈ P}.Finite := by
    subst hS
    refine finite_stable_primes δ (a x) (a y) (a θ) (a g₀) ?_ ?_ ?_ ?_
      (fun f hf => mem_range_of_deriv_eq_zero hfrac hδ const hf) ?_ ?_ hA
    · have h1 := algebraicIndependent_comp ha indep
      have h2 : a ∘ ![x, y] = ![a x, a y] := by
        ext i
        fin_cases i <;> rfl
      rwa [h2] at h1
    · exact adjoin_eq_top hfrac ha gen
    · rw [← himage]
      refine θ_int.map_of_comp_eq (((a : F →+* L).comp
        (Algebra.adjoin k {x, y}).val.toRingHom).codRestrict (Algebra.adjoin K (a '' {x, y}))
          fun f => map_mem_adjoin f.2) (a : F →+* L) rfl
    · rw [hδ, hx, map_one]
    · rw [← himage]
      exact map_mem_adjoin hg₀
    · exact fun h => hg₀' (a.injective (h.trans (map_zero a).symm))
  have main := key (a '' {x, y, θ, g₀⁻¹}) (by
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
      map_inv₀]) fun f hf => deriv_mem_adjoin hδ hA hf
  -- every invariant prime ideal is the intersection with one of the finitely many ideals over `K`
  let ρ : Algebra.adjoin k {x, y, θ, g₀⁻¹} →+* Algebra.adjoin K (a '' {x, y, θ, g₀⁻¹}) :=
    ((a : F →+* L).comp (Algebra.adjoin k {x, y, θ, g₀⁻¹}).val.toRingHom).codRestrict _
      fun f => map_mem_adjoin f.2
  refine (main.image (Ideal.comap ρ)).subset ?_
  rintro P ⟨hP, hP0, hPw⟩
  obtain ⟨P', hP', hPw', hPP'⟩ := exists_isPrime_extension ha hδ hA P hPw
  refine ⟨P', ⟨hP', ?_, hPw'⟩, Ideal.ext fun f => hPP' f⟩
  rintro rfl
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have h1 := congrArg Subtype.val ((Ideal.mem_bot).1 ((hPP' f).2 hf))
  exact hf0 (Subtype.ext (a.injective (h1.trans (map_zero a).symm)))

end P0117
