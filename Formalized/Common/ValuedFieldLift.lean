module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Formalized.Common.ValuedFieldZeros
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Points that are congruent modulo the maximal ideal of a valuation ring

Let `K` be an algebraically closed field and let `O ≠ K` be a valuation ring of `K`. Let `F` be a
field with two homomorphisms `g` and `g'` to `K` that agree modulo the maximal ideal of `O`: if
`g x` belongs to `O`, then `g' x` is congruent to `g x`. The main theorem
(`ValuationSubring.exists_eval₂_eq_zero_of_congr`) says that every point `b` with coordinates in `O`
is congruent to a point `z` that satisfies the polynomial relations over `F` that hold for `b`,
where the coefficients are mapped to `K` by `g` for the point `b` and by `g'` for the point `z`.

For the proof let `R` be the valuation ring of `F` that belongs to `O` and `g`. The ring `O` is
torsion-free, so flat, over `R`. Therefore the tensor product of two copies of `O` over `R`, where
`R` acts by `g` on the first copy and by `g'` on the second copy, is torsion-free over the second
copy. So the theorem on zeros of torsion-free families
(`ValuationSubring.exists_aeval_eq_zero_of_ringHom`) can be applied.
-/

@[expose] public section

open IsLocalRing

universe u

namespace ValuationSubring

variable {K : Type u} [Field K] [IsAlgClosed K] {O : ValuationSubring K}

open scoped TensorProduct in
/-- **Zeros of a flat family.** Let `R` be a ring and `B` a flat algebra over `R`. Let `f` be a
homomorphism from `R` to `O`, and let `r` be a homomorphism from `B` to the residue field of `O`
that is compatible with `f`. Let `b` be a point with coordinates in `B`, and let `w` be a point with
coordinates in `O` and with the residues `r (b i)`. Then there is a point `z` with coordinates in
`K` that is congruent to `w` modulo the maximal ideal and satisfies all polynomial relations over
`R` that hold for `b`. -/
theorem exists_eval₂_eq_zero_of_flat (hO : O ≠ ⊤) {R B : Type*} [CommRing R] [CommRing B]
    (f : R →+* O) (g : R →+* B) (hg : letI := g.toAlgebra; Module.Flat R B)
    (r : B →+* ResidueField O)
    (h : ∀ x, r (g x) = residue O (f x)) {σ : Type} [Finite σ] (b : σ → B) (w : σ → O)
    (hw : ∀ i, residue O (w i) = r (b i)) :
    ∃ z : σ → K, (∀ i, O.valuation (z i - w i) < 1) ∧
      ∀ H : MvPolynomial σ R, MvPolynomial.eval₂ g b H = 0 →
        MvPolynomial.eval₂ ((algebraMap O K).comp f) z H = 0 := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := ((residue O).comp f).toAlgebra
  have : Module.Flat R B := hg
  let r₁ : O →ₐ[R] ResidueField O := { residue O with commutes' := fun x => rfl }
  let r₂ : B →ₐ[R] ResidueField O := { r with commutes' := fun x => h x }
  let Θ : MvPolynomial σ O →+* O ⊗[R] B := MvPolynomial.eval₂Hom
    (Algebra.TensorProduct.includeLeftRingHom) fun i => 1 ⊗ₜ b i
  let χ : O ⊗[R] B →ₐ[R] ResidueField O := Algebra.TensorProduct.productMap r₁ r₂
  have hχ (H) : χ (Θ H) = residue O (MvPolynomial.eval w H) := by
    have h₁ : (χ : O ⊗[R] B →+* _).comp Θ = (residue O).comp (MvPolynomial.eval w) :=
      MvPolynomial.ringHom_ext (fun a => by simp [Θ, χ, r₁, r₂]) fun i => by
        simp [Θ, χ, r₁, r₂, hw]
    exact DFunLike.congr_fun h₁ H
  have htf (a : O) (s : O ⊗[R] B) (has : Θ (MvPolynomial.C a) * s = 0) : a = 0 ∨ s = 0 := by
    have h₁ : Θ (MvPolynomial.C a) = a • (1 : O ⊗[R] B) := by
      simp [Θ, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
    rw [h₁, smul_mul_assoc, one_mul] at has
    exact smul_eq_zero.1 has
  have h₁ (H : MvPolynomial σ R) :
      Θ (MvPolynomial.map f H) = 1 ⊗ₜ MvPolynomial.eval₂ g b H := by
    have h₂ : Θ.comp (MvPolynomial.map f) = (Algebra.TensorProduct.includeRight :
        B →ₐ[R] O ⊗[R] B).toRingHom.comp (MvPolynomial.eval₂Hom g b) :=
      MvPolynomial.ringHom_ext (fun a => ?_) fun i => by simp [Θ]
    · exact DFunLike.congr_fun h₂ H
    · have h₃ : (f a) ⊗ₜ[R] (1 : B) = (1 : O) ⊗ₜ[R] (g a) :=
        Algebra.TensorProduct.tmul_one_eq_one_tmul a
      simpa [Θ] using h₃
  obtain ⟨z, hz, hz₀, -⟩ := O.exists_aeval_eq_zero_of_ringHom hO Θ χ.toRingHom w hχ htf 1
    (by simp)
  refine ⟨z, hz, fun H hH => ?_⟩
  have h₂ := hz₀ _ (by rw [h₁, hH, TensorProduct.tmul_zero])
  rwa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h₂

/-- **Congruent points with corresponding relations.** Let `g` and `g'` be homomorphisms from a
field `F` to `K` that agree modulo the maximal ideal of `O`. Then every point `b` with coordinates
in `O` is congruent to a point `z` with the following property: if `H` is a polynomial over `F` that
vanishes at `b`, where the coefficients are mapped to `K` by `g`, then `H` vanishes at `z`, where
the coefficients are mapped to `K` by `g'`. -/
theorem exists_eval₂_eq_zero_of_congr (hO : O ≠ ⊤) {F : Type*} [Field F] (g g' : F →+* K)
    (hg : ∀ x, g x ∈ O → O.valuation (g' x - g x) < 1) {σ : Type} [Finite σ] {b : σ → K}
    (hb : ∀ i, b i ∈ O) :
    ∃ z : σ → K, (∀ i, O.valuation (z i - b i) < 1) ∧
      ∀ H : MvPolynomial σ F, MvPolynomial.eval₂ g b H = 0 → MvPolynomial.eval₂ g' z H = 0 := by
  -- the valuation ring of `F`, with two homomorphisms to `O`
  let R : ValuationSubring F := O.comap g
  have hR (x : R) : g' x ∈ O := by
    have h₁ : g' x - g x ∈ O := (O.valuation_le_one_iff _).1 (hg x x.2).le
    simpa using O.add_mem _ _ h₁ x.2
  let γ : R →+* O := (g.comp R.subtype).codRestrict O.toSubring fun x => x.2
  let φ : R →+* O := (g'.comp R.subtype).codRestrict O.toSubring hR
  have hγ : Function.Injective γ := fun x y h => Subtype.ext (g.injective (congrArg Subtype.val h))
  let := γ.toAlgebra
  have hflat : Module.Flat R O := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
      ← Submodule.isTorsionFree_iff_torsion_eq_bot]
    refine ⟨fun x hx y y' h => ?_⟩
    have h₁ : γ x * y = γ x * y' := h
    exact mul_left_cancel₀ ((map_ne_zero_iff γ hγ).2 hx.ne_zero) h₁
  have hres (x : R) : residue O (γ x) = residue O (φ x) := by
    have h₁ : φ x - γ x ∈ maximalIdeal O := (O.valuation_lt_one_iff _).2 (hg x x.2)
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← neg_mem_iff, neg_sub]
    exact h₁
  obtain ⟨z, hz, hz₀⟩ := exists_eval₂_eq_zero_of_flat hO φ γ hflat (residue O) hres
    (fun i => ⟨b i, hb i⟩) (fun i => ⟨b i, hb i⟩) fun i => rfl
  refine ⟨z, hz, fun H hH => ?_⟩
  -- multiply `H` with an element of `R` such that the coefficients belong to `R`
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) H.support
    fun m => H.coeff m
  have hc₀ : (c : F) ≠ 0 := fun h => nonZeroDivisors.ne_zero c.2 (Subtype.ext h)
  obtain ⟨H', hH'⟩ : MvPolynomial.C (c : F) * H ∈
      Set.range (MvPolynomial.map (σ := σ) (algebraMap R F)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨m, hm, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    rw [MvPolynomial.coeff_C_mul]
    refine hc m (MvPolynomial.mem_support_iff.2 fun h => ?_)
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, h, mul_zero] at hm
    exact hm rfl
  have h₁ : MvPolynomial.eval₂ γ (fun i => ⟨b i, hb i⟩) H' = 0 := by
    refine Subtype.ext ?_
    have h₂ : O.subtype (MvPolynomial.eval₂ γ (fun i => ⟨b i, hb i⟩) H') =
        MvPolynomial.eval₂ g b (MvPolynomial.map (algebraMap R F) H') := by
      rw [MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂]
      rfl
    refine h₂.trans ?_
    rw [hH', MvPolynomial.eval₂_mul, hH, mul_zero]
    rfl
  have h₂ : MvPolynomial.eval₂ g' z (MvPolynomial.C (c : F) * H) = 0 := by
    rw [← hH', MvPolynomial.eval₂_map]
    exact hz₀ H' h₁
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C] at h₂
  exact (mul_eq_zero.1 h₂).resolve_left ((map_ne_zero g').2 hc₀)

end ValuationSubring
