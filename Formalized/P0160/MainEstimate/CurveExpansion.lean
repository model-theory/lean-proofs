module

public import Formalized.P0160.CurveModel
public import Formalized.P0160.GenericPoint
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The expansion of functions at a generic point of a curve

Let `T` be an algebraically closed subfield of a field `L`, and let `(t, z)` be a generic point of
a plane curve `G = 0` over `T`, with coordinates in a subfield `A` of `L`, such that `∂G/∂Y` does
not vanish at `(t, z)`. By Hensel's lemma there is a power series `ẑ` over `A` with the constant
coefficient `z` such that `(t + X, ẑ)` is a point of the curve. The functions `t ^ i * z ^ j`, for
`j < deg G`, become the power series `(t + X) ^ i * ẑ ^ j`, and these power series are linearly
independent over the whole field `L` (`P0160.exists_expansion`), because `T` is algebraically
closed. So finitely many coefficients determine a linear combination of finitely many of them
(`P0160.exists_coeff_bound`).
-/

@[expose] public section

open Polynomial PowerSeries

namespace P0160

variable {L : Type*} [Field L]

/-- The value of a polynomial in two variables, in a commutative ring. -/
theorem aevalAeval_eq_eval₂_of_commRing {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]
    (x y : E) (p : Polynomial (Polynomial R)) :
    aevalAeval x y p = eval₂ (aeval x : Polynomial R →ₐ[R] E).toRingHom y p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rfl

/-- The power series `t + X` is transcendental over the constants. -/
theorem transcendental_C_add_X (t : L) :
    Transcendental L (PowerSeries.C t + PowerSeries.X : L⟦X⟧) := by
  rw [transcendental_iff]
  intro p hp
  have h1 (q : L[X]) : aeval (PowerSeries.C t + PowerSeries.X : L⟦X⟧) q =
      ((q.comp (Polynomial.C t + Polynomial.X) : L[X]) : L⟦X⟧) := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, hp, hq, Polynomial.add_comp, Polynomial.coe_add]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Polynomial.monomial_comp, Polynomial.coe_mul,
        Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_C,
        Polynomial.coe_X]
      rfl
  rw [h1, Polynomial.coe_eq_zero_iff] at hp
  have h2 := congrArg (fun q : L[X] => q.comp (Polynomial.X - Polynomial.C t)) hp
  simpa [Polynomial.comp_assoc] using h2

/-- Let `(x, ζ)` be a point of a curve over the algebraically closed field `T`, with coordinates in
a ring that contains the field `L`, where `x` is transcendental over `L`. If products of powers of
`x` and `ζ` are linearly independent over `T`, then they are linearly independent over `L`. -/
theorem linearIndependent_of_expansion {T : Subfield L} [IsAlgClosed T] (𝔽 : Type*) [Field 𝔽]
    [Algebra L 𝔽] (ι : L⟦X⟧ →ₐ[L] 𝔽) (hι : Function.Injective ι) {x ζ : L⟦X⟧}
    (hx : Transcendental L x)
    {G : Polynomial (Polynomial T)} (hG : G.Monic) (hζG : aevalAeval x ζ G = 0) {δ : ℕ}
    (h1 : LinearIndependent T fun ν : ℕ × Fin δ => x ^ ν.1 * ζ ^ (ν.2 : ℕ)) :
    LinearIndependent L fun ν : ℕ × Fin δ => x ^ ν.1 * ζ ^ (ν.2 : ℕ) := by
  let v : ℕ × Fin δ → L⟦X⟧ := fun ν => x ^ ν.1 * ζ ^ (ν.2 : ℕ)
  have hT (c : T) : algebraMap T 𝔽 c = algebraMap L 𝔽 c := rfl
  have := IsScalarTower.of_algebraMap_eq (R := T) (S := L) (A := 𝔽) hT
  have hL : Function.Injective (IsScalarTower.toAlgHom T L 𝔽) :=
    FaithfulSMul.algebraMap_injective L 𝔽
  let B : Subalgebra T 𝔽 := (IsScalarTower.toAlgHom T L 𝔽).range
  have hxB : Transcendental B (ι x) := by
    intro h
    let E : L ≃ₐ[T] B := AlgEquiv.ofInjective (IsScalarTower.toAlgHom T L 𝔽) hL
    have h2 : IsAlgebraic L (ι x) := by
      refine h.ringHom_of_comp_eq E.symm.toRingEquiv.toRingHom (RingHom.id 𝔽)
        E.symm.injective (RingHom.ext fun c => ?_)
      exact congrArg Subtype.val (E.apply_symm_apply c)
    exact hx ((isAlgebraic_algHom_iff ι hι).1 h2)
  have hzB : IsIntegral (Algebra.adjoin T {ι x}) (ι ζ) := by
    let g : Polynomial T →+* Algebra.adjoin T {ι x} :=
      (aeval (⟨ι x, Algebra.subset_adjoin (Set.mem_singleton _)⟩ :
        Algebra.adjoin T {ι x})).toRingHom
    refine ⟨G.map g, hG.map g, ?_⟩
    have h2 := congrArg ι.toRingHom hζG
    rw [aevalAeval_eq_eval₂_of_commRing, Polynomial.hom_eval₂, map_zero] at h2
    rw [Polynomial.eval₂_map, ← h2]
    congr 1
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · have h3 : ι (algebraMap T L⟦X⟧ c) = algebraMap T 𝔽 c := by
        rw [PowerSeries.algebraMap_apply, hT]
        exact ι.commutes _
      simp [g]
    · simp [g]
  have h2 := linearIndependent_of_transcendental B hxB hzB (v := ι ∘ v) (fun ν => ?_) ?_
  · refine linearIndependent_iff'.2 fun s c hc ν hν => ?_
    have h3 := linearIndependent_iff'.1 h2 s
      (fun ν => (⟨algebraMap L 𝔽 (c ν), ⟨c ν, rfl⟩⟩ : B)) ?_ ν hν
    · exact hL ((congrArg Subtype.val h3).trans (map_zero _).symm)
    · have h4 := congrArg ι hc
      rw [map_sum, map_zero] at h4
      rw [← h4]
      refine Finset.sum_congr rfl fun ν _ => ?_
      change algebraMap L 𝔽 (c ν) * ι (v ν) = ι (c ν • v ν)
      rw [map_smul, Algebra.smul_def]
  · have h3 : ι (v ν) = ι x ^ ν.1 * ι ζ ^ (ν.2 : ℕ) := by rw [map_mul, map_pow, map_pow]
    rw [Function.comp_apply, h3]
    exact mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) _)
      (pow_mem (Algebra.subset_adjoin (by simp)) _)
  · refine linearIndependent_iff'.2 fun s c hc => linearIndependent_iff'.1 h1 s c (hι ?_)
    rw [map_sum, map_zero, ← hc]
    exact Finset.sum_congr rfl fun ν _ => map_smul ι (c ν : L) (v ν)

/-- **The expansion at a generic point.** See the explanation at the head of the file. -/
theorem exists_expansion {T A : Subfield L} (hTA : T ≤ A) [IsAlgClosed T] {t z : L} (ht : t ∈ A)
    (hz : z ∈ A) {G : Polynomial (Polynomial T)} (hG : G.Monic) (hGz : aevalAeval t z G = 0)
    (hGz' : aevalAeval t z (derivative G) ≠ 0) {δ : ℕ}
    (hli : LinearIndependent T fun ν : ℕ × Fin δ => t ^ ν.1 * z ^ (ν.2 : ℕ)) :
    ∃ ζ : L⟦X⟧, constantCoeff ζ = z ∧ (∀ m, PowerSeries.coeff m ζ ∈ A) ∧
      aevalAeval (PowerSeries.C t + PowerSeries.X) ζ G = 0 ∧
        LinearIndependent L fun ν : ℕ × Fin δ =>
          (PowerSeries.C t + PowerSeries.X : L⟦X⟧) ^ ν.1 * ζ ^ (ν.2 : ℕ) := by
  let tA : A := ⟨t, ht⟩
  let zA : A := ⟨z, hz⟩
  let φ : Polynomial T →+* A⟦X⟧ := eval₂RingHom (PowerSeries.C.comp (Subfield.inclusion hTA))
    (PowerSeries.C tA + PowerSeries.X)
  have hφ {R : Type _} [CommRing R] [Algebra T R] (ψ : A⟦X⟧ →+* R)
      (hψ : ∀ c : T, ψ (PowerSeries.C (Subfield.inclusion hTA c)) = algebraMap T R c) (a : A⟦X⟧)
      (F : Polynomial (Polynomial T)) : ψ ((F.map φ).eval a) =
        aevalAeval (ψ (PowerSeries.C tA + PowerSeries.X)) (ψ a) F := by
    rw [aevalAeval_eq_eval₂_of_commRing, Polynomial.eval_map, Polynomial.hom_eval₂]
    congr 1
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simpa [φ] using hψ c
    · simp [φ]
  -- a zero modulo `X`
  have hroot (F : Polynomial (Polynomial T)) :
      ((constantCoeff ((F.map φ).eval (PowerSeries.C zA)) : A) : L) = aevalAeval t z F := by
    have h1 := hφ (A.subtype.comp constantCoeff) (fun c => by simp; rfl) (PowerSeries.C zA) F
    simpa [tA, zA] using h1
  obtain ⟨ζA, hζA, hζz⟩ := HenselianRing.exists_isRoot (I := Ideal.span {(PowerSeries.X : A⟦X⟧)})
    (f := G.map φ) (a₀ := PowerSeries.C zA) (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      exact Subtype.ext ((hroot G).trans hGz)) (by
      refine IsUnit.map _ (PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit fun h => hGz' ?_))
      rw [Polynomial.derivative_map] at h
      rw [← hroot, h]
      rfl)
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero] at hζz
  have hζ0 : constantCoeff (PowerSeries.map A.subtype ζA) = z := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hζz]
    simp [zA]
  have hζG : aevalAeval (PowerSeries.C t + PowerSeries.X) (PowerSeries.map A.subtype ζA) G = 0 := by
    have h1 := hφ (PowerSeries.map A.subtype) (fun c => by
      rw [PowerSeries.map_C, PowerSeries.algebraMap_apply]
      rfl) ζA G
    rw [hζA.eq_zero, map_zero] at h1
    simpa [tA] using h1.symm
  refine ⟨PowerSeries.map A.subtype ζA, hζ0, fun m => ?_, hζG, ?_⟩
  · rw [PowerSeries.coeff_map]
    exact (PowerSeries.coeff m ζA).2
  -- the linear independence, first over `T`
  set x : L⟦X⟧ := PowerSeries.C t + PowerSeries.X with hx
  set ζ : L⟦X⟧ := PowerSeries.map A.subtype ζA
  let v : ℕ × Fin δ → L⟦X⟧ := fun ν => x ^ ν.1 * ζ ^ (ν.2 : ℕ)
  have h1 : LinearIndependent T v := by
    let c₀ : L⟦X⟧ →ₗ[T] L := (PowerSeries.coeff (R := L) 0).restrictScalars T
    refine LinearIndependent.of_comp c₀ ?_
    have h2 : c₀ ∘ v = fun ν : ℕ × Fin δ => t ^ ν.1 * z ^ (ν.2 : ℕ) := by
      funext ν
      change PowerSeries.coeff 0 (x ^ ν.1 * ζ ^ (ν.2 : ℕ)) = _
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_pow, hζ0]
      simp [hx]
    rw [h2]
    exact hli
  exact linearIndependent_of_expansion (FractionRing L⟦X⟧)
    (IsScalarTower.toAlgHom L L⟦X⟧ (FractionRing L⟦X⟧)) (IsFractionRing.injective L⟦X⟧ _)
    (transcendental_C_add_X t) hG hζG h1

/-- Finitely many coefficients determine the linear combinations of finitely many power series. -/
theorem exists_coeff_bound {𝒟 : Type*} [Fintype 𝒟] {f : 𝒟 → L⟦X⟧} (hf : LinearIndependent L f) :
    ∃ s : ℕ, ∀ y : 𝒟 → L, (∀ m ≤ s, ∑ k, PowerSeries.coeff m (f k) * y k = 0) → y = 0 := by
  let N (s : ℕ) : Submodule L (𝒟 → L) :=
    { carrier := {y | ∀ m ≤ s, ∑ k, PowerSeries.coeff m (f k) * y k = 0}
      zero_mem' := fun m _ => by simp
      add_mem' := fun {x y} hx hy m hm => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx m hm, hy m hm, add_zero]
      smul_mem' := fun c x hx m hm => by
        have h1 : ∑ k, PowerSeries.coeff m (f k) * (c • x) k =
            c * ∑ k, PowerSeries.coeff m (f k) * x k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by
            rw [Pi.smul_apply, smul_eq_mul]
            ring
        rw [h1, hx m hm, mul_zero] }
  let N' : ℕ →o (Submodule L (𝒟 → L))ᵒᵈ :=
    ⟨fun s => OrderDual.toDual (N s), fun s s' h y hy m hm => hy m (hm.trans h)⟩
  obtain ⟨s, hs⟩ := IsArtinian.monotone_stabilizes N'
  refine ⟨s, fun y hy => ?_⟩
  have h1 (m : ℕ) : ∑ k, PowerSeries.coeff m (f k) * y k = 0 := by
    have h2 : N s = N (max s m) := hs (max s m) (le_max_left _ _)
    have h3 : y ∈ N (max s m) := h2 ▸ hy
    exact h3 m (le_max_right _ _)
  refine funext (Fintype.linearIndependent_iff.1 hf y (PowerSeries.ext fun m => ?_))
  rw [map_sum, map_zero, ← h1 m]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul, mul_comm]

end P0160
