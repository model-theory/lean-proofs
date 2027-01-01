module

public import Formalized.P0160.CurveModel
public import Formalized.P0160.GenericPoint

/-!
# Points of a plane curve with a transcendental coordinate

Let `G` be a polynomial in two variables over a field `T` that is monic of degree `D` in the second
variable, and let `x` be a zero of `G` such that the monomials `x 0 ^ a * x 1 ^ b` with `b < D` are
linearly independent over `T`.

* `P0160.linearIndependent_of_transcendental_coordinate`: every other zero of `G` whose first
  coordinate is transcendental over `T` has the same property.
* `P0160.linearIndependent_extend`: if `T` is algebraically closed and the first coordinate is
  transcendental over a larger field `E`, then the monomials are linearly independent over `E`.
-/

@[expose] public section

open MvPolynomial Function

namespace P0160

variable {T L : Type*} [Field T] [Field L] [Algebra T L] {G : MvPolynomial (Fin 2) T} {D : ℕ}
  {x : Fin 2 → L}

/-- The second coordinate of a point of the curve is integral over the first one. -/
theorem isIntegral_coordinate
    (hm : ((Polynomial.Bivariate.equivMvPolynomial T).symm G).Monic) (hx : aeval x G = 0) :
    IsIntegral (Algebra.adjoin T {x 0}) (x 1) := by
  let g : Polynomial T →+* Algebra.adjoin T {x 0} :=
    (Polynomial.aeval (⟨x 0, Algebra.subset_adjoin (Set.mem_singleton _)⟩ :
      Algebra.adjoin T {x 0})).toRingHom
  refine ⟨((Polynomial.Bivariate.equivMvPolynomial T).symm G).map g, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have h1 := aevalAeval_equivMvPolynomial_symm x G
  rw [hx, aevalAeval_eq_eval₂] at h1
  have h2 : (algebraMap (Algebra.adjoin T {x 0}) L).comp g =
      (Polynomial.aeval (x 0) : Polynomial T →ₐ[T] L).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [g]
    · simp [g]
  rw [h2]
  exact h1

/-- All polynomials in the coordinates are integral over the first coordinate. -/
theorem isIntegral_aeval
    (hm : ((Polynomial.Bivariate.equivMvPolynomial T).symm G).Monic) (hx : aeval x G = 0)
    (Φ : MvPolynomial (Fin 2) T) : IsIntegral (Algebra.adjoin T {x 0}) (aeval x Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, IsScalarTower.algebraMap_apply T (Algebra.adjoin T {x 0}) L]
    exact isIntegral_algebraMap
  | add Φ Ψ hΦ hΨ =>
    rw [map_add]
    exact hΦ.add hΨ
  | mul_X Φ k hΦ =>
    rw [map_mul, aeval_X]
    refine hΦ.mul ?_
    fin_cases k
    · exact isIntegral_algebraMap (A := L) (x := (⟨x 0, Algebra.subset_adjoin
        (Set.mem_singleton _)⟩ : Algebra.adjoin T {x 0}))
    · exact isIntegral_coordinate hm hx

/-- The value of a linear combination of monomials. -/
theorem aeval_sum_monomials (x : Fin 2 → L) (s : Finset (ℕ × Fin D)) (c : ℕ × Fin D → T) :
    aeval x (∑ ν ∈ s, C (c ν) * (X 0 ^ ν.1 * X 1 ^ (ν.2 : ℕ)) : MvPolynomial (Fin 2) T) =
      ∑ ν ∈ s, c ν • (x 0 ^ ν.1 * x 1 ^ (ν.2 : ℕ)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, aeval_C, aeval_X, aeval_X, Algebra.smul_def]

/-- The value of a combination of powers. -/
theorem aeval_sum_pow (x : Fin 2 → L) (Φ : MvPolynomial (Fin 2) T) (g : ℕ → Polynomial T) (n : ℕ) :
    aeval x (∑ i ∈ Finset.range n, Polynomial.aeval (X 0) (g i) * Φ ^ i : MvPolynomial (Fin 2) T) =
      ∑ i ∈ Finset.range n, Polynomial.aeval (x 0) (g i) * aeval x Φ ^ i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, ← Polynomial.aeval_algHom_apply, aeval_X]

/-- A zero of `G` with a transcendental first coordinate is a generic point. -/
theorem linearIndependent_of_transcendental_coordinate
    (hm : ((Polynomial.Bivariate.equivMvPolynomial T).symm G).Monic)
    (hd : ((Polynomial.Bivariate.equivMvPolynomial T).symm G).natDegree = D) (hx : aeval x G = 0)
    (hli : LinearIndependent T fun ν : ℕ × Fin D => x 0 ^ ν.1 * x 1 ^ (ν.2 : ℕ)) {L' : Type*}
    [Field L'] [Algebra T L'] {y : Fin 2 → L'} (hy : aeval y G = 0) (hyt : Transcendental T (y 0)) :
    LinearIndependent T fun ν : ℕ × Fin D => y 0 ^ ν.1 * y 1 ^ (ν.2 : ℕ) := by
  rw [linearIndependent_iff'] at hli ⊢
  intro s c hc
  refine hli s c ?_
  let Φ : MvPolynomial (Fin 2) T := ∑ ν ∈ s, C (c ν) * (X 0 ^ ν.1 * X 1 ^ (ν.2 : ℕ))
  rw [← aeval_sum_monomials] at hc ⊢
  change aeval y Φ = 0 at hc
  change aeval x Φ = 0
  by_contra hne
  -- an equation for the value with a constant coefficient that does not vanish
  have halg : IsAlgebraic (Algebra.adjoin T {x 0}) (aeval x Φ) :=
    (isIntegral_aeval hm hx Φ).isAlgebraic
  obtain ⟨q, hq0, hq⟩ := halg.exists_coeff_ne_zero_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hne)
  have h1 (i : ℕ) : ∃ g : Polynomial T, Polynomial.aeval (x 0) g = (q.coeff i : L) := by
    have h2 := (Algebra.adjoin_singleton_eq_range_aeval T (x 0)).le (q.coeff i).2
    exact h2
  choose g hg using h1
  let Ψ : MvPolynomial (Fin 2) T :=
    ∑ i ∈ Finset.range (q.natDegree + 1), Polynomial.aeval (X 0) (g i) * Φ ^ i
  have h2 : aeval x Ψ = 0 := by
    rw [aeval_sum_pow, ← hq, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg]
    rfl
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 ((aeval_eq_zero_iff_mem_span hm hd hx
    (linearIndependent_iff'.2 hli) Ψ).1 h2)
  have h3 : aeval y Ψ = 0 := by rw [← hu, map_mul, hy, mul_zero]
  rw [aeval_sum_pow, hc, Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
    rw [pow_succ, mul_zero, mul_zero], zero_add, pow_zero, mul_one] at h3
  have h4 := transcendental_iff.1 hyt _ h3
  refine hq0 (Subtype.ext ?_)
  rw [← hg, h4, map_zero]
  rfl

/-- Linear independence over a larger field. -/
theorem linearIndependent_extend {L : Type*} [Field L] {T E : Subfield L} [IsAlgClosed T]
    (hTE : T ≤ E) {G : MvPolynomial (Fin 2) T}
    (hm : ((Polynomial.Bivariate.equivMvPolynomial T).symm G).Monic) {x : Fin 2 → L}
    (hx : aeval x G = 0)
    (hli : LinearIndependent T fun ν : ℕ × Fin D => x 0 ^ ν.1 * x 1 ^ (ν.2 : ℕ))
    (hxt : Transcendental E (x 0)) :
    LinearIndependent E fun ν : ℕ × Fin D => x 0 ^ ν.1 * x 1 ^ (ν.2 : ℕ) := by
  let B : Subalgebra T L := { E.toSubring with algebraMap_mem' := fun c => hTE c.2 }
  have h1 : Transcendental B (x 0) := fun h => hxt (h.ringHom_of_comp_eq
    (f := (⟨⟨⟨fun c => ⟨c, c.2⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ : B →+* E))
      (RingHom.id L) (fun c d h => Subtype.ext (congrArg (fun u : E => (u : L)) h)) rfl)
  have h2 := linearIndependent_of_transcendental B h1 (isIntegral_coordinate hm hx)
    (fun ν : ℕ × Fin D => mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) _)
      (pow_mem (Algebra.subset_adjoin (by simp)) _)) hli
  rw [linearIndependent_iff'] at h2 ⊢
  intro s c hc ν hν
  exact Subtype.ext (congrArg Subtype.val (h2 s (fun ν => ⟨c ν, (c ν).2⟩) hc ν hν))

end P0160
