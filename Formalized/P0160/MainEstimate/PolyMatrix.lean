module

public import Formalized.P0160.MainEstimate.CurveExpansion
public import Formalized.P0160.MainEstimate.Pivot
public import Formalized.P0160.MainEstimate.Taylor
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Matrices of polynomials on a curve

Let `G` be a monic polynomial in `Y` with coefficients in `L[X]`, of degree `δ`. Every polynomial
`P` in `X` and `Y` is congruent modulo `G` to a unique combination of the products `X ^ i * Y ^ j`
with `j < δ`. We call its coefficients the reduced coefficients of `P` (`P0160.redCoeff`). They
compute the value of `P` at every point of the curve `G = 0` (`P0160.aevalAeval_eq_sum_redCoeff`).

For a matrix `Ŷ` of polynomials, `P0160.vertMatrix` is the matrix of the multiplication by `Ŷ` in
the coordinates with respect to the products `X ^ i * Y ^ j`. Together with the expansion of these
products at a point of the curve it satisfies the relation `P0160.ExpansionRel`
(`P0160.expansionRel_vertMatrix`).
-/

@[expose] public section

open Polynomial Matrix

namespace P0160

variable {L : Type*} [Field L]

/-- The coefficients of the remainder of `P` modulo `G`. -/
noncomputable def redCoeff (G P : Polynomial (Polynomial L)) (ν : ℕ × ℕ) : L :=
  ((P %ₘ G).coeff ν.2).coeff ν.1

/-- A polynomial with bounded degrees is the sum of its monomials, and its value is the sum of the
values of the monomials. -/
theorem aevalAeval_eq_sum_coeff {E : Type*} [CommRing E] [Algebra L E] (x y : E)
    (P : Polynomial (Polynomial L)) {D δ : ℕ} (hδ : P.degree < δ)
    (hD : ∀ j, (P.coeff j).natDegree < D) :
    aevalAeval x y P = ∑ ν : Fin D × Fin δ,
      algebraMap L E ((P.coeff ν.2).coeff ν.1) * (x ^ (ν.1 : ℕ) * y ^ (ν.2 : ℕ)) := by
  by_cases hP : P = 0
  · simp [hP]
  rw [aevalAeval_eq_eval₂_of_commRing, Polynomial.eval₂_eq_sum_range' _
    ((Polynomial.natDegree_lt_iff_degree_lt hP).2 hδ), Finset.sum_range,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  change aeval x (P.coeff j) * y ^ (j : ℕ) = _
  rw [Polynomial.aeval_eq_sum_range' (hD j), Finset.sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_assoc]

/-- **The value at a point of the curve** is computed from the reduced coefficients. -/
theorem aevalAeval_eq_sum_redCoeff {E : Type*} [CommRing E] [Algebra L E] {x y : E}
    {G : Polynomial (Polynomial L)} (hG : G.Monic) (hxy : aevalAeval x y G = 0)
    (P : Polynomial (Polynomial L)) {D : ℕ} (hD : ∀ j, ((P %ₘ G).coeff j).natDegree < D) :
    aevalAeval x y P = ∑ ν : Fin D × Fin G.natDegree,
      algebraMap L E (redCoeff G P (ν.1, ν.2)) * (x ^ (ν.1 : ℕ) * y ^ (ν.2 : ℕ)) := by
  have h1 : aevalAeval x y P = aevalAeval x y (P %ₘ G) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div P G]
    rw [map_add, map_mul, hxy, zero_mul, add_zero]
  rw [h1]
  exact aevalAeval_eq_sum_coeff x y _ ((Polynomial.degree_modByMonic_lt P hG).trans_eq
    (Polynomial.degree_eq_natDegree hG.ne_zero)) hD

/-- Finitely many polynomials have a common bound for the degrees of their remainders. -/
theorem exists_degree_bound {α : Type*} [Finite α] (G : Polynomial (Polynomial L))
    (P : α → Polynomial (Polynomial L)) :
    ∃ D : ℕ, ∀ a j, ((P a %ₘ G).coeff j).natDegree < D := by
  classical
  have := Fintype.ofFinite α
  refine ⟨(Finset.univ.sup fun a => (P a %ₘ G).support.sup fun j =>
    ((P a %ₘ G).coeff j).natDegree) + 1, fun a j => Nat.lt_succ_of_le ?_⟩
  by_cases hj : j ∈ (P a %ₘ G).support
  · exact (Finset.le_sup (f := fun j => ((P a %ₘ G).coeff j).natDegree) hj).trans
      (Finset.le_sup (f := fun a => (P a %ₘ G).support.sup fun j =>
        ((P a %ₘ G).coeff j).natDegree) (Finset.mem_univ a))
  · rw [Polynomial.notMem_support_iff.1 hj, Polynomial.natDegree_zero]
    exact Nat.zero_le _

/-- The basis function with the exponents `k`. -/
noncomputable def mono (k : ℕ × ℕ) : Polynomial (Polynomial L) :=
  Polynomial.C (Polynomial.X ^ k.1) * Polynomial.X ^ k.2

theorem aevalAeval_mono {E : Type*} [CommRing E] [Algebra L E] (x y : E) (k : ℕ × ℕ) :
    aevalAeval x y (mono (L := L) k) = x ^ k.1 * y ^ k.2 := by
  rw [mono, map_mul, aevalAeval_C, map_pow (aevalAeval x y), aevalAeval_Y, map_pow,
    Polynomial.aeval_X]

variable {S I : Type}

/-- The matrix of the multiplication by a matrix of polynomials, in the coordinates with respect to
the products `X ^ i * Y ^ j`. -/
noncomputable def vertMatrix (G : Polynomial (Polynomial L))
    (Y : Matrix S I (Polynomial (Polynomial L))) (D D' : ℕ) :
    Matrix (S × (Fin D' × Fin G.natDegree)) ((Fin D × Fin G.natDegree) × I) L :=
  Matrix.of fun s p => redCoeff G (Y s.1 p.2 * mono (p.1.1, p.1.2)) (s.2.1, s.2.2)

/-- The coefficients of the expansions of the products `x ^ i * ζ ^ j`, for power series `x` and
`ζ`. -/
noncomputable def expCoeff (x ζ : PowerSeries L) {D δ : ℕ} (m : ℕ) (k : Fin D × Fin δ) : L :=
  PowerSeries.coeff m (x ^ (k.1 : ℕ) * ζ ^ (k.2 : ℕ))

/-- If the coefficients of a power series `f` vanish below `a`, then the coefficient of `g * f`
with the number `a` is a product. -/
theorem coeff_mul_of_forall_lt (g f : PowerSeries L) {a : ℕ}
    (h : ∀ m < a, PowerSeries.coeff m f = 0) : PowerSeries.coeff a (g * f) =
      PowerSeries.constantCoeff g * PowerSeries.coeff a f := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, a)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨i, j⟩ hij hne
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    have h2 : j < a := by
      refine lt_of_le_of_ne (by omega) fun h2 => hne ?_
      rw [Prod.mk.injEq]
      omega
    rw [h j h2, mul_zero]
  · intro h1
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add a)) h1

/-- **The expansion of the product with a matrix of polynomials.** -/
theorem expansionRel_vertMatrix [Fintype I] {G : Polynomial (Polynomial L)} (hG : G.Monic)
    {x ζ : PowerSeries L} (hxζ : aevalAeval x ζ G = 0)
    (Y : Matrix S I (Polynomial (Polynomial L))) {D D' : ℕ}
    (hD' : ∀ s i (k : Fin D × Fin G.natDegree) j,
      ((Y s i * mono (↑k.1, ↑k.2) %ₘ G).coeff j).natDegree < D') :
    ExpansionRel (expCoeff x ζ) (expCoeff x ζ)
      (Matrix.of fun s i => PowerSeries.constantCoeff (aevalAeval x ζ (Y s i)))
      (vertMatrix G Y D D') := by
  intro c a hc s
  let f (i : I) : PowerSeries L := ∑ k : Fin D × Fin G.natDegree,
    PowerSeries.C (c (k, i)) * (x ^ (k.1 : ℕ) * ζ ^ (k.2 : ℕ))
  have hf (m : ℕ) (i : I) : PowerSeries.coeff m (f i) = ∑ k, expCoeff x ζ m k * c (k, i) := by
    simp only [f, map_sum, PowerSeries.coeff_C_mul, expCoeff]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h1 : ∑ i, Matrix.of (fun s i => PowerSeries.constantCoeff (aevalAeval x ζ (Y s i))) s i *
      ∑ k, expCoeff x ζ a k * c (k, i) =
        PowerSeries.coeff a (∑ i, aevalAeval x ζ (Y s i) * f i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_mul_of_forall_lt _ _ fun m hm => by rw [hf]; exact hc m hm i, hf]
    rfl
  have h2 : ∑ i, aevalAeval x ζ (Y s i) * f i = ∑ ν : Fin D' × Fin G.natDegree,
      PowerSeries.C ((vertMatrix G Y D D' *ᵥ c) (s, ν)) *
        (x ^ (ν.1 : ℕ) * ζ ^ (ν.2 : ℕ)) := by
    have h3 (i : I) (k : Fin D × Fin G.natDegree) :
        aevalAeval x ζ (Y s i) * (PowerSeries.C (c (k, i)) *
          (x ^ (k.1 : ℕ) * ζ ^ (k.2 : ℕ))) = ∑ ν : Fin D' × Fin G.natDegree,
            PowerSeries.C (vertMatrix G Y D D' (s, ν) (k, i) * c (k, i)) *
              (x ^ (ν.1 : ℕ) * ζ ^ (ν.2 : ℕ)) := by
      have h4 : aevalAeval x ζ (Y s i) * (x ^ (k.1 : ℕ) * ζ ^ (k.2 : ℕ)) =
          aevalAeval x ζ (Y s i * mono (↑k.1, ↑k.2)) := by rw [map_mul, aevalAeval_mono]
      rw [mul_left_comm, h4, aevalAeval_eq_sum_redCoeff hG hxζ _ (hD' s i k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [map_mul, mul_comm (PowerSeries.C (vertMatrix G Y D D' (s, ν) (k, i))), mul_assoc]
      rfl
    simp only [f, Finset.mul_sum, h3]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul, Fintype.sum_prod_type_right]
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [PowerSeries.coeff_C_mul, mul_comm]
  rfl

/-! ### Polynomials with coefficients in a subring -/

/-- The polynomials in two variables with coefficients in a subring. -/
def polyRing (R : Subring L) : Subring (Polynomial (Polynomial L)) where
  carrier := {P | ∀ i j, (P.coeff j).coeff i ∈ R}
  mul_mem' {P Q} hP hQ i j := by
    rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
    refine sum_mem fun p _ => ?_
    rw [Polynomial.coeff_mul]
    exact sum_mem fun q _ => mul_mem (hP _ _) (hQ _ _)
  one_mem' i j := by
    rw [Polynomial.coeff_one]
    split_ifs
    · rw [Polynomial.coeff_one]
      split_ifs
      exacts [one_mem R, zero_mem R]
    · rw [Polynomial.coeff_zero]
      exact zero_mem R
  add_mem' {P Q} hP hQ i j := by
    rw [Polynomial.coeff_add, Polynomial.coeff_add]
    exact add_mem (hP i j) (hQ i j)
  zero_mem' i j := by
    rw [Polynomial.coeff_zero, Polynomial.coeff_zero]
    exact zero_mem R
  neg_mem' {P} hP i j := by
    rw [Polynomial.coeff_neg, Polynomial.coeff_neg]
    exact neg_mem (hP i j)

theorem mem_polyRing {R : Subring L} {P : Polynomial (Polynomial L)} :
    P ∈ polyRing R ↔ ∀ i j, (P.coeff j).coeff i ∈ R := Iff.rfl

theorem C_mem_polyRing {R : Subring L} {c : L} (hc : c ∈ R) :
    (Polynomial.C (Polynomial.C c) : Polynomial (Polynomial L)) ∈ polyRing R := fun i j => by
  rw [Polynomial.coeff_C]
  split_ifs
  · rw [Polynomial.coeff_C]
    split_ifs
    exacts [hc, zero_mem R]
  · rw [Polynomial.coeff_zero]
    exact zero_mem R

theorem X_mem_polyRing (R : Subring L) :
    (Polynomial.X : Polynomial (Polynomial L)) ∈ polyRing R := fun i j => by
  rw [Polynomial.coeff_X]
  split_ifs
  · rw [Polynomial.coeff_one]
    split_ifs
    exacts [one_mem R, zero_mem R]
  · rw [Polynomial.coeff_zero]
    exact zero_mem R

theorem C_X_mem_polyRing (R : Subring L) :
    (Polynomial.C Polynomial.X : Polynomial (Polynomial L)) ∈ polyRing R := fun i j => by
  rw [Polynomial.coeff_C]
  split_ifs
  · rw [Polynomial.coeff_X]
    split_ifs
    exacts [one_mem R, zero_mem R]
  · rw [Polynomial.coeff_zero]
    exact zero_mem R

theorem mono_mem_polyRing (R : Subring L) (k : ℕ × ℕ) : mono k ∈ polyRing R := by
  rw [mono, Polynomial.C_pow]
  exact mul_mem (pow_mem (C_X_mem_polyRing R) _) (pow_mem (X_mem_polyRing R) _)

/-- A polynomial with coefficients in the subring comes from a polynomial over the subring. -/
theorem exists_lift_of_mem_polyRing {R : Subring L} {P : Polynomial (Polynomial L)}
    (hP : P ∈ polyRing R) : ∃ Q : Polynomial (Polynomial R),
      Q.map (Polynomial.mapRingHom R.subtype) = P := by
  refine (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts P).2 fun j => ?_)
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts (P.coeff j)).1
    ((Polynomial.lifts_iff_coeff_lifts (f := R.subtype) _).2 fun i => ⟨⟨_, hP i j⟩, rfl⟩)
  exact ⟨q, hq⟩

/-- The reduced coefficients belong to the subring that contains all coefficients. -/
theorem redCoeff_mem {R : Subring L} {G P : Polynomial (Polynomial L)} (hG : G.Monic)
    (hGR : G ∈ polyRing R) (hP : P ∈ polyRing R) (ν : ℕ × ℕ) : redCoeff G P ν ∈ R := by
  obtain ⟨G, rfl⟩ := exists_lift_of_mem_polyRing hGR
  obtain ⟨P, rfl⟩ := exists_lift_of_mem_polyRing hP
  have hinj : Function.Injective (Polynomial.mapRingHom R.subtype) :=
    Polynomial.map_injective _ Subtype.val_injective
  have hG' : G.Monic := (Function.Injective.monic_map_iff hinj).2 hG
  have h1 := Polynomial.map_modByMonic (Polynomial.mapRingHom R.subtype) hG' (p := P)
  rw [redCoeff, ← h1]
  simp

/-! ### The largest coefficient -/

section Norm

variable {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)

/-- The ring of the elements of absolute value at most `1`. -/
def integralSubring : Subring L where
  carrier := {x | v x ≤ 1}
  mul_mem' hx hy := map_mul_le_one hx hy
  one_mem' := (map_one v).le
  add_mem' {x y} hx hy := (hv x y).trans (max_le hx hy)
  zero_mem' := (map_zero v).le.trans zero_le_one
  neg_mem' {x} hx := (AbsoluteValue.map_neg v x).le.trans hx

theorem mem_integralSubring {x : L} : x ∈ integralSubring hv ↔ v x ≤ 1 := Iff.rfl

include hv in
theorem abv_coeff_mono_le (k : ℕ × ℕ) (i j : ℕ) : v (((mono (L := L) k).coeff j).coeff i) ≤ 1 :=
  mono_mem_polyRing (integralSubring hv) k i j

include hv in
theorem abv_coeff_mul_le {P Q : Polynomial (Polynomial L)} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hP : ∀ i j, v ((P.coeff j).coeff i) ≤ c) (hQ : ∀ i j, v ((Q.coeff j).coeff i) ≤ d)
    (i j : ℕ) : v (((P * Q).coeff j).coeff i) ≤ c * d := by
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  refine sum_le_of_isNonarchimedean hv _ (mul_nonneg hc hd) fun p _ => ?_
  rw [Polynomial.coeff_mul]
  refine sum_le_of_isNonarchimedean hv _ (mul_nonneg hc hd) fun q _ => ?_
  rw [map_mul]
  exact mul_le_mul (hP _ _) (hQ _ _) (v.nonneg _) hc

include hv in
/-- The reduced coefficients are not larger than the coefficients, if the coefficients of `G` are
integral. -/
theorem abv_redCoeff_le {G P : Polynomial (Polynomial L)} (hG : G.Monic)
    (hGv : ∀ i j, v ((G.coeff j).coeff i) ≤ 1) {c : ℝ}
    (hP : ∀ i j, v ((P.coeff j).coeff i) ≤ c) (ν : ℕ × ℕ) : v (redCoeff G P ν) ≤ c := by
  classical
  let R : Subring L := integralSubring hv
  have hc : 0 ≤ c := (v.nonneg _).trans (hP 0 0)
  by_cases hP0 : P = 0
  · rw [hP0, redCoeff, Polynomial.zero_modByMonic, Polynomial.coeff_zero, Polynomial.coeff_zero,
      map_zero]
    exact hc
  -- the largest coefficient
  let s : Finset (ℕ × ℕ) := P.support.biUnion fun j => (P.coeff j).support.image fun i => (i, j)
  have hs (i j) : (i, j) ∈ s ↔ (P.coeff j).coeff i ≠ 0 := by
    simp only [s, Finset.mem_biUnion, Finset.mem_image, Polynomial.mem_support_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨j, -, i, hi, rfl, rfl⟩
      exact hi
    · intro h
      exact ⟨j, fun h0 => h (by rw [h0, Polynomial.coeff_zero]), i, h, rfl, rfl⟩
  have hsne : s.Nonempty := by
    obtain ⟨j, hj⟩ := Polynomial.support_nonempty.2 hP0
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 (Polynomial.mem_support_iff.1 hj)
    exact ⟨(i, j), (hs i j).2 (Polynomial.mem_support_iff.1 hi)⟩
  obtain ⟨p, hp, hmax⟩ := s.exists_max_image (fun p => v ((P.coeff p.2).coeff p.1)) hsne
  set u := (P.coeff p.2).coeff p.1 with hu
  have hu0 : u ≠ 0 := (hs p.1 p.2).1 hp
  have hle (i j) : v ((P.coeff j).coeff i) ≤ v u := by
    by_cases h : (P.coeff j).coeff i = 0
    · rw [h, map_zero]
      exact v.nonneg _
    · exact hmax (i, j) ((hs i j).2 h)
  have h1 : P = Polynomial.C (Polynomial.C u) * (Polynomial.C (Polynomial.C u⁻¹) * P) := by
    rw [← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, mul_inv_cancel₀ hu0,
      Polynomial.C_1, Polynomial.C_1, one_mul]
  have h2 : redCoeff G (Polynomial.C (Polynomial.C u⁻¹) * P) ν ∈ R := by
    refine redCoeff_mem hG (mem_polyRing.2 hGv) (mem_polyRing.2 fun i j => ?_) ν
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    change v (u⁻¹ * _) ≤ 1
    rw [map_mul, map_inv₀, inv_mul_le_one₀ (v.pos hu0)]
    exact hle i j
  have h3 : redCoeff G P ν = u * redCoeff G (Polynomial.C (Polynomial.C u⁻¹) * P) ν := by
    conv_lhs => rw [h1]
    rw [redCoeff, ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic,
      Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    rfl
  rw [h3, map_mul]
  exact (mul_le_mul_of_nonneg_left h2 (v.nonneg _)).trans ((mul_one _).le.trans (hP _ _))

end Norm

end P0160
