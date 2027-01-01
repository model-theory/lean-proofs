module

public import Formalized.P0117.Curves.Defect
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import TauCeti.RingTheory.Derivation.Localization

/-!
# P0117: expansions at `y = ∞`

Let `x` and `y` be algebraically independent elements of a field `F` over `k`. We embed the field
`k(x, y)` in the field of Laurent series in `T = y⁻¹` over the field `k(X)` of rational functions,
so that `x` goes to `X` and `y` goes to `T⁻¹`.

* `P0117.Curves.ratDeriv`: the derivative of rational functions.
* `P0117.Curves.apply_algebraMap_eq_ratDeriv`: a derivation of an extension of `k(X)` with the value
  `1` at `X` extends the derivative of rational functions.
* `P0117.Curves.expand`: the embedding of `k(x, y)` in the field of Laurent series.
* `P0117.Curves.exists_apply_eq_add`: a derivation `w` of `F` with `w x = 1` acts on `k(x, y)` as
  `∂/∂x + (w y) ∂/∂y`, and the embedding maps the partial derivatives to the derivations
  `P0117.Curves.coeffDeriv` and `P0117.Curves.derivInfty` of Laurent series.
* `P0117.Curves.exists_expand_eq`: a Laurent series without positive powers of `T` is the expansion
  of an element of `k(x, y)`.
-/

@[expose] public section

open HahnSeries

namespace P0117.Curves

/-! ### The derivative of rational functions -/

section RatFunc

variable {k : Type*} [Field k]

/-- The derivative of a rational function. -/
noncomputable def ratDeriv : Derivation k (RatFunc k) (RatFunc k) :=
  ((Algebra.linearMap (Polynomial k) (RatFunc k)).compDer
    Polynomial.derivative').extendOfIsLocalization (nonZeroDivisors (Polynomial k))

/-- On polynomials, `ratDeriv` is the usual derivative. -/
theorem ratDeriv_algebraMap (p : Polynomial k) :
    ratDeriv (algebraMap _ (RatFunc k) p) = algebraMap _ (RatFunc k) (Polynomial.derivative p) :=
  Derivation.extendOfIsLocalization_algebraMap _ _ _

@[simp]
theorem ratDeriv_X : ratDeriv (RatFunc.X : RatFunc k) = 1 := by
  rw [← RatFunc.algebraMap_X, ratDeriv_algebraMap, Polynomial.derivative_X, map_one]

/-- The image of a polynomial in an extension of `k(X)` is its value at the image of `X`. -/
theorem algebraMap_algebraMap_eq_aeval {L : Type*} [Field L] [Algebra k L] [Algebra (RatFunc k) L]
    [IsScalarTower k (RatFunc k) L] (p : Polynomial k) :
    algebraMap (RatFunc k) L (algebraMap _ _ p) =
      Polynomial.aeval (algebraMap (RatFunc k) L RatFunc.X) p := by
  rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply,
    Polynomial.aeval_X_left_apply]

/-- If a derivation of an extension of `k(X)` has the value `1` at `X`, then it extends the
derivative of rational functions. -/
theorem apply_algebraMap_eq_ratDeriv {L : Type*} [Field L] [Algebra k L] [Algebra (RatFunc k) L]
    [IsScalarTower k (RatFunc k) L] (d : Derivation k L L)
    (hd : d (algebraMap (RatFunc k) L RatFunc.X) = 1) (r : RatFunc k) :
    d (algebraMap (RatFunc k) L r) = algebraMap (RatFunc k) L (ratDeriv r) := by
  refine congrFun (IsLocalization.eq_of_leibniz (A := Polynomial k) (T := RatFunc k) (N := L)
    (nonZeroDivisors (Polynomial k)) (δ₁ := fun r => d (algebraMap (RatFunc k) L r))
    (δ₂ := fun r => algebraMap (RatFunc k) L (ratDeriv r)) (fun a b => ?_) (fun a b => ?_)
    fun p => ?_) r
  · rw [map_mul, d.leibniz, algebraMap_smul, algebraMap_smul]
  · rw [ratDeriv.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, Algebra.smul_def,
      Algebra.smul_def]
  · rw [ratDeriv_algebraMap, algebraMap_algebraMap_eq_aeval, algebraMap_algebraMap_eq_aeval,
      Derivation.map_aeval, hd, smul_eq_mul, mul_one]

end RatFunc

/-! ### Derivations of Laurent series on constants and monomials -/

section Laurent

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem coeffDeriv_single (D : Derivation k K K) (m : ℤ) (c : K) :
    coeffDeriv D (single m c) = single m (D c) :=
  HahnSeries.coeffDerivation_single D m c

theorem coeffDeriv_C (D : Derivation k K K) (c : K) :
    coeffDeriv D (HahnSeries.C c) = HahnSeries.C (D c) :=
  coeffDeriv_single D 0 c

theorem derivInfty_single (m : ℤ) (c : K) :
    derivInfty (single m c) = single (m + 1) (-(m * c)) := by
  ext n
  have h := coeff_derivInfty (single m c) (n - 1)
  rw [sub_add_cancel] at h
  rw [h]
  by_cases hn : n = m + 1
  · subst hn
    simp
  · rw [coeff_single_of_ne hn, coeff_single_of_ne (by omega), mul_zero, neg_zero]

theorem derivInfty_C (c : K) : derivInfty (HahnSeries.C c) = 0 := by
  rw [C_apply, derivInfty_single, Int.cast_zero, zero_mul, neg_zero, single_eq_zero]

theorem derivInfty_single_neg_one : derivInfty (single (-1) (1 : K)) = 1 := by
  rw [derivInfty_single]
  simp

/-- The quotient rule for additive maps with the product rule. -/
theorem map_inv_of_leibniz {L : Type*} [Field L] (d : L →+ L)
    (hd : ∀ a b, d (a * b) = a * d b + b * d a) (a : L) : d a⁻¹ = -a⁻¹ ^ 2 * d a := by
  have h1 : d 1 = 0 := by
    have h := hd 1 1
    rw [mul_one, one_mul] at h
    exact left_eq_add.1 h
  rcases eq_or_ne a 0 with rfl | ha
  · rw [inv_zero, map_zero, mul_zero]
  · have h := hd a a⁻¹
    rw [mul_inv_cancel₀ ha, h1] at h
    rw [← mul_right_inj' ha]
    linear_combination -h + a⁻¹ * d a * mul_inv_cancel₀ ha

end Laurent

/-! ### Expansions of polynomials and of rational functions -/

section Expansion

variable {k : Type*} [Field k]

variable (k) in
/-- The expansion of a polynomial in `x` and `y` in powers of `T = y⁻¹`, with coefficients in
`k(X)`: `x` goes to `X`, and `y` goes to `T⁻¹`. -/
noncomputable def expandPoly : MvPolynomial (Fin 2) k →+* (RatFunc k)⟦ℤ⟧ :=
  MvPolynomial.eval₂Hom ((HahnSeries.C : RatFunc k →+* (RatFunc k)⟦ℤ⟧).comp
    (algebraMap k (RatFunc k))) ![HahnSeries.C RatFunc.X, single (-1) 1]

theorem expandPoly_monomial (m : Fin 2 →₀ ℕ) (c : k) : expandPoly k (MvPolynomial.monomial m c) =
    single (-(m 1 : ℤ)) (algebraMap _ (RatFunc k) (Polynomial.monomial (m 0) c)) := by
  rw [expandPoly, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
    Finsupp.prod_fintype _ _ fun i => pow_zero _, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, single_pow, one_pow, ← map_pow,
    RingHom.comp_apply, ← mul_assoc, ← map_mul, C_apply, single_mul_single,
    RatFunc.algebraMap_monomial]
  simp

/-- A nonzero polynomial has a nonzero expansion. -/
theorem expandPoly_injective : Function.Injective (expandPoly k) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext m
  -- the coefficient of `T ^ (-m₁)` is a polynomial in `X`
  have h1 : algebraMap _ (RatFunc k) (∑ n ∈ p.support with n 1 = m 1,
      Polynomial.monomial (n 0) (p.coeff n)) = 0 := by
    have h2 := congrArg (fun G => G.coeff (-(m 1 : ℤ))) hp
    simp only [coeff_zero] at h2
    rw [← h2]
    conv_rhs => rw [p.as_sum]
    rw [map_sum, map_sum, coeff_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [expandPoly_monomial, coeff_single]
    simp [eq_comm]
  have h3 := congrArg (fun q => q.coeff (m 0)) (RatFunc.algebraMap_injective k
    (h1.trans (map_zero _).symm))
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at h3
  rw [Finset.sum_eq_single m] at h3
  · simpa using h3
  · intro n hn hnm
    rw [Finset.mem_filter] at hn
    have h0 : n 0 ≠ m 0 := fun h0 => hnm (by ext i; fin_cases i; exacts [h0, hn.2])
    simp [h0]
  · intro h
    have h4 : p.coeff m = 0 := by
      by_contra h5
      exact h (Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 h5, rfl⟩)
    simp [h4]

end Expansion


section Field

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {x y : F}

/-- The expansion of an element of `k(x, y)` in powers of `T = y⁻¹`, with coefficients in `k(X)`. -/
noncomputable def expand (h : AlgebraicIndependent k ![x, y]) :
    IntermediateField.adjoin k (Set.range ![x, y]) →+* (RatFunc k)⟦ℤ⟧ :=
  (IsFractionRing.lift (K := FractionRing (MvPolynomial (Fin 2) k)) expandPoly_injective).comp
    h.reprField.toRingHom

/-- For polynomials in `x` and `y`, the two expansions are equal. -/
theorem expand_eq_expandPoly (h : AlgebraicIndependent k ![x, y])
    {z : IntermediateField.adjoin k (Set.range ![x, y])} {p : MvPolynomial (Fin 2) k}
    (hz : (z : F) = MvPolynomial.aeval ![x, y] p) : expand h z = expandPoly k p := by
  have h1 : h.reprField z = algebraMap _ _ p := by
    refine (AlgEquiv.symm_apply_eq h.aevalEquivField).2 (Subtype.ext ?_)
    rw [hz, h.aevalEquivField_algebraMap_apply_coe]
  change IsFractionRing.lift expandPoly_injective (h.reprField z) = _
  rw [h1, IsFractionRing.lift_algebraMap]

theorem expand_x (h : AlgebraicIndependent k ![x, y])
    {z : IntermediateField.adjoin k (Set.range ![x, y])} (hz : (z : F) = x) :
    expand h z = HahnSeries.C RatFunc.X := by
  rw [expand_eq_expandPoly h (p := MvPolynomial.X 0) (by simpa using hz), expandPoly,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Matrix.cons_val_zero]

theorem expand_y (h : AlgebraicIndependent k ![x, y])
    {z : IntermediateField.adjoin k (Set.range ![x, y])} (hz : (z : F) = y) :
    expand h z = single (-1) 1 := by
  rw [expand_eq_expandPoly h (p := MvPolynomial.X 1) (by simpa using hz), expandPoly,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]

theorem expand_algebraMap (h : AlgebraicIndependent k ![x, y]) (c : k) :
    expand h (algebraMap _ _ c) = HahnSeries.C (algebraMap k (RatFunc k) c) := by
  rw [expand_eq_expandPoly h (p := MvPolynomial.C c) (by simp), expandPoly,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.comp_apply]

/-- A derivation `w` of `F` with `w x = 1` acts on `k(x, y)` as `∂/∂x + (w y) ∂/∂y`. -/
theorem exists_apply_eq_add (h : AlgebraicIndependent k ![x, y]) {w : Derivation k F F}
    (hx : w x = 1) (z : IntermediateField.adjoin k (Set.range ![x, y])) :
    ∃ z₁ z₂ : IntermediateField.adjoin k (Set.range ![x, y]),
      w (algebraMap _ F z) = algebraMap _ F z₁ + w y * algebraMap _ F z₂ ∧
      expand h z₁ = coeffDeriv ratDeriv (expand h z) ∧
      expand h z₂ = derivInfty (expand h z) := by
  obtain ⟨z, hz⟩ := z
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    have hz' : z = x ∨ z = y := by
      rw [Matrix.range_cons_cons_empty] at hz
      exact hz
    rcases hz' with hz' | hz'
    · have h1 : expand h ⟨z, IntermediateField.subset_adjoin _ _ hz⟩ = HahnSeries.C RatFunc.X :=
        expand_x h hz'
      refine ⟨1, 0, ?_, ?_, ?_⟩
      · simpa [hz'] using hx
      · rw [h1, coeffDeriv_C, ratDeriv_X, map_one, map_one]
      · rw [h1, derivInfty_C, map_zero]
    · have h1 : expand h ⟨z, IntermediateField.subset_adjoin _ _ hz⟩ = single (-1) 1 :=
        expand_y h hz'
      refine ⟨0, 1, ?_, ?_, ?_⟩
      · simp [hz']
      · rw [h1, coeffDeriv_single, Derivation.map_one_eq_zero, single_eq_zero, map_zero]
      · rw [h1, derivInfty_single_neg_one, map_one]
  | algebraMap c =>
    have h1 : expand h ⟨algebraMap k F c, algebraMap_mem _ c⟩ =
        HahnSeries.C (algebraMap k (RatFunc k) c) := expand_algebraMap h c
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · simp
    · rw [h1, coeffDeriv_C, Derivation.map_algebraMap, map_zero, map_zero]
    · rw [h1, derivInfty_C, map_zero]
  | add a b ha hb iha ihb =>
    obtain ⟨a₁, a₂, h1, h2, h3⟩ := iha
    obtain ⟨b₁, b₂, h4, h5, h6⟩ := ihb
    refine ⟨a₁ + b₁, a₂ + b₂, ?_, ?_, ?_⟩
    · simp only [IntermediateField.algebraMap_apply, map_add] at *
      rw [h1, h4]
      ring
    · rw [map_add, h2, h5, ← map_add, ← map_add]
      rfl
    · rw [map_add, h3, h6, ← map_add, ← map_add]
      rfl
  | inv a ha iha =>
    obtain ⟨a₁, a₂, h1, h2, h3⟩ := iha
    refine ⟨-(⟨a, ha⟩⁻¹) ^ 2 * a₁, -(⟨a, ha⟩⁻¹) ^ 2 * a₂, ?_, ?_, ?_⟩
    · simp only [IntermediateField.algebraMap_apply] at *
      rw [w.leibniz_inv, h1]
      simp only [IntermediateField.coe_mul, IntermediateField.coe_neg, IntermediateField.coe_pow,
        IntermediateField.coe_inv, smul_eq_mul]
      ring
    · have h4 : expand h ⟨a⁻¹, inv_mem ha⟩ = (expand h ⟨a, ha⟩)⁻¹ := by rw [← map_inv₀]; rfl
      rw [map_mul, map_neg, map_pow, map_inv₀, h2, h4]
      exact (map_inv_of_leibniz (coeffDeriv ratDeriv) (coeffDeriv_mul _) _).symm
    · have h4 : expand h ⟨a⁻¹, inv_mem ha⟩ = (expand h ⟨a, ha⟩)⁻¹ := by rw [← map_inv₀]; rfl
      rw [map_mul, map_neg, map_pow, map_inv₀, h3, h4]
      exact (map_inv_of_leibniz derivInfty derivInfty_mul _).symm
  | mul a b ha hb iha ihb =>
    obtain ⟨a₁, a₂, h1, h2, h3⟩ := iha
    obtain ⟨b₁, b₂, h4, h5, h6⟩ := ihb
    have h7 : expand h ⟨a * b, mul_mem ha hb⟩ = expand h ⟨a, ha⟩ * expand h ⟨b, hb⟩ := by
      rw [← map_mul]; rfl
    refine ⟨⟨a, ha⟩ * b₁ + ⟨b, hb⟩ * a₁, ⟨a, ha⟩ * b₂ + ⟨b, hb⟩ * a₂, ?_, ?_, ?_⟩
    · simp only [IntermediateField.algebraMap_apply, IntermediateField.coe_add,
        IntermediateField.coe_mul] at *
      rw [w.leibniz, h1, h4, smul_eq_mul, smul_eq_mul]
      ring
    · rw [h7, coeffDeriv_mul, map_add, map_mul, map_mul, h2, h5]
    · rw [h7, derivInfty_mul, map_add, map_mul, map_mul, h3, h6]

/-- A Laurent series in `T = y⁻¹` that has no positive powers of `T` is the expansion of an element
of `k(x, y)`. -/
theorem exists_expand_eq (h : AlgebraicIndependent k ![x, y]) {G : (RatFunc k)⟦ℤ⟧}
    (hG : ∀ m : ℤ, 1 ≤ m → G.coeff m = 0) : ∃ z, expand h z = G := by
  suffices h0 : G ∈ (expand h).fieldRange from h0
  have hp : ∀ p : Polynomial k, HahnSeries.C (algebraMap _ (RatFunc k) p) ∈
      (expand h).fieldRange := fun p => by
    have hx : x ∈ IntermediateField.adjoin k (Set.range ![x, y]) :=
      IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
    refine ⟨Polynomial.aeval ⟨x, hx⟩ p, ?_⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, map_mul, expand_algebraMap, map_pow, expand_x h rfl,
        ← map_pow, ← map_mul, RatFunc.algebraMap_monomial]
      rfl
  have hC : ∀ r : RatFunc k, HahnSeries.C r ∈ (expand h).fieldRange := fun r => by
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) r
    rw [map_div₀]
    exact div_mem (hp p) (hp q)
  obtain ⟨N, hN⟩ := exists_forall_coeff_eq_zero fun _ : Unit => G
  have h1 : G = ∑ i ∈ Finset.range (N + 1),
      HahnSeries.C (G.coeff (-(i : ℤ))) * single (-1) 1 ^ i := by
    ext m
    have h2 : ∀ i : ℕ, (HahnSeries.C (G.coeff (-(i : ℤ))) * single (-1) 1 ^ i :
        (RatFunc k)⟦ℤ⟧).coeff m = if m = -(i : ℤ) then G.coeff m else 0 := fun i => by
      rw [C_apply, single_pow, single_mul_single, one_pow, mul_one, zero_add, coeff_single,
        nsmul_eq_mul, mul_neg_one]
      split_ifs with h3
      · rw [h3]
      · rfl
    rw [coeff_sum, Finset.sum_congr rfl fun i _ => h2 i]
    rcases le_or_gt 1 m with hm | hm
    · rw [hG m hm]
      simp
    · by_cases hm' : m < -(N : ℤ)
      · rw [hN () m hm']
        simp
      · rw [Finset.sum_eq_single (-m).toNat]
        · rw [ite_eq_left (by omega)]
        · intro i _ hi
          exact ite_eq_right fun h3 => hi (by omega)
        · intro h3
          exact absurd (Finset.mem_range.2 (by omega)) h3
  have hy : single (-1) 1 ∈ (expand h).fieldRange :=
    ⟨⟨y, IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩⟩, expand_y h rfl⟩
  rw [h1]
  exact sum_mem fun i _ => mul_mem (hC _) (pow_mem hy i)

end Field

end P0117.Curves
