module

public import Formalized.P0102.PropertyU.Reembed.Valued
public import Mathlib.Algebra.Order.Group.Equiv
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.RingTheory.Valuation.ExtendToLocalization

/-!
# The valuation ring of the lexicographic degree

In the field of rational functions in `d` variables over `K`, the quotients `f / g` of
polynomials whose leading exponent, for the lexicographic order, satisfies `deg f ≤ deg g` form
a valuation ring. It contains `K`; its residue field is `K` (subtract the quotient of the leading
coefficients); the value of `f / g` is the value of the monomial with the exponent
`deg f - deg g`, so the values of the variables are independent and generate all values.

The valuation is written with values in the group `ℤ ^ d` with the lexicographic order, made
multiplicative and with a zero.

* `P0102.Reembed.lexVal`: the valuation `f ↦ deg f` on the ring of polynomials.
* `P0102.Reembed.exists_lexVal_sub_lt`: if `f` and `g` have the same leading exponent, then
  `f - c g` is zero or has a smaller one, for the quotient `c` of the leading coefficients.
* `P0102.Reembed.lexFracVal`: the extension `f / g ↦ deg f - deg g` to the field of rational
  functions.
* `P0102.Reembed.isFlag_valuationSubring`: a valuation with values in `ℤ ^ d`, with the residue
  field `K` and with the unit vectors as the values of `z_1, …, z_d`, gives a valuation ring as in
  `P0102.Reembed.IsFlag` with `q = 1`.
* `P0102.Reembed.exists_isFlag_fractionRing`: the valuation ring of the lexicographic degree
  satisfies `P0102.Reembed.IsFlag` with `q = 1`.

From the library: `MonomialOrder.lex`, `MonomialOrder.degree_mul`, `MonomialOrder.degree_add_le`,
`Valuation.extendToLocalization`, `Valuation.isEquiv_valuation_valuationSubring`.
-/

@[expose] public noncomputable section

universe w

open MvPolynomial
open scoped MonomialOrder WithZero

namespace P0102.Reembed

/-- The exponent of a monomial in `d` variables, as an element of the group `ℤ ^ d` with the
lexicographic order. -/
def lexExp (d : ℕ) : (Fin d →₀ ℕ) →+ Lex (Fin d → ℤ) where
  toFun c := toLex fun i => (c i : ℤ)
  map_zero' := congrArg toLex (funext fun i => by simp)
  map_add' a b := congrArg toLex (funext fun i => by simp)

/-- The map `lexExp` is strictly increasing for the lexicographic orders. -/
theorem lexExp_strictMono {d : ℕ} {a b : Fin d →₀ ℕ} (h : a ≺[MonomialOrder.lex] b) :
    lexExp d a < lexExp d b := by
  obtain ⟨i, hi, hlt⟩ := h
  exact ⟨i, fun j hj => congrArg (Nat.cast : ℕ → ℤ) (hi j hj), Int.ofNat_lt.2 hlt⟩

theorem lexExp_mono {d : ℕ} {a b : Fin d →₀ ℕ} (h : a ≼[MonomialOrder.lex] b) :
    lexExp d a ≤ lexExp d b := by
  rcases h.lt_or_eq with h | h
  · exact (lexExp_strictMono h).le
  · rw [MonomialOrder.lex.toSyn.injective h]

theorem lexExp_injective (d : ℕ) : Function.Injective (lexExp d) := fun _ _ h =>
  Finsupp.ext fun i => Int.ofNat_inj.1 (congrFun h i)

theorem lexExp_single {d : ℕ} (i : Fin d) :
    lexExp d (Finsupp.single i 1) = toLex (Pi.single i 1) :=
  congrArg toLex (funext fun j => by
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h, Finsupp.single_eq_of_ne h])

section

variable (K : Type w) [Field K] (d : ℕ)

open scoped Classical in
/-- The valuation of the lexicographic degree on the ring of polynomials. -/
def lexVal : Valuation (MvPolynomial (Fin d) K) (Lex (Fin d → ℤ))ᵐ⁰ where
  toFun f := if f = 0 then 0 else WithZero.exp (lexExp d (MonomialOrder.lex.degree f))
  map_zero' := by simp
  map_one' := by simp
  map_mul' f g := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    simp [hf, hg, MonomialOrder.degree_mul hf hg]
  map_add_le_max' f g := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    rcases eq_or_ne (f + g) 0 with h | h
    · simp [h]
    simp only [hf, hg, h, ite_false, le_max_iff, WithZero.exp_le_exp]
    exact (le_max_iff.1 MonomialOrder.degree_add_le).imp lexExp_mono lexExp_mono

variable {K d}

theorem lexVal_apply {f : MvPolynomial (Fin d) K} (hf : f ≠ 0) :
    lexVal K d f = WithZero.exp (lexExp d (MonomialOrder.lex.degree f)) := by
  classical exact ite_eq_right hf

theorem lexVal_ne_zero {f : MvPolynomial (Fin d) K} (hf : f ≠ 0) : lexVal K d f ≠ 0 := by
  rw [lexVal_apply hf]
  exact WithZero.exp_ne_zero

/-- Constants have a value of at most `1`. -/
theorem lexVal_C_le_one (c : K) : lexVal K d (C c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [lexVal_apply (C_ne_zero.2 hc), MonomialOrder.degree_C, map_zero, WithZero.exp_zero]

/-- The values of the variables are the unit vectors of `ℤ ^ d`. -/
theorem lexVal_X (i : Fin d) :
    lexVal K d (X i) = WithZero.exp (toLex (Pi.single i 1)) := by
  rw [lexVal_apply (X_ne_zero i), MonomialOrder.degree_X, lexExp_single]

/-- If `f` and `g` have the same leading exponent, then `f - c g` is zero or has a smaller one,
where `c` is the quotient of the leading coefficients. -/
theorem exists_lexVal_sub_lt {f g : MvPolynomial (Fin d) K} (hg : g ≠ 0)
    (h : lexVal K d f = lexVal K d g) : ∃ c : K, lexVal K d (f - C c * g) < lexVal K d g := by
  have hf : f ≠ 0 := by
    rintro rfl
    exact lexVal_ne_zero hg (h.symm.trans (map_zero _))
  have hdeg : MonomialOrder.lex.degree f = MonomialOrder.lex.degree g := by
    rw [lexVal_apply hf, lexVal_apply hg] at h
    exact lexExp_injective d (WithZero.exp_injective h)
  have hlc : MonomialOrder.lex.leadingCoeff g ≠ 0 := MonomialOrder.leadingCoeff_ne_zero_iff.2 hg
  refine ⟨MonomialOrder.lex.leadingCoeff f / MonomialOrder.lex.leadingCoeff g, ?_⟩
  set c := MonomialOrder.lex.leadingCoeff f / MonomialOrder.lex.leadingCoeff g with hc
  have hle : lexVal K d (f - C c * g) ≤ lexVal K d g := by
    refine (lexVal K d).map_sub_le h.le ?_
    rw [map_mul]
    exact mul_le_of_le_one_left' (lexVal_C_le_one c)
  refine lt_of_le_of_ne hle fun heq => ?_
  have h0 : f - C c * g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at heq
    exact lexVal_ne_zero hg heq.symm
  rw [lexVal_apply h0, lexVal_apply hg] at heq
  have hd := lexExp_injective d (WithZero.exp_injective heq)
  refine MonomialOrder.coeff_degree_ne_zero_iff (m := MonomialOrder.lex).2 h0 ?_
  rw [hd, AddMonoidAlgebra.coeff_sub_apply, coeff_C_mul]
  change f.coeff _ - c * MonomialOrder.lex.leadingCoeff g = 0
  rw [← hdeg, hc, div_mul_cancel₀ _ hlc]
  exact sub_self _

/-- The valuation of the lexicographic degree on the field of rational functions. -/
def lexFracVal (K : Type w) [Field K] (d : ℕ) :
    Valuation (FractionRing (MvPolynomial (Fin d) K)) (Lex (Fin d → ℤ))ᵐ⁰ :=
  (lexVal K d).extendToLocalization (S := nonZeroDivisors (MvPolynomial (Fin d) K))
    (fun _ hf => lexVal_ne_zero (nonZeroDivisors.ne_zero hf)) _

/-- On polynomials the two valuations agree. -/
theorem lexFracVal_algebraMap (f : MvPolynomial (Fin d) K) :
    lexFracVal K d (algebraMap _ _ f) = lexVal K d f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ f

/-- The valuation ring of the lexicographic degree contains `K`. -/
theorem lexFracVal_algebraMap_le_one (c : K) :
    lexFracVal K d (algebraMap K (FractionRing (MvPolynomial (Fin d) K)) c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin d) K), lexFracVal_algebraMap]
  exact lexVal_C_le_one c

/-- The residue field of the valuation of the lexicographic degree is `K`. -/
theorem exists_lexFracVal_sub_lt_one {u : FractionRing (MvPolynomial (Fin d) K)}
    (hu : lexFracVal K d u = 1) :
    ∃ c : K, lexFracVal K d (u - algebraMap K (FractionRing (MvPolynomial (Fin d) K)) c) < 1 := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin d) K) u
  have hg0 := nonZeroDivisors.ne_zero hg
  have hv : lexVal K d g ≠ 0 := lexVal_ne_zero hg0
  rw [map_div₀, lexFracVal_algebraMap, lexFracVal_algebraMap, div_eq_one_iff_eq hv] at hu
  obtain ⟨c, hc⟩ := exists_lexVal_sub_lt hg0 hu
  refine ⟨c, ?_⟩
  have hg1 : algebraMap _ (FractionRing (MvPolynomial (Fin d) K)) g ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hg
  have heq : algebraMap _ (FractionRing (MvPolynomial (Fin d) K)) f / algebraMap _ _ g -
      algebraMap K _ c = algebraMap _ _ (f - C c * g) / algebraMap _ _ g := by
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin d) K), algebraMap_eq, map_sub, map_mul,
      sub_div, mul_div_cancel_right₀ _ hg1]
  rw [heq, map_div₀, lexFracVal_algebraMap, lexFracVal_algebraMap]
  exact (div_lt_one₀ (pos_iff_ne_zero.2 hv)).2 hc

end

/-- A product of powers of unit vectors, written multiplicatively. -/
theorem prod_exp_single_zpow {d : ℕ} (β : Fin d → ℤ) :
    ∏ i, WithZero.exp (toLex (Pi.single i 1 : Fin d → ℤ)) ^ β i = WithZero.exp (toLex β) := by
  let e : Multiplicative (Fin d → ℤ) →* (Lex (Fin d → ℤ))ᵐ⁰ :=
    WithZero.coeMonoidHom.comp (toLexAddEquiv (Fin d → ℤ)).toAddMonoidHom.toMultiplicative
  have he (b : Fin d → ℤ) : e (Multiplicative.ofAdd b) = WithZero.exp (toLex b) := rfl
  calc ∏ i, WithZero.exp (toLex (Pi.single i 1 : Fin d → ℤ)) ^ β i
      = e (∏ i, Multiplicative.ofAdd (Pi.single i 1) ^ β i) := by
        simp only [map_prod, map_zpow, he]
    _ = e (Multiplicative.ofAdd (∑ i, Pi.single i (β i))) := by
        simp only [ofAdd_sum, ← ofAdd_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]
    _ = WithZero.exp (toLex β) := by rw [Finset.univ_sum_single, he]

/-- Let `v` be a valuation of an extension `F` of `K` with values in the group `ℤ ^ d` with the
lexicographic order, let `K` be its residue field, and let the values of `z_1, …, z_d` be the
unit vectors. Then the valuation ring of `v` is as in `P0102.Reembed.IsFlag`, with `q = 1`. -/
theorem isFlag_valuationSubring {K : Type w} {F : Type*} [Field K] [Field F] [Algebra K F] {d : ℕ}
    (v : Valuation F (Lex (Fin d → ℤ))ᵐ⁰) (hK : ∀ c : K, v (algebraMap K F c) ≤ 1)
    (hres : ∀ u, v u = 1 → ∃ c : K, v (u - algebraMap K F c) < 1) {z : Fin d → F}
    (hz : ∀ i, v (z i) = WithZero.exp (toLex (Pi.single i 1))) :
    IsFlag K v.valuationSubring z 1 := by
  have h := v.isEquiv_valuation_valuationSubring
  have hprod (β : Fin d → ℤ) : v (∏ i, z i ^ β i) = WithZero.exp (toLex β) := by
    simp only [map_prod, map_zpow₀, hz, prod_exp_single_zpow]
  have hO (β : Fin d → ℤ) : ∏ i, v.valuationSubring.valuation (z i) ^ β i =
      v.valuationSubring.valuation (∏ i, z i ^ β i) := by
    simp only [map_prod, map_zpow₀]
  refine ⟨hK, fun u hu => ?_, one_pos, fun i h0 => ?_, fun x hx => ?_, fun β hβ => ?_⟩
  · rcases ((v.mem_valuationSubring_iff u).1 hu).lt_or_eq with h1 | h1
    · exact ⟨0, h.lt_one_iff_lt_one.1 (by rwa [map_zero, sub_zero])⟩
    · exact (hres u h1).imp fun c hc => h.lt_one_iff_lt_one.1 hc
  · have h1 := hz i
    rw [h0, map_zero] at h1
    exact WithZero.exp_ne_zero h1.symm
  · refine ⟨ofLex (WithZero.log (v x)), ?_⟩
    rw [pow_one, hO, ← h.eq_iff, hprod, toLex_ofLex, WithZero.exp_log (v.ne_zero_iff.2 hx)]
  · rw [hO, ← h.eq_one_iff_eq_one, hprod, WithZero.exp_eq_one] at hβ
    exact toLex.injective hβ

/-- The valuation ring of the lexicographic degree on the field of rational functions. -/
theorem exists_isFlag_fractionRing (K : Type w) [Field K] (d : ℕ) :
    ∃ O : ValuationSubring (FractionRing (MvPolynomial (Fin d) K)),
      IsFlag K O (fun i => algebraMap (MvPolynomial (Fin d) K)
        (FractionRing (MvPolynomial (Fin d) K)) (MvPolynomial.X i)) 1 :=
  ⟨_, isFlag_valuationSubring (lexFracVal K d) lexFracVal_algebraMap_le_one
    (fun _ => exists_lexFracVal_sub_lt_one)
    fun i => (lexFracVal_algebraMap (X i)).trans (lexVal_X i)⟩

end P0102.Reembed
