module

public import Formalized.Common.RingTerm
public import Formalized.P0045.Criterion
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.RingTheory.HahnSeries.Valuation
import Formalized.Common.HahnFrobenius
import Formalized.Common.HahnValuation
import Mathlib.FieldTheory.Finite.GaloisField
import PaperLib.RingTheory.NovikovSeries.HahnEmbedding
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.RingTheory.HahnSeries.Map

/-!
# P0045: generalized power series with rational exponents over a finite field

Let `F` be a finite field with `q` elements, and let `K` be the field of the generalized power
series `∑ a γ * t ^ γ` with coefficients `a γ` in `F` and exponents `γ` in `ℚ`. Such a series has a
well-ordered support. We write `|x|` for the value of `x` in multiplicative notation, so that `|x|`
is small if all exponents of `x` are large. We prove the facts on `K` that are needed for the
criterion in `Formalized.P0045.Criterion`.

* `P0045.exists_pow_card_sub_eq_iff`: an element of `K` is of the form `w ^ q - w` if and only if
  its constant term is zero. For the nontrivial direction let `k` be an algebraic closure of `F`.
  The field of the series with coefficients in `k` is algebraically closed, because `ℚ` is
  divisible. So there is a solution `w` with coefficients in `k`. Let `σ` be the automorphism that
  raises all coefficients to the power `q`. Then `d = σ w - w` satisfies `d ^ q = d`, and the
  constant term of `d` is zero. Hence `d = 0`, and the coefficients of `w` lie in `F`.
* `P0045.redFormula` and `P0045.belowFormula` are formulas in the language of rings. In `K`, the
  first one says that the constant term of `y * x` is not zero (`P0045.realize_redFormula`). The
  second one is a substitute for the relation `|x| < |e|`: it holds if `|x| < |e|`, and if it holds
  then `|x| ≤ |e|` (`P0045.realize_belowFormula_of_valuation_lt`,
  `P0045.valuation_le_of_realize_belowFormula`).
* `P0045.digits F S` is the series `∑ t ^ j` with `j ∈ S`, for a set `S` of natural numbers. The
  constant term of its product with `t ^ (-i)` is the coefficient at `i`. So it is not zero if and
  only if `i ∈ S` (`P0045.coeff_zero_digits_mul_invPow`). The series of the digits up to `i` and the
  series of all digits are near for `t ^ (-i)` (`P0045.near_digits`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Polynomial
open scoped HahnSeries WithZero

universe u

namespace P0045

/-! ### The equation `w ^ q - w = s` -/

section Equation

variable {F : Type u} [Field F]

/-- The constant term of the `p ^ f`-th power of a series in characteristic `p`. -/
theorem coeff_zero_pow_pow (p f : ℕ) [Fact p.Prime] [CharP F p] (w : F⟦ℚ⟧) :
    (w ^ p ^ f).coeff 0 = w.coeff 0 ^ p ^ f := by
  induction f with
  | zero => simp
  | succ f ih =>
    have h := HahnSeries.coeff_pow_char_smul p (w ^ p ^ f) 0
    rw [smul_zero, ih] at h
    rw [pow_succ, pow_mul, h, pow_mul]

/-- **The equation `w ^ q - w = s`.** Let `F` be a finite field with `q` elements. There is a
generalized power series `w` over `F` with `w ^ q - w = s` if and only if the constant term of `s`
is zero. -/
theorem exists_pow_card_sub_eq_iff [Finite F] {s : F⟦ℚ⟧} :
    (∃ w, w ^ Nat.card F - w = s) ↔ s.coeff 0 = 0 := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨p, hp⟩ := CharP.exists F
  obtain ⟨f, hp', hf⟩ := FiniteField.card F p
  rw [← Nat.card_eq_fintype_card] at hf
  have : Fact p.Prime := ⟨hp'⟩
  refine ⟨?_, fun hs => ?_⟩
  · rintro ⟨w, rfl⟩
    rw [HahnSeries.coeff_sub, hf, coeff_zero_pow_pow, ← hf, Nat.card_eq_fintype_card,
      FiniteField.pow_card, sub_self]
  -- a solution `w` over the algebraic closure `k` of `F`
  let k := AlgebraicClosure F
  have : CharP k p := charP_of_injective_algebraMap (algebraMap F k).injective p
  have : IsAlgClosed k⟦ℚ⟧ := HahnSeries.isAlgClosed_of_isAlgClosed_of_divisibleBy
  let i : F⟦ℚ⟧ →+* k⟦ℚ⟧ := HahnSeries.mapRingHom (algebraMap F k)
  have hq : Nat.card F ≠ 0 := Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  have hq₁ : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨w, hw⟩ : ∃ w : k⟦ℚ⟧, w ^ Nat.card F - w = i s := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ Nat.card F - X - C (i s) : k⟦ℚ⟧[X]) (by
      rw [show (X ^ Nat.card F - X - C (i s) : k⟦ℚ⟧[X]) = X ^ Nat.card F - (X + C (i s)) by ring,
        degree_sub_eq_left_of_degree_lt] <;> simp [Fintype.one_lt_card])
    exact ⟨w, by simpa [sub_eq_zero] using hw⟩
  -- the automorphism `σ` that applies `c ↦ c ^ q` to the coefficients fixes `w`
  let φ : k ≃+* k := (FiniteField.frobeniusAlgEquivOfAlgebraic F k).toRingEquiv
  have hφ (c : k) : φ c = c ^ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    rfl
  let σ : k⟦ℚ⟧ ≃+* k⟦ℚ⟧ := HahnSeries.mapRingEquiv φ
  have hσ (x : k⟦ℚ⟧) (γ : ℚ) : (σ x).coeff γ = x.coeff γ ^ Nat.card F := by
    rw [← hφ, HahnSeries.mapRingEquiv_apply, HahnSeries.coeff_mapRingHom]
    rfl
  have hσs : σ (i s) = i s := by
    ext γ
    rw [hσ]
    exact (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap _).2
      ⟨s.coeff γ, (HahnSeries.coeff_mapRingHom _ _ _).symm⟩
  have hσw : σ w = w := by
    have h₀ : (σ w - w).coeff 0 = 0 := by
      have h := congrArg (fun x : k⟦ℚ⟧ => x.coeff 0) hw
      simp only [HahnSeries.coeff_sub, i, HahnSeries.coeff_mapRingHom, hs, map_zero] at h
      rw [HahnSeries.coeff_sub, hσ, ← h, hf, coeff_zero_pow_pow]
    have h₁ : (σ w - w) ^ Nat.card F = σ w - w := by
      have h : σ w ^ Nat.card F - σ w = i s := by rw [← map_pow, ← map_sub, hw, hσs]
      have h' : (σ w - w) ^ Nat.card F = σ w ^ Nat.card F - w ^ Nat.card F := by
        rw [hf]
        exact sub_pow_char_pow (σ w) w f
      rw [h', sub_eq_iff_eq_add.1 h, sub_eq_iff_eq_add.1 hw]
      ring
    by_contra hne
    have hne' : σ w - w ≠ 0 := sub_ne_zero.2 hne
    have h₂ := congrArg HahnSeries.order h₁
    rw [HahnSeries.order_pow, nsmul_eq_mul] at h₂
    have h₃ : (σ w - w).order = 0 := by
      have : ((Nat.card F : ℚ) - 1) * (σ w - w).order = 0 := by linear_combination h₂
      refine (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ?_)
      exact_mod_cast hq₁.ne'
    exact hne' (HahnSeries.coeff_order_eq_zero.1 (by rwa [h₃]))
  -- hence the coefficients of `w` lie in `F`
  obtain ⟨y, hy⟩ : ∃ y : F⟦ℚ⟧, i y = w := HahnSeries.mem_map_rangeS.2 fun γ => by
    have h := hσ w γ
    rw [hσw] at h
    exact (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap _).1 h.symm
  exact ⟨y, i.injective (by rw [map_sub, map_pow, hy, hw])⟩

end Equation

/-! ### The formulas -/

section Formulas

/-- The formula `¬ ∃ w, w ^ q = w + y * x` in the variables `y` and `x`. It says that `y * x` is not
of the form `w ^ q - w`. -/
def redFormula (q : ℕ) : Language.ring.Formula (Fin 2) :=
  ∼(∃' (Ring.termPow (&0) q =' (&0 + .var (.inl 0) * .var (.inl 1))))

/-- The formula `∃ w, x * w ^ q + e * w = e * w ^ q + x * w + x` in the variables `x` and `e`. It
says that `x * (s - 1) = e * s` for some `s` of the form `w ^ q - w`. -/
def belowFormula (q : ℕ) : Language.ring.Formula (Fin 2) :=
  ∃' ((.var (.inl 0) * Ring.termPow (&0) q + .var (.inl 1) * &0) ='
    (.var (.inl 1) * Ring.termPow (&0) q + .var (.inl 0) * &0 + .var (.inl 0)))

variable {F : Type u} [Field F] [Finite F] [Ring.CompatibleRing F⟦ℚ⟧]

/-- In the field of generalized power series over a finite field with `q` elements, the formula
`P0045.redFormula q` says that the constant term of `y * x` is not zero. -/
theorem realize_redFormula {y x : F⟦ℚ⟧} :
    (redFormula (Nat.card F)).Realize ![y, x] ↔ (y * x).coeff 0 ≠ 0 := by
  rw [Ne, ← exists_pow_card_sub_eq_iff]
  simp only [redFormula, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual]
  refine not_congr (exists_congr fun w => ?_)
  have : w ^ Nat.card F = w + y * x ↔ w ^ Nat.card F - w = y * x :=
    ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  simpa [Fin.snoc] using this

/-- In the field of generalized power series over a finite field with `q` elements, the formula
`P0045.belowFormula q` says that `x * (s - 1) = e * s` for some series `s` with constant term
zero. -/
theorem realize_belowFormula {x e : F⟦ℚ⟧} : (belowFormula (Nat.card F)).Realize ![x, e] ↔
    ∃ s : F⟦ℚ⟧, s.coeff 0 = 0 ∧ x * (s - 1) = e * s := by
  have h : (belowFormula (Nat.card F)).Realize ![x, e] ↔
      ∃ w : F⟦ℚ⟧, x * (w ^ Nat.card F - w - 1) = e * (w ^ Nat.card F - w) := by
    simp only [belowFormula, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_bdEqual]
    refine exists_congr fun w => ?_
    have : x * w ^ Nat.card F + e * w = e * w ^ Nat.card F + x * w + x ↔
        x * (w ^ Nat.card F - w - 1) = e * (w ^ Nat.card F - w) :=
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    simpa [Fin.snoc] using this
  rw [h]
  refine ⟨fun ⟨w, hw⟩ => ⟨_, exists_pow_card_sub_eq_iff.1 ⟨w, rfl⟩, hw⟩, fun ⟨s, hs, h⟩ => ?_⟩
  obtain ⟨w, rfl⟩ := exists_pow_card_sub_eq_iff.2 hs
  exact ⟨w, h⟩

omit [Finite F] [Ring.CompatibleRing F⟦ℚ⟧] in
/-- The constant term of a series in the maximal ideal is zero. -/
theorem coeff_zero_eq_zero_of_valuation_lt_one {x : F⟦ℚ⟧} (hx : HahnSeries.valuation ℚ F x < 1) :
    x.coeff 0 = 0 := by
  have h := HahnSeries.valuation_lt_exp_neg_iff (x := x) 0
  rw [neg_zero, WithZero.exp_zero] at h
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop (h.1 hx)

/-- **Lower bound.** If the value `|x|` is smaller than `|e|`, then `P0045.belowFormula q` holds for
`x` and `e`. Here `|x|` is the multiplicative valuation, so `|x| < |e|` says that the order of `x`
is larger than the one of `e`. -/
theorem realize_belowFormula_of_valuation_lt {x e : F⟦ℚ⟧}
    (h : HahnSeries.valuation ℚ F x < HahnSeries.valuation ℚ F e) :
    (belowFormula (Nat.card F)).Realize ![x, e] := by
  have hv : HahnSeries.valuation ℚ F (x - e) = HahnSeries.valuation ℚ F e :=
    Valuation.map_sub_eq_of_lt_right _ h
  have he : HahnSeries.valuation ℚ F e ≠ 0 := (zero_le.trans_lt h).ne'
  have hxe : x - e ≠ 0 := fun h' => he (by rw [← hv, h', map_zero])
  refine realize_belowFormula.2 ⟨x / (x - e), coeff_zero_eq_zero_of_valuation_lt_one ?_, ?_⟩
  · rw [map_div₀, hv]
    exact (div_lt_one₀ (pos_iff_ne_zero.2 he)).2 h
  · field_simp
    ring

/-- **Upper bound.** If `P0045.belowFormula q` holds for `x` and `e`, then `|x| ≤ |e|`. -/
theorem valuation_le_of_realize_belowFormula {x e : F⟦ℚ⟧}
    (h : (belowFormula (Nat.card F)).Realize ![x, e]) :
    HahnSeries.valuation ℚ F x ≤ HahnSeries.valuation ℚ F e := by
  obtain ⟨s, hs, h⟩ := realize_belowFormula.1 h
  have h₁ : 1 ≤ HahnSeries.valuation ℚ F (s - 1) := by
    by_contra h'
    have := coeff_zero_eq_zero_of_valuation_lt_one (not_le.1 h')
    simp [hs] at this
  have h₂ : HahnSeries.valuation ℚ F s ≤ HahnSeries.valuation ℚ F (s - 1) := by
    have := (HahnSeries.valuation ℚ F).map_add (s - 1) 1
    rwa [sub_add_cancel, map_one, max_eq_left h₁] at this
  refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le h₁)
  rw [← map_mul, h, map_mul]
  exact mul_le_mul_right h₂ _

end Formulas

/-! ### Digits -/

section Digits

variable (F : Type u) [Field F]

open scoped Classical in
/-- The series `∑ t ^ j`, where the exponent `j` runs through the set `S` of natural numbers. -/
noncomputable def digits (S : Set ℕ) : F⟦ℚ⟧ where
  coeff γ := if ∃ j ∈ S, (j : ℚ) = γ then 1 else 0
  isPWO_support' := by
    refine ((Set.isPWO_of_wellQuasiOrderedLE S).image_of_monotone (Nat.mono_cast (α := ℚ))).mono ?_
    intro γ hγ
    by_contra h
    exact hγ (ite_eq_right h)

open scoped Classical in
theorem coeff_digits_natCast (S : Set ℕ) (i : ℕ) :
    (digits F S).coeff (i : ℚ) = if i ∈ S then 1 else 0 := by
  simp [digits]

/-- The element `t ^ (-i)` of the field of generalized power series. -/
noncomputable def invPow (i : ℕ) : F⟦ℚ⟧ := HahnSeries.single (-(i : ℚ)) 1

theorem valuation_invPow (i : ℕ) :
    HahnSeries.valuation ℚ F (invPow F i) = WithZero.exp (i : ℚ) := by
  rw [invPow, HahnSeries.valuation_single _ one_ne_zero, neg_neg]

/-- **The digits.** The constant term of the product of `∑ t ^ j`, `j ∈ S`, and `t ^ (-i)` is not
zero if and only if `i ∈ S`. -/
theorem coeff_zero_digits_mul_invPow (S : Set ℕ) (i : ℕ) :
    (digits F S * invPow F i).coeff 0 ≠ 0 ↔ i ∈ S := by
  classical
  have h := HahnSeries.coeff_mul_single_add (x := digits F S) (a := (i : ℚ)) (b := -(i : ℚ))
    (r := (1 : F))
  rw [add_neg_cancel, mul_one, coeff_digits_natCast] at h
  rw [invPow, h]
  by_cases hi : i ∈ S <;> simp [hi]

/-- The series of the digits up to `i` is close to the series of all digits. -/
theorem valuation_digits_sub_mul_invPow_lt (S : Set ℕ) (i : ℕ) :
    HahnSeries.valuation ℚ F ((digits F (S ∩ Set.Iic i) - digits F S) * invPow F i) < 1 := by
  have h : HahnSeries.valuation ℚ F (digits F (S ∩ Set.Iic i) - digits F S) <
      WithZero.exp (-(i : ℚ)) := by
    rw [HahnSeries.valuation_lt_exp_neg_iff]
    by_contra h
    obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.1 ((not_lt.1 h).trans_lt (WithTop.coe_lt_top _)).ne
    have hγi : γ ≤ i := by rwa [← hγ, not_lt, WithTop.coe_le_coe] at h
    refine HahnSeries.coeff_orderTop_ne hγ.symm ?_
    have : (∃ j ∈ S ∩ Set.Iic i, (j : ℚ) = γ) ↔ ∃ j ∈ S, (j : ℚ) = γ := by
      refine ⟨fun ⟨j, hj, h⟩ => ⟨j, hj.1, h⟩, fun ⟨j, hj, h⟩ => ⟨j, ⟨hj, ?_⟩, h⟩⟩
      rw [← h] at hγi
      exact_mod_cast hγi
    rw [HahnSeries.coeff_sub, sub_eq_zero]
    by_cases h' : ∃ j ∈ S, (j : ℚ) = γ
    · exact (ite_eq_left (this.2 h')).trans (ite_eq_left h').symm
    · exact (ite_eq_right (mt this.1 h')).trans (ite_eq_right h').symm
  rw [map_mul, valuation_invPow]
  calc _ < WithZero.exp (-(i : ℚ)) * WithZero.exp (i : ℚ) := by
        gcongr
        exact WithZero.exp_pos
    _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]

variable {F} [Finite F] [Ring.CompatibleRing F⟦ℚ⟧]

/-- The series of the digits up to `i` and the series of all digits are near for `t ^ (-i)`. -/
theorem near_digits (S : Set ℕ) (i : ℕ) : Near (redFormula (Nat.card F)) (belowFormula (Nat.card F))
    (invPow F i) (digits F (S ∩ Set.Iic i)) (digits F S) := by
  intro x hx
  have h : ((digits F (S ∩ Set.Iic i) - digits F S) * x).coeff 0 = 0 := by
    refine coeff_zero_eq_zero_of_valuation_lt_one
      (lt_of_le_of_lt ?_ (valuation_digits_sub_mul_invPow_lt F S i))
    rw [map_mul, map_mul]
    exact mul_le_mul_right (valuation_le_of_realize_belowFormula hx) _
  rw [sub_mul, HahnSeries.coeff_sub, sub_eq_zero] at h
  rw [realize_redFormula, realize_redFormula, h]

/-- Every element `c` lies below almost all powers `t ^ (-i)`. -/
theorem eventually_below_invPow (c : F⟦ℚ⟧) :
    ∀ᶠ i in Filter.atTop, Below (belowFormula (Nat.card F)) c (invPow F i) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-c.order)
  filter_upwards [Filter.eventually_ge_atTop m] with i hi
  have h : HahnSeries.valuation ℚ F c < HahnSeries.valuation ℚ F (invPow F i) := by
    rw [valuation_invPow]
    rcases eq_or_ne c 0 with rfl | hc
    · rw [map_zero]
      exact WithZero.exp_pos
    · rw [HahnSeries.valuation_eq_exp_neg_order hc, WithZero.exp_lt_exp]
      exact hm.trans_le (by exact_mod_cast hi)
  exact ⟨realize_belowFormula_of_valuation_lt h, fun x hx =>
    realize_belowFormula_of_valuation_lt ((valuation_le_of_realize_belowFormula hx).trans_lt h)⟩

end Digits

end P0045
