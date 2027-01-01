module

public import Formalized.P0087.Elimination.Defs
import Formalized.Common.HahnField.ModelComplete
import Formalized.P0087.Elimination.Transfer
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.RingTheory.HahnSeries.Multiplication

/-!
# P0087: elimination down to additive conditions with roots

Let `F` be a finite field with `q` elements and characteristic `p`, and let `K = F((t^ℚ))`. For
`q > 2`, not every formula is equivalent in `K` to a Boolean combination of additive conditions. We
show that this becomes true if one may also substitute the values of a certain function `r`
(`P0087.exists_rConditions`), and then negations are not needed: every formula of the language of
valued fields is equivalent in `K` to a finite disjunction of finite conjunctions of conditions
`∃ w, c₀(x) w + c₁(x) w ^ p + … + c_m(x) w ^ (p ^ m) = g(x)`, where the `c_i` and `g` are terms that
are built with addition, multiplication, constants for the elements of `F` and the function `r`.

For `a ≠ 0` with the leading coefficient `c`, the element `r(a)` is the only element with the
leading coefficient `1` and `a = c r(a) ^ (q - 1)` (`P0087.root_spec`, `P0087.root_unique`).
Moreover, `r(0) = 0`. For `q = 2`, the function `r` is the identity (`P0087.root_eq_self`).

The theorem is the general theorem `P0087.exists_finset_condSet` for the ring of all functions that
are given by such terms.
-/

@[expose] public section

open FirstOrder FirstOrder.Language TauCeti HahnField
open scoped HahnSeries

universe u

namespace P0087

/-! ### Roots of elements with the leading coefficient `1` -/

section Root

variable {F : Type u} [Field F]

/-- The `(q - 1)`-th roots of unity in `F((t^ℚ))` are constants. -/
theorem exists_C_eq_of_pow_eq_one [Finite F] {z : F⟦ℚ⟧} (hz : z ^ (Nat.card F - 1) = 1) :
    ∃ c : F, c ≠ 0 ∧ HahnSeries.C c = z := by
  let : Algebra F F⟦ℚ⟧ := (HahnSeries.C : F →+* F⟦ℚ⟧).toAlgebra
  have hF : 1 < Nat.card F := Finite.one_lt_card
  have h1 : z ^ Nat.card F = z := by
    rw [← Nat.sub_add_cancel hF.le, pow_succ, hz, one_mul]
  obtain ⟨c, hc⟩ := (FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap z).1 h1
  refine ⟨c, ?_, hc⟩
  rintro rfl
  rw [map_zero] at hc
  rw [← hc, zero_pow (by omega)] at hz
  exact zero_ne_one hz

theorem leadingCoeff_C_mul (c : F) (b : F⟦ℚ⟧) :
    (HahnSeries.C c * b).leadingCoeff = c * b.leadingCoeff := by
  rw [HahnSeries.leadingCoeff_mul, HahnSeries.C_apply, HahnSeries.leadingCoeff_of_single]

/-- For every `a ≠ 0` in `F((t^ℚ))` there is an element `b` with the leading coefficient `1` such
that `a = c b ^ (q - 1)`, where `c` is the leading coefficient of `a`. -/
theorem exists_leadingCoeff_eq_one_and_eq_mul_pow [Finite F] {a : F⟦ℚ⟧} (ha : a ≠ 0) :
    ∃ b : F⟦ℚ⟧, b.leadingCoeff = 1 ∧
      a = HahnSeries.C a.leadingCoeff * b ^ (Nat.card F - 1) := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨p, f, _, _, hf, hq⟩ := exists_charP_natCard_eq_pow F
  have hp : p.Prime := Fact.out
  have hF : 1 < Nat.card F := Finite.one_lt_card
  have hF0 : Nat.card F - 1 ≠ 0 := by omega
  have hpow (x : F) (hx : x ≠ 0) : x ^ (Nat.card F - 1) = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  obtain ⟨A, _, _, _, V, σ, ι, hσ, -, hι, hι'⟩ := exists_isFrobeniusLift_hahnSeries F hq
  -- a root `b₀` in the algebraically closed field, which `σ` multiplies by a root of unity `ζ`
  obtain ⟨b₀, hb₀⟩ := IsAlgClosed.exists_pow_nat_eq (ι a) (Nat.pos_of_ne_zero hF0)
  have hιa : ι a ≠ 0 := by rwa [Ne, map_eq_zero]
  have hb₀0 : b₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow hF0] at hb₀
    exact hιa hb₀.symm
  set ζ := σ b₀ / b₀ with hζ
  have hζ1 : ζ ^ (Nat.card F - 1) = 1 := by
    rw [hζ, div_pow, ← map_pow, hb₀, hι, div_self hιa]
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF0] at hζ1
    exact zero_ne_one hζ1
  -- we correct it by another root of unity
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_pow_nat_eq ζ⁻¹ (Nat.pos_of_ne_zero hF0)
  have hσξ : σ ξ = ξ ^ Nat.card F := by
    have h1 : ξ ^ ((Nat.card F - 1) * (Nat.card F - 1)) = 1 := by
      rw [pow_mul, hξ, inv_pow, hζ1, inv_one]
    have hcop : p.Coprime ((Nat.card F - 1) * (Nat.card F - 1)) := by
      rw [Nat.coprime_mul_iff_right, and_self, hp.coprime_iff_not_dvd]
      intro hdvd
      have h2 : p ∣ Nat.card F := by rw [hq]; exact dvd_pow_self p hf.ne'
      have h3 := (Nat.dvd_sub h2 hdvd)
      rw [Nat.sub_sub_self hF.le] at h3
      exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
    have hpos : 0 < (Nat.card F - 1) * (Nat.card F - 1) := by positivity
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).1
      (Nat.ModEq.pow_totient hcop).symm
    rw [hq]
    refine hσ.apply_eq_pow (Nat.totient_pos.2 hpos) ?_
    have h2 := Nat.one_le_pow (Nat.totient ((Nat.card F - 1) * (Nat.card F - 1))) p hp.pos
    rw [← Nat.sub_add_cancel h2, hm, pow_succ, pow_mul, h1, one_pow, one_mul]
  obtain ⟨b₁, hb₁⟩ := hι' (ξ * b₀) (by
    have h1 : σ b₀ = ζ * b₀ := (div_mul_cancel₀ _ hb₀0).symm
    rw [map_mul, hσξ, h1, ← Nat.sub_add_cancel hF.le, pow_succ, hξ]
    field_simp)
  -- so there is a root in `F((t^ℚ))` of a constant multiple of `a`
  have hb₁' : ι (b₁ ^ (Nat.card F - 1) / a) = ζ⁻¹ := by
    rw [map_div₀, map_pow, hb₁, mul_pow, hξ, hb₀, mul_div_cancel_right₀ _ hιa]
  obtain ⟨c, hc0, hc⟩ := exists_C_eq_of_pow_eq_one (z := b₁ ^ (Nat.card F - 1) / a)
    (ι.injective (by rw [map_pow, hb₁', inv_pow, hζ1, inv_one, map_one]))
  have hb₁a : b₁ ^ (Nat.card F - 1) = HahnSeries.C c * a := by rw [hc, div_mul_cancel₀ _ ha]
  have hb₁0 : b₁ ≠ 0 := by
    rintro rfl
    rw [zero_pow hF0] at hb₁a
    exact mul_ne_zero ((map_ne_zero _).2 hc0) ha hb₁a.symm
  have hl : b₁.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 hb₁0
  set b := HahnSeries.C b₁.leadingCoeff⁻¹ * b₁ with hb
  have hb1 : b.leadingCoeff = 1 := by rw [hb, leadingCoeff_C_mul, inv_mul_cancel₀ hl]
  have hba : b ^ (Nat.card F - 1) = HahnSeries.C c * a := by
    rw [hb, mul_pow, ← map_pow, hpow _ (inv_ne_zero hl), map_one, one_mul, hb₁a]
  have ha' : a = HahnSeries.C c⁻¹ * b ^ (Nat.card F - 1) := by
    rw [hba, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
  refine ⟨b, hb1, ?_⟩
  have h1 : a.leadingCoeff = c⁻¹ := by
    rw [ha', leadingCoeff_C_mul, HahnSeries.leadingCoeff_pow, hb1, one_pow, mul_one]
  rw [h1]
  exact ha'

/-- The defining property of `r(a)` for `a ≠ 0`: the leading coefficient of `r(a)` is `1`, and
`a = c r(a) ^ (q - 1)`, where `c` is the leading coefficient of `a`. -/
theorem root_spec [Finite F] {a : F⟦ℚ⟧} (ha : a ≠ 0) :
    (root a).leadingCoeff = 1 ∧
      a = HahnSeries.C a.leadingCoeff * root a ^ (Nat.card F - 1) := by
  have h : a ≠ 0 ∧ ∃ b : F⟦ℚ⟧, b.leadingCoeff = 1 ∧
      a = HahnSeries.C a.leadingCoeff * b ^ (Nat.card F - 1) :=
    ⟨ha, exists_leadingCoeff_eq_one_and_eq_mul_pow ha⟩
  rw [root, dite_eq_left h]
  exact h.2.choose_spec

theorem root_zero : root (0 : F⟦ℚ⟧) = 0 := by
  rw [root, dite_eq_right fun h => h.1 rfl]

/-- The element `r(a)` is the only one with its defining property. -/
theorem root_unique [Finite F] {a b : F⟦ℚ⟧} (ha : a ≠ 0) (hb : b.leadingCoeff = 1)
    (hab : a = HahnSeries.C a.leadingCoeff * b ^ (Nat.card F - 1)) : root a = b := by
  obtain ⟨h1, h2⟩ := root_spec ha
  have hl : (HahnSeries.C a.leadingCoeff : F⟦ℚ⟧) ≠ 0 :=
    (map_ne_zero _).2 (HahnSeries.leadingCoeff_ne_zero.2 ha)
  have h3 : root a ^ (Nat.card F - 1) = b ^ (Nat.card F - 1) :=
    mul_left_cancel₀ hl (h2.symm.trans hab)
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [HahnSeries.leadingCoeff_zero] at hb
    exact zero_ne_one hb
  obtain ⟨c, -, hc⟩ := exists_C_eq_of_pow_eq_one (z := root a / b) (by
    rw [div_pow, h3, div_self (pow_ne_zero _ hb0)])
  have h4 : root a = HahnSeries.C c * b := by rw [hc, div_mul_cancel₀ _ hb0]
  have h5 : c = 1 := by
    have h6 := congrArg HahnSeries.leadingCoeff h4
    rw [leadingCoeff_C_mul, h1, hb, mul_one] at h6
    exact h6.symm
  rw [h4, h5, map_one, one_mul]

/-- For the field with two elements, the function `r` is the identity. -/
theorem root_eq_self (hF : Nat.card F = 2) (a : F⟦ℚ⟧) : root a = a := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype F := Fintype.ofFinite F
  rcases eq_or_ne a 0 with rfl | ha
  · exact root_zero
  · have h1 : a.leadingCoeff = 1 := by
      have h2 := FiniteField.pow_card_sub_one_eq_one _ (HahnSeries.leadingCoeff_ne_zero.2 ha)
      rwa [← Nat.card_eq_fintype_card, hF, pow_one] at h2
    exact root_unique ha h1 (by rw [h1, hF, map_one, one_mul, pow_one])

end Root

/-! ### The theorem -/

/-- The ring of all functions that are given by `r`-terms. -/
def rTermFunctions (F : Type*) [Field F] (α : Type*) : Subring ((α → F⟦ℚ⟧) → F⟦ℚ⟧) where
  carrier := {h | ∃ s : RTerm F α, (fun x => s.eval x) = h}
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨.mul s t, rfl⟩
  one_mem' := ⟨.const 1, funext fun _ => map_one _⟩
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨.add s t, rfl⟩
  zero_mem' := ⟨.const 0, funext fun _ => map_zero _⟩
  neg_mem' := by
    rintro _ ⟨s, rfl⟩
    refine ⟨.mul (.const (-1)) s, funext fun x => ?_⟩
    change HahnSeries.C (-1) * s.eval x = -s.eval x
    rw [map_neg, map_one, neg_one_mul]

/-- **Theorem.** Let `F` be a finite field of characteristic `p`. Then every formula of the language
of valued fields is equivalent in `F((t^ℚ))` to a finite disjunction of finite conjunctions of
additive `r`-conditions: there are finitely many finite sets `T` of additive `r`-conditions such
that the formula is true for a tuple `x` if and only if all conditions in one of the sets `T` are
true for `x`. -/
theorem exists_rConditions (F : Type u) [Field F] [Finite F] (p : ℕ) [CharP F p] {α : Type}
    [Finite α] (φ : valLang.Formula α) :
    ∃ S : Finset (Finset (RCondition F α)), ∀ x : α → F⟦ℚ⟧,
      (hahnRing F).Realize φ x ↔ ∃ T ∈ S, ∀ c ∈ T, c.Holds p x := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have hF : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨T, hT⟩ := exists_finset_condSet F p (rTermFunctions F α)
    (fun c => ⟨.const c, rfl⟩) (by
      rintro _ ⟨s, rfl⟩
      refine ⟨_, ⟨.root s, rfl⟩, fun x => ?_⟩
      rcases eq_or_ne (s.eval x) 0 with h0 | h0
      · refine ⟨1, one_pow _, ?_⟩
        change s.eval x = 1 * root (s.eval x) ^ (Nat.card F - 1)
        rw [h0, root_zero, zero_pow (by omega), mul_zero]
      · refine ⟨HahnSeries.C (s.eval x).leadingCoeff, ?_, (root_spec h0).2⟩
        rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one _
          (HahnSeries.leadingCoeff_ne_zero.2 h0), map_one]) φ
    (fun i => ⟨fun x => x i, .var i, rfl⟩)
  -- the conditions over this ring of functions are additive `r`-conditions
  have h1 (i : Σ n, (Fin n → rTermFunctions F α) × rTermFunctions F α) :
      ∃ a : RCondition F α, ∀ x, a.Holds p x ↔
        x ∈ condSet p (fun j => (i.2.1 j : (α → F⟦ℚ⟧) → F⟦ℚ⟧)) i.2.2 := by
    obtain ⟨n, c, g⟩ := i
    choose s hs using fun j => (c j).2
    obtain ⟨t, ht⟩ := g.2
    refine ⟨⟨n, Fin.snoc s (.const 0), t⟩, fun x => exists_congr fun w => ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc]
    rw [show (RTerm.const 0 : RTerm F α).eval x = 0 from map_zero _, zero_mul, add_zero, ← ht]
    simp only [← hs]
  choose a ha using h1
  refine ⟨T.image fun t => t.image a, fun x => (hT x).trans ?_⟩
  simp only [Finset.mem_image, exists_exists_and_eq_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ha]

end P0087
