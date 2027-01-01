module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Definability
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Algebra.IsPrimePow
public import Formalized.Common.RingTerm

/-!
# P0088: one rational function defines all henselian valuation rings with residue field `𝔽_q`

Anscombe and Boissonneau (*Elimination results for tame fields with finite residue fields*,
arXiv:2604.26129v1, Question 3.10) asked: is the valuation ring of the henselian valued fields with
residue field `𝔽_q` defined by a *rational* formula, that is, by a formula `∃ y, x = h(y)` where `h`
is a rational function?

The answer is yes: the formula has no parameters, and it is the same for all these fields. The
function `h_q(Y) = Y / (1 + (Y ^ q - Y) ^ 2)` has integer coefficients and depends on `q` only. It
has no poles in any henselian valued field whose residue field has `q` elements, and its image is
the valuation ring. There is no assumption on the characteristic, on the value group or on the
ramification.

A valued field is given here by a field `K` and its valuation ring `O : ValuationSubring K`; it is
henselian if `O` is a henselian local ring (`HenselianLocalRing O`), that is, if Hensel's lemma
holds for monic polynomials and simple zeros of the reduction. The value group may have any rank,
and the trivial valuation (`O = K`) is allowed.

## Main results

* `P0088.question_3_10`: the answer to the question, for some rational function.
* `P0088.mem_iff_exists_eq_div`: the same with the function `h_q` written out.
* `P0088.den_ne_zero`, `P0088.range_h`: the function `h_q` has no poles, and its image is `O`.
* `P0088.isExistential_ratFormula`, `P0088.realize_ratFormula_iff`: the same for a first-order
  formula in the language of rings: the formula `∃ y, x * (1 + (y ^ q - y) ^ 2) = y` is existential,
  has no parameters and defines `O`.
-/

@[expose] public section

open Polynomial IsLocalRing FirstOrder

universe u

namespace P0088

/-- The denominator `1 + (Y ^ q - Y) ^ 2`, a polynomial with integer coefficients. -/
noncomputable def den (q : ℕ) : ℤ[X] := 1 + (X ^ q - X) ^ 2

@[simp]
theorem aeval_den {R : Type*} [CommRing R] (q : ℕ) (y : R) :
    aeval y (den q) = 1 + (y ^ q - y) ^ 2 := by
  simp [den]

/-- The rational function `h_q(Y) = Y / (1 + (Y ^ q - Y) ^ 2)`, as a function on a field. -/
noncomputable def h {K : Type*} [Field K] (q : ℕ) (y : K) : K := y / aeval y (den q)

section Proof

variable {K : Type*} [Field K] (O : ValuationSubring K) {q : ℕ}

/-- If `a` lies in the maximal ideal, then `1 + a` is a unit. -/
theorem isUnit_one_add {R : Type*} [CommRing R] [IsLocalRing R] {a : R}
    (ha : a ∈ maximalIdeal R) : IsUnit (1 + a) := by
  rw [← residue_ne_zero_iff_isUnit, map_add, map_one, (residue_eq_zero_iff a).2 ha, add_zero]
  exact one_ne_zero

/-- If the residue field has `q` elements, then `a ^ q - a` lies in the maximal ideal. -/
theorem pow_sub_self_mem {R : Type*} [CommRing R] [IsLocalRing R]
    (hq : Nat.card (ResidueField R) = q) (hq0 : q ≠ 0) (a : R) :
    a ^ q - a ∈ maximalIdeal R := by
  have : Finite (ResidueField R) := Nat.finite_of_card_ne_zero (hq ▸ hq0)
  have := Fintype.ofFinite (ResidueField R)
  rw [← residue_eq_zero_iff, map_sub, map_pow, ← hq, Nat.card_eq_fintype_card,
    FiniteField.pow_card, sub_self]

/-- The denominator is a unit of the valuation ring at every element of the valuation ring. -/
theorem isUnit_den (hq : Nat.card (ResidueField O) = q) (hq0 : q ≠ 0) (a : O) :
    IsUnit (1 + (a ^ q - a) ^ 2) :=
  isUnit_one_add (Ideal.pow_mem_of_mem _ (pow_sub_self_mem hq hq0 a) 2 two_pos)

/-- For `y` outside of the valuation ring, the denominator is not zero and `h_q(y)` lies in the
valuation ring. With `z = y⁻¹` one has `1 + (y ^ q - y) ^ 2 = y ^ (2 q) * u`, where
`u = z ^ (2 q) + (1 - z ^ (q - 1)) ^ 2` is a unit. -/
theorem of_notMem (hq : 2 ≤ q) {y : K} (hy : y ∉ O) :
    1 + (y ^ q - y) ^ 2 ≠ 0 ∧ y / (1 + (y ^ q - y) ^ 2) ∈ O := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ O.zero_mem)
  have hzO : y⁻¹ ∈ O := (O.mem_or_inv_mem y).resolve_left hy
  set z : O := ⟨y⁻¹, hzO⟩ with hz
  have hzy : (z : K) * y = 1 := inv_mul_cancel₀ hy0
  have hzm : z ∈ maximalIdeal O := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    refine hy ?_
    have hw' : (z : K) * (w : K) = 1 := by exact_mod_cast congrArg (Subtype.val) hw
    have : y = w := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hzy) (hzy.trans hw'.symm)
    exact this ▸ w.2
  have hu : IsUnit (z ^ (2 * k + 4) + (1 - z ^ (k + 1)) ^ 2) := by
    have : z ^ (2 * k + 4) + (1 - z ^ (k + 1)) ^ 2
        = 1 + z * (z ^ (2 * k + 3) - 2 * z ^ k + z ^ (2 * k + 1)) := by ring
    rw [this]
    exact isUnit_one_add (Ideal.mul_mem_right _ _ hzm)
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hw' : ((z : K) ^ (2 * k + 4) + (1 - (z : K) ^ (k + 1)) ^ 2) * (w : K) = 1 := by
    exact_mod_cast congrArg (Subtype.val) hw
  have key : 1 + (y ^ (k + 2) - y) ^ 2
      = y ^ (2 * k + 4) * ((z : K) ^ (2 * k + 4) + (1 - (z : K) ^ (k + 1)) ^ 2) := by
    have h1 : y ^ (2 * k + 4) * (z : K) ^ (2 * k + 4) = 1 := by
      rw [← mul_pow, mul_comm, hzy, one_pow]
    have h2 : y ^ (k + 2) * (z : K) ^ (k + 1) = y := by
      rw [pow_succ' y (k + 1), mul_assoc, ← mul_pow, mul_comm y (z : K), hzy, one_pow, mul_one]
    calc 1 + (y ^ (k + 2) - y) ^ 2
        = y ^ (2 * k + 4) * (z : K) ^ (2 * k + 4)
          + (y ^ (k + 2) - y ^ (k + 2) * (z : K) ^ (k + 1)) ^ 2 := by rw [h1, h2]
      _ = _ := by ring
  have hu0 : (z : K) ^ (2 * k + 4) + (1 - (z : K) ^ (k + 1)) ^ 2 ≠ 0 :=
    left_ne_zero_of_mul_eq_one hw'
  have hD : 1 + (y ^ (k + 2) - y) ^ 2 ≠ 0 := by
    rw [key]
    exact mul_ne_zero (pow_ne_zero _ hy0) hu0
  refine ⟨hD, ?_⟩
  have : y / (1 + (y ^ (k + 2) - y) ^ 2) = ((z ^ (2 * k + 3) * w : O) : K) := by
    rw [div_eq_iff hD, key]
    push_cast
    have h3 : (z : K) ^ (2 * k + 3) * y ^ (2 * k + 4) = y := by
      rw [pow_succ y (2 * k + 3), ← mul_assoc, ← mul_pow, hzy, one_pow, one_mul]
    calc y = ((z : K) ^ (2 * k + 3) * y ^ (2 * k + 4)) * 1 := by rw [h3, mul_one]
      _ = ((z : K) ^ (2 * k + 3) * y ^ (2 * k + 4)) *
          (((z : K) ^ (2 * k + 4) + (1 - (z : K) ^ (k + 1)) ^ 2) * (w : K)) := by rw [hw']
      _ = _ := by ring
  rw [this]
  exact Subtype.property _

variable [HenselianLocalRing O]

/-- **Hensel's lemma** solves `h_q(y) = x` for every `x` in the valuation ring. -/
theorem exists_eq_mul_den (hq : Nat.card (ResidueField O) = q) (hq0 : q ≠ 0) (x : O) :
    ∃ y : O, y = x * (1 + (y ^ q - y) ^ 2) := by
  let G : O[X] := X - C x * (1 + (X ^ q - X) ^ 2)
  have hG : ∀ a : O, G.eval a = a - x * (1 + (a ^ q - a) ^ 2) := fun a => by simp [G]
  have hG' : ∀ a : O, G.derivative.eval a
      = 1 + (a ^ q - a) * (-(x * (2 * ((q : O) * a ^ (q - 1) - 1)))) := fun a => by
    simp [G, derivative_pow]
    ring
  have hx := pow_sub_self_mem hq hq0 x
  obtain ⟨y, hy, -⟩ := HenselianLocalRing.exists_isRoot (f := G) (a₀ := x)
    (by
      rw [hG, show x - x * (1 + (x ^ q - x) ^ 2) = (x ^ q - x) * (-(x * (x ^ q - x))) by ring]
      exact Ideal.mul_mem_right _ _ hx)
    (by
      rw [hG']
      exact isUnit_one_add (Ideal.mul_mem_right _ _ hx))
  exact ⟨y, sub_eq_zero.1 ((hG y).symm.trans hy)⟩

end Proof

section Main

variable {K : Type*} [Field K] (O : ValuationSubring K) {q : ℕ}

/-- The function `h_q` has no poles in `K`. This holds for every valuation ring whose residue field
has `q` elements, henselian or not. -/
theorem den_ne_zero (hq : Nat.card (ResidueField O) = q) (hq0 : q ≠ 0) (y : K) :
    aeval y (den q) ≠ 0 := by
  have hq2 : 2 ≤ q := by
    have : Finite (ResidueField O) := Nat.finite_of_card_ne_zero (hq ▸ hq0)
    exact hq ▸ Finite.one_lt_card
  rw [aeval_den]
  by_cases hy : y ∈ O
  · lift y to O using hy
    exact_mod_cast (isUnit_den O hq hq0 y).ne_zero
  · exact (of_notMem O hq2 hy).1

/-- **Theorem.** The image of `h_q` is the valuation ring. -/
theorem range_h [HenselianLocalRing O] (hq : Nat.card (ResidueField O) = q) (hq0 : q ≠ 0) :
    Set.range (h (K := K) q) = O := by
  have hq2 : 2 ≤ q := by
    have : Finite (ResidueField O) := Nat.finite_of_card_ne_zero (hq ▸ hq0)
    exact hq ▸ Finite.one_lt_card
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [h, aeval_den]
    by_cases hy : y ∈ O
    · lift y to O using hy
      obtain ⟨w, hw⟩ := (isUnit_den O hq hq0 y).exists_right_inv
      have hw' : (1 + ((y : K) ^ q - y) ^ 2) * (w : K) = 1 := by
        exact_mod_cast congrArg Subtype.val hw
      have : (y : K) / (1 + ((y : K) ^ q - y) ^ 2) = (y * w : O) := by
        rw [div_eq_iff (left_ne_zero_of_mul_eq_one hw')]
        push_cast
        rw [mul_assoc, mul_comm (w : K), hw', mul_one]
      rw [this]
      exact Subtype.property _
    · exact (of_notMem O hq2 hy).2
  · intro hx
    lift x to O using hx
    obtain ⟨y, hy⟩ := exists_eq_mul_den O hq hq0 x
    refine ⟨y, ?_⟩
    rw [h, div_eq_iff (den_ne_zero O hq hq0 _), aeval_den]
    exact_mod_cast congrArg Subtype.val hy

/-- The rational formula `∃ y, x = y / (1 + (y ^ q - y) ^ 2)` defines the valuation ring of every
henselian valued field whose residue field has `q` elements. No denominator is zero, so it does not
matter that `y / 0 = 0` in Mathlib. -/
theorem mem_iff_exists_eq_div [HenselianLocalRing O] (hq : Nat.card (ResidueField O) = q)
    (hq0 : q ≠ 0) : (∀ y : K, 1 + (y ^ q - y) ^ 2 ≠ 0) ∧
      ∀ x : K, x ∈ O ↔ ∃ y : K, x = y / (1 + (y ^ q - y) ^ 2) := by
  refine ⟨fun y => aeval_den q y ▸ den_ne_zero O hq hq0 y, fun x => ?_⟩
  rw [← SetLike.mem_coe, ← range_h O hq hq0, Set.mem_range]
  simp only [h, aeval_den, eq_comm]

/-- **Answer to Question 3.10 of Anscombe and Boissonneau.** For every prime power `q` there is a
rational function `f / g` with integer coefficients that has no poles in any henselian valued field
with residue field of `q` elements and whose image there is the valuation ring. So the rational
formula `∃ y, x = f(y) / g(y)` defines the valuation ring in all these fields. -/
theorem question_3_10 (q : ℕ) (hq : IsPrimePow q) :
    ∃ f g : ℤ[X], ∀ (K : Type u) [Field K] (O : ValuationSubring K) [HenselianLocalRing O],
      Nat.card (ResidueField O) = q →
        (∀ y : K, aeval y g ≠ 0) ∧ Set.range (fun y : K => aeval y f / aeval y g) = O :=
  ⟨X, den q, fun K _ O _ hO => ⟨den_ne_zero O hO hq.ne_zero, by
    have : (fun y : K => aeval y (X : ℤ[X]) / aeval y (den q)) = h q := funext fun y => by
      rw [aeval_X, h]
    rw [this, range_h O hO hq.ne_zero]⟩⟩

end Main

section Formula

open FirstOrder.Ring

/-- The formula `∃ y, x * (1 + (y ^ q - y) ^ 2) = y` in the language of rings, without parameters.
The free variable `x` has the index `0`. -/
def ratFormula (q : ℕ) : Language.ring.Formula (Fin 1) :=
  let x : Language.ring.Term (Fin 1 ⊕ Fin 1) := Language.Term.var (Sum.inl 0)
  let y : Language.ring.Term (Fin 1 ⊕ Fin 1) := Language.Term.var (Sum.inr 0)
  Language.BoundedFormula.ex
    (Language.Term.bdEqual (x * (1 + termPow (termPow y q + -y) 2)) y)

/-- The formula `ratFormula q` is existential. -/
theorem isExistential_ratFormula (q : ℕ) : (ratFormula q).IsExistential :=
  .ex (.of_isQF (Language.BoundedFormula.IsAtomic.equal _ _).isQF)

/-- What the formula `ratFormula q` says, in any commutative ring. -/
theorem realize_ratFormula {R : Type*} [CommRing R] [CompatibleRing R] (q : ℕ) (x : Fin 1 → R) :
    (ratFormula q).Realize x ↔ ∃ y : R, x 0 * (1 + (y ^ q - y) ^ 2) = y := by
  simp [ratFormula, Language.Formula.Realize, Fin.snoc, sub_eq_add_neg]

/-- The formula `∃ y, x * (1 + (y ^ q - y) ^ 2) = y` defines the valuation ring in every henselian
valued field whose residue field has `q` elements. -/
theorem realize_ratFormula_iff {K : Type*} [Field K] [CompatibleRing K] (O : ValuationSubring K)
    [HenselianLocalRing O] {q : ℕ} (hq : Nat.card (ResidueField O) = q) (hq0 : q ≠ 0)
    (x : Fin 1 → K) : (ratFormula q).Realize x ↔ x 0 ∈ O := by
  rw [realize_ratFormula, ← SetLike.mem_coe, ← range_h O hq hq0, Set.mem_range]
  refine exists_congr fun y => ?_
  rw [h, div_eq_iff (den_ne_zero O hq hq0 y), aeval_den]
  exact eq_comm

/-- The valuation ring of a henselian valued field with finite residue field is definable without
parameters in the language of rings. -/
theorem definable {K : Type*} [Field K] [CompatibleRing K] (O : ValuationSubring K)
    [HenselianLocalRing O] [Finite (ResidueField O)] :
    (∅ : Set K).Definable₁ Language.ring (O : Set K) := by
  rw [Set.Definable₁, Set.empty_definable_iff]
  exact ⟨ratFormula (Nat.card (ResidueField O)), by
    ext x
    simp [realize_ratFormula_iff O rfl Nat.card_pos.ne']⟩

end Formula

end P0088
