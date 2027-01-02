module

public import Formalized.P0025.Dichotomy.Main
import Mathlib.Tactic.IntervalCases

/-!
# P0025: codes for infinite sequences of zeros and ones

Let `N` be a nonstandard model of `PA⁻` that satisfies induction for all formulas. Let `ω(i, z)` be
a bounded formula, possibly with a nonstandard parameter `K`. Suppose that for every standard `n`
there is a number `r < 2 ^ n` such that `ω(i, r mod 2 ^ i)` is true for all `i ≤ n`. By overspill
there is an element `c` that satisfies the same condition for some nonstandard `n`. The remainders
of `c` modulo `2 ^ p`, for all standard `p`, then describe an infinite sequence of zeros and ones.

Together with `c` we find an element `d` that plays the role of `2 ^ c`: if `r` is the remainder of
`c` modulo `2 ^ p`, then `d = u ^ (2 ^ p) * 2 ^ r` for some `u`. So the remainders can be computed
from the multiplication alone (`P0025.exists_digits`, `P0025.exponent_unique`).

Exponentiation does not occur in the formulas. The numbers `c`, `d`, `2 ^ i` and `r` are members of
sequences that are defined by simple recursions, and the sequences are coded by arrays as in
`Formalized.P0025.Dichotomy.Table`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace P0025

open Question

variable {M : Type u} [PAMinus M]

/-! ### Overspill -/

/-- **Overspill.** If a bounded formula is true for all standard elements in a nonstandard model
with induction, then it is also true for a nonstandard element. -/
theorem overspill_fml (hind : ∀ (n : ℕ) (φ : lang.BoundedFormula Empty (n + 1)),
    @SatisfiesInduction M (lstr M) n φ) {x : M} (hx : ∀ k : ℕ, (k : M) < x) {n : ℕ}
    (φ : Fml (Fin (n + 1))) (a : Fin n → M)
    (h : ∀ k : ℕ, φ.Holds (Fin.snoc a (k : M) : Fin (n + 1) → M)) :
    ∃ y : M, (∀ k : ℕ, (k : M) < y) ∧ φ.Holds (Fin.snoc a y : Fin (n + 1) → M) := by
  by_contra! hn
  refine hn x hx (induction_fml hind φ a (by simpa using h 0) (fun y hy => ?_) x)
  by_cases hy' : ∀ k : ℕ, (k : M) < y
  · exact absurd hy (hn y hy')
  · push Not at hy'
    obtain ⟨k, hk⟩ := hy'
    obtain ⟨m, _, rfl⟩ := exists_natCast_of_le hk
    simpa using h (m + 1)

/-! ### The arrays -/

/-- The numbers `a`, `b` code an array whose members `(qᵢ, uᵢ, wᵢ, zᵢ)` with `i ≤ n` satisfy the
recursion `qᵢ = 2 qᵢ₊₁ + e`, `uᵢ = uᵢ₊₁² (1 + e)`, `wᵢ₊₁ = 2 wᵢ`, `zᵢ₊₁ = zᵢ + e wᵢ`, where `e ≤ 1`
may depend on `i`. -/
def DigitArray (n a b : M) : Prop :=
  (∃ q ≤ a, ∃ u ≤ a, 0 < u ∧ Lk a b 0 (pr q (pr u (pr 1 0)))) ∧
  ∀ i ≤ n, i < n → ∃ q ≤ a, ∃ u ≤ a, ∃ w ≤ a, ∃ z ≤ a, ∃ e ≤ 1,
    Lk a b i (pr (2 * q + e) (pr (u * u * (1 + e)) (pr w z))) ∧
      Lk a b (i + 1) (pr q (pr u (pr (2 * w) (z + e * w))))

/-- The last component of the member with the index `i` is `z`. -/
def DigitRead (a b i z : M) : Prop :=
  ∃ q ≤ a, ∃ u ≤ a, ∃ w ≤ a, Lk a b i (pr q (pr u (pr w z)))

/-- The formula that defines `P0025.DigitArray`. -/
noncomputable def digitArrayFml : Fml (Fin 3) :=
  (show Defn (Fin 3) fun _ _ v => DigitArray (v 0) (v 1) (v 2) by
    dsimp only [DigitArray, Lk, pr]
    reify).fml

/-- The formula that defines `P0025.DigitRead`. -/
noncomputable def digitReadFml : Fml (Fin 4) :=
  (show Defn (Fin 4) fun _ _ v => DigitRead (v 0) (v 1) (v 2) (v 3) by
    dsimp only [DigitRead, Lk, pr]
    reify).fml

theorem holds_digitArrayFml (v : Fin 3 → M) :
    digitArrayFml.Holds v ↔ DigitArray (v 0) (v 1) (v 2) := Iff.rfl

theorem holds_digitReadFml (v : Fin 4 → M) :
    digitReadFml.Holds v ↔ DigitRead (v 0) (v 1) (v 2) (v 3) := Iff.rfl

/-- The standard members of an array of nonstandard length. -/
theorem DigitArray.standard {n a b : M} (h : DigitArray n a b) (hn : ∀ k : ℕ, (k : M) < n) :
    ∃ c d : M, 0 < d ∧ ∀ p : ℕ, ∃ (q u : M) (r : ℕ), r < 2 ^ p ∧
      Lk a b (p : M) (pr q (pr u (pr ((2 ^ p : ℕ) : M) (r : M)))) ∧
      c = 2 ^ p * q + r ∧ d = u ^ 2 ^ p * 2 ^ r := by
  obtain ⟨⟨q₀, _, u₀, _, hu₀, h₀⟩, hs⟩ := h
  refine ⟨q₀, u₀, hu₀, fun p => ?_⟩
  induction p with
  | zero => exact ⟨q₀, u₀, 0, by simp, by simpa using h₀, by simp, by simp⟩
  | succ p ih =>
    obtain ⟨q, u, r, hr, hL, hc, hd⟩ := ih
    obtain ⟨q', _, u', _, w, _, z, _, e, he, h₁, h₂⟩ := hs p (hn p).le (hn p)
    obtain ⟨rfl, h₃⟩ := pr_inj (hL.unique h₁)
    obtain ⟨rfl, h₄⟩ := pr_inj h₃
    obtain ⟨rfl, rfl⟩ := pr_inj h₄
    obtain ⟨e, he', rfl⟩ := exists_natCast_of_le (n := 1) (by simpa using he)
    have hpow : 2 ^ (p + 1) = 2 * 2 ^ p := pow_succ' 2 p
    refine ⟨q', u', r + e * 2 ^ p, ?_, ?_, ?_, ?_⟩
    · have : e * 2 ^ p ≤ 1 * 2 ^ p := Nat.mul_le_mul_right _ he'
      omega
    · rw [hpow]
      push_cast at h₂ ⊢
      exact h₂
    · rw [hc]
      push_cast
      ring
    · rw [hd]
      interval_cases e
      · push_cast
        rw [hpow, pow_mul]
        ring
      · push_cast
        rw [hpow, pow_mul, one_mul, pow_add, mul_pow, one_add_one_eq_two]
        ring

/-- In `ℕ` there is an array of every length for every number `r`. -/
theorem exists_digitArray (n r : ℕ) : ∃ a b : ℕ, DigitArray n a b ∧
    ∀ i ≤ n, ∀ z, DigitRead a b i z → z = r % 2 ^ i := by
  obtain ⟨a, b, hab⟩ := exists_array
    (fun i => pr (r / 2 ^ i) (pr (2 ^ (r / 2 ^ i)) (pr (2 ^ i) (r % 2 ^ i)))) (n + 1)
  have hle {i x : ℕ} (h : Lk a b i x) : x ≤ a := (lk_iff.1 h).trans_le (Nat.mod_le _ _)
  have h₁ : ∀ i ≤ n, Lk a b i (pr (r / 2 ^ i) (pr (2 ^ (r / 2 ^ i)) (pr (2 ^ i) (r % 2 ^ i)))) :=
    fun i hi => (hab i (by omega) _).2 rfl
  refine ⟨a, b, ⟨?_, fun i _ hi => ?_⟩, fun i hi z ⟨q, _, u, _, w, _, h⟩ => ?_⟩
  · have h := h₁ 0 (Nat.zero_le n)
    rw [pow_zero, Nat.div_one, Nat.mod_one] at h
    have h' := hle h
    exact ⟨r, (left_le_pr _ _).trans h', 2 ^ r, ((left_le_pr _ _).trans (right_le_pr _ _)).trans h',
      by positivity, h⟩
  · have h := h₁ i hi.le
    have h' := h₁ (i + 1) hi
    have hq : r / 2 ^ i = 2 * (r / 2 ^ (i + 1)) + r / 2 ^ i % 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
    have hz : r % 2 ^ (i + 1) = r % 2 ^ i + r / 2 ^ i % 2 * 2 ^ i := by
      rw [Nat.mod_pow_succ, mul_comm]
    have he : r / 2 ^ i % 2 ≤ 1 := by omega
    have hu : 2 ^ (r / 2 ^ i) = 2 ^ (r / 2 ^ (i + 1)) * 2 ^ (r / 2 ^ (i + 1)) *
        (1 + r / 2 ^ i % 2) := by
      rw [← pow_add, ← two_mul]
      conv_lhs => rw [hq]
      rw [pow_add]
      congr 1
      generalize r / 2 ^ i % 2 = e at he
      interval_cases e <;> rfl
    have h₂ := hle h
    have h₃ := hle h'
    refine ⟨r / 2 ^ (i + 1), (left_le_pr _ _).trans h₃, 2 ^ (r / 2 ^ (i + 1)),
      ((left_le_pr _ _).trans (right_le_pr _ _)).trans h₃, 2 ^ i,
      (((left_le_pr _ _).trans (right_le_pr _ _)).trans (right_le_pr _ _)).trans h₂, r % 2 ^ i,
      (((right_le_pr _ _).trans (right_le_pr _ _)).trans (right_le_pr _ _)).trans h₂,
      r / 2 ^ i % 2, he, ?_, ?_⟩
    · rw [← hq, ← hu]
      exact h
    · rw [← hz, ← pow_succ']
      exact h'
  · obtain ⟨-, h₂⟩ := pr_inj ((hab i (by omega) _).1 h)
    obtain ⟨-, h₃⟩ := pr_inj h₂
    exact (pr_inj h₃).2

/-! ### The formula for the overspill -/

/-- The formula which says that there is an array of length `n` such that the numbers `zᵢ` satisfy
`ω(i, zᵢ)`. The variables are `K` and `n`. -/
noncomputable def digitsFml (ω : Fml (Fin 3)) : Fml (Fin 2) :=
  .bex (.var 0) (.bex (.var (some 0)) (.and
    (digitArrayFml.map ![some (some 1), some none, none])
    (.ball (.var (some (some 1))) (.ball (.var (some (some none))) (.imp
      (digitReadFml.map ![some (some (some none)), some (some none), some none, none])
      (ω.map ![some none, none, some (some (some (some 0)))]))))))

theorem holds_digitsFml (ω : Fml (Fin 3)) (K n : M) : (digitsFml ω).Holds ![K, n] ↔
    ∃ a ≤ K, ∃ b ≤ K, DigitArray n a b ∧
      ∀ i ≤ n, ∀ z ≤ a, DigitRead a b i z → ω.Holds ![i, z, K] := by
  refine exists_congr fun a => and_congr_right fun _ => exists_congr fun b =>
    and_congr_right fun _ => and_congr ?_ (forall_congr' fun i => imp_congr_right fun _ =>
      forall_congr' fun z => imp_congr_right fun _ => imp_congr ?_ ?_)
  · exact (digitArrayFml.holds_map _ _).trans Iff.rfl
  · exact (digitReadFml.holds_map _ _).trans Iff.rfl
  · rw [Fml.holds_map]
    refine iff_of_eq (congrArg ω.Holds (funext fun j => ?_))
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

/-- **Codes for infinite sequences.** Suppose that for every standard `n` there is a number
`r < 2 ^ n` such that `ω(i, r mod 2 ^ i)` is true for all `i ≤ n`. Then there are elements `c` and
`d` such that for every standard `p` there is a standard number `r < 2 ^ p` with `ω(p, r)`, which is
the remainder of `c` modulo `2 ^ p`, and `d` is the product of `2 ^ r` and a power with the exponent
`2 ^ p`. -/
theorem exists_digits (hind : ∀ (n : ℕ) (φ : lang.BoundedFormula Empty (n + 1)),
    @SatisfiesInduction M (lstr M) n φ) {K : M} (hK : ∀ k : ℕ, (k : M) < K) (ω : Fml (Fin 3))
    (hω : ∀ n : ℕ, ∃ r < 2 ^ n, ∀ i ≤ n, ω.Holds ![(i : M), ((r % 2 ^ i : ℕ) : M), K]) :
    ∃ c d : M, 0 < d ∧ ∀ p : ℕ, ∃ r : ℕ, r < 2 ^ p ∧ ω.Holds ![(p : M), (r : M), K] ∧
      (∃ q, c = 2 ^ p * q + r) ∧ ∃ u, d = u ^ 2 ^ p * 2 ^ r := by
  have hsnoc (y : M) : (Fin.snoc (![K] : Fin 1 → M) y : Fin 2 → M) = ![K, y] := by
    funext j
    match j with
    | 0 => rfl
    | 1 => rfl
  obtain ⟨n, hn, h⟩ := overspill_fml hind hK (digitsFml ω) ![K] fun n => by
    obtain ⟨r, _, hr⟩ := hω n
    obtain ⟨a, b, h₁, h₂⟩ := exists_digitArray n r
    rw [hsnoc, holds_digitsFml]
    refine ⟨a, (hK a).le, b, (hK b).le, ?_, fun i hi z hz h₃ => ?_⟩
    · exact (Fml.holds_comp_iff (isInitial_natCast M) digitArrayFml ![n, a, b]).2 h₁
    · obtain ⟨i, hi', rfl⟩ := exists_natCast_of_le hi
      obtain ⟨z, _, rfl⟩ := exists_natCast_of_le hz
      rw [h₂ i hi' z ((Fml.holds_comp_iff (isInitial_natCast M) digitReadFml ![a, b, i, z]).1 h₃)]
      exact hr i hi'
  rw [hsnoc, holds_digitsFml] at h
  obtain ⟨a, _, b, _, h₁, h₂⟩ := h
  obtain ⟨c, d, hd, h₃⟩ := h₁.standard hn
  refine ⟨c, d, hd, fun p => ?_⟩
  obtain ⟨q, u, r, hr, h₄, h₅, h₆⟩ := h₃ p
  have h₇ : pr q (pr u (pr ((2 ^ p : ℕ) : M) (r : M))) ≤ a := by
    obtain ⟨_, k, _, hk⟩ := h₄
    exact le_add_left le_rfl |>.trans_eq hk.symm
  refine ⟨r, hr, h₂ p (hn p).le r ?_ ⟨q, (left_le_pr _ _).trans h₇, u,
    ((left_le_pr _ _).trans (right_le_pr _ _)).trans h₇, _,
    (((left_le_pr _ _).trans (right_le_pr _ _)).trans (right_le_pr _ _)).trans h₇, h₄⟩,
    ⟨q, h₅⟩, u, h₆⟩
  exact (((right_le_pr _ _).trans (right_le_pr _ _)).trans (right_le_pr _ _)).trans h₇

end P0025
