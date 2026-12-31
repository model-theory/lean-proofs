module

public import Formalized.P0091.Labels
public import Mathlib.Topology.UnitInterval

/-!
# Two almost equal labellings with different properties

Let `p₀` and `p₁` be families of probabilities, and let `c₀` and `c₁` be families of labels that are
rounded values of them. Suppose that a property `Q` of labels, which depends only on finitely many
precisions, is false for `c₀` and true for `c₁`. We move from `p₀` to `p₁` along the segment
`(1 - s) * p₀ + s * p₁`. Somewhere on the way the property changes. So there is one point of the
segment and there are two families of labels, both rounded values for this point, such that `Q` is
false for one of them and true for the other.

* `P0091.exists_two_labellings`: this statement, where all labels outside of a set `S` are kept.
-/

@[expose] public section

namespace P0091

open Rounded Set

/-- **Two labellings for the same probabilities.** Let `c₀` and `c₁` be labels for the elements of a
set `I`, which agree outside of the subset `S`. On `S` they are rounded values of `p₀` and `p₁`,
with an error of at most `rad k` for the precision `k`. Let `Q` be a property of labels that depends
only on the precisions up to `K`. If `Q` is false for `c₀` and true for `c₁`, then there are a
number `s` between `0` and `1` and labels `c` and `c'`, which agree with `c₀` outside of `S` and are
rounded values of `(1 - s) * p₀ + s * p₁` on `S`, such that `Q` is false for `c` and true
for `c'`. -/
theorem exists_two_labellings {I : Type*} {p₀ p₁ : I → ℝ} (hp₀ : ∀ x, p₀ x ∈ Icc (0 : ℝ) 1)
    (hp₁ : ∀ x, p₁ x ∈ Icc (0 : ℝ) 1) (S : Set I) {c₀ c₁ : ∀ k, I → Label k}
    (h₀ : ∀ k, ∀ x ∈ S, |p₀ x - val (c₀ k x)| ≤ rad k)
    (h₁ : ∀ k, ∀ x ∈ S, |p₁ x - val (c₁ k x)| ≤ rad k) (h : ∀ k, ∀ x ∉ S, c₁ k x = c₀ k x)
    {Q : (∀ k, I → Label k) → Prop} {K : ℕ}
    (hQ : ∀ c c' : ∀ k, I → Label k, (∀ k ≤ K, c k = c' k) → (Q c ↔ Q c'))
    (hQ₀ : ¬ Q c₀) (hQ₁ : Q c₁) :
    ∃ (s : unitInterval) (c c' : ∀ k, I → Label k), ¬ Q c ∧ Q c' ∧
      (∀ k, ∀ x ∉ S, c k x = c₀ k x ∧ c' k x = c₀ k x) ∧
      ∀ k, ∀ x ∈ S, |(1 - s) * p₀ x + s * p₁ x - val (c k x)| ≤ rad k ∧
        |(1 - s) * p₀ x + s * p₁ x - val (c' k x)| ≤ rad k := by
  classical
  let p (s : ℝ) (x : I) : ℝ := (1 - s) * p₀ x + s * p₁ x
  have hp {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : I) : p s x ∈ Icc (0 : ℝ) 1 :=
    ⟨add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (hp₀ x).1) (mul_nonneg hs.1 (hp₁ x).1), by
      linarith [mul_le_mul_of_nonneg_left (hp₀ x).2 (sub_nonneg.2 hs.2),
        mul_le_mul_of_nonneg_left (hp₁ x).2 hs.1]⟩
  have hdist (s s' : ℝ) (x : I) : |p s x - p s' x| ≤ |s - s'| := by
    rw [show p s x - p s' x = (s - s') * (p₁ x - p₀ x) by ring, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ?_)
    constructor <;> linarith [(hp₀ x).1, (hp₀ x).2, (hp₁ x).1, (hp₁ x).2]
  -- the best rounded values for every point of the segment
  have hbest (s : ℝ) : ∃ c : ∀ k, I → Label k, (∀ k, ∀ x ∉ S, c k x = c₀ k x) ∧
      (s ∈ Icc (0 : ℝ) 1 → ∀ k, ∀ x ∈ S, |p s x - val (c k x)| ≤ rad k / 2) := by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · refine ⟨fun k x => if x ∈ S then (exists_label k (hp hs x)).choose else c₀ k x,
        fun k x hx => ite_eq_right hx, fun _ k x hx => ?_⟩
      dsimp only
      rw [ite_eq_left hx]
      exact (exists_label k (hp hs x)).choose_spec
    · exact ⟨c₀, fun _ _ _ => rfl, fun h => (hs h).elim⟩
  choose d hd hd' using hbest
  -- a sequence of labels from `c₀` to `c₁`
  let n : ℕ := 2 ^ (K + 6)
  have hn : (1 : ℝ) / n = rad K / 2 := by
    simp only [n, rad]
    push_cast
    rw [pow_succ (2 : ℝ) (K + 5), one_div_pow]
    field_simp
  have hn₀ : (0 : ℝ) < n := by positivity
  have hn₂ : 2 ≤ n := by
    simpa only [pow_one] using Nat.pow_le_pow_right two_pos (show 1 ≤ K + 6 by omega)
  let d' (i : ℕ) : ∀ k, I → Label k := if i = 0 then c₀ else if i = n then c₁ else d (i / n)
  have hmem {i : ℕ} (hi : i ≤ n) : (i / n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn₀).2 (by exact_mod_cast hi)⟩
  have hoff (i : ℕ) (k : ℕ) (x : I) (hx : x ∉ S) : d' i k x = c₀ k x := by
    simp only [d']
    split_ifs
    exacts [rfl, h k x hx, hd _ k x hx]
  have hon {i : ℕ} (hi : i ≤ n) (k : ℕ) (x : I) (hx : x ∈ S) :
      |p (i / n) x - val (d' i k x)| ≤ rad k := by
    simp only [d']
    split_ifs with h₂ h₃
    · simpa [p, h₂] using h₀ k x hx
    · simpa [p, h₃, div_self hn₀.ne'] using h₁ k x hx
    · linarith [hd' _ (hmem hi) k x hx, rad_pos k]
  have hon' {i : ℕ} (hi : i < n) (hi₀ : i ≠ 0) (k : ℕ) (x : I) (hx : x ∈ S) :
      |p (i / n) x - val (d' i k x)| ≤ rad k / 2 := by
    simp only [d']
    rw [ite_eq_right hi₀, ite_eq_right hi.ne]
    exact hd' _ (hmem hi.le) k x hx
  obtain ⟨i, hi, h₃, h₄⟩ : ∃ i < n, ¬ Q (d' i) ∧ Q (d' (i + 1)) := by
    by_contra hcon
    push Not at hcon
    have key : ∀ i ≤ n, ¬ Q (d' i) := by
      intro i
      induction i with
      | zero => exact fun _ => by simpa [d'] using hQ₀
      | succ i ih => exact fun hi => hcon i hi (ih (by omega))
    refine key n le_rfl ?_
    rwa [show d' n = c₁ from (ite_eq_right (by omega)).trans (ite_eq_left rfl)]
  -- at one of the two points both labellings are good enough
  obtain ⟨s, hs, hk⟩ : ∃ s ∈ Icc (0 : ℝ) 1, ∀ k ≤ K, ∀ x ∈ S,
      |p s x - val (d' i k x)| ≤ rad k ∧ |p s x - val (d' (i + 1) k x)| ≤ rad k := by
    have hstep (x : I) : |p (i / n) x - p ((i + 1 : ℕ) / n) x| ≤ rad K / 2 := by
      refine (hdist _ _ x).trans_eq ?_
      rw [← hn, Nat.cast_succ, show (i / n - (i + 1) / n : ℝ) = -(1 / n) by ring, abs_neg,
        abs_of_pos (by positivity)]
    by_cases hin : i + 1 = n
    · refine ⟨(i + 1 : ℕ) / n, hmem hi, fun k hk x hx => ⟨?_, hon hi k x hx⟩⟩
      have h₅ := abs_sub_le (p ((i + 1 : ℕ) / n) x) (p (i / n) x) (val (d' i k x))
      have h₆ := hon' hi (by omega) k x hx
      rw [abs_sub_comm (p ((i + 1 : ℕ) / n) x) (p (i / n) x)] at h₅
      linarith [hstep x, rad_antitone hk]
    · refine ⟨i / n, hmem hi.le, fun k hk x hx => ⟨hon hi.le k x hx, ?_⟩⟩
      have h₅ := abs_sub_le (p (i / n) x) (p ((i + 1 : ℕ) / n) x) (val (d' (i + 1) k x))
      have h₆ := hon' (show i + 1 < n by omega) (by omega) k x hx
      linarith [hstep x, rad_antitone hk]
  refine ⟨⟨s, hs⟩, fun k => if k ≤ K then d' i k else d s k,
    fun k => if k ≤ K then d' (i + 1) k else d s k, fun h₅ => h₃ ?_, ?_, fun k x hx => ?_,
    fun k x hx => ?_⟩
  · exact (hQ _ _ fun k hk => ite_eq_left hk).1 h₅
  · exact (hQ _ _ fun k hk => ite_eq_left hk).2 h₄
  · dsimp only
    split_ifs
    exacts [⟨hoff _ k x hx, hoff _ k x hx⟩, ⟨hd s k x hx, hd s k x hx⟩]
  · dsimp only
    split_ifs with hkK
    · exact hk k hkK x hx
    · have := hd' s hs k x hx
      constructor <;> linarith [rad_pos k]

end P0091
