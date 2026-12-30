module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Independent vectors of large total weight

Let `s` be a finite family of vectors, every vector with a level in `ℕ`, and let `ω` be a
nonincreasing sequence of nonnegative numbers. If for every `i < j` the vectors of level at most
`i` span a space of dimension at least `(i + 1) c`, then there is an independent subfamily whose
weights `ω(level)` add up to at least `c (ω_0 + … + ω_{j-1})`
(`P0102.Reembed.exists_linearIndependent_sum_ge`).

Proof. By induction on `j` there are `n ≥ j c` independent vectors of level less than `j` whose
weights add up to at least `c (ω_0 + … + ω_{j-1}) + (n - j c) ω_j`
(`P0102.Reembed.exists_linearIndepOn_sum_ge`); here the last term is not negative. For the step
from `j` to `j + 1`, extend them by vectors of level at most `j` to a basis of the span of all
these vectors. The basis has `n' ≥ (j + 1) c` elements, and the `n' - n` new ones have weight at
least `ω_j`. So the weights add up to at least
`c (ω_0 + … + ω_{j-1}) + (n' - j c) ω_j = c (ω_0 + … + ω_j) + (n' - (j + 1) c) ω_j`,
and `ω_j ≥ ω_{j+1}`.
-/

@[expose] public noncomputable section

namespace P0102.Reembed

/-- If for every `i < j` the vectors of level at most `i` span a space of dimension at least
`(i + 1) c`, then among the vectors of level less than `j` there are `n ≥ j c` independent vectors
whose weights add up to at least `c (ω_0 + … + ω_{j-1}) + (n - j c) ω_j`. -/
theorem exists_linearIndepOn_sum_ge {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {X : Type*} [Fintype X] (s : X → V) (level : X → ℕ) {ω : ℕ → ℝ} (hω : Antitone ω) {c : ℕ}
    (j : ℕ) (hdim : ∀ i < j, (i + 1) * c ≤
      Module.finrank K (Submodule.span K (s '' {x | level x ≤ i}))) :
    ∃ S : Finset X, (∀ x ∈ S, level x < j) ∧ LinearIndepOn K s (S : Set X) ∧ j * c ≤ S.card ∧
      (c : ℝ) * ∑ i ∈ Finset.range j, ω i + ((S.card : ℝ) - j * c) * ω j ≤
        ∑ x ∈ S, ω (level x) := by
  classical
  induction j with
  | zero => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨S, hSj, hS, -, hsum⟩ := ih fun i hi => hdim i (hi.trans j.lt_succ_self)
    obtain ⟨B, hBj, hSB, hspan, hB⟩ := exists_linearIndepOn_extension hS
      (t := {x | level x ≤ j}) fun x hx => (hSj x hx).le
    lift B to Finset X using Set.toFinite B
    have hSB' : S ⊆ B := Finset.coe_subset.1 hSB
    have h1 : (j + 1) * c ≤ B.card := by
      have h2 : Module.finrank K (Submodule.span K (s '' (B : Set X))) = B.card := by
        rw [Set.image_eq_range]
        exact (finrank_span_eq_card hB).trans (Fintype.card_coe B)
      have := FiniteDimensional.span_of_finite K (Set.toFinite (s '' (B : Set X)))
      exact (hdim j j.lt_succ_self).trans
        ((Submodule.finrank_mono (Submodule.span_le.2 hspan)).trans h2.le)
    refine ⟨B, fun x hx => Nat.lt_succ_of_le (hBj hx), hB, h1, ?_⟩
    have h3 : ((B \ S).card : ℝ) * ω j ≤ ∑ x ∈ B \ S, ω (level x) := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun x hx => hω (hBj (Finset.mem_sdiff.1 hx).1)
    have h4 : ((B \ S).card : ℝ) + S.card = B.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hSB'
    have h5 : ((j : ℝ) + 1) * c ≤ B.card := by exact_mod_cast h1
    have h6 := mul_le_mul_of_nonneg_left (hω j.le_succ) (sub_nonneg.2 h5)
    rw [← Finset.sum_sdiff hSB', Finset.sum_range_succ, Nat.cast_succ]
    rw [← h4] at h6 ⊢
    linarith

/-- An independent subfamily whose weights add up to at least `c (ω_0 + … + ω_{j-1})`. -/
theorem exists_linearIndependent_sum_ge {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {X : Type*} [Fintype X] (s : X → V) (level : X → ℕ) {ω : ℕ → ℝ} (hω : Antitone ω)
    (hω0 : ∀ i, 0 ≤ ω i) {j c : ℕ}
    (hdim : ∀ i < j, (i + 1) * c ≤
      Module.finrank K (Submodule.span K (s '' {x | level x ≤ i}))) :
    ∃ S : Finset X, LinearIndependent K (fun x : S => s x) ∧
      (c : ℝ) * ∑ i ∈ Finset.range j, ω i ≤ ∑ x ∈ S, ω (level x) := by
  obtain ⟨S, -, hS, hcard, hsum⟩ := exists_linearIndepOn_sum_ge s level hω j hdim
  refine ⟨S, hS, le_trans (le_add_of_nonneg_right (mul_nonneg ?_ (hω0 j))) hsum⟩
  exact sub_nonneg.2 (by exact_mod_cast hcard)

end P0102.Reembed
