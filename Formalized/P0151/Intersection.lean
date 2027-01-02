module

public import Formalized.P0151.Fourier

/-!
# Simultaneous differences in a dense box

An overlap estimate on the cyclic group gives one in any coordinate direction.
The proof sums over every choice of origin. Each point is counted exactly
`M` times, both in the set and in its intersections with translates.
-/

@[expose] public section

namespace P0151
noncomputable section
open scoped Classical
open Finset

namespace Intersect

variable {K M q r : ℕ} [NeZero M]

/-- The points on one line, parametrized by the displacement of coordinate `j`. -/
def line (j : Fin K) (A : Finset (Fin K → ZMod M)) (v : Fin K → ZMod M) : Finset (ZMod M) :=
  univ.filter fun x => v + Pi.single j x ∈ A

/-- Retain points of `A` whose translate by `d` in coordinate `j` still belongs to `A`. -/
def retain (j : Fin K) (A : Finset (Fin K → ZMod M)) (d : ZMod M) :
    Finset (Fin K → ZMod M) :=
  A.filter fun v => v + Pi.single j d ∈ A

/-- Restriction to a line commutes with taking the intersection with a translate. -/
theorem line_retain (j : Fin K) (A : Finset (Fin K → ZMod M)) (v : Fin K → ZMod M)
    (d : ZMod M) :
    line j (retain j A d) v = (line j A v).filter fun x => x + d ∈ line j A v := by
  ext x
  simp [line, retain, Pi.single_add, add_assoc]

/-- Every displacement acts by a permutation, so every point has `M` preimages. -/
theorem sum_line (j : Fin K) (A : Finset (Fin K → ZMod M)) :
    (∑ v, ((line j A v).card : ℝ)) = M * (A.card : ℝ) := by
  have per (x : ZMod M) :
      (∑ v : Fin K → ZMod M, if v + Pi.single j x ∈ A then (1 : ℝ) else 0) =
        (A.card : ℝ) := by
    calc
      _ = ∑ v, if v ∈ A then (1 : ℝ) else 0 :=
        Equiv.sum_comp (Equiv.addRight (Pi.single j x : Fin K → ZMod M))
          (fun v => if v ∈ A then (1 : ℝ) else 0)
      _ = _ := by rw [sum_boole]; simp
  simp only [line, natCast_card_filter]
  rw [sum_comm]
  simp only [per, sum_const, card_univ, ZMod.card, nsmul_eq_mul]

/-- Linearize the lower bound at the density `δ`, even on very sparse lines. -/
theorem tangent {δ ε m x : ℝ} (hε : ε ≤ δ / 2) (hm : 0 < m) (hx : 0 ≤ x) :
    3 * δ / 2 * x - δ^2 * m ≤ x^2 / m - ε * x := by
  rw [le_sub_iff_add_le, le_div_iff₀ hm]
  linarith only [sq_nonneg (x - δ * m),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε hx) hm.le]

/-- At least one point in the support has value at least the average lower bound. -/
theorem select {ι : Type*} [Fintype ι] {a : ι → ℝ} (h₀ : ∀ i, 0 ≤ a i)
    (h₁ : (∑ i, a i) = 1) {t : ℝ} {b : ι → ℝ} (h : t ≤ ∑ i, a i * b i) :
    ∃ i, a i ≠ 0 ∧ t ≤ b i := by
  by_contra he
  have lt (i : ι) (hi : a i ≠ 0) : b i < t := lt_of_not_ge fun l => he ⟨i, hi, l⟩
  have hlt : (∑ i, a i * b i) < ∑ i, a i * t := by
    apply sum_lt_sum
    · intro i _
      by_cases hi : a i = 0
      · simp [hi]
      · exact mul_le_mul_of_nonneg_left (lt i hi).le (h₀ i)
    · obtain ⟨i, hi, hn⟩ := exists_ne_zero_of_sum_ne_zero (h₁.trans_ne one_ne_zero)
      exact ⟨i, hi, mul_lt_mul_of_pos_left (lt i hn) ((h₀ i).lt_of_ne hn.symm)⟩
  rw [← sum_mul, h₁, one_mul] at hlt
  exact hlt.not_ge h

/-- A single good displacement leaves density at least `δ²/2`. -/
theorem one_step {δ ε : ℝ} (hδ : 0 < δ) (hε : ε ≤ δ / 2)
    (j : Fin K) (h : Overlap (M := M) q r ε) (A : Finset (Fin K → ZMod M))
    (hA : δ * (M : ℝ)^K ≤ A.card) :
    ∃ d : ZMod M, PrimeShift (q := q) (M := M) r d.val ∧
      δ^2 / 2 * (M : ℝ)^K ≤ (retain j A d).card := by
  have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  obtain ⟨a, h₀, h₁, hg, hov⟩ := h
  have hv (v : Fin K → ZMod M) :
      3 * δ / 2 * ((line j A v).card : ℝ) - δ^2 * M ≤
        ∑ d, a d * ((line j (retain j A d) v).card : ℝ) := by
    simp_rw [line_retain]
    exact (tangent hε hm (Nat.cast_nonneg _)).trans (hov _)
  have hs := sum_le_sum (s := univ) (fun v _ => hv v)
  rw [sum_sub_distrib, ← mul_sum, sum_line, sum_const, card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, sum_comm] at hs
  simp_rw [← mul_sum, sum_line] at hs
  have hbound : M * (δ^2 / 2 * (M : ℝ)^K) ≤
      ∑ d, a d * (M * ((retain j A d).card : ℝ)) := by
    refine le_trans ?_ hs
    linarith only [mul_le_mul_of_nonneg_left hA (show 0 ≤ 3 * δ / 2 * (M : ℝ) by positivity)]
  obtain ⟨d, hd, hle⟩ := select h₀ h₁ hbound
  exact ⟨d, hg _ hd, (mul_le_mul_iff_right₀ hm).mp hle⟩

/-- Induct on the number of coordinates. The two points must agree outside the chosen
coordinates, so adding a displacement in a fresh coordinate gives exactly that difference. -/
theorem simultaneous (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ {η : ℝ}, η ≤ ε →
      ∀ {K M q : ℕ} [NeZero M] (f : Fin n → Fin K), Function.Injective f →
      ∀ (r : Fin n → ℕ), (∀ i, Overlap (M := M) q (r i) η) →
      ∀ A : Finset (Fin K → ZMod M), δ * (M : ℝ)^K ≤ A.card →
      ∃ x ∈ A, ∃ y ∈ A,
        (∀ i, PrimeShift (q := q) (M := M) (r i) (y (f i) - x (f i)).val) ∧
        ∀ j, (∀ i, f i ≠ j) → y j = x j := by
  induction n generalizing δ with
  | zero =>
    refine ⟨1, one_pos, le_rfl, ?_⟩
    intro η _ K M q _ f _ r _ A hA
    have hm : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have hpos := (mul_pos hδ (pow_pos hm K)).trans_le hA
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    exact ⟨x, hx, x, hx, fun i => Fin.elim0 i, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ε, hε, he, ih⟩ := ih (δ := δ^2 / 2) (by positivity)
    refine ⟨min ε (δ / 2), lt_min hε (by positivity), (min_le_left _ _).trans he, ?_⟩
    intro η hη K M q _ f hf r h A hA
    obtain ⟨d, hd, hs⟩ := one_step hδ (hη.trans (min_le_right _ _)) (f 0) (h 0) A hA
    obtain ⟨x, hx, y, hy, hg, agree⟩ := ih (hη.trans (min_le_left _ _))
      (fun i => f i.succ) (hf.comp (Fin.succ_injective n))
      (fun i => r i.succ) (fun i => h i.succ) (retain (f 0) A d) hs
    refine ⟨x, (mem_filter.mp hx).1, y + Pi.single (f 0) d, (mem_filter.mp hy).2, ?_, ?_⟩
    · rw [Fin.forall_fin_succ]
      constructor
      · have e := agree (f 0) fun i => hf.ne (Fin.succ_ne_zero i)
        simpa only [Pi.add_apply, Pi.single_eq_same, e, add_sub_cancel_left] using hd
      · intro i
        simpa only [Pi.add_apply, Pi.single_eq_of_ne (hf.ne (Fin.succ_ne_zero i)), add_zero]
          using hg i
    · intro j hj
      rw [Pi.add_apply, Pi.single_eq_of_ne (hj 0).symm, add_zero]
      exact agree j fun i => hj i.succ

end Intersect

/-- One error tolerance works in all ambient dimensions and at all moduli. -/
theorem exists_error (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ {K M q : ℕ} [NeZero M] (f : Fin (k + 1) → Fin K), Function.Injective f →
      ∀ (r : Fin (k + 1) → ℕ), (∀ i, Overlap (M := M) q (r i) ε) →
      ∀ A : Finset (Fin K → ZMod M), δ * (M : ℝ)^K ≤ A.card →
      ∃ x ∈ A, ∃ y ∈ A, ∀ i, PrimeShift (q := q) (M := M) (r i) (y (f i) - x (f i)).val := by
  obtain ⟨ε, hε, he, hs⟩ := Intersect.simultaneous (k + 1) hδ
  refine ⟨ε, hε, he, ?_⟩
  intro K M q _ f hf r h A hA
  obtain ⟨x, hx, y, hy, hg, _⟩ := hs le_rfl f hf r h A hA
  exact ⟨x, hx, y, hy, hg⟩

end
end P0151
