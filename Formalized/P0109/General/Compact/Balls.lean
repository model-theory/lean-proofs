module

public import Formalized.P0109.General.Compact.Transfer
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Balls in the automorphism group of a compact Lie algebra

Let `𝔰` be a Lie algebra over an ordered field `F` with negative definite Killing form. The balls
`killBall F 𝔰 r` around `1` in the group of the automorphisms are defined by the operator norm. We
show that they are invariant under conjugation and inversion, and that they satisfy the triangle
inequality. If `F` is real closed, then for every positive rational number `r` the group is covered
by finitely many translates of the ball of radius `r` (`exists_killBall_cells`). The number of
the translates does not depend on infinitesimals: this is wrong for a radius `r ∈ F` that is
infinitely small.
-/

@[expose] public section

open Set Module
open scoped Matrix

namespace P0109.Twist

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {𝔰 : Type*} [LieRing 𝔰] [LieAlgebra F 𝔰]

section Basic

variable {r s : F} {g k : 𝔰 ≃ₗ⁅F⁆ 𝔰}

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem killingForm_map_map (g : 𝔰 ≃ₗ⁅F⁆ 𝔰) (x y : 𝔰) :
    killingForm F 𝔰 (g x) (g y) = killingForm F 𝔰 x y :=
  LieAlgebra.killingForm_of_equiv_apply g x y

omit [IsStrictOrderedRing F] in
theorem one_mem_killBall (hr : 0 < r) : 1 ∈ killBall F 𝔰 r := by
  refine ⟨0, le_rfl, hr, fun x => ?_⟩
  have h : (1 : 𝔰 ≃ₗ⁅F⁆ 𝔰) x - x = 0 := sub_self x
  rw [h]
  simp

omit [IsStrictOrderedRing F] in
theorem killBall_mono (h : r ≤ s) : killBall F 𝔰 r ⊆ killBall F 𝔰 s :=
  fun _ ⟨t, ht, htr, hx⟩ => ⟨t, ht, htr.trans_le h, hx⟩

omit [IsStrictOrderedRing F] in
theorem inv_mem_killBall (hg : g ∈ killBall F 𝔰 r) : g⁻¹ ∈ killBall F 𝔰 r := by
  obtain ⟨s, hs, hsr, hx⟩ := hg
  refine ⟨s, hs, hsr, fun x => ?_⟩
  have h₁ : g⁻¹ x - x = g⁻¹ (-(g x - x)) := by
    rw [neg_sub, map_sub]
    congr 1
    exact (g.symm_apply_apply x).symm
  rw [h₁, killingForm_map_map, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  exact hx x

omit [IsStrictOrderedRing F] in
theorem conj_mem_killBall (k : 𝔰 ≃ₗ⁅F⁆ 𝔰) (hg : g ∈ killBall F 𝔰 r) :
    k * g * k⁻¹ ∈ killBall F 𝔰 r := by
  obtain ⟨s, hs, hsr, hx⟩ := hg
  refine ⟨s, hs, hsr, fun x => ?_⟩
  have h₁ : (k * g * k⁻¹) x - x = k (g (k⁻¹ x) - k⁻¹ x) := by
    rw [map_sub]
    congr 1
    exact (k.apply_symm_apply x).symm
  rw [h₁, killingForm_map_map, ← killingForm_map_map k⁻¹ x x]
  exact hx _

theorem mul_mem_killBall (h : ∀ x : 𝔰, x ≠ 0 → killingForm F 𝔰 x x < 0)
    (hg : g ∈ killBall F 𝔰 r) (hk : k ∈ killBall F 𝔰 s) : g * k ∈ killBall F 𝔰 (r + s) := by
  obtain ⟨t, ht, htr, hx⟩ := hg
  obtain ⟨t', ht', hts, hx'⟩ := hk
  refine ⟨t + t', by positivity, by linarith, fun x => ?_⟩
  set B : LinearMap.BilinForm F 𝔰 := -killingForm F 𝔰 with hB
  have hB' : ∀ x y, B x y = -killingForm F 𝔰 x y := fun _ _ => rfl
  have hpos : ∀ x, 0 ≤ B x x := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · rw [hB']
      exact neg_nonneg.2 (h x hx).le
  have hsymm : ∀ x y, B x y = B y x := fun x y => by
    rw [hB', hB', LieModule.traceForm_comm]
  set u := g (k x - x) with hu
  set v := g x - x with hv
  have h₁ : (g * k) x - x = u + v := by
    rw [hu, hv, map_sub, sub_add_sub_cancel]
    rfl
  have h₂ : B u u ≤ t' ^ 2 * B x x := by
    rw [hB', hu, killingForm_map_map]
    exact hx' x
  have h₃ : B v v ≤ t ^ 2 * B x x := hx x
  have h₄ : B u v ≤ t * t' * B x x := by
    have h₅ : B u v ^ 2 ≤ (t * t' * B x x) ^ 2 :=
      (LinearMap.BilinForm.apply_sq_le_of_symm B hpos ⟨hsymm⟩ u v).trans
        ((mul_le_mul h₂ h₃ (hpos v) (mul_nonneg (sq_nonneg _) (hpos x))).trans_eq (by ring))
    exact abs_le_of_sq_le_sq' h₅ (mul_nonneg (mul_nonneg ht ht') (hpos x)) |>.2
  have h₅ : B (u + v) (u + v) = B u u + 2 * B u v + B v v := by
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hsymm v u]
    ring
  rw [h₁, ← hB', ← hB', h₅]
  linarith [h₂, h₃, h₄]

end Basic

/-! ### Total boundedness -/

section Cells

/-- The set of all marks `i / k - 1` below `x`, for `i < 2 k`. -/
def marks (k : ℕ) (x : F) : Set (Fin (2 * k)) := {i | (i : F) / k - 1 ≤ x}

/-- Two elements of `[-1, 1]` with the same marks have a distance of at most `1 / k`. -/
theorem sub_le_of_marks_eq {k : ℕ} (hk : 0 < k) {x y : F} (hx : -1 ≤ x) (hy : y ≤ 1)
    (h : marks k x = marks k y) : y - x ≤ 1 / k := by
  by_contra hxy
  push Not at hxy
  have hk' : (0 : F) < k := Nat.cast_pos.2 hk
  have h₁ : ∀ i ≤ 2 * k, (i : F) / k - 1 ≤ x := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using hx
    | succ i ih =>
      intro hi
      have h₂ := ih (by omega)
      have h₃ : ((i + 1 : ℕ) : F) / k - 1 < y := by
        push_cast
        rw [add_div]
        linarith
      have h₄ : i + 1 < 2 * k := by
        have h₅ := h₃.trans_le hy
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hk'] at h₅
        have h₆ : ((i + 1 : ℕ) : F) < ((2 * k : ℕ) : F) := by
          push_cast at h₅ ⊢
          linarith
        exact_mod_cast h₆
      have h₅ : (⟨i + 1, h₄⟩ : Fin (2 * k)) ∈ marks k y := h₃.le
      rw [← h] at h₅
      exact h₅
  have h₂ := h₁ (2 * k) le_rfl
  push_cast at h₂
  rw [mul_div_assoc, div_self hk'.ne'] at h₂
  have h₃ : (0 : F) < 1 / k := by positivity
  linarith

theorem abs_sub_le_of_marks_eq {k : ℕ} (hk : 0 < k) {x y : F} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : marks k x = marks k y) : |x - y| ≤ 1 / k := by
  rw [abs_le] at hx hy ⊢
  constructor
  · linarith [sub_le_of_marks_eq hk hx.1 hy.2 h]
  · linarith [sub_le_of_marks_eq hk hy.1 hx.2 h.symm]

theorem exists_killBall_cells_of_basis {n : ℕ} (b : Basis (Fin n) F 𝔰)
    (hb : ∀ i j, killingForm F 𝔰 (b i) (b j) = -(1 : Matrix _ _ F) i j) {r : ℚ} (hr : 0 < r) :
    ∃ (ι : Type) (_ : Finite ι) (κ : (𝔰 ≃ₗ⁅F⁆ 𝔰) → ι),
      ∀ g k, κ g = κ k → g⁻¹ * k ∈ killBall F 𝔰 (r : F) := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((n : ℚ) / r)
  have hm₀ : 0 < m := by
    have h₁ : (0 : ℚ) < m := (by positivity : (0 : ℚ) ≤ n / r).trans_lt hm
    exact_mod_cast h₁
  -- The squares of the coordinates of the images of the basis vectors have the sum `1`.
  have hsum : ∀ x : 𝔰, ∑ i, b.repr x i ^ 2 = -killingForm F 𝔰 x x := fun x => by
    rw [killingForm_eq_dotProduct b hb, neg_neg]
    simp only [dotProduct, sq]
  have hentry : ∀ (g : 𝔰 ≃ₗ⁅F⁆ 𝔰) (i j), |b.repr (g (b j)) i| ≤ 1 := fun g i j => by
    have h₁ := hsum (g (b j))
    rw [killingForm_map_map, hb, Matrix.one_apply_eq, neg_neg] at h₁
    refine abs_le_one_iff_mul_self_le_one.2 ?_
    rw [← sq, ← h₁]
    exact Finset.single_le_sum (f := fun i => b.repr (g (b j)) i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  refine ⟨Fin n → Fin n → Set (Fin (2 * m)), inferInstance,
    fun g i j => marks m (b.repr (g (b j)) i), fun g k hgk => ?_⟩
  refine ⟨n / m, by positivity, ?_, fun x => ?_⟩
  · have h₁ : (n : ℚ) / m < r := by
      rw [div_lt_iff₀ hr] at hm
      rw [div_lt_iff₀ (by exact_mod_cast hm₀)]
      linarith
    have h₂ : (((n : ℚ) / m : ℚ) : F) < (r : F) := Rat.cast_lt.2 h₁
    rwa [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at h₂
  · have h₁ : (g⁻¹ * k) x - x = g⁻¹ (k x - g x) := by
      rw [map_sub]
      congr 1
      exact (g.symm_apply_apply x).symm
    have h₂ : ∀ i, b.repr (k x - g x) i =
        ∑ j, b.repr x j * (b.repr (k (b j)) i - b.repr (g (b j)) i) := fun i => by
      have h₃ : ∀ e : 𝔰 ≃ₗ⁅F⁆ 𝔰,
          b.repr (e x) i = ∑ j, b.repr x j * b.repr (e (b j)) i := fun e => by
        conv_lhs => rw [← b.sum_repr x]
        have h₄ : e (∑ j, b.repr x j • b j) = ∑ j, b.repr x j • e (b j) := by
          have h₅ := map_sum (e : 𝔰 →ₗ[F] 𝔰) (fun j => b.repr x j • b j) Finset.univ
          simp only [map_smul] at h₅
          exact h₅
        rw [h₄, map_sum, _root_.sum_apply]
        simp only [map_smul, _root_.smul_apply, smul_eq_mul]
      rw [map_sub, _root_.sub_apply, h₃, h₃, ← Finset.sum_sub_distrib]
      simp only [mul_sub]
    rw [h₁, killingForm_map_map, ← hsum, ← hsum]
    calc ∑ i, b.repr (k x - g x) i ^ 2
        ≤ ∑ _i : Fin n, (∑ j, b.repr x j ^ 2) * (n * (1 / m) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [h₂]
          refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          refine (Finset.sum_le_sum fun j _ => ?_).trans_eq
            (b := ∑ _j : Fin n, (1 / (m : F)) ^ 2) ?_
          · refine sq_le_sq' ?_ ?_
            all_goals
              have h₃ := abs_le.1 (abs_sub_le_of_marks_eq hm₀ (hentry k i j) (hentry g i j)
                (congrFun (congrFun hgk i) j).symm)
              linarith [h₃.1, h₃.2]
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (n / m) ^ 2 * ∑ i, b.repr x i ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- **Total boundedness.** For every positive rational number `r` there is a partition of the group
of the automorphisms into finitely many cells such that `g⁻¹ k` lies in the ball of radius `r`, if
`g` and `k` are in the same cell. -/
theorem exists_killBall_cells [IsRealClosed F] [Module.Finite F 𝔰]
    (h : ∀ x : 𝔰, x ≠ 0 → killingForm F 𝔰 x x < 0) {r : ℚ}
    (hr : 0 < r) : ∃ (ι : Type) (_ : Finite ι) (κ : (𝔰 ≃ₗ⁅F⁆ 𝔰) → ι),
      ∀ g k, κ g = κ k → g⁻¹ * k ∈ killBall F 𝔰 (r : F) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis h
  exact exists_killBall_cells_of_basis b hb hr

variable [IsRealClosed F] [Module.Finite F 𝔰]
  (h : ∀ x : 𝔰, x ≠ 0 → killingForm F 𝔰 x x < 0) {r : ℚ} (hr : 0 < r)

include h hr in
/-- Finitely many translates of the ball by elements of `H` cover `H`. -/
theorem exists_finite_cover (H : Set (𝔰 ≃ₗ⁅F⁆ 𝔰)) :
    ∃ T : Set (𝔰 ≃ₗ⁅F⁆ 𝔰), T.Finite ∧ T ⊆ H ∧ ∀ g ∈ H, ∃ t ∈ T, t⁻¹ * g ∈ killBall F 𝔰 (r : F) := by
  obtain ⟨ι, _, κ, hκ⟩ := exists_killBall_cells h hr
  have h₁ : ∀ i ∈ κ '' H, ∃ g ∈ H, κ g = i := fun i hi => hi
  choose! t ht ht' using h₁
  refine ⟨t '' (κ '' H), (toFinite _).image _, ?_, fun g hg => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact ht i hi
  · have hi : κ g ∈ κ '' H := mem_image_of_mem _ hg
    exact ⟨t (κ g), mem_image_of_mem _ hi, hκ _ _ (ht' _ hi)⟩

include h hr in
/-- There is a number `M` such that for every automorphism one of the first `M` powers is in the
ball. -/
theorem exists_pow_mem_killBall : ∃ M : ℕ, ∀ g : 𝔰 ≃ₗ⁅F⁆ 𝔰, ∃ j, 0 < j ∧ j ≤ M ∧
    g ^ j ∈ killBall F 𝔰 (r : F) := by
  obtain ⟨ι, _, κ, hκ⟩ := exists_killBall_cells h hr
  have := Fintype.ofFinite ι
  refine ⟨Fintype.card ι, fun g => ?_⟩
  obtain ⟨i, j, hij, h₁⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card ι + 1) => κ (g ^ (i : ℕ))) (by simp)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm h₁.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  refine ⟨j - i, Nat.sub_pos_of_lt hlt, (Nat.sub_le _ _).trans (Nat.lt_succ_iff.1 j.2), ?_⟩
  have h₂ := hκ _ _ h₁
  have h₃ : (g ^ (i : ℕ))⁻¹ * g ^ (j : ℕ) = g ^ ((j : ℕ) - i) := by
    rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt : (i : ℕ) ≤ j)]
  rwa [h₃] at h₂

end Cells

end P0109.Twist
