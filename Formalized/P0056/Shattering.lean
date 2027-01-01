module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Weighted counts of shattered sets

Let `r : ι → X → Prop` be a family of subsets of a finite set `X`: the index `y` stands for the set
of all points `x` with `r y x`. A finite set `F` of indices *shatters* a set `S` of points if every
subset of `S` is the trace on `S` of a set of the family with an index in `F`. For a *weight*
`w : X → [0, ∞)`, the number `P0056.shatterSum r w F` is the sum of the products `∏ x ∈ S, w x` over
all sets `S` that are shattered by `F`. The `w`-*distance* `P0056.dist r w y y'` of two indices is
the weight of the set of all points at which the two sets differ.

Suppose that all shattered sets have at most `d ≥ 1` elements. We compare the number of elements of
`F` with the square of `shatterSum r w F`.

* `P0056.exists_subset_dist_le`: every `A` contains a set `B` whose elements have distances at most
  `8 * d`, and the ratio of `#B` and the square of the count for `B` is at least half the ratio for
  `A`.
* `P0056.shatterSum_le`: if we add a weight `v` with total mass at most `d` and multiply the sum by
  `γ ≥ 1`, then the count grows at most by the factor `(3 * γ) ^ d`.

These are Lemmas 9 and 10 in S. Hanneke and A. Shaeiri, *Shattering, Stars, and Thresholds*,
arXiv:2612.37345, with the square of the count in place of the third power.
-/

@[expose] public section

open Finset

namespace P0056

variable {ι X : Type*}

/-- The sets `{x | r y x}`, for `y ∈ F`, **shatter** the finite set `S` of points: every subset `T`
of `S` is the trace on `S` of one of them. -/
def Shatters (r : ι → X → Prop) (F : Finset ι) (S : Finset X) : Prop :=
  ∀ T ⊆ S, ∃ y ∈ F, ∀ x ∈ S, r y x ↔ x ∈ T

theorem Shatters.mono {r : ι → X → Prop} {F F' : Finset ι} {S S' : Finset X}
    (h : Shatters r F S) (hF : F ⊆ F') (hS : S' ⊆ S) : Shatters r F' S' := fun T hT =>
  let ⟨y, hy, hyT⟩ := h T (hT.trans hS)
  ⟨y, hF hy, fun x hx => hyT x (hS hx)⟩

variable [Fintype X]

open Classical in
/-- The finite set of all sets of points that are shattered by `F`. -/
noncomputable def shattered (r : ι → X → Prop) (F : Finset ι) : Finset (Finset X) :=
  {S | Shatters r F S}

@[simp]
theorem mem_shattered {r : ι → X → Prop} {F : Finset ι} {S : Finset X} :
    S ∈ shattered r F ↔ Shatters r F S := by
  simp [shattered]

/-- The **weighted count** of the sets that are shattered by `F`: the sum of the products of the
weights of their elements. -/
noncomputable def shatterSum (r : ι → X → Prop) (w : X → ℝ) (F : Finset ι) : ℝ :=
  ∑ S ∈ shattered r F, ∏ x ∈ S, w x

open Classical in
/-- The `w`-**distance** of the sets with the indices `y` and `y'`: the weight of the set of all
points that belong to exactly one of them. -/
noncomputable def dist (r : ι → X → Prop) (w : X → ℝ) (y y' : ι) : ℝ :=
  ∑ x with ¬ (r y x ↔ r y' x), w x

variable {r : ι → X → Prop} {w : X → ℝ}

section Basic

variable (hw : ∀ x, 0 ≤ w x)

include hw

/-- The empty set is shattered, and so the weighted count is at least `1`. -/
theorem one_le_shatterSum {F : Finset ι} (hF : F.Nonempty) : 1 ≤ shatterSum r w F := by
  classical
  obtain ⟨y, hy⟩ := hF
  have h : Shatters r F ∅ := fun T hT => ⟨y, hy, by simp⟩
  calc (1 : ℝ) = ∏ x ∈ (∅ : Finset X), w x := by simp
    _ ≤ _ := single_le_sum (f := fun S : Finset X => ∏ x ∈ S, w x)
      (fun S _ => prod_nonneg fun x _ => hw x) (by simpa using h)

theorem shatterSum_nonneg (F : Finset ι) : 0 ≤ shatterSum r w F :=
  sum_nonneg fun _ _ => prod_nonneg fun x _ => hw x

theorem shatterSum_mono {F F' : Finset ι} (h : F ⊆ F') :
    shatterSum r w F ≤ shatterSum r w F' := by
  classical
  exact sum_le_sum_of_subset_of_nonneg
    (fun S hS => mem_shattered.2 ((mem_shattered.1 hS).mono h subset_rfl))
    fun S _ _ => prod_nonneg fun x _ => hw x

/-- The distance satisfies the triangle inequality. -/
theorem dist_le_add (y₀ y y' : ι) : dist r w y y' ≤ dist r w y₀ y + dist r w y₀ y' := by
  classical
  simp only [dist, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := hw x
  by_cases h : r y x <;> by_cases h' : r y' x <;> by_cases h₀ : r y₀ x <;> simp [h, h', h₀, this]

open Classical in
/-- We divide `F` into the indices `y` with `r y x` and those without. A set that is shattered by
both parts does not contain `x`, and together with `x` it is shattered by `F`. -/
theorem mul_shatterSum_filter_add_le (F : Finset ι) (x : X) :
    w x * (shatterSum r w {y ∈ F | r y x} + shatterSum r w {y ∈ F | ¬ r y x}) ≤
      w x * shatterSum r w F + ∑ S ∈ shattered r F with x ∈ S, ∏ z ∈ S, w z := by
  have h0 (S : Finset X) : 0 ≤ ∏ z ∈ S, w z := prod_nonneg fun z _ => hw z
  set A := shattered r {y ∈ F | r y x} with hA
  set B := shattered r {y ∈ F | ¬ r y x} with hB
  have hx {S : Finset X} (hS : S ∈ A) : x ∉ S := fun hxS => by
    obtain ⟨y, hy, h⟩ := mem_shattered.1 hS ∅ (empty_subset _)
    exact absurd ((h x hxS).1 (mem_filter.1 hy).2) (notMem_empty x)
  have h1 : ∑ S ∈ A ∪ B, ∏ z ∈ S, w z ≤ shatterSum r w F := by
    refine sum_le_sum_of_subset_of_nonneg (fun S hS => mem_shattered.2 ?_) fun S _ _ => h0 S
    exact (mem_union.1 hS).elim (fun h => (mem_shattered.1 h).mono (filter_subset _ _) subset_rfl)
      fun h => (mem_shattered.1 h).mono (filter_subset _ _) subset_rfl
  have h2 : w x * ∑ S ∈ A ∩ B, ∏ z ∈ S, w z ≤ ∑ S ∈ shattered r F with x ∈ S, ∏ z ∈ S, w z := by
    rw [mul_sum]
    refine sum_le_sum_of_injOn (insert x) (fun S hS S' hS' h => ?_) (fun S hS => ?_)
      (fun S hS => (prod_insert (hx (mem_inter.1 hS).1)).ge) fun S _ _ => h0 S
    · rw [← erase_insert (hx (mem_inter.1 hS).1), ← erase_insert (hx (mem_inter.1 hS').1)]
      exact congrArg (fun A => A.erase x) h
    · obtain ⟨S, hS', rfl⟩ := mem_image.1 hS
      obtain ⟨hSA, hSB⟩ := mem_inter.1 hS'
      refine mem_filter.2 ⟨mem_shattered.2 fun T hT => ?_, mem_insert_self x S⟩
      have hT' {z : X} (hz : z ∈ T) (hzx : z ≠ x) : z ∈ S := (mem_insert.1 (hT hz)).resolve_left hzx
      by_cases hxT : x ∈ T
      · obtain ⟨y, hy, h⟩ := mem_shattered.1 hSA (T.erase x) fun z hz =>
          hT' (mem_of_mem_erase hz) (ne_of_mem_erase hz)
        refine ⟨y, (mem_filter.1 hy).1, fun z hz => ?_⟩
        rcases mem_insert.1 hz with rfl | hzS
        · exact iff_of_true (mem_filter.1 hy).2 hxT
        · rw [h z hzS, mem_erase, and_iff_right]
          rintro rfl
          exact hx hSA hzS
      · obtain ⟨y, hy, h⟩ := mem_shattered.1 hSB T fun z hz => hT' hz fun h => hxT (h ▸ hz)
        refine ⟨y, (mem_filter.1 hy).1, fun z hz => ?_⟩
        rcases mem_insert.1 hz with rfl | hzS
        · exact iff_of_false (mem_filter.1 hy).2 hxT
        · exact h z hzS
  calc w x * (shatterSum r w {y ∈ F | r y x} + shatterSum r w {y ∈ F | ¬ r y x})
      = w x * ∑ S ∈ A ∪ B, ∏ z ∈ S, w z + w x * ∑ S ∈ A ∩ B, ∏ z ∈ S, w z := by
        rw [← mul_add, sum_union_inter, shatterSum, shatterSum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 (hw x)) h2

open Classical in
/-- The sum over all points `x` of the weighted counts of the shattered sets that contain `x`. -/
theorem sum_sum_le {d : ℕ} {F : Finset ι} (hd : ∀ S, Shatters r F S → #S ≤ d) :
    ∑ x, ∑ S ∈ shattered r F with x ∈ S, ∏ z ∈ S, w z ≤ d * shatterSum r w F := by
  rw [sum_comm' (t' := shattered r F) (s' := fun S => S) (by simp [and_comm]), shatterSum,
    mul_sum]
  refine sum_le_sum fun S hS => ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd S (mem_shattered.1 hS))
    (prod_nonneg fun z _ => hw z)

end Basic

/-! ### Subsets of small diameter -/

/-- An inequality between real numbers. For `p = m₀ / (m₀ + m₁)` it says that `z₀ ≥ √p * z` and
`z₁ ≥ √(1 - p) * z` imply `z₀ + z₁ ≥ (1 + p * (1 - p)) * z`. -/
theorem add_mul_le_of_mul_sq_le {m₀ m₁ z z₀ z₁ : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (h₀ : m₀ * z ^ 2 ≤ (m₀ + m₁) * z₀ ^ 2)
    (h₁ : m₁ * z ^ 2 ≤ (m₀ + m₁) * z₁ ^ 2) :
    ((m₀ + m₁) ^ 2 + m₀ * m₁) * z ≤ (m₀ + m₁) ^ 2 * (z₀ + z₁) := by
  set m := m₀ + m₁ with hm
  have hm' : 0 ≤ m := by positivity
  have hp : 4 * (m₀ * m₁) ≤ m ^ 2 := by nlinarith [sq_nonneg (m₀ - m₁)]
  have hp' : 0 ≤ m₀ * m₁ := by positivity
  have h2 : 2 * (m₀ * m₁) * z ^ 2 ≤ m ^ 2 * (z₀ * z₁) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc (2 * (m₀ * m₁) * z ^ 2) ^ 2 = 4 * (m₀ * m₁) * ((m₀ * z ^ 2) * (m₁ * z ^ 2)) := by ring
      _ ≤ m ^ 2 * ((m * z₀ ^ 2) * (m * z₁ ^ 2)) := by gcongr
      _ = (m ^ 2 * (z₀ * z₁)) ^ 2 := by ring
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h3 : m * (m * z ^ 2) ≤ m * (m * (z₀ ^ 2 + z₁ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ hm'
    calc m * z ^ 2 = m₀ * z ^ 2 + m₁ * z ^ 2 := by rw [hm]; ring
      _ ≤ m * z₀ ^ 2 + m * z₁ ^ 2 := add_le_add h₀ h₁
      _ = _ := by ring
  have h4 : 0 ≤ (m₀ * m₁) * z ^ 2 := by positivity
  calc ((m ^ 2 + m₀ * m₁) * z) ^ 2
      = m ^ 2 * (m ^ 2 * z ^ 2 + 2 * ((m₀ * m₁) * z ^ 2)) + (m₀ * m₁) * ((m₀ * m₁) * z ^ 2) := by
        ring
    _ ≤ m ^ 2 * (m ^ 2 * z ^ 2 + 2 * ((m₀ * m₁) * z ^ 2)) + m ^ 2 * ((m₀ * m₁) * z ^ 2) := by
        gcongr
        linarith
    _ ≤ m ^ 2 * (m ^ 2 * (z₀ ^ 2 + z₁ ^ 2) + 2 * (m ^ 2 * (z₀ * z₁))) := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = (m ^ 2 * (z₀ + z₁)) ^ 2 := by ring

open Classical in
/-- The sum of all distances between elements of `F`. -/
theorem sum_dist (r : ι → X → Prop) (w : X → ℝ) (F : Finset ι) :
    ∑ y ∈ F, ∑ y' ∈ F, dist r w y y' =
      ∑ x, w x * (2 * (#{y ∈ F | ¬ r y x} * #{y ∈ F | r y x})) := by
  simp only [dist, sum_filter]
  rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have h (y : ι) : ∑ y' ∈ F, (if ¬ (r y x ↔ r y' x) then w x else 0) =
      if r y x then #{y ∈ F | ¬ r y x} * w x else #{y ∈ F | r y x} * w x := by
    split_ifs with hy <;> simp [hy, sum_ite]
  rw [sum_congr rfl fun y _ => h y, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- **Subsets of small diameter.** Suppose that all sets that are shattered by `A` have at most
`d ≥ 1` elements. If the number of elements of `A` is at least `2 * c` times the square of the
weighted count for `A`, then `A` contains a nonempty set `B` such that the number of elements of `B`
is at least `c` times the square of the weighted count for `B`, and all distances between elements
of `B` are at most `8 * d`. -/
theorem exists_subset_dist_le (hw : ∀ x, 0 ≤ w x) {d : ℕ} (hd1 : 1 ≤ d) {A : Finset ι}
    (hA : A.Nonempty) (hd : ∀ S, Shatters r A S → #S ≤ d) {c : ℝ} (hc : 0 < c)
    (h : 2 * c * shatterSum r w A ^ 2 ≤ #A) :
    ∃ B ⊆ A, B.Nonempty ∧ c * shatterSum r w B ^ 2 ≤ #B ∧
      ∀ y ∈ B, ∀ y' ∈ B, dist r w y y' ≤ 8 * d := by
  classical
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  -- a minimal subset `F` with the same lower bound for the ratio, so that the ratio for every
  -- subset of `F` is at most the ratio for `F`
  obtain ⟨F, hFA, hF⟩ := exists_minimal_le_of_wellFoundedLT
    (fun F : Finset ι => F.Nonempty ∧ 2 * c * shatterSum r w F ^ 2 ≤ #F) A ⟨hA, h⟩
  have hz : 1 ≤ shatterSum r w F := one_le_shatterSum hw hF.prop.1
  have hm : (0 : ℝ) < #F := by exact_mod_cast hF.prop.1.card_pos
  have hsub (G : Finset ι) (hG : G ⊆ F) :
      (#G : ℝ) * shatterSum r w F ^ 2 ≤ #F * shatterSum r w G ^ 2 := by
    rcases G.eq_empty_or_nonempty with rfl | hGne
    · simpa using mul_nonneg hm.le (sq_nonneg (shatterSum r w ∅))
    by_cases hGc : 2 * c * shatterSum r w G ^ 2 ≤ #G
    · rw [subset_antisymm hG (hF.le_of_le ⟨hGne, hGc⟩ hG)]
    · calc (#G : ℝ) * shatterSum r w F ^ 2
          ≤ 2 * c * shatterSum r w G ^ 2 * shatterSum r w F ^ 2 := by
            gcongr
            exact (not_le.1 hGc).le
        _ = 2 * c * shatterSum r w F ^ 2 * shatterSum r w G ^ 2 := by ring
        _ ≤ _ := by
            gcongr
            exact hF.prop.2
  -- the weighted number of pairs in `F` that differ at a point
  have hpairs : ∑ x, w x * (#{y ∈ F | ¬ r y x} * #{y ∈ F | r y x} : ℝ) ≤ d * (#F : ℝ) ^ 2 := by
    have hx (x : X) : w x * (#{y ∈ F | ¬ r y x} * #{y ∈ F | r y x} : ℝ) * shatterSum r w F ≤
        (#F : ℝ) ^ 2 * ∑ S ∈ shattered r F with x ∈ S, ∏ z ∈ S, w z := by
      have hcard : (#{y ∈ F | ¬ r y x} + #{y ∈ F | r y x} : ℝ) = #F := by
        rw [add_comm]
        exact_mod_cast card_filter_add_card_filter_not (s := F) fun y => r y x
      have h1 := add_mul_le_of_mul_sq_le (z := shatterSum r w F) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (shatterSum_nonneg hw _) (shatterSum_nonneg hw _)
        (hcard ▸ hsub {y ∈ F | ¬ r y x} (filter_subset _ _))
        (hcard ▸ hsub {y ∈ F | r y x} (filter_subset _ _))
      rw [hcard] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (hw x)
      have h3 := mul_le_mul_of_nonneg_left (mul_shatterSum_filter_add_le (r := r) hw F x)
        (sq_nonneg (#F : ℝ))
      linarith
    have h4 := sum_le_sum fun x (_ : x ∈ univ) => hx x
    rw [← sum_mul, ← mul_sum] at h4
    have h5 := mul_le_mul_of_nonneg_left
      (sum_sum_le hw fun S hS => hd S (hS.mono hFA subset_rfl)) (sq_nonneg (#F : ℝ))
    refine le_of_mul_le_mul_right (h4.trans (h5.trans_eq ?_)) (zero_lt_one.trans_le hz)
    ring
  -- an element of `F` with a small mean distance to the others
  obtain ⟨y₀, -, hy₀⟩ : ∃ y₀ ∈ F, ∑ y ∈ F, dist r w y₀ y ≤ 2 * d * #F := by
    refine exists_le_of_sum_le hF.prop.1 ?_
    rw [sum_dist, sum_const, nsmul_eq_mul]
    calc ∑ x, w x * (2 * (#{y ∈ F | ¬ r y x} * #{y ∈ F | r y x}) : ℝ)
        = 2 * ∑ x, w x * (#{y ∈ F | ¬ r y x} * #{y ∈ F | r y x} : ℝ) := by
          rw [mul_sum]
          exact sum_congr rfl fun x _ => by ring
      _ ≤ 2 * (d * (#F : ℝ) ^ 2) := by gcongr
      _ = _ := by ring
  -- at least half of the elements of `F` are close to it
  have hhalf : (#F : ℝ) ≤ 2 * #{y ∈ F | dist r w y₀ y ≤ 4 * d} := by
    have h1 : (#{y ∈ F | ¬ dist r w y₀ y ≤ 4 * d} : ℝ) * (4 * d) ≤ 2 * d * #F := by
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ _ _ fun y hy => (not_le.1 (mem_filter.1 hy).2).le).trans
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => ?_).trans hy₀)
      exact sum_nonneg fun x _ => hw x
    have h2 : (#{y ∈ F | dist r w y₀ y ≤ 4 * d} + #{y ∈ F | ¬ dist r w y₀ y ≤ 4 * d} : ℝ) = #F := by
      exact_mod_cast card_filter_add_card_filter_not (s := F) fun y => dist r w y₀ y ≤ 4 * d
    have h3 : (#{y ∈ F | ¬ dist r w y₀ y ≤ 4 * d} : ℝ) * 2 ≤ #F := by
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * d by linarith)
      linarith
    linarith
  refine ⟨{y ∈ F | dist r w y₀ y ≤ 4 * d}, (filter_subset _ _).trans hFA, ?_, ?_, ?_⟩
  · rw [← card_pos]
    have : (0 : ℝ) < #{y ∈ F | dist r w y₀ y ≤ 4 * d} := by linarith
    exact_mod_cast this
  · have h1 : shatterSum r w {y ∈ F | dist r w y₀ y ≤ 4 * d} ^ 2 ≤ shatterSum r w F ^ 2 :=
      pow_le_pow_left₀ (shatterSum_nonneg hw _) (shatterSum_mono hw (filter_subset _ _)) 2
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    linarith [hF.prop.2]
  · intro y hy y' hy'
    linarith [dist_le_add (r := r) hw y₀ y y', (mem_filter.1 hy).2, (mem_filter.1 hy').2]

/-! ### Change of the weight -/

/-- **Change of the weight.** Suppose that all sets that are shattered by `F` have at most `d`
elements. If we add to `w` a weight `v` with total mass at most `d` and multiply the sum by `γ ≥ 1`,
then the weighted count grows at most by the factor `(3 * γ) ^ d`. -/
theorem shatterSum_le (hw : ∀ x, 0 ≤ w x) {v : X → ℝ} (hv : ∀ x, 0 ≤ v x) {d : ℕ} {F : Finset ι}
    (hd : ∀ S, Shatters r F S → #S ≤ d) (hvd : ∑ x, v x ≤ d) {γ : ℝ} (hγ : 1 ≤ γ) :
    shatterSum r (fun x => γ * (w x + v x)) F ≤ (3 * γ) ^ d * shatterSum r w F := by
  classical
  have h1 : ∑ U : Finset X, ∏ x ∈ U, v x ≤ 3 ^ d := by
    have : ∑ U : Finset X, ∏ x ∈ U, v x = ∏ x, (1 + v x) := by
      rw [prod_one_add, powerset_univ]
    rw [this]
    calc ∏ x, (1 + v x) ≤ Real.exp (∑ x, v x) := Real.prod_one_add_le_exp_sum _ hv
      _ ≤ Real.exp d := Real.exp_le_exp.2 hvd
      _ = Real.exp 1 ^ d := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ 3 ^ d := by
        gcongr
        linarith [Real.exp_one_lt_d9]
  have h2 (T : Finset X) :
      ∑ S ∈ shattered r F with T ⊆ S, ∏ x ∈ S \ T, v x ≤ ∑ U : Finset X, ∏ x ∈ U, v x := by
    refine sum_le_sum_of_injOn (· \ T) (fun S hS S' hS' h => ?_) (subset_univ _) (fun _ _ => le_rfl)
      fun U _ _ => prod_nonneg fun x _ => hv x
    have h : S \ T = S' \ T := h
    rw [← sdiff_union_of_subset (mem_filter.1 hS).2, h, sdiff_union_of_subset (mem_filter.1 hS').2]
  calc shatterSum r (fun x => γ * (w x + v x)) F
      ≤ ∑ S ∈ shattered r F, γ ^ d * ∑ T ∈ S.powerset, (∏ x ∈ T, w x) * ∏ x ∈ S \ T, v x := by
        refine sum_le_sum fun S hS => ?_
        rw [prod_mul_distrib, prod_const, ← prod_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hγ (hd S (mem_shattered.1 hS)))
          (prod_nonneg fun x _ => add_nonneg (hw x) (hv x))
    _ = γ ^ d * ∑ T ∈ shattered r F, ∑ S ∈ shattered r F with T ⊆ S,
          (∏ x ∈ T, w x) * ∏ x ∈ S \ T, v x := by
        rw [← mul_sum]
        congr 1
        refine sum_comm' fun S T => ?_
        simp only [mem_powerset, mem_filter, mem_shattered]
        exact ⟨fun h => ⟨h, h.1.mono subset_rfl h.2⟩, fun h => h.1⟩
    _ ≤ γ ^ d * ∑ T ∈ shattered r F, (∏ x ∈ T, w x) * 3 ^ d := by
        gcongr with T
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((h2 T).trans h1) (prod_nonneg fun x _ => hw x)
    _ = (3 * γ) ^ d * shatterSum r w F := by
        rw [← sum_mul, shatterSum, mul_pow]
        ring

end P0056
