module

public import Formalized.P0111.Basic

/-!
# P0111: the support of an edge

A point `x` that lies outside a closed set `X` has a load of at most `a` in `X`. Then the lines of
`X` through `x` and another point `y` give together a discount of less than `θ 1` if `X` is finite
(`Str.support_lt`), and the difference is at least `ε i / 2` if there is no line of level `i` among
them (`Str.support_le_of_missing`). If on the other hand the support of `x` and `y` is larger than
`θ 1`, then their loads are larger than `a` by a definite amount (`Str.le_load_of_lt_support`). In a
sparse set this can happen only for few points `y`: this is the main estimate
`Str.sum_excess_le`.

The first three statements follow from a comparison of sums of prices `c i` with the sums of the
corresponding discounts `ε i` (`sum_ε_le_of_sum_c_lt`). It looks at the least level that does not
occur exactly once. If it occurs at least twice, then the prices add up to more than `a`. If it does
not occur, then the lines of higher levels cannot replace it, because the quotient `ε i / c i`
decreases rapidly.
-/

@[expose] public section

namespace P0111

open Finset

/-! ### The comparison of prices and discounts -/

/-- A sum over a set that has exactly one element of each of the levels `1, …, k`. -/
theorem sum_comp_eq_sum_Icc {ι : Type*} {G : Finset ι} {v : ι → ℕ} {k : ℕ}
    (hv : ∀ l ∈ G, v l ∈ Icc 1 k) (h : ∀ i ∈ Icc 1 k, #{l ∈ G | v l = i} = 1) (g : ℕ → ℝ) :
    ∑ l ∈ G, g (v l) = ∑ i ∈ Icc 1 k, g i := by
  rw [← sum_fiberwise_of_maps_to hv]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_congr rfl fun l hl => congrArg g (mem_filter.1 hl).2, sum_const, h i hi, one_smul]

/-- There is a least level `k + 1` such that the number of elements of this level in the finite set
`G` is not equal to one. -/
theorem exists_card_level_ne_one {ι : Type*} (G : Finset ι) (v : ι → ℕ) :
    ∃ k, (∀ i ∈ Icc 1 k, #{l ∈ G | v l = i} = 1) ∧ #{l ∈ G | v l = k + 1} ≠ 1 := by
  have hex : ∃ k, #{l ∈ G | v l = k + 1} ≠ 1 := by
    refine ⟨G.sup v, fun h => ?_⟩
    obtain ⟨l, hl⟩ := card_pos.1 (h.symm ▸ one_pos)
    rw [mem_filter] at hl
    have := le_sup (f := v) hl.1
    omega
  refine ⟨Nat.find hex, fun i hi => ?_, Nat.find_spec hex⟩
  rw [mem_Icc] at hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hi.1)
  exact not_not.1 (Nat.find_min hex hi.2)

/-- **The comparison of prices and discounts.** Let `G` be a finite set of lines that has exactly
one line of each of the levels `1, …, k`, but not of level `k + 1`. If the prices of the lines add
up to less than `a + c (k + 1) / 2`, then the discounts add up to less than `θ 1`, by a definite
amount. -/
theorem sum_ε_le_of_sum_c_lt {ι : Type*} {G : Finset ι} {v : ι → ℕ} (hv : ∀ l ∈ G, v l ≠ 0)
    {k : ℕ} (h₁ : ∀ i ∈ Icc 1 k, #{l ∈ G | v l = i} = 1) (h₂ : #{l ∈ G | v l = k + 1} ≠ 1)
    (h : ∑ l ∈ G, c (v l) < a + c (k + 1) / 2) :
    ∑ l ∈ G, ε (v l) ≤ θ 1 - ε (k + 1) / 2 := by
  have split (g : ℕ → ℝ) : ∑ l ∈ G, g (v l) = ∑ i ∈ Icc 1 k, g i +
      #{l ∈ G | v l = k + 1} * g (k + 1) + ∑ l ∈ G with k + 1 < v l, g (v l) := by
    have e₁ : ∑ l ∈ G with v l ≤ k, g (v l) = ∑ i ∈ Icc 1 k, g i := by
      refine sum_comp_eq_sum_Icc (fun l hl => ?_) (fun i hi => ?_) g
      · rw [mem_filter] at hl
        exact mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (hv l hl.1), hl.2⟩
      · rw [← h₁ i hi, filter_filter]
        refine congrArg card (filter_congr fun l _ => ?_)
        rw [mem_Icc] at hi
        exact ⟨fun h => h.2, fun h => ⟨h.le.trans hi.2, h⟩⟩
    have e₂ : ∑ l ∈ G with v l = k + 1, g (v l) = #{l ∈ G | v l = k + 1} * g (k + 1) := by
      rw [sum_congr rfl fun l hl => congrArg g (mem_filter.1 hl).2, sum_const, nsmul_eq_mul]
    rw [← e₁, ← e₂, ← sum_filter_add_sum_filter_not G (fun l => v l ≤ k), add_assoc]
    congr 1
    rw [← sum_filter_add_sum_filter_not {l ∈ G | ¬ v l ≤ k} (fun l => v l = k + 1), filter_filter,
      filter_filter]
    congr 1
    · exact sum_congr (filter_congr fun l _ => by omega) fun _ _ => rfl
    · exact sum_congr (filter_congr fun l _ => by omega) fun _ _ => rfl
  have hc := c_pos (k + 1)
  have hε := ε_pos (k + 1)
  have hl := lt_sum_c (k + 1)
  rw [sum_Icc_succ_top (Nat.le_add_left 1 k)] at hl
  rw [split c] at h
  have hpos : 0 ≤ ∑ l ∈ G with k + 1 < v l, c (v l) := sum_nonneg fun l _ => (c_pos _).le
  -- there is no line of level `k + 1`
  have h0 : #{l ∈ G | v l = k + 1} = 0 := by
    by_contra h0
    have h2 : (2 : ℝ) ≤ #{l ∈ G | v l = k + 1} := by exact_mod_cast (by omega)
    nlinarith
  rw [h0, Nat.cast_zero, zero_mul, add_zero] at h
  -- the lines of higher levels give small discounts
  have hs : 64 * ((∑ l ∈ G with k + 1 < v l, ε (v l)) * c (k + 1)) ≤
      ε (k + 1) * ∑ l ∈ G with k + 1 < v l, c (v l) := by
    rw [sum_mul, mul_sum, mul_sum]
    exact sum_le_sum fun l hl => ε_mul_c_le (Nat.succ_ne_zero k) (mem_filter.1 hl).2
  have hs' : ∑ l ∈ G with k + 1 < v l, ε (v l) ≤ ε (k + 1) / 2 := by
    refine le_of_mul_le_mul_right ?_ hc
    nlinarith
  rw [split ε, h0, Nat.cast_zero, zero_mul, add_zero, sum_ε]
  linarith [ε_le_θ (k + 1)]

namespace Str

variable {Ω : Type*} {S : Str Ω} {F : Finset Ω} {x y : Ω}

/-! ### The support of two points -/

theorem support_comm (F : Finset Ω) (x y : Ω) : S.support F x y = S.support F y x :=
  sum_congr rfl fun l _ => S.disc_comm x y l

open scoped Classical in
/-- The common load of `x` and `y` is the sum of the prices of the lines through both points. -/
theorem load_filter_eq (F : Finset Ω) (x y : Ω) :
    S.load (F.filter fun l => S.I y l) x = ∑ l ∈ F with S.I x l ∧ S.I y l, c (S.lev l) := by
  rw [load, sum_filter, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  by_cases hx : S.I x l <;> by_cases hy : S.I y l <;> simp [inc, hx, hy]

open scoped Classical in
/-- The support is the sum of the discounts of the lines through both points. -/
theorem support_eq (F : Finset Ω) (x y : Ω) :
    S.support F x y = ∑ l ∈ F with S.I x l ∧ S.I y l, ε (S.lev l) := by
  rw [support, sum_filter]
  rfl

/-- If the load of `x` is at most `a`, then for some `k` there are lines of all levels `1, …, k` in
`F` through `x` and `y`, and the support is smaller than the price of an edge by at least
`ε (k + 1) / 2`. -/
theorem exists_support_le (h : S.load F x ≤ a) : ∃ k,
    (∀ i ∈ Icc 1 k, ∃ l ∈ F, S.lev l = i ∧ S.I x l ∧ S.I y l) ∧
      S.support F x y ≤ θ 1 - ε (k + 1) / 2 := by
  classical
  obtain ⟨k, h₁, h₂⟩ := exists_card_level_ne_one {l ∈ F | S.I x l ∧ S.I y l} S.lev
  refine ⟨k, fun i hi => ?_, ?_⟩
  · obtain ⟨l, hl⟩ := card_pos.1 ((h₁ i hi).symm ▸ one_pos)
    rw [mem_filter, mem_filter] at hl
    exact ⟨l, hl.1.1, hl.2, hl.1.2⟩
  · rw [support_eq]
    refine sum_ε_le_of_sum_c_lt (fun l hl => S.I_right (mem_filter.1 hl).2.1) h₁ h₂ ?_
    rw [← load_filter_eq]
    linarith [c_pos (k + 1), load_mono (S := S) (filter_subset (fun l => S.I y l) F) x]

/-- If the load of `x` is at most `a`, then every finite support is smaller than the price of an
edge. -/
theorem support_lt (h : S.load F x ≤ a) : S.support F x y < θ 1 := by
  obtain ⟨k, -, hk⟩ := exists_support_le (y := y) h
  linarith [ε_pos (k + 1)]

/-- If the load of `x` is at most `a` and no line of level `i` passes through `x` and `y`, then the
support is smaller than the price of an edge by a definite amount. -/
theorem support_le_of_missing (h : S.load F x ≤ a) {i : ℕ} (hi : i ≠ 0)
    (hF : ∀ l ∈ F, S.lev l = i → S.I x l → ¬ S.I y l) : S.support F x y ≤ θ 1 - ε i / 2 := by
  obtain ⟨k, hk, hk'⟩ := exists_support_le (y := y) h
  have hki : k + 1 ≤ i := by
    by_contra hlt
    obtain ⟨l, hl, hi, hx, hy⟩ := hk i (mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hi, by omega⟩)
    exact hF l hl hi hx hy
  linarith [ε_anti hki]

open scoped Classical in
/-- If the support is larger than the price of an edge, then the common lines of `x` and `y` give
both points a load that is larger than `a` by a definite amount. -/
theorem le_load_of_lt_support {m : ℕ} (hm : ∀ l ∈ F, S.lev l ≤ m) (h : θ 1 < S.support F x y) :
    a + c m / 2 ≤ S.load (F.filter fun l => S.I y l) x := by
  rw [load_filter_eq]
  rw [support_eq] at h
  set G := F.filter fun l => S.I x l ∧ S.I y l with hG
  have hv : ∀ l ∈ G, S.lev l ≠ 0 := fun l hl => S.I_right (mem_filter.1 hl).2.1
  obtain ⟨k, h₁, h₂⟩ := exists_card_level_ne_one G S.lev
  by_contra! hlt
  have hkey : ¬ ∑ l ∈ G, c (S.lev l) < a + c (k + 1) / 2 := fun h' => by
    linarith [ε_pos (k + 1), sum_ε_le_of_sum_c_lt hv h₁ h₂ h']
  rcases Nat.lt_or_ge m (k + 1) with hk | hk
  · -- exactly one line of each of the levels `1, …, k`, and no other line
    refine hkey ?_
    rw [sum_comp_eq_sum_Icc (fun l hl => mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (hv l hl), ?_⟩) h₁ c]
    · linarith [sum_c_lt k, c_pos (k + 1)]
    · exact (hm l (mem_filter.1 hl).1).trans (Nat.lt_succ_iff.1 hk)
  · exact hkey (hlt.trans_le (by linarith [c_anti hk]))

/-! ### The bound for discounts that exceed the price -/

open scoped Classical in
/-- The contribution of the lines of level `m` to the discounts that exceed the price of an edge, if
the level of all lines in `F` is at most `m`. -/
theorem sum_level_le {V : Set Ω} (hV : S.Sparse 4 V) {A : Finset Ω} (hF : (F : Set Ω) ⊆ V)
    (hA : (A : Set Ω) ⊆ V) {m : ℕ} (hm : m ≠ 0) (hFm : ∀ l ∈ F, S.lev l ≤ m)
    (h : ∀ y ∈ A, θ 1 < S.support F x y) :
    ∑ y ∈ A, ε m * #{l ∈ F | S.lev l = m ∧ S.I x l ∧ S.I y l} ≤
      η m * max (S.load F x - a) 0 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simpa using mul_nonneg (η_nonneg m) (le_max_right _ _)
  have hc := c_pos m
  have hc1 := c_le_one hm
  have ha := a_lt_one
  have hε := ε_pos m
  -- a load that is larger than `a` by a definite amount
  have key (s : ℝ) (hs : a + c m / 2 ≤ s) : c m * s ≤ 3 * (s - a) := by nlinarith
  set G := F.filter fun l => S.I x l with hG
  have hGx : S.load G x = S.load F x := by
    rw [load, load, hG, sum_filter]
    refine sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · rfl
    · exact (inc_eq_zero hl).symm
  have hx : a + c m / 2 ≤ S.load F x :=
    (le_load_of_lt_support hFm (h y₀ hy₀)).trans (load_mono (filter_subset _ _) x)
  -- the lines of level `m` through `x` and `y`
  have hy : ∀ y ∈ A, c m ^ 2 * #{l ∈ F | S.lev l = m ∧ S.I x l ∧ S.I y l} ≤
      3 * max (S.load G y - a) 0 := by
    intro y hyA
    have h₁ : a + c m / 2 ≤ S.load G y := by
      refine le_load_of_lt_support hFm ?_
      rw [support_comm]
      exact h y hyA
    have h₂ : c m * #{l ∈ F | S.lev l = m ∧ S.I x l ∧ S.I y l} ≤ S.load G y := by
      calc c m * #{l ∈ F | S.lev l = m ∧ S.I x l ∧ S.I y l}
          = ∑ l ∈ F with S.lev l = m ∧ S.I x l ∧ S.I y l, S.inc y l := by
            rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
            refine sum_congr rfl fun l hl => ?_
            rw [mem_filter] at hl
            rw [inc_eq hl.2.2.2, hl.2.1]
        _ ≤ S.load G y := by
            refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => S.inc_nonneg y l
            rw [mem_filter] at hl
            exact mem_filter.2 ⟨hl.1, hl.2.2.1⟩
    calc c m ^ 2 * #{l ∈ F | S.lev l = m ∧ S.I x l ∧ S.I y l}
        = c m * (c m * #{l ∈ F | S.lev l = m ∧ S.I x l ∧ S.I y l}) := by ring
      _ ≤ c m * S.load G y := mul_le_mul_of_nonneg_left h₂ hc.le
      _ ≤ 3 * (S.load G y - a) := key _ h₁
      _ ≤ 3 * max (S.load G y - a) 0 := by linarith [le_max_left (S.load G y - a) 0]
  -- the capacities of the lines through `x`
  have hcap : ∑ l ∈ G, S.cap l ≤ N m * S.load F x := by
    rw [← hGx, load, mul_sum]
    refine sum_le_sum fun l hl => ?_
    rw [mem_filter] at hl
    rw [cap, ite_eq_right (S.I_right hl.2), inc_eq hl.2]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast N_mono (hFm l hl.1)) (c_pos _).le
  have hsp := hV G A ((coe_subset.2 (filter_subset _ _)).trans hF) hA
  have hsum : c m ^ 2 * ∑ y ∈ A, (#{l ∈ F | S.lev l = m ∧ S.I x l ∧ S.I y l} : ℝ) ≤
      12 * (N m * S.load F x) := by
    rw [mul_sum]
    refine (sum_le_sum hy).trans ?_
    rw [← mul_sum]
    linarith
  have hsum' : c m ^ 3 * ∑ y ∈ A, (#{l ∈ F | S.lev l = m ∧ S.I x l ∧ S.I y l} : ℝ) ≤
      36 * N m * (S.load F x - a) := by
    have hN : (0 : ℝ) ≤ N m := Nat.cast_nonneg _
    have h₁ := mul_le_mul_of_nonneg_left hsum hc.le
    have h₂ := mul_le_mul_of_nonneg_left (key _ hx) hN
    calc _ = c m * (c m ^ 2 * ∑ y ∈ A, (#{l ∈ F | S.lev l = m ∧ S.I x l ∧ S.I y l} : ℝ)) := by
          ring
      _ ≤ _ := h₁
      _ = 12 * (N m * (c m * S.load F x)) := by ring
      _ ≤ 12 * (N m * (3 * (S.load F x - a))) := by linarith
      _ = _ := by ring
  rw [← mul_sum, max_eq_left (by linarith), η, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc 3)]
  calc _ = ε m * (c m ^ 3 * ∑ y ∈ A, (#{l ∈ F | S.lev l = m ∧ S.I x l ∧ S.I y l} : ℝ)) := by ring
    _ ≤ ε m * (36 * N m * (S.load F x - a)) := mul_le_mul_of_nonneg_left hsum' hε.le
    _ = _ := by ring

open scoped Classical in
/-- The excess of a support over the price of an edge is made up level by level. -/
theorem excess_le_sum (F : Finset Ω) (x y : Ω) (M : ℕ) :
    max (S.support {l ∈ F | S.lev l ≤ M} x y - θ 1) 0 ≤ ∑ m ∈ Icc 1 M,
      if θ 1 < S.support {l ∈ F | S.lev l ≤ m} x y then
        ε m * #{l ∈ {l ∈ F | S.lev l ≤ m} | S.lev l = m ∧ S.I x l ∧ S.I y l} else 0 := by
  induction M with
  | zero =>
    have h : S.support {l ∈ F | S.lev l ≤ 0} x y = 0 :=
      sum_eq_zero fun l hl => disc_of_lev (Nat.le_zero.1 (mem_filter.1 hl).2) x y
    rw [h, max_eq_right (by linarith [θ_pos 1])]
    simp
  | succ M ih =>
    rw [sum_Icc_succ_top (Nat.le_add_left 1 M)]
    split_ifs with h
    · have e : S.support {l ∈ F | S.lev l ≤ M + 1} x y = S.support {l ∈ F | S.lev l ≤ M} x y +
          ε (M + 1) * #{l ∈ {l ∈ F | S.lev l ≤ M + 1} | S.lev l = M + 1 ∧ S.I x l ∧ S.I y l} := by
        rw [support, support, ← sum_filter_add_sum_filter_not {l ∈ F | S.lev l ≤ M + 1}
          (fun l => S.lev l ≤ M), filter_filter, filter_congr (fun l _ => show S.lev l ≤ M + 1 ∧
          S.lev l ≤ M ↔ S.lev l ≤ M by omega), mul_comm, ← nsmul_eq_mul, ← sum_const, filter_filter,
          filter_filter]
        congr 1
        rw [sum_filter, sum_filter]
        refine sum_congr rfl fun l _ => ?_
        by_cases hl : S.lev l = M + 1
        · simp [disc, hl]
        · rw [ite_eq_right (by omega), ite_eq_right (by tauto)]
      rw [max_eq_left (by linarith), e]
      linarith [le_max_left (S.support {l ∈ F | S.lev l ≤ M} x y - θ 1) 0]
    · rw [max_eq_right (by linarith), add_zero]
      exact (le_max_right _ _).trans ih

/-- **The bound for discounts that exceed the price.** In a sparse set `V`, the supports of the
pairs that contain the point `x` exceed the price of an edge only by a small part of the numbers by
which the loads of `x` exceed `a`. -/
theorem sum_excess_le {V : Set Ω} (hV : S.Sparse 4 V) {A : Finset Ω} (hF : (F : Set Ω) ⊆ V)
    (hA : (A : Set Ω) ⊆ V) {M : ℕ} (hM : ∀ l ∈ F, S.lev l ≤ M) (x : Ω) :
    ∑ y ∈ A, max (S.support F x y - θ 1) 0 ≤
      ∑ m ∈ Icc 1 M, η m * max (S.load (F.filter fun l => S.lev l ≤ m) x - a) 0 := by
  classical
  have e : {l ∈ F | S.lev l ≤ M} = F := filter_true_of_mem hM
  calc ∑ y ∈ A, max (S.support F x y - θ 1) 0 ≤ ∑ y ∈ A, ∑ m ∈ Icc 1 M,
        if θ 1 < S.support {l ∈ F | S.lev l ≤ m} x y then
          ε m * #{l ∈ {l ∈ F | S.lev l ≤ m} | S.lev l = m ∧ S.I x l ∧ S.I y l} else 0 := by
        refine sum_le_sum fun y _ => ?_
        have := S.excess_le_sum F x y M
        rwa [e] at this
    _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun m hm => ?_
        rw [← sum_filter]
        exact sum_level_le hV ((coe_subset.2 (filter_subset _ _)).trans hF)
          ((coe_subset.2 (filter_subset _ _)).trans hA) (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hm).1)
          (fun l hl => (mem_filter.1 hl).2) fun y hy => (mem_filter.1 hy).2

end Str

end P0111
