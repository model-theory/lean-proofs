module

public import Formalized.P0111.Model

/-!
# P0111: new points on given lines

Let `H` be a finite strong subset of a rich structure. This file adds points `v 0, …, v (n - 1)` to
`H`. The lines in `H` through `v k` and the neighbours of `v k` in `H` are given, and `v k` is
adjacent to `v (k + 1)`. This is possible if the points can pay for the edges
(`P0111.Rich.exists_path_points`).

* `P0111.PathData`: the data, and the conditions. All points lie on the lines of a set `D`. An edge
  costs what the lines in `D` leave of the price `θ 1`. The condition `path` says that every
  interval of the path can pay for its edges.
* `P0111.PathData.str`: the new structure on `Ω ⊕ ℕ`.
* `P0111.PathData.δ_le`: the estimate for the predimension.
-/

@[expose] public section

namespace P0111

open Finset

/-! ### Two more estimates for the numbers -/

/-- The summands in the definition of `f` for the levels up to `n` add up to `n / 2`. -/
theorem sum_f_terms (n : ℕ) : ∑ j ∈ Ico 1 (expo (n + 1)).1,
    (if lvl j = 0 then (0 : ℝ) else θ (lvl j) / 8) = n / 2 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_div]
    exact sum_eq_zero fun j hj => ite_eq_left (lvl_eq (Nat.zero_le j) (mem_Ico.1 hj).2)
  | succ n ih =>
    have h₁ : ∑ j ∈ Ico (expo (n + 1)).1 (expo (n + 2)).1,
        (if lvl j = 0 then (0 : ℝ) else θ (lvl j) / 8) = 1 / 2 := by
      rw [sum_congr rfl (g := fun _ => θ (n + 1) / 8) fun j hj => ?_, sum_const, Nat.card_Ico,
        expo_succ_fst (n + 1), Nat.add_sub_cancel_left, nsmul_eq_mul, θ, pow_add]
      · have h₂ : (2 : ℝ) ^ (expo (n + 1)).2 * (1 / 2) ^ (expo (n + 1)).2 = 1 := by
          rw [← mul_pow]
          norm_num
        push_cast
        linarith
      · rw [lvl_eq (mem_Ico.1 hj).1 (mem_Ico.1 hj).2, ite_eq_right (Nat.succ_ne_zero n)]
    have h₂ : 1 ≤ (expo (n + 1)).1 := by
      have := four_mul_le_expo_fst (n + 1)
      omega
    have h₃ : (expo (n + 1)).1 ≤ (expo (n + 2)).1 := expo_fst_mono (Nat.le_succ (n + 1))
    rw [← sum_Ico_consecutive _ h₂ h₃, h₁, ih]
    push_cast
    ring

/-- An upper bound for the function `f`. -/
theorem f_le_half {h t : ℕ} (ht : t < N (h + 1)) : f t ≤ h / 2 := by
  rcases eq_or_ne t 0 with rfl | h₀
  · rw [f_eq_zero (N_pos 1)]
    positivity
  · rw [← sum_f_terms]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => f_term_nonneg j
    exact mem_Ico.2 ⟨(mem_Icc.1 hj).1, (mem_Icc.1 hj).2.trans_lt (Nat.log_lt_of_lt_pow h₀ ht)⟩

theorem four_mul_le_four_pow (h : ℕ) : 4 * h ≤ 4 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · simp
    · rw [pow_succ]
      omega

theorem two_mul_le_N_mul_c (h : ℕ) : 2 * (h : ℝ) ≤ N h * c (h + 1) := by
  have h₁ : (16 : ℝ) ^ h ≤ N h := by
    have : 16 ^ h ≤ N h := by
      rw [show 16 = 2 ^ 4 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (four_mul_le_expo_fst h)
    exact_mod_cast this
  have h₂ := le_c (h + 1)
  have h₃ : 4 * (h : ℝ) ≤ 4 ^ h := by exact_mod_cast four_mul_le_four_pow h
  have h₄ : (16 : ℝ) ^ h * (2 / 4 ^ (h + 1)) = 4 ^ h / 2 := by
    rw [show (16 : ℝ) = 4 * 4 by norm_num, mul_pow, pow_succ]
    have : (4 : ℝ) ^ h ≠ 0 := by positivity
    field_simp
    norm_num
  calc 2 * (h : ℝ) ≤ 4 ^ h / 2 := by linarith
    _ = 16 ^ h * (2 / 4 ^ (h + 1)) := h₄.symm
    _ ≤ N h * c (h + 1) := mul_le_mul h₁ h₂ (by positivity) (Nat.cast_nonneg _)

/-- Lines of different levels do not give the full discount. -/
theorem sum_ε_lt {ι : Type*} {F : Finset ι} {v : ι → ℕ} (h : Set.InjOn v F)
    (h0 : ∀ l ∈ F, v l ≠ 0) : ∑ l ∈ F, ε (v l) < θ 1 := by
  obtain ⟨M, hM⟩ := (F.image v).exists_nat_subset_range
  have h₁ : ∑ l ∈ F, ε (v l) ≤ ∑ i ∈ Icc 1 M, ε i := by
    rw [← sum_image (f := ε) h]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => (ε_pos i).le
    have h₂ := mem_range.1 (hM hi)
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hi
    exact mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (h0 l hl), h₂.le⟩
  rw [sum_ε] at h₁
  linarith [θ_pos (M + 1)]

/-- Lines of different levels up to `h` leave at least `c (h + 1)` of the weight of a point. -/
theorem sum_c_le_sub {ι : Type*} {F : Finset ι} {v : ι → ℕ} (h : Set.InjOn v F)
    (h0 : ∀ l ∈ F, v l ≠ 0) {m : ℕ} (hm : ∀ l ∈ F, v l ≤ m) :
    ∑ l ∈ F, c (v l) ≤ a - c (m + 1) := by
  have h₁ : ∑ l ∈ F, c (v l) ≤ ∑ i ∈ Icc 1 m, c i := by
    rw [← sum_image (f := c) h]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => (c_pos i).le
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hi
    exact mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (h0 l hl), hm l hl⟩
  have h₂ := sum_c_lt (m + 1)
  rw [sum_Icc_succ_top (by omega)] at h₂
  linarith

/-- **Intervals.** Let `s k` be numbers such that every interval of length `j - i + 1` satisfies
`(j - i) + s i + ⋯ + s j < (j - i + 1) * r`. Then for every nonempty finite set `K` of indices, the
sum of the numbers `s k` with `k ∈ K` and of the number of pairs `k, k + 1` in `K` is smaller than
`r` times the number of elements of `K`. -/
theorem sum_lt_of_intervals {s : ℕ → ℝ} {q w : ℝ} {n : ℕ}
    (h : ∀ i j, i ≤ j → j < n → ((j - i : ℕ) + ∑ k ∈ Icc i j, s k) * q < ((j - i : ℕ) + 1) * w)
    {K : Finset ℕ} (hK : ∀ k ∈ K, k < n) (hne : K.Nonempty) :
    0 < ∑ k ∈ K, (w - (s k + #{j ∈ K | j + 1 = k}) * q) := by
  -- the sum over the elements of `K` that are smaller than `m`
  let g : ℕ → ℝ := fun m => ∑ k ∈ K with k < m, (w - (s k + #{j ∈ K | j + 1 = k}) * q)
  have hg (m : ℕ) : g (m + 1) =
      g m + if m ∈ K then w - (s m + #{j ∈ K | j + 1 = m}) * q else 0 := by
    have h₁ : K.filter (· < m + 1) =
        if m ∈ K then insert m (K.filter (· < m)) else K.filter (· < m) := by
      split_ifs with hm <;> ext k <;> simp only [mem_filter, mem_insert, Nat.lt_succ_iff_lt_or_eq]
      · exact ⟨fun hk => hk.2.symm.imp id fun h => ⟨hk.1, h⟩,
          fun hk => hk.elim (fun e => ⟨e ▸ hm, .inr e⟩) fun h => ⟨h.1, .inl h.2⟩⟩
      · exact ⟨fun hk => ⟨hk.1, hk.2.resolve_right fun e => hm (e ▸ hk.1)⟩,
          fun hk => ⟨hk.1, .inl hk.2⟩⟩
    simp only [g]
    rw [h₁]
    split_ifs with hm
    · rw [sum_insert (by simp), add_comm]
    · rw [add_zero]
  have key (m : ℕ) : 0 ≤ g m ∧ ((∃ k ∈ K, k < m) → 0 < g m) ∧ ∀ m', m = m' + 1 → m' ∈ K →
      ∃ i ≤ m', ((m' - i : ℕ) + 1) * w - ((m' - i : ℕ) + ∑ k ∈ Icc i m', s k) * q ≤ g m := by
    induction m with
    | zero => exact ⟨by simp [g], fun ⟨k, _, hk⟩ => by omega, fun _ h => by omega⟩
    | succ m ih =>
      obtain ⟨h₁, h₂, h₃⟩ := ih
      by_cases hm : m ∈ K
      · have h₄ : ∃ i ≤ m, ((m - i : ℕ) + 1) * w - ((m - i : ℕ) + ∑ k ∈ Icc i m, s k) * q ≤
            g (m + 1) := by
          rw [hg, ite_eq_left hm]
          by_cases hm' : ∃ m' ∈ K, m' + 1 = m
          · obtain ⟨m', hm', rfl⟩ := hm'
            obtain ⟨i, hi, h₄⟩ := h₃ m' rfl hm'
            refine ⟨i, by omega, ?_⟩
            have e₁ : #{j ∈ K | j + 1 = m' + 1} = 1 := by
              rw [card_eq_one]
              refine ⟨m', ext fun j => ?_⟩
              simp only [mem_filter, mem_singleton]
              exact ⟨fun h => by omega, fun h => ⟨h ▸ hm', by omega⟩⟩
            rw [e₁, sum_Icc_succ_top (by omega), show m' + 1 - i = (m' - i) + 1 by omega]
            push_cast
            linarith
          · refine ⟨m, le_rfl, ?_⟩
            have e₁ : #{j ∈ K | j + 1 = m} = 0 := by
              rw [card_eq_zero, filter_eq_empty_iff]
              exact fun j hj e => hm' ⟨j, hj, e⟩
            rw [e₁]
            simp only [Nat.sub_self, Nat.cast_zero, zero_add, one_mul, Icc_self, sum_singleton,
              add_zero]
            linarith
        obtain ⟨i, hi, h₅⟩ := h₄
        have h₆ := (sub_pos.2 (h i m hi (hK m hm))).trans_le h₅
        refine ⟨h₆.le, fun _ => h₆, fun m' e _ => ?_⟩
        obtain rfl : m = m' := by omega
        exact ⟨i, hi, h₅⟩
      · rw [hg, ite_eq_right hm, add_zero]
        refine ⟨h₁, fun ⟨k, hk, hk'⟩ => h₂ ⟨k, hk, ?_⟩, fun m' e hm' => ?_⟩
        · exact (Nat.lt_succ_iff_lt_or_eq.1 hk').resolve_right fun e => hm (e ▸ hk)
        · obtain rfl : m = m' := by omega
          exact absurd hm' hm
  have e : g n = ∑ k ∈ K, (w - (s k + #{j ∈ K | j + 1 = k}) * q) :=
    sum_congr (filter_true_of_mem hK) fun _ _ => rfl
  rw [← e]
  obtain ⟨k, hk⟩ := hne
  exact (key n).2.1 ⟨k, hk, hK k hk⟩

/-! ### The new structure -/

/-- **Data for new points** over the finite set `H`. There are `n` new points. The lines in `H`
through the point `k` form the set `F k`, and its neighbours in `H` form the set `A k`. The sets
`A k` are disjoint. The point `k` is adjacent to the point `k + 1`. All these points lie on the
lines of `D`. So an edge costs at most `θ 1` minus the discounts for `D`. The number `w` is what the
lines in `F k` leave of the weight of a point. -/
structure PathData {Ω : Type*} (S : Str Ω) (H : Finset Ω) where
  /-- The number of the new points. -/
  n : ℕ
  /-- The lines through a new point. -/
  F : ℕ → Finset Ω
  /-- The neighbours of a new point. -/
  A : ℕ → Finset Ω
  /-- The common lines. -/
  D : Finset Ω
  /-- The weight that is left. -/
  w : ℝ
  F_subset : ∀ k, F k ⊆ H
  lev_F : ∀ k, ∀ l ∈ F k, S.lev l ≠ 0
  injOn_F : ∀ k, Set.InjOn S.lev (F k : Set Ω)
  sum_F : ∀ k, ∑ l ∈ F k, c (S.lev l) = a - w
  A_subset : ∀ k, A k ⊆ H
  lev_A : ∀ k, ∀ y ∈ A k, S.lev y = 0
  D_subset : ∀ k, D ⊆ F k
  I_D : ∀ k, ∀ y ∈ A k, ∀ l ∈ D, S.I y l
  disjoint : ∀ k k', k ≠ k' → Disjoint (A k) (A k')
  small : 4 * (θ 1 - ∑ l ∈ D, ε (S.lev l)) ≤ w
  path : ∀ i j, i ≤ j → j < n → ((j - i : ℕ) + ∑ k ∈ Icc i j, (#(A k) : ℝ)) *
    (θ 1 - ∑ l ∈ D, ε (S.lev l)) < ((j - i : ℕ) + 1) * w

namespace PathData

open Str

variable {Ω : Type*} {S : Str Ω} {H : Finset Ω} (P : PathData S H)

/-- The structure on `H` and the new points. The new points are the elements `inr k`. -/
def str : Str (Ω ⊕ ℕ) where
  lev := Sum.elim S.lev fun _ => 0
  I := fun x l => match x, l with
    | .inl x, .inl l => S.I x l
    | .inr k, .inl l => l ∈ P.F k
    | _, .inr _ => False
  R := fun x y => match x, y with
    | .inl x, .inl y => S.R x y
    | .inr k, .inl y => y ∈ P.A k
    | .inl x, .inr k => x ∈ P.A k
    | .inr j, .inr k => k + 1 = j ∨ j + 1 = k
  I_left := by
    rintro (x | k) (l | j) h
    exacts [S.I_left h, h.elim, rfl, h.elim]
  I_right := by
    rintro (x | k) (l | j) h
    exacts [S.I_right h, h.elim, P.lev_F k l h, h.elim]
  R_left := by
    rintro (x | k) (y | j) h
    exacts [S.R_left h, P.lev_A j x h, rfl, rfl]
  R_symm := by
    rintro (x | k) (y | j) h
    exacts [S.R_symm h, h, h, h.symm]
  R_irrefl := by
    rintro (x | k) h
    · exact S.R_irrefl x h
    · rcases h with h | h <;> omega

/-- The price of an edge in the presence of the lines in `X`, apart from further discounts. -/
noncomputable def q [DecidableEq Ω] (X : Finset Ω) : ℝ := θ 1 - ∑ l ∈ P.D with l ∈ X, ε (S.lev l)

/-- The price of an edge in the presence of all lines. -/
noncomputable def p : ℝ := θ 1 - ∑ l ∈ P.D, ε (S.lev l)

variable {P}

theorem isoOn_inl (U : Set Ω) : IsoOn S P.str Sum.inl U :=
  ⟨Sum.inl_injective.injOn, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

theorem p_pos : 0 < P.p := sub_pos.2
  (sum_ε_lt ((P.injOn_F 0).mono (coe_subset.2 (P.D_subset 0))) fun l hl =>
    P.lev_F 0 l (P.D_subset 0 hl))

section

variable [DecidableEq Ω]

theorem p_le_q (X : Finset Ω) : P.p ≤ P.q X := sub_le_sub_left
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (ε_pos _).le) _

theorem q_eq (X : Finset Ω) : P.q X = P.p + ∑ l ∈ P.D with l ∉ X, ε (S.lev l) := by
  rw [q, p, ← sum_filter_add_sum_filter_not P.D (· ∈ X)]
  ring

/-- The load of a new point. -/
theorem load_inr (X : Finset Ω) (K : Finset ℕ) (k : ℕ) :
    P.str.load (X.disjSum K) (.inr k) = ∑ l ∈ P.F k with l ∈ X, c (S.lev l) := by
  classical
  have h₁ : ∑ j ∈ K, P.str.inc (.inr k) (.inr j) = 0 := sum_eq_zero fun j _ => ite_eq_right id
  have h₂ : ∀ l ∈ X, P.str.inc (.inr k) (.inl l) = if l ∈ P.F k then c (S.lev l) else 0 :=
    fun l _ => if_congr Iff.rfl rfl rfl
  rw [load, sum_disjSum, h₁, add_zero, sum_congr rfl h₂, ← sum_filter]
  exact sum_congr (ext fun l => by simp [and_comm]) fun _ _ => rfl

/-- The price of an edge at a new point. -/
theorem price_inr_le (X : Finset Ω) (K : Finset ℕ) (k : ℕ) {y : Ω ⊕ ℕ}
    (hy : P.str.R (.inr k) y) : P.str.price (X.disjSum K) (.inr k) y ≤ P.q X := by
  rw [price, ite_eq_left hy, q]
  refine sub_le_sub_left ?_ _
  rw [support, sum_disjSum]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => P.str.disc_nonneg _ _ _)
  calc ∑ l ∈ P.D with l ∈ X, ε (S.lev l)
      = ∑ l ∈ P.D with l ∈ X, P.str.disc (.inr k) y (.inl l) := sum_congr rfl fun l hl => by
        have hl := (mem_filter.1 hl).1
        refine (ite_eq_left ⟨P.D_subset k hl, ?_⟩).symm
        rcases y with y | j
        exacts [P.I_D k y hy l hl, P.D_subset j hl]
    _ ≤ ∑ l ∈ X, P.str.disc (.inr k) y (.inl l) :=
        sum_le_sum_of_subset_of_nonneg (fun l hl => (mem_filter.1 hl).2) fun _ _ _ =>
          P.str.disc_nonneg _ _ _

variable (P) in
/-- The number of the edges between the point `k`, the set `X` and the points `j ∈ K` with
`j + 1 = k`. -/
def deg (X : Finset Ω) (K : Finset ℕ) (k : ℕ) : ℕ := #(P.A k ∩ X) + #{j ∈ K | j + 1 = k}

/-- **The estimate.** New points increase the predimension at least by their weight that is left,
minus the prices of the edges. -/
theorem δ_le (X : Finset Ω) (K : Finset ℕ) :
    S.δ X + ∑ k ∈ K, (a - ∑ l ∈ P.F k with l ∈ X, c (S.lev l) - P.deg X K k * P.q X) ≤
      P.str.δ (X.disjSum K) := by
  classical
  induction K using Finset.induction_on_max with
  | empty =>
    have := (P.isoOn_inl Set.univ).δ_image (X := X) (Set.subset_univ _)
    rw [sum_empty, add_zero, ← this]
    refine le_of_eq (congrArg P.str.δ (ext fun z => ?_))
    rcases z with z | k <;> simp
  | insert m K hm ih =>
    have hmK : m ∉ K := fun h => lt_irrefl m (hm m h)
    have e₁ : X.disjSum (insert m K) = insert (.inr m) (X.disjSum K) := by
      ext z
      rcases z with z | k <;> simp
    have h₁ : (Sum.inr m : Ω ⊕ ℕ) ∉ X.disjSum K := by simpa using hmK
    rw [sum_insert hmK, e₁, δ_insert_point h₁ rfl, load_inr]
    -- the numbers of edges
    have e₂ : P.deg X (insert m K) m = P.deg X K m := by
      refine congrArg (_ + ·) (congrArg card (ext fun j => ?_))
      simp only [mem_filter, mem_insert]
      exact ⟨fun h => ⟨h.1.resolve_left (by omega), h.2⟩, fun h => ⟨.inr h.1, h.2⟩⟩
    have e₃ : ∀ k ∈ K, P.deg X (insert m K) k = P.deg X K k := fun k hk => by
      refine congrArg (_ + ·) (congrArg card (ext fun j => ?_))
      have := hm k hk
      simp only [mem_filter, mem_insert]
      exact ⟨fun h => ⟨h.1.resolve_left (by omega), h.2⟩, fun h => ⟨.inr h.1, h.2⟩⟩
    have h₂ : ∑ y ∈ X.disjSum K, P.str.price (X.disjSum K) (.inr m) y ≤ P.deg X K m * P.q X := by
      have h₃ : ∀ y ∈ X.disjSum K, P.str.price (X.disjSum K) (.inr m) y ≤
          if P.str.R (.inr m) y then P.q X else 0 := fun y _ => by
        split_ifs with h
        exacts [price_inr_le X K m h, (ite_eq_right h).le]
      refine (sum_le_sum h₃).trans_eq ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 2
      have e₄ : (X.disjSum K).filter (P.str.R (.inr m)) =
          (P.A m ∩ X).disjSum {j ∈ K | j + 1 = m} := by
        ext y
        rcases y with y | j
        · simp only [mem_filter, inl_mem_disjSum, mem_inter]
          exact and_comm
        · simp only [mem_filter, inr_mem_disjSum]
          refine and_congr_right fun hj => ⟨fun h => h.resolve_right fun e => ?_, .inl⟩
          have := hm j hj
          omega
      rw [e₄, card_disjSum, deg]
    have e₄ : ∑ k ∈ K, (a - ∑ l ∈ P.F k with l ∈ X, c (S.lev l) - P.deg X (insert m K) k * P.q X) =
        ∑ k ∈ K, (a - ∑ l ∈ P.F k with l ∈ X, c (S.lev l) - P.deg X K k * P.q X) :=
      sum_congr rfl fun k hk => by rw [e₃ k hk]
    rw [e₂, e₄]
    linarith

/-- What is left of the weight of a new point. -/
theorem sub_load_eq (X : Finset Ω) (k : ℕ) :
    a - ∑ l ∈ P.F k with l ∈ X, c (S.lev l) = P.w + ∑ l ∈ P.F k with l ∉ X, c (S.lev l) := by
  have := sum_filter_add_sum_filter_not (P.F k) (· ∈ X) fun l => c (S.lev l)
  rw [P.sum_F] at this
  linarith

section Closed

variable {X : Finset Ω} {K : Finset ℕ}
  (hX : P.str.ClosedIn (H.disjSum (range P.n) : Finset (Ω ⊕ ℕ)) (X.disjSum K : Finset (Ω ⊕ ℕ)))

include hX

/-- If a common line does not belong to a closed set, then it gives no large discount. -/
theorem deg_mul_ε_le (k : ℕ) {l : Ω} (hl : l ∈ P.D) (hlX : l ∉ X) :
    P.deg X K k * ε (S.lev l) ≤ c (S.lev l) := by
  classical
  have hlH : (Sum.inl l : Ω ⊕ ℕ) ∈ H.disjSum (range P.n) :=
    inl_mem_disjSum.2 (P.F_subset 0 (P.D_subset 0 hl))
  have h₁ := (closedIn_coe_iff.1 hX).2.1 _ (mem_coe.2 hlH) (by simpa using hlX)
  have h₂ : P.deg X K k ≤ #(P.str.ptsOn (X.disjSum K) (.inl l)) := by
    rw [deg, ← card_disjSum]
    refine card_le_card fun y hy => mem_ptsOn.2 ?_
    rcases y with y | j
    · obtain ⟨h₂, h₃⟩ := mem_inter.1 (inl_mem_disjSum.1 hy)
      exact ⟨inl_mem_disjSum.2 h₃, P.I_D k y h₂ l hl⟩
    · exact ⟨inr_mem_disjSum.2 (mem_filter.1 (inr_mem_disjSum.1 hy)).1, P.D_subset j hl⟩
  have h₃ : (P.deg X K k : ℝ) ≤ N (S.lev l) := by exact_mod_cast h₂.trans h₁.le
  have h₄ := sq_N_mul_ε_le (P.lev_F 0 l (P.D_subset 0 hl))
  have h₅ : (1 : ℝ) ≤ N (S.lev l) := by exact_mod_cast N_pos _
  have h₆ := ε_pos (S.lev l)
  nlinarith [mul_le_mul_of_nonneg_right h₃ h₆.le, mul_pos (one_pos.trans_le h₅) h₆]

theorem gain_ge (k : ℕ) : P.w - P.deg X K k * P.p ≤
    a - ∑ l ∈ P.F k with l ∈ X, c (S.lev l) - P.deg X K k * P.q X := by
  rw [sub_load_eq, q_eq, mul_add, mul_sum]
  have h₁ : ∑ l ∈ P.D with l ∉ X, P.deg X K k * ε (S.lev l) ≤
      ∑ l ∈ P.F k with l ∉ X, c (S.lev l) :=
    (sum_le_sum fun l hl => deg_mul_ε_le hX k (mem_filter.1 hl).1 (mem_filter.1 hl).2).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (P.D_subset k))
        fun _ _ _ => (c_pos _).le)
  linarith

/-- New points increase the predimension. -/
theorem δ_lt (hne : K.Nonempty) : S.δ X < P.str.δ (X.disjSum K) := by
  have hK : ∀ k ∈ K, k < P.n := fun k hk => by
    have := hX.subset (mem_coe.2 (inr_mem_disjSum (s := X).2 hk))
    exact mem_range.1 (inr_mem_disjSum.1 (mem_coe.1 this))
  have h₁ := sum_lt_of_intervals P.path hK hne
  have h₂ : ∑ k ∈ K, (P.w - (#(P.A k) + #{j ∈ K | j + 1 = k}) * P.p) ≤
      ∑ k ∈ K, (a - ∑ l ∈ P.F k with l ∈ X, c (S.lev l) - P.deg X K k * P.q X) := by
    refine sum_le_sum fun k _ => le_trans ?_ (gain_ge hX k)
    have h₃ : (P.deg X K k : ℝ) ≤ #(P.A k) + #{j ∈ K | j + 1 = k} := by
      rw [deg, Nat.cast_add]
      gcongr
      exact inter_subset_left
    linarith [mul_le_mul_of_nonneg_right h₃ P.p_pos.le]
  exact (lt_add_of_pos_right _ (h₁.trans_le h₂)).trans_le (P.δ_le X K)

end Closed

omit [DecidableEq Ω] in
theorem w_pos : 0 < P.w := (mul_pos four_pos P.p_pos).trans_le P.small

/-- The load of a new point is smaller than `a`. -/
theorem load_inr_le (X : Finset Ω) (K : Finset ℕ) (k : ℕ) :
    P.str.load (X.disjSum K) (.inr k) ≤ a - P.w := by
  rw [load_inr, ← P.sum_F k]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (c_pos _).le

omit [DecidableEq Ω] in
/-- The load of an old point. -/
theorem load_inl (X : Finset Ω) (K : Finset ℕ) (x : Ω) :
    P.str.load (X.disjSum K) (.inl x) = S.load X x := by
  have h : ∑ j ∈ K, P.str.inc (.inl x) (.inr j) = 0 := sum_eq_zero fun j _ => ite_eq_right id
  rw [load, sum_disjSum, h, add_zero]
  rfl

omit [DecidableEq Ω] in
theorem disjSum_eq (Y : Finset (Ω ⊕ ℕ)) : Y.toLeft.disjSum Y.toRight = Y := toLeft_disjSum_toRight

omit [DecidableEq Ω] in
theorem coe_inl : (Sum.inl '' (H : Set Ω) : Set (Ω ⊕ ℕ)) = (H.disjSum ∅ : Finset (Ω ⊕ ℕ)) := by
  ext z
  rcases z with z | k <;> simp

/-- The old set is closed in the new one. -/
theorem closedIn_inl : P.str.ClosedIn (H.disjSum (range P.n) : Finset (Ω ⊕ ℕ)) (Sum.inl '' H) := by
  have hnot : ∀ z ∈ (H.disjSum (range P.n) : Finset (Ω ⊕ ℕ)), z ∉ Sum.inl '' (H : Set Ω) →
      ∃ k, z = .inr k := fun z hz hz' => by
    rcases z with z | k
    exacts [absurd ⟨z, by simpa using hz, rfl⟩ hz', ⟨k, rfl⟩]
  refine ⟨?_, fun z hz hz' T _ hTz => ?_, fun z hz hz' F hF => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    simpa using hz
  · obtain ⟨k, rfl⟩ := hnot z hz hz'
    rw [show T = ∅ from eq_empty_of_forall_notMem fun x hx => by
      rcases x with x | j <;> exact hTz _ hx]
    exact N_pos _
  · obtain ⟨k, rfl⟩ := hnot z hz hz'
    rw [← disjSum_eq F]
    linarith [load_inr_le (P := P) F.toLeft F.toRight k, w_pos (P := P)]

/-- The old set is strong in the new one. -/
theorem strongIn_inl : P.str.StrongIn (H.disjSum (range P.n) : Finset (Ω ⊕ ℕ)) (Sum.inl '' H) := by
  refine ⟨closedIn_inl, fun X hX hXH => ?_⟩
  rw [← disjSum_eq X] at hX hXH ⊢
  have hsub : X.toLeft ⊆ H := fun x hx =>
    inl_mem_disjSum.1 (mem_coe.1 (hX.subset (mem_coe.2 (inl_mem_disjSum.2 hx))))
  have e : cut (X.toLeft.disjSum X.toRight) (Sum.inl '' (H : Set Ω)) = X.toLeft.image Sum.inl := by
    ext z
    rcases z with z | k
    · simpa using fun h => hsub (by simpa using h)
    · simp
  rw [e, (P.isoOn_inl Set.univ).δ_image (Set.subset_univ _)]
  refine δ_lt hX (ne_empty_iff_nonempty.1 fun h => hXH ?_)
  rw [h, coe_inl]
  exact coe_subset.2 (disjSum_mono_left ∅ hsub)

/-- The sum of the numbers of edges is at most the number of points. -/
theorem sum_deg_le (X : Finset Ω) (K : Finset ℕ) :
    ∑ k ∈ K, P.deg X K k ≤ #(S.pts X) + #K := by
  simp only [deg]
  rw [sum_add_distrib]
  refine Nat.add_le_add ?_ ?_
  · rw [← card_biUnion fun k _ k' _ hkk' => (P.disjoint k k' hkk').mono inter_subset_left
      inter_subset_left]
    refine card_le_card fun y hy => ?_
    obtain ⟨k, -, hy⟩ := mem_biUnion.1 hy
    exact mem_pts.2 ⟨(mem_inter.1 hy).2, P.lev_A k y (mem_inter.1 hy).1⟩
  · rw [← card_biUnion fun k _ k' _ hkk' => disjoint_left.2 fun j hj hj' =>
      hkk' ((mem_filter.1 hj).2.symm.trans (mem_filter.1 hj').2)]
    refine card_le_card fun j hj => ?_
    obtain ⟨k, -, hj⟩ := mem_biUnion.1 hj
    exact (mem_filter.1 hj).1

/-- If at least half of the points are new, then at least half of their weight is left after paying
for the edges. -/
theorem half_le {X : Finset Ω} {K : Finset ℕ} (h : #(S.pts X) ≤ #K) :
    S.δ X + (∑ k ∈ K, (a - ∑ l ∈ P.F k with l ∈ X, c (S.lev l))) / 2 ≤
      P.str.δ (X.disjSum K) := by
  refine le_trans ?_ (P.δ_le X K)
  have h₁ : ∀ k ∈ K, 4 * P.q X ≤ a - ∑ l ∈ P.F k with l ∈ X, c (S.lev l) := fun k _ => by
    rw [sub_load_eq, q_eq, mul_add, mul_sum]
    have h₂ : ∑ l ∈ P.D with l ∉ X, 4 * ε (S.lev l) ≤ ∑ l ∈ P.F k with l ∉ X, c (S.lev l) := by
      refine (sum_le_sum fun l hl => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (P.D_subset k))
          fun _ _ _ => (c_pos _).le)
      have h₃ := sq_N_mul_ε_le (P.lev_F k l (P.D_subset k (mem_filter.1 hl).1))
      have h₄ : (1 : ℝ) ≤ N (S.lev l) := by exact_mod_cast N_pos _
      have h₅ := ε_pos (S.lev l)
      nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ h₄ (n := 2)) h₅.le]
    have h₃ : 4 * P.p ≤ P.w := P.small
    linarith
  have h₂ : (∑ k ∈ K, P.deg X K k : ℝ) ≤ 2 * #K := by
    have h₃ := P.sum_deg_le X K
    have h₄ : ∑ k ∈ K, P.deg X K k ≤ 2 * #K := by omega
    exact_mod_cast h₄
  have h₃ : 0 ≤ P.q X := P.p_pos.le.trans (P.p_le_q X)
  have h₄ := sum_le_sum h₁
  rw [sum_const, nsmul_eq_mul] at h₄
  have h₅ : ∑ k ∈ K, (a - ∑ l ∈ P.F k with l ∈ X, c (S.lev l) - P.deg X K k * P.q X) =
      ∑ k ∈ K, (a - ∑ l ∈ P.F k with l ∈ X, c (S.lev l)) - (∑ k ∈ K, P.deg X K k : ℝ) * P.q X := by
    rw [sum_sub_distrib, sum_mul]
  rw [h₅]
  linarith [mul_le_mul_of_nonneg_right h₂ h₃]

omit [DecidableEq Ω] in
theorem card_pts (X : Finset (Ω ⊕ ℕ)) :
    #(P.str.pts X) = #(S.pts X.toLeft) + #X.toRight := by
  rw [← card_disjSum]
  refine congrArg card (ext fun z => ?_)
  rcases z with z | k
  · simp only [mem_pts, inl_mem_disjSum, mem_toLeft]
    exact Iff.rfl
  · simp only [mem_pts, inr_mem_disjSum, mem_toRight]
    exact and_iff_left rfl

/-- The new set is good. -/
theorem good (hH : S.Good (H : Set Ω)) :
    P.str.Good (H.disjSum (range P.n) : Finset (Ω ⊕ ℕ)) := by
  classical
  have hleft : ∀ {Y : Finset (Ω ⊕ ℕ)}, (Y : Set (Ω ⊕ ℕ)) ⊆ (H.disjSum (range P.n) : Finset _) →
      (Y.toLeft : Set Ω) ⊆ H := fun hY x hx =>
    inl_mem_disjSum.1 (mem_coe.1 (hY (mem_coe.2 (mem_toLeft.1 (mem_coe.1 hx)))))
  have hsparse : P.str.Sparse 2 (H.disjSum (range P.n) : Finset (Ω ⊕ ℕ)) := by
    intro F A hF hA
    have h₁ := hH.sparse F.toLeft A.toLeft (hleft hF) (hleft hA)
    have h₂ : ∑ k ∈ A.toRight, max (P.str.load F (.inr k) - a) 0 = 0 := sum_eq_zero fun k _ => by
      rw [← disjSum_eq F]
      exact max_eq_right (by linarith [load_inr_le (P := P) F.toLeft F.toRight k, w_pos (P := P)])
    have h₃ : ∑ k ∈ F.toRight, P.str.cap (.inr k) = 0 := sum_eq_zero fun k _ => ite_eq_left rfl
    have h₄ : ∀ x, P.str.load F (.inl x) = S.load F.toLeft x := fun x => by
      conv_lhs => rw [← disjSum_eq F]
      exact load_inl _ _ x
    have h₅ : ∀ l, P.str.cap (.inl l) = S.cap l := fun _ => rfl
    conv_lhs => rw [← disjSum_eq A]
    conv_rhs => rw [← disjSum_eq F]
    rw [sum_disjSum, sum_disjSum, h₂, h₃, add_zero, add_zero]
    simpa only [h₄, h₅] using h₁
  refine ⟨hsparse, fun X hX => f_le_δ_of_part (hsparse.mono (by norm_num) subset_rfl)
    (fun X hX => ?_) hX, fun X hX => ⟨_, coe_subset.1 hX, closedIn_self _⟩⟩
  have hcut {X : Finset (Ω ⊕ ℕ)} (hX : P.str.ClosedIn (H.disjSum (range P.n) : Finset _) X) :
      cut X (Sum.inl '' (H : Set Ω)) = X.toLeft.image Sum.inl := by
    ext z
    rcases z with z | k
    · simpa using fun h => hleft hX.subset (by simpa using h)
    · simp
  have hlow {X : Finset (Ω ⊕ ℕ)} (hX : P.str.ClosedIn (H.disjSum (range P.n) : Finset _) X) :
      f #(S.pts X.toLeft) ≤ S.δ X.toLeft := by
    refine hH.low _ ?_
    have h₁ := hX.inter_right closedIn_inl.subset (V' := Sum.inl '' (H : Set Ω))
    rw [← coe_cut, hcut hX, coe_image] at h₁
    exact ((P.isoOn_inl Set.univ).closedIn_image (Set.subset_univ _) (hleft hX.subset)).1 h₁
  by_cases hcard : #X.toRight ≤ #(S.pts X.toLeft)
  · -- at least half of the points are old
    refine ⟨cut X (Sum.inl '' (H : Set Ω)), cut_subset _ _, ?_, ?_, fun _ => ?_⟩
    · by_cases hsub : (X : Set (Ω ⊕ ℕ)) ⊆ Sum.inl '' (H : Set Ω)
      exacts [.inl (cut_eq_self hsub), .inr (strongIn_inl.gain X hX hsub)]
    · rw [hcut hX, (P.isoOn_inl Set.univ).pts_image (Set.subset_univ _),
        (P.isoOn_inl Set.univ).card_image (Set.subset_univ _),
        (P.isoOn_inl Set.univ).δ_image (Set.subset_univ _)]
      exact hlow hX
    · rw [hcut hX, (P.isoOn_inl Set.univ).pts_image (Set.subset_univ _),
        (P.isoOn_inl Set.univ).card_image (Set.subset_univ _), card_pts]
      omega
  · -- more than half of the points are new; every line may be assumed to contain many points
    obtain ⟨X', hX'X, -, hX', hpts, hδ, hl⟩ := exists_reduced hX (empty_subset X)
    refine ⟨X', hX'X, or_iff_not_imp_left.2 hδ, ?_, fun _ => by rw [hpts]; omega⟩
    have hright : X'.toRight = X.toRight := by
      ext k
      have : (Sum.inr k : Ω ⊕ ℕ) ∈ P.str.pts X' ↔ .inr k ∈ P.str.pts X := by rw [hpts]
      rw [mem_toRight, mem_toRight]
      exact ⟨fun h => (mem_pts.1 (this.1 (mem_pts.2 ⟨h, rfl⟩))).1,
        fun h => (mem_pts.1 (this.2 (mem_pts.2 ⟨h, rfl⟩))).1⟩
    have h₁ : #(P.str.pts X') = #(P.str.pts X) := by rw [hpts]
    rw [card_pts, card_pts, hright] at h₁
    have h₂ : #(S.pts X'.toLeft) ≤ #X'.toRight := by rw [hright]; omega
    have h₃ := P.half_le h₂
    rw [disjSum_eq] at h₃
    have h₀ := (f_nonneg _).trans (hlow hX')
    set t := #(P.str.pts X') with ht
    have ht' : t = #(S.pts X'.toLeft) + #X'.toRight := card_pts X'
    have hr : #X'.toRight = #X.toRight := by rw [hright]
    have ht1 : 1 ≤ t := by omega
    -- the number `m` with `N m ≤ t < N (m + 1)`
    set m := Nat.findGreatest (fun m => N m ≤ t) t
    have h₄ : N m ≤ t := Nat.findGreatest_spec (P := fun m => N m ≤ t) (Nat.zero_le t) (by
      rw [N_zero]; exact ht1)
    have h₅ : t < N (m + 1) := by
      by_contra hcon
      rw [not_lt] at hcon
      have : m + 1 ≤ m := Nat.le_findGreatest ((lt_N (m + 1)).le.trans hcon) hcon
      omega
    have hlev : ∀ l ∈ X'.toLeft, S.lev l ≠ 0 → S.lev l ≤ m := fun l hlX h0 => by
      by_contra! hlt
      have h₆ := (hl (.inl l) (mem_toLeft.1 hlX) (notMem_empty _) h0).trans
        (card_le_card (P.str.ptsOn_subset_pts X' (.inl l)))
      exact absurd ((N_mono hlt).trans h₆) (not_le.2 h₅)
    have h₆ : #X'.toRight * c (m + 1) ≤
        ∑ k ∈ X'.toRight, (a - ∑ l ∈ P.F k with l ∈ X'.toLeft, c (S.lev l)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun k _ => ?_
      have h₇ := sum_c_le_sub (F := (P.F k).filter (· ∈ X'.toLeft)) (v := S.lev) (m := m)
        ((P.injOn_F k).mono (coe_subset.2 (filter_subset _ _)))
        (fun l hl => P.lev_F k l (mem_filter.1 hl).1)
        fun l hl => hlev l (mem_filter.1 hl).2 (P.lev_F k l (mem_filter.1 hl).1)
      linarith
    have h₇ : (N m : ℝ) ≤ 2 * #X'.toRight := by
      have : N m ≤ 2 * #X'.toRight := by omega
      exact_mod_cast this
    have h₈ := mul_le_mul_of_nonneg_right h₇ (c_pos (m + 1)).le
    linarith [f_le_half h₅, two_mul_le_N_mul_c m]

end

end PathData

open Str in
/-- **New points.** In a rich structure every finite strong set `H` has new points with the given
relations to `H` and to each other, such that `H` together with the new points is strong. -/
theorem Rich.exists_path_points {S : Str ℕ} (hS : Rich S) {H : Finset ℕ}
    (hH : S.StrongIn Set.univ (H : Set ℕ)) (P : PathData S H) :
    ∃ v : ℕ → ℕ, (∀ j < P.n, ∀ k < P.n, v j = v k → j = k) ∧
      (∀ k < P.n, v k ∉ H ∧ S.lev (v k) = 0 ∧ (∀ l ∈ H, S.I (v k) l ↔ l ∈ P.F k) ∧
        (∀ y ∈ H, S.R (v k) y ↔ y ∈ P.A k) ∧
        ∀ j < P.n, (S.R (v k) (v j) ↔ j + 1 = k ∨ k + 1 = j)) ∧
      S.StrongIn Set.univ (H ∪ (range P.n).image v : Finset ℕ) := by
  have hiso : IsoOn P.str S (Sum.elim id id) (Sum.inl '' (H : Set ℕ)) :=
    (P.isoOn_inl H).of_comp (IsoOn.refl S H)
  have himage : Sum.elim id id '' (Sum.inl '' (H : Set ℕ) : Set (ℕ ⊕ ℕ)) = (H : Set ℕ) := by
    rw [Set.image_image]
    simp
  obtain ⟨h, h₁, h₂, h₃⟩ := hS.extend' (PathData.good (P := P) (hS.good.mono hH.closed))
    PathData.strongIn_inl hiso (by rwa [himage])
  have hinl : ∀ z ∈ H, h (.inl z) = z := fun z hz => h₂ _ ⟨z, hz, rfl⟩
  have hmem : ∀ z ∈ H, (Sum.inl z : ℕ ⊕ ℕ) ∈ (H.disjSum (range P.n) : Finset (ℕ ⊕ ℕ)) :=
    fun z hz => inl_mem_disjSum.2 hz
  have hmem' : ∀ k < P.n, (Sum.inr k : ℕ ⊕ ℕ) ∈ (H.disjSum (range P.n) : Finset (ℕ ⊕ ℕ)) :=
    fun k hk => inr_mem_disjSum.2 (mem_range.2 hk)
  refine ⟨fun k => h (.inr k), fun j hj k hk e => ?_,
    fun k hk => ⟨fun hk' => ?_, ?_, fun l hl => ?_, fun y hy => ?_, fun j hj => ?_⟩, ?_⟩
  · exact Sum.inr_injective (h₁.injOn (hmem' j hj) (hmem' k hk) e)
  · have := h₁.injOn (hmem' k hk) (hmem _ hk') (hinl _ hk').symm
    cases this
  · exact h₁.lev _ (hmem' k hk)
  · have := h₁.inc _ (hmem' k hk) _ (hmem l hl)
    rwa [hinl l hl] at this
  · have := h₁.adj _ (hmem' k hk) _ (hmem y hy)
    rwa [hinl y hy] at this
  · exact h₁.adj _ (hmem' k hk) _ (hmem' j hj)
  · convert h₃ using 1
    ext z
    simp only [coe_union, Set.mem_union, mem_coe, mem_image, mem_range, Set.mem_image]
    constructor
    · rintro (hz | ⟨k, hk, rfl⟩)
      exacts [⟨_, hmem z hz, hinl z hz⟩, ⟨_, hmem' k hk, rfl⟩]
    · rintro ⟨z | k, hz, rfl⟩
      · have hz := inl_mem_disjSum.1 hz
        exact .inl ((hinl z hz).symm ▸ hz)
      · exact .inr ⟨k, mem_range.1 (inr_mem_disjSum.1 hz), rfl⟩

end P0111
