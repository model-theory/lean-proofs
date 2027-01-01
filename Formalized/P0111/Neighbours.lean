module

public import Formalized.P0111.Model

/-!
# P0111: common neighbours

In a rich structure there are, for every `m`, lines `l₁, …, lₘ`, one of each level, and points
`y 0, y 1, …` on all these lines, such that all finite parts of this configuration that contain the
lines are strong. The points are not adjacent to each other. Then any `n` of the points have a
common neighbour if `n + 1 < N (m + 1)`, but if `n` is large, no `n` of them have a common
neighbour: a point that is adjacent to all of them could not pay for the edges.

* `P0111.fan m`: the configuration, together with one more point that is adjacent to all others.
* `P0111.fanPart m s`: its part that consists of the lines and of the points with indices in `s`. It
  is good, and it is strong in the parts for larger sets of indices. If `s` is not too large, then
  it is also strong in the set that contains the additional point.
* `P0111.Rich.exists_fan`: a rich structure contains a strong copy of the configuration.
* `P0111.Rich.exists_sequence`: the sequence of the points of such a copy.
-/

@[expose] public section

namespace P0111

open Finset Str

/-! ### The configuration -/

/-- The **fan** with `m` lines. The numbers `z < m` are lines, and `z` has the level `z + 1`. All
other numbers are points on all these lines. The point `m` is adjacent to all other points, and
there are no other edges. -/
def fan (m : ℕ) : Str ℕ where
  lev z := if z < m then z + 1 else 0
  I x l := m ≤ x ∧ l < m
  R x y := (x = m ∧ m < y) ∨ (m < x ∧ y = m)
  I_left h := ite_eq_right (not_lt.2 h.1)
  I_right h := by simp [h.2]
  R_left h := ite_eq_right (by omega)
  R_symm h := h.symm.imp And.symm And.symm
  R_irrefl x h := by omega

/-- The part of the fan that consists of the lines and of the points with indices in `s`. The point
`m` is left out, and the point `m + 1 + j` has the index `j`. -/
def fanPart (m : ℕ) (s : Finset ℕ) : Finset ℕ := range m ∪ s.image (m + 1 + ·)

variable {m : ℕ}

theorem mem_fanPart {s : Finset ℕ} {z : ℕ} : z ∈ fanPart m s ↔ z < m ∨ ∃ j ∈ s, m + 1 + j = z := by
  simp [fanPart]

theorem notMem_fanPart (s : Finset ℕ) : m ∉ fanPart m s := fun h => by
  obtain h | ⟨j, -, h⟩ := mem_fanPart.1 h <;> omega

theorem fanPart_mono {s t : Finset ℕ} (h : s ⊆ t) : fanPart m s ⊆ fanPart m t :=
  union_subset_union_right (image_subset_image h)

theorem fan_lev_of_lt {z : ℕ} (h : z < m) : (fan m).lev z = z + 1 := ite_eq_left h

theorem fan_lev_of_le {z : ℕ} (h : m ≤ z) : (fan m).lev z = 0 := ite_eq_right (not_lt.2 h)

/-- The load of a point in a finite part of the fan. -/
theorem fan_load (X : Finset ℕ) {x : ℕ} (hx : m ≤ x) :
    (fan m).load X x = ∑ l ∈ X with l < m, c (l + 1) := by
  rw [load, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : l < m
  · rw [ite_eq_left hl, inc, ite_eq_left ⟨hx, hl⟩, fan_lev_of_lt hl]
  · rw [ite_eq_right hl, inc, ite_eq_right fun h => hl h.2]

/-- The support of two points in a finite part of the fan. -/
theorem fan_support (X : Finset ℕ) {x y : ℕ} (hx : m ≤ x) (hy : m ≤ y) :
    (fan m).support X x y = ∑ l ∈ X with l < m, ε (l + 1) := by
  rw [support, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : l < m
  · rw [ite_eq_left hl, disc, ite_eq_left ⟨⟨hx, hl⟩, hy, hl⟩, fan_lev_of_lt hl]
  · rw [ite_eq_right hl, disc, ite_eq_right fun h => hl h.1.2]

/-- The numbers `z < m` correspond to the levels `z + 1` from `1` to `m`. -/
theorem sum_range_succ_eq (g : ℕ → ℝ) (m : ℕ) : ∑ z ∈ range m, g (z + 1) = ∑ i ∈ Icc 1 m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]

/-- All points of the fan have a load that is smaller than `a`. -/
theorem fan_load_lt (X : Finset ℕ) (x : ℕ) : (fan m).load X x < a := by
  obtain hx | hx := lt_or_ge x m
  · refine (sum_eq_zero fun l _ => ?_).trans_lt a_pos
    exact ite_eq_right fun h => absurd h.1 (not_le.2 hx)
  · rw [fan_load X hx]
    refine (sum_le_sum_of_subset_of_nonneg (t := range m) (fun l hl => ?_)
      fun l _ _ => (c_pos _).le).trans_lt ?_
    · exact mem_range.2 (mem_filter.1 hl).2
    · rw [sum_range_succ_eq]
      exact sum_c_lt m

/-! ### Strong subsets of the fan -/

/-- No line and no point lies on a point. -/
theorem fan_ptsOn_of_le (X : Finset ℕ) {z : ℕ} (hz : m ≤ z) : (fan m).ptsOn X z = ∅ :=
  eq_empty_of_forall_notMem fun _ h => absurd (mem_ptsOn.1 h).2.2 (not_lt.2 hz)

/-- A set that contains all lines is closed in every larger set. -/
theorem fan_closedIn {X Y : Finset ℕ} (h : range m ⊆ X) (hY : X ⊆ Y) :
    (fan m).ClosedIn (Y : Set ℕ) (X : Set ℕ) := by
  refine closedIn_coe_iff.2 ⟨coe_subset.2 hY, fun l _ hl => ?_, fun x _ _ => (fan_load_lt X x).le⟩
  rw [fan_ptsOn_of_le X (not_lt.1 fun h' => hl (h (mem_range.2 h')))]
  exact N_pos _

/-- If the point `m` does not belong to the set, then every other point increases the
predimension. -/
theorem fan_δ_lt {X X' : Finset ℕ} (h : X' ⊂ X) (hm : m ∉ X) (hl : ∀ x ∈ X, x ∉ X' → m ≤ x) :
    (fan m).δ X' < (fan m).δ X := by
  refine δ_lt_of_insert h fun Y h₁ h₂ x hx hxY => ?_
  rw [δ_insert_point hxY (fan_lev_of_le (hl x hx fun h => hxY (h₁ h)))]
  have h₃ : ∑ y ∈ Y, (fan m).price Y x y = 0 := by
    refine sum_eq_zero fun y hy => ite_eq_right ?_
    rintro (h | h)
    · exact hm (h.1 ▸ hx)
    · exact hm (h.2 ▸ h₂ hy)
  linarith [fan_load_lt (m := m) Y x]

/-- The part of the fan that belongs to `s` is strong in the part that belongs to a larger set. -/
theorem fanPart_strongIn {s t : Finset ℕ} (h : s ⊆ t) :
    (fan m).StrongIn (fanPart m t : Set ℕ) (fanPart m s : Set ℕ) := by
  refine ⟨fan_closedIn subset_union_left (fanPart_mono h), fun X hX hXs => fan_δ_lt ?_ ?_ ?_⟩
  · refine ⟨fun x hx => (mem_cut.1 hx).1, fun h' => hXs fun x hx => (mem_cut.1 (h' hx)).2⟩
  · exact fun h' => notMem_fanPart t (hX.subset h')
  · intro x hx hx'
    by_contra! hlt
    exact hx' (mem_cut.2 ⟨hx, mem_coe.2 (mem_fanPart.2 (.inl hlt))⟩)

/-- The finite parts of the fan without the point `m` are good. -/
theorem fanPart_good (s : Finset ℕ) : (fan m).Good (fanPart m s : Set ℕ) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ∀ {x : ℕ}, x ∈ (fanPart m ∅ : Set ℕ) → x < m := fun {x} hx => by
      simpa [fanPart] using hx
    have hload : ∀ {x : ℕ}, x < m → ∀ F, (fan m).load F x = 0 := fun hx F =>
      sum_eq_zero fun l _ => ite_eq_right fun h => absurd h.1 (not_le.2 hx)
    refine ⟨fun F A _ hA => ?_, fun X hX => ?_, fun X hX => ⟨fanPart m ∅, coe_subset.1 hX,
      closedIn_self _⟩⟩
    · rw [sum_eq_zero fun x hx => by rw [hload (h0 (hA hx)), max_eq_right (by linarith [a_pos])]]
      refine mul_nonneg two_pos.le (sum_nonneg fun l _ => ?_)
      unfold cap
      split_ifs
      exacts [le_rfl, mul_nonneg (Nat.cast_nonneg _) (c_pos _).le]
    · have h₁ : (fan m).pts X = ∅ := filter_eq_empty_iff.2 fun x hx => by
        simp [fan_lev_of_lt (h0 (hX.subset hx))]
      have h₂ : ∑ x ∈ X, (fan m).load X x = 0 := sum_eq_zero fun x hx =>
        hload (h0 (hX.subset hx)) X
      have h₃ : ∑ x ∈ X, ∑ y ∈ X, (fan m).price X x y = 0 :=
        sum_eq_zero fun x hx => sum_eq_zero fun y _ => ite_eq_right fun h => by
          have := h0 (hX.subset hx)
          obtain h | h := h <;> omega
      rw [h₁, card_empty, f_eq_zero (N_pos 1), δ, h₂, h₃]
      simp only [sub_zero, zero_div]
      refine sum_nonneg fun x _ => ?_
      unfold weight
      split_ifs
      exacts [a_pos.le, (b_pos _).le]
  | insert j s hj ih =>
    have h₁ : fanPart m (insert j s) = insert (m + 1 + j) (fanPart m s) := by
      rw [fanPart, image_insert, union_insert]
      rfl
    have h₂ := fanPart_strongIn (m := m) (subset_insert j s)
    rw [h₁] at h₂ ⊢
    exact good_insert ih (fan_lev_of_le (by omega)) h₂

/-- What remains of the weight of a point on `m` lines is more than the price of `t` edges to points
on the same lines if `t < N (m + 1)`. -/
theorem mul_θ_lt {t : ℕ} (ht : t < N (m + 1)) :
    t * θ (m + 1) < a - ∑ i ∈ Icc 1 m, c i := by
  have h₁ := sq_N_mul_ε_le m.succ_ne_zero
  have h₂ := sum_c_lt (m + 1)
  rw [sum_Icc_succ_top (by omega)] at h₂
  have h₃ : θ (m + 1) ≤ 2 * ε (m + 1) := by
    have := θ_succ_le_ε (m + 1)
    have h : ε (m + 1) = θ (m + 1) - θ (m + 1 + 1) := rfl
    linarith
  have h₄ : (t : ℝ) ≤ N (m + 1) := by exact_mod_cast ht.le
  have h₅ : (1 : ℝ) ≤ N (m + 1) := by exact_mod_cast N_pos (m + 1)
  have h₆ := ε_pos (m + 1)
  have h₇ := c_pos (m + 1)
  have h₈ : (t : ℝ) * θ (m + 1) ≤ 2 * ((N (m + 1) : ℝ) ^ 2 * ε (m + 1)) :=
    calc (t : ℝ) * θ (m + 1) ≤ N (m + 1) * (2 * ε (m + 1)) :=
          mul_le_mul h₄ h₃ (θ_pos _).le (Nat.cast_nonneg _)
      _ ≤ 2 * ((N (m + 1) : ℝ) ^ 2 * ε (m + 1)) := by nlinarith [mul_pos (one_pos.trans_le h₅) h₆]
  linarith

/-- The point `m`, which is adjacent to all points of a part of the fan, can pay for the edges if
there are not too many of them. -/
theorem fanPart_strongIn_insert {s : Finset ℕ} (hs : #s + 1 < N (m + 1)) :
    (fan m).StrongIn (insert m (fanPart m s) : Finset ℕ) (fanPart m s : Set ℕ) := by
  refine ⟨fan_closedIn subset_union_left (subset_insert _ _), fun X hX hXs => ?_⟩
  have hsub : X ⊆ insert m (fanPart m s) := coe_subset.1 hX.subset
  have hmX : m ∈ X := by
    by_contra h
    exact hXs fun x hx => (mem_insert.1 (hsub hx)).resolve_left fun e => h (e ▸ hx)
  set Y := cut X (fanPart m s : Set ℕ) with hY
  have hmY : m ∉ Y := fun h => notMem_fanPart s (mem_cut.1 h).2
  have hXY : X = insert m Y := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain rfl | h := mem_insert.1 (hsub hx)
      exacts [mem_insert_self _ _, mem_insert_of_mem (mem_cut.2 ⟨hx, h⟩)]
    · obtain rfl | h := mem_insert.1 hx
      exacts [hmX, (mem_cut.1 h).1]
  -- the points and the lines of `Y`
  set T := Y.filter fun y => ¬ y < m with hT
  set q := ∑ l ∈ Y with l < m, ε (l + 1) with hq
  have hTs : #T ≤ #s := by
    refine (card_le_card fun y hy => ?_).trans (card_image_le (f := (m + 1 + ·)))
    obtain ⟨h₁, h₂⟩ := mem_filter.1 hy
    obtain h | ⟨j, hj, h⟩ := mem_fanPart.1 (mem_coe.1 (mem_cut.1 h₁).2)
    exacts [absurd h h₂, mem_image.2 ⟨j, hj, h⟩]
  have hprice : ∑ y ∈ Y, (fan m).price Y m y = #T * (θ 1 - q) := by
    rw [← sum_filter_add_sum_filter_not Y fun y => y < m, ← nsmul_eq_mul, ← sum_const]
    refine (add_eq_right.2 (sum_eq_zero fun y hy => ite_eq_right ?_)).trans
      (sum_congr rfl fun y hy => ?_)
    · have := (mem_filter.1 hy).2
      rintro (h | h) <;> omega
    · obtain ⟨h₁, h₂⟩ := mem_filter.1 hy
      have h₃ : y ≠ m := fun e => hmY (e ▸ h₁)
      rw [price, ite_eq_left (.inl ⟨rfl, by omega⟩), fan_support Y le_rfl (not_lt.1 h₂)]
  rw [hXY, δ_insert_point hmY (fan_lev_of_le le_rfl), hprice, fan_load Y le_rfl]
  -- the lines that are missing in `X`
  have hmiss : ∀ g : ℕ → ℝ, ∑ l ∈ Y with l < m, g (l + 1) =
      ∑ i ∈ Icc 1 m, g i - ∑ l ∈ range m with l ∉ Y, g (l + 1) := by
    intro g
    rw [← sum_range_succ_eq, eq_sub_iff_add_eq,
      ← sum_filter_add_sum_filter_not (range m) fun l => l ∈ Y]
    congr 1
    refine sum_congr (ext fun l => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_range, and_comm]
  have hpay : ∀ l ∈ (range m).filter (· ∉ Y), #T * ε (l + 1) ≤ c (l + 1) := by
    intro l hl
    obtain ⟨h₁, h₂⟩ := mem_filter.1 hl
    have hlm := mem_range.1 h₁
    have hlX : l ∉ X := fun h => by
      obtain rfl | h := mem_insert.1 (hXY ▸ h)
      exacts [lt_irrefl _ hlm, h₂ h]
    have h₃ := (closedIn_coe_iff.1 hX).2.1 l
      (mem_coe.2 (mem_insert_of_mem (mem_fanPart.2 (.inl hlm)))) hlX
    rw [fan_lev_of_lt hlm] at h₃
    have h₄ : #T ≤ N (l + 1) := by
      refine (card_le_card fun y hy => ?_).trans h₃.le
      obtain ⟨h₅, h₆⟩ := mem_filter.1 hy
      exact mem_ptsOn.2 ⟨(mem_cut.1 h₅).1, not_lt.1 h₆, hlm⟩
    have h₅ : (#T : ℝ) ≤ N (l + 1) := by exact_mod_cast h₄
    have h₆ : (1 : ℝ) ≤ N (l + 1) := by exact_mod_cast N_pos (l + 1)
    have h₇ := sq_N_mul_ε_le l.succ_ne_zero
    have h₈ := ε_pos (l + 1)
    have h₉ := c_pos (l + 1)
    nlinarith [mul_le_mul_of_nonneg_right h₅ h₈.le, mul_pos (one_pos.trans_le h₆) h₈]
  have h₁ := sum_le_sum hpay
  rw [← mul_sum] at h₁
  have h₂ := mul_θ_lt (m := m) (t := #T) (by omega)
  rw [hq, hmiss c, hmiss ε, sum_ε]
  linarith

/-- The part of the fan together with the common neighbour is good. -/
theorem good_insert_fanPart {s : Finset ℕ} (hs : #s + 1 < N (m + 1)) :
    (fan m).Good (insert m (fanPart m s) : Finset ℕ) :=
  good_insert (fanPart_good s) (fan_lev_of_le le_rfl) (fanPart_strongIn_insert hs)

/-! ### The fan in a rich structure -/

variable {S : Str ℕ}

/-- A rich structure contains a copy of the fan without the point `m`, such that all finite parts
that contain the lines are strong. -/
theorem Rich.exists_fan (hS : Rich S) (m : ℕ) : ∃ h : ℕ → ℕ, ∀ s : Finset ℕ,
    IsoOn (fan m) S h (fanPart m s) ∧ S.StrongIn Set.univ (h '' fanPart m s) := by
  -- a chain of maps
  let P : ℕ → (ℕ → ℕ) → Prop := fun n h => IsoOn (fan m) S h (fanPart m (range n)) ∧
    S.StrongIn Set.univ (h '' fanPart m (range n))
  have hstep : ∀ n h, P n h → ∃ h', P (n + 1) h' ∧ ∀ x ∈ fanPart m (range n), h' x = h x := by
    intro n h hh
    obtain ⟨h', h₁, h₂, h₃⟩ := hS.extend' (fanPart_good (range (n + 1)))
      (fanPart_strongIn (range_subset_range.2 n.le_succ)) hh.1 hh.2
    exact ⟨h', ⟨h₁, h₃⟩, fun x hx => h₂ x (mem_coe.2 hx)⟩
  obtain ⟨h₀, hh₀, -, hh₀'⟩ := hS.extend' (fanPart_good (m := m) (range 0))
    (fanPart_good (range 0)).strongIn_empty (g := id)
    ⟨Set.injOn_empty _, by simp, by simp, by simp⟩ (by
      rw [Set.image_empty]
      exact hS.good.strongIn_empty)
  choose! next hnext hnext' using hstep
  let H : ℕ → ℕ → ℕ := fun n => Nat.rec h₀ next n
  have hH : ∀ n, P n (H n) := by
    intro n
    induction n with
    | zero => exact ⟨hh₀, hh₀'⟩
    | succ n ih => exact hnext n (H n) ih
  have hHle : ∀ n k, n ≤ k → ∀ x ∈ fanPart m (range n), H k x = H n x := by
    intro n k hnk
    induction k, hnk using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ k hk ih =>
      intro x hx
      exact (hnext' k (H k) (hH k) x (fanPart_mono (range_subset_range.2 hk) hx)).trans (ih x hx)
  -- the union of the chain
  have hself : ∀ s : Finset ℕ, ∀ x ∈ fanPart m s, x ∈ fanPart m (range (x + 1)) := by
    intro s x hx
    refine mem_fanPart.2 ((mem_fanPart.1 hx).imp_right fun h => ?_)
    obtain ⟨j, -, rfl⟩ := h
    exact ⟨j, mem_range.2 (by omega), rfl⟩
  have hlim : ∀ n, ∀ x ∈ fanPart m (range n), H (x + 1) x = H n x := fun n x hx =>
    (hHle (x + 1) _ (le_max_left (x + 1) n) x (hself _ x hx)).symm.trans
      (hHle n _ (le_max_right (x + 1) n) x hx)
  have key : ∀ n, P n fun x => H (x + 1) x := by
    intro n
    refine ⟨(hH n).1.congr (hlim n), ?_⟩
    rw [Set.image_congr (hlim n)]
    exact (hH n).2
  refine ⟨fun x => H (x + 1) x, fun s => ?_⟩
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  have hsub : (fanPart m s : Set ℕ) ⊆ fanPart m (range n) := coe_subset.2 (fanPart_mono hn)
  exact ⟨(key n).1.mono hsub,
    (key n).2.trans (((key n).1.strongIn_image subset_rfl hsub).2 (fanPart_strongIn hn))⟩

section Copy

variable {h : ℕ → ℕ} (hh : ∀ s : Finset ℕ,
  IsoOn (fan m) S h (fanPart m s) ∧ S.StrongIn Set.univ (h '' fanPart m s))

include hh

/-- In a strong copy of the fan any two finite sequences of different points of the same length are
conjugate. -/
theorem Rich.exists_aut_fan (hS : Rich S) {n : ℕ} {g g' : Fin n → ℕ} (hg : Function.Injective g)
    (hg' : Function.Injective g') :
    ∃ σ ∈ S.autFix ∅, ∀ i, σ (h (m + 1 + g i)) = h (m + 1 + g' i) := by
  -- the isomorphism between the two parts of the fan
  let τ : ℕ → ℕ := fun z => if z < m then z else m + 1 + Function.extend g g' id (z - (m + 1))
  have hτ₁ : ∀ {z}, z < m → τ z = z := fun hz => ite_eq_left hz
  have hτ₂ : ∀ i, τ (m + 1 + g i) = m + 1 + g' i := fun i => by
    simp only [τ]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hg.extend_apply]
  have hmem : ∀ {f : Fin n → ℕ} {z}, z ∈ fanPart m (univ.image f) ↔
      z < m ∨ ∃ i, z = m + 1 + f i := by
    intro f z
    simp [mem_fanPart, eq_comm]
  have hτ : IsoOn (fan m) (fan m) τ (fanPart m (univ.image g)) := by
    refine ⟨fun x hx y hy e => ?_, fun x hx => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · obtain hx | ⟨i, rfl⟩ := hmem.1 hx <;> obtain hy | ⟨j, rfl⟩ := hmem.1 hy
      · rwa [hτ₁ hx, hτ₁ hy] at e
      · rw [hτ₁ hx, hτ₂] at e
        omega
      · rw [hτ₁ hy, hτ₂] at e
        omega
      · rw [hτ₂, hτ₂] at e
        rw [hg' (by omega : g' i = g' j)]
    · obtain hx | ⟨i, rfl⟩ := hmem.1 hx
      · rw [hτ₁ hx]
      · rw [hτ₂, fan_lev_of_le (by omega), fan_lev_of_le (by omega)]
    · change m ≤ τ x ∧ τ y < m ↔ m ≤ x ∧ y < m
      obtain hx | ⟨i, rfl⟩ := hmem.1 hx <;> obtain hy | ⟨j, rfl⟩ := hmem.1 hy
      · rw [hτ₁ hx, hτ₁ hy]
      · rw [hτ₁ hx, hτ₂]
        omega
      · rw [hτ₁ hy, hτ₂]
        omega
      · rw [hτ₂, hτ₂]
        omega
    · change (τ x = m ∧ m < τ y) ∨ (m < τ x ∧ τ y = m) ↔ (x = m ∧ m < y) ∨ (m < x ∧ y = m)
      obtain hx | ⟨i, rfl⟩ := hmem.1 hx <;> obtain hy | ⟨j, rfl⟩ := hmem.1 hy
      · rw [hτ₁ hx, hτ₁ hy]
      · rw [hτ₁ hx, hτ₂]
        omega
      · rw [hτ₁ hy, hτ₂]
        omega
      · rw [hτ₂, hτ₂]
        omega
  have himage : τ '' fanPart m (univ.image g) = fanPart m (univ.image g') := by
    ext z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      obtain hx | ⟨i, rfl⟩ := hmem.1 hx
      · rw [hτ₁ hx]
        exact hmem.2 (.inl hx)
      · exact hmem.2 (.inr ⟨i, hτ₂ i⟩)
    · obtain hz | ⟨i, rfl⟩ := hmem.1 hz
      · exact ⟨z, hmem.2 (.inl hz), hτ₁ hz⟩
      · exact ⟨m + 1 + g i, hmem.2 (.inr ⟨i, rfl⟩), hτ₂ i⟩
  -- the isomorphism between the two parts of the copy
  obtain ⟨u, -, hu⟩ := (hh (univ.image g)).1.exists_inverse
  have hk : ∀ x ∈ (fanPart m (univ.image g) : Set ℕ), ((h ∘ τ ∘ u) ∘ h) x = (h ∘ τ) x :=
    fun x hx => by simp only [Function.comp_apply, hu x hx]
  have hiso := (hh (univ.image g)).1.of_comp (((hh (univ.image g')).1.comp hτ
    (himage ▸ Set.mapsTo_image τ _)).congr hk)
  obtain ⟨σ, hσ, hσ'⟩ := hS.exists_aut (A := (fanPart m (univ.image g)).image h) (h := h ∘ τ ∘ u)
    (by rw [coe_image]; exact (hh _).2) (by rw [coe_image]; exact hiso)
    (by
      rw [coe_image, ← Set.image_comp, Set.image_congr hk, Set.image_comp, himage]
      exact (hh _).2)
  refine ⟨σ, hσ, fun i => ?_⟩
  have hi : m + 1 + g i ∈ fanPart m (univ.image g) := hmem.2 (.inr ⟨i, rfl⟩)
  rw [hσ' _ (mem_image_of_mem h hi), Function.comp_apply, Function.comp_apply, hu _ hi, hτ₂]

/-- Points of a strong copy of the fan have a common neighbour if there are not too many of them. -/
theorem Rich.exists_common_neighbour (hS : Rich S) {s : Finset ℕ} (hs : #s + 1 < N (m + 1)) :
    ∃ x, ∀ j ∈ s, S.R x (h (m + 1 + j)) := by
  obtain ⟨h', h₁, h₂, -⟩ := hS.extend' (good_insert_fanPart hs) (fanPart_strongIn_insert hs)
    (hh s).1 (hh s).2
  refine ⟨h' m, fun j hj => ?_⟩
  have hx : m + 1 + j ∈ fanPart m s := mem_fanPart.2 (.inr ⟨j, hj, rfl⟩)
  rw [← h₂ _ hx]
  exact (h₁.adj m (mem_insert_self _ _) _ (mem_insert_of_mem hx)).2 (.inl ⟨rfl, by omega⟩)

/-- Many points of a strong copy of the fan have no common neighbour. -/
theorem Rich.not_common_neighbour (hS : Rich S) {s : Finset ℕ} (hs : 1 ≤ #s * θ (m + 1)) {x : ℕ}
    (hx : ∀ j ∈ s, S.R x (h (m + 1 + j))) : False := by
  have hiso := (hh s).1
  set A := (fanPart m s).image h with hA
  have hAs : S.StrongIn Set.univ (A : Set ℕ) := by
    rw [hA, coe_image]
    exact (hh s).2
  have hcl := closedIn_coe_iff.1 hAs.closed
  have hmem : ∀ j ∈ s, m + 1 + j ∈ fanPart m s := fun j hj => mem_fanPart.2 (.inr ⟨j, hj, rfl⟩)
  -- the common neighbour is a new point
  obtain ⟨j₀, hj₀⟩ : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, card_empty, Nat.cast_zero, zero_mul] at hs
    linarith
  have hx0 : S.lev x = 0 := S.R_left (hx j₀ hj₀)
  have hxA : x ∉ A := by
    intro hxA
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hxA
    obtain hz' | ⟨j, hj, rfl⟩ := mem_fanPart.1 hz
    · rw [hiso.lev z hz, fan_lev_of_lt hz'] at hx0
      omega
    · exact S.R_irrefl _ (hx j hj)
  -- the prices of the edges
  have hsupp : ∀ y, S.support A x y ≤ θ 1 - θ (m + 1) := by
    intro y
    have h₁ : ∀ l ∈ A, S.disc x y l ≤ if S.lev l = 0 then 0 else ε (S.lev l) := by
      intro l _
      unfold disc
      split_ifs with h₁ h₂ h₂
      exacts [absurd h₂ (S.I_right h₁.1), le_rfl, le_rfl, (ε_pos _).le]
    refine (sum_le_sum h₁).trans_eq ?_
    rw [hA, sum_image fun z hz z' hz' e => hiso.injOn hz hz' e, ← sum_ε, ← sum_range_succ_eq]
    refine (sum_subset_zero_on_sdiff subset_union_left (fun z hz => ?_) fun z hz => ?_).symm
    · obtain ⟨h₂, h₃⟩ := mem_sdiff.1 hz
      rw [hiso.lev z h₂, fan_lev_of_le (not_lt.1 fun h => h₃ (mem_range.2 h)), ite_eq_left rfl]
    · have h₂ := mem_range.1 hz
      rw [hiso.lev z (mem_coe.2 (mem_fanPart.2 (.inl h₂))), fan_lev_of_lt h₂,
        ite_eq_right z.succ_ne_zero]
  have hθ := θ_pos (m + 1)
  have hprice : (#s : ℝ) * θ (m + 1) ≤ ∑ y ∈ A, S.price A x y := by
    rw [← nsmul_eq_mul, ← sum_const, hA, sum_image fun z hz z' hz' e => hiso.injOn hz hz' e, ← hA]
    calc ∑ _j ∈ s, θ (m + 1) ≤ ∑ j ∈ s, S.price A x (h (m + 1 + j)) := sum_le_sum fun j hj => by
          rw [price, ite_eq_left (hx j hj)]
          linarith [hsupp (h (m + 1 + j))]
      _ = ∑ z ∈ s.image (m + 1 + ·), S.price A x (h z) :=
          (sum_image (f := fun z => S.price A x (h z)) (g := (m + 1 + ·))
            fun _ _ _ _ e => Nat.add_left_cancel e).symm
      _ ≤ ∑ z ∈ fanPart m s, S.price A x (h z) := by
          refine sum_le_sum_of_subset_of_nonneg subset_union_right fun z _ _ => ?_
          unfold price
          split_ifs
          exacts [by linarith [hsupp (h z)], le_rfl]
  -- the predimension does not increase
  have hδ : S.δ (insert x A) ≤ S.δ A := by
    rw [δ_insert_point hxA hx0]
    linarith [S.load_nonneg A x, a_lt_one]
  have hthin : S.Thin Set.univ (insert x A) := by
    intro l hl hlA
    have h₁ := hcl.2.1 l hl fun h => hlA (mem_insert_of_mem h)
    have h₂ : #(S.ptsOn (insert x A) l) ≤ #(S.ptsOn A l) + 1 := by
      refine (card_le_card fun z hz => ?_).trans (card_insert_le x _)
      obtain ⟨h₃, h₄⟩ := mem_ptsOn.1 hz
      exact (mem_insert.1 h₃).elim (fun e => e ▸ mem_insert_self _ _) fun h =>
        mem_insert_of_mem (mem_ptsOn.2 ⟨h, h₄⟩)
    omega
  obtain ⟨Z₁, hZ₁, hZ₁'⟩ := hS.good.exists_closed (insert x A) (Set.subset_univ _)
  obtain ⟨Z, hZ, -, hZ', hle⟩ := exists_closed_le hS.good.sparse_four hthin hZ₁' hZ₁
  have h₁ := hAs.gain Z hZ' fun h => hxA (mem_coe.1 (h (hZ (mem_insert_self x A))))
  have h₂ : cut Z (A : Set ℕ) = A := by
    ext z
    exact ⟨fun hz => (mem_cut.1 hz).2, fun hz => mem_cut.2 ⟨hZ (mem_insert_of_mem hz), hz⟩⟩
  rw [h₂] at h₁
  linarith

end Copy

/-- **Common neighbours.** For every `k` there is a sequence of points in a rich structure in which
any two increasing finite parts of the same length are conjugate, such that any `k` points of the
sequence have a common neighbour, but, for some `n`, no `n` of them do. -/
theorem Rich.exists_sequence {S : Str ℕ} (hS : Rich S) (k : ℕ) :
    ∃ y : ℕ → ℕ, Function.Injective y ∧ (∀ j, S.lev (y j) = 0) ∧
      (∀ (n : ℕ) (g h : Fin n → ℕ), StrictMono g → StrictMono h →
        ∃ σ ∈ S.autFix ∅, ∀ i, σ (y (g i)) = y (h i)) ∧
      (∀ s : Finset ℕ, #s = k → ∃ x, ∀ j ∈ s, S.R x (y j)) ∧
      ∃ n : ℕ, ∀ s : Finset ℕ, #s = n → ¬ ∃ x, ∀ j ∈ s, S.R x (y j) := by
  obtain ⟨h, hh⟩ := hS.exists_fan (k + 1)
  have hmem : ∀ {s : Finset ℕ} {j}, j ∈ s → k + 1 + 1 + j ∈ fanPart (k + 1) s := fun hj =>
    mem_fanPart.2 (.inr ⟨_, hj, rfl⟩)
  refine ⟨fun j => h (k + 1 + 1 + j), fun i j e => ?_, fun j => ?_, fun n g g' hg hg' =>
    hS.exists_aut_fan hh hg.injective hg'.injective, fun s hs => ?_, ?_⟩
  · have := (hh {i, j}).1.injOn (hmem (by simp)) (hmem (by simp)) e
    omega
  · rw [(hh {j}).1.lev _ (hmem (by simp)), fan_lev_of_le (by omega)]
  · exact hS.exists_common_neighbour hh (by have := lt_N (k + 1 + 1); omega)
  · obtain ⟨n, hn⟩ := exists_nat_ge (1 / θ (k + 1 + 1))
    rw [div_le_iff₀ (θ_pos _)] at hn
    exact ⟨n, fun s hs ⟨x, hx⟩ => hS.not_common_neighbour hh (hs ▸ hn) hx⟩

end P0111
