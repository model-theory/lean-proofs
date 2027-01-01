module

public import Formalized.P0111.Path

/-!
# P0111: new points and flags

Let `S` be a rich structure. A *flag* consists of one line of each level in a finite set `I` of
levels. This file contains the facts on flags that are needed to recover the lines from the graph of
the points.

* `P0111.Str.cost`: what a point pays for the lines and the edges in a finite set. A point outside a
  strong set can always pay (`P0111.Str.Good.cost_lt`).
* `P0111.Rich.exists_line`: every point lies on lines of all levels.
* `P0111.Str.Good.flag_unique`: two different flags with the levels `1, …, m` have fewer than
  `N (m + 1)` points in common.
* `P0111.Str.Good.exists_flag`, `P0111.Str.Good.card_notOnFlag_lt`: if a new point `x` is adjacent
  to many points of a strong set `A`, then `A` contains a flag through `x`, and almost all of the
  points lie on this flag.
-/

@[expose] public section

namespace P0111

open Finset

/-! ### Estimates for the numbers -/

/-- What remains of the weight of a point on `m` lines is more than the price of `t` edges to points
on the same lines if `t ≤ 4 * N (m + 1)`. -/
theorem mul_θ_lt' {m t : ℕ} (ht : t ≤ 4 * N (m + 1)) :
    t * θ (m + 1) < a - ∑ i ∈ Icc 1 m, c i := by
  have h₁ := sq_N_mul_ε_le m.succ_ne_zero
  have h₂ := sum_c_lt (m + 1)
  rw [sum_Icc_succ_top (by omega)] at h₂
  have h₃ := θ_le_two_mul_ε (m + 1)
  have h₄ : (t : ℝ) ≤ 4 * N (m + 1) := by exact_mod_cast ht
  have h₅ : (1 : ℝ) ≤ N (m + 1) := by exact_mod_cast N_pos (m + 1)
  have h₆ := ε_pos (m + 1)
  have h₇ := c_pos (m + 1)
  have h₈ : (t : ℝ) * θ (m + 1) ≤ 8 * ((N (m + 1) : ℝ) ^ 2 * ε (m + 1)) :=
    calc (t : ℝ) * θ (m + 1) ≤ 4 * N (m + 1) * (2 * ε (m + 1)) :=
          mul_le_mul h₄ h₃ (θ_pos _).le (by positivity)
      _ ≤ 8 * ((N (m + 1) : ℝ) ^ 2 * ε (m + 1)) := by nlinarith [mul_pos (one_pos.trans_le h₅) h₆]
  linarith

theorem four_mul_θ_lt (m : ℕ) : 4 * θ (m + 1) < a - ∑ i ∈ Icc 1 m, c i := by
  have := mul_θ_lt' (m := m) (t := 4) (by have := N_pos (m + 1); omega)
  exact_mod_cast this

theorem four_le_N_mul_θ (m : ℕ) : 4 ≤ N (m + 1) * θ m := by
  have h₁ : 2 ^ ((expo m).2 + 2) ≤ N (m + 1) := by
    refine Nat.pow_le_pow_right two_pos ?_
    rw [expo_succ_fst]
    exact Nat.lt_two_pow_self.le.trans (Nat.le_add_left _ _)
  have h₂ : (2 : ℝ) ^ ((expo m).2 + 2) ≤ N (m + 1) := by exact_mod_cast h₁
  have h₃ : (2 : ℝ) ^ ((expo m).2 + 2) * θ m = 4 := by
    rw [θ, pow_add, mul_right_comm, ← mul_pow]
    norm_num
  rw [← h₃]
  exact mul_le_mul_of_nonneg_right h₂ (θ_pos m).le

theorem two_le_N_mul_ε (m : ℕ) : 2 ≤ N (m + 1) * ε m := by
  have h₁ := four_le_N_mul_θ m
  have h₂ := mul_le_mul_of_nonneg_left (θ_le_two_mul_ε m) (Nat.cast_nonneg (α := ℝ) (N (m + 1)))
  linarith

theorem four_pow_mul_N_lt (m : ℕ) : 4 ^ (m + 1) * N m < N (m + 1) := by
  have h₁ := two_mul_le_expo_snd m
  have h₂ : (expo m).2 + 2 < 2 ^ ((expo m).2 + 2) := Nat.lt_two_pow_self
  rw [N, N, show 4 = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, expo_succ_fst]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- What is left of the weight of a point on `m` lines tends to zero. -/
theorem exists_sub_sum_c_le (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ m' ≥ m, a - ∑ i ∈ Icc 1 m', c i < r := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < r / 2 by positivity)
    (show (1 / 4 : ℝ) < 1 by norm_num)
  refine ⟨max m n, le_max_left _ _, ?_⟩
  have h₁ := lt_sum_c (max m n)
  have h₂ := c_le (max m n)
  have h₃ : (1 / 4 : ℝ) ^ (max m n) ≤ (1 / 4) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right m n)
  have h₄ : (3 : ℝ) / 4 ^ (max m n) = 3 * (1 / 4) ^ (max m n) := by
    rw [one_div, inv_pow, div_eq_mul_inv]
  linarith

/-! ### The cost of a point -/

namespace Str

variable {Ω : Type*} {S : Str Ω}

/-- What the point `v` pays for the lines and the edges in the finite set `X`. -/
noncomputable def cost (S : Str Ω) (X : Finset Ω) (v : Ω) : ℝ :=
  S.load X v + ∑ y ∈ X, S.price X v y

theorem price_nonneg {X : Finset Ω} {v : Ω} (h : S.load X v ≤ a) (y : Ω) : 0 ≤ S.price X v y := by
  unfold price
  split_ifs
  exacts [sub_nonneg.2 (support_lt h).le, le_rfl]

variable [DecidableEq Ω]

theorem δ_insert_eq_cost {X : Finset Ω} {v : Ω} (hv : v ∉ X) (h0 : S.lev v = 0) :
    S.δ (insert v X) = S.δ X + (a - S.cost X v) := by
  rw [δ_insert_point hv h0, cost]
  ring

/-- A point outside a strong set `A` can pay for the lines and the edges in `A`. -/
theorem Good.cost_lt {V : Set Ω} (hV : S.Good V) {A : Finset Ω} (hA : S.StrongIn V (A : Set Ω))
    {v : Ω} (hv : v ∈ V) (hvA : v ∉ A) (h0 : S.lev v = 0) : S.cost A v < a := by
  have hcl : S.ClosedIn V ({v} : Finset Ω) := by
    rw [coe_singleton]
    exact closedIn_singleton hv
  obtain ⟨Z₁, hZ₁, hZ₁'⟩ := hV.exists_closed (A ∪ {v}) (by
    rw [coe_union]
    exact Set.union_subset hA.subset hcl.subset)
  obtain ⟨Z, h₁, -, h₂, h₃⟩ := exists_closed_le hV.sparse_four (thin_union hA.closed hcl) hZ₁' hZ₁
  have h₄ : ¬ (Z : Set Ω) ⊆ A := fun h => hvA (mem_coe.1 (h (mem_coe.2 (h₁ (by simp)))))
  have h₅ := hA.δ_lt h₂ (Y := A) (Set.inter_eq_right.2
    (coe_subset.2 (subset_union_left.trans h₁))).symm h₄
  have h₆ : A ∪ {v} = insert v A := by rw [union_comm, insert_eq]
  rw [h₆, δ_insert_eq_cost hvA h0] at h₃
  linarith

end Str

/-! ### One new line -/

namespace Str

variable {Ω : Type*} {S : Str Ω} [DecidableEq Ω] {V : Finset Ω} {l : Ω}

/-- A finite set `V` is strong in the set with one more line `l` if at most one point of `V` lies
on `l`. -/
theorem strongIn_insert_line (hl : l ∉ V) (h0 : S.lev l ≠ 0) (h : #(S.ptsOn V l) ≤ 1) :
    S.StrongIn (insert l V : Finset Ω) (V : Set Ω) := by
  have hN := two_le_N h0
  have hcl : S.ClosedIn (insert l V : Finset Ω) (V : Set Ω) := by
    refine closedIn_coe_iff.2 ⟨coe_subset.2 (subset_insert l V), fun l' hl' hlV => ?_,
      fun x hx hxV => ?_⟩
    · obtain rfl | hl' := mem_insert.1 (mem_coe.1 hl')
      exacts [by omega, absurd hl' hlV]
    · obtain rfl | hx := mem_insert.1 (mem_coe.1 hx)
      exacts [(load_of_lev_ne h0 V).trans_le a_pos.le, absurd hx hxV]
  refine ⟨hcl, fun X hX hXV => ?_⟩
  refine δ_lt_of_lines ⟨cut_subset X V, fun h' => hXV fun x hx => (mem_cut.1 (h' hx)).2⟩
    fun l' hl' hl'' => ?_
  obtain rfl : l' = l := (mem_insert.1 (mem_coe.1 (hX.subset (mem_coe.2 hl')))).resolve_right
    fun h' => hl'' (mem_cut.2 ⟨hl', mem_coe.2 h'⟩)
  exact ⟨h0, (card_le_card (ptsOn_mono (fun x hx => mem_coe.1 (mem_cut.1 hx).2) l')).trans_lt
    (by omega)⟩

/-- A finite good set remains good if one adds a line with at most one point of the set. -/
theorem good_insert_line (hV : S.Good (V : Set Ω)) (hl : l ∉ V) (h0 : S.lev l ≠ 0)
    (h : #(S.ptsOn V l) ≤ 1) : S.Good (insert l V : Finset Ω) := by
  have hst := strongIn_insert_line hl h0 h
  have hmem : ∀ y ∈ ((insert l V : Finset Ω) : Set Ω), y ≠ l → y ∈ (V : Set Ω) :=
    fun y hy hyl => (mem_insert.1 (mem_coe.1 hy)).resolve_left hyl
  refine ⟨fun F A hF hA => ?_, fun X hX => ?_, fun X hX =>
    ⟨insert l V, coe_subset.1 hX, closedIn_self _⟩⟩
  · have h₁ := hV.sparse (F.erase l) (A.erase l)
      (fun y hy => hmem y (hF (mem_of_mem_erase (mem_coe.1 hy))) (ne_of_mem_erase (mem_coe.1 hy)))
      fun y hy => hmem y (hA (mem_of_mem_erase (mem_coe.1 hy))) (ne_of_mem_erase (mem_coe.1 hy))
    have h₂ : ∑ x ∈ A, max (S.load F x - a) 0 = ∑ x ∈ A.erase l, max (S.load F x - a) 0 := by
      refine (sum_subset (erase_subset l A) fun x hx hx' => ?_).symm
      obtain rfl : x = l := by
        by_contra hne
        exact hx' (mem_erase.2 ⟨hne, hx⟩)
      rw [load_of_lev_ne h0]
      exact max_eq_right (by linarith [a_pos])
    rw [h₂]
    by_cases hlF : l ∈ F
    · have h₃ : ∀ x, S.load F x = S.inc x l + S.load (F.erase l) x := fun x =>
        (add_sum_erase F _ hlF).symm
      have h₄ : ∑ x ∈ A.erase l, S.inc x l ≤ c (S.lev l) := by
        rw [sum_inc]
        have h₅ : #(S.ptsOn (A.erase l) l) ≤ 1 := (card_le_card (ptsOn_mono (fun y hy =>
          mem_coe.1 (hmem y (hA (mem_of_mem_erase hy)) (ne_of_mem_erase hy))) l)).trans h
        have h₆ : (#(S.ptsOn (A.erase l) l) : ℝ) ≤ 1 := by exact_mod_cast h₅
        exact mul_le_of_le_one_left (c_pos _).le h₆
      have h₅ : ∑ x ∈ A.erase l, max (S.load F x - a) 0 ≤
          ∑ x ∈ A.erase l, (S.inc x l + max (S.load (F.erase l) x - a) 0) :=
        sum_le_sum fun x _ => by
          rw [h₃ x]
          refine max_le ?_ (add_nonneg (S.inc_nonneg x l) (le_max_right _ _))
          linarith [le_max_left (S.load (F.erase l) x - a) 0]
      rw [sum_add_distrib] at h₅
      have h₆ : S.cap l = N (S.lev l) * c (S.lev l) := ite_eq_right h0
      have h₇ : c (S.lev l) ≤ S.cap l := by
        rw [h₆]
        exact le_mul_of_one_le_left (c_pos _).le (by exact_mod_cast N_pos (S.lev l))
      have h₈ := c_pos (S.lev l)
      rw [← add_sum_erase F _ hlF]
      linarith
    · rwa [erase_eq_of_notMem hlF] at h₁
  · have h₁ : S.ClosedIn (V : Set Ω) (cut X V : Finset Ω) := by
      rw [coe_cut]
      exact hX.inter_right (coe_subset.2 (subset_insert l V))
    have h₂ : S.pts X = S.pts (cut X V) := by
      ext x
      rw [mem_pts, mem_pts, mem_cut]
      refine ⟨fun hx => ⟨⟨hx.1, hmem x (hX.subset (mem_coe.2 hx.1)) ?_⟩, hx.2⟩,
        fun hx => ⟨hx.1.1, hx.2⟩⟩
      rintro rfl
      exact h0 hx.2
    rw [h₂]
    exact (hV.low _ h₁).trans (hst.δ_cut_le hX)

/-- The structure `S` with one more line `none` of level `i`, which passes only through the point
`z`. -/
def addLine (S : Str Ω) {i : ℕ} (hi : i ≠ 0) {z : Ω} (hz : S.lev z = 0) : Str (Option Ω) where
  lev x := x.elim i S.lev
  I x l := match x, l with
    | some x, some l => S.I x l
    | some x, none => x = z
    | none, _ => False
  R x y := match x, y with
    | some x, some y => S.R x y
    | _, _ => False
  I_left := by
    rintro (_ | x) (_ | l) h
    exacts [h.elim, h.elim, h ▸ hz, S.I_left h]
  I_right := by
    rintro (_ | x) (_ | l) h
    exacts [h.elim, h.elim, hi, S.I_right h]
  R_left := by
    rintro (_ | x) (_ | y) h
    exacts [h.elim, h.elim, h.elim, S.R_left h]
  R_symm := by
    rintro (_ | x) (_ | y) h
    exacts [h.elim, h.elim, h.elim, S.R_symm h]
  R_irrefl := by
    rintro (_ | x) h
    exacts [h, S.R_irrefl x h]

end Str

open Str in
/-- **Every point of a rich structure lies on lines of all levels.** -/
theorem Rich.exists_line {S : Str ℕ} (hS : Rich S) {z : ℕ} (hz : S.lev z = 0) {i : ℕ}
    (hi : i ≠ 0) : ∃ l, S.lev l = i ∧ S.I z l := by
  classical
  set H := S.hull Set.univ {z} with hH
  have hst := hS.good.strongIn_hull (X := {z}) (Set.subset_univ _)
  have hzH : z ∈ H := hS.good.subset_hull (Set.subset_univ _) (mem_singleton_self z)
  set T := S.addLine hi hz
  have hiso : ∀ U, IsoOn S T some U := fun U =>
    ⟨(Option.some_injective ℕ).injOn, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl,
      fun _ _ _ _ => Iff.rfl⟩
  set H' : Finset (Option ℕ) := H.image some with hH'
  have hcoe : (H' : Set (Option ℕ)) = some '' (H : Set ℕ) := coe_image
  have hnone : (none : Option ℕ) ∉ H' := by simp [hH']
  have h0 : T.lev none ≠ 0 := hi
  have hcard : #(T.ptsOn H' none) ≤ 1 := by
    refine card_le_one.2 fun x hx y hy => ?_
    have key : ∀ x ∈ T.ptsOn H' none, x = some z := by
      rintro (_ | x) hx
      exacts [((mem_ptsOn.1 hx).2 : False).elim, congrArg some (mem_ptsOn.1 hx).2]
    rw [key x hx, key y hy]
  have hgood : T.Good (H' : Set (Option ℕ)) := by
    rw [hcoe]
    exact ((hiso _).good_image subset_rfl).2 (hS.good.mono hst.closed)
  have hg : IsoOn T S (fun x => x.getD 0) (H' : Set (Option ℕ)) := by
    rw [hcoe]
    exact (hiso _).of_comp (IsoOn.refl S _)
  have hgH : (fun x : Option ℕ => x.getD 0) '' (H' : Set (Option ℕ)) = H := by
    rw [hcoe, ← Set.image_comp]
    exact Set.image_id _
  obtain ⟨h, h₁, h₂, -⟩ := hS.extend' (good_insert_line hgood hnone h0 hcard)
    (strongIn_insert_line hnone h0 hcard) hg (by rwa [hgH])
  have hzH' : (some z : Option ℕ) ∈ H' := mem_image_of_mem _ hzH
  have hn : (none : Option ℕ) ∈ ((insert none H' : Finset (Option ℕ)) : Set (Option ℕ)) :=
    mem_coe.2 (mem_insert_self _ _)
  refine ⟨h none, h₁.lev _ hn, ?_⟩
  have := h₁.inc _ (mem_coe.2 (mem_insert_of_mem hzH')) _ hn
  rw [h₂ _ (mem_coe.2 hzH')] at this
  exact this.2 rfl

/-! ### Flags -/

namespace Str

variable {Ω : Type*}

/-- The lines `L i` with `i ∈ I` form a **flag**: for every `i ∈ I` the line `L i` has level `i`. -/
def IsFlag (S : Str Ω) (I : Finset ℕ) (L : ℕ → Ω) : Prop := ∀ i ∈ I, i ≠ 0 ∧ S.lev (L i) = i

/-- The point `x` lies on all lines of the flag. -/
def OnFlag (S : Str Ω) (I : Finset ℕ) (L : ℕ → Ω) (x : Ω) : Prop :=
  S.lev x = 0 ∧ ∀ i ∈ I, S.I x (L i)

variable {S : Str Ω} {I J : Finset ℕ} {L L' : ℕ → Ω}

theorem IsFlag.mono (h : S.IsFlag I L) (hJ : J ⊆ I) : S.IsFlag J L := fun i hi => h i (hJ hi)

theorem OnFlag.mono {x : Ω} (h : S.OnFlag I L x) (hJ : J ⊆ I) : S.OnFlag J L x :=
  ⟨h.1, fun i hi => h.2 i (hJ hi)⟩

theorem OnFlag.congr {x : Ω} (h : S.OnFlag I L x) (hL : ∀ i ∈ I, L i = L' i) : S.OnFlag I L' x :=
  ⟨h.1, fun i hi => hL i hi ▸ h.2 i hi⟩

theorem IsFlag.congr (h : S.IsFlag I L) (hL : ∀ i ∈ I, L i = L' i) : S.IsFlag I L' :=
  fun i hi => ⟨(h i hi).1, hL i hi ▸ (h i hi).2⟩

theorem IsFlag.injOn (h : S.IsFlag I L) : Set.InjOn L I := fun i hi j hj e => by
  rw [← (h i hi).2, ← (h j hj).2, e]

variable [DecidableEq Ω]

theorem IsFlag.injOn_lev (h : S.IsFlag I L) : Set.InjOn S.lev (I.image L : Finset Ω) := by
  intro x hx y hy e
  obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hy)
  rw [(h i hi).2, (h j hj).2] at e
  rw [e]

theorem IsFlag.lev_ne (h : S.IsFlag I L) {l : Ω} (hl : l ∈ I.image L) : S.lev l ≠ 0 := by
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
  rw [(h i hi).2]
  exact (h i hi).1

theorem IsFlag.sum_image (h : S.IsFlag I L) (g : ℕ → ℝ) :
    ∑ l ∈ I.image L, g (S.lev l) = ∑ i ∈ I, g i := by
  rw [Finset.sum_image h.injOn]
  exact sum_congr rfl fun i hi => by rw [(h i hi).2]

/-- A point on a flag has at least the load of the lines in the flag. -/
theorem OnFlag.sum_le_load {x : Ω} (hx : S.OnFlag I L x) (h : S.IsFlag I L) {F : Finset Ω}
    (hF : ∀ i ∈ I, L i ∈ F) : ∑ i ∈ I, c i ≤ S.load F x := by
  rw [← h.sum_image c]
  refine (sum_le_sum fun l hl => ?_).trans
    (load_mono (fun l hl => ?_ : I.image L ⊆ F) x)
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
    exact (inc_eq (hx.2 i hi)).ge
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
    exact hF i hi

/-- The load of a point on a flag in the presence of one more line through the point. -/
theorem OnFlag.sum_add_le_load {x : Ω} (hx : S.OnFlag I L x) (h : S.IsFlag I L) {F : Finset Ω}
    (hF : ∀ i ∈ I, L i ∈ F) {l : Ω} (hl : l ∈ F) (hxl : S.I x l) (hlI : ∀ i ∈ I, L i ≠ l) :
    ∑ i ∈ I, c i + c (S.lev l) ≤ S.load F x := by
  have h₁ : ∑ i ∈ I, c i ≤ S.load (F.erase l) x :=
    hx.sum_le_load h fun i hi => mem_erase.2 ⟨hlI i hi, hF i hi⟩
  rw [load, ← add_sum_erase F _ hl, inc_eq hxl, add_comm]
  exact add_le_add_right h₁ _

/-! ### Flags in good sets -/

variable {V : Set Ω} {m : ℕ}

/-- **Different flags have few points in common.** Let two flags with the levels `1, …, m` be given.
If `N (m + 1)` points lie on both of them, then they are equal. -/
theorem Good.flag_unique (hV : S.Good V) (hL : S.IsFlag (Icc 1 m) L) (hL' : S.IsFlag (Icc 1 m) L')
    (hLV : ∀ i ∈ Icc 1 m, L i ∈ V) (hLV' : ∀ i ∈ Icc 1 m, L' i ∈ V) {T : Finset Ω}
    (hT : (T : Set Ω) ⊆ V) (h : ∀ x ∈ T, S.OnFlag (Icc 1 m) L x ∧ S.OnFlag (Icc 1 m) L' x)
    (hcard : N (m + 1) ≤ #T) : ∀ i ∈ Icc 1 m, L i = L' i := by
  by_contra! hne
  obtain ⟨j, hj, hne⟩ := hne
  have hjm := mem_Icc.1 hj
  set F := insert (L' j) ((Icc 1 m).image L) with hF
  have hlj : S.lev (L' j) = j := (hL' j hj).2
  have hjF : L' j ∉ (Icc 1 m).image L := fun h' => by
    obtain ⟨i, hi, e⟩ := mem_image.1 h'
    have : i = j := by rw [← (hL i hi).2, e, hlj]
    exact hne (this ▸ e)
  have hsum := lt_sum_c m
  have hcm := c_pos m
  have hload : ∀ x ∈ T, c m / 2 ≤ max (S.load F x - a) 0 := fun x hx => by
    have h₁ := (h x hx).1.sum_add_le_load hL (F := F)
      (fun i hi => mem_insert_of_mem (mem_image_of_mem L hi)) (mem_insert_self _ _)
      ((h x hx).2.2 j hj) fun i hi e => hjF (e ▸ mem_image_of_mem L hi)
    rw [hlj] at h₁
    have h₂ : c m ≤ c j := c_anti hjm.2
    exact le_max_of_le_left (by linarith)
  have h₁ := hV.sparse F T (fun l hl => by
    obtain rfl | hl := mem_insert.1 (mem_coe.1 hl)
    · exact hLV' j hj
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
      exact hLV i hi) hT
  have h₂ : (#T : ℝ) * (c m / 2) ≤ ∑ x ∈ T, max (S.load F x - a) 0 := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum T _ _ hload
  -- the capacities
  have hcap : ∀ i ∈ Icc 1 m, ∀ l, S.lev l = i → S.cap l ≤ N m * c i := fun i hi l hl => by
    have h₃ := mem_Icc.1 hi
    rw [cap, hl, ite_eq_right (by omega)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast N_mono h₃.2) (c_pos i).le
  have h₃ : ∑ l ∈ F, S.cap l ≤ 2 * N m := by
    rw [hF, sum_insert hjF, sum_image hL.injOn]
    have h₄ : ∑ i ∈ Icc 1 m, S.cap (L i) ≤ N m * ∑ i ∈ Icc 1 m, c i := by
      rw [mul_sum]
      exact sum_le_sum fun i hi => hcap i hi _ (hL i hi).2
    have h₅ := hcap j hj _ hlj
    have h₆ : c j ≤ 1 := c_le_one (by omega)
    have h₇ : (0 : ℝ) < N m := by exact_mod_cast N_pos m
    have h₈ : ∑ i ∈ Icc 1 m, c i ≤ 1 := ((sum_c_lt m).trans a_lt_one).le
    nlinarith
  -- so there are not enough points
  have h₄ : (#T : ℝ) * c m ≤ 8 * N m := by linarith
  have h₅ := le_c m
  have h₆ : (0 : ℝ) < 4 ^ m := by positivity
  have h₇ : (#T : ℝ) * 2 ≤ 8 * N m * 4 ^ m := by
    have h₈ : (#T : ℝ) * (2 / 4 ^ m) ≤ 8 * N m :=
      (mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg _)).trans h₄
    rw [mul_div_assoc', div_le_iff₀ h₆] at h₈
    exact h₈
  have h₈ : #T * 2 ≤ 8 * N m * 4 ^ m := by exact_mod_cast h₇
  have h₉ := four_pow_mul_N_lt m
  rw [pow_succ] at h₉
  nlinarith

/-- Let `x` be a point outside a strong set `A` that lies on a flag `L` in `A` with the levels
`1, …, n`, let `m ≤ n`, and let `u ∈ A` be a neighbour of `x`. If `u` does not lie on all lines of
the flag with the levels `1, …, m`, then the edge costs at least `ε m / 2`. -/
theorem le_price_of_notOnFlag {A : Finset Ω} {x u : Ω} {n : ℕ} (hl : S.load A x ≤ a)
    (hL : S.IsFlag (Icc 1 n) L) (hLA : ∀ i ∈ Icc 1 n, L i ∈ A) (hx : S.OnFlag (Icc 1 n) L x)
    (hmn : m ≤ n) (hxu : S.R x u) (hu : ¬ S.OnFlag (Icc 1 m) L u) :
    ε m / 2 ≤ S.price A x u := by
  obtain ⟨k, hk, hk'⟩ := exists_support_le (y := u) hl
  have hkm : k + 1 ≤ m := by
    by_contra! hkm
    refine hu ⟨S.R_left (S.R_symm hxu), fun i hi => ?_⟩
    have him := mem_Icc.1 hi
    obtain ⟨l, hlA, hli, hxl, hul⟩ := hk i (mem_Icc.2 ⟨him.1, by omega⟩)
    have hin : i ∈ Icc 1 n := mem_Icc.2 ⟨him.1, him.2.trans hmn⟩
    suffices e : L i = l from e ▸ hul
    by_contra hne
    have h₁ := hx.sum_add_le_load hL hLA hlA hxl fun j hj e => hne <| by
      have : j = i := by rw [← (hL j hj).2, e, hli]
      rw [← this, e]
    have h₂ := lt_sum_c n
    have h₃ : c n ≤ c (S.lev l) := c_anti (by omega)
    have h₄ := c_pos n
    linarith
  rw [price, ite_eq_left hxu]
  have := ε_anti hkm
  linarith

/-- **Few exceptions.** Let `x` be a point outside a strong set `A` that lies on a flag `L` in `A`
with the levels `1, …, n`, let `m ≤ n`, and let `K ⊆ A` be a set of neighbours of `x`. Then only few
points of `K` do not lie on all lines of the flag with the levels `1, …, m`. -/
theorem Good.card_notOnFlag_lt (hV : S.Good V) {A : Finset Ω} (hA : S.StrongIn V (A : Set Ω))
    {x : Ω} (hxV : x ∈ V) (hxA : x ∉ A) {n : ℕ} (hL : S.IsFlag (Icc 1 n) L)
    (hLA : ∀ i ∈ Icc 1 n, L i ∈ A) (hx : S.OnFlag (Icc 1 n) L x) (hmn : m ≤ n) {K : Finset Ω}
    (hK : K ⊆ A) (hxK : ∀ u ∈ K, S.R x u ∧ ¬ S.OnFlag (Icc 1 m) L u) :
    #K * (ε m / 2) < a - ∑ i ∈ Icc 1 n, c i := by
  have h₁ := hV.cost_lt hA hxV hxA hx.1
  have hl : S.load A x ≤ a := (closedIn_coe_iff.1 hA.closed).2.2 x hxV hxA
  have h₂ := hx.sum_le_load hL hLA
  have h₃ : (#K : ℝ) * (ε m / 2) ≤ ∑ u ∈ K, S.price A x u := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum K _ _ fun u hu =>
      le_price_of_notOnFlag hl hL hLA hx hmn (hxK u hu).1 (hxK u hu).2
  have h₄ : ∑ u ∈ K, S.price A x u ≤ ∑ u ∈ A, S.price A x u :=
    sum_le_sum_of_subset_of_nonneg hK fun u _ _ => price_nonneg hl u
  rw [cost] at h₁
  linarith

/-- **A point with many neighbours lies on a flag.** Let `x` be a point outside a strong set `A`
that is adjacent to all points in `K ⊆ A`. If `K` has at least `2 / ε m` elements, then `x` lies on
a flag in `A` with the levels `1, …, m`. -/
theorem Good.exists_flag [Nonempty Ω] (hV : S.Good V) {A : Finset Ω}
    (hA : S.StrongIn V (A : Set Ω)) {x : Ω} (hxV : x ∈ V) (hxA : x ∉ A) {K : Finset Ω} (hK : K ⊆ A)
    (hxK : ∀ u ∈ K, S.R x u) (hx0 : S.lev x = 0) (hcard : 2 ≤ #K * ε m) :
    ∃ L : ℕ → Ω, S.IsFlag (Icc 1 m) L ∧ (∀ i ∈ Icc 1 m, L i ∈ A) ∧ S.OnFlag (Icc 1 m) L x := by
  have h₁ := hV.cost_lt hA hxV hxA hx0
  have hl : S.load A x ≤ a := (closedIn_coe_iff.1 hA.closed).2.2 x hxV hxA
  obtain ⟨u, hu, hlt⟩ : ∃ u ∈ K, S.price A x u < ε m / 2 := by
    by_contra! h
    have h₃ : (#K : ℝ) * (ε m / 2) ≤ ∑ u ∈ K, S.price A x u := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum K _ _ h
    have h₄ : ∑ u ∈ K, S.price A x u ≤ ∑ u ∈ A, S.price A x u :=
      sum_le_sum_of_subset_of_nonneg hK fun u _ _ => price_nonneg hl u
    rw [cost] at h₁
    linarith [S.load_nonneg A x, a_lt_one]
  obtain ⟨k, hk, hk'⟩ := exists_support_le (y := u) hl
  have hkm : m ≤ k := by
    by_contra! hkm
    have := ε_anti (show k + 1 ≤ m from hkm)
    rw [price, ite_eq_left (hxK u hu)] at hlt
    linarith
  choose! L hL using hk
  have hmem : ∀ i ∈ Icc 1 m, i ∈ Icc 1 k := fun i hi =>
    mem_Icc.2 ⟨(mem_Icc.1 hi).1, (mem_Icc.1 hi).2.trans hkm⟩
  refine ⟨L, fun i hi => ⟨?_, (hL i (hmem i hi)).2.1⟩, fun i hi => (hL i (hmem i hi)).1, hx0,
    fun i hi => (hL i (hmem i hi)).2.2.1⟩
  have := (mem_Icc.1 hi).1
  omega

end Str

end P0111
