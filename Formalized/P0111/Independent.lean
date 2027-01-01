module

public import Formalized.P0111.Row

/-!
# P0111: independence over an infinite set

Let a row of a tree be given (`P0111.Row`). Let `D` be the union of the hulls of
`e 0, …, e (m - 1)`, let `A` be the union of the hulls of `x, e 0, …, e (m - 1)`, and let `B` be the
union of the hulls of `e 0, …, e (m - 1), y`. This file shows that `A` and `B` are independent over
`D` in the following sense.

* `A ∩ B = D`, and `A ∪ B` is strong.
* No point of one of the sets `A \ D` and `B \ D` lies on a line of the other one.
* Every edge between `A \ D` and `B \ D` is fully supported by `D`.

The reason is that the dimension of `x` over `e 0, …, e (m - 1)` is never negative. So its decrease
from `m` to `m + 1` is arbitrarily small for suitable large `m`. Since `y` and `e m` are conjugate
over `x, e 0, …, e (m - 1)`, this decrease is a bound for what is lost in the inequality of
submodularity for the hulls of `x, e 0, …, e (m - 1)` and of `e 0, …, e (m - 1), y`. Each violation
of one of the properties would cost a fixed positive amount for all large `m`.
-/

@[expose] public section

namespace P0111

open Finset Str

variable {S : Str ℕ} {α β : Type} [Fintype α] [Fintype β] {φ : (α → ℕ) → (β → ℕ) → Prop} {k : ℕ}

/-- The union of the hulls of an increasing sequence of finite sets is strong. -/
theorem strongIn_hulls (hS : Rich S) {X : ℕ → Finset ℕ} (hX : Monotone X) :
    S.StrongIn Set.univ (hulls S X) :=
  strongIn_iUnion (fun _ _ h => coe_subset.2 (monotone_hull hS hX h)) fun _ =>
    hS.good.strongIn_hull (Set.subset_univ _)

namespace Row

/-- The union of the hulls of the first members of the sequence. -/
noncomputable def D (r : Row S φ k) : Set ℕ := hulls S (init r.e)

/-- The union of the hulls of `x` and the first members of the sequence. -/
noncomputable def A (r : Row S φ k) : Set ℕ := hulls S fun m => vals r.x ∪ init r.e m

/-- The union of the hulls of the first members of the sequence and `y`. -/
noncomputable def B (r : Row S φ k) : Set ℕ := hulls S fun m => init r.e m ∪ vals r.y

/-- The hull of `x` and the first `m` members of the sequence. -/
noncomputable def Q (r : Row S φ k) (m : ℕ) : Finset ℕ := S.hull Set.univ (vals r.x ∪ init r.e m)

/-- The hull of the first `m` members of the sequence and `y`. -/
noncomputable def R (r : Row S φ k) (m : ℕ) : Finset ℕ := S.hull Set.univ (init r.e m ∪ vals r.y)

theorem monotone_x (r : Row S φ k) : Monotone fun m => vals r.x ∪ init r.e m := fun _ _ h =>
  union_subset_union_right (init_mono r.e h)

theorem monotone_y (r : Row S φ k) : Monotone fun m => init r.e m ∪ vals r.y := fun _ _ h =>
  union_subset_union_left (init_mono r.e h)

theorem strongIn_D (hS : Rich S) (r : Row S φ k) : S.StrongIn Set.univ r.D :=
  strongIn_hulls hS (init_mono r.e)

theorem strongIn_A (hS : Rich S) (r : Row S φ k) : S.StrongIn Set.univ r.A :=
  strongIn_hulls hS r.monotone_x

theorem strongIn_B (hS : Rich S) (r : Row S φ k) : S.StrongIn Set.univ r.B :=
  strongIn_hulls hS r.monotone_y

theorem D_subset_A (hS : Rich S) (r : Row S φ k) : r.D ⊆ r.A := fun _ hz => by
  obtain ⟨m, hm⟩ := mem_hulls.1 hz
  exact mem_hulls.2 ⟨m, hS.good.hull_mono (Set.subset_univ _) subset_union_right hm⟩

theorem D_subset_B (hS : Rich S) (r : Row S φ k) : r.D ⊆ r.B := fun _ hz => by
  obtain ⟨m, hm⟩ := mem_hulls.1 hz
  exact mem_hulls.2 ⟨m, hS.good.hull_mono (Set.subset_univ _) subset_union_left hm⟩

/-- The automorphism that maps `y` to `e m` maps the sets with `y` to sets without `y`. -/
theorem exists_image (hS : Rich S) (r : Row S φ k) (m : ℕ) :
    ∃ g ∈ S.autFix (r.Q m : Set ℕ), (init r.e m ∪ vals r.y).image g = init r.e (m + 1) ∧
      (vals r.x ∪ init r.e m ∪ vals r.y).image g = vals r.x ∪ init r.e (m + 1) := by
  obtain ⟨g, hg, hy⟩ := r.conj m
  have hsub := hS.good.subset_hull (Set.subset_univ ((vals r.x ∪ init r.e m : Finset ℕ) : Set ℕ))
  have hx : (vals r.x).image g = vals r.x := vals_image fun i =>
    apply_of_mem_autFix hg (hsub (mem_union_left _ (mem_vals.2 ⟨i, rfl⟩)))
  have he : (init r.e m).image g = init r.e m := init_image fun j hj i =>
    apply_of_mem_autFix hg (hsub (mem_union_right _ (mem_init.2 ⟨j, hj, i, rfl⟩)))
  refine ⟨g, hg, ?_, ?_⟩
  · rw [image_union, he, vals_image hy, ← init_succ]
  · rw [image_union, image_union, hx, he, vals_image hy, union_assoc, ← init_succ]

theorem mem_D_of_mem (hS : Rich S) (r : Row S φ k) {z : ℕ} (hA : z ∈ r.A) (hB : z ∈ r.B) :
    z ∈ r.D := by
  obtain ⟨m₁, h₁⟩ := mem_hulls.1 hA
  obtain ⟨m₂, h₂⟩ := mem_hulls.1 hB
  have h₁ := monotone_hull hS r.monotone_x (le_max_left m₁ m₂) h₁
  have h₂ := monotone_hull hS r.monotone_y (le_max_right m₁ m₂) h₂
  obtain ⟨g, hg, h, -⟩ := r.exists_image hS (max m₁ m₂)
  refine mem_hulls.2 ⟨max m₁ m₂ + 1, ?_⟩
  rw [← h, hull_image_perm hS.good hg, ← apply_of_mem_autFix hg (mem_coe.2 h₁)]
  exact mem_image_of_mem g h₂

/-- **Small defects.** The inequality of submodularity for the hull with `x` and the hull with `y`
is almost an equality for suitable large `m`. -/
theorem exists_small_defect (hS : Rich S) (r : Row S φ k) {ρ : ℝ} (hρ : 0 < ρ) (m₀ : ℕ) :
    ∃ m ≥ m₀, ∀ Z : Finset ℕ, S.ClosedIn Set.univ (Z : Set ℕ) → r.Q m ∪ r.R m ⊆ Z →
      S.δ (r.Q m) + S.δ (r.R m) ≤ S.δ (r.Q m ∩ r.R m) + S.δ Z + ρ := by
  by_contra! h
  have huniv : ∀ X : Finset ℕ, (X : Set ℕ) ⊆ Set.univ := fun X => Set.subset_univ _
  -- the dimension of `x` over the first members of the sequence
  set t : ℕ → ℝ := fun m =>
    S.dim Set.univ (vals r.x ∪ init r.e m) - S.dim Set.univ (init r.e m) with ht
  have ht0 : ∀ m, 0 ≤ t m := fun m =>
    sub_nonneg.2 (hS.good.dim_mono (huniv _) subset_union_right)
  have hstep : ∀ m ≥ m₀, t (m + 1) ≤ t m - ρ := by
    intro m hm
    obtain ⟨Z, hZ, hsub, hlt⟩ := h m hm
    obtain ⟨g, hg, h₁, h₂⟩ := r.exists_image hS m
    have e₁ : S.δ (r.R m) = S.dim Set.univ (init r.e (m + 1)) := by
      rw [← h₁, dim_image_perm hS.good hg]
      rfl
    have e₂ : S.dim Set.univ (vals r.x ∪ init r.e (m + 1)) ≤ S.δ Z := by
      rw [← h₂, dim_image_perm hS.good hg]
      refine hS.good.dim_le hZ (union_subset ?_ ?_)
      · exact (hS.good.subset_hull (huniv _)).trans (subset_union_left.trans hsub)
      · exact (subset_union_right.trans (hS.good.subset_hull (huniv _))).trans
          (subset_union_right.trans hsub)
    have e₃ : S.dim Set.univ (init r.e m) ≤ S.δ (r.Q m ∩ r.R m) := by
      refine hS.good.dim_le ?_ (subset_inter ?_ ?_)
      · rw [coe_inter]
        exact (hS.good.strongIn_hull (huniv _)).closed.inter
          (hS.good.strongIn_hull (huniv _)).closed
      · exact subset_union_right.trans (hS.good.subset_hull (huniv _))
      · exact subset_union_left.trans (hS.good.subset_hull (huniv _))
    have e₄ : S.δ (r.Q m) = S.dim Set.univ (vals r.x ∪ init r.e m) := rfl
    simp only [ht]
    linarith
  have hsum : ∀ n : ℕ, t (m₀ + n) ≤ t m₀ - n * ρ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hstep (m₀ + n) (Nat.le_add_right _ _)
      rw [← add_assoc]
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (t m₀ / ρ)
  have h₁ := hsum n
  have h₂ := ht0 (m₀ + n)
  rw [div_lt_iff₀ hρ] at hn
  linarith

/-- A fixed loss in the inequality of submodularity for all large `m` is impossible. -/
theorem false_of_loss (hS : Rich S) (r : Row S φ k) {κ : ℝ} (hκ : 0 < κ) {m₀ : ℕ}
    (h : ∀ m ≥ m₀, ∃ Z : Finset ℕ, S.ClosedIn Set.univ (Z : Set ℕ) ∧ r.Q m ∪ r.R m ⊆ Z ∧
      S.δ Z + S.δ (r.Q m ∩ r.R m) + κ ≤ S.δ (r.Q m) + S.δ (r.R m)) : False := by
  obtain ⟨m, hm, hd⟩ := r.exists_small_defect hS (half_pos hκ) m₀
  obtain ⟨Z, hZ, hsub, hle⟩ := h m hm
  linarith [hd Z hZ hsub]

theorem closedIn_Q (hS : Rich S) (r : Row S φ k) (m : ℕ) :
    S.ClosedIn Set.univ (r.Q m : Set ℕ) :=
  (hS.good.strongIn_hull (Set.subset_univ _)).closed

theorem closedIn_R (hS : Rich S) (r : Row S φ k) (m : ℕ) :
    S.ClosedIn Set.univ (r.R m : Set ℕ) :=
  (hS.good.strongIn_hull (Set.subset_univ _)).closed

theorem Q_subset (r : Row S φ k) (m : ℕ) : (r.Q m : Set ℕ) ⊆ r.A := fun _ hz => mem_hulls.2 ⟨m, hz⟩

theorem R_subset (r : Row S φ k) (m : ℕ) : (r.R m : Set ℕ) ⊆ r.B := fun _ hz => mem_hulls.2 ⟨m, hz⟩

/-- A finite subset of `A ∪ B` is contained in the finite sets for all large `m`. -/
theorem exists_subset (hS : Rich S) (r : Row S φ k) {T : Finset ℕ}
    (hT : (T : Set ℕ) ⊆ r.A ∪ r.B) : ∃ m₀, ∀ m ≥ m₀, T ⊆ r.Q m ∪ r.R m := by
  obtain ⟨m₁, h₁⟩ := exists_subset_hull hS r.monotone_x (Y := cut T r.A)
    (by rw [coe_cut]; exact Set.inter_subset_right)
  obtain ⟨m₂, h₂⟩ := exists_subset_hull hS r.monotone_y (Y := cut T r.B)
    (by rw [coe_cut]; exact Set.inter_subset_right)
  refine ⟨max m₁ m₂, fun m hm z hz => ?_⟩
  rcases hT (mem_coe.2 hz) with h | h
  · exact mem_union_left _ (h₁ m ((le_max_left _ _).trans hm) (mem_cut.2 ⟨hz, h⟩))
  · exact mem_union_right _ (h₂ m ((le_max_right _ _).trans hm) (mem_cut.2 ⟨hz, h⟩))

/-- An element of `A \ D` and an element of `B \ D` belong to exactly one of the finite sets for all
large `m`. -/
theorem exists_mem_sdiff (hS : Rich S) (r : Row S φ k) {z w : ℕ} (hz : z ∈ r.A) (hz' : z ∉ r.D)
    (hw : w ∈ r.B) (hw' : w ∉ r.D) :
    ∃ m₀, ∀ m ≥ m₀, z ∈ r.Q m \ r.R m ∧ w ∈ r.R m \ r.Q m := by
  obtain ⟨m₁, h₁⟩ := mem_hulls.1 hz
  obtain ⟨m₂, h₂⟩ := mem_hulls.1 hw
  refine ⟨max m₁ m₂, fun m hm => ⟨mem_sdiff.2 ⟨?_, fun h => ?_⟩, mem_sdiff.2 ⟨?_, fun h => ?_⟩⟩⟩
  · exact monotone_hull hS r.monotone_x ((le_max_left _ _).trans hm) h₁
  · exact hz' (r.mem_D_of_mem hS hz (r.R_subset m h))
  · exact monotone_hull hS r.monotone_y ((le_max_right _ _).trans hm) h₂
  · exact hw' (r.mem_D_of_mem hS (r.Q_subset m h) hw)

/-- There are no incidences between `A \ D` and `B \ D`. -/
theorem mem_D_of_inc (hS : Rich S) (r : Row S φ k) {z l : ℕ} (h : S.I z l) :
    (z ∈ r.A → l ∈ r.B → z ∈ r.D ∨ l ∈ r.D) ∧ (z ∈ r.B → l ∈ r.A → z ∈ r.D ∨ l ∈ r.D) := by
  have hc : 0 < c (S.lev l) / 2 := half_pos (c_pos _)
  constructor <;> intro hz hl <;> by_contra! hD
  · obtain ⟨m₀, hm₀⟩ := r.exists_mem_sdiff hS hz hD.1 hl hD.2
    refine r.false_of_loss hS hc (m₀ := m₀) fun m hm => ?_
    obtain ⟨Z, h₁, h₂, h₃⟩ := hS.good.submodular (r.closedIn_Q hS m) (r.closedIn_R hS m)
    exact ⟨Z, h₂, h₁, by linarith [le_loss_of_inc h (.inl (hm₀ m hm))]⟩
  · obtain ⟨m₀, hm₀⟩ := r.exists_mem_sdiff hS hl hD.2 hz hD.1
    refine r.false_of_loss hS hc (m₀ := m₀) fun m hm => ?_
    obtain ⟨Z, h₁, h₂, h₃⟩ := hS.good.submodular (r.closedIn_Q hS m) (r.closedIn_R hS m)
    exact ⟨Z, h₂, h₁, by linarith [le_loss_of_inc h (.inr (hm₀ m hm).symm)]⟩

/-- Every edge between `A \ D` and `B \ D` is fully supported by `D`. -/
theorem fullySupported (hS : Rich S) (r : Row S φ k) {z w : ℕ} (hz : z ∈ r.A) (hz' : z ∉ r.D)
    (hw : w ∈ r.B) (hw' : w ∉ r.D) (h : S.R z w) : S.FullySupported r.D z w := by
  classical
  intro i hi
  by_contra! hno
  obtain ⟨m₀, hm₀⟩ := r.exists_mem_sdiff hS hz hz' hw hw'
  refine r.false_of_loss hS (half_pos (ε_pos i)) (m₀ := m₀) fun m hm => ?_
  obtain ⟨Z, h₁, h₂, h₃⟩ := hS.good.submodular (r.closedIn_Q hS m) (r.closedIn_R hS m)
  refine ⟨Z, h₂, h₁, ?_⟩
  have hloss := le_loss_of_adj (hm₀ m hm).1 (hm₀ m hm).2 h
  -- all lines through both points belong to `D`
  have hD : ∀ l ∈ r.Q m ∪ r.R m, S.I z l → S.I w l → l ∈ r.D := by
    intro l hl hzl hwl
    rcases mem_union.1 hl with hl | hl
    · exact (((r.mem_D_of_inc hS hwl).2 hw (r.Q_subset m hl)).resolve_left hw')
    · exact (((r.mem_D_of_inc hS hzl).1 hz (r.R_subset m hl)).resolve_left hz')
  have hsupp : S.support (r.Q m ∪ r.R m) z w = S.support (cut (r.Q m ∪ r.R m) r.D) z w := by
    unfold support
    refine (sum_subset (filter_subset _ _) fun l hl hl' => ?_).symm
    refine ite_eq_right ?_
    rintro ⟨h₁, h₂⟩
    exact hl' (mem_cut.2 ⟨hl, hD l hl h₁ h₂⟩)
  have hle : S.support (cut (r.Q m ∪ r.R m) r.D) z w ≤ θ 1 - ε i / 2 := by
    refine support_le_of_missing ?_ hi fun l hl hli h₁ => hno l (mem_cut.1 hl).2 hli h₁
    exact (r.strongIn_D hS).closed.point z (Set.mem_univ z) hz' _
      (by rw [coe_cut]; exact Set.inter_subset_right)
  rw [hsupp] at hloss
  linarith

/-- The union of the two sets is closed. -/
theorem closedIn_union (hS : Rich S) (r : Row S φ k) : S.ClosedIn Set.univ (r.A ∪ r.B) := by
  -- an element outside the union that is forced by a finite part costs a fixed amount
  have key : ∀ (z : ℕ) (T : Finset ℕ) (κ : ℝ), 0 < κ → z ∉ r.A ∪ r.B → (T : Set ℕ) ⊆ r.A ∪ r.B →
      (∀ W : Finset ℕ, T ⊆ W → S.Forced W z ∧ κ ≤ S.surplus W z) → False := by
    intro z T κ hκ hz hT h
    obtain ⟨m₀, hm₀⟩ := r.exists_subset hS hT
    refine r.false_of_loss hS hκ (m₀ := m₀) fun m hm => ?_
    obtain ⟨Z₁, h₁, h₂⟩ := hS.good.exists_closed (r.Q m ∪ r.R m) (Set.subset_univ _)
    obtain ⟨hf, hle⟩ := h _ (hm₀ m hm)
    have hz' : z ∉ r.Q m ∪ r.R m := fun h => hz <| (mem_union.1 h).imp
      (fun h => r.Q_subset m h) fun h => r.R_subset m h
    obtain ⟨Z, k₁, -, k₂, k₃⟩ := submodular_forced hS.good.sparse_four (r.closedIn_Q hS m)
      (r.closedIn_R hS m) h₂ h₁ (Set.mem_univ z) hz' hf
    exact ⟨Z, k₂, k₁, by linarith⟩
  refine ⟨Set.subset_univ _, fun l _ hl T hT hTl => ?_, fun x _ hx F hF => ?_⟩
  · by_contra! hcard
    obtain ⟨x, hx⟩ : T.Nonempty := card_pos.1 ((N_pos _).trans_le hcard)
    have hlev := S.I_right (hTl x hx)
    refine key l T _ (div_pos (c_pos (S.lev l)) four_pos) hl hT fun W hW => ⟨.inr ⟨hlev, ?_⟩, ?_⟩
    · exact hcard.trans (card_le_card fun x hx => mem_ptsOn.2 ⟨hW hx, hTl x hx⟩)
    · rw [surplus, ite_eq_right hlev]
  · by_contra! hload
    have hinc : ∀ l, 0 ≤ S.inc x l := fun l => by
      unfold inc
      split_ifs
      exacts [(c_pos _).le, le_rfl]
    have hlev : S.lev x = 0 := by
      by_contra hlev
      have : S.load F x = 0 := sum_eq_zero fun l _ => ite_eq_right fun h => hlev (S.I_left h)
      linarith [a_pos]
    refine key x F _ (half_pos (sub_pos.2 hload)) hx hF fun W hW => ?_
    have hle : S.load F x ≤ S.load W x := sum_le_sum_of_subset_of_nonneg hW fun l _ _ => hinc l
    refine ⟨.inl ⟨hlev, hload.trans_le hle⟩, ?_⟩
    rw [surplus, ite_eq_left hlev]
    linarith

/-- The union of the two sets is strong. -/
theorem strongIn_union (hS : Rich S) (r : Row S φ k) : S.StrongIn Set.univ (r.A ∪ r.B) := by
  have hJ := r.closedIn_union hS
  refine ⟨hJ, fun X hX hXJ => ?_⟩
  have hcut : ∀ Y : Finset ℕ, S.ClosedIn Set.univ (Y : Set ℕ) →
      S.ClosedIn Set.univ (cut Y (r.A ∪ r.B) : Set ℕ) := fun Y hY => by
    rw [coe_cut]
    exact hY.inter hJ
  have hsub : ∀ Y : Finset ℕ, cut Y (r.A ∪ r.B) ⊆ Y := fun Y z hz => (mem_cut.1 hz).1
  -- the inequality with an arbitrarily small error
  have hle : S.δ (cut X (r.A ∪ r.B)) ≤ S.δ X := by
    refine le_of_forall_pos_le_add fun ρ hρ => ?_
    obtain ⟨m₀, hm₀⟩ := r.exists_subset hS (T := cut X (r.A ∪ r.B))
      (by rw [coe_cut]; exact Set.inter_subset_right)
    obtain ⟨m, hm, hd⟩ := r.exists_small_defect hS hρ m₀
    obtain ⟨Z₀, h₁, h₂⟩ := hS.good.exists_closed (r.Q m ∪ r.R m) (Set.subset_univ _)
    have h₃ : r.Q m ∪ r.R m ⊆ cut Z₀ (r.A ∪ r.B) := fun z hz => mem_cut.2 ⟨h₁ hz,
      (mem_union.1 hz).imp (fun h => r.Q_subset m h) fun h => r.R_subset m h⟩
    obtain ⟨Z, k₁, k₂, k₃, k₄⟩ := submodular hS.good.sparse_four (r.closedIn_Q hS m)
      (r.closedIn_R hS m) (hcut Z₀ h₂) h₃
    obtain ⟨Z', l₁, l₂, l₃⟩ := hS.good.submodular hX k₃
    have hXZ : X ∩ Z = cut X (r.A ∪ r.B) := by
      ext z
      rw [mem_inter, mem_cut]
      exact ⟨fun h => ⟨h.1, (mem_cut.1 (k₂ h.2)).2⟩, fun h => ⟨h.1, k₁ (hm₀ m hm (mem_cut.2 h))⟩⟩
    have := hd Z' l₂ (k₁.trans (subset_union_right.trans l₁))
    rw [hXZ] at l₃
    linarith [S.loss_nonneg X Z, S.loss_nonneg (r.Q m) (r.R m)]
  refine lt_of_le_of_ne hle (δ_ne ((hcut X hX).mono (coe_subset.2 (hsub X)) (Set.subset_univ _)) ?_)
  refine ⟨hsub X, fun h => hXJ fun z hz => ?_⟩
  exact (mem_cut.1 (h (mem_coe.1 hz))).2

end Row

end P0111
