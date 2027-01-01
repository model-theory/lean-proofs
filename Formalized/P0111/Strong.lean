module

public import Formalized.P0111.Gap

/-!
# P0111: strong sets and hulls

Strong sets are defined by `δ (X ∩ A) < δ X` for finite closed sets `X` that are not contained in
`A`. So it is easy to see that intersections and unions of increasing sequences of strong sets are
strong, and that strong subsets of strong sets are strong. In a good set `V` every finite set `X` is
contained in a least strong set, its hull `S.hull V X`. The hull is finite, and its predimension
`S.dim V X` is the least predimension of a finite closed set that contains `X`.

* `Str.Good.strongIn_of_forall_lt`: for finite sets the definition agrees with the usual one.
* `Str.Good.gain_load`: if the finite closed set `X` is not contained in the strong set `A`, then
  `δ X - δ (X ∩ A)` is also at least half of the prices that points of `X \ A` pay for lines of `A`
  that are missing in `X`.
* `Str.Good.exists_least`: some finite closed set that contains `X` has the least predimension.
* `Str.exists_bound`: a bound for the size of the hull and for the levels of its elements that does
  not depend on the structure.
-/

@[expose] public section

namespace P0111

open Finset

/-! ### Traces of finite sets -/

section Cut

variable {Ω : Type*} {X Y : Finset Ω} {A B : Set Ω}

theorem cut_subset (X : Finset Ω) (A : Set Ω) : cut X A ⊆ X := fun _ h => (mem_cut.1 h).1

theorem coe_cut_subset (X : Finset Ω) (A : Set Ω) : (cut X A : Set Ω) ⊆ A :=
  fun _ h => (mem_cut.1 h).2

theorem subset_cut (h : X ⊆ Y) (hA : (X : Set Ω) ⊆ A) : X ⊆ cut Y A :=
  fun _ hx => mem_cut.2 ⟨h hx, hA hx⟩

theorem cut_eq_self (h : (X : Set Ω) ⊆ A) : cut X A = X :=
  (cut_subset X A).antisymm (subset_cut subset_rfl h)

theorem cut_cut (X : Finset Ω) (A B : Set Ω) : cut (cut X A) B = cut X (A ∩ B) := by
  ext
  simp [and_assoc]

theorem eq_cut (h : (Y : Set Ω) = ↑X ∩ A) : Y = cut X A :=
  coe_injective (h.trans (coe_cut X A).symm)

end Cut

namespace Str

variable {Ω : Type*} {S : Str Ω} {V V' A B : Set Ω}

/-- The trace of a finite closed set on a closed set is closed. -/
theorem closedIn_cut {X : Finset Ω} (hX : S.ClosedIn V X) (hA : S.ClosedIn V A) :
    S.ClosedIn V (cut X A) := by
  rw [coe_cut]
  exact hX.inter hA

theorem ptsOn_subset_pts (S : Str Ω) (X : Finset Ω) (l : Ω) : S.ptsOn X l ⊆ S.pts X :=
  fun _ hx => mem_pts.2 ⟨(mem_ptsOn.1 hx).1, S.I_left (mem_ptsOn.1 hx).2⟩

/-! ### Strong sets -/

theorem StrongIn.subset (hA : S.StrongIn V A) : A ⊆ V := hA.closed.subset

theorem strongIn_self (V : Set Ω) : S.StrongIn V V :=
  ⟨closedIn_self V, fun _ hX h => absurd hX.subset h⟩

/-- The trace on a strong set does not have a larger predimension. -/
theorem StrongIn.δ_cut_le (hA : S.StrongIn V A) {X : Finset Ω} (hX : S.ClosedIn V X) :
    S.δ (cut X A) ≤ S.δ X := by
  by_cases h : (X : Set Ω) ⊆ A
  · rw [cut_eq_self h]
  · exact (hA.gain X hX h).le

theorem StrongIn.δ_lt (hA : S.StrongIn V A) {X Y : Finset Ω} (hX : S.ClosedIn V X)
    (hY : (Y : Set Ω) = ↑X ∩ A) (h : ¬ (X : Set Ω) ⊆ A) : S.δ Y < S.δ X :=
  eq_cut hY ▸ hA.gain X hX h

theorem StrongIn.inter (hA : S.StrongIn V A) (hB : S.StrongIn V B) : S.StrongIn V (A ∩ B) := by
  refine ⟨hA.closed.inter hB.closed, fun X hX h => ?_⟩
  rw [← cut_cut]
  by_cases hXA : (X : Set Ω) ⊆ A
  · rw [cut_eq_self hXA]
    exact hB.gain X hX fun hXB => h (Set.subset_inter hXA hXB)
  · exact (hB.δ_cut_le (closedIn_cut hX hA.closed)).trans_lt (hA.gain X hX hXA)

theorem StrongIn.trans (hB : S.StrongIn V B) (hA : S.StrongIn B A) : S.StrongIn V A := by
  refine ⟨hB.closed.trans hA.closed, fun X hX h => ?_⟩
  have hXB : S.ClosedIn B (cut X B) :=
    (closedIn_cut hX hB.closed).mono (coe_cut_subset X B) hB.subset
  have hcut : cut (cut X B) A = cut X A := by
    rw [cut_cut, Set.inter_eq_right.2 hA.subset]
  by_cases h' : (X : Set Ω) ⊆ B
  · rw [cut_eq_self h'] at hXB
    exact hA.gain X hXB h
  · exact hcut ▸ (hA.δ_cut_le hXB).trans_lt (hB.gain X hX h')

/-- A strong subset of `V` is strong in every closed subset of `V` that contains it. -/
theorem StrongIn.mono (hA : S.StrongIn V A) (hV' : S.ClosedIn V V') (h : A ⊆ V') :
    S.StrongIn V' A :=
  ⟨hA.closed.mono h hV'.subset, fun X hX => hA.gain X (hV'.trans hX)⟩

/-- The union of an increasing sequence of strong sets is strong. -/
theorem strongIn_iUnion {U : ℕ → Set Ω} (hU : Monotone U) (h : ∀ n, S.StrongIn V (U n)) :
    S.StrongIn V (⋃ n, U n) := by
  refine ⟨closedIn_iUnion hU fun n => (h n).closed, fun X hX hXU => ?_⟩
  obtain ⟨n, hn⟩ := hU.directed_le.exists_mem_subset_of_finset_subset_biUnion
    (coe_cut_subset X (⋃ n, U n))
  have hcut : cut X (⋃ n, U n) = cut X (U n) :=
    (subset_cut (cut_subset _ _) hn).antisymm fun x hx =>
      mem_cut.2 ⟨(mem_cut.1 hx).1, Set.mem_iUnion.2 ⟨n, (mem_cut.1 hx).2⟩⟩
  rw [hcut]
  exact (h n).gain X hX fun hXn => hXU (hXn.trans (Set.subset_iUnion U n))

/-! ### Good sets -/

namespace Good

/-- Closed subsets of good sets are good. -/
theorem mono (hV : S.Good V) (hV' : S.ClosedIn V V') : S.Good V' := by
  refine ⟨hV.sparse.mono le_rfl hV'.subset, fun X hX => hV.low X (hV'.trans hX), fun X hX => ?_⟩
  obtain ⟨Z, hXZ, hZ⟩ := hV.exists_closed X (hX.trans hV'.subset)
  exact ⟨cut Z V', subset_cut hXZ hX,
    (closedIn_cut hZ hV').mono (coe_cut_subset Z V') hV'.subset⟩

theorem sparse_four (hV : S.Good V) : S.Sparse 4 V := hV.sparse.mono (by norm_num) subset_rfl

theorem δ_nonneg (hV : S.Good V) {X : Finset Ω} (hX : S.ClosedIn V X) : 0 ≤ S.δ X :=
  (f_nonneg _).trans (hV.low X hX)

/-- Submodularity in a good set. -/
theorem submodular [DecidableEq Ω] (hV : S.Good V) {X Y : Finset Ω} (hX : S.ClosedIn V X)
    (hY : S.ClosedIn V Y) : ∃ Z : Finset Ω, X ∪ Y ⊆ Z ∧ S.ClosedIn V Z ∧
      S.δ Z + S.δ (X ∩ Y) + S.loss X Y ≤ S.δ X + S.δ Y := by
  obtain ⟨Z₁, h, hZ₁⟩ := hV.exists_closed (X ∪ Y) (by
    rw [coe_union]
    exact Set.union_subset hX.subset hY.subset)
  obtain ⟨Z, h₁, -, h₂, h₃⟩ := Str.submodular hV.sparse_four hX hY hZ₁ h
  exact ⟨Z, h₁, h₂, h₃⟩

/-- For finite sets the usual definition of strong sets is equivalent. -/
theorem strongIn_of_forall_lt (hV : S.Good V) {A : Finset Ω} (hA : S.ClosedIn V A)
    (h : ∀ X : Finset Ω, S.ClosedIn V X → A ⊂ X → S.δ A < S.δ X) : S.StrongIn V A := by
  classical
  refine ⟨hA, fun X hX hXA => ?_⟩
  obtain ⟨Z, hZ, hZc, hle⟩ := hV.submodular hX hA
  have hcut : cut X (A : Set Ω) = X ∩ A := by
    ext
    simp
  have hlt := h Z hZc ⟨subset_union_right.trans hZ, fun hZA =>
    hXA (coe_subset.2 ((subset_union_left.trans hZ).trans hZA))⟩
  rw [hcut]
  linarith [S.loss_nonneg X A]

theorem strongIn_empty (hV : S.Good V) : S.StrongIn V ∅ := by
  refine ⟨closedIn_empty V, fun X hX h => ?_⟩
  have h0 : S.δ (∅ : Finset Ω) = 0 := by simp [δ]
  have hcut : cut X (∅ : Set Ω) = ∅ := by
    ext
    simp
  have hne : (∅ : Finset Ω) ⊂ X :=
    empty_ssubset.2 (ne_empty_iff_nonempty.1 fun h' => h (by simp [h']))
  rw [hcut]
  refine lt_of_le_of_ne (h0 ▸ hV.δ_nonneg hX) (δ_ne ?_ hne)
  rw [coe_empty]
  exact closedIn_empty _

/-! ### Hulls -/

variable {X Y : Finset Ω}

/-- Among the finite closed sets that contain `X` there is one with the least predimension. -/
theorem exists_least (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) : ∃ X₀ : Finset Ω, X ⊆ X₀ ∧
    S.ClosedIn V X₀ ∧ ∀ Y : Finset Ω, X ⊆ Y → S.ClosedIn V Y → S.δ X₀ ≤ S.δ Y := by
  obtain ⟨X₁, hX₁, hX₁c⟩ := hV.exists_closed X hX
  obtain ⟨P, hP⟩ := exists_lt_f (S.δ X₁)
  obtain ⟨T, hT, hTv⟩ := finite_values P (max P (X.sup S.lev)) (S.δ X₁)
  let D : Set (Finset Ω) := {Y | X ⊆ Y ∧ S.ClosedIn V Y ∧ S.δ Y ≤ S.δ X₁ ∧ S.δ Y ∈ T}
  have hred : ∀ Y : Finset Ω, X ⊆ Y → S.ClosedIn V Y → S.δ Y ≤ S.δ X₁ →
      ∃ Y' ∈ D, S.δ Y' ≤ S.δ Y := by
    intro Y hXY hY hle
    obtain ⟨Y', h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_reduced hY hXY
    have hle' : S.δ Y' ≤ S.δ Y := by
      by_cases h : Y' = Y
      · rw [h]
      · exact (h₅ h).le
    have hp : #(S.pts Y') < P := by
      by_contra hcon
      exact absurd ((f_mono (not_lt.1 hcon)).trans ((hV.low Y' h₃).trans (hle'.trans hle)))
        (not_le.2 hP)
    refine ⟨Y', ⟨h₂, h₃, hle'.trans hle,
      hTv S Y' hp.le (fun l hl => ?_) (hV.δ_nonneg h₃) (hle'.trans hle)⟩, hle'⟩
    by_cases hlX : l ∈ X
    · exact (le_sup (f := S.lev) hlX).trans (le_max_right _ _)
    by_cases hl0 : S.lev l = 0
    · rw [hl0]
      exact Nat.zero_le _
    exact (((lt_N _).le.trans (h₆ l hl hlX hl0)).trans
      ((card_le_card (S.ptsOn_subset_pts Y' l)).trans hp.le)).trans (le_max_left _ _)
  obtain ⟨Y₁, hY₁, -⟩ := hred X₁ hX₁ hX₁c le_rfl
  obtain ⟨_, ⟨X₀, hX₀, rfl⟩, hmin⟩ := Set.exists_min_image (S.δ '' D) id
    (hT.subset (Set.image_subset_iff.2 fun Y hY => hY.2.2.2)) ⟨_, Y₁, hY₁, rfl⟩
  refine ⟨X₀, hX₀.1, hX₀.2.1, fun Y hXY hY => ?_⟩
  by_cases hle : S.δ Y ≤ S.δ X₁
  · obtain ⟨Y', hY', h⟩ := hred Y hXY hY hle
    exact (hmin _ ⟨Y', hY', rfl⟩).trans h
  · exact hX₀.2.2.1.trans (not_le.1 hle).le

/-- The set with the least predimension is strong, and it is contained in every strong set that
contains `X`. -/
theorem exists_least_strong (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) : ∃ X₀ : Finset Ω, X ⊆ X₀ ∧
    S.StrongIn V X₀ ∧ (∀ B : Set Ω, ↑X ⊆ B → S.StrongIn V B → ↑X₀ ⊆ B) ∧
      ∀ Y : Finset Ω, X ⊆ Y → S.ClosedIn V Y → S.δ X₀ ≤ S.δ Y := by
  obtain ⟨X₀, h₁, h₂, h₃⟩ := hV.exists_least hX
  refine ⟨X₀, h₁, hV.strongIn_of_forall_lt h₂ fun Y hY hlt => ?_, fun B hB hBs => ?_, h₃⟩
  · exact lt_of_le_of_ne (h₃ Y (h₁.trans hlt.1) hY)
      (δ_ne (h₂.mono (coe_subset.2 hlt.1) hY.subset) hlt)
  · by_contra hcon
    exact absurd (h₃ (cut X₀ B) (subset_cut h₁ hB) (closedIn_cut h₂ hBs.closed))
      (not_le.2 (hBs.gain X₀ h₂ hcon))

/-- The hull of `X` is the least strong set that contains `X`. -/
theorem hull_spec (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) : X ⊆ S.hull V X ∧
    S.StrongIn V (S.hull V X) ∧
      ∀ B : Set Ω, ↑X ⊆ B → S.StrongIn V B → ↑(S.hull V X) ⊆ B := by
  have h : ∃ A : Finset Ω, X ⊆ A ∧ S.StrongIn V A ∧
      ∀ B : Set Ω, ↑X ⊆ B → S.StrongIn V B → ↑A ⊆ B := by
    obtain ⟨X₀, h₁, h₂, h₃, -⟩ := hV.exists_least_strong hX
    exact ⟨X₀, h₁, h₂, h₃⟩
  rw [hull, dite_eq_left h]
  exact h.choose_spec

theorem subset_hull (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) : X ⊆ S.hull V X :=
  (hV.hull_spec hX).1

theorem strongIn_hull (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) : S.StrongIn V (S.hull V X) :=
  (hV.hull_spec hX).2.1

theorem hull_subset (hV : S.Good V) (hA : S.StrongIn V A) (hX : (X : Set Ω) ⊆ A) :
    (S.hull V X : Set Ω) ⊆ A := (hV.hull_spec (hX.trans hA.subset)).2.2 A hX hA

theorem hull_mono (hV : S.Good V) (hY : (Y : Set Ω) ⊆ V) (h : X ⊆ Y) :
    S.hull V X ⊆ S.hull V Y :=
  coe_subset.1 (hV.hull_subset (hV.strongIn_hull hY) (coe_subset.2 (h.trans (hV.subset_hull hY))))

/-- The dimension is the least predimension of a finite closed set that contains `X`. -/
theorem dim_le (hV : S.Good V) (hY : S.ClosedIn V Y) (h : X ⊆ Y) : S.dim V X ≤ S.δ Y := by
  have hX : (X : Set Ω) ⊆ V := (coe_subset.2 h).trans hY.subset
  obtain ⟨X₀, h₁, h₂, -, h₃⟩ := hV.exists_least_strong hX
  have hle := (hV.strongIn_hull hX).δ_cut_le h₂.closed
  rw [(subset_cut (coe_subset.1 (hV.hull_subset h₂ (coe_subset.2 h₁))) subset_rfl).antisymm'
    (coe_subset.1 (coe_cut_subset _ _))] at hle
  exact hle.trans (h₃ Y h hY)

theorem dim_mono (hV : S.Good V) (hY : (Y : Set Ω) ⊆ V) (h : X ⊆ Y) : S.dim V X ≤ S.dim V Y :=
  hV.dim_le (hV.strongIn_hull hY).closed (h.trans (hV.subset_hull hY))

/-- Let `A` be strong, and let `F` be a finite subset of `A` that is disjoint from the finite closed
set `X`. The points of `X \ A` pay for the lines in `F`, and the difference between `δ X` and
`δ (X ∩ A)` is at least half of these prices. -/
theorem gain_load [DecidableEq Ω] (hV : S.Good V) (hA : S.StrongIn V A) (hX : S.ClosedIn V X)
    {F : Finset Ω} (hF : (F : Set Ω) ⊆ A) (hFX : Disjoint F X) :
    S.δ (cut X A) + S.incs (X \ cut X A) F / 2 ≤ S.δ X := by
  have hsub : ((cut X A ∪ F : Finset Ω) : Set Ω) ⊆ A := by
    rw [coe_union]
    exact Set.union_subset (coe_cut_subset X A) hF
  have hsubV := hsub.trans hA.subset
  set A₀ := S.hull V (cut X A ∪ F)
  have h₁ : (A₀ : Set Ω) ⊆ A := hV.hull_subset hA hsub
  have h₂ : cut X A ∪ F ⊆ A₀ := hV.subset_hull hsubV
  have h₃ : S.StrongIn V A₀ := hV.strongIn_hull hsubV
  have h₄ : X ∩ A₀ = cut X A := by
    ext z
    rw [mem_inter, mem_cut]
    exact ⟨fun h => ⟨h.1, h₁ h.2⟩, fun h => ⟨h.1, h₂ (mem_union_left _ (mem_cut.2 h))⟩⟩
  obtain ⟨Z, hZ, hZc, hle⟩ := hV.submodular hX h₃.closed
  have h₅ : S.δ A₀ ≤ S.δ Z := by
    have h := h₃.δ_cut_le hZc
    rwa [(coe_subset.1 (coe_cut_subset Z A₀)).antisymm
      (subset_cut (subset_union_right.trans hZ) subset_rfl)] at h
  have h₆ : S.incs (X \ cut X A) F ≤ S.incs (X \ A₀) (A₀ \ X) := by
    rw [← h₄, sdiff_inter_self_left]
    exact sum_le_sum fun x _ =>
      load_mono (subset_sdiff.2 ⟨subset_union_right.trans h₂, hFX⟩) x
  have h₇ : 0 ≤ ∑ x ∈ X \ A₀, ∑ y ∈ A₀ \ X, max (S.price (X ∪ A₀) x y) 0 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_right _ _
  rw [h₄, loss] at hle
  linarith [S.incs_nonneg (A₀ \ X) (X \ A₀)]

/-- The dimension of a finite set is at most the sum of the weights of its elements. -/
theorem dim_le_sum_weight (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) :
    S.dim V X ≤ ∑ x ∈ X, S.weight x := by
  classical
  induction X using Finset.induction_on with
  | empty =>
    have h : S.ClosedIn V ((∅ : Finset Ω) : Set Ω) := by
      rw [coe_empty]
      exact closedIn_empty V
    simpa [δ] using hV.dim_le h subset_rfl
  | insert x X hx ih =>
    rw [coe_insert, Set.insert_subset_iff] at hX
    have hH := (hV.strongIn_hull hX.2).closed
    have hxc : S.ClosedIn V (({x} : Finset Ω) : Set Ω) := by
      rw [coe_singleton]
      exact closedIn_singleton hX.1
    obtain ⟨Z, hZ, hZc, hle⟩ := hV.submodular hH hxc
    have h₁ : S.dim V (insert x X) ≤ S.δ Z :=
      hV.dim_le hZc (insert_subset (hZ (mem_union_right _ (mem_singleton_self x)))
        ((hV.subset_hull hX.2).trans (subset_union_left.trans hZ)))
    have h₂ : 0 ≤ S.δ (S.hull V X ∩ {x}) := hV.δ_nonneg (by
      rw [coe_inter]
      exact hH.inter hxc)
    have h₃ : S.δ {x} = S.weight x := by
      have h : ¬ S.I x x := fun h => S.I_right h (S.I_left h)
      simp [δ, load, price, inc, h, S.R_irrefl x]
    have h₄ := ih hX.2
    rw [dim] at h₄
    rw [sum_insert hx]
    linarith [S.loss_nonneg (S.hull V X) {x}]

/-- Outside of `X`, the hull of `X` contains only lines through many of its points. -/
theorem le_card_ptsOn_hull (hV : S.Good V) (hX : (X : Set Ω) ⊆ V) {l : Ω} (hl : l ∈ S.hull V X)
    (hlX : l ∉ X) (h0 : S.lev l ≠ 0) : N (S.lev l) ≤ #(S.ptsOn (S.hull V X) l) := by
  obtain ⟨H, h₁, h₂, h₃, -, h₄, h₅⟩ :=
    exists_reduced (hV.strongIn_hull hX).closed (hV.subset_hull hX)
  have h : H = S.hull V X := by
    by_contra hne
    exact absurd (hV.dim_le h₃ h₂) (not_le.2 (h₄ hne))
  rw [h] at h₅
  exact h₅ l hl hlX h0

end Good

/-- A bound for the number of elements of a hull and for their levels. -/
theorem exists_bound (n : ℕ) : ∃ K : ℕ, ∀ {Ω : Type*} (S : Str Ω) (V : Set Ω) (X : Finset Ω),
    S.Good V → (X : Set Ω) ⊆ V → #X ≤ n → (∀ x ∈ X, S.lev x ≤ n) →
      #(S.hull V X) ≤ K ∧ ∀ x ∈ S.hull V X, S.lev x ≤ K := by
  let w : ℝ := a + ∑ i ∈ range (n + 1), b i
  have hb : ∀ i ≤ n, b i ≤ w := fun i hi =>
    (single_le_sum (fun j _ => (b_pos j).le) (mem_range.2 (Nat.lt_succ_of_le hi))).trans
      (le_add_of_nonneg_left a_pos.le)
  have ha : a ≤ w := le_add_of_nonneg_right (sum_nonneg fun j _ => (b_pos j).le)
  have hw : 0 ≤ w := a_pos.le.trans ha
  obtain ⟨P, hP⟩ := exists_lt_f (n * w)
  refine ⟨P + n + ⌈4 * (P + n * w) / c P⌉₊, fun S V X hV hX hn hXl => ?_⟩
  classical
  set H := S.hull V X
  have hXH : X ⊆ H := hV.subset_hull hX
  have hHc : S.ClosedIn V H := (hV.strongIn_hull hX).closed
  have hcard : (#X : ℝ) * w ≤ n * w := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hw
  have hδ : S.δ H ≤ n * w := by
    refine (hV.dim_le_sum_weight hX).trans (le_trans ?_ hcard)
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    unfold weight
    split_ifs
    exacts [ha, hb _ (hXl x hx)]
  have hp : #(S.pts H) < P := by
    by_contra hcon
    exact absurd ((f_mono (not_lt.1 hcon)).trans ((hV.low H hHc).trans hδ)) (not_le.2 hP)
  have hheavy : ∀ l ∈ H, l ∉ X → S.lev l ≠ 0 → N (S.lev l) ≤ #(S.ptsOn H l) :=
    fun l hl hlX h0 => hV.le_card_ptsOn_hull hX hl hlX h0
  have hlev : ∀ l ∈ H, l ∉ X → S.lev l ≠ 0 → S.lev l < P := fun l hl hlX h0 =>
    ((lt_N _).trans_le (hheavy l hl hlX h0)).trans_le
      ((card_le_card (S.ptsOn_subset_pts H l)).trans hp.le)
  refine ⟨?_, fun l hl => ?_⟩
  · have h₁ := δ_le_of_heavy (hV.sparse_four.mono le_rfl hHc.subset) hXH hheavy
    have h₂ : ∑ l ∈ X with S.lev l ≠ 0, b (S.lev l) ≤ n * w := by
      refine le_trans ?_ hcard
      rw [← nsmul_eq_mul]
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (b_pos _).le).trans
        (sum_le_card_nsmul _ _ _ fun x hx => hb _ (hXl x hx))
    have h₃ : (#{l ∈ H | l ∉ X ∧ S.lev l ≠ 0} : ℝ) * c P ≤
        ∑ l ∈ H with l ∉ X ∧ S.lev l ≠ 0, c (S.lev l) := by
      rw [← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun l hl => ?_
      obtain ⟨h, h', h''⟩ := mem_filter.1 hl
      exact c_anti (hlev l h h' h'').le
    have h₄ : #{l ∈ H | l ∉ X ∧ S.lev l ≠ 0} ≤ ⌈4 * (P + n * w) / c P⌉₊ := by
      refine Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil (4 * (P + n * w) / c P)))
      rw [le_div_iff₀ (c_pos P)]
      have hp' : (#(S.pts H) : ℝ) ≤ P := Nat.cast_le.2 hp.le
      linarith [hV.δ_nonneg hHc]
    have h₅ : H ⊆ S.pts H ∪ X ∪ {l ∈ H | l ∉ X ∧ S.lev l ≠ 0} := fun l hl => by
      by_cases hlX : l ∈ X
      · exact mem_union_left _ (mem_union_right _ hlX)
      by_cases h0 : S.lev l = 0
      · exact mem_union_left _ (mem_union_left _ (mem_pts.2 ⟨hl, h0⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨hl, hlX, h0⟩)
    calc #H ≤ #(S.pts H ∪ X ∪ {l ∈ H | l ∉ X ∧ S.lev l ≠ 0}) := card_le_card h₅
      _ ≤ #(S.pts H ∪ X) + #{l ∈ H | l ∉ X ∧ S.lev l ≠ 0} := card_union_le _ _
      _ ≤ #(S.pts H) + #X + #{l ∈ H | l ∉ X ∧ S.lev l ≠ 0} :=
        Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ P + n + ⌈4 * (P + n * w) / c P⌉₊ := by omega
  · by_cases hlX : l ∈ X
    · have := hXl l hlX
      omega
    by_cases h0 : S.lev l = 0
    · omega
    · have := hlev l hl hlX h0
      omega

end Str

end P0111
