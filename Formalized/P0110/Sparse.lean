module

public import Formalized.P0110.Closing
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# P0110: two lemmas on sparse structures

* `P0110.PLS.sparse_union`: a structure that is the union of three closed `3`-sparse subsets is
  `9`-sparse.
* `P0110.PLS.Sparse.improve`: a `9`-sparse structure in which no closed subset has a negative
  predimension is `3`-sparse.

For the second lemma an arbitrary set has to be closed up, and it is not thin in general. So the
predimension is replaced by an upper bound `potential`, in which every line that is not neutral has
the weight `200 - 91 * k`, where `k` is the number of its points. Every step of closing up decreases
this bound, or leaves it unchanged.
-/

@[expose] public section

namespace P0110

open Finset

namespace PLS

variable {Ω : Type*} {S : PLS Ω} {V W X N F : Finset Ω} {u l : Ω}

/-- Counting incidences by points and by lines. -/
theorem sum_thru_eq_sum_ptsOn (S : PLS Ω) (N F : Finset Ω) :
    ∑ u ∈ N, #(S.thru F u) = ∑ l ∈ F, #(S.ptsOn N l) := by
  classical
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow S.I (s := N) (t := F)
  convert h using 3 <;> ext <;> simp [bipartiteAbove, bipartiteBelow]

/-- A line outside a closed set contains at most two points of the set. -/
theorem ClosedIn.card_ptsOn_le {V : Set Ω} (hX : S.ClosedIn V X) (hl : l ∈ V) (hl' : l ∉ X) :
    #(S.ptsOn X l) ≤ 2 := by
  refine (card_le_card_of_injOn S.kind (t := {.p, .q}) ?_ ?_).trans card_le_two
  · intro x hx
    have := S.I_left (mem_ptsOn.1 hx).2
    cases h : S.kind x <;> simp_all
  · intro x hx y hy h
    exact hX.eq_of_line hl hl' (mem_ptsOn.1 hx).1 (mem_ptsOn.1 hy).1 (mem_ptsOn.1 hx).2
      (mem_ptsOn.1 hy).2 h

section Cover

variable [DecidableEq Ω]

theorem sum_thru_sub_one_le {U : Finset Ω} (hU : S.ClosedIn V U) (hs : S.Sparse 3 U)
    (hF : F ⊆ V) (hl : ∀ l ∈ F, S.kind l = .line) : ∑ u ∈ U, (#(S.thru F u) - 1) ≤ 3 * #F := by
  have h₁ := hs (F ∩ U) inter_subset_right fun l h => hl l (mem_inter.1 h).1
  have h₂ : ∑ u ∈ U, #(S.thru (F \ U) u) ≤ 2 * #(F \ U) := by
    rw [sum_thru_eq_sum_ptsOn, mul_comm]
    refine (sum_le_card_nsmul _ _ 2 fun l h => ?_).trans_eq (smul_eq_mul _ _)
    rw [mem_sdiff] at h
    exact hU.card_ptsOn_le (hF h.1) h.2
  have h₃ : ∑ u ∈ U, (#(S.thru F u) - 1) ≤
      ∑ u ∈ U, (#(S.thru (F ∩ U) u) - 1) + ∑ u ∈ U, #(S.thru (F \ U) u) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    have : #(S.thru F u) ≤ #(S.thru (F ∩ U) u) + #(S.thru (F \ U) u) := by
      refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
      simp only [mem_union, mem_thru, mem_inter, mem_sdiff] at hx ⊢
      tauto
    omega
  have h₄ := card_sdiff_add_card_inter F U
  omega

/-- The union of three closed `3`-sparse subsets is `9`-sparse. -/
theorem sparse_union {U₁ U₂ U₃ : Finset Ω}
    (c₁ : S.ClosedIn ↑(U₁ ∪ U₂ ∪ U₃) U₁) (c₂ : S.ClosedIn ↑(U₁ ∪ U₂ ∪ U₃) U₂)
    (c₃ : S.ClosedIn ↑(U₁ ∪ U₂ ∪ U₃) U₃)
    (s₁ : S.Sparse 3 U₁) (s₂ : S.Sparse 3 U₂) (s₃ : S.Sparse 3 U₃) :
    S.Sparse 9 (U₁ ∪ U₂ ∪ U₃) := by
  intro F hF hl
  have h₁ := sum_thru_sub_one_le c₁ s₁ hF hl
  have h₂ := sum_thru_sub_one_le c₂ s₂ hF hl
  have h₃ := sum_thru_sub_one_le c₃ s₃ hF hl
  have h₄ := sum_union_inter (s₁ := U₁ ∪ U₂) (s₂ := U₃) (f := fun u => #(S.thru F u) - 1)
  have h₅ := sum_union_inter (s₁ := U₁) (s₂ := U₂) (f := fun u => #(S.thru F u) - 1)
  omega

end Cover

/-! ### The potential -/

open scoped Classical in
/-- The weight of the element `x` of `X` in the potential: `101` for a point, `0` for a neutral
line, and `200 - 91 * k` for any other line with `k` points in `X`. -/
noncomputable def potWeight (S : PLS Ω) (X : Finset Ω) (x : Ω) : ℤ :=
  if S.kind x = .line then (if S.Neutral X x then 0 else 200 - 91 * #(S.ptsOn X x)) else 101

/-- An upper bound for the predimension. -/
noncomputable def potential (S : PLS Ω) (X : Finset Ω) : ℤ := ∑ x ∈ X, S.potWeight X x

theorem card_incs (S : PLS Ω) (X : Finset Ω) : #(pairs S.I X) = ∑ l ∈ X, #(S.ptsOn X l) := by
  classical
  rw [← card_sigma]
  refine card_nbij' (fun e => ⟨e.2, e.1⟩) (fun s => (s.2, s.1)) ?_ ?_ (fun _ _ => rfl)
    fun _ _ => rfl
  all_goals
    rintro ⟨x, y⟩ h
    simp only [mem_coe, mem_sigma, mem_pairs, mem_ptsOn] at h ⊢
    tauto

/-- A neutral line is in no triangle. -/
theorem not_neutral_of_mem_tris {t : Ω × Ω × Ω} (ht : t ∈ S.tris X) : ¬ S.Neutral X t.2.2 := by
  rw [mem_tris] at ht
  exact fun h => h.2 _ (mem_ptsOn.2 ⟨ht.1.1, ht.2.2.1⟩) _ (mem_ptsOn.2 ⟨ht.1.2.1, ht.2.2.2⟩)
    (.inl ht.2.1)

/-- A bound for the number of triangles if the lines of all triangles belong to `F`. -/
theorem card_tris_le (hV : S.Sparse 9 V) (hX : X ⊆ V) (hF : F ⊆ X)
    (hl : ∀ l ∈ F, S.kind l = .line) (h : ∀ t ∈ S.tris X, t.2.2 ∈ F) :
    #(S.tris X) ≤ #(pairs S.R X) + 9 * ∑ l ∈ F, #(S.ptsOn X l) := by
  classical
  have h₁ : #(S.tris X) ≤ ∑ u ∈ X, ∑ v ∈ X with S.R u v, #(S.thru (S.thru F u) v) := by
    simp only [← card_sigma]
    refine card_le_card_of_injOn (fun t => ⟨t.1, t.2.1, t.2.2⟩) ?_ ?_
    · rintro ⟨x, y, z⟩ ht
      have := h _ ht
      simp only [mem_coe, mem_tris] at ht
      simp only [mem_coe, mem_sigma, mem_filter, mem_thru]
      tauto
    · rintro ⟨x, y, z⟩ - ⟨x', y', z'⟩ - he
      simp_all
  have h₂ : ∑ u ∈ X, #{v ∈ X | S.R u v} = #(pairs S.R X) := by
    rw [← card_sigma]
    refine card_nbij' (fun s => (s.1, s.2)) (fun e => ⟨e.1, e.2⟩) ?_ ?_ (fun _ _ => rfl)
      fun _ _ => rfl
    all_goals
      rintro ⟨x, y⟩ h
      simp only [mem_coe, mem_sigma, mem_pairs, mem_filter] at h ⊢
      tauto
  calc #(S.tris X) ≤ ∑ u ∈ X, ∑ v ∈ X with S.R u v, #(S.thru (S.thru F u) v) := h₁
    _ ≤ ∑ u ∈ X, (#{v ∈ X | S.R u v} + 9 * #(S.thru F u)) := by
        refine sum_le_sum fun u _ => hV.sum_thru_le ((filter_subset _ _).trans hX) ?_ ?_
        · exact fun x hx => hX (hF (mem_thru.1 hx).1)
        · exact fun x hx => hl x (mem_thru.1 hx).1
    _ = _ := by rw [sum_add_distrib, h₂, ← mul_sum, sum_thru_eq_sum_ptsOn]

/-- The potential is an upper bound for the predimension. -/
theorem δ_le_potential (hV : S.Sparse 9 V) (hX : X ⊆ V) : S.δ X ≤ S.potential X := by
  classical
  have h₁ := card_tris_le hV hX (F := X.filter fun l => S.kind l = .line ∧ ¬ S.Neutral X l)
    (filter_subset _ _) (fun l h => (mem_filter.1 h).2.1) fun t ht =>
      mem_filter.2 ⟨(mem_tris.1 ht).1.2.2, S.I_right (mem_tris.1 ht).2.2.1,
        not_neutral_of_mem_tris ht⟩
  rw [sum_filter] at h₁
  zify at h₁
  rw [δ, card_incs, potential]
  push_cast
  have h₂ : ∑ x ∈ X, (weight (S.kind x) - 100 * (#(S.ptsOn X x) : ℤ) + 9 *
      (if S.kind x = .line ∧ ¬ S.Neutral X x then (#(S.ptsOn X x) : ℤ) else 0)) ≤
        ∑ x ∈ X, S.potWeight X x := by
    refine sum_le_sum fun x _ => ?_
    rw [potWeight]
    by_cases hk : S.kind x = .line
    · by_cases hn : S.Neutral X x
      · simp [hk, hn, hn.1, weight]
      · simp only [hk, hn, weight, not_false_eq_true, and_self, ite_true, ite_false]
        linarith
    · simp only [hk, weight_of_ne hk, false_and, ite_false]
      linarith [(#(S.ptsOn X x)).cast_nonneg (α := ℤ)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at h₂
  linarith

theorem potWeight_congr {Y : Finset Ω} {x : Ω} (h : S.ptsOn X x = S.ptsOn Y x) :
    S.potWeight X x = S.potWeight Y x := by
  have hn : S.Neutral X x ↔ S.Neutral Y x := by rw [Neutral, Neutral, h]
  by_cases hY : S.Neutral Y x
  · simp only [potWeight, hY, hn.2 hY, h]
  · simp only [potWeight, hY, mt hn.1 hY, h]

variable [DecidableEq Ω]

/-- Closing up does not increase the potential. -/
theorem potential_insert_line_le (hl : l ∉ W) {u v : Ω} (hu : u ∈ W) (hv : v ∈ W) (huv : u ≠ v)
    (ha : ¬ S.Adj u v) (hul : S.I u l) (hvl : S.I v l) :
    S.potential (insert l W) ≤ S.potential W := by
  have hk := S.I_right hul
  have hpts : ∀ x, S.ptsOn (insert l W) x = S.ptsOn W x := by
    intro x
    ext y
    simp only [mem_ptsOn, mem_insert]
    refine ⟨?_, fun h => ⟨.inr h.1, h.2⟩⟩
    rintro ⟨rfl | h, h'⟩
    · exact absurd hk (S.I_left h')
    · exact ⟨h, h'⟩
  have hsub : {u, v} ⊆ S.ptsOn W l := by simp [insert_subset_iff, *]
  have h2 : 2 ≤ #(S.ptsOn W l) := (card_pair huv).symm.le.trans (card_le_card hsub)
  have hw : S.potWeight W l ≤ 0 := by
    rw [potWeight, ite_eq_left hk]
    split_ifs with hn
    · exact le_rfl
    · have : #(S.ptsOn W l) ≠ 2 := by
        intro h
        have he : S.ptsOn W l = {u, v} :=
          (eq_of_subset_of_card_le hsub (by rw [h, card_pair huv])).symm
        refine hn ⟨h, ?_⟩
        rw [he]
        simp only [mem_insert, mem_singleton]
        rintro x (rfl | rfl) y (rfl | rfl) hxy
        exacts [hxy.kind_ne rfl, ha hxy, ha hxy.symm, hxy.kind_ne rfl]
      omega
  rw [potential, sum_insert hl, potential, potWeight_congr (hpts l),
    sum_congr rfl fun x _ => potWeight_congr (hpts x)]
  linarith

theorem potential_insert_point_le (hu : u ∉ W) {l l' : Ω} (hl : l ∈ W) (hl' : l' ∈ W)
    (hll : l ≠ l') (hul : S.I u l) (hul' : S.I u l') :
    S.potential (insert u W) ≤ S.potential W := by
  classical
  have hw : ∀ x ∈ W, S.potWeight (insert u W) x ≤
      S.potWeight W x - if S.I u x then 73 else 0 := by
    intro x _
    by_cases h : S.I u x
    · have hk := S.I_right h
      have hp : S.ptsOn (insert u W) x = insert u (S.ptsOn W x) := by
        ext y
        simp only [mem_ptsOn, mem_insert]
        refine ⟨by tauto, ?_⟩
        rintro (rfl | h')
        exacts [⟨.inl rfl, h⟩, ⟨.inr h'.1, h'.2⟩]
      have hc : #(S.ptsOn (insert u W) x) = #(S.ptsOn W x) + 1 := by
        rw [hp, card_insert_of_notMem fun h => hu (mem_ptsOn.1 h).1]
      simp only [potWeight, hk, h, ite_true, Neutral, hc]
      split_ifs <;> push_cast <;> omega
    · rw [ite_eq_right h, sub_zero]
      refine (potWeight_congr ?_).le
      ext y
      simp only [mem_ptsOn, mem_insert]
      refine ⟨?_, fun h => ⟨.inr h.1, h.2⟩⟩
      rintro ⟨rfl | h', h''⟩
      exacts [absurd h'' h, ⟨h', h''⟩]
  have h2 : 2 ≤ #(W.filter fun x => S.I u x) := by
    rw [← card_pair hll]
    exact card_le_card (by simp [insert_subset_iff, *])
  have h₁ := sum_le_sum hw
  rw [sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at h₁
  rw [potential, sum_insert hu, potential]
  have h₃ : S.potWeight (insert u W) u = 101 := by simp [potWeight, S.I_left hul]
  have h₄ : (2 : ℤ) ≤ #(W.filter fun x => S.I u x) := by exact_mod_cast h2
  linarith

/-- Every subset of `V` is contained in a closed set whose potential is not larger. -/
theorem exists_closed_potential (hW : W ⊆ V) :
    ∃ Z, W ⊆ Z ∧ S.ClosedIn V Z ∧ S.potential Z ≤ S.potential W := by
  induction h : #(V \ W) using Nat.strong_induction_on generalizing W with
  | _ n ih =>
  have hcard {x : Ω} (hx : x ∈ V) (hx' : x ∉ W) : #(V \ insert x W) < n := by
    rw [← h]
    refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sdiff_subset_sdiff subset_rfl
      (subset_insert _ _), fun he => ?_⟩)
    have : x ∈ V \ insert x W := he ▸ mem_sdiff.2 ⟨hx, hx'⟩
    exact (mem_sdiff.1 this).2 (mem_insert_self _ _)
  by_cases hc : S.ClosedIn V W
  · exact ⟨W, subset_rfl, hc, le_rfl⟩
  by_cases h₁ : ∃ l ∈ V, l ∉ W ∧ ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ ¬ S.Adj u v ∧ S.I u l ∧ S.I v l
  · obtain ⟨l, hl, hl', u, hu, v, hv, huv, ha, hul, hvl⟩ := h₁
    obtain ⟨Z, hWZ, hZ, hp⟩ := ih _ (hcard hl hl') (insert_subset hl hW) rfl
    exact ⟨Z, (subset_insert _ _).trans hWZ, hZ,
      hp.trans (potential_insert_line_le hl' hu hv huv ha hul hvl)⟩
  by_cases h₂ : ∃ u ∈ V, u ∉ W ∧ ∃ l ∈ W, ∃ l' ∈ W, l ≠ l' ∧ S.I u l ∧ S.I u l'
  · obtain ⟨u, hu, hu', l, hl, l', hl', hll, hul, hul'⟩ := h₂
    obtain ⟨Z, hWZ, hZ, hp⟩ := ih _ (hcard hu hu') (insert_subset hu hW) rfl
    exact ⟨Z, (subset_insert _ _).trans hWZ, hZ,
      hp.trans (potential_insert_point_le hu' hl hl' hll hul hul')⟩
  · refine absurd ⟨coe_subset.2 hW, ?_, ?_⟩ hc
    · intro l hl u hu v hv huv ha hul hvl
      by_contra hl'
      exact h₁ ⟨l, hl, hl', u, hu, v, hv, huv, ha, hul, hvl⟩
    · intro u hu l hl l' hl' hll hul hul'
      by_contra hu'
      exact h₂ ⟨u, hu, hu', l, hl, l', hl', hll, hul, hul'⟩

/-- A `9`-sparse structure in which no closed subset has a negative predimension is `3`-sparse. -/
theorem Sparse.improve (hV : S.Sparse 9 V) (h0 : ∀ X, S.ClosedIn V X → 0 ≤ S.δ X) :
    S.Sparse 3 V := by
  classical
  intro F hF hl
  -- the points on at least two lines of `F`
  set N := V.filter fun u => 2 ≤ #(S.thru F u) with hN
  have hNk : ∀ u ∈ N, S.kind u ≠ .line := by
    intro u hu
    obtain ⟨l, hl⟩ := card_pos.1 (Nat.zero_lt_of_lt (mem_filter.1 hu).2)
    exact S.I_left (mem_thru.1 hl).2
  have hdisj : Disjoint N F := disjoint_left.2 fun x hx hx' => hNk x hx (hl x hx')
  obtain ⟨Z, hWZ, hZ, hp⟩ := exists_closed_potential (S := S)
    (union_subset (filter_subset _ _) hF : N ∪ F ⊆ V)
  have h₁ := (h0 Z hZ).trans ((δ_le_potential hV (coe_subset.1 hZ.subset)).trans hp)
  -- the number of incidences
  have h₂ : ∑ l ∈ F, #(S.ptsOn N l) = #N + ∑ u ∈ V, (#(S.thru F u) - 1) := by
    rw [← sum_thru_eq_sum_ptsOn, ← sum_filter_add_sum_filter_not V (fun u => 2 ≤ #(S.thru F u))
      fun u => #(S.thru F u) - 1, ← hN, card_eq_sum_ones N]
    have : ∑ u ∈ V with ¬ 2 ≤ #(S.thru F u), (#(S.thru F u) - 1) = 0 :=
      sum_eq_zero fun u hu => by have := (mem_filter.1 hu).2; omega
    rw [this, add_zero, ← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    have := (mem_filter.1 hu).2
    omega
  have h₃ : #N ≤ ∑ u ∈ V, (#(S.thru F u) - 1) := by
    rw [card_eq_sum_ones]
    refine (sum_le_sum fun u hu => ?_).trans (sum_le_sum_of_subset (filter_subset _ V))
    have := (mem_filter.1 hu).2
    omega
  have h₄ : S.potential (N ∪ F) ≤ 101 * #N + ∑ l ∈ F, (200 - 91 * (#(S.ptsOn N l) : ℤ)) := by
    rw [potential, sum_union hdisj]
    refine add_le_add ?_ ?_
    · rw [mul_comm, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun x hx => ?_
      simp [potWeight, hNk x hx]
    · refine sum_le_sum fun x hx => ?_
      have hpts : S.ptsOn (N ∪ F) x = S.ptsOn N x := by
        ext y
        simp only [mem_ptsOn, mem_union]
        refine ⟨?_, by tauto⟩
        rintro ⟨h | h, h'⟩
        · exact ⟨h, h'⟩
        · exact absurd (hl y h) (S.I_left h')
      rw [potWeight, ite_eq_left (hl x hx)]
      split_ifs with hn
      · have := hn.1
        rw [hpts] at this
        rw [this]
        norm_num
      · rw [hpts]
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← Nat.cast_sum, h₂] at h₄
  push_cast at h₄
  zify at h₃ ⊢
  linarith

end PLS

end P0110
