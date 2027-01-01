module

public import Formalized.P0110.Defs
public import Mathlib.Tactic.Linarith

/-!
# P0110: the predimension of a union

* `P0110.PLS.crossing`: the difference between `δ (X ∪ Y) + δ (X ∩ Y)` and `δ X + δ Y` is given by
  the incidences, edges and triangles of `X ∪ Y` that are contained neither in `X` nor in `Y`.
* `P0110.PLS.δ_insert_line` and `P0110.PLS.δ_insert_point`: the change of the predimension if one
  line or one point is added.
* First properties of closed sets.
-/

@[expose] public section

namespace P0110

open Finset

section Pairs

variable {Ω β : Type*} [DecidableEq Ω] [DecidableEq β] {r : Ω → Ω → Prop} {X Y : Finset Ω}

open scoped Classical in
/-- The pairs of an element `x` of `X \ Y` and an element `y` of `Y \ X` with `r x y` or `r y x`. -/
noncomputable def cross (r : Ω → Ω → Prop) (X Y : Finset Ω) : Finset (Ω × Ω) :=
  ((X \ Y) ×ˢ (Y \ X)).filter fun e => r e.1 e.2 ∨ r e.2 e.1

@[simp]
theorem mem_cross {e : Ω × Ω} : e ∈ cross r X Y ↔
    ((e.1 ∈ X ∧ e.1 ∉ Y) ∧ e.2 ∈ Y ∧ e.2 ∉ X) ∧ (r e.1 e.2 ∨ r e.2 e.1) := by
  simp [cross]

theorem card_cross_comm (r : Ω → Ω → Prop) (X Y : Finset Ω) : #(cross r X Y) = #(cross r Y X) := by
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) <;>
  · rintro ⟨x, y⟩ h
    simp only [mem_coe, mem_cross, Prod.fst_swap, Prod.snd_swap] at h ⊢
    tauto

/-- Counting the elements of `g (X ∪ Y)` for a monotone function `g` with values in finite sets that
commutes with intersections. -/
theorem card_union_add_inter {g : Finset Ω → Finset β} (hi : g (X ∩ Y) = g X ∩ g Y)
    (hu : g X ∪ g Y ⊆ g (X ∪ Y)) :
    #(g (X ∪ Y)) + #(g (X ∩ Y)) = #(g X) + #(g Y) + #(g (X ∪ Y) \ (g X ∪ g Y)) := by
  have h₁ := card_sdiff_add_card_eq_card hu
  have h₂ := card_union_add_card_inter (g X) (g Y)
  rw [hi]
  omega

theorem card_pairs_union_add_inter (hr : ∀ x y, r x y → ¬ r y x) (X Y : Finset Ω) :
    #(pairs r (X ∪ Y)) + #(pairs r (X ∩ Y)) =
      #(pairs r X) + #(pairs r Y) + #(cross r X Y) := by
  classical
  rw [card_union_add_inter (g := pairs r)]
  · congr 1
    refine card_nbij' (fun e => if e.1 ∈ X \ Y then e else e.swap)
      (fun e => if r e.1 e.2 then e else e.swap) ?_ ?_ ?_ ?_
    all_goals
      rintro ⟨x, y⟩ h
      have := hr x y
      have := hr y x
      simp only [mem_coe, mem_cross, mem_sdiff, mem_union, mem_pairs, not_or, not_and] at h ⊢
      grind
  · ext ⟨x, y⟩
    simp only [mem_pairs, mem_inter]
    tauto
  · rintro ⟨x, y⟩ h
    simp only [mem_pairs, mem_union] at h ⊢
    tauto

end Pairs

namespace PLS

variable {Ω : Type*} {S : PLS Ω} {X Y W : Finset Ω} {u v l l' : Ω}

/-! ### Kinds and relations -/

theorem Adj.symm (h : S.Adj u v) : S.Adj v u := Or.symm h

theorem adj_comm : S.Adj u v ↔ S.Adj v u := or_comm

theorem Adj.kind_ne (h : S.Adj u v) : S.kind u ≠ S.kind v := by
  rcases h with h | h <;> simp [S.R_left h, S.R_right h]

theorem Adj.kind_left (h : S.Adj u v) : S.kind u ≠ .line := by
  rcases h with h | h <;> simp [S.R_left h, S.R_right h]

/-- Two points that are adjacent to one point have the same kind. -/
theorem Adj.kind_eq (h : S.Adj u v) (h' : S.Adj u l) : S.kind v = S.kind l := by
  rcases h with h | h <;> rcases h' with h' | h'
  · rw [S.R_right h, S.R_right h']
  · exact absurd ((S.R_left h).symm.trans (S.R_right h')) (by decide)
  · exact absurd ((S.R_left h').symm.trans (S.R_right h)) (by decide)
  · rw [S.R_left h, S.R_left h']

theorem I_asymm (h : S.I u l) : ¬ S.I l u := fun h' => S.I_left h' (S.I_right h)

theorem R_asymm (h : S.R u v) : ¬ S.R v u := fun h' => by simpa [S.R_left h] using S.R_right h'

theorem not_I_self (u : Ω) : ¬ S.I u u := fun h => I_asymm h h

/-! ### The predimension of a union -/

@[simp]
theorem δ_empty : S.δ ∅ = 0 := by simp [δ, pairs, tris]

variable [DecidableEq Ω]

/-- **The crossing identity.** The function `δ` would be modular if every incidence, every edge and
every triangle of `X ∪ Y` was contained in `X` or in `Y`. In general the others appear as a
correction. -/
theorem crossing (X Y : Finset Ω) :
    S.δ (X ∪ Y) + S.δ (X ∩ Y) = S.δ X + S.δ Y - 100 * #(cross S.I X Y) - #(cross S.R X Y) +
      #(S.tris (X ∪ Y) \ (S.tris X ∪ S.tris Y)) := by
  have hI := card_pairs_union_add_inter (r := S.I) (fun _ _ => I_asymm) X Y
  have hR := card_pairs_union_add_inter (r := S.R) (fun _ _ => R_asymm) X Y
  have hT := card_union_add_inter (g := S.tris) (X := X) (Y := Y)
    (by ext t; simp only [mem_tris, mem_inter]; tauto)
    (by intro t; simp only [mem_tris, mem_union]; tauto)
  have hw := sum_union_inter (s₁ := X) (s₂ := Y) (f := fun x => weight (S.kind x))
  simp only [δ]
  zify at hI hR hT
  linarith

omit [DecidableEq Ω] in
theorem weight_of_ne (h : S.kind u ≠ .line) : weight (S.kind u) = 101 := by
  cases hk : S.kind u <;> simp_all [weight]

omit [DecidableEq Ω] in
theorem pairs_singleton {r : Ω → Ω → Prop} (h : ¬ r u u) : pairs r {u} = ∅ := by
  ext ⟨x, y⟩
  simp only [mem_pairs, mem_singleton, notMem_empty, iff_false]
  rintro ⟨⟨rfl, rfl⟩, h'⟩
  exact h h'

omit [DecidableEq Ω] in
theorem δ_singleton (u : Ω) : S.δ {u} = weight (S.kind u) := by
  have h : S.tris {u} = ∅ := by
    ext ⟨x, y, l⟩
    simp only [mem_tris, mem_singleton, notMem_empty, iff_false]
    rintro ⟨⟨rfl, rfl, rfl⟩, h, -⟩
    exact R_asymm h h
  simp [δ, h, pairs_singleton (not_I_self u), pairs_singleton fun h : S.R u u => R_asymm h h]

/-- Adding one line. -/
theorem δ_insert_line (hl : l ∉ W) (hk : S.kind l = .line) :
    S.δ (insert l W) = S.δ W + 200 - 100 * #(S.ptsOn W l) + #(pairs S.R (S.ptsOn W l)) := by
  have hI : #(cross S.I W {l}) = #(S.ptsOn W l) := by
    refine card_nbij' Prod.fst (fun x => (x, l)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ h
      have := S.I_left (u := l) (l := x)
      simp only [mem_coe, mem_cross, mem_singleton, mem_ptsOn] at h ⊢
      grind
    · intro x h
      simp only [mem_coe, mem_cross, mem_singleton, mem_ptsOn] at h ⊢
      grind
    · rintro ⟨x, y⟩ h
      simp only [mem_coe, mem_cross, mem_singleton] at h ⊢
      grind
    · exact fun _ _ => rfl
  have hR : #(cross S.R W {l}) = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ h
    simp only [mem_cross, mem_singleton] at h
    obtain ⟨⟨-, rfl, -⟩, h | h⟩ := h
    · exact absurd (hk.symm.trans (S.R_right h)) (by decide)
    · exact absurd (hk.symm.trans (S.R_left h)) (by decide)
  have hT : #(S.tris (W ∪ {l}) \ (S.tris W ∪ S.tris {l})) = #(pairs S.R (S.ptsOn W l)) := by
    refine card_nbij' (fun t => (t.1, t.2.1)) (fun e => (e.1, e.2, l)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ h
      have h₁ := S.I_left (u := x) (l := z)
      have h₂ := S.I_left (u := y) (l := z)
      simp only [mem_coe, mem_sdiff, mem_union, mem_tris, mem_singleton, mem_pairs,
        mem_ptsOn] at h ⊢
      grind
    · rintro ⟨x, y⟩ h
      simp only [mem_coe, mem_sdiff, mem_union, mem_tris, mem_singleton, mem_pairs,
        mem_ptsOn] at h ⊢
      grind
    · rintro ⟨x, y, z⟩ h
      have h₁ := S.I_left (u := x) (l := z)
      have h₂ := S.I_left (u := y) (l := z)
      simp only [mem_coe, mem_sdiff, mem_union, mem_tris, mem_singleton] at h ⊢
      grind
    · exact fun _ _ => rfl
  have key := crossing (S := S) W {l}
  rw [inter_singleton_of_notMem hl, δ_empty, δ_singleton, hk, hI, hR, hT, union_singleton] at key
  simp only [weight, Nat.cast_zero] at key
  linarith

/-- Adding one point. -/
theorem δ_insert_point (hu : u ∉ W) (hk : S.kind u ≠ .line) :
    S.δ (insert u W) = S.δ W + 101 - 100 * #(S.thru W u) - #(S.nbrs W u) +
      ∑ v ∈ S.nbrs W u, (#(S.common W u v) : ℤ) := by
  have hI : #(cross S.I W {u}) = #(S.thru W u) := by
    refine card_nbij' Prod.fst (fun x => (x, u)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ h
      have := S.I_right (u := x) (l := u)
      simp only [mem_coe, mem_cross, mem_singleton, mem_thru] at h ⊢
      grind
    · intro x h
      simp only [mem_coe, mem_cross, mem_singleton, mem_thru] at h ⊢
      grind
    · rintro ⟨x, y⟩ h
      simp only [mem_coe, mem_cross, mem_singleton] at h ⊢
      grind
    · exact fun _ _ => rfl
  have hR : #(cross S.R W {u}) = #(S.nbrs W u) := by
    refine card_nbij' Prod.fst (fun x => (x, u)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ h
      simp only [mem_coe, mem_cross, mem_singleton, mem_nbrs, Adj] at h ⊢
      grind
    · intro x h
      simp only [mem_coe, mem_cross, mem_singleton, mem_nbrs, Adj] at h ⊢
      grind
    · rintro ⟨x, y⟩ h
      simp only [mem_coe, mem_cross, mem_singleton] at h ⊢
      grind
    · exact fun _ _ => rfl
  have hT : #(S.tris (W ∪ {u}) \ (S.tris W ∪ S.tris {u})) =
      ∑ v ∈ S.nbrs W u, #(S.common W u v) := by
    classical
    rw [← card_sigma]
    refine card_nbij' (fun t => if t.1 = u then ⟨t.2.1, t.2.2⟩ else ⟨t.1, t.2.2⟩)
      (fun s => if S.R u s.1 then (u, s.1, s.2) else (s.1, u, s.2)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ h
      have h₁ := S.I_right (u := x) (l := z)
      have h₂ := R_asymm (S := S) (u := x) (v := x)
      simp only [mem_coe, mem_sdiff, mem_union, mem_tris, mem_singleton, mem_sigma, mem_nbrs,
        mem_common, Adj] at h ⊢
      grind
    · rintro ⟨x, z⟩ h
      have h₁ := S.I_right (u := x) (l := z)
      have h₂ := R_asymm (S := S) (u := u) (v := u)
      simp only [mem_coe, mem_sdiff, mem_union, mem_tris, mem_singleton, mem_sigma, mem_nbrs,
        mem_common, Adj] at h ⊢
      grind
    · rintro ⟨x, y, z⟩ h
      have h₁ := S.I_right (u := x) (l := z)
      have h₂ := R_asymm (S := S) (u := x) (v := y)
      simp only [mem_coe, mem_sdiff, mem_union, mem_tris, mem_singleton] at h ⊢
      grind
    · rintro ⟨x, z⟩ h
      have h₂ := R_asymm (S := S) (u := u) (v := u)
      simp only [mem_coe, mem_sigma, mem_nbrs, mem_common, Adj] at h ⊢
      grind
  have key := crossing (S := S) W {u}
  rw [inter_singleton_of_notMem hu, δ_empty, δ_singleton, weight_of_ne hk, hI, hR, hT,
    union_singleton] at key
  push_cast at key
  linarith

/-! ### Closed sets -/

section Closed

variable {V V' : Set Ω}

omit [DecidableEq Ω] in
theorem closedIn_self (X : Finset Ω) : S.ClosedIn X X :=
  ⟨subset_rfl, fun _ hl _ _ _ _ _ _ _ _ => hl, fun _ hu _ _ _ _ _ _ _ => hu⟩

omit [DecidableEq Ω] in
theorem closedIn_empty (V : Set Ω) : S.ClosedIn V ∅ :=
  ⟨by simp, fun _ _ _ hu => absurd hu (notMem_empty _),
    fun _ _ _ hl => absurd hl (notMem_empty _)⟩

omit [DecidableEq Ω] in
theorem closedIn_singleton (hu : u ∈ V) : S.ClosedIn V {u} := by
  refine ⟨by simpa using hu, fun l _ x hx y hy hxy => ?_, fun v _ l hl l' hl' hll => ?_⟩
  · exact absurd ((mem_singleton.1 hx).trans (mem_singleton.1 hy).symm) hxy
  · exact absurd ((mem_singleton.1 hl).trans (mem_singleton.1 hl').symm) hll

theorem ClosedIn.inter (hX : S.ClosedIn V X) (hY : S.ClosedIn V Y) : S.ClosedIn V (X ∩ Y) := by
  refine ⟨fun x hx => hX.subset (mem_inter.1 hx).1, ?_, ?_⟩
  · intro l hl u hu v hv huv ha hul hvl
    rw [mem_inter] at hu hv ⊢
    exact ⟨hX.line l hl u hu.1 v hv.1 huv ha hul hvl, hY.line l hl u hu.2 v hv.2 huv ha hul hvl⟩
  · intro u hu l hl l' hl' hll hul hul'
    rw [mem_inter] at hl hl' ⊢
    exact ⟨hX.point u hu l hl.1 l' hl'.1 hll hul hul', hY.point u hu l hl.2 l' hl'.2 hll hul hul'⟩

omit [DecidableEq Ω] in
/-- A closed subset of a closed subset is closed. -/
theorem ClosedIn.trans (hX : S.ClosedIn Y X) (hY : S.ClosedIn V Y) : S.ClosedIn V X := by
  have h : X ⊆ Y := coe_subset.1 hX.subset
  refine ⟨hX.subset.trans hY.subset, ?_, ?_⟩
  · intro l hl u hu v hv huv ha hul hvl
    exact hX.line l (hY.line l hl u (h hu) v (h hv) huv ha hul hvl) u hu v hv huv ha hul hvl
  · intro u hu l hl l' hl' hll hul hul'
    exact hX.point u (hY.point u hu l (h hl) l' (h hl') hll hul hul') l hl l' hl' hll hul hul'

omit [DecidableEq Ω] in
/-- A closed subset is closed in every smaller set that contains it. -/
theorem ClosedIn.mono (hX : S.ClosedIn V X) (hV : V' ⊆ V) (h : (X : Set Ω) ⊆ V') :
    S.ClosedIn V' X :=
  ⟨h, fun l hl => hX.line l (hV hl), fun u hu => hX.point u (hV hu)⟩

theorem ClosedIn.inter_right (hX : S.ClosedIn V X) (hY : (Y : Set Ω) ⊆ V) :
    S.ClosedIn Y (X ∩ Y) :=
  ⟨by simp, fun l hl u hu v hv huv ha hul hvl => mem_inter.2
      ⟨hX.line l (hY hl) u (mem_inter.1 hu).1 v (mem_inter.1 hv).1 huv ha hul hvl, hl⟩,
    fun u hu l hl l' hl' hll hul hul' => mem_inter.2
      ⟨hX.point u (hY hu) l (mem_inter.1 hl).1 l' (mem_inter.1 hl').1 hll hul hul', hu⟩⟩

omit [DecidableEq Ω] in
/-- A line outside a closed set contains at most one point of each kind of this set. -/
theorem ClosedIn.eq_of_line (hX : S.ClosedIn V X) (hl : l ∈ V) (hl' : l ∉ X) (hu : u ∈ X)
    (hv : v ∈ X) (hul : S.I u l) (hvl : S.I v l) (h : S.kind u = S.kind v) : u = v := by
  by_contra huv
  exact hl' (hX.line l hl u hu v hv huv (fun ha => ha.kind_ne h) hul hvl)

omit [DecidableEq Ω] in
/-- A point outside a closed set lies on at most one line of this set. -/
theorem ClosedIn.eq_of_point (hX : S.ClosedIn V X) (hu : u ∈ V) (hu' : u ∉ X) (hl : l ∈ X)
    (hl' : l' ∈ X) (hul : S.I u l) (hul' : S.I u l') : l = l' := by
  by_contra hll
  exact hu' (hX.point u hu l hl l' hl' hll hul hul')

end Closed

end PLS

end P0110
