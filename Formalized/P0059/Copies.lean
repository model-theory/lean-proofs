module

public import Formalized.P0059.Stack

/-!
# Copies of a tuple that are not equivalent

The main result is `P0059.exists_copies_not_equiv`. Let `E` define an equivalence relation on tuples
in the models of `P0059.theory`. Let `b` and `b'` be tuples in a model `N` that are not equivalent,
but have the same type over those points of a closed set `S` that are obtained from `b`. Then there
are elementary embeddings of `N` into a model that agree on `S` and send `b` to tuples that are
pairwise not equivalent. This is the main step in the proof that the theory is rosy.

The copies of `N` lie in a stack (`Formalized.P0059.Stack`). The reason for the result is that a
formula sees positions only up to a rounding. A small shift of the copies is invisible
(`P0059.eventually_sameView`). But many small shifts add up, and copies that are far apart look
unconnected (`P0059.IsStack.eventually_sameView`).

* `Rounded.Rounding.Frame.SamePair.swap`, `Rounded.Rounding.Frame.SamePair.of_isolated`: two simple
  cases in which pairs of points look the same.
* `P0059.Family.Apart`, `P0059.Family.Apart.sameView`: tuples in two different copies, and a
  criterion for two pairs of such tuples to look the same.
-/

@[expose] public noncomputable section

universe w

/-! ### Pairs of points that look the same -/

namespace Rounded.Rounding.Frame

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G} {M M' : Type*} {F : R.Frame M} {F' : R.Frame M'} {K : ℕ} {H : ℝ}
  {x y : M} {x' y' : M'}

/-- Both pairs can be reversed. -/
theorem SamePair.swap (h : F.SamePair F' K H x y x' y') : F.SamePair F' K H y x y' x' := by
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩
  · refine .inl ⟨F.comp_equiv.symm h₁, F'.comp_equiv.symm h₂, fun k hk => ?_⟩
    rw [F.col_symm k _ _ h₁, F'.col_symm k _ _ h₂, h₃ k hk]
  · refine .inr ⟨fun h => ?_, fun h => ?_⟩
    · rw [F.col_symm 0 _ _ (F.comp_equiv.symm h), map_neg, norm_neg]
      exact h₁ (F.comp_equiv.symm h)
    · rw [F'.col_symm 0 _ _ (F'.comp_equiv.symm h), map_neg, norm_neg]
      exact h₂ (F'.comp_equiv.symm h)

/-- Two pairs look the same if their second points are isolated, and if both or neither consist of
two equal points. -/
theorem SamePair.of_isolated (h : ∀ z, F.comp z y → z = y) (h' : ∀ z, F'.comp z y' → z = y')
    (e : x = y ↔ x' = y') : F.SamePair F' K H x y x' y' := by
  by_cases hxy : x = y
  · rw [hxy, e.1 hxy]
    exact .inl ⟨F.comp_equiv.refl y, F'.comp_equiv.refl y', fun k _ => by
      rw [F.col_self, F'.col_self]⟩
  · exact .inr ⟨fun hc => (hxy (h x hc)).elim, fun hc => (hxy (e.2 (h' x' hc))).elim⟩

end Rounded.Rounding.Frame

namespace P0059

open Rounded FirstOrder Language Filter Topology

/-! ### Two tuples that are apart from each other -/

namespace Family

section Apart

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G} {β M M' : Type*} {E : Family R M} {E' : Family R M'} {B : Set M} {B' : Set M'}
  {u v : β → M} {u' v' : β → M'} {K : ℕ} {H : ℝ}

/-- If two tuples have the same diagram, then all pairs look the same. -/
theorem SameDiagram.samePair (h : E.SameDiagram E' u u') (r p q : List ℕ × β) (K : ℕ) (H : ℝ) :
    (E.chart (E.at u r)).SamePair (E'.chart (E'.at u' r)) K H (E.at u p) (E.at u q)
      (E'.at u' p) (E'.at u' q) := by
  classical
  exact (h.sameView {r, p, q} K H).pair r (by simp) p (by simp) q (by simp)

/-- Two tuples still look the same if both are replaced by tuples with the same diagram. -/
theorem SameView.congr {M₁ M₁' : Type*} {E₁ : Family R M₁} {E₁' : Family R M₁'} {w : β → M₁}
    {w' : β → M₁'} {Θ : Finset (List ℕ × β)} (h : E.SameView E' Θ K H u u')
    (d : E.SameDiagram E₁ u w) (d' : E'.SameDiagram E₁' u' w') : E₁.SameView E₁' Θ K H w w' where
  eq_iff p hp q hq := (d.eq_iff p q).symm.trans ((h.eq_iff p hp q hq).trans (d'.eq_iff p q))
  pair r hr p hp q hq := by
    rcases h.pair r hr p hp q hq with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂⟩
    · refine .inl ⟨(d.comp_iff r p q).1 h₁, (d'.comp_iff r p q).1 h₂, fun k hk => ?_⟩
      rw [d.col_eq h₁, d'.col_eq h₂, h₃ k hk]
    · refine .inr ⟨fun hc => ?_, fun hc => ?_⟩
      · have hc' := (d.comp_iff r p q).2 hc
        rw [d.col_eq hc']
        exact h₁ hc'
      · have hc' := (d'.comp_iff r p q).2 hc
        rw [d'.col_eq hc']
        exact h₂ hc'

/-- The tuples `u` and `v` in a family are *apart* over the set `B`: the points that are obtained
from both tuples are in `B`, and the same words lead to them. In the chart of any other point that
is obtained from one of the tuples, the points outside of `B` that are obtained from the other tuple
are isolated. -/
structure Apart (E : Family R M) (B : Set M) (u v : β → M) : Prop where
  eq_of_mem : ∀ p, E.at u p ∈ B ∨ E.at v p ∈ B → E.at u p = E.at v p
  mem_of_eq : ∀ p q, E.at u p = E.at v q → E.at u p ∈ B
  left : ∀ r p z, E.at u r ∉ B → E.at v p ∉ B → (E.chart (E.at u r)).comp z (E.at v p) →
    z = E.at v p
  right : ∀ r p z, E.at v r ∉ B → E.at u p ∉ B → (E.chart (E.at v r)).comp z (E.at u p) →
    z = E.at u p

namespace Apart

theorem symm (h : E.Apart B u v) : E.Apart B v u where
  eq_of_mem p hp := (h.eq_of_mem p hp.symm).symm
  mem_of_eq p q e := e ▸ h.mem_of_eq q p e.symm
  left := h.right
  right := h.left

theorem mem_iff (h : E.Apart B u v) (p : List ℕ × β) : E.at u p ∈ B ↔ E.at v p ∈ B :=
  ⟨fun hp => h.eq_of_mem p (.inl hp) ▸ hp, fun hp => (h.eq_of_mem p (.inr hp)).symm ▸ hp⟩

theorem eq_imp (h : E.Apart B u v) (h' : E'.Apart B' u' v') (hv : E.SameDiagram E' v v')
    (hB : ∀ p, E.at u p ∈ B ↔ E'.at u' p ∈ B') {p q : List ℕ × β} (e : E.at u p = E.at v q) :
    E'.at u' p = E'.at v' q := by
  have hp := h.mem_of_eq p q e
  rw [h.eq_of_mem p (.inl hp)] at e
  rw [h'.eq_of_mem p (.inl ((hB p).1 hp))]
  exact (hv.eq_iff p q).1 e

/-- Let `u` and `v` be apart, and also `u'` and `v'`. Let `u` and `u'` have the same diagram, and
also `v` and `v'`. In the chart of a point that is obtained from `u`, all pairs look the same as for
`u'` and `v'`, if this is true in the charts of the common points for the pairs of points that are
not common and come from different tuples. -/
theorem samePair (h : E.Apart B u v) (h' : E'.Apart B' u' v') (hu : E.SameDiagram E' u u')
    (hv : E.SameDiagram E' v v') (hB : ∀ p, E.at u p ∈ B ↔ E'.at u' p ∈ B')
    {Θ : Finset (List ℕ × β)}
    (cross : ∀ r ∈ Θ, ∀ p ∈ Θ, ∀ q ∈ Θ, E.at u r ∈ B → E.at u p ∉ B → E.at v q ∉ B →
      (E.chart (E.at u r)).SamePair (E'.chart (E'.at u' r)) K H (E.at u p) (E.at v q)
        (E'.at u' p) (E'.at v' q)) {r p q : List ℕ × β} (hr : r ∈ Θ) (hp : p ∈ Θ) (hq : q ∈ Θ) :
    (E.chart (E.at u r)).SamePair (E'.chart (E'.at u' r)) K H (E.at u p) (E.at v q)
        (E'.at u' p) (E'.at v' q) ∧
      (E.chart (E.at u r)).SamePair (E'.chart (E'.at u' r)) K H (E.at v p) (E.at v q)
        (E'.at v' p) (E'.at v' q) := by
  have hB' (p) : E.at v p ∈ B ↔ E'.at v' p ∈ B' :=
    (h.mem_iff p).symm.trans ((hB p).trans (h'.mem_iff p))
  have key {p q} (hp : p ∈ Θ) (hq : q ∈ Θ) : (E.chart (E.at u r)).SamePair
      (E'.chart (E'.at u' r)) K H (E.at u p) (E.at v q) (E'.at u' p) (E'.at v' q) := by
    by_cases hqB : E.at v q ∈ B
    · rw [← h.eq_of_mem q (.inr hqB), ← h'.eq_of_mem q (.inr ((hB' q).1 hqB))]
      exact hu.samePair r p q K H
    by_cases hrB : E.at u r ∈ B
    · by_cases hpB : E.at u p ∈ B
      · rw [h.eq_of_mem r (.inl hrB), h'.eq_of_mem r (.inl ((hB r).1 hrB)),
          h.eq_of_mem p (.inl hpB), h'.eq_of_mem p (.inl ((hB p).1 hpB))]
        exact hv.samePair r p q K H
      · exact cross r hr p hp q hq hrB hpB hqB
    · exact .of_isolated (h.left r q · hrB hqB)
        (h'.left r q · (mt (hB r).2 hrB) (mt (hB' q).2 hqB))
        ⟨h.eq_imp h' hv hB, h'.eq_imp h hv.symm fun p => (hB p).symm⟩
  refine ⟨key hp hq, ?_⟩
  by_cases hrB : E.at u r ∈ B
  · rw [h.eq_of_mem r (.inl hrB), h'.eq_of_mem r (.inl ((hB r).1 hrB))]
    exact hv.samePair r p q K H
  by_cases hqB : E.at v q ∈ B
  · rw [← h.eq_of_mem q (.inr hqB), ← h'.eq_of_mem q (.inr ((hB' q).1 hqB))]
    exact (key hq hp).swap
  · exact .of_isolated (h.left r q · hrB hqB)
      (h'.left r q · (mt (hB r).2 hrB) (mt (hB' q).2 hqB)) (hv.eq_iff p q)

/-- **Two pairs of tuples look the same** if both pairs are apart, the first tuples have the same
diagram, the second tuples have the same diagram, the common points correspond to each other, and in
the charts of the common points those pairs of points look the same that are not common and come
from different tuples. -/
theorem sameView (h : E.Apart B u v) (h' : E'.Apart B' u' v') (hu : E.SameDiagram E' u u')
    (hv : E.SameDiagram E' v v') (hB : ∀ p, E.at u p ∈ B ↔ E'.at u' p ∈ B')
    {Θ : Finset (List ℕ × β)} {Θ' : Finset (List ℕ × (β ⊕ β))}
    (hΘ : ∀ p ∈ Θ', (p.1, Sum.elim id id p.2) ∈ Θ)
    (cross : ∀ r ∈ Θ, ∀ p ∈ Θ, ∀ q ∈ Θ, E.at u r ∈ B → E.at u p ∉ B → E.at v q ∉ B →
      (E.chart (E.at u r)).SamePair (E'.chart (E'.at u' r)) K H (E.at u p) (E.at v q)
        (E'.at u' p) (E'.at v' q)) :
    E.SameView E' Θ' K H (Sum.elim u v) (Sum.elim u' v') := by
  have hB' (p) : E.at v p ∈ B ↔ E'.at v' p ∈ B' :=
    (h.mem_iff p).symm.trans ((hB p).trans (h'.mem_iff p))
  have cross' : ∀ r ∈ Θ, ∀ p ∈ Θ, ∀ q ∈ Θ, E.at v r ∈ B → E.at v p ∉ B → E.at u q ∉ B →
      (E.chart (E.at v r)).SamePair (E'.chart (E'.at v' r)) K H (E.at v p) (E.at u q)
        (E'.at v' p) (E'.at u' q) := fun r hr p hp q hq hrB hpB hqB => by
    rw [← h.eq_of_mem r (.inr hrB), ← h'.eq_of_mem r (.inr ((hB' r).1 hrB))]
    exact (cross r hr q hq p hp ((h.mem_iff r).2 hrB) hqB hpB).swap
  have heq (p q) : E.at u p = E.at v q ↔ E'.at u' p = E'.at v' q :=
    ⟨h.eq_imp h' hv hB, h'.eq_imp h hv.symm fun p => (hB p).symm⟩
  have h₁ {r p q} (hr : r ∈ Θ) (hp : p ∈ Θ) (hq : q ∈ Θ) := h.samePair h' hu hv hB cross hr hp hq
  have h₂ {r p q} (hr : r ∈ Θ) (hp : p ∈ Θ) (hq : q ∈ Θ) :=
    h.symm.samePair h'.symm hv hu hB' cross' hr hp hq
  constructor
  · rintro ⟨w, i | i⟩ - ⟨w', j | j⟩ -
    · exact hu.eq_iff (w, i) (w', j)
    · exact heq (w, i) (w', j)
    · exact eq_comm.trans ((heq (w', j) (w, i)).trans eq_comm)
    · exact hv.eq_iff (w, i) (w', j)
  · rintro ⟨w₀, k | k⟩ hr ⟨w, i | i⟩ hp ⟨w', j | j⟩ hq
    · exact hu.samePair (w₀, k) (w, i) (w', j) K H
    · exact (h₁ (hΘ _ hr) (hΘ _ hp) (hΘ _ hq)).1
    · exact (h₁ (hΘ _ hr) (hΘ _ hq) (hΘ _ hp)).1.swap
    · exact (h₁ (hΘ _ hr) (hΘ _ hp) (hΘ _ hq)).2
    · exact (h₂ (hΘ _ hr) (hΘ _ hp) (hΘ _ hq)).2
    · exact (h₂ (hΘ _ hr) (hΘ _ hq) (hΘ _ hp)).1.swap
    · exact (h₂ (hΘ _ hr) (hΘ _ hp) (hΘ _ hq)).1
    · exact hv.samePair (w₀, k) (w, i) (w', j) K H

end Apart

end Apart

end Family

/-! ### Tuples in the copies of a stack -/

section Copies

variable {β N : Type*} {S : Set N} {F : Family line N}

/-- Two tuples in different copies of `N` are apart over `S` if the same words lead to the same
points of `S`. -/
theorem IsStack.apart {s : ℝ} {D : Family line (Stack S)} (hD : IsStack F s D) {a b : β → N}
    (hab : ∀ p, F.at a p ∈ S ∨ F.at b p ∈ S → F.at a p = F.at b p) {i l : ℕ} (hil : i ≠ l) :
    D.Apart {z | z.base ∈ S} (layer S i ∘ a) (layer S l ∘ b) where
  eq_of_mem p h := by
    rw [(hD.embeds i).at_comp, (hD.embeds l).at_comp] at h ⊢
    have e := hab p h
    rw [e]
    exact layer_eq i l (h.elim (fun h => e ▸ h) id)
  mem_of_eq p q e := by
    rw [(hD.embeds i).at_comp, (hD.embeds l).at_comp] at e
    rw [(hD.embeds i).at_comp]
    by_contra hp
    have e' : F.at a p = F.at b q := congrArg Stack.base e
    have hp' : F.at a p ∉ S := hp
    have := congrArg Stack.idx e
    rw [layer_idx i hp', layer_idx l (e' ▸ hp')] at this
    exact hil this
  left r p z hr hp hz := by
    rw [(hD.embeds i).at_comp] at hr hz
    rw [(hD.embeds l).at_comp] at hp hz ⊢
    exact hD.isolated _ hr _ hp i l z hil hz
  right r p z hr hp hz := by
    rw [(hD.embeds l).at_comp] at hr hz
    rw [(hD.embeds i).at_comp] at hp hz ⊢
    exact hD.isolated _ hr _ hp l i z hil.symm hz

/-- **A small shift is invisible.** Let `C` be the set of those points of `S` that are obtained from
the tuple `b`. In the stack over `C` with a small shift, the copies of `b` in two neighbouring
copies of `N` look like any two copies of `b` in the stack over `S` without a shift. -/
theorem eventually_sameView (F : Family line N) (S : Set N) (b : β → N)
    (Θ : Finset (List ℕ × (β ⊕ β))) (K : ℕ) (H : ℝ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (D₀ : Family line (Stack S))
      (D : Family line (Stack (Set.range (F.at b) ∩ S))), IsStack F 0 D₀ → IsStack F s D →
        ∀ i l m, i < l → D.SameView D₀ Θ K H (Sum.elim (layer _ m ∘ b) (layer _ (m + 1) ∘ b))
          (Sum.elim (layer _ i ∘ b) (layer _ l ∘ b)) := by
  classical
  let Θ₁ : Finset (List ℕ × β) := Θ.image fun p => (p.1, Sum.elim id id p.2)
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ r ∈ Θ₁, ∀ p ∈ Θ₁, ∀ q ∈ Θ₁, ∀ k ∈ Finset.range (K + 1),
      roundUp k ((F.chart (F.at b r)).pos (F.at b q) - (F.chart (F.at b r)).pos (F.at b p) + s) =
        roundUp k ((F.chart (F.at b r)).pos (F.at b q) - (F.chart (F.at b r)).pos (F.at b p)) := by
    simp only [Filter.eventually_all_finset]
    exact fun r _ p _ q _ k _ => eventually_roundUp_add k _
  filter_upwards [hsmall] with s hs D₀ D hD₀ hD i l m hil
  refine (hD.apart (fun _ _ => rfl) m.lt_succ_self.ne).sameView
    (hD₀.apart (fun _ _ => rfl) hil.ne)
    (((hD.embeds m).sameDiagram b).symm.trans ((hD₀.embeds i).sameDiagram b))
    (((hD.embeds (m + 1)).sameDiagram b).symm.trans ((hD₀.embeds l).sameDiagram b)) (fun p => ?_)
    (fun p hp => Finset.mem_image_of_mem _ hp) fun r hr p hp q hq hrB hpB hqB => ?_
  · rw [(hD.embeds m).at_comp, (hD₀.embeds i).at_comp]
    exact ⟨fun h => h.2, fun h => ⟨⟨p, rfl⟩, h⟩⟩
  · rw [(hD.embeds m).at_comp] at hrB hpB
    rw [(hD.embeds (m + 1)).at_comp] at hqB
    change F.at b r ∈ Set.range (F.at b) ∩ S at hrB
    change F.at b p ∉ Set.range (F.at b) ∩ S at hpB
    change F.at b q ∉ Set.range (F.at b) ∩ S at hqB
    rw [(hD.embeds m).at_comp, (hD.embeds m).at_comp, (hD.embeds (m + 1)).at_comp,
      (hD₀.embeds i).at_comp, (hD₀.embeds i).at_comp, (hD₀.embeds l).at_comp]
    have hpS : F.at b p ∉ S := fun h => hpB ⟨⟨p, rfl⟩, h⟩
    have hqS : F.at b q ∉ S := fun h => hqB ⟨⟨q, rfl⟩, h⟩
    by_cases hc : (F.chart (F.at b r)).comp (F.at b p) (F.at b q)
    · refine .inl ⟨(hD.comp_iff _ hrB m _ _).2 hc, (hD₀.comp_iff _ hrB.2 i _ _).2 hc,
        fun k hk => ?_⟩
      rw [hD.col_eq _ hrB _ hpB _ hqB m m (m + 1) k m.lt_succ_self hc,
        hD₀.col_eq _ hrB.2 _ hpS _ hqS i i l k hil hc, mul_zero, ite_self, add_zero, Nat.cast_add,
        Nat.cast_one, add_sub_cancel_left, one_mul]
      split_ifs
      · rw [add_zero]
      · exact hs r hr p hp q hq k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    · exact .inr ⟨fun h => (hc ((hD.comp_iff _ hrB m _ _).1 h)).elim,
        fun h => (hc ((hD₀.comp_iff _ hrB.2 i _ _).1 h)).elim⟩

/-- **Copies that are far apart look unconnected.** Let `b` and `b'` have the same diagram over the
set `C`. In a stack over `C` with a positive shift, `b` and `b'` in the copy with the number `0`
look the same, if they are seen together with `b` in a copy with a large number. -/
theorem IsStack.eventually_sameView {C : Set N} {s : ℝ} {D : Family line (Stack C)}
    (hD : IsStack F s D) (hs : 0 < s) {b b' : β → N}
    (d : F.SameDiagram F (Sum.elim b' (↑) : β ⊕ C → N) (Sum.elim b (↑)))
    (Θ : Finset (List ℕ × (β ⊕ β))) (K : ℕ) (H : ℝ) :
    ∀ᶠ h : ℕ in atTop, D.SameView D Θ K H (Sum.elim (layer C 0 ∘ b) (layer C h ∘ b))
      (Sum.elim (layer C 0 ∘ b') (layer C h ∘ b)) := by
  classical
  have heq (p : List ℕ × β) (c : C) : F.at b' p = c ↔ F.at b p = c :=
    d.eq_iff (p.1, .inl p.2) ([], .inr c)
  have hab (p : List ℕ × β) (h : F.at b' p ∈ C ∨ F.at b p ∈ C) : F.at b' p = F.at b p :=
    h.elim (fun h => ((heq p ⟨_, h⟩).1 rfl).symm) fun h => (heq p ⟨_, h⟩).2 rfl
  have hcomp (c c' : C) (p : List ℕ × β) :
      (F.chart c).comp (F.at b' p) c' ↔ (F.chart c).comp (F.at b p) c' :=
    d.comp_iff ([], .inr c) (p.1, .inl p.2) ([], .inr c')
  have hpos (c c' : C) (p : List ℕ × β) (h : (F.chart c).comp (F.at b' p) c') :
      (F.chart c).pos c' - (F.chart c).pos (F.at b p) =
        (F.chart c).pos c' - (F.chart c).pos (F.at b' p) :=
    d.pos_sub (r := ([], .inr c)) (p := (p.1, .inl p.2)) (q := ([], .inr c')) h
  let Θ₁ : Finset (List ℕ × β) := Θ.image fun p => (p.1, Sum.elim id id p.2)
  have hfar (t : ℝ) : ∀ᶠ h : ℕ in atTop, H + 1 < t + h * s :=
    (tendsto_atTop_add_const_left atTop t
      (tendsto_natCast_atTop_atTop.atTop_mul_const hs)).eventually_gt_atTop (H + 1)
  have hlarge : ∀ᶠ h : ℕ in atTop, ∀ r ∈ Θ₁, ∀ p ∈ Θ₁, ∀ q ∈ Θ₁,
      H + 1 < (F.chart (F.at b r)).pos (F.at b q) - (F.chart (F.at b r)).pos (F.at b p) + h * s ∧
      H + 1 < (F.chart (F.at b r)).pos (F.at b q) - (F.chart (F.at b r)).pos (F.at b' p) +
        h * s := by
    simp only [Filter.eventually_all_finset]
    exact fun r _ p _ q _ => (hfar _).and (hfar _)
  filter_upwards [hlarge, eventually_gt_atTop 0] with h hh h₀
  refine (hD.apart (fun _ _ => rfl) h₀.ne).sameView (hD.apart hab h₀.ne)
    (((hD.embeds 0).sameDiagram b).symm.trans
      ((d.comp_right Sum.inl).symm.trans ((hD.embeds 0).sameDiagram b')))
    (((hD.embeds h).sameDiagram b).symm.trans ((hD.embeds h).sameDiagram b)) (fun p => ?_)
    (fun p hp => Finset.mem_image_of_mem _ hp) fun r hr p hp q hq hrB hpB hqB => ?_
  · rw [(hD.embeds 0).at_comp, (hD.embeds 0).at_comp]
    exact ⟨fun h => (hab p (.inr h)).symm ▸ h, fun h => hab p (.inl h) ▸ h⟩
  · rw [(hD.embeds 0).at_comp] at hrB hpB
    rw [(hD.embeds h).at_comp] at hqB
    change F.at b r ∈ C at hrB
    change F.at b p ∉ C at hpB
    change F.at b q ∉ C at hqB
    simp only [(hD.embeds 0).at_comp, (hD.embeds h).at_comp]
    rw [hab r (.inr hrB)]
    have hpB' : F.at b' p ∉ C := fun h => hpB (hab p (.inl h) ▸ h)
    let c : C := ⟨F.at b r, hrB⟩
    have ht : Tight (F.chart c) C (F.at b' p) ↔ Tight (F.chart c) C (F.at b p) :=
      exists_congr fun c' => and_congr_right fun h => hcomp c ⟨c', h⟩ p
    by_cases hp' : Tight (F.chart c) C (F.at b p)
    · -- the component contains a common point, and this point determines the positions
      obtain ⟨c', hc', h₁⟩ := id hp'
      have h₂ := (hcomp c ⟨c', hc'⟩ p).2 h₁
      have h₃ := hpos c ⟨c', hc'⟩ p h₂
      have hcc : (F.chart c).comp (F.at b p) (F.at b q) ↔ (F.chart c).comp (F.at b' p) (F.at b q) :=
        have e := (F.chart c).comp_equiv
        ⟨fun h => e.trans h₂ (e.trans (e.symm h₁) h), fun h => e.trans h₁ (e.trans (e.symm h₂) h)⟩
      by_cases hc : (F.chart c).comp (F.at b p) (F.at b q)
      · refine .inl ⟨(hD.comp_iff _ hrB 0 _ _).2 hc, (hD.comp_iff _ hrB 0 _ _).2 (hcc.1 hc),
          fun k _ => ?_⟩
        rw [hD.col_eq _ hrB _ hpB _ hqB 0 0 h k h₀ hc,
          hD.col_eq _ hrB _ hpB' _ hqB 0 0 h k h₀ (hcc.1 hc)]
        rw [ite_eq_left hp', ite_eq_left (ht.2 hp'), sub_right_inj.1 h₃]
      · exact .inr ⟨fun h => (hc ((hD.comp_iff _ hrB 0 _ _).1 h)).elim,
          fun h => (hc (hcc.2 ((hD.comp_iff _ hrB 0 _ _).1 h))).elim⟩
    · -- the component is shifted very far
      refine .inr ⟨fun hc => ?_, fun hc => ?_⟩
      · rw [hD.col_eq _ hrB _ hpB _ hqB 0 0 h 0 h₀ ((hD.comp_iff _ hrB 0 _ _).1 hc),
          ite_eq_right hp', Nat.cast_zero, sub_zero]
        exact lt_norm_roundUp (hh r hr p hp q hq).1
      · rw [hD.col_eq _ hrB _ hpB' _ hqB 0 0 h 0 h₀ ((hD.comp_iff _ hrB 0 _ _).1 hc),
          ite_eq_right (mt ht.1 hp'), Nat.cast_zero, sub_zero]
        exact lt_norm_roundUp (hh r hr p hp q hq).2

end Copies

/-! ### The theorem -/

/-- **Many copies that are not equivalent.** Let `E` be a formula that defines an equivalence
relation on tuples in all models of the theory, and let `b` and `b'` be tuples in a model `N` that
are not equivalent. Let `S` be a closed set such that `b` and `b'` have the same type over the set
of those points of `S` that are obtained from `b`. Then there are a model `V` and elementary
embeddings `j i` of `N` into `V` that agree on `S`, such that the tuples `j i ∘ b` are pairwise not
equivalent.

The model `V` contains the stack of copies of `N` over `S`, without a shift. Suppose that two copies
of `b` are equivalent in it. Then neighbouring copies of `b` are also equivalent in the stack over
those points of `S` that are obtained from `b`, if its shift is so small that the formula `E` does
not see it. By transitivity, all copies of `b` in this stack are equivalent. But seen from a copy
that is far away, `b` and `b'` look the same, and so `b` and `b'` are equivalent. -/
theorem exists_copies_not_equiv {β : Type*} {N : Type w} [(lang line).Structure N] [Nonempty N]
    [N ⊨ theory] {F : Family line N} (hF : F.Fits) {E : (lang line).Formula (β ⊕ β)}
    (hE : ∀ (M : Type w) [(lang line).Structure M] [Nonempty M] [M ⊨ theory],
      Equivalence fun b b' : β → M => E.Realize (Sum.elim b b'))
    {b b' : β → N} (hb : ¬E.Realize (Sum.elim b b')) {S : Set N} (hS : F.Closed S)
    (h : (lang line).SameType (Sum.elim b' (↑) : β ⊕ ↥(Set.range (F.at b) ∩ S) → N)
      (Sum.elim b (↑))) :
    ∃ (V : Type w) (_ : (lang line).Structure V) (_ : Nonempty V) (_ : V ⊨ theory)
      (j : ℕ → N ↪ₑ[lang line] V), (∀ i l, ∀ x ∈ S, j i x = j l x) ∧
        ∀ i l, i < l → ¬E.Realize (Sum.elim (j i ∘ b) (j l ∘ b)) := by
  obtain ⟨Θ, K, H, hview⟩ := exists_view E
  -- the stack over `S` without a shift
  obtain ⟨D₀, hD₀⟩ := exists_isStack F hS 0
  have : Nonempty (Stack S) := ⟨layer S 0 (Classical.arbitrary N)⟩
  obtain ⟨V, _, _, _, E₀, i₀, hE₀, hi₀⟩ := D₀.exists_model_embeds
  refine ⟨V, inferInstance, inferInstance, inferInstance, fun i => ⟨i₀ ∘ layer S i, fun n φ x =>
    (((hi₀.trans (hD₀.embeds i)).sameDiagram x).sameType hF hE₀ φ).symm⟩,
    fun i l x hx => congrArg i₀ (layer_eq i l hx), fun i l hil hEil => hb ?_⟩
  -- the stack over the points that are obtained from `b`, with a small shift
  let C := Set.range (F.at b) ∩ S
  obtain ⟨s, hs, hs₀⟩ := ((eventually_sameView F S b Θ K H).and self_mem_nhdsWithin).exists
  obtain ⟨D, hD⟩ := exists_isStack F ((F.closed_range_at b).inter hS) s
  have : Nonempty (Stack C) := ⟨layer C 0 (Classical.arbitrary N)⟩
  obtain ⟨V', _, _, _, E₁, i₁, hE₁, hi₁⟩ := D.exists_model_embeds
  have hequiv := hE V'
  -- neighbouring copies of `b` are equivalent
  have h₁ (m : ℕ) : E.Realize (Sum.elim (i₁ ∘ layer C m ∘ b) (i₁ ∘ layer C (m + 1) ∘ b)) := by
    have := (hs D₀ D hD₀ hD i l m hil).congr (hi₁.sameDiagram _) (hi₀.sameDiagram _)
    rw [Sum.comp_elim, Sum.comp_elim] at this
    exact (hview E₁ E₀ hE₁ hE₀ _ _ this).2 hEil
  -- therefore all copies of `b` are equivalent
  have h₂ (m : ℕ) : E.Realize (Sum.elim (i₁ ∘ layer C 0 ∘ b) (i₁ ∘ layer C m ∘ b)) := by
    induction m with
    | zero => exact hequiv.refl _
    | succ m ih => exact hequiv.trans ih (h₁ m)
  -- a copy of `b` that is far away is also equivalent to `b'`
  obtain ⟨m, hm⟩ := (hD.eventually_sameView hs₀ (hF.sameDiagram hF h) Θ K H).exists
  have h₃ : E.Realize (Sum.elim (i₁ ∘ layer C 0 ∘ b') (i₁ ∘ layer C m ∘ b)) := by
    have := hm.congr (hi₁.sameDiagram _) (hi₁.sameDiagram _)
    rw [Sum.comp_elim, Sum.comp_elim] at this
    exact (hview E₁ E₁ hE₁ hE₁ _ _ this).1 (h₂ m)
  have h₄ := hequiv.trans (h₂ m) (hequiv.symm h₃)
  refine (((hi₁.trans (hD.embeds 0)).sameDiagram (Sum.elim b b')).sameType hF hE₁ E).2 ?_
  rw [Sum.comp_elim]
  exact h₄

end P0059
