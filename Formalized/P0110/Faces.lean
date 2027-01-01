module

public import Formalized.P0110.IsoOn

/-!
# P0110: the amalgam of three faces

Three structures `F₁`, `F₂`, `F₃` in `𝒦` are given, any two of which overlap. One can think of them
as the faces of a tetrahedron: the vertices are `F₁ ∩ F₂`, `F₂ ∩ F₃`, `F₃ ∩ F₁` and their common
part. If every face is spanned by its two vertices, which are independent over the common part, then
the union of the faces belongs to `𝒦` and the faces are strong in it: `P0110.PLS.faces`.

* `P0110.PLS.IsFace`: the hypothesis on one face `B` with the vertices `A` and `A'`.
* `P0110.PLS.IsFace.not_inc`, `P0110.PLS.IsFace.exists_line`: there is no incidence between `A \ A'`
  and `A' \ A`, and an edge between them lies on a line of `A ∩ A'`.
* `P0110.PLS.IsFace.side`: a lower bound for the predimension of a closed subset of a face.
* `P0110.PLS.IsFaces`: the hypothesis on three faces.
* `P0110.PLS.IsFaces.gain₁`: a closed subset `X` of the union that is not contained in the face `F₁`
  satisfies `δ (X ∩ F₁) < δ X`.
-/

@[expose] public section

namespace P0110

open Finset

namespace PLS

variable {Ω : Type*} [DecidableEq Ω] {S : PLS Ω} {A A' B X W W' F₁ F₂ F₃ : Finset Ω} {x y : Ω}

/-- Removing lines with at most two points does not increase the predimension. -/
theorem δ_le_of_lines (h : W ⊆ W')
    (hl : ∀ z ∈ W' \ W, S.kind z = .line ∧ #(S.ptsOn W' z) ≤ 2) : S.δ W ≤ S.δ W' := by
  obtain ⟨E, hE, rfl⟩ : ∃ E, Disjoint E W ∧ E ∪ W = W' :=
    ⟨W' \ W, sdiff_disjoint, sdiff_union_of_subset h⟩
  rw [union_sdiff_cancel_right hE] at hl
  clear h
  induction E using Finset.induction_on with
  | empty => simp
  | insert z E hz ih =>
    rw [disjoint_insert_left] at hE
    have hsub : E ∪ W ⊆ insert z E ∪ W := union_subset_union_left (subset_insert z E)
    have hpts : ∀ x, #(S.ptsOn (E ∪ W) x) ≤ #(S.ptsOn (insert z E ∪ W) x) := fun x =>
      card_le_card fun y hy => mem_ptsOn.2 ⟨hsub (mem_ptsOn.1 hy).1, (mem_ptsOn.1 hy).2⟩
    have h₁ := ih hE.2 fun x hx => ⟨(hl x (mem_insert_of_mem hx)).1,
      (hpts x).trans (hl x (mem_insert_of_mem hx)).2⟩
    have hz' := hl z (mem_insert_self z E)
    have h₂ := δ_insert_line (S := S) (W := E ∪ W) (l := z) (by simp [hz, hE.1]) hz'.1
    have h₃ := (hpts z).trans hz'.2
    rw [insert_union, h₂]
    omega

/-! ### One face -/

/-- The structure `B` in `𝒦` is a **face** with the vertices `A` and `A'`: these are strong subsets
of `B`, the predimension of `B` is the least one among all closed subsets that contain `A ∪ A'`, and
`A` and `A'` are independent over their intersection. -/
structure IsFace (S : PLS Ω) (B A A' : Finset Ω) : Prop where
  /-- The face belongs to `𝒦`. -/
  inK : S.InK B
  /-- The first vertex is strong. -/
  left : S.StrongIn B A
  /-- The second vertex is strong. -/
  right : S.StrongIn B A'
  /-- The face is spanned by its vertices. -/
  least : ∀ X, S.ClosedIn B X → A ∪ A' ⊆ X → S.δ B ≤ S.δ X
  /-- The vertices are independent over their intersection. -/
  δ_eq : S.δ B + S.δ (A ∩ A') = S.δ A + S.δ A'

open scoped Classical in
/-- The edges between `X ∩ A` and `X ∩ A'` that do not lie on a line of `X ∩ (A ∩ A')`. -/
noncomputable def loose (S : PLS Ω) (X A A' : Finset Ω) : Finset (Ω × Ω) :=
  (cross S.R (X ∩ A) (X ∩ A')).filter fun e =>
    ¬ ∃ l ∈ X ∩ (A ∩ A'), S.I e.1 l ∧ S.I e.2 l

theorem mem_loose {e : Ω × Ω} : e ∈ S.loose X A A' ↔ ((e.1 ∈ X ∧ e.1 ∈ A ∧ e.1 ∉ A') ∧
    (e.2 ∈ X ∧ e.2 ∈ A' ∧ e.2 ∉ A) ∧ S.Adj e.1 e.2) ∧
      ¬ ∃ l ∈ X ∩ (A ∩ A'), S.I e.1 l ∧ S.I e.2 l := by
  classical
  simp only [loose, mem_filter, mem_cross, mem_inter, Adj]
  tauto

namespace IsFace

theorem symm (h : S.IsFace B A A') : S.IsFace B A' A :=
  ⟨h.inK, h.right, h.left, by simpa only [union_comm] using h.least,
    by rw [inter_comm, h.δ_eq, add_comm]⟩

/-- The image of a face under an isomorphism is a face. -/
theorem image {Ω' : Type*} [DecidableEq Ω'] {T : PLS Ω'} {f : Ω → Ω'} (h : S.IsFace B A A')
    (hf : IsoOn S T f B) : T.IsFace (B.image f) (A.image f) (A'.image f) := by
  have hA := h.left.subset
  have hA' := h.right.subset
  refine ⟨(hf.inK_image subset_rfl).2 h.inK, ?_, ?_, fun X hX hAX => ?_, ?_⟩
  · rw [coe_image]
    exact (hf.strongIn_image subset_rfl hA).2 h.left
  · rw [coe_image]
    exact (hf.strongIn_image subset_rfl hA').2 h.right
  · rw [coe_image] at hX
    obtain ⟨X, hX', rfl⟩ := hf.exists_closedIn subset_rfl hX
    rw [hf.δ_image subset_rfl, hf.δ_image hX'.subset]
    refine h.least X hX' ((hf.image_subset_image_iff ?_ hX'.subset).1 (by rwa [image_union]))
    rw [coe_union]
    exact Set.union_subset hA hA'
  · rw [← image_inter_of_injOn _ _ (hf.injOn.mono (Set.union_subset hA hA')),
      hf.δ_image subset_rfl, hf.δ_image hA, hf.δ_image hA',
      hf.δ_image ((coe_subset.2 inter_subset_left).trans hA), h.δ_eq]

/-- A closed set between the union of the vertices and the face, with only neutral new elements. -/
theorem exists_hull (h : S.IsFace B A A') :
    ∃ J, S.ClosedIn B J ∧ A ∪ A' ⊆ J ∧ S.δ J = S.δ B ∧ cross S.I A A' = ∅ ∧
      (∀ x ∈ A \ A', ∀ y ∈ A' \ A, S.Adj x y → ∃ l ∈ A ∩ A', S.I x l ∧ S.I y l) ∧
      ∀ z ∈ J \ (A ∪ A'), S.Neutral J z := by
  obtain ⟨J, h₁, h₂, h₃, h₄⟩ := h.inK.good.submodular h.left.1 h.right.1
  have h₅ := h.least J h₂ h₁
  have h₆ := h.δ_eq
  obtain ⟨h₇, h₈, h₉⟩ := h₄ (by omega)
  exact ⟨J, h₂, h₁, by omega, h₇, h₈, h₉⟩

theorem not_inc (h : S.IsFace B A A') (hx : x ∈ A) (hx' : x ∉ A') (hy : y ∈ A') (hy' : y ∉ A) :
    ¬ (S.I x y ∨ S.I y x) := by
  obtain ⟨-, -, -, -, h, -⟩ := h.exists_hull
  exact fun hxy => notMem_empty (x, y) (h ▸ mem_cross.2 ⟨⟨⟨hx, hx'⟩, hy, hy'⟩, hxy⟩)

/-- An edge between the vertices has a supporting line in the common part. -/
theorem exists_line (h : S.IsFace B A A') (hx : x ∈ A) (hx' : x ∉ A') (hy : y ∈ A') (hy' : y ∉ A)
    (ha : S.Adj x y) : ∃ l ∈ A ∩ A', S.I x l ∧ S.I y l := by
  obtain ⟨-, -, -, -, -, h, -⟩ := h.exists_hull
  exact h x (mem_sdiff.2 ⟨hx, hx'⟩) y (mem_sdiff.2 ⟨hy, hy'⟩) ha

/-- The predimension of a closed subset `X` of a face is bounded from below by the predimensions of
its traces on the vertices. The correction is the number of edges between the vertices whose
supporting line is not in `X`. -/
theorem side (h : S.IsFace B A A') (hX : S.ClosedIn B X) :
    S.δ (X ∩ A) + S.δ (X ∩ A') ≤ S.δ X + S.δ (X ∩ (A ∩ A')) + #(S.loose X A A') := by
  classical
  obtain ⟨J, hJ, hAJ, hδ, -, -, hn⟩ := h.exists_hull
  -- the trace on the hull of the vertices
  have h₁ : S.δ (X ∩ J) ≤ S.δ X := by
    obtain ⟨Z, hZ, hZB, hle, -⟩ := h.inK.good.submodular hX hJ
    have := h.least Z hZB (hAJ.trans (subset_union_right.trans hZ))
    omega
  -- the neutral lines of the hull are removed
  have h₂ : S.δ (X ∩ (A ∪ A')) ≤ S.δ (X ∩ J) := by
    refine δ_le_of_lines (inter_subset_inter_left hAJ) fun z hz => ?_
    simp only [mem_sdiff, mem_inter, not_and] at hz
    have hz' := hn z (mem_sdiff.2 ⟨hz.1.2, hz.2 hz.1.1⟩)
    obtain ⟨u, hu⟩ := card_pos.1 (hz'.1 ▸ Nat.zero_lt_two : 0 < #(S.ptsOn J z))
    refine ⟨S.I_right (mem_ptsOn.1 hu).2, (card_le_card fun y hy => ?_).trans hz'.1.le⟩
    exact mem_ptsOn.2 ⟨(mem_inter.1 (mem_ptsOn.1 hy).1).2, (mem_ptsOn.1 hy).2⟩
  -- the crossing identity
  have key := crossing (S := S) (X ∩ A) (X ∩ A')
  have hI : cross S.I (X ∩ A) (X ∩ A') = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ hxy
    simp only [mem_cross, mem_inter, not_and] at hxy
    exact h.not_inc hxy.1.1.1.2 (hxy.1.1.2 hxy.1.1.1.1) hxy.1.2.1.2 (hxy.1.2.2 hxy.1.2.1.1) hxy.2
  have hT : #((cross S.R (X ∩ A) (X ∩ A')).filter fun e =>
      ∃ l ∈ X ∩ (A ∩ A'), S.I e.1 l ∧ S.I e.2 l) ≤
        #(S.tris (X ∩ A ∪ X ∩ A') \ (S.tris (X ∩ A) ∪ S.tris (X ∩ A'))) := by
    refine card_le_card_of_forall_subsingleton (fun e t => (t.1 = e.1 ∧ t.2.1 = e.2) ∨
      (t.1 = e.2 ∧ t.2.1 = e.1)) ?_ ?_
    · rintro ⟨x, y⟩ hxy
      simp only [mem_filter, mem_cross, mem_inter] at hxy
      obtain ⟨⟨hx, hr⟩, l, hl, hxl, hyl⟩ := hxy
      rcases hr with hr | hr
      · refine ⟨(x, y, l), ?_, .inl ⟨rfl, rfl⟩⟩
        simp only [mem_sdiff, mem_union, mem_tris, mem_inter]
        tauto
      · refine ⟨(y, x, l), ?_, .inr ⟨rfl, rfl⟩⟩
        simp only [mem_sdiff, mem_union, mem_tris, mem_inter]
        tauto
    · rintro ⟨p, q, l⟩ - ⟨x, y⟩ h₁ ⟨x', y'⟩ h₂
      simp only [mem_filter, mem_cross, mem_inter, Set.mem_ofPred_eq] at h₁ h₂
      grind
  have hL := card_filter_add_card_filter_not (s := cross S.R (X ∩ A) (X ∩ A'))
    fun e => ∃ l ∈ X ∩ (A ∩ A'), S.I e.1 l ∧ S.I e.2 l
  have hL' : #((cross S.R (X ∩ A) (X ∩ A')).filter fun e =>
      ¬ ∃ l ∈ X ∩ (A ∩ A'), S.I e.1 l ∧ S.I e.2 l) = #(S.loose X A A') := by
    rw [loose]
  rw [hI, card_empty, ← inter_union_distrib_left, ← inter_inter_distrib_left] at key
  rw [← inter_union_distrib_left] at hT
  omega

end IsFace

/-! ### Three faces -/

/-- The sets `F₁`, `F₂`, `F₃` are the **faces of a tetrahedron**: every one of them is a face whose
vertices are the intersections with the two others, and any two related elements lie in a common
face. -/
structure IsFaces (S : PLS Ω) (F₁ F₂ F₃ : Finset Ω) : Prop where
  /-- The first face. -/
  f₁ : S.IsFace F₁ (F₁ ∩ F₂) (F₃ ∩ F₁)
  /-- The second face. -/
  f₂ : S.IsFace F₂ (F₂ ∩ F₃) (F₁ ∩ F₂)
  /-- The third face. -/
  f₃ : S.IsFace F₃ (F₃ ∩ F₁) (F₂ ∩ F₃)
  /-- Related elements lie in a common face. -/
  rel : ∀ x ∈ F₁ ∪ F₂ ∪ F₃, ∀ y ∈ F₁ ∪ F₂ ∪ F₃, S.Rel x y →
    (x ∈ F₁ ∧ y ∈ F₁) ∨ (x ∈ F₂ ∧ y ∈ F₂) ∨ (x ∈ F₃ ∧ y ∈ F₃)

theorem union_rotate (F₁ F₂ F₃ : Finset Ω) : F₂ ∪ F₃ ∪ F₁ = F₁ ∪ F₂ ∪ F₃ := by
  rw [union_comm, union_assoc]

namespace IsFaces

theorem rotate (h : S.IsFaces F₁ F₂ F₃) : S.IsFaces F₂ F₃ F₁ := by
  refine ⟨h.f₂, h.f₃, h.f₁, ?_⟩
  rw [union_rotate]
  exact fun x hx y hy hr => by have := h.rel x hx y hy hr; tauto

/-- There is no incidence between two vertices of the first face, outside the common part. -/
theorem not_inc₁ (h : S.IsFaces F₁ F₂ F₃) {x y : Ω} (hx₁ : x ∈ F₁) (hx₂ : x ∈ F₂) (hx₃ : x ∉ F₃)
    (hy₁ : y ∈ F₁) (hy₃ : y ∈ F₃) (hy₂ : y ∉ F₂) : ¬ (S.I x y ∨ S.I y x) :=
  h.f₁.not_inc (mem_inter.2 ⟨hx₁, hx₂⟩) (fun h => hx₃ (mem_inter.1 h).1) (mem_inter.2 ⟨hy₃, hy₁⟩)
    fun h => hy₂ (mem_inter.1 h).2

/-- Every triangle is contained in a face. -/
theorem triangle (h : S.IsFaces F₁ F₂ F₃) {t : Ω × Ω × Ω} (ht : t ∈ S.tris (F₁ ∪ F₂ ∪ F₃)) :
    t ∈ S.tris F₁ ∨ t ∈ S.tris F₂ ∨ t ∈ S.tris F₃ := by
  obtain ⟨p, q, l⟩ := t
  simp only [mem_tris] at ht ⊢
  obtain ⟨⟨hp, hq, hl⟩, hr, hpl, hql⟩ := ht
  have h₁ := h.rel p hp q hq (.inr (.inr (.inl hr)))
  have h₂ := h.rel p hp l hl (.inl hpl)
  have h₃ := h.rel q hq l hl (.inl hql)
  have n₁ := h.not_inc₁ (x := p) (y := l)
  have n₁' := h.not_inc₁ (x := l) (y := p)
  have n₂ := h.rotate.not_inc₁ (x := p) (y := l)
  have n₂' := h.rotate.not_inc₁ (x := l) (y := p)
  have n₃ := h.rotate.rotate.not_inc₁ (x := p) (y := l)
  have n₃' := h.rotate.rotate.not_inc₁ (x := l) (y := p)
  grind

/-- The first face is closed in the union. -/
theorem closedIn₁ (h : S.IsFaces F₁ F₂ F₃) : S.ClosedIn ↑(F₁ ∪ F₂ ∪ F₃) F₁ := by
  -- elements of the first face that are incident with an element outside
  have key : ∀ z ∈ F₁ ∪ F₂ ∪ F₃, z ∉ F₁ → ∀ u ∈ F₁, (S.I u z ∨ S.I z u) →
      (z ∈ F₂ → u ∈ F₂) ∧ (z ∈ F₃ → u ∈ F₃) := by
    intro z hz hz' u hu hr
    have h₁ := h.rel u (by simp [hu]) z hz (hr.elim .inl fun h => .inr (.inl h))
    have n₂ := h.rotate.not_inc₁ (x := z) (y := u)
    have n₃ := h.rotate.rotate.not_inc₁ (x := u) (y := z)
    grind
  refine ⟨by simp, fun l hl u hu v hv huv ha hul hvl => ?_,
    fun u hu l hl l' hl' hll hul hul' => ?_⟩
  · by_contra hl'
    have hu' := key l hl hl' u hu (.inl hul)
    have hv' := key l hl hl' v hv (.inl hvl)
    rcases (by simpa [hl'] using hl : l ∈ F₂ ∨ l ∈ F₃) with h₂ | h₃
    · exact hl' (mem_inter.1 (h.f₂.right.1.line l h₂ u (mem_inter.2 ⟨hu, hu'.1 h₂⟩) v
        (mem_inter.2 ⟨hv, hv'.1 h₂⟩) huv ha hul hvl)).1
    · exact hl' (mem_inter.1 (h.f₃.left.1.line l h₃ u (mem_inter.2 ⟨hu'.2 h₃, hu⟩) v
        (mem_inter.2 ⟨hv'.2 h₃, hv⟩) huv ha hul hvl)).2
  · by_contra hu'
    have h₁ := key u hu hu' l hl (.inr hul)
    have h₁' := key u hu hu' l' hl' (.inr hul')
    rcases (by simpa [hu'] using hu : u ∈ F₂ ∨ u ∈ F₃) with h₂ | h₃
    · exact hu' (mem_inter.1 (h.f₂.right.1.point u h₂ l (mem_inter.2 ⟨hl, h₁.1 h₂⟩) l'
        (mem_inter.2 ⟨hl', h₁'.1 h₂⟩) hll hul hul')).1
    · exact hu' (mem_inter.1 (h.f₃.left.1.point u h₃ l (mem_inter.2 ⟨h₁.2 h₃, hl⟩) l'
        (mem_inter.2 ⟨h₁'.2 h₃, hl'⟩) hll hul hul')).2

end IsFaces

/-- Inclusion and exclusion for three sets. -/
theorem sum_union_three {T : Type*} [DecidableEq T] (G₁ G₂ G₃ : Finset T) (f : T → ℤ) :
    ∑ t ∈ G₁ ∪ G₂ ∪ G₃, f t + ∑ t ∈ G₁ ∩ G₂, f t + ∑ t ∈ G₂ ∩ G₃, f t + ∑ t ∈ G₃ ∩ G₁, f t =
      ∑ t ∈ G₁, f t + ∑ t ∈ G₂, f t + ∑ t ∈ G₃, f t + ∑ t ∈ G₁ ∩ G₂ ∩ G₃, f t := by
  have h₁ := sum_union_inter (s₁ := G₁ ∪ G₂) (s₂ := G₃) (f := f)
  have h₂ := sum_union_inter (s₁ := G₁) (s₂ := G₂) (f := f)
  have h₃ := sum_union_inter (s₁ := G₃ ∩ G₁) (s₂ := G₂ ∩ G₃) (f := f)
  rw [show (G₁ ∪ G₂) ∩ G₃ = G₃ ∩ G₁ ∪ G₂ ∩ G₃ by grind] at h₁
  rw [show G₃ ∩ G₁ ∩ (G₂ ∩ G₃) = G₁ ∩ G₂ ∩ G₃ by grind] at h₃
  linarith

namespace IsFaces

/-- Inclusion and exclusion for the predimension. -/
theorem δ_eq (h : S.IsFaces F₁ F₂ F₃) (hX : X ⊆ F₁ ∪ F₂ ∪ F₃) :
    S.δ X + S.δ (X ∩ (F₁ ∩ F₂)) + S.δ (X ∩ (F₂ ∩ F₃)) + S.δ (X ∩ (F₃ ∩ F₁)) =
      S.δ (X ∩ F₁) + S.δ (X ∩ F₂) + S.δ (X ∩ F₃) + S.δ (X ∩ (F₁ ∩ F₂ ∩ F₃)) := by
  classical
  have key {T : Type _} [DecidableEq T] (g : Finset Ω → Finset T)
      (hg : ∀ Y Z, g (Y ∩ Z) = g Y ∩ g Z)
      (hu : g X ⊆ g (X ∩ F₁) ∪ g (X ∩ F₂) ∪ g (X ∩ F₃)) (f : T → ℤ) :
      ∑ t ∈ g X, f t + ∑ t ∈ g (X ∩ (F₁ ∩ F₂)), f t + ∑ t ∈ g (X ∩ (F₂ ∩ F₃)), f t +
        ∑ t ∈ g (X ∩ (F₃ ∩ F₁)), f t = ∑ t ∈ g (X ∩ F₁), f t + ∑ t ∈ g (X ∩ F₂), f t +
          ∑ t ∈ g (X ∩ F₃), f t + ∑ t ∈ g (X ∩ (F₁ ∩ F₂ ∩ F₃)), f t := by
    have h₁ := sum_union_three (g (X ∩ F₁)) (g (X ∩ F₂)) (g (X ∩ F₃)) f
    rw [← hg, ← hg, ← hg, ← hg, ← inter_inter_distrib_left, ← inter_inter_distrib_left,
      ← inter_inter_distrib_left, ← inter_inter_distrib_left] at h₁
    rwa [hu.antisymm (union_subset (union_subset ?_ ?_) ?_)]
    all_goals
      rw [hg]
      exact inter_subset_left
  have hr : ∀ x ∈ X, ∀ y ∈ X, S.Rel x y → (x ∈ F₁ ∧ y ∈ F₁) ∨ (x ∈ F₂ ∧ y ∈ F₂) ∨
      (x ∈ F₃ ∧ y ∈ F₃) := fun x hx y hy => h.rel x (hX hx) y (hX hy)
  have k₀ := key id (fun _ _ => rfl) (fun x hx => by
    have := hX hx
    simp only [id, mem_union, mem_inter] at hx this ⊢
    grind) fun x => weight (S.kind x)
  have k₁ := key (pairs S.I) (fun Y Z => by ext; simp only [mem_pairs, mem_inter]; grind)
    (fun e he => by
      simp only [mem_pairs, mem_union, mem_inter] at he ⊢
      have := hr _ he.1.1 _ he.1.2 (.inl he.2)
      grind) fun _ => 1
  have k₂ := key (pairs S.R) (fun Y Z => by ext; simp only [mem_pairs, mem_inter]; grind)
    (fun e he => by
      simp only [mem_pairs, mem_union, mem_inter] at he ⊢
      have := hr _ he.1.1 _ he.1.2 (.inr (.inr (.inl he.2)))
      grind) fun _ => 1
  have k₃ := key S.tris (fun Y Z => by ext; simp only [mem_tris, mem_inter]; grind)
    (fun t ht => by
      have ht' : t ∈ S.tris (F₁ ∪ F₂ ∪ F₃) := by
        rw [mem_tris] at ht ⊢
        exact ⟨⟨hX ht.1.1, hX ht.1.2.1, hX ht.1.2.2⟩, ht.2⟩
      have := h.triangle ht'
      simp only [mem_tris, mem_union, mem_inter] at ht this ⊢
      grind) fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one, id] at k₀ k₁ k₂ k₃
  simp only [δ]
  linarith

/-- The edges between the third vertex and the first face whose supporting line is not in `X` are
counted by the incidences of the third vertex with these lines. -/
theorem card_loose_le (h : S.IsFaces F₁ F₂ F₃) (hX : S.ClosedIn ↑(F₁ ∪ F₂ ∪ F₃) X) :
    #(S.loose (X ∩ F₂) (F₂ ∩ F₃) (F₁ ∩ F₂)) + #(S.loose (X ∩ F₃) (F₃ ∩ F₁) (F₂ ∩ F₃)) ≤
      #(cross S.I (X ∩ (F₂ ∩ F₃)) (F₁ ∩ F₂)) := by
  classical
  rw [← card_image_of_injective (S.loose (X ∩ F₂) _ _) Prod.swap_injective,
    ← card_union_of_disjoint]
  · refine card_le_card_of_forall_subsingleton (fun e i => e.2 = i.1 ∧ S.Adj e.1 e.2 ∧
      e.1 ∈ X ∧ S.I e.1 i.2 ∧ i.2 ∈ F₁ ∧ i.2 ∉ X) ?_ ?_
    · intro e he
      rcases mem_union.1 he with he | he
      · obtain ⟨⟨a, b⟩, he₁, rfl⟩ := mem_image.1 he
        obtain ⟨⟨ha, hb, hab⟩, hn⟩ := mem_loose.1 he₁
        obtain ⟨l, hl, hal, hbl⟩ := h.f₂.exists_line ha.2.1 ha.2.2 hb.2.1 hb.2.2 hab
        simp only [mem_inter, not_exists, not_and] at ha hb hl hn
        have hlX : l ∉ X := fun h' => hn l ⟨⟨h', hl.1.1⟩, hl⟩ hal hbl
        refine ⟨(a, l), mem_cross.2 ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, .inl hal⟩, rfl, hab.symm, hb.1.1, hbl,
          hl.2.1, hlX⟩
        · exact mem_inter.2 ⟨ha.1.1, mem_inter.2 ha.2.1⟩
        · exact fun h' => ha.2.2 (mem_inter.1 h').1 (mem_inter.1 h').2
        · exact mem_inter.2 hl.2
        · exact fun h' => hlX (mem_inter.1 h').1
      · obtain ⟨b, a⟩ := e
        obtain ⟨⟨hb, ha, hab⟩, hn⟩ := mem_loose.1 he
        obtain ⟨l, hl, hbl, hal⟩ := h.f₃.exists_line hb.2.1 hb.2.2 ha.2.1 ha.2.2 hab
        simp only [mem_inter, not_exists, not_and] at ha hb hl hn
        have hlX : l ∉ X := fun h' => hn l ⟨⟨h', hl.1.1⟩, hl⟩ hbl hal
        refine ⟨(a, l), mem_cross.2 ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, .inl hal⟩, rfl, hab, hb.1.1, hbl,
          hl.1.2, hlX⟩
        · exact mem_inter.2 ⟨ha.1.1, mem_inter.2 ha.2.1⟩
        · exact fun h' => ha.2.2 ha.2.1.2 (mem_inter.1 h').1
        · exact mem_inter.2 ⟨hl.1.2, hl.2.1⟩
        · exact fun h' => hlX (mem_inter.1 h').1
    · rintro ⟨a, l⟩ - ⟨b, a'⟩ ⟨-, rfl, h₁, h₂, h₃, h₄, h₅⟩ ⟨b', a''⟩ ⟨-, he, h₁', h₂', h₃', -, -⟩
      obtain rfl : a'' = a' := he
      exact Prod.ext (hX.eq_of_line (by simp [h₄]) h₅ h₂ h₂' h₃ h₃'
        (h₁.symm.kind_eq h₁'.symm)) rfl
  · rw [disjoint_left]
    rintro ⟨b, a⟩ he he'
    obtain ⟨⟨a', b'⟩, he₁, he₂⟩ := mem_image.1 he
    obtain ⟨rfl, rfl⟩ : b' = b ∧ a' = a := by simpa using he₂
    have h₁ := (mem_loose.1 he₁).1
    have h₂ := (mem_loose.1 he').1
    simp only [mem_inter] at h₁ h₂
    tauto

/-- The predimension of a closed set that is not contained in the first face is larger than that of
its trace on this face. -/
theorem gain₁ (h : S.IsFaces F₁ F₂ F₃) (hX : S.ClosedIn ↑(F₁ ∪ F₂ ∪ F₃) X) (hn : ¬ X ⊆ F₁) :
    S.δ (X ∩ F₁) < S.δ X := by
  have hXU : X ⊆ F₁ ∪ F₂ ∪ F₃ := coe_subset.1 hX.subset
  have hX₂ : S.ClosedIn F₂ (X ∩ F₂) := hX.inter_right (by simp [Set.subset_def]; tauto)
  have hX₃ : S.ClosedIn F₃ (X ∩ F₃) := hX.inter_right (by simp [Set.subset_def]; tauto)
  have hδ := h.δ_eq hXU
  have e₁ : X ∩ F₂ ∩ (F₂ ∩ F₃) = X ∩ (F₂ ∩ F₃) := by grind
  have e₂ : X ∩ F₂ ∩ (F₁ ∩ F₂) = X ∩ (F₁ ∩ F₂) := by grind
  have e₃ : X ∩ F₃ ∩ (F₃ ∩ F₁) = X ∩ (F₃ ∩ F₁) := by grind
  have e₄ : X ∩ F₃ ∩ (F₂ ∩ F₃) = X ∩ (F₂ ∩ F₃) := by grind
  by_cases hv : X ∩ (F₂ ∩ F₃) ⊆ F₁ ∩ F₂
  · -- the third vertex contributes nothing
    have e₅ : X ∩ (F₁ ∩ F₂ ∩ F₃) = X ∩ (F₂ ∩ F₃) := by grind
    have h₂ := h.f₂.inK.good.δ_inter_le h.f₂.right hX₂
    have h₃ := h.f₃.inK.good.δ_inter_le h.f₃.left hX₃
    obtain ⟨x, hx, hx₁⟩ := not_subset.1 hn
    rw [e₂] at h₂
    rw [e₃] at h₃
    rw [e₅] at hδ
    rcases (by simpa [hx₁] using hXU hx : x ∈ F₂ ∨ x ∈ F₃) with hx₂ | hx₃
    · have := h.f₂.inK.good.gain h.f₂.right hX₂ fun h' =>
        hx₁ (mem_inter.1 (h' (mem_inter.2 ⟨hx, hx₂⟩))).1
      rw [e₂] at this
      omega
    · have := h.f₃.inK.good.gain h.f₃.left hX₃ fun h' =>
        hx₁ (mem_inter.1 (h' (mem_inter.2 ⟨hx, hx₃⟩))).2
      rw [e₃] at this
      omega
  · have h₂ := h.f₂.side hX₂
    have h₃ := h.f₃.side hX₃
    rw [e₁, e₂, show X ∩ F₂ ∩ (F₂ ∩ F₃ ∩ (F₁ ∩ F₂)) = X ∩ (F₁ ∩ F₂ ∩ F₃) by grind] at h₂
    rw [e₃, e₄, show X ∩ F₃ ∩ (F₃ ∩ F₁ ∩ (F₂ ∩ F₃)) = X ∩ (F₁ ∩ F₂ ∩ F₃) by grind] at h₃
    have h₄ := h.card_loose_le hX
    have h₅ := h.f₂.inK.good.gain h.f₂.right (X := X ∩ (F₂ ∩ F₃))
      (by rw [← e₁]; exact hX₂.inter h.f₂.left.1) hv
    rw [show X ∩ (F₂ ∩ F₃) ∩ (F₁ ∩ F₂) = X ∩ (F₁ ∩ F₂ ∩ F₃) by grind] at h₅
    omega

/-- The union of the faces belongs to `𝒦`, and every face is strong in it. -/
theorem inK_and_strongIn (h : S.IsFaces F₁ F₂ F₃) :
    S.InK (F₁ ∪ F₂ ∪ F₃) ∧ S.StrongIn ↑(F₁ ∪ F₂ ∪ F₃) F₁ ∧ S.StrongIn ↑(F₁ ∪ F₂ ∪ F₃) F₂ ∧
      S.StrongIn ↑(F₁ ∪ F₂ ∪ F₃) F₃ := by
  have h₂ := h.rotate
  have h₃ := h.rotate.rotate
  have e₂ : F₂ ∪ F₃ ∪ F₁ = F₁ ∪ F₂ ∪ F₃ := union_rotate _ _ _
  have e₃ : F₃ ∪ F₁ ∪ F₂ = F₁ ∪ F₂ ∪ F₃ := (union_rotate _ _ _).trans e₂
  have c₂ := h₂.closedIn₁
  have c₃ := h₃.closedIn₁
  have g₂ := fun X => h₂.gain₁ (X := X)
  have g₃ := fun X => h₃.gain₁ (X := X)
  rw [e₂] at c₂ g₂
  rw [e₃] at c₃ g₃
  exact inK_of_cover h.closedIn₁ c₂ c₃ h.f₁.inK h.f₂.inK h.f₃.inK (fun X => h.gain₁) g₂ g₃

/-- The predimension of the union of the faces. -/
theorem δ_union (h : S.IsFaces F₁ F₂ F₃) :
    S.δ (F₁ ∪ F₂ ∪ F₃) + 2 * S.δ (F₁ ∩ F₂ ∩ F₃) =
      S.δ (F₁ ∩ F₂) + S.δ (F₂ ∩ F₃) + S.δ (F₃ ∩ F₁) := by
  have hδ := h.δ_eq subset_rfl
  have h₁ := h.f₁.δ_eq
  have h₂ := h.f₂.δ_eq
  have h₃ := h.f₃.δ_eq
  rw [show F₁ ∩ F₂ ∩ (F₃ ∩ F₁) = F₁ ∩ F₂ ∩ F₃ by grind] at h₁
  rw [show F₂ ∩ F₃ ∩ (F₁ ∩ F₂) = F₁ ∩ F₂ ∩ F₃ by grind] at h₂
  rw [show F₃ ∩ F₁ ∩ (F₂ ∩ F₃) = F₁ ∩ F₂ ∩ F₃ by grind] at h₃
  have e {Y : Finset Ω} (hY : Y ⊆ F₁ ∪ F₂ ∪ F₃) : (F₁ ∪ F₂ ∪ F₃) ∩ Y = Y := inter_eq_right.2 hY
  rw [e (by grind), e (by grind), e (by grind), e (by grind), e (by grind), e (by grind),
    e (by grind)] at hδ
  linarith

end IsFaces

/-- **The amalgam of three faces.** Let `F₁`, `F₂`, `F₃` be structures in `𝒦` whose pairwise
intersections are strong in them, and suppose that related elements lie in a common face. If every
face has the least predimension among its closed subsets that contain the intersections with the two
others, and if these are independent over `F₁ ∩ F₂ ∩ F₃`, then the union belongs to `𝒦`, and the
faces are strong in it. -/
theorem faces (k₁ : S.InK F₁) (k₂ : S.InK F₂) (k₃ : S.InK F₃)
    (s₁₂ : S.StrongIn F₁ (F₁ ∩ F₂)) (s₁₃ : S.StrongIn F₁ (F₁ ∩ F₃))
    (s₂₁ : S.StrongIn F₂ (F₁ ∩ F₂)) (s₂₃ : S.StrongIn F₂ (F₂ ∩ F₃))
    (s₃₁ : S.StrongIn F₃ (F₁ ∩ F₃)) (s₃₂ : S.StrongIn F₃ (F₂ ∩ F₃))
    (hrel : ∀ x ∈ F₁ ∪ F₂ ∪ F₃, ∀ y ∈ F₁ ∪ F₂ ∪ F₃, S.Rel x y →
      (x ∈ F₁ ∧ y ∈ F₁) ∨ (x ∈ F₂ ∧ y ∈ F₂) ∨ (x ∈ F₃ ∧ y ∈ F₃))
    (m₁ : ∀ X, S.ClosedIn F₁ X → F₁ ∩ F₂ ∪ F₁ ∩ F₃ ⊆ X → S.δ F₁ ≤ S.δ X)
    (m₂ : ∀ X, S.ClosedIn F₂ X → F₁ ∩ F₂ ∪ F₂ ∩ F₃ ⊆ X → S.δ F₂ ≤ S.δ X)
    (m₃ : ∀ X, S.ClosedIn F₃ X → F₁ ∩ F₃ ∪ F₂ ∩ F₃ ⊆ X → S.δ F₃ ≤ S.δ X)
    (e₁ : S.δ F₁ + S.δ (F₁ ∩ F₂ ∩ F₃) = S.δ (F₁ ∩ F₂) + S.δ (F₁ ∩ F₃))
    (e₂ : S.δ F₂ + S.δ (F₁ ∩ F₂ ∩ F₃) = S.δ (F₁ ∩ F₂) + S.δ (F₂ ∩ F₃))
    (e₃ : S.δ F₃ + S.δ (F₁ ∩ F₂ ∩ F₃) = S.δ (F₁ ∩ F₃) + S.δ (F₂ ∩ F₃)) :
    S.InK (F₁ ∪ F₂ ∪ F₃) ∧ S.StrongIn ↑(F₁ ∪ F₂ ∪ F₃) F₁ ∧
      S.StrongIn ↑(F₁ ∪ F₂ ∪ F₃) F₂ ∧ S.StrongIn ↑(F₁ ∪ F₂ ∪ F₃) F₃ ∧
      S.δ (F₁ ∪ F₂ ∪ F₃) + 2 * S.δ (F₁ ∩ F₂ ∩ F₃) =
        S.δ (F₁ ∩ F₂) + S.δ (F₁ ∩ F₃) + S.δ (F₂ ∩ F₃) := by
  have h : S.IsFaces F₁ F₂ F₃ := by
    refine ⟨⟨k₁, s₁₂, by rwa [inter_comm F₃], by rwa [inter_comm F₃], ?_⟩,
      ⟨k₂, s₂₃, s₂₁, by rwa [union_comm (F₂ ∩ F₃)], ?_⟩,
      ⟨k₃, by rwa [inter_comm F₃], s₃₂, by rwa [inter_comm F₃], ?_⟩, hrel⟩
    · rw [show F₁ ∩ F₂ ∩ (F₃ ∩ F₁) = F₁ ∩ F₂ ∩ F₃ by grind, inter_comm F₃, e₁]
    · rw [show F₂ ∩ F₃ ∩ (F₁ ∩ F₂) = F₁ ∩ F₂ ∩ F₃ by grind, e₂, add_comm]
    · rw [show F₃ ∩ F₁ ∩ (F₂ ∩ F₃) = F₁ ∩ F₂ ∩ F₃ by grind, inter_comm F₃, e₃]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.inK_and_strongIn
  have := h.δ_union
  rw [inter_comm F₃] at this
  exact ⟨h₁, h₂, h₃, h₄, by linarith⟩

end PLS

end P0110
