module

public import Formalized.Common.ExtendDefinable
public import Formalized.P0111.Geometry
public import Formalized.P0111.Supports

/-!
# P0111: the points and lines of a monster model

Let `S` be a rich structure, and let `𝕄` be a monster model of the theory of the graph of its
points. A line of `S` is a definable set of points, and so it has an extension along every
elementary embedding of the graph into `𝕄`. We call these extensions the lines of `𝕄`.

* `P0111.Elem S 𝕄`: the type of the points and lines of `𝕄`.
* `P0111.Elem.of g z`: the image of `z` under the elementary embedding `g`.
* `P0111.geometry`: the structure of points and lines on `𝕄` has the properties in
  `P0111.Geometry`. They follow from the corresponding properties of `S`, because every countable
  set of points and lines is contained in the image of one elementary embedding.
-/

@[expose] public section

namespace P0111

open Finset Str FirstOrder FirstOrder.Language

open scoped FirstOrder.Language.AutGroup

variable {S : Str ℕ} {𝕄 : Type 1} [Language.graph.Structure 𝕄]

variable (S 𝕄) in
/-- The points and lines of `𝕄`. Such an element is a pair of a level and a set of elements of `𝕄`,
namely the extension of the trace of an element of `S`. -/
def Elem : Type 1 :=
  {w : ℕ × Set 𝕄 // ∃ (g : S.Pt ↪ₑ[Language.graph] 𝕄) (z : ℕ), w = (S.lev z, g.extend (S.trace z))}

namespace Elem

/-- The image of an element of `S` under an elementary embedding. -/
noncomputable def of (g : S.Pt ↪ₑ[Language.graph] 𝕄) (z : ℕ) : Elem S 𝕄 :=
  ⟨(S.lev z, g.extend (S.trace z)), g, z, rfl⟩

theorem exists_of (w : Elem S 𝕄) : ∃ g z, of g z = w := by
  obtain ⟨g, z, h⟩ := w.2
  exact ⟨g, z, Subtype.ext h.symm⟩

theorem ext {w w' : Elem S 𝕄} (h₁ : w.1.1 = w'.1.1) (h₂ : w.1.2 = w'.1.2) : w = w' :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem of_injective (hS : Rich S) (g : S.Pt ↪ₑ[Language.graph] 𝕄) : Function.Injective (of g) :=
  fun z z' h => by
    obtain ⟨F, -, hF⟩ := hS.definable_trace z
    obtain ⟨F', -, hF'⟩ := hS.definable_trace z'
    have h := congrArg Subtype.val h
    exact hS.trace_injective (congrArg Prod.fst h)
      ((ElementaryEmbedding.extend_inj hF hF').1 (congrArg Prod.snd h))

/-- The image of `z` depends only on the values of the embedding at finitely many points. -/
theorem exists_of_congr (hS : Rich S) (z : ℕ) : ∃ F : Set S.Pt, F.Finite ∧
    ∀ g g' : S.Pt ↪ₑ[Language.graph] 𝕄, (∀ x ∈ F, g x = g' x) → of g z = of g' z := by
  obtain ⟨F, hF, hF'⟩ := hS.definable_trace z
  exact ⟨F, hF, fun g g' h => ext rfl (ElementaryEmbedding.extend_congr hF' h)⟩

theorem of_comp (hS : Rich S) (g : S.Pt ↪ₑ[Language.graph] 𝕄)
    {c : S.Pt ≃[Language.graph] S.Pt} {σ : Equiv.Perm ℕ} (hσ : σ ∈ S.autFix ∅)
    (h : ∀ x : S.Pt, σ x.1 = (c x).1) (z : ℕ) :
    of (g.comp c.toElementaryEmbedding) z = of g (σ z) := by
  obtain ⟨F, -, hF⟩ := hS.definable_trace z
  refine ext (hσ.1 z).symm ((ElementaryEmbedding.extend_comp_equiv hF g c).trans ?_)
  refine congrArg g.extend (Set.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := c.surjective x
  rw [c.injective.mem_set_image]
  change (x.1 = z ∨ S.I x.1 z) ↔ ((c x).1 = σ z ∨ S.I (c x).1 (σ z))
  rw [← h, σ.injective.eq_iff, hσ.2.1]

/-! ### The action of the automorphisms -/

theorem extend_equiv (hS : Rich S) (g : S.Pt ↪ₑ[Language.graph] 𝕄) (τ : 𝕄 ≃[Language.graph] 𝕄)
    (z : ℕ) : (τ.toElementaryEmbedding.comp g).extend (S.trace z) =
      τ '' g.extend (S.trace z) := by
  obtain ⟨F, -, hF⟩ := hS.definable_trace z
  exact ElementaryEmbedding.extend_equiv_comp hF g τ

/-- The action of the automorphisms of `𝕄` on its points and lines. -/
def smul (hS : Rich S) (τ : 𝕄 ≃[Language.graph] 𝕄) (w : Elem S 𝕄) : Elem S 𝕄 :=
  ⟨(w.1.1, τ '' w.1.2), by
    obtain ⟨g, z, h⟩ := w.2
    exact ⟨τ.toElementaryEmbedding.comp g, z, by rw [h, extend_equiv hS]⟩⟩

theorem smul_of (hS : Rich S) (τ : 𝕄 ≃[Language.graph] 𝕄) (g : S.Pt ↪ₑ[Language.graph] 𝕄) (z : ℕ) :
    smul hS τ (of g z) = of (τ.toElementaryEmbedding.comp g) z :=
  ext rfl (extend_equiv hS g τ z).symm

/-- The structure of points and lines on `𝕄`. A point lies on a line if the corresponding sets are
contained in each other. Two points are adjacent if they are the images of adjacent points under an
elementary embedding. -/
def str (hS : Rich S) : Str (Elem S 𝕄) where
  lev w := w.1.1
  I w w' := w.1.1 = 0 ∧ w'.1.1 ≠ 0 ∧ w.1.2 ⊆ w'.1.2
  R w w' := ∃ g z z', of g z = w ∧ of g z' = w' ∧ S.R z z'
  I_left h := h.1
  I_right h := h.2.1
  R_left := by
    rintro _ _ ⟨g, z, z', rfl, rfl, h⟩
    exact S.R_left h
  R_symm := by
    rintro _ _ ⟨g, z, z', rfl, rfl, h⟩
    exact ⟨g, z', z, rfl, rfl, S.R_symm h⟩
  R_irrefl := by
    rintro _ ⟨g, z, z', rfl, h, h'⟩
    rw [of_injective hS g h] at h'
    exact S.R_irrefl z h'

theorem isoOn_smul (hS : Rich S) (σ : 𝕄 ≃[Language.graph] 𝕄) :
    IsoOn (str hS) (str hS) (smul hS σ) Set.univ := by
  have hR : ∀ (σ : 𝕄 ≃[Language.graph] 𝕄) (w w' : Elem S 𝕄), (str hS).R w w' →
      (str hS).R (smul hS σ w) (smul hS σ w') := by
    rintro σ _ _ ⟨g, z, z', rfl, rfl, h⟩
    exact ⟨_, z, z', (smul_of hS σ g z).symm, (smul_of hS σ g z').symm, h⟩
  have hinv : ∀ w : Elem S 𝕄, smul hS σ.symm (smul hS σ w) = w := fun w => by
    refine Elem.ext rfl ((Set.image_comp σ.symm σ _).symm.trans ?_)
    exact (Set.image_congr fun x _ => σ.symm_apply_apply x).trans (Set.image_id _)
  refine ⟨(Function.LeftInverse.injective hinv).injOn, fun _ _ => rfl, fun w _ w' _ => ?_,
    fun w _ w' _ => ⟨fun h => ?_, hR σ w w'⟩⟩
  · exact and_congr_right fun _ => and_congr_right fun _ =>
      Set.image_subset_image_iff σ.injective
  · have := hR σ.symm _ _ h
    rwa [hinv, hinv] at this

/-! ### Embeddings of the graph into the monster model -/

theorem trace_of_lev {z : ℕ} (hz : S.lev z = 0) : S.trace z = {⟨z, hz⟩} :=
  Set.ext fun _ => (mem_trace_of_lev hz).trans
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem extend_trace_of_lev (g : S.Pt ↪ₑ[Language.graph] 𝕄) {z : ℕ} (hz : S.lev z = 0) :
    g.extend (S.trace z) = {g ⟨z, hz⟩} :=
  (congrArg g.extend (trace_of_lev hz)).trans (g.extend_singleton _)

theorem eq_of_of_eq {g g' : S.Pt ↪ₑ[Language.graph] 𝕄} {z z' : ℕ} (h : of g z = of g' z')
    {hz : S.lev z = 0} {hz' : S.lev z' = 0} : g ⟨z, hz⟩ = g' ⟨z', hz'⟩ := by
  have h := congrArg (fun w => w.1.2) h
  change g.extend (S.trace z) = g'.extend (S.trace z') at h
  rw [extend_trace_of_lev g hz, extend_trace_of_lev g' hz'] at h
  exact Set.singleton_injective h

variable (hS : Rich S) (h𝕄 : Language.graph.IsMonster Cardinal.univ.{0, 1} 𝕄)

include hS

theorem isoOn_of (g : S.Pt ↪ₑ[Language.graph] 𝕄) : IsoOn S (str hS) (of g) Set.univ := by
  refine ⟨(of_injective hS g).injOn, fun _ _ => rfl, fun z _ z' _ => ?_, fun z _ z' _ => ?_⟩
  · obtain ⟨F, -, hF⟩ := hS.definable_trace z
    obtain ⟨F', -, hF'⟩ := hS.definable_trace z'
    exact ((and_congr_right fun _ => and_congr_right fun _ =>
      ElementaryEmbedding.extend_subset_iff (g := g) hF hF')).trans inc_iff_trace_subset.symm
  · refine ⟨fun ⟨g', x, x', h₁, h₂, h⟩ => ?_, fun h => ⟨g, z, z', rfl, rfl, h⟩⟩
    have hx := S.R_left h
    have hx' := S.R_left (S.R_symm h)
    have hz : S.lev z = 0 := (congrArg (fun w => w.1.1) h₁).symm.trans hx
    have hz' : S.lev z' = 0 := (congrArg (fun w => w.1.1) h₂).symm.trans hx'
    have e₁ : g' ⟨x, hx⟩ = g ⟨z, hz⟩ := eq_of_of_eq h₁
    have e₂ : g' ⟨x', hx'⟩ = g ⟨z', hz'⟩ := eq_of_of_eq h₂
    have k₁ := g'.map_rel Language.adj ![⟨x, hx⟩, ⟨x', hx'⟩]
    have k₂ := g.map_rel Language.adj ![⟨z, hz⟩, ⟨z', hz'⟩]
    have e₃ : g' ∘ ![⟨x, hx⟩, ⟨x', hx'⟩] = g ∘ ![⟨z, hz⟩, ⟨z', hz'⟩] := by
      funext i
      fin_cases i
      exacts [e₁, e₂]
    rw [e₃] at k₁
    exact k₂.1 (k₁.2 h)

/-- For every countable set of elements of `𝕄` there is an elementary embedding of the graph whose
image contains this set. Its values at finitely many points can be prescribed. -/
theorem exists_embedding [𝕄 ⊨ Language.graph.completeTheory S.Pt] {ι : Type*} [Finite ι]
    {b : ι → S.Pt} {b' : ι → 𝕄} (h : Language.graph.SameType b b') {A : Set 𝕄}
    (hA : A.Countable) : ∃ g : S.Pt ↪ₑ[Language.graph] 𝕄, A ⊆ Set.range g ∧ g ∘ b = b' :=
  have := hS.infinite_pt
  CountablyCategorical.exists_elementaryEmbedding hS.hasFinitelyManyOrbits h hA

omit hS in
include h𝕄 in
/-- Any two elementary embeddings of the graph into `𝕄` are conjugate. -/
theorem exists_equiv_comp (g g' : S.Pt ↪ₑ[Language.graph] 𝕄) :
    ∃ τ : 𝕄 ≃[Language.graph] 𝕄, τ.toElementaryEmbedding.comp g = g' := by
  obtain ⟨τ, hτ⟩ := h𝕄.exists_equiv_of_sameType (a := g) (b := g')
    (Cardinal.lift_mk_lt_lift_univ _) ((g.sameType id).symm.trans (g'.sameType id))
  exact ⟨τ, ElementaryEmbedding.ext hτ⟩

/-- **Finite parts.** Every finite set of points and lines of `𝕄` is contained in the image of an
elementary embedding, and the values of this embedding at finitely many points can be prescribed. -/
theorem exists_of_cover [𝕄 ⊨ Language.graph.completeTheory S.Pt] (W : Finset (Elem S 𝕄))
    (g₀ : S.Pt ↪ₑ[Language.graph] 𝕄) {F₀ : Set S.Pt} (hF₀ : F₀.Finite) :
    ∃ g : S.Pt ↪ₑ[Language.graph] 𝕄, (∀ x ∈ F₀, g x = g₀ x) ∧ ∀ w ∈ W, ∃ z, of g z = w := by
  have := hS.infinite_pt
  have := hF₀.to_subtype
  choose g' z' h' using fun w : Elem S 𝕄 => w.exists_of
  obtain ⟨g, hg, hg₀⟩ := exists_embedding hS (b := ((↑) : F₀ → S.Pt)) (b' := g₀ ∘ (↑))
    (g₀.sameType _) (A := ⋃ w ∈ W, Set.range (g' w))
    (W.countable_toSet.biUnion fun w _ => Set.countable_range _)
  refine ⟨g, fun x hx => congrFun hg₀ ⟨x, hx⟩, fun w hw => ?_⟩
  obtain ⟨F, hF, hF'⟩ := exists_of_congr (𝕄 := 𝕄) hS (z' w)
  have := hF.to_subtype
  -- the points in `F` and their preimages under `g`
  have h₁ : ∀ x : F, ∃ y, g y = g' w x := fun x =>
    hg (Set.mem_biUnion (mem_coe.2 hw) ⟨x, rfl⟩)
  choose y hy using h₁
  have h₂ : Language.graph.SameType ((↑) : F → S.Pt) y := by
    refine ((g' w).sameType _).trans ?_
    rw [show g' w ∘ ((↑) : F → S.Pt) = g ∘ y from funext fun x => (hy x).symm]
    exact (g.sameType y).symm
  obtain ⟨c, hc⟩ := CountablyCategorical.exists_equiv_of_sameType hS.hasFinitelyManyOrbits h₂
  obtain ⟨σ, hσ, hσc⟩ := hS.exists_extension c
  refine ⟨σ (z' w), (of_comp hS g hσ hσc _).symm.trans (Eq.trans ?_ (h' w))⟩
  refine hF' _ _ fun x hx => ?_
  rw [← hy ⟨x, hx⟩, ← congrFun hc ⟨x, hx⟩]
  rfl

/-! ### Closed and strong sets -/

section Transfer

variable [𝕄 ⊨ Language.graph.completeTheory S.Pt]

/-- Let `X` be a finite subset of `S`, and let `W` be a finite set of points and lines of `𝕄`. An
elementary embedding can be changed such that its values on `X` are the same and its image contains
`W`. -/
theorem exists_of_cover' (W : Finset (Elem S 𝕄)) (g₀ : S.Pt ↪ₑ[Language.graph] 𝕄) (X : Finset ℕ) :
    ∃ g : S.Pt ↪ₑ[Language.graph] 𝕄, (∀ z ∈ X, of g z = of g₀ z) ∧ ∀ w ∈ W, ∃ z, of g z = w := by
  choose F hF hF' using fun z => exists_of_congr (𝕄 := 𝕄) hS z
  obtain ⟨g, h₁, h₂⟩ := exists_of_cover hS W g₀ (F₀ := ⋃ z ∈ X, F z)
    (X.finite_toSet.biUnion fun z _ => hF z)
  exact ⟨g, fun z hz => hF' z _ _ fun x hx => h₁ x (Set.mem_biUnion (mem_coe.2 hz) hx), h₂⟩

omit hS [𝕄 ⊨ Language.graph.completeTheory S.Pt] in
theorem image_congr_of {g g₀ : S.Pt ↪ₑ[Language.graph] 𝕄} {X : Finset ℕ}
    (h : ∀ z ∈ X, of g z = of g₀ z) : of g '' (X : Set ℕ) = of g₀ '' X :=
  Set.image_congr fun z hz => h z hz

/-- The image of a finite closed set is closed. -/
theorem closedIn_image_of (g₀ : S.Pt ↪ₑ[Language.graph] 𝕄) {X : Finset ℕ}
    (hX : S.ClosedIn Set.univ (X : Set ℕ)) : (str hS).ClosedIn Set.univ (of g₀ '' (X : Set ℕ)) := by
  classical
  have key : ∀ w : Elem S 𝕄, ∃ V : Set (Elem S 𝕄), w ∈ V ∧
      (str hS).ClosedIn V (of g₀ '' (X : Set ℕ)) := fun w => by
    obtain ⟨g, h₁, h₂⟩ := exists_of_cover' hS {w} g₀ X
    refine ⟨of g '' Set.univ, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := h₂ w (mem_singleton_self w)
      exact ⟨z, Set.mem_univ z, hz⟩
    · rw [← image_congr_of h₁]
      exact ((isoOn_of hS g).closedIn_image subset_rfl (Set.subset_univ _)).2 hX
  refine ⟨Set.subset_univ _, fun l _ hl => ?_, fun x _ hx => ?_⟩
  · obtain ⟨V, hlV, hV⟩ := key l
    exact hV.line l hlV hl
  · obtain ⟨V, hxV, hV⟩ := key x
    exact hV.point x hxV hx

/-- The image of a finite strong set is strong. -/
theorem strongIn_image_of (g₀ : S.Pt ↪ₑ[Language.graph] 𝕄) {X : Finset ℕ}
    (hX : S.StrongIn Set.univ (X : Set ℕ)) : (str hS).StrongIn Set.univ (of g₀ '' (X : Set ℕ)) := by
  refine ⟨closedIn_image_of hS g₀ hX.closed, fun Z hZ hZX => ?_⟩
  obtain ⟨g, h₁, h₂⟩ := exists_of_cover' hS Z g₀ X
  have hsub : (Z : Set (Elem S 𝕄)) ⊆ of g '' Set.univ := fun w hw => by
    obtain ⟨z, hz⟩ := h₂ w hw
    exact ⟨z, Set.mem_univ z, hz⟩
  have h₃ : (str hS).StrongIn (of g '' Set.univ) (of g₀ '' (X : Set ℕ)) := by
    rw [← image_congr_of h₁]
    exact ((isoOn_of hS g).strongIn_image subset_rfl (Set.subset_univ _)).2 hX
  exact h₃.gain Z (hZ.mono hsub (Set.subset_univ _)) hZX

/-- A finite strong set that is contained in the image of an embedding is the image of a strong
set. -/
theorem strongIn_of_image (g : S.Pt ↪ₑ[Language.graph] 𝕄) {X : Set ℕ}
    (hX : (str hS).StrongIn Set.univ (of g '' X)) : S.StrongIn Set.univ X := by
  classical
  have h := isoOn_of hS g
  refine ⟨(h.closedIn_image subset_rfl (Set.subset_univ _)).1
    (hX.closed.mono (Set.image_mono (Set.subset_univ X)) (Set.subset_univ _)), fun Z hZ hZX => ?_⟩
  have h₁ := hX.gain (Z.image (of g)) (by rw [coe_image]; exact closedIn_image_of hS g hZ)
    (by rwa [coe_image, Set.image_subset_image_iff (of_injective hS g)])
  rwa [h.cut_image (Set.subset_univ _) (Set.subset_univ _),
    h.δ_image (Set.subset_univ _), h.δ_image (Set.subset_univ _)] at h₁

theorem good (g₀ : S.Pt ↪ₑ[Language.graph] 𝕄) : (str hS).Good (Set.univ : Set (Elem S 𝕄)) := by
  classical
  have key : ∀ W : Finset (Elem S 𝕄), ∃ g : S.Pt ↪ₑ[Language.graph] 𝕄,
      (W : Set (Elem S 𝕄)) ⊆ of g '' Set.univ := fun W => by
    obtain ⟨g, -, h⟩ := exists_of_cover' hS W g₀ ∅
    refine ⟨g, fun w hw => ?_⟩
    obtain ⟨z, hz⟩ := h w hw
    exact ⟨z, Set.mem_univ z, hz⟩
  have hgood : ∀ g : S.Pt ↪ₑ[Language.graph] 𝕄, (str hS).Good (of g '' Set.univ) := fun g =>
    ((isoOn_of hS g).good_image subset_rfl).2 hS.good
  refine ⟨fun F A _ _ => ?_, fun X hX => ?_, fun X _ => ?_⟩
  · obtain ⟨g, hg⟩ := key (F ∪ A)
    rw [coe_union, Set.union_subset_iff] at hg
    exact (hgood g).sparse F A hg.1 hg.2
  · obtain ⟨g, hg⟩ := key X
    exact (hgood g).low X (hX.mono hg (Set.subset_univ _))
  · obtain ⟨g, hg⟩ := key X
    obtain ⟨Y, hY⟩ : ∃ Y : Finset ℕ, Y.image (of g) = X := by
      refine ⟨X.preimage (of g) (of_injective hS g).injOn, ?_⟩
      rw [image_preimage]
      exact filter_true_of_mem fun w hw => by
        obtain ⟨z, -, hz⟩ := hg hw
        exact ⟨z, hz⟩
    obtain ⟨Z, hZ, hZ'⟩ := hS.good.exists_closed Y (Set.subset_univ _)
    refine ⟨Z.image (of g), hY ▸ image_subset_image hZ, ?_⟩
    rw [coe_image]
    exact closedIn_image_of hS g hZ'

/-! ### Homogeneity and extensions -/

/-- A finite set of points and lines is the image of a finite set under some embedding. -/
theorem exists_image_eq (W : Finset (Elem S 𝕄)) (g₀ : S.Pt ↪ₑ[Language.graph] 𝕄) :
    ∃ (g : S.Pt ↪ₑ[Language.graph] 𝕄) (k : Elem S 𝕄 → ℕ), ∀ w ∈ W, of g (k w) = w := by
  classical
  obtain ⟨g, -, h⟩ := exists_of_cover' hS W g₀ ∅
  choose! k hk using h
  exact ⟨g, k, hk⟩

include h𝕄 in
/-- Every isomorphism between finite strong sets of points and lines is given by an automorphism of
`𝕄`. -/
theorem exists_smul_eq (g₀ : S.Pt ↪ₑ[Language.graph] 𝕄) (A : Finset (Elem S 𝕄))
    (h : Elem S 𝕄 → Elem S 𝕄) (hA : (str hS).StrongIn Set.univ (A : Set (Elem S 𝕄)))
    (hh : IsoOn (str hS) (str hS) h A) (hA' : (str hS).StrongIn Set.univ (h '' A)) :
    ∃ τ : 𝕄 ≃[Language.graph] 𝕄, ∀ w ∈ A, smul hS τ w = h w := by
  classical
  obtain ⟨g, k, hk⟩ := exists_image_eq hS (A ∪ A.image h) g₀
  have hkA : ∀ w ∈ A, of g (k w) = w := fun w hw => hk w (mem_union_left _ hw)
  have hkA' : ∀ w ∈ A, of g (k (h w)) = h w := fun w hw =>
    hk _ (mem_union_right _ (mem_image_of_mem h hw))
  have hg := isoOn_of hS g
  have hinj := of_injective hS g
  -- the corresponding map in `S`
  set A₀ := A.image k with hA₀
  have hA₀' : of g '' (A₀ : Set ℕ) = A := by
    rw [hA₀, coe_image, ← Set.image_comp]
    exact (Set.image_congr fun w hw => hkA w hw).trans (Set.image_id _)
  set h₀ : ℕ → ℕ := fun z => k (h (of g z)) with hh₀
  have hcomp : ∀ z ∈ (A₀ : Set ℕ), (of g ∘ h₀) z = (h ∘ of g) z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := mem_image.1 (mem_coe.1 hz)
    change of g (k (h (of g (k w)))) = h (of g (k w))
    rw [hkA w hw, hkA' w hw]
  have hiso : IsoOn S S h₀ A₀ := by
    have h₁ : IsoOn S (str hS) (of g ∘ h₀) A₀ := by
      refine IsoOn.congr (h := h ∘ of g) (hh.comp (hg.mono (Set.subset_univ _)) ?_) hcomp
      rw [Set.mapsTo_iff_image_subset, hA₀']
    refine ⟨fun z hz z' hz' e => h₁.injOn hz hz' (congrArg (of g) e), fun z hz => ?_,
      fun z hz z' hz' => ?_, fun z hz z' hz' => ?_⟩
    · exact h₁.lev z hz
    · exact (hg.inc _ (Set.mem_univ _) _ (Set.mem_univ _)).symm.trans (h₁.inc z hz z' hz')
    · exact (hg.adj _ (Set.mem_univ _) _ (Set.mem_univ _)).symm.trans (h₁.adj z hz z' hz')
  have hst : S.StrongIn Set.univ (A₀ : Set ℕ) :=
    strongIn_of_image hS g (by rwa [hA₀'])
  have hst' : S.StrongIn Set.univ (h₀ '' (A₀ : Set ℕ)) := by
    refine strongIn_of_image hS g ?_
    rw [← Set.image_comp, Set.image_congr hcomp, Set.image_comp, hA₀']
    exact hA'
  obtain ⟨σ, hσ, hσA⟩ := hS.exists_aut hst hiso hst'
  -- the automorphism of `S` comes from an automorphism of `𝕄`
  obtain ⟨τ, hτ⟩ := exists_equiv_comp h𝕄 g (g.comp (equivOfMem hσ).toElementaryEmbedding)
  refine ⟨τ, fun w hw => ?_⟩
  rw [← hkA w hw, smul_of, hτ, of_comp hS g hσ fun _ => rfl,
    hσA _ (mem_image_of_mem k hw)]
  exact hcomp _ (mem_coe.2 (mem_image_of_mem k hw))

/-- Finite strong sets of points and lines have all finite extensions. -/
theorem exists_extend (g₀ : S.Pt ↪ₑ[Language.graph] 𝕄) {Ω' : Type*} {S' : Str Ω'} {U : Finset Ω'}
    {A : Set Ω'} {f : Ω' → Elem S 𝕄} (hU : S'.Good (U : Set Ω')) (hA : S'.StrongIn (U : Set Ω') A)
    (hf : IsoOn S' (str hS) f A) (hA' : (str hS).StrongIn Set.univ (f '' A)) :
    ∃ h : Ω' → Elem S 𝕄, IsoOn S' (str hS) h U ∧ (∀ x ∈ A, h x = f x) ∧
      (str hS).StrongIn Set.univ (h '' U) := by
  classical
  obtain ⟨g, k, hk⟩ := exists_image_eq hS (U.image f) g₀
  have hk : ∀ x ∈ A, of g (k (f x)) = f x := fun x hx =>
    hk _ (mem_image_of_mem f (mem_coe.1 (hA.subset hx)))
  have hg := isoOn_of hS g
  have hiso : IsoOn S' S (k ∘ f) A := by
    have h₁ : IsoOn S' (str hS) (of g ∘ k ∘ f) A := hf.congr hk
    refine ⟨fun z hz z' hz' e => h₁.injOn hz hz' (congrArg (of g) e), fun z hz => ?_,
      fun z hz z' hz' => ?_, fun z hz z' hz' => ?_⟩
    · exact h₁.lev z hz
    · exact (hg.inc _ (Set.mem_univ _) _ (Set.mem_univ _)).symm.trans (h₁.inc z hz z' hz')
    · exact (hg.adj _ (Set.mem_univ _) _ (Set.mem_univ _)).symm.trans (h₁.adj z hz z' hz')
  have hst : S.StrongIn Set.univ ((k ∘ f) '' A) := by
    refine strongIn_of_image hS g ?_
    rw [← Set.image_comp, Set.image_congr (f := of g ∘ k ∘ f) (g := f) hk]
    exact hA'
  obtain ⟨h, h₁, h₂, h₃⟩ := hS.extend' hU hA hiso hst
  refine ⟨of g ∘ h, (hg.comp h₁ (Set.mapsTo_univ _ _)), fun x hx => ?_, ?_⟩
  · rw [Function.comp_apply, h₂ x hx]
    exact hk x hx
  · rw [Set.image_comp, ← coe_image]
    exact strongIn_image_of hS g (by rwa [coe_image])

end Transfer

end Elem

open Elem in
/-- **The structure of points and lines on a monster model** of the theory of the graph of a rich
structure. -/
@[instance_reducible]
noncomputable def geometry (hS : Rich S) (h𝕄 : Language.graph.IsMonster Cardinal.univ.{0, 1} 𝕄)
    [𝕄 ⊨ Language.graph.completeTheory S.Pt] : Geometry 𝕄 (Elem S 𝕄) :=
  -- an embedding whose image contains a given element
  have hex : ∀ x : 𝕄, ∃ (g : S.Pt ↪ₑ[Language.graph] 𝕄) (z : S.Pt), g z = x := fun x => by
    obtain ⟨g, hg, -⟩ := exists_embedding hS (ι := Empty) (b := Empty.elim) (b' := Empty.elim)
      (CountablyCategorical.sameType_of_isEmpty _ _) (Set.countable_singleton x)
    exact ⟨g, hg rfl⟩
  have hne : Nonempty (S.Pt ↪ₑ[Language.graph] 𝕄) := by
    obtain ⟨g, -⟩ := exists_embedding hS (𝕄 := 𝕄) (ι := Empty) (b := Empty.elim)
      (b' := Empty.elim) (CountablyCategorical.sameType_of_isEmpty _ _) Set.countable_empty
    exact ⟨g⟩
  let pt : 𝕄 → Elem S 𝕄 := fun x => of (hex x).choose (hex x).choose_spec.choose.1
  have hpt : ∀ x, (pt x).1 = (0, {x}) := fun x => by
    refine Prod.ext (hex x).choose_spec.choose.2 ?_
    refine (extend_trace_of_lev _ (hex x).choose_spec.choose.2).trans ?_
    exact congrArg _ (hex x).choose_spec.choose_spec
  have heq : Language.graph.completeTheory S.Pt = Language.graph.completeTheory 𝕄 :=
    hne.some.elementarilyEquivalent
  { nonempty := by
      have := hS.infinite_pt
      exact ⟨hne.some (Classical.arbitrary S.Pt)⟩
    isMonster := h𝕄
    finite_completeType := heq ▸ hS.finite_completeType
    isSimple := heq ▸ hS.isSimple
    smul := smul hS
    one_smul := fun w => Elem.ext rfl (Set.image_id _)
    mul_smul := fun σ τ w => Elem.ext rfl (Set.image_comp σ τ _)
    str := str hS
    good := good hS hne.some
    isoOn_smul := isoOn_smul hS
    pt := pt
    pt_injective := fun x y h => by
      have h := congrArg (fun w => w.1.2) h
      change (pt x).1.2 = (pt y).1.2 at h
      rw [hpt, hpt] at h
      exact Set.singleton_injective h
    smul_pt := fun σ x => Subtype.ext <| by
      change ((pt x).1.1, σ '' (pt x).1.2) = (pt (σ x)).1
      rw [hpt, hpt]
      exact Prod.ext rfl Set.image_singleton
    lev_eq_zero_iff := fun w => by
      constructor
      · intro hw
        obtain ⟨g, z, rfl⟩ := w.exists_of
        refine ⟨g ⟨z, hw⟩, Subtype.ext ?_⟩
        rw [hpt]
        exact Prod.ext hw.symm (extend_trace_of_lev g hw).symm
      · rintro ⟨x, rfl⟩
        exact congrArg Prod.fst (hpt x)
    exists_support := fun w => by
      classical
      obtain ⟨g, z, rfl⟩ := w.exists_of
      obtain ⟨F, hF, hF'⟩ := exists_of_congr (𝕄 := 𝕄) hS z
      refine ⟨hF.toFinset.image g, fun σ hσ => (smul_of hS σ g z).trans (hF' _ _ fun x hx => ?_)⟩
      exact hσ _ (mem_image_of_mem g (hF.mem_toFinset.2 hx))
    exists_smul_eq := exists_smul_eq hS h𝕄 hne.some
    exists_extend := exists_extend hS hne.some }

end P0111
