module

public import Formalized.P0111.Strong

/-!
# P0111: isomorphisms between subsets

A map `h` that is an isomorphism from a subset `U` of a structure onto its image
(`P0111.Str.IsoOn`) preserves all notions that are defined for subsets of `U`: the predimension,
closed sets, strong sets and good sets. In particular automorphisms preserve hulls.

* `P0111.Str.exists_glue`: structures whose images in a set `Y` agree on the common parts are glued
  to one structure on `Y`.
* `P0111.Str.exists_glue_two`: the case of two structures with a common part and without any other
  relations between them.
-/

@[expose] public section

universe u

namespace P0111

open Finset

namespace Str

variable {Ω Ω' Ω'' : Type*} {S : Str Ω} {S' : Str Ω'} {S'' : Str Ω''} {h : Ω → Ω'} {U V A : Set Ω}

namespace IsoOn

theorem refl (S : Str Ω) (U : Set Ω) : IsoOn S S id U :=
  ⟨Set.injOn_id U, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

theorem mono (hh : IsoOn S S' h U) (hV : V ⊆ U) : IsoOn S S' h V :=
  ⟨hh.injOn.mono hV, fun x hx => hh.lev x (hV hx), fun x hx y hy => hh.inc x (hV hx) y (hV hy),
    fun x hx y hy => hh.adj x (hV hx) y (hV hy)⟩

theorem congr (hh : IsoOn S S' h U) {h' : Ω → Ω'} (e : ∀ x ∈ U, h' x = h x) : IsoOn S S' h' U where
  injOn := hh.injOn.congr fun x hx => (e x hx).symm
  lev x hx := by rw [e x hx, hh.lev x hx]
  inc x hx y hy := by rw [e x hx, e y hy, hh.inc x hx y hy]
  adj x hx y hy := by rw [e x hx, e y hy, hh.adj x hx y hy]

theorem comp {g : Ω' → Ω''} {U' : Set Ω'} (hg : IsoOn S' S'' g U') (hh : IsoOn S S' h U)
    (hU : Set.MapsTo h U U') : IsoOn S S'' (g ∘ h) U where
  injOn := hg.injOn.comp hh.injOn hU
  lev x hx := (hg.lev _ (hU hx)).trans (hh.lev x hx)
  inc x hx y hy := (hg.inc _ (hU hx) _ (hU hy)).trans (hh.inc x hx y hy)
  adj x hx y hy := (hg.adj _ (hU hx) _ (hU hy)).trans (hh.adj x hx y hy)

/-- If `g` and `k ∘ g` are isomorphisms on `U`, then `k` is an isomorphism on the image of `U`
under `g`. -/
theorem of_comp {g : Ω → Ω'} {k : Ω' → Ω''} (hg : IsoOn S S' g U) (hk : IsoOn S S'' (k ∘ g) U) :
    IsoOn S' S'' k (g '' U) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [hk.injOn hx hy e]
  · rintro _ ⟨x, hx, rfl⟩
    exact (hk.lev x hx).trans (hg.lev x hx).symm
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hk.inc x hx y hy).trans (hg.inc x hx y hy).symm
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hk.adj x hx y hy).trans (hg.adj x hx y hy).symm

/-- The inverse of an isomorphism between subsets. -/
theorem exists_inverse [Nonempty Ω] (hh : IsoOn S S' h U) :
    ∃ g : Ω' → Ω, IsoOn S' S g (h '' U) ∧ ∀ x ∈ U, g (h x) = x := by
  have hg : ∀ x ∈ U, Function.invFunOn h U (h x) = x := fun x hx =>
    hh.injOn.leftInvOn_invFunOn hx
  exact ⟨Function.invFunOn h U, hh.of_comp ((refl S U).congr hg), hg⟩

/-! Weights, loads and prices are preserved. -/

theorem weight_apply (hh : IsoOn S S' h U) {x : Ω} (hx : x ∈ U) :
    S'.weight (h x) = S.weight x := by
  rw [weight, weight, hh.lev x hx]

theorem cap_apply (hh : IsoOn S S' h U) {l : Ω} (hl : l ∈ U) : S'.cap (h l) = S.cap l := by
  rw [cap, cap, hh.lev l hl]

theorem inc_apply (hh : IsoOn S S' h U) {x l : Ω} (hx : x ∈ U) (hl : l ∈ U) :
    S'.inc (h x) (h l) = S.inc x l := by
  classical
  rw [Str.inc, Str.inc, hh.lev l hl]
  exact if_congr (hh.inc x hx l hl) rfl rfl

theorem disc_apply (hh : IsoOn S S' h U) {x y l : Ω} (hx : x ∈ U) (hy : y ∈ U) (hl : l ∈ U) :
    S'.disc (h x) (h y) (h l) = S.disc x y l := by
  classical
  rw [disc, disc, hh.lev l hl]
  exact if_congr (and_congr (hh.inc x hx l hl) (hh.inc y hy l hl)) rfl rfl

section Finset

variable [DecidableEq Ω'] {X F : Finset Ω}

theorem card_image (hh : IsoOn S S' h U) (hX : (X : Set Ω) ⊆ U) : #(X.image h) = #X :=
  card_image_of_injOn (hh.injOn.mono hX)

theorem cut_image (hh : IsoOn S S' h U) (hX : (X : Set Ω) ⊆ U) (hA : A ⊆ U) :
    cut (X.image h) (h '' A) = (cut X A).image h := by
  rw [← coe_inj, coe_cut, coe_image, coe_image, coe_cut, hh.injOn.image_inter hX hA]

theorem pts_image (hh : IsoOn S S' h U) (hX : (X : Set Ω) ⊆ U) :
    S'.pts (X.image h) = (S.pts X).image h := by
  ext y
  simp only [mem_pts, mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, (hh.lev x (hX hx)).symm.trans hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (hh.lev x (hX hx)).trans hx'⟩

theorem load_image (hh : IsoOn S S' h U) (hF : (F : Set Ω) ⊆ U) {x : Ω} (hx : x ∈ U) :
    S'.load (F.image h) (h x) = S.load F x := by
  rw [load, load, sum_image (hh.injOn.mono hF)]
  exact sum_congr rfl fun l hl => hh.inc_apply hx (hF hl)

theorem support_image (hh : IsoOn S S' h U) (hF : (F : Set Ω) ⊆ U) {x y : Ω} (hx : x ∈ U)
    (hy : y ∈ U) : S'.support (F.image h) (h x) (h y) = S.support F x y := by
  rw [support, support, sum_image (hh.injOn.mono hF)]
  exact sum_congr rfl fun l hl => hh.disc_apply hx hy (hF hl)

theorem price_image (hh : IsoOn S S' h U) (hF : (F : Set Ω) ⊆ U) {x y : Ω} (hx : x ∈ U)
    (hy : y ∈ U) : S'.price (F.image h) (h x) (h y) = S.price F x y := by
  classical
  rw [price, price, hh.support_image hF hx hy]
  exact if_congr (hh.adj x hx y hy) rfl rfl

end Finset

/-- The predimension is preserved. -/
theorem δ_image [DecidableEq Ω'] (hh : IsoOn S S' h U) {X : Finset Ω} (hX : (X : Set Ω) ⊆ U) :
    S'.δ (X.image h) = S.δ X := by
  have hinj := hh.injOn.mono hX
  rw [δ, δ, sum_image hinj, sum_image hinj, sum_image hinj,
    sum_congr rfl fun x hx => hh.weight_apply (hX hx),
    sum_congr rfl fun x hx => hh.load_image hX (hX hx)]
  congr 2
  refine sum_congr rfl fun x hx => ?_
  rw [sum_image hinj]
  exact sum_congr rfl fun y hy => hh.price_image hX (hX hx) (hX hy)

/-- Closed sets are preserved. -/
theorem closedIn_image (hh : IsoOn S S' h U) (hV : V ⊆ U) (hA : A ⊆ V) :
    S'.ClosedIn (h '' V) (h '' A) ↔ S.ClosedIn V A := by
  classical
  have hAU := hA.trans hV
  have hmem : ∀ x ∈ V, h x ∈ h '' A ↔ x ∈ A := fun x hx => hh.injOn.mem_image_iff hAU (hV hx)
  constructor
  · intro hc
    refine ⟨hA, fun l hl hlA T hT hTl => ?_, fun x hx hxA F hF => ?_⟩
    · have := hc.line (h l) ⟨l, hl, rfl⟩ (mt (hmem l hl).1 hlA) (T.image h)
        (by rw [coe_image]; exact Set.image_mono hT) fun y hy => by
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
          exact (hh.inc x (hAU (hT hx)) l (hV hl)).2 (hTl x hx)
      rwa [hh.card_image (hT.trans hAU), hh.lev l (hV hl)] at this
    · have := hc.point (h x) ⟨x, hx, rfl⟩ (mt (hmem x hx).1 hxA) (F.image h)
        (by rw [coe_image]; exact Set.image_mono hF)
      rwa [hh.load_image (hF.trans hAU) (hV hx)] at this
  · intro hc
    refine ⟨Set.image_mono hA, ?_, ?_⟩
    · rintro _ ⟨l, hl, rfl⟩ hlA T' hT' hTl
      obtain ⟨T, hT, rfl⟩ := subset_set_image_iff.1 hT'
      rw [hh.card_image (hT.trans hAU), hh.lev l (hV hl)]
      exact hc.line l hl (mt (hmem l hl).2 hlA) T hT fun x hx =>
        (hh.inc x (hAU (hT hx)) l (hV hl)).1 (hTl _ (mem_image_of_mem h hx))
    · rintro _ ⟨x, hx, rfl⟩ hxA F' hF'
      obtain ⟨F, hF, rfl⟩ := subset_set_image_iff.1 hF'
      rw [hh.load_image (hF.trans hAU) (hV hx)]
      exact hc.point x hx (mt (hmem x hx).2 hxA) F hF

/-- Every finite closed subset of the image is the image of a finite closed subset. -/
theorem exists_closedIn [DecidableEq Ω'] (hh : IsoOn S S' h U) (hV : V ⊆ U) {X' : Finset Ω'}
    (hX' : S'.ClosedIn (h '' V) X') : ∃ X : Finset Ω, S.ClosedIn V X ∧ X.image h = X' := by
  obtain ⟨X, hX, rfl⟩ := subset_set_image_iff.1 hX'.subset
  rw [coe_image] at hX'
  exact ⟨X, (hh.closedIn_image hV hX).1 hX', rfl⟩

/-- Strong sets are preserved. -/
theorem strongIn_image (hh : IsoOn S S' h U) (hV : V ⊆ U) (hA : A ⊆ V) :
    S'.StrongIn (h '' V) (h '' A) ↔ S.StrongIn V A := by
  classical
  have hAU := hA.trans hV
  have hsub : ∀ X : Finset Ω, (X : Set Ω) ⊆ V →
      (((X.image h : Finset Ω') : Set Ω') ⊆ h '' A ↔ (X : Set Ω) ⊆ A) := fun X hX => by
    rw [coe_image]
    exact hh.injOn.image_subset_image_iff (hX.trans hV) hAU
  have hcut : ∀ X : Finset Ω, (X : Set Ω) ⊆ V →
      S'.δ (cut (X.image h) (h '' A)) = S.δ (cut X A) := fun X hX => by
    rw [hh.cut_image (hX.trans hV) hAU, hh.δ_image]
    exact fun x hx => hAU (mem_cut.1 hx).2
  constructor
  · refine fun hs => ⟨(hh.closedIn_image hV hA).1 hs.closed, fun X hX hXA => ?_⟩
    have := hs.gain (X.image h) (by rw [coe_image]; exact (hh.closedIn_image hV hX.subset).2 hX)
      (mt (hsub X hX.subset).1 hXA)
    rwa [hcut X hX.subset, hh.δ_image (hX.subset.trans hV)] at this
  · refine fun hs => ⟨(hh.closedIn_image hV hA).2 hs.closed, fun X' hX' hXA => ?_⟩
    obtain ⟨X, hX, rfl⟩ := hh.exists_closedIn hV hX'
    rw [hcut X hX.subset, hh.δ_image (hX.subset.trans hV)]
    exact hs.gain X hX (mt (hsub X hX.subset).2 hXA)

/-- Sparse sets are preserved. -/
theorem sparse_image (hh : IsoOn S S' h U) (hV : V ⊆ U) {κ : ℝ} :
    S'.Sparse κ (h '' V) ↔ S.Sparse κ V := by
  classical
  have h₁ : ∀ F A : Finset Ω, (F : Set Ω) ⊆ V → (A : Set Ω) ⊆ V →
      ∑ x ∈ A.image h, max (S'.load (F.image h) x - a) 0 = ∑ x ∈ A, max (S.load F x - a) 0 :=
    fun F A hF hA => by
      rw [sum_image (hh.injOn.mono (hA.trans hV))]
      exact sum_congr rfl fun x hx => by rw [hh.load_image (hF.trans hV) (hV (hA hx))]
  have h₂ : ∀ F : Finset Ω, (F : Set Ω) ⊆ V → ∑ l ∈ F.image h, S'.cap l = ∑ l ∈ F, S.cap l :=
    fun F hF => by
      rw [sum_image (hh.injOn.mono (hF.trans hV))]
      exact sum_congr rfl fun l hl => hh.cap_apply (hV (hF hl))
  constructor
  · intro hs F A hF hA
    have := hs (F.image h) (A.image h) (by rw [coe_image]; exact Set.image_mono hF)
      (by rw [coe_image]; exact Set.image_mono hA)
    rwa [h₁ F A hF hA, h₂ F hF] at this
  · intro hs F' A' hF' hA'
    obtain ⟨F, hF, rfl⟩ := subset_set_image_iff.1 hF'
    obtain ⟨A, hA, rfl⟩ := subset_set_image_iff.1 hA'
    rw [h₁ F A hF hA, h₂ F hF]
    exact hs F A hF hA

/-- Good sets are preserved. -/
theorem good_image (hh : IsoOn S S' h U) (hV : V ⊆ U) : S'.Good (h '' V) ↔ S.Good V := by
  classical
  have hf : ∀ X : Finset Ω, (X : Set Ω) ⊆ V →
      (f #(S'.pts (X.image h)) ≤ S'.δ (X.image h) ↔ f #(S.pts X) ≤ S.δ X) := fun X hX => by
    have hXU := hX.trans hV
    rw [hh.δ_image hXU, hh.pts_image hXU, hh.card_image fun x hx => hXU (mem_pts.1 hx).1]
  constructor
  · refine fun hg => ⟨(hh.sparse_image hV).1 hg.sparse, fun X hX => ?_, fun X hX => ?_⟩
    · refine (hf X hX.subset).1 (hg.low _ ?_)
      rw [coe_image]
      exact (hh.closedIn_image hV hX.subset).2 hX
    · obtain ⟨Z', hXZ, hZ'⟩ := hg.exists_closed (X.image h)
        (by rw [coe_image]; exact Set.image_mono hX)
      obtain ⟨Z, hZ, rfl⟩ := hh.exists_closedIn hV hZ'
      refine ⟨Z, coe_subset.1 ?_, hZ⟩
      rw [← hh.injOn.image_subset_image_iff (hX.trans hV) (hZ.subset.trans hV), ← coe_image,
        ← coe_image]
      exact coe_subset.2 hXZ
  · refine fun hg => ⟨(hh.sparse_image hV).2 hg.sparse, fun X' hX' => ?_, fun X' hX' => ?_⟩
    · obtain ⟨X, hX, rfl⟩ := hh.exists_closedIn hV hX'
      exact (hf X hX.subset).2 (hg.low X hX)
    · obtain ⟨X, hX, rfl⟩ := subset_set_image_iff.1 hX'
      obtain ⟨Z, hXZ, hZ⟩ := hg.exists_closed X hX
      refine ⟨Z.image h, image_subset_image hXZ, ?_⟩
      rw [coe_image]
      exact (hh.closedIn_image hV hZ.subset).2 hZ

end IsoOn

/-! ### The structure induced by a map, and gluing -/

/-- The structure on `X` that is induced by a map `g : X → Ω`. -/
def comap {X : Type*} (S : Str Ω) (g : X → Ω) : Str X where
  lev x := S.lev (g x)
  I x y := S.I (g x) (g y)
  R x y := S.R (g x) (g y)
  I_left h := S.I_left h
  I_right h := S.I_right h
  R_left h := S.R_left h
  R_symm h := S.R_symm h
  R_irrefl x := S.R_irrefl (g x)

theorem isoOn_comap {X : Type*} {g : X → Ω} {U : Set X} (hg : Set.InjOn g U) :
    IsoOn (S.comap g) S g U :=
  ⟨hg, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

/-- **Gluing.** Let `S r` be structures on types `X r`, and let `g r` be maps into a type `Y` that
are injective on subsets `V r`. If the structures agree on the common elements of the images, then
there is a structure on `Y` such that every `g r` is an isomorphism from `V r` onto its image, and
such that any two related elements lie in one of the images. -/
theorem exists_glue {ι : Type*} {X : ι → Type*} {Y : Type*} (S : ∀ r, Str (X r))
    (V : ∀ r, Set (X r)) (g : ∀ r, X r → Y) (hinj : ∀ r, Set.InjOn (g r) (V r))
    (hlev : ∀ r t, ∀ y ∈ V r, ∀ y' ∈ V t, g r y = g t y' → (S r).lev y = (S t).lev y')
    (hI : ∀ r t, ∀ y ∈ V r, ∀ z ∈ V r, ∀ y' ∈ V t, ∀ z' ∈ V t, g r y = g t y' → g r z = g t z' →
      (S r).I y z → (S t).I y' z')
    (hR : ∀ r t, ∀ y ∈ V r, ∀ z ∈ V r, ∀ y' ∈ V t, ∀ z' ∈ V t, g r y = g t y' → g r z = g t z' →
      (S r).R y z → (S t).R y' z') :
    ∃ S' : Str Y, (∀ r, IsoOn (S r) S' (g r) (V r)) ∧
      (∀ x y, S'.I x y → ∃ r, x ∈ g r '' V r ∧ y ∈ g r '' V r) ∧
      ∀ x y, S'.R x y → ∃ r, x ∈ g r '' V r ∧ y ∈ g r '' V r := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : Y → ℕ, ∀ r, ∀ y ∈ V r, k (g r y) = (S r).lev y := by
    refine ⟨fun y => if h : ∃ r, ∃ x ∈ V r, g r x = y then (S h.choose).lev h.choose_spec.choose
      else 0, fun r y hy => ?_⟩
    have h : ∃ t, ∃ x ∈ V t, g t x = g r y := ⟨r, y, hy, rfl⟩
    simp only [h, ↓reduceDIte]
    exact hlev _ _ _ h.choose_spec.choose_spec.1 _ hy h.choose_spec.choose_spec.2
  let S' : Str Y :=
    { lev := k
      I := fun x l => ∃ r, ∃ y ∈ V r, ∃ z ∈ V r, g r y = x ∧ g r z = l ∧ (S r).I y z
      R := fun x x' => ∃ r, ∃ y ∈ V r, ∃ z ∈ V r, g r y = x ∧ g r z = x' ∧ (S r).R y z
      I_left := by
        rintro _ _ ⟨r, y, hy, z, hz, rfl, rfl, h⟩
        rw [hk r y hy]
        exact (S r).I_left h
      I_right := by
        rintro _ _ ⟨r, y, hy, z, hz, rfl, rfl, h⟩
        rw [hk r z hz]
        exact (S r).I_right h
      R_left := by
        rintro _ _ ⟨r, y, hy, z, hz, rfl, rfl, h⟩
        rw [hk r y hy]
        exact (S r).R_left h
      R_symm := by
        rintro _ _ ⟨r, y, hy, z, hz, rfl, rfl, h⟩
        exact ⟨r, z, hz, y, hy, rfl, rfl, (S r).R_symm h⟩
      R_irrefl := by
        rintro _ ⟨r, y, hy, z, hz, rfl, e, h⟩
        rw [hinj r hz hy e] at h
        exact (S r).R_irrefl y h }
  refine ⟨S', fun r => ⟨hinj r, hk r,
    fun y hy z hz => ⟨?_, fun h => ⟨r, y, hy, z, hz, rfl, rfl, h⟩⟩,
    fun y hy z hz => ⟨?_, fun h => ⟨r, y, hy, z, hz, rfl, rfl, h⟩⟩⟩, ?_, ?_⟩
  · rintro ⟨t, y', hy', z', hz', e, e', h⟩
    exact hI t r y' hy' z' hz' y hy z hz e e' h
  · rintro ⟨t, y', hy', z', hz', e, e', h⟩
    exact hR t r y' hy' z' hz' y hy z hz e e' h
  · rintro _ _ ⟨r, y, hy, z, hz, rfl, rfl, -⟩
    exact ⟨r, ⟨y, hy, rfl⟩, z, hz, rfl⟩
  · rintro _ _ ⟨r, y, hy, z, hz, rfl, rfl, -⟩
    exact ⟨r, ⟨y, hy, rfl⟩, z, hz, rfl⟩

/-- **Gluing two structures.** Let `g` be an isomorphism from a subset `A` of `U₁` into `U₂`, and
let `p₁` and `p₂` be injective maps of `U₁` and `U₂` into a type `Y` whose images overlap exactly as
`g` says. Then there is a structure on `Y` for which `p₁` and `p₂` are isomorphisms onto their
images, and which has no other relations: any two related elements lie in one of the images. -/
theorem exists_glue_two {X₁ X₂ : Type u} {Y : Type*} {S₁ : Str X₁} {S₂ : Str X₂} {U₁ A : Set X₁}
    {U₂ : Set X₂} {g : X₁ → X₂} (hg : IsoOn S₁ S₂ g A) (hgU : Set.MapsTo g A U₂) {p₁ : X₁ → Y}
    {p₂ : X₂ → Y} (i₁ : Set.InjOn p₁ U₁) (i₂ : Set.InjOn p₂ U₂) (hp : ∀ x ∈ A, p₁ x = p₂ (g x))
    (hp' : ∀ x ∈ U₁, ∀ y ∈ U₂, p₁ x = p₂ y → x ∈ A) :
    ∃ T : Str Y, IsoOn S₁ T p₁ U₁ ∧ IsoOn S₂ T p₂ U₂ ∧
      (∀ x y, T.I x y → (x ∈ p₁ '' U₁ ∧ y ∈ p₁ '' U₁) ∨ (x ∈ p₂ '' U₂ ∧ y ∈ p₂ '' U₂)) ∧
      ∀ x y, T.R x y → (x ∈ p₁ '' U₁ ∧ y ∈ p₁ '' U₁) ∨ (x ∈ p₂ '' U₂ ∧ y ∈ p₂ '' U₂) := by
  -- the common elements
  have key : ∀ x ∈ U₁, ∀ y ∈ U₂, p₁ x = p₂ y → x ∈ A ∧ g x = y := fun x hx y hy h =>
    ⟨hp' x hx y hy h, i₂ (hgU (hp' x hx y hy h)) hy ((hp x (hp' x hx y hy h)).symm.trans h)⟩
  obtain ⟨T, hT, hTI, hTR⟩ := exists_glue (ι := Bool) (X := fun r => bif r then X₂ else X₁) (Y := Y)
    (fun r => match r with
      | false => S₁
      | true => S₂)
    (fun r => match r with
      | false => U₁
      | true => U₂)
    (fun r => match r with
      | false => p₁
      | true => p₂)
    (by rintro (_ | _); exacts [i₁, i₂])
    (by
      rintro (_ | _) (_ | _) y hy y' hy' h
      · rw [i₁ hy hy' h]
      · obtain ⟨h₁, rfl⟩ := key y hy y' hy' h
        exact (hg.lev y h₁).symm
      · obtain ⟨h₁, rfl⟩ := key y' hy' y hy h.symm
        exact hg.lev y' h₁
      · rw [i₂ hy hy' h])
    (by
      rintro (_ | _) (_ | _) y hy z hz y' hy' z' hz' h h'
      · rw [i₁ hy hy' h, i₁ hz hz' h']
        exact id
      · obtain ⟨h₁, rfl⟩ := key y hy y' hy' h
        obtain ⟨h₂, rfl⟩ := key z hz z' hz' h'
        exact (hg.inc y h₁ z h₂).2
      · obtain ⟨h₁, rfl⟩ := key y' hy' y hy h.symm
        obtain ⟨h₂, rfl⟩ := key z' hz' z hz h'.symm
        exact (hg.inc y' h₁ z' h₂).1
      · rw [i₂ hy hy' h, i₂ hz hz' h']
        exact id)
    (by
      rintro (_ | _) (_ | _) y hy z hz y' hy' z' hz' h h'
      · rw [i₁ hy hy' h, i₁ hz hz' h']
        exact id
      · obtain ⟨h₁, rfl⟩ := key y hy y' hy' h
        obtain ⟨h₂, rfl⟩ := key z hz z' hz' h'
        exact (hg.adj y h₁ z h₂).2
      · obtain ⟨h₁, rfl⟩ := key y' hy' y hy h.symm
        obtain ⟨h₂, rfl⟩ := key z' hz' z hz h'.symm
        exact (hg.adj y' h₁ z' h₂).1
      · rw [i₂ hy hy' h, i₂ hz hz' h']
        exact id)
  refine ⟨T, hT false, hT true, fun x y h => ?_, fun x y h => ?_⟩
  · obtain ⟨_ | _, hx, hy⟩ := hTI x y h
    exacts [.inl ⟨hx, hy⟩, .inr ⟨hx, hy⟩]
  · obtain ⟨_ | _, hx, hy⟩ := hTR x y h
    exacts [.inl ⟨hx, hy⟩, .inr ⟨hx, hy⟩]

/-! ### Automorphisms -/

section Aut

variable {D : Set Ω} {σ : Equiv.Perm Ω}

theorem isoOn_of_mem_autFix (hσ : σ ∈ S.autFix D) (U : Set Ω) : IsoOn S S σ U :=
  ⟨σ.injective.injOn, fun x _ => hσ.1 x, fun x _ y _ => hσ.2.1 x y, fun x _ y _ => hσ.2.2.1 x y⟩

theorem apply_of_mem_autFix (hσ : σ ∈ S.autFix D) {x : Ω} (hx : x ∈ D) : σ x = x := hσ.2.2.2 x hx

theorem autFix_anti {D' : Set Ω} (h : D ⊆ D') : S.autFix D' ≤ S.autFix D :=
  fun _ hσ => ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun x hx => hσ.2.2.2 x (h hx)⟩

theorem mem_autFix_iff : σ ∈ S.autFix D ↔ σ ∈ S.autFix ∅ ∧ ∀ x ∈ D, σ x = x :=
  ⟨fun h => ⟨autFix_anti (Set.empty_subset _) h, h.2.2.2⟩,
    fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩⟩

/-- Automorphisms preserve hulls. -/
theorem hull_image_perm [DecidableEq Ω] (hS : S.Good Set.univ) (hσ : σ ∈ S.autFix D)
    (X : Finset Ω) : S.hull Set.univ (X.image σ) = (S.hull Set.univ X).image σ := by
  have key : ∀ τ ∈ S.autFix D, ∀ Y : Finset Ω,
      S.hull Set.univ (Y.image τ) ⊆ (S.hull Set.univ Y).image τ := by
    intro τ hτ Y
    have h := ((isoOn_of_mem_autFix hτ Set.univ).strongIn_image subset_rfl
      (Set.subset_univ (S.hull Set.univ Y : Set Ω))).2 (hS.strongIn_hull (Set.subset_univ _))
    rw [Set.image_univ, τ.range_eq_univ, ← coe_image] at h
    exact coe_subset.1 (hS.hull_subset h
      (coe_subset.2 (image_subset_image (hS.subset_hull (Set.subset_univ _)))))
  refine (key σ hσ X).antisymm ?_
  have h := key σ⁻¹ (inv_mem hσ) (X.image σ)
  rw [image_image, show (σ⁻¹ : Equiv.Perm Ω) ∘ σ = id from funext fun x => by simp, image_id] at h
  refine (image_subset_image h).trans ?_
  rw [image_image, show σ ∘ (σ⁻¹ : Equiv.Perm Ω) = id from funext fun x => by simp, image_id]

/-- Automorphisms preserve the dimension. -/
theorem dim_image_perm [DecidableEq Ω] (hS : S.Good Set.univ) (hσ : σ ∈ S.autFix D)
    (X : Finset Ω) : S.dim Set.univ (X.image σ) = S.dim Set.univ X := by
  rw [dim, dim, hull_image_perm hS hσ,
    (isoOn_of_mem_autFix hσ Set.univ).δ_image (Set.subset_univ _)]

end Aut

end Str

end P0111
