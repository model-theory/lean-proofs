module

public import Formalized.P0110.Strong

/-!
# P0110: isomorphisms between subsets

A map `h` that is an isomorphism from a subset `U` of a point-line structure onto its image
(`P0110.PLS.IsoOn`) preserves all notions that are defined for subsets of `U`: the predimension,
closed sets, strong sets, sparse sets and the class `𝒦`. In particular automorphisms preserve the
closure and the rank.
-/

@[expose] public section

namespace P0110

open Finset

namespace PLS

variable {Ω Ω' Ω'' : Type*} {S : PLS Ω} {S' : PLS Ω'} {S'' : PLS Ω''} {h : Ω → Ω'} {U V : Set Ω}

namespace IsoOn

theorem refl (S : PLS Ω) (U : Set Ω) : IsoOn S S id U :=
  ⟨Set.injOn_id U, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

theorem mono (hh : IsoOn S S' h U) (hV : V ⊆ U) : IsoOn S S' h V :=
  ⟨hh.injOn.mono hV, fun x hx => hh.kind x (hV hx), fun x hx y hy => hh.inc x (hV hx) y (hV hy),
    fun x hx y hy => hh.adj x (hV hx) y (hV hy)⟩

theorem congr (hh : IsoOn S S' h U) {h' : Ω → Ω'} (e : ∀ x ∈ U, h' x = h x) : IsoOn S S' h' U where
  injOn := hh.injOn.congr fun x hx => (e x hx).symm
  kind x hx := by rw [e x hx, hh.kind x hx]
  inc x hx y hy := by rw [e x hx, e y hy, hh.inc x hx y hy]
  adj x hx y hy := by rw [e x hx, e y hy, hh.adj x hx y hy]

theorem comp {g : Ω' → Ω''} {U' : Set Ω'} (hg : IsoOn S' S'' g U') (hh : IsoOn S S' h U)
    (hU : Set.MapsTo h U U') : IsoOn S S'' (g ∘ h) U where
  injOn := hg.injOn.comp hh.injOn hU
  kind x hx := (hg.kind _ (hU hx)).trans (hh.kind x hx)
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
    exact (hk.kind x hx).trans (hg.kind x hx).symm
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

theorem adj_iff (hh : IsoOn S S' h U) {x y : Ω} (hx : x ∈ U) (hy : y ∈ U) :
    S'.Adj (h x) (h y) ↔ S.Adj x y := or_congr (hh.adj x hx y hy) (hh.adj y hy x hx)

theorem rel_iff (hh : IsoOn S S' h U) {x y : Ω} (hx : x ∈ U) (hy : y ∈ U) :
    S'.Rel (h x) (h y) ↔ S.Rel x y :=
  or_congr (hh.inc x hx y hy) (or_congr (hh.inc y hy x hx)
    (or_congr (hh.adj x hx y hy) (hh.adj y hy x hx)))

variable [DecidableEq Ω']

theorem image_subset_image_iff (hh : IsoOn S S' h U) {X Y : Finset Ω} (hX : (X : Set Ω) ⊆ U)
    (hY : (Y : Set Ω) ⊆ U) : X.image h ⊆ Y.image h ↔ X ⊆ Y := by
  refine ⟨fun e x hx => ?_, fun e => image_subset_image e⟩
  obtain ⟨y, hy, hxy⟩ := mem_image.1 (e (mem_image_of_mem h hx))
  rwa [← hh.injOn (hY hy) (hX hx) hxy]

theorem image_ssubset_image_iff (hh : IsoOn S S' h U) {X Y : Finset Ω} (hX : (X : Set Ω) ⊆ U)
    (hY : (Y : Set Ω) ⊆ U) : X.image h ⊂ Y.image h ↔ X ⊂ Y :=
  and_congr (hh.image_subset_image_iff hX hY) (not_congr (hh.image_subset_image_iff hY hX))

theorem card_image (hh : IsoOn S S' h U) {X : Finset Ω} (hX : (X : Set Ω) ⊆ U) :
    #(X.image h) = #X := card_image_of_injOn (hh.injOn.mono hX)

/-- The predimension is preserved. -/
theorem δ_image (hh : IsoOn S S' h U) {X : Finset Ω} (hX : (X : Set Ω) ⊆ U) :
    S'.δ (X.image h) = S.δ X := by
  have hpairs {r : Ω → Ω → Prop} {r' : Ω' → Ω' → Prop}
      (hr : ∀ x ∈ U, ∀ y ∈ U, (r' (h x) (h y) ↔ r x y)) :
      #(pairs r' (X.image h)) = #(pairs r X) := by
    refine (card_nbij (Prod.map h h) ?_ ?_ ?_).symm
    · rintro ⟨x, y⟩ hxy
      simp only [mem_coe, mem_pairs, Prod.map] at hxy ⊢
      exact ⟨⟨mem_image_of_mem h hxy.1.1, mem_image_of_mem h hxy.1.2⟩,
        (hr x (hX hxy.1.1) y (hX hxy.1.2)).2 hxy.2⟩
    · rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' e
      simp only [mem_coe, mem_pairs, Prod.map, Prod.mk.injEq] at hxy hxy' e
      rw [hh.injOn (hX hxy.1.1) (hX hxy'.1.1) e.1, hh.injOn (hX hxy.1.2) (hX hxy'.1.2) e.2]
    · rintro ⟨x', y'⟩ hxy
      simp only [mem_coe, mem_pairs, mem_image] at hxy
      obtain ⟨⟨⟨x, hx, rfl⟩, y, hy, rfl⟩, hxy⟩ := hxy
      exact ⟨(x, y), mem_coe.2 (mem_pairs.2 ⟨⟨hx, hy⟩, (hr x (hX hx) y (hX hy)).1 hxy⟩), rfl⟩
  have htris : #(S'.tris (X.image h)) = #(S.tris X) := by
    refine (card_nbij (Prod.map h (Prod.map h h)) ?_ ?_ ?_).symm
    · rintro ⟨x, y, z⟩ ht
      simp only [mem_coe, mem_tris, Prod.map] at ht ⊢
      obtain ⟨⟨hx, hy, hz⟩, h₁, h₂, h₃⟩ := ht
      exact ⟨⟨mem_image_of_mem h hx, mem_image_of_mem h hy, mem_image_of_mem h hz⟩,
        (hh.adj x (hX hx) y (hX hy)).2 h₁, (hh.inc x (hX hx) z (hX hz)).2 h₂,
        (hh.inc y (hX hy) z (hX hz)).2 h₃⟩
    · rintro ⟨x, y, z⟩ ht ⟨x', y', z'⟩ ht' e
      simp only [mem_coe, mem_tris, Prod.map, Prod.mk.injEq] at ht ht' e
      rw [hh.injOn (hX ht.1.1) (hX ht'.1.1) e.1, hh.injOn (hX ht.1.2.1) (hX ht'.1.2.1) e.2.1,
        hh.injOn (hX ht.1.2.2) (hX ht'.1.2.2) e.2.2]
    · rintro ⟨x', y', z'⟩ ht
      simp only [mem_coe, mem_tris, mem_image] at ht
      obtain ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, z, hz, rfl⟩, h₁, h₂, h₃⟩ := ht
      exact ⟨(x, y, z), mem_coe.2 (mem_tris.2 ⟨⟨hx, hy, hz⟩, (hh.adj x (hX hx) y (hX hy)).1 h₁,
        (hh.inc x (hX hx) z (hX hz)).1 h₂, (hh.inc y (hX hy) z (hX hz)).1 h₃⟩), rfl⟩
  rw [δ, δ, hpairs hh.inc, hpairs hh.adj, htris, sum_image (hh.injOn.mono hX),
    sum_congr rfl fun x hx => by rw [hh.kind x (hX hx)]]

/-- Closed sets are preserved. -/
theorem closedIn_image (hh : IsoOn S S' h U) (hV : V ⊆ U) {X : Finset Ω}
    (hX : (X : Set Ω) ⊆ V) : S'.ClosedIn (h '' V) (X.image h) ↔ S.ClosedIn V X := by
  have hXU := hX.trans hV
  constructor
  · intro hc
    refine ⟨hX, fun l hl u hu v hv huv ha hul hvl => ?_, fun u hu l hl l' hl' hll hul hul' => ?_⟩
    · obtain ⟨x, hx, e⟩ := mem_image.1 (hc.line (h l) ⟨l, hl, rfl⟩ (h u) (mem_image_of_mem h hu)
        (h v) (mem_image_of_mem h hv) (fun e => huv (hh.injOn (hXU hu) (hXU hv) e))
        (fun h' => ha ((hh.adj_iff (hXU hu) (hXU hv)).1 h'))
        ((hh.inc u (hXU hu) l (hV hl)).2 hul) ((hh.inc v (hXU hv) l (hV hl)).2 hvl))
      rwa [← hh.injOn (hXU hx) (hV hl) e]
    · obtain ⟨x, hx, e⟩ := mem_image.1 (hc.point (h u) ⟨u, hu, rfl⟩ (h l) (mem_image_of_mem h hl)
        (h l') (mem_image_of_mem h hl') (fun e => hll (hh.injOn (hXU hl) (hXU hl') e))
        ((hh.inc u (hV hu) l (hXU hl)).2 hul) ((hh.inc u (hV hu) l' (hXU hl')).2 hul'))
      rwa [← hh.injOn (hXU hx) (hV hu) e]
  · intro hc
    refine ⟨by rw [coe_image]; exact Set.image_mono hX, ?_, ?_⟩
    · rintro _ ⟨l, hl, rfl⟩ u' hu' v' hv' huv ha hul hvl
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hu'
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hv'
      exact mem_image_of_mem h (hc.line l hl u hu v hv (fun e => huv (congrArg h e))
        (fun h' => ha ((hh.adj_iff (hXU hu) (hXU hv)).2 h'))
        ((hh.inc u (hXU hu) l (hV hl)).1 hul) ((hh.inc v (hXU hv) l (hV hl)).1 hvl))
    · rintro _ ⟨u, hu, rfl⟩ m hm m' hm' hll hul hul'
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hm
      obtain ⟨l', hl', rfl⟩ := mem_image.1 hm'
      exact mem_image_of_mem h (hc.point u hu l hl l' hl' (fun e => hll (congrArg h e))
        ((hh.inc u (hV hu) l (hXU hl)).1 hul) ((hh.inc u (hV hu) l' (hXU hl')).1 hul'))

/-- Every closed subset of the image is the image of a closed subset. -/
theorem exists_closedIn (hh : IsoOn S S' h U) (hV : V ⊆ U) {X' : Finset Ω'}
    (hX' : S'.ClosedIn (h '' V) X') : ∃ X : Finset Ω, S.ClosedIn V X ∧ X.image h = X' := by
  obtain ⟨X, hX, rfl⟩ := subset_set_image_iff.1 hX'.subset
  exact ⟨X, (hh.closedIn_image hV hX).1 hX', rfl⟩

/-- Strong sets are preserved. -/
theorem strongIn_image (hh : IsoOn S S' h U) (hV : V ⊆ U) {A : Finset Ω}
    (hA : (A : Set Ω) ⊆ V) : S'.StrongIn (h '' V) (A.image h) ↔ S.StrongIn V A := by
  refine and_congr (hh.closedIn_image hV hA) ⟨fun hs X hX hAX => ?_, fun hs X' hX' hAX => ?_⟩
  · have hXV := hX.subset
    have := hs _ ((hh.closedIn_image hV hXV).2 hX)
      ((hh.image_ssubset_image_iff (hA.trans hV) (hXV.trans hV)).2 hAX)
    rwa [hh.δ_image (hA.trans hV), hh.δ_image (hXV.trans hV)] at this
  · obtain ⟨X, hX, rfl⟩ := hh.exists_closedIn hV hX'
    have hXV := hX.subset
    rw [hh.δ_image (hA.trans hV), hh.δ_image (hXV.trans hV)]
    exact hs X hX ((hh.image_ssubset_image_iff (hA.trans hV) (hXV.trans hV)).1 hAX)

theorem sparse_image (hh : IsoOn S S' h U) {c : ℕ} {V : Finset Ω} (hV : (V : Set Ω) ⊆ U) :
    S'.Sparse c (V.image h) ↔ S.Sparse c V := by
  have hsum : ∀ F ⊆ V, ∑ u ∈ V.image h, (#(S'.thru (F.image h) u) - 1) =
      ∑ u ∈ V, (#(S.thru F u) - 1) := by
    intro F hF
    have hFU := (coe_subset.2 hF).trans hV
    rw [sum_image (hh.injOn.mono hV)]
    refine sum_congr rfl fun u hu => ?_
    have : S'.thru (F.image h) (h u) = (S.thru F u).image h := by
      ext l'
      simp only [mem_thru, mem_image]
      constructor
      · rintro ⟨⟨l, hl, rfl⟩, hul⟩
        exact ⟨l, ⟨hl, (hh.inc u (hV hu) l (hFU hl)).1 hul⟩, rfl⟩
      · rintro ⟨l, ⟨hl, hul⟩, rfl⟩
        exact ⟨⟨l, hl, rfl⟩, (hh.inc u (hV hu) l (hFU hl)).2 hul⟩
    rw [this, hh.card_image ((coe_subset.2 fun l hl => (mem_thru.1 hl).1).trans hFU)]
  constructor
  · intro hs F hF hl
    have hFU := (coe_subset.2 hF).trans hV
    have := hs (F.image h) (image_subset_image hF) fun l' hl' => by
      obtain ⟨l, hlF, rfl⟩ := mem_image.1 hl'
      rw [hh.kind l (hFU hlF), hl l hlF]
    rwa [hsum F hF, hh.card_image hFU] at this
  · intro hs F' hF' hl
    obtain ⟨F, hF, rfl⟩ := subset_image_iff.1 hF'
    have hF := coe_subset.1 hF
    have hFU := (coe_subset.2 hF).trans hV
    rw [hsum F hF, hh.card_image hFU]
    exact hs F hF fun l hl' => by rw [← hh.kind l (hFU hl'), hl _ (mem_image_of_mem h hl')]

/-- The class `𝒦` is preserved. -/
theorem inK_image (hh : IsoOn S S' h U) {V : Finset Ω} (hV : (V : Set Ω) ⊆ U) :
    S'.InK (V.image h) ↔ S.InK V := by
  refine and_congr (hh.sparse_image hV) ?_
  rw [coe_image]
  constructor
  · intro hs X hX
    have hXU := hX.subset.trans hV
    have := hs _ ((hh.closedIn_image hV hX.subset).2 hX)
    rwa [hh.δ_image hXU, hh.card_image hXU] at this
  · intro hs X' hX'
    obtain ⟨X, hX, rfl⟩ := hh.exists_closedIn hV hX'
    have hXU := hX.subset.trans hV
    rw [hh.δ_image hXU, hh.card_image hXU]
    exact hs X hX

end IsoOn

/-! ### The structure induced by a map -/

/-- The structure on `X` that is induced by a map `g : X → Ω`. -/
def comap {X : Type*} (S : PLS Ω) (g : X → Ω) : PLS X where
  kind x := S.kind (g x)
  I x y := S.I (g x) (g y)
  R x y := S.R (g x) (g y)
  I_left h := S.I_left h
  I_right h := S.I_right h
  R_left h := S.R_left h
  R_right h := S.R_right h

theorem isoOn_comap {X : Type*} {g : X → Ω} {U : Set X} (hg : Set.InjOn g U) :
    IsoOn (S.comap g) S g U :=
  ⟨hg, fun _ _ => rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

/-- A map that is injective on `U` is an isomorphism from `U` onto its image with a suitable
structure. -/
theorem exists_isoOn [Nonempty Ω] (S : PLS Ω) (hU : Set.InjOn h U) :
    ∃ S' : PLS Ω', IsoOn S S' h U := by
  have hg : ∀ x ∈ U, Function.invFunOn h U (h x) = x := fun x hx => hU.leftInvOn_invFunOn hx
  refine ⟨S.comap (Function.invFunOn h U), hU, fun x hx => ?_, fun x hx y hy => ?_,
    fun x hx y hy => ?_⟩ <;> simp only [comap]
  · rw [hg x hx]
  · rw [hg x hx, hg y hy]
  · rw [hg x hx, hg y hy]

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

variable [DecidableEq Ω]

theorem image_eq_of_mem_autFix {D : Finset Ω} (hσ : σ ∈ S.autFix D) {X : Finset Ω} (hX : X ⊆ D) :
    X.image σ = X := by
  refine (image_congr fun x hx => ?_).trans image_id
  exact hσ.2.2.2 x (hX hx)

theorem strongIn_image_perm (hσ : σ ∈ S.autFix D) {A : Finset Ω} :
    S.StrongIn Set.univ (A.image σ) ↔ S.StrongIn Set.univ A := by
  have := (isoOn_of_mem_autFix hσ Set.univ).strongIn_image subset_rfl (Set.subset_univ (A : Set Ω))
  rwa [Set.image_univ, σ.range_eq_univ] at this

theorem cl_image_perm (hS : S.Good Set.univ) (hσ : σ ∈ S.autFix D) (X : Finset Ω) :
    S.cl Set.univ (X.image σ) = (S.cl Set.univ X).image σ := by
  have key : ∀ τ ∈ S.autFix D, ∀ Y : Finset Ω,
      S.cl Set.univ (Y.image τ) ⊆ (S.cl Set.univ Y).image τ := fun τ hτ Y =>
    hS.cl_subset ((strongIn_image_perm hτ).2 (hS.strongIn_cl (Set.subset_univ _)))
      (image_subset_image (hS.subset_cl (Set.subset_univ _)))
  refine (key σ hσ X).antisymm ?_
  have h := key σ⁻¹ (inv_mem hσ) (X.image σ)
  rw [image_image, show (σ⁻¹ : Equiv.Perm Ω) ∘ σ = id from funext fun x => by simp, image_id] at h
  refine (image_subset_image h).trans ?_
  rw [image_image, show σ ∘ (σ⁻¹ : Equiv.Perm Ω) = id from funext fun x => by simp, image_id]

theorem rk_image_perm (hS : S.Good Set.univ) (hσ : σ ∈ S.autFix D) (X : Finset Ω) :
    S.rk Set.univ (X.image σ) = S.rk Set.univ X := by
  rw [rk, rk, cl_image_perm hS hσ,
    (isoOn_of_mem_autFix hσ Set.univ).δ_image (Set.subset_univ _)]

end Aut

end PLS

end P0110
