module

public import Formalized.P0083.Frame

/-!
# P0083: invariance under embeddings

The notions of `P0083.Frame` are relative: they are defined for substructures of one structure. Here
we show that they are invariant under embeddings (`P0083.frameOn_map_iff`, `P0083.memOn_map_iff`,
`P0083.strongOn_map_iff`). It follows that a substructure `T` belongs to the class in the relative
sense if and only if `T` belongs to the class as a structure of its own (`P0083.mem_coe_iff`), and
that a substructure `S ≤ T` is strong in the structure `T` if and only if `S` is strong in `T` in
the relative sense (`P0083.strong_comap_iff`).
-/

@[expose] public section

universe u

namespace P0083

open FirstOrder FirstOrder.Language Cardinal
open scoped symmDiff

variable {Λ : Type u} [HasKinds Λ] [DecidableEq Λ]

variable {M N : Type u} [(Lang Λ).Structure M] [(Lang Λ).Structure N] (f : M ↪[Lang Λ] N)
  {S T : (Lang Λ).Substructure M}

omit [DecidableEq Λ] in
theorem isRd_map_iff' {e : M} {y b : N} :
    IsRd Λ (f e) y b ↔ ∃ x a, IsRd Λ e x a ∧ f x = y ∧ f a = b := by
  constructor
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨rowOf Λ e, markOf Λ e, ⟨(is_map_iff f).1 h, rfl, rfl⟩, map_rowOf f, map_markOf f⟩
  · rintro ⟨x, a, h, rfl, rfl⟩
    exact (isRd_map_iff f).2 h

omit [DecidableEq Λ] in
theorem isCol_map_iff' {i : M} {b : N} {u : Λ} :
    IsCol Λ (f i) b u ↔ ∃ a, IsCol Λ i a u ∧ f a = b := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨markOf Λ i, ⟨(is_map_iff f).1 h, rfl⟩, map_markOf f⟩
  · rintro ⟨a, h, rfl⟩
    exact (isCol_map_iff f).2 h

theorem frameOn_map_iff : FrameOn (T.map f.toHom) ↔ FrameOn T := by
  have mem : ∀ {x : M}, x ∈ T → f x ∈ T.map f.toHom := fun {x} hx => ⟨x, hx, rfl⟩
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simpa using h.sort _ (mem hx)
    · intro i hi u hu
      simpa [← map_markOf] using h.markOf_col _ (mem hi) u ((is_map_iff f).2 hu)
    · intro e he hr
      simpa [← map_markOf] using h.markOf_rd _ (mem he) ((is_map_iff f).2 hr)
    · intro e he hr
      simpa [← map_rowOf] using h.rowOf_rd _ (mem he) ((is_map_iff f).2 hr)
    · intro a ha ν hν
      exact f.injective (by simpa using h.markOf_mark _ (mem ha) ν ((is_map_iff f).2 hν))
    · intro x hx hr
      exact f.injective (by simpa using h.markOf_row _ (mem hx) ((is_map_iff f).2 hr))
    · intro x hx hr
      exact f.injective (by simpa using h.rowOf_eq _ (mem hx) (mt (is_map_iff f).1 hr))
    · intro x hx hr D
      exact f.injective (by simpa using h.act_eq _ (mem hx) (mt (is_map_iff f).1 hr) D)
    · intro e he x a hr D
      have := h.act_rd _ (mem he) _ _ ((isRd_map_iff f).2 hr) D
      rwa [← map_act, isRd_map_iff] at this
    · intro e he D D'
      exact f.injective (by simpa using h.act_act _ (mem he) D D')
    · intro e he hr D
      have := h.act_free _ (mem he) ((is_map_iff f).2 hr) D
      rwa [← map_act, f.injective.eq_iff] at this
    · intro x a e he e' he' hr hr'
      obtain ⟨D, hD⟩ := h.act_trans _ _ _ (mem he) _ (mem he') ((isRd_map_iff f).2 hr)
        ((isRd_map_iff f).2 hr')
      rw [← map_act, f.injective.eq_iff] at hD
      exact ⟨D, hD⟩
    · intro a ha ν hν u
      obtain ⟨_, ⟨i, hi, rfl⟩, hi'⟩ := h.exists_col _ (mem ha) ν ((is_map_iff f).2 hν) u
      exact ⟨i, hi, (isCol_map_iff f).1 hi'⟩
    · intro x hx hr a ha ν hν
      obtain ⟨_, ⟨e, he, rfl⟩, he'⟩ := h.exists_rd _ (mem hx) ((is_map_iff f).2 hr) _ (mem ha) ν
        ((is_map_iff f).2 hν)
      exact ⟨e, he, (isRd_map_iff f).1 he'⟩
    · intro e he i hi hv
      obtain ⟨y, b, u, hr, hc⟩ := h.val_dom _ (mem he) _ (mem hi) ((val_map_iff f).2 hv)
      obtain ⟨x, a, hr', rfl, rfl⟩ := (isRd_map_iff' f).1 hr
      exact ⟨x, a, u, hr', (isCol_map_iff f).1 hc⟩
    · intro e he i hi x a u hr hc D
      have := h.val_act _ (mem he) _ (mem hi) _ _ u ((isRd_map_iff f).2 hr)
        ((isCol_map_iff f).2 hc) D
      rwa [← map_act, val_map_iff, val_map_iff] at this
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      simpa using h.sort x hx
    · rintro _ ⟨i, hi, rfl⟩ u hu
      simpa [← map_markOf] using h.markOf_col i hi u ((is_map_iff f).1 hu)
    · rintro _ ⟨e, he, rfl⟩ hr
      simpa [← map_markOf] using h.markOf_rd e he ((is_map_iff f).1 hr)
    · rintro _ ⟨e, he, rfl⟩ hr
      simpa [← map_rowOf] using h.rowOf_rd e he ((is_map_iff f).1 hr)
    · rintro _ ⟨a, ha, rfl⟩ ν hν
      exact (map_markOf f).symm.trans (congrArg f (h.markOf_mark a ha ν ((is_map_iff f).1 hν)))
    · rintro _ ⟨x, hx, rfl⟩ hr
      exact (map_markOf f).symm.trans (congrArg f (h.markOf_row x hx ((is_map_iff f).1 hr)))
    · rintro _ ⟨x, hx, rfl⟩ hr
      exact (map_rowOf f).symm.trans (congrArg f (h.rowOf_eq x hx (mt (is_map_iff f).2 hr)))
    · rintro _ ⟨x, hx, rfl⟩ hr D
      exact (map_act f).symm.trans (congrArg f (h.act_eq x hx (mt (is_map_iff f).2 hr) D))
    · rintro _ ⟨e, he, rfl⟩ y b hr D
      obtain ⟨x, a, hr', rfl, rfl⟩ := (isRd_map_iff' f).1 hr
      have := (isRd_map_iff f).2 (h.act_rd e he x a hr' D)
      rwa [map_act] at this
    · rintro _ ⟨e, he, rfl⟩ D D'
      exact (by simpa using congrArg f (h.act_act e he D D') :
        act D (act D' (f e)) = act (D ∆ D') (f e))
    · rintro _ ⟨e, he, rfl⟩ hr D
      have := h.act_free e he ((is_map_iff f).1 hr) D
      rwa [← f.injective.eq_iff, map_act] at this
    · rintro y b _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ hr hr'
      obtain ⟨x, a, hx, rfl, rfl⟩ := (isRd_map_iff' f).1 hr
      obtain ⟨D, hD⟩ := h.act_trans x a e he e' he' hx ((isRd_map_iff f).1 hr')
      exact ⟨D, (map_act f).symm.trans (congrArg f hD)⟩
    · rintro _ ⟨a, ha, rfl⟩ ν hν u
      obtain ⟨i, hi, hi'⟩ := h.exists_col a ha ν ((is_map_iff f).1 hν) u
      exact ⟨f i, mem hi, (isCol_map_iff f).2 hi'⟩
    · rintro _ ⟨x, hx, rfl⟩ hr _ ⟨a, ha, rfl⟩ ν hν
      obtain ⟨e, he, he'⟩ := h.exists_rd x hx ((is_map_iff f).1 hr) a ha ν ((is_map_iff f).1 hν)
      exact ⟨f e, mem he, (isRd_map_iff f).2 he'⟩
    · rintro _ ⟨e, he, rfl⟩ _ ⟨i, hi, rfl⟩ hv
      obtain ⟨x, a, u, hr, hc⟩ := h.val_dom e he i hi ((val_map_iff f).1 hv)
      exact ⟨f x, f a, u, (isRd_map_iff f).2 hr, (isCol_map_iff f).2 hc⟩
    · rintro _ ⟨e, he, rfl⟩ _ ⟨i, hi, rfl⟩ y b u hr hc D
      obtain ⟨x, a, hr', rfl, rfl⟩ := (isRd_map_iff' f).1 hr
      have := h.val_act e he i hi x a u hr' ((isCol_map_iff f).1 hc) D
      rwa [← val_map_iff f, ← val_map_iff f, map_act] at this

omit [DecidableEq Λ] in
/-- Images of presentations are presentations. -/
theorem presOn_map_iff {R Q : Set M} :
    PresOn (T.map f.toHom) (f '' R) (f '' Q) ↔ PresOn T R Q := by
  have mem : ∀ {x : M}, x ∈ T → f x ∈ T.map f.toHom := fun {x} hx => ⟨x, hx, rfl⟩
  have hQ : ∀ {e : M}, f e ∈ f '' Q ↔ e ∈ Q := f.injective.mem_set_image
  have hfin : ∀ (i a : M), {y | ∃ e ∈ f '' R, IsRd Λ e y (f a) ∧ ¬ (Val Λ e (f i) ↔ e ∈ f '' Q)} =
      f '' {x | ∃ e ∈ R, IsRd Λ e x a ∧ ¬ (Val Λ e i ↔ e ∈ Q)} := by
    intro i a
    ext y
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hr, hv⟩
      obtain ⟨x, b, hr', rfl, hb⟩ := (isRd_map_iff' f).1 hr
      rw [f.injective hb] at hr'
      rw [hQ, val_map_iff] at hv
      exact ⟨x, ⟨e, he, hr', hv⟩, rfl⟩
    · rintro ⟨x, ⟨e, he, hr, hv⟩, rfl⟩
      refine ⟨f e, ⟨e, he, rfl⟩, (isRd_map_iff f).2 hr, ?_⟩
      rwa [hQ, val_map_iff]
  have hsmall : ∀ (a a' : M), {y | (∃ e ∈ f '' R, e ∈ f '' Q ∧ IsRd Λ e y (f a)) ∧
        ∃ e ∈ f '' R, e ∈ f '' Q ∧ IsRd Λ e y (f a')} =
      f '' {x | (∃ e ∈ R, e ∈ Q ∧ IsRd Λ e x a) ∧ ∃ e ∈ R, e ∈ Q ∧ IsRd Λ e x a'} := by
    intro a a'
    ext y
    constructor
    · rintro ⟨⟨_, ⟨e, he, rfl⟩, hq, hr⟩, _, ⟨e', he', rfl⟩, hq', hr'⟩
      obtain ⟨x, b, h1, rfl, hb⟩ := (isRd_map_iff' f).1 hr
      rw [f.injective hb] at h1
      exact ⟨x, ⟨⟨e, he, hQ.1 hq, h1⟩, e', he', hQ.1 hq', (isRd_map_iff f).1 hr'⟩, rfl⟩
    · rintro ⟨x, ⟨⟨e, he, hq, hr⟩, e', he', hq', hr'⟩, rfl⟩
      exact ⟨⟨f e, ⟨e, he, rfl⟩, hQ.2 hq, (isRd_map_iff f).2 hr⟩, f e', ⟨e', he', rfl⟩, hQ.2 hq',
        (isRd_map_iff f).2 hr'⟩
  constructor
  · intro h
    refine ⟨fun e he => ?_, fun x hx hr a ha ν hν => ?_, fun i hi a u hc => ?_,
      fun a ha a' ha' ν hν hν' hne => ?_⟩
    · obtain ⟨e', he', hee⟩ := h.subset ⟨e, he, rfl⟩
      exact f.injective hee ▸ he'
    · obtain ⟨_, ⟨e, he, rfl⟩, he'⟩ := h.exists_rd _ (mem hx) ((is_map_iff f).2 hr) _ (mem ha) ν
        ((is_map_iff f).2 hν)
      exact ⟨e, he, (isRd_map_iff f).1 he'⟩
    · have := h.finite _ (mem hi) _ u ((isCol_map_iff f).2 hc)
      rw [hfin] at this
      exact this.of_finite_image f.injective.injOn
    · have := h.small _ (mem ha) _ (mem ha') ν ((is_map_iff f).2 hν) ((is_map_iff f).2 hν')
        (f.injective.ne hne)
      rwa [hsmall, Cardinal.mk_image_eq f.injective] at this
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      exact mem (h.subset he)
    · rintro _ ⟨x, hx, rfl⟩ hr _ ⟨a, ha, rfl⟩ ν hν
      obtain ⟨e, he, he'⟩ := h.exists_rd x hx ((is_map_iff f).1 hr) a ha ν ((is_map_iff f).1 hν)
      exact ⟨f e, ⟨e, he, rfl⟩, (isRd_map_iff f).2 he'⟩
    · rintro _ ⟨i, hi, rfl⟩ b u hc
      obtain ⟨a, hc', rfl⟩ := (isCol_map_iff' f).1 hc
      exact (hfin i a).symm ▸ (h.finite i hi a u hc').image f
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ ν hν hν' hne
      have := h.small a ha a' ha' ν ((is_map_iff f).1 hν) ((is_map_iff f).1 hν')
        fun h => hne (congrArg f h)
      rw [← Cardinal.mk_image_eq f.injective, ← hsmall] at this
      exact this

omit [DecidableEq Λ] in
/-- Only the readings in `R` matter for `Q`. -/
theorem PresOn.inter {R Q : Set M} (h : PresOn T R Q) : PresOn T R (Q ∩ R) := by
  refine ⟨h.subset, h.exists_rd, fun i hi a u hc => (h.finite i hi a u hc).subset ?_,
    fun a ha a' ha' ν hν hν' hne => (Cardinal.mk_le_mk_of_subset ?_).trans
      (h.small a ha a' ha' ν hν hν' hne)⟩
  · rintro x ⟨e, he, hr, hv⟩
    exact ⟨e, he, hr, fun h' => hv ⟨fun h1 => ⟨h'.1 h1, he⟩, fun h1 => h'.2 h1.1⟩⟩
  · rintro x ⟨⟨e, he, hq, hr⟩, e', he', hq', hr'⟩
    exact ⟨⟨e, he, hq.1, hr⟩, e', he', hq'.1, hr'⟩

theorem memOn_map_iff : MemOn (T.map f.toHom) ↔ MemOn T := by
  constructor
  · rintro ⟨hF, R, Q, h⟩
    refine ⟨(frameOn_map_iff f).1 hF, f ⁻¹' R, f ⁻¹' (Q ∩ R), (presOn_map_iff f).1 ?_⟩
    have hR : R ⊆ Set.range f := by
      intro e he
      obtain ⟨x, -, rfl⟩ := h.subset he
      exact ⟨x, rfl⟩
    rw [Set.image_preimage_eq_of_subset hR,
      Set.image_preimage_eq_of_subset (Set.inter_subset_right.trans hR)]
    exact h.inter
  · rintro ⟨hF, R, Q, h⟩
    exact ⟨(frameOn_map_iff f).2 hF, f '' R, f '' Q, (presOn_map_iff f).2 h⟩

omit [DecidableEq Λ] in
theorem selIn_map_iff {x a : M} :
    SelIn (T.map f.toHom) (S.map f.toHom) (f x) (f a) ↔ SelIn T S x a := by
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hr, hv⟩
    exact ⟨e, he, (isRd_map_iff f).1 hr, fun i hi u hc =>
      (val_map_iff f).1 (hv (f i) ⟨i, hi, rfl⟩ u ((isCol_map_iff f).2 hc))⟩
  · rintro ⟨e, he, hr, hv⟩
    refine ⟨f e, ⟨e, he, rfl⟩, (isRd_map_iff f).2 hr, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ u hc
    exact (val_map_iff f).2 (hv i hi u ((isCol_map_iff f).1 hc))

theorem strongOn_map_iff : StrongOn (S.map f.toHom) (T.map f.toHom) ↔ StrongOn S T := by
  have mem : ∀ {U : (Lang Λ).Substructure M} {x : M}, x ∈ U → f x ∈ U.map f.toHom :=
    fun {U x} hx => ⟨x, hx, rfl⟩
  have mem' : ∀ {U : (Lang Λ).Substructure M} {x : M}, f x ∈ U.map f.toHom → x ∈ U := by
    rintro U x ⟨y, hy, hxy⟩
    exact f.injective hxy ▸ hy
  constructor
  · intro h
    refine ⟨fun x hx => mem' (h.le (mem hx)), (memOn_map_iff f).1 h.mem,
      (frameOn_map_iff f).1 h.frame, fun x hx hxS hr a ha ν hν => ?_,
      fun x hx hxS hr ν a ha a' ha' hν hν' hs hs' => ?_⟩
    · obtain ⟨_, ⟨e, he, rfl⟩, hr', b, hb⟩ := h.const _ (mem hx) (mt mem' hxS)
        ((is_map_iff f).2 hr) _ (mem ha) ν ((is_map_iff f).2 hν)
      exact ⟨e, he, (isRd_map_iff f).1 hr', b, fun i hi u hc => (val_map_iff f).symm.trans
        (hb (f i) (mem hi) u ((isCol_map_iff f).2 hc))⟩
    · exact f.injective (h.sel _ (mem hx) (mt mem' hxS) ((is_map_iff f).2 hr) ν _ (mem ha) _
        (mem ha') ((is_map_iff f).2 hν) ((is_map_iff f).2 hν') ((selIn_map_iff f).2 hs)
        ((selIn_map_iff f).2 hs'))
  · intro h
    refine ⟨Substructure.monotone_map h.le, (memOn_map_iff f).2 h.mem,
      (frameOn_map_iff f).2 h.frame, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ hxS hr _ ⟨a, ha, rfl⟩ ν hν
      obtain ⟨e, he, hr', b, hb⟩ := h.const x hx (fun hS => hxS (mem hS)) ((is_map_iff f).1 hr) a
        ha ν ((is_map_iff f).1 hν)
      refine ⟨f e, mem he, (isRd_map_iff f).2 hr', b, ?_⟩
      rintro _ ⟨i, hi, rfl⟩ u hc
      exact (val_map_iff f).trans (hb i hi u ((isCol_map_iff f).1 hc))
    · rintro _ ⟨x, hx, rfl⟩ hxS hr ν _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ hν hν' hs hs'
      exact congrArg f (h.sel x hx (fun hS => hxS (mem hS)) ((is_map_iff f).1 hr) ν a ha a' ha'
        ((is_map_iff f).1 hν) ((is_map_iff f).1 hν') ((selIn_map_iff f).1 hs)
        ((selIn_map_iff f).1 hs'))

omit [DecidableEq Λ] in
theorem map_top_subtype (T : (Lang Λ).Substructure M) :
    (⊤ : (Lang Λ).Substructure T).map T.subtype.toHom = T := by
  rw [← Hom.range_eq_map, Substructure.range_subtype]

/-- The substructure `T`, as a structure of its own, belongs to the class if and only if `T` belongs
to the class in the relative sense. -/
theorem mem_coe_iff : Mem Λ T ↔ MemOn T := by
  rw [Mem, ← memOn_map_iff T.subtype, map_top_subtype]

theorem strong_comap_iff (h : S ≤ T) : Strong (S.comap T.subtype.toHom) ↔ StrongOn S T := by
  have : (S.comap T.subtype.toHom).map T.subtype.toHom = S := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, h hx⟩, hx, rfl⟩⟩
  rw [Strong, ← strongOn_map_iff T.subtype, map_top_subtype, this]

omit [DecidableEq Λ] in
theorem map_top_equiv (e : M ≃[Lang Λ] N) :
    (⊤ : (Lang Λ).Substructure M).map e.toEmbedding.toHom = ⊤ := by
  ext y
  simp only [Substructure.mem_top, iff_true]
  exact ⟨e.symm y, trivial, e.apply_symm_apply y⟩

theorem mem_iff_of_equiv (e : M ≃[Lang Λ] N) : Mem Λ N ↔ Mem Λ M := by
  rw [Mem, Mem, ← memOn_map_iff e.toEmbedding, map_top_equiv]

theorem strong_iff_of_equiv (e : M ≃[Lang Λ] N) : Strong (S.map e.toHom) ↔ Strong S := by
  rw [Strong, Strong, ← strongOn_map_iff e.toEmbedding, map_top_equiv]
  rfl

end P0083
