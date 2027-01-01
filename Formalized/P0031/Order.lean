module

public import Formalized.P0031.Kaye
public import Formalized.P0031.OrderIso
public import Formalized.P0032.Corollaries

/-!
# P0031: a bijection that preserves the order

This file corresponds to Sections 4 and 6 of the paper. Let `M` and `N` be countable recursively
saturated models of Peano arithmetic, and let `α` be an isomorphism between the abstract groups
`aut M` and `aut N`. By the small index property (problem P0032) `α` is a homeomorphism
(`P0031.isHomeo`, Proposition 4.2 of the paper). With Kaye's theorem we find a bijection `Φ : M → N`
that preserves the order and satisfies `Φ (g x) = α g (Φ x)` (`P0031.exists_isCompatible`,
Proposition 6.1 of the paper).

For a nonstandard element `y` the paper considers two neighbouring cuts, `E(S⁻(y))` and `E(S⁺(y))`.
If `e = T(y)`, then they are `P0031.lowerSegment e` and `expSegment e`. The homeomorphism `α` maps
the pointwise stabilizers of these two cuts to closed subgroups of `aut N` with an open normalizer.
By Kaye's theorem these are, near the identity, the stabilizers of two cuts of `N`. We take any
element `e'` between them, and we show that `α` maps the stabilizer of `expSegment e` to the
stabilizer of `expSegment e'`, up to equality near the identity (`P0031.exists_corresponds`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0031

variable {M N : Type} [ORingStructure M] [ORingStructure N]

/-! ### The isomorphism is a homeomorphism -/

/-- The isomorphism `α` is a homeomorphism for the topology of pointwise convergence. The
stabilizers of elements form a basis of the neighbourhoods of `1`, and so we can say this without
topology. -/
structure IsHomeo (α : aut M ≃* aut N) : Prop where
  exists_left (b : M) : ∃ b' : N, ∀ h : aut N, (h : Equiv.Perm N) b' = b' →
    (α.symm h : Equiv.Perm M) b = b
  exists_right (b' : N) : ∃ b : M, ∀ g : aut M, (g : Equiv.Perm M) b = b →
    (α g : Equiv.Perm N) b' = b'

theorem IsHomeo.symm {α : aut M ≃* aut N} (h : IsHomeo α) : IsHomeo α.symm :=
  ⟨h.exists_right, h.exists_left⟩

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- **Proposition 4.2 of the paper**, for the full automorphism groups. This is the only place where
we use the small index property. Only `M` has to be recursively saturated; compare Remark 4.3 of the
paper. -/
theorem isHomeo [Countable M] [Countable N] (hM : RecursivelySaturated ℒₒᵣ M)
    (α : aut M ≃* aut N) : IsHomeo α := by
  let _ : TopologicalSpace M := ⊥
  let _ : TopologicalSpace N := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have : DiscreteTopology N := ⟨rfl⟩
  obtain ⟨h₁, h₂⟩ := P0032.continuous_mulEquiv hM (P := aut N) isClosed_aut α
  constructor
  · intro b
    exact exists_stabilizer_subset le_rfl
      (((isOpen_setOf_apply_eq (aut M) b b).preimage h₂).mem_nhds (by simp))
  · intro b
    exact exists_stabilizer_subset le_rfl
      (((isOpen_setOf_apply_eq (aut N) b b).preimage h₁).mem_nhds (by simp))

/-! ### Closed subgroups with an open normalizer -/

/-- The subgroup `K` belongs to the set `𝒦(G)` of the paper: it is closed, and its normalizer is
open, that is, the normalizer contains the stabilizer of an element. -/
structure IsLocNormal (K : Subgroup (aut M)) : Prop where
  closed (h : aut M) : (∀ p, ∃ k ∈ K, (k : Equiv.Perm M) p = (h : Equiv.Perm M) p) → h ∈ K
  normal : ∃ b, ∀ g : aut M, (g : Equiv.Perm M) b = b → ∀ k ∈ K, g * k * g⁻¹ ∈ K

/-- The relation `K ≲ K'` of the paper: near the identity `K` is contained in `K'`. -/
def LocLE (K K' : Subgroup (aut M)) : Prop :=
  ∃ b, ∀ h : aut M, (h : Equiv.Perm M) b = b → h ∈ K → h ∈ K'

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem LocLE.of_le {K K' : Subgroup (aut M)} (h : K ≤ K') [Nonempty M] : LocLE K K' :=
  ⟨Classical.arbitrary M, fun _ _ hh ↦ h hh⟩

theorem LocLE.trans {K K' K'' : Subgroup (aut M)} (h : LocLE K K') (h' : LocLE K' K'') :
    LocLE K K'' := by
  obtain ⟨b, h⟩ := h
  obtain ⟨b', h'⟩ := h'
  refine ⟨⟪b, b'⟫, fun g hg hgK ↦ ?_⟩
  rw [aut_pair g.2] at hg
  obtain ⟨hb, hb'⟩ := pair_ext_iff.mp hg
  exact h' g hb' (h g hb hgK)

/-- The pointwise stabilizer of `J` as a subgroup of the automorphism group. -/
def stabAut (J : Set M) : Subgroup (aut M) := (stab J).subgroupOf (aut M)

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem mem_stabAut_iff {J : Set M} {h : aut M} :
    h ∈ stabAut J ↔ ∀ x ∈ J, (h : Equiv.Perm M) x = x :=
  Subgroup.mem_subgroupOf.trans (mem_stab_iff.trans (and_iff_right h.2))

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- If the stabilizer of `b` maps `J` to itself, then the pointwise stabilizer of `J` belongs to
`𝒦(G)`. -/
theorem isLocNormal_stabAut {J : Set M} {b : M}
    (hb : ∀ g ∈ aut M, g b = b → ∀ x ∈ J, g x ∈ J) : IsLocNormal (stabAut J) where
  closed h hh := mem_stabAut_iff.mpr fun x hx ↦ by
    obtain ⟨k, hk, hkx⟩ := hh x
    rw [← hkx]
    exact mem_stabAut_iff.mp hk x hx
  normal := ⟨b, fun g hg k hk ↦ mem_stabAut_iff.mpr fun x hx ↦ by
    have h₁ : (g : Equiv.Perm M)⁻¹ x ∈ J :=
      hb _ (inv_mem g.2) (by rw [Equiv.Perm.inv_eq_iff_eq, hg]) x hx
    change (g : Equiv.Perm M) ((k : Equiv.Perm M) ((g : Equiv.Perm M)⁻¹ x)) = x
    rw [mem_stabAut_iff.mp hk _ h₁]
    simp⟩

/-- **Step 1 (a) of the proof of Proposition 6.1 of the paper.** -/
theorem locLE_stabAut_iff [Countable M] (hM : RecursivelySaturated ℒₒᵣ M) {J J' : Set M}
    (hJ : IsExpCut J) (hJ' : IsExpCut J') : LocLE (stabAut J) (stabAut J') ↔ J' ⊆ J := by
  constructor
  · rintro ⟨b, h⟩ x hx
    by_contra hxJ
    obtain ⟨g, hg, hgb, y, hy, hgy⟩ := exists_mem_stab_apply_ne hM hJ hxJ b
    exact hgy (mem_stabAut_iff.mp (h ⟨g, hg.1⟩ hgb hg) y (hJ'.le_mem hx hy))
  · exact fun h ↦ .of_le fun g hg ↦
      mem_stabAut_iff.mpr fun x hx ↦ mem_stabAut_iff.mp hg x (h hx)

/-- **Step 1 (b) of the proof of Proposition 6.1 of the paper.** Near the identity every closed
subgroup with an open normalizer is the pointwise stabilizer of a cut that is closed under
exponentiation. -/
theorem IsLocNormal.exists_locLE [Countable M] (hM : RecursivelySaturated ℒₒᵣ M)
    {K : Subgroup (aut M)} (hK : IsLocNormal K) :
    ∃ J, IsExpCut J ∧ LocLE K (stabAut J) ∧ LocLE (stabAut J) K := by
  obtain ⟨b, hb⟩ := hK.normal
  -- the group `K ∩ G_b` is a closed normal subgroup of `G_b`
  let U : Subgroup (aut M) := (MulAction.stabilizer (Equiv.Perm M) b).comap (aut M).subtype
  have hU (h : aut M) : h ∈ U ↔ (h : Equiv.Perm M) b = b := Iff.rfl
  obtain ⟨J, hJ, h⟩ := exists_isExpCut_mem_iff hM b (K ⊓ U) (fun k hk ↦ hk.2)
    (fun g hg k hk ↦ ⟨hb g hg k hk.1, U.mul_mem (U.mul_mem hg hk.2) (U.inv_mem hg)⟩) fun h hh ↦ by
      refine ⟨hK.closed h fun p ↦ ?_, ?_⟩
      · obtain ⟨k, hk, hkp⟩ := hh p
        exact ⟨k, hk.1, hkp⟩
      · obtain ⟨k, hk, hkb⟩ := hh b
        exact (hU h).mpr (hkb ▸ hk.2)
  exact ⟨J, hJ, ⟨b, fun g hg hgK ↦ mem_stabAut_iff.mpr ((h g).mp ⟨hgK, hg⟩).2⟩,
    ⟨b, fun g hg hgJ ↦ ((h g).mpr ⟨hg, mem_stabAut_iff.mp hgJ⟩).1⟩⟩

/-! ### The homeomorphism respects these notions -/

section Homeo

variable {α : aut M ≃* aut N} (hα : IsHomeo α)

include hα

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- The image of a closed subgroup with an open normalizer has the same properties. The image of `K`
under `α` is written as the preimage of `K` under `α⁻¹`. -/
theorem IsLocNormal.comap {K : Subgroup (aut M)} (hK : IsLocNormal K) :
    IsLocNormal (K.comap α.symm.toMonoidHom) where
  closed h hh := hK.closed (α.symm h) fun p ↦ by
    obtain ⟨p', hp'⟩ := hα.exists_left p
    obtain ⟨k, hk, hkp⟩ := hh p'
    refine ⟨α.symm k, hk, ?_⟩
    have h₁ := hp' (h⁻¹ * k) (by
      change (h : Equiv.Perm N)⁻¹ ((k : Equiv.Perm N) p') = p'
      rw [hkp]
      simp)
    rw [map_mul, map_inv] at h₁
    change (α.symm h : Equiv.Perm M)⁻¹ ((α.symm k : Equiv.Perm M) p) = p at h₁
    rwa [Equiv.Perm.inv_eq_iff_eq] at h₁
  normal := by
    obtain ⟨b, hb⟩ := hK.normal
    obtain ⟨b', hb'⟩ := hα.exists_left b
    refine ⟨b', fun g hg k hk ↦ ?_⟩
    have := hb _ (hb' g hg) _ hk
    change α.symm (g * k * g⁻¹) ∈ K
    rw [map_mul, map_mul, map_inv]
    exact this

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- The homeomorphism `α` respects the relation `≲` in both directions. -/
theorem locLE_comap_iff {K K' : Subgroup (aut M)} :
    LocLE (K.comap α.symm.toMonoidHom) (K'.comap α.symm.toMonoidHom) ↔ LocLE K K' := by
  constructor
  · rintro ⟨b', h⟩
    obtain ⟨b, hb⟩ := hα.exists_right b'
    refine ⟨b, fun g hg hgK ↦ ?_⟩
    have := h (α g) (hb g hg) (by
      change α.symm (α g) ∈ K
      rwa [MulEquiv.symm_apply_apply])
    change α.symm (α g) ∈ K' at this
    rwa [MulEquiv.symm_apply_apply] at this
  · rintro ⟨b, h⟩
    obtain ⟨b', hb'⟩ := hα.exists_left b
    exact ⟨b', fun g hg hgK ↦ h _ (hb' g hg) hgK⟩

end Homeo

/-! ### The segments of single elements -/

theorem aut_mem_expSegment_iff {g : Equiv.Perm M} (hg : g ∈ aut M) {x d : M} :
    g x ∈ expSegment (g d) ↔ x ∈ expSegment d := by
  have h₁ (n : ℕ) : g (Exp.exp^[n] d) = Exp.exp^[n] (g d) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact DefFun.aut₁ (f := fun x ↦ Exp.exp x) (by show_definable) hg _
  exact exists_congr fun n ↦ by rw [← h₁, aut_le hg]

/-- The group of all automorphisms that fix all elements up to `e`, or equivalently all elements of
`expSegment e`. -/
def fixUpTo (e : M) : Subgroup (aut M) := stabAut (expSegment e)

theorem mem_fixUpTo_iff {e : M} {h : aut M} :
    h ∈ fixUpTo e ↔ ∀ x ≤ e, (h : Equiv.Perm M) x = x := by
  change (h : Equiv.Perm M) ∈ stab (expSegment e) ↔ _
  rw [← stab_expSegment, mem_stab_iff, and_iff_right h.2]
  rfl

theorem isLocNormal_fixUpTo (e : M) : IsLocNormal (fixUpTo e) :=
  isLocNormal_stabAut (b := e) fun g hg hge x hx ↦ by
    have := (aut_mem_expSegment_iff hg).mpr hx
    rwa [hge] at this

/-- The greatest cut that is closed under exponentiation and does not contain `e`, for a nonstandard
`e`. It consists of all `x` with `expₙ(x) < e` for all natural numbers `n`. -/
def lowerSegment (e : M) : Set M := {x | e ∉ expSegment x}

theorem isExpCut_lowerSegment {e : M} (he : IsNonstandardElement e) :
    IsExpCut (lowerSegment e) where
  zero_mem := fun ⟨n, hn⟩ ↦ by
    obtain ⟨l, hl⟩ := P0032.exists_natCast_iterate_exp (M := M) n 0
    rw [Nat.cast_zero] at hl
    exact (he l).not_ge (hl ▸ hn)
  le_mem := fun {x y} hy hxy h ↦
    hy (expSegment_subset (isExpCut_expSegment y) (le_mem_expSegment hxy) h)
  exp_mem := fun {x} hx h ↦
    hx (expSegment_subset (isExpCut_expSegment x)
      ((isExpCut_expSegment x).exp_mem (le_mem_expSegment le_rfl)) h)

theorem isLocNormal_lowerSegment (e : M) : IsLocNormal (stabAut (lowerSegment e)) :=
  isLocNormal_stabAut (b := e) fun g hg hge x hx h ↦ hx (by
    rw [← aut_mem_expSegment_iff hg]
    rwa [hge])

/-- Between the cuts `lowerSegment e` and `expSegment e` there is no other cut that is closed under
exponentiation. -/
theorem expSegment_subset_of_not_subset {J : Set M} (hJ : IsExpCut J) {e : M}
    (h : ¬J ⊆ lowerSegment e) : expSegment e ⊆ J := by
  obtain ⟨x, hx, hxe⟩ := Set.not_subset.mp h
  exact expSegment_subset hJ (expSegment_subset hJ hx (not_not.mp hxe))

/-! ### The correspondence -/

/-- The isomorphism `α` maps the group `fixUpTo e` to the group `fixUpTo e'`, up to equality near
the identity. -/
def Corresponds (α : aut M ≃* aut N) (e : M) (e' : N) : Prop :=
  LocLE ((fixUpTo e).comap α.symm.toMonoidHom) (fixUpTo e') ∧
    LocLE (fixUpTo e') ((fixUpTo e).comap α.symm.toMonoidHom)

section Corresponds

variable {α : aut M ≃* aut N} (hα : IsHomeo α)

include hα

/-- The correspondence is symmetric. -/
theorem Corresponds.symm {e : M} {e' : N} (h : Corresponds α e e') :
    Corresponds α.symm e' e := by
  have h₁ (K : Subgroup (aut M)) :
      (K.comap α.symm.toMonoidHom).comap α.symm.symm.toMonoidHom = K := by
    ext g
    change α.symm (α g) ∈ K ↔ g ∈ K
    rw [MulEquiv.symm_apply_apply]
  constructor
  · have := (locLE_comap_iff hα.symm).mpr h.2
    rwa [h₁] at this
  · have := (locLE_comap_iff hα.symm).mpr h.1
    rwa [h₁] at this

/-- **Steps 1 to 3 of the proof of Proposition 6.1 of the paper.** Every nonstandard `e` corresponds
to some nonstandard `e'`. -/
theorem exists_corresponds [Countable M] [Countable N] (hM : RecursivelySaturated ℒₒᵣ M)
    (hN : RecursivelySaturated ℒₒᵣ N) {e : M} (he : IsNonstandardElement e) :
    ∃ e' : N, IsNonstandardElement e' ∧ Corresponds α e e' := by
  -- the cuts for the images of the stabilizers of `expSegment e` and of `lowerSegment e`
  obtain ⟨J, hJ, hJ₁, hJ₂⟩ := ((isLocNormal_fixUpTo e).comap hα).exists_locLE hN
  obtain ⟨I, hI, hI₁, hI₂⟩ := ((isLocNormal_lowerSegment e).comap hα).exists_locLE hN
  have hJI : ¬J ⊆ I := fun h ↦ by
    have h₁ := (hI₁.trans ((locLE_stabAut_iff hN hI hJ).mpr h)).trans hJ₂
    rw [locLE_comap_iff hα] at h₁
    have h₂ := (locLE_stabAut_iff hM (isExpCut_lowerSegment he) (isExpCut_expSegment e)).mp h₁
    exact h₂ (le_mem_expSegment le_rfl) (le_mem_expSegment le_rfl)
  -- we take any element between them
  obtain ⟨e', he'J, he'I⟩ := Set.not_subset.mp hJI
  refine ⟨e', hI.isNonstandardElement he'I, ?_⟩
  have h₁ : LocLE ((fixUpTo e).comap α.symm.toMonoidHom) (fixUpTo e') :=
    hJ₁.trans ((locLE_stabAut_iff hN hJ (isExpCut_expSegment e')).mpr (expSegment_subset hJ he'J))
  refine ⟨h₁, ?_⟩
  -- the preimage of the stabilizer of `expSegment e'`
  have hcomap (K : Subgroup (aut N)) :
      (K.comap α.symm.symm.toMonoidHom).comap α.symm.toMonoidHom = K := by
    ext g
    change α (α.symm g) ∈ K ↔ g ∈ K
    rw [MulEquiv.apply_symm_apply]
  obtain ⟨Q, hQ, hQ₁, hQ₂⟩ := ((isLocNormal_fixUpTo e').comap hα.symm).exists_locLE hM
  have hQe : ¬Q ⊆ lowerSegment e := fun h ↦ by
    have h₂ := ((locLE_stabAut_iff hM (isExpCut_lowerSegment he) hQ).mpr h).trans hQ₂
    rw [← locLE_comap_iff hα, hcomap] at h₂
    exact he'I ((locLE_stabAut_iff hN hI (isExpCut_expSegment e')).mp (hI₂.trans h₂)
      (le_mem_expSegment le_rfl))
  have h₂ := hQ₁.trans ((locLE_stabAut_iff hM hQ (isExpCut_expSegment e)).mpr
    (expSegment_subset_of_not_subset hQ hQe))
  rwa [← locLE_comap_iff hα, hcomap] at h₂

/-- The correspondence preserves the order. -/
theorem Corresponds.mem_expSegment_iff [Countable M] [Countable N]
    (hM : RecursivelySaturated ℒₒᵣ M) (hN : RecursivelySaturated ℒₒᵣ N) {e f : M} {e' f' : N}
    (h : Corresponds α e e') (h' : Corresponds α f f') :
    e ∈ expSegment f ↔ e' ∈ expSegment f' := by
  have key {K : Type} [ORingStructure K] [K↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable K]
      (hK : RecursivelySaturated ℒₒᵣ K) (e f : K) :
      LocLE (fixUpTo f) (fixUpTo e) ↔ e ∈ expSegment f :=
    (locLE_stabAut_iff hK (isExpCut_expSegment f) (isExpCut_expSegment e)).trans
      ⟨fun h ↦ h (le_mem_expSegment le_rfl), expSegment_subset (isExpCut_expSegment f)⟩
  rw [← key hM, ← key hN, ← locLE_comap_iff hα]
  exact ⟨fun h₁ ↦ (h'.2.trans h₁).trans h.1, fun h₁ ↦ (h'.1.trans h₁).trans h.2⟩

omit hα in
/-- The correspondence is compatible with the automorphisms. -/
theorem Corresponds.map_aut {e : M} {e' : N} (h : Corresponds α e e') (g : aut M) :
    Corresponds α ((g : Equiv.Perm M) e) ((α g : Equiv.Perm N) e') := by
  have key {K : Type} [ORingStructure K] [K↓[ℒₒᵣ] ⊧* 𝗣𝗔] (g h : aut K) (e : K) :
      g⁻¹ * h * g ∈ fixUpTo e ↔ h ∈ fixUpTo ((g : Equiv.Perm K) e) := by
    rw [mem_fixUpTo_iff, mem_fixUpTo_iff]
    constructor
    · intro hh x hx
      obtain ⟨x, rfl⟩ := (g : Equiv.Perm K).surjective x
      have := hh x ((aut_le g.2 _ _).mp hx)
      change (g : Equiv.Perm K)⁻¹ ((h : Equiv.Perm K) ((g : Equiv.Perm K) x)) = x at this
      rwa [Equiv.Perm.inv_eq_iff_eq] at this
    · intro hh x hx
      change (g : Equiv.Perm K)⁻¹ ((h : Equiv.Perm K) ((g : Equiv.Perm K) x)) = x
      rw [hh _ ((aut_le g.2 _ _).mpr hx)]
      simp
  have hmem (h : aut N) : (α g)⁻¹ * h * α g ∈ (fixUpTo e).comap α.symm.toMonoidHom ↔
      h ∈ (fixUpTo ((g : Equiv.Perm M) e)).comap α.symm.toMonoidHom := by
    change α.symm ((α g)⁻¹ * h * α g) ∈ fixUpTo e ↔ α.symm h ∈ fixUpTo _
    rw [map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply, key]
  have hfix {b : N} {h : aut N} (hb : (h : Equiv.Perm N) ((α g : Equiv.Perm N) b) =
      (α g : Equiv.Perm N) b) : (((α g)⁻¹ * h * α g : aut N) : Equiv.Perm N) b = b := by
    change (α g : Equiv.Perm N)⁻¹ ((h : Equiv.Perm N) ((α g : Equiv.Perm N) b)) = b
    rw [hb]
    simp
  obtain ⟨⟨b, h₁⟩, b', h₂⟩ := h
  exact ⟨⟨(α g : Equiv.Perm N) b, fun h hb hh ↦ (key _ _ _).mp (h₁ _ (hfix hb) ((hmem h).mpr hh))⟩,
    (α g : Equiv.Perm N) b', fun h hb hh ↦ (hmem h).mp (h₂ _ (hfix hb) ((key _ _ _).mpr hh))⟩

end Corresponds

/-- If the segment of `T(z)` contains a nonstandard element, then `z` is nonstandard. -/
theorem isNonstandardElement_of_mem_expSegment_tower {e z : M} (he : IsNonstandardElement e)
    (h : e ∈ expSegment (tower z)) : IsNonstandardElement z := by
  by_contra hz
  obtain ⟨k, hk⟩ := not_forall.mp hz
  obtain ⟨k, rfl⟩ := eq_nat_of_le_nat (not_lt.mp hk)
  obtain ⟨n, hn⟩ := h
  obtain ⟨l, hl⟩ := P0032.exists_natCast_iterate_exp (M := M) (k + n) 1
  have h₁ : Exp.exp^[n] (tower (k : M)) = l := by
    have h₂ : Exp.exp^[k + n] ((1 : ℕ) : M) = tower ((k + n : ℕ) : M) := by
      simpa [tower_zero] using iterate_exp_tower (k + n) (0 : M)
    rw [iterate_exp_tower, ← hl, h₂]
    push_cast
    rfl
  exact (he l).not_ge (h₁ ▸ hn)

variable [Countable M] [Countable N]

/-- **Proposition 6.1 of the paper**, for a homeomorphism `α`. By `isHomeo` every isomorphism of the
abstract groups is a homeomorphism. -/
theorem exists_isCompatible (hM : RecursivelySaturated ℒₒᵣ M) (hN : RecursivelySaturated ℒₒᵣ N)
    {α : aut M ≃* aut N} (hα : IsHomeo α) : ∃ Φ : M ≃ N, IsCompatible α Φ := by
  -- two nonstandard elements correspond to each other if this is true for the values of `T`
  have key {M N : Type} [ORingStructure M] [ORingStructure N] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
      [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M] [Countable N] (hM : RecursivelySaturated ℒₒᵣ M)
      (hN : RecursivelySaturated ℒₒᵣ N) {α : aut M ≃* aut N} (hα : IsHomeo α) {y : M}
      (hy : IsNonstandardElement y) :
      ∃ z : N, IsNonstandardElement z ∧ Corresponds α (tower y) (tower z) := by
    obtain ⟨e, he, h⟩ := exists_corresponds hα hM hN (e := tower y)
      fun n ↦ (hy n).trans_le (le_tower y)
    obtain ⟨z, hz⟩ := exists_expSegment_tower_eq e
    refine ⟨z, isNonstandardElement_of_mem_expSegment_tower he
      (hz ▸ le_mem_expSegment le_rfl), ?_⟩
    have h₁ : fixUpTo (tower z) = fixUpTo e := congrArg stabAut hz
    rw [Corresponds, h₁]
    exact h
  refine exists_isCompatible_of_rel α (fun y z ↦ IsNonstandardElement y ∧ IsNonstandardElement z ∧
    Corresponds α (tower y) (tower z)) (fun y z h ↦ ⟨h.1, h.2.1⟩) (fun y hy ↦ ?_) (fun z hz ↦ ?_)
      (fun y z y' z' h h' ↦ ?_) fun g y z h ↦ ⟨?_, ?_, ?_⟩
  · obtain ⟨z, hz, h⟩ := key hM hN hα hy
    exact ⟨z, hy, hz, h⟩
  · obtain ⟨y, hy, h⟩ := key hN hM hα.symm hz
    exact ⟨y, hy, hz, h.symm hα.symm⟩
  · rw [← tower_mem_expSegment_iff, ← tower_mem_expSegment_iff]
    exact h.2.2.mem_expSegment_iff hα hM hN h'.2.2
  · exact P0032.aut_isNonstandardElement g.2 h.1
  · exact P0032.aut_isNonstandardElement (α g).2 h.2.1
  · have := h.2.2.map_aut g
    rwa [DefFun.aut₁ (f := tower) defFun_tower g.2,
      DefFun.aut₁ (f := tower) defFun_tower (α g).2] at this

end P0031
