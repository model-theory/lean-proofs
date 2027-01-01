module

public import Formalized.Common.OMinimalTopologySort
public import Formalized.P0109.General.OMinimal.Torsion
import Mathlib.Tactic.Group

/-!
# Definable subgroups of finite index

Let `M` be an o-minimal expansion of a dense linear order without endpoints, and let `G` be a
definable group. We show that a definable subgroup of `G` with the same dimension as `G` has finite
index, and that the index of all these subgroups is bounded (`exists_index_le`). So there is a
smallest definable subgroup of finite index. This also holds for tame groups
(`IsTameSort.exists_smallest_finiteIndex`).

For the proof consider the right cosets of a definable subgroup `H` of finite index. Almost every
point of `G` is an interior point of its coset. For almost all pairs `(x, g)` the multiplication by
`g` is continuous at `x`. So there is a definable set `V ⊆ G` that does not depend on `H`, with a
complement of smaller dimension, such that every point of `V` is an interior point of its coset. Now
`V` is a finite union of definably connected sets, and each of them lies in one coset.

Consequences for a tame group:

* `IsTameSort.wellFoundedLT`: the definable subgroups satisfy the descending chain condition.
* `IsTameSort.exists_finset_centralizer_eq`: the centralizer of an arbitrary set is the centralizer
  of a finite subset.
* `IsTameSort.exists_maximal_torsionFree`: every nonempty family of definable subgroups without
  elements of finite order has a maximal member.
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language Set
open scoped Topology

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]

section Definable

variable [Nonempty M] {G : Type w} [Group G] [PlotSpace L M G] [IsSort L M G] [HasCoordinates L M G]
  [DefinableMul L M G]

/-- Left translates have the same dimension. -/
theorem dimension_smul {A : Set G} (hA : L.IsDefinableSetOver (univ : Set M) A) (g : G) :
    L.dimension M ((g * ·) '' A) = L.dimension M A :=
  dimension_image_of_injOn (by fun_prop) hA (mul_right_injective g).injOn

/-- Right translates have the same dimension. -/
theorem dimension_smul_right {A : Set G} (hA : L.IsDefinableSetOver (univ : Set M) A) (g : G) :
    L.dimension M ((· * g) '' A) = L.dimension M A :=
  dimension_image_of_injOn (by fun_prop) hA (mul_left_injective g).injOn

/-- The right coset of `y`, and its dimension. -/
theorem isDefinableSetOver_coset {H : Subgroup G}
    (hH : L.IsDefinableSetOver (univ : Set M) (H : Set G)) (y : G) :
    L.IsDefinableSetOver (univ : Set M) {z | z * y⁻¹ ∈ H} ∧
      L.dimension M {z | z * y⁻¹ ∈ H} = L.dimension M (H : Set G) := by
  refine ⟨hH.comp (g := fun z : G => z * y⁻¹) (by fun_prop), ?_⟩
  rw [← dimension_smul_right hH y]
  refine congrArg _ (Set.ext fun z => ⟨fun h => ⟨_, h, inv_mul_cancel_right z y⟩, ?_⟩)
  rintro ⟨h, hh, rfl⟩
  change h * y * y⁻¹ ∈ H
  rwa [mul_inv_cancel_right]

/-- Let `V` be a set such that every point of `V` is an interior point of its right coset, and that
meets every right coset. If `V` is covered by `k` definably connected sets, then there are at most
`k` cosets. -/
theorem card_quotient_le {H : Subgroup G} (hH : L.IsDefinableSetOver (univ : Set M) (H : Set G))
    {V : Set G} (hV : letI := coordTopology L M G; ∀ y ∈ V, {z | z * y⁻¹ ∈ H} ∈ 𝓝 y)
    (hV' : ∀ y, ∃ z ∈ V, z * y⁻¹ ∈ H) {T : Finset (Set G)}
    (hT : ∀ C ∈ T, L.IsDefinablyConnectedSet M C) (hVT : V = ⋃ C ∈ T, C) :
    Finite (G ⧸ H) ∧ Nat.card (G ⧸ H) ≤ T.card := by
  classical
  let := coordTopology L M G
  let φ (y : G) : G ⧸ H := (y⁻¹ : G)
  have hφ (y z : G) : φ z = φ y ↔ z * y⁻¹ ∈ H := by
    rw [QuotientGroup.eq, inv_inv]
  -- The function `φ` is constant on the connected sets.
  have hconst : ∀ C ∈ T, ∀ y ∈ C, ∀ z ∈ C, φ z = φ y := by
    intro C hC y hy z hz
    have hCV : C ⊆ V := hVT ▸ subset_biUnion_of_mem (u := fun C => C) hC
    refine (hφ y z).2 (hT C hC {z | z * y⁻¹ ∈ H} (isDefinableSetOver_coset hH y).1
      (fun x hx hx' => ?_) (fun x hx hx' => ?_) ⟨y, hy, by simp⟩ hz)
    · refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (hV x (hCV hx)) fun z hz => ?_)
      exact (hφ y z).1 (((hφ x z).2 hz).trans ((hφ y x).2 hx'))
    · refine mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (hV x (hCV hx)) fun z hz hz' => ?_)
      exact hx' ((hφ y x).1 (((hφ x z).2 hz).symm.trans ((hφ y z).2 hz')))
  -- So `φ` gives a surjection from the finite set `T`.
  let ψ (C : T) : G ⧸ H := if h : (C : Set G).Nonempty then φ h.some else φ 1
  have hψ : Function.Surjective ψ := by
    intro q
    obtain ⟨y, rfl⟩ : ∃ y, φ y = q := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨x⁻¹, by simp [φ]⟩
    obtain ⟨z, hz, hzy⟩ := hV' y
    rw [hVT] at hz
    obtain ⟨C, hC, hzC⟩ := mem_iUnion₂.1 hz
    refine ⟨⟨C, hC⟩, ?_⟩
    have h : (C : Set G).Nonempty := ⟨z, hzC⟩
    have h₁ : ψ ⟨C, hC⟩ = φ h.some := dite_eq_left h
    rw [h₁, ← (hφ y z).2 hzy]
    exact hconst C hC z hzC _ h.some_mem
  refine ⟨Finite.of_surjective ψ hψ, ?_⟩
  simpa using Nat.card_le_card_of_surjective ψ hψ

/-- **Definable subgroups of full dimension have finite index**, and the index of all these
subgroups is bounded. -/
theorem exists_index_le (L : Language.{u, v}) (M : Type w) [LinearOrder M] [DenselyOrdered M]
    [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M]
    [L.IsOMinimal M] [Nonempty M] (G : Type w) [Group G] [PlotSpace L M G] [IsSort L M G]
    [HasCoordinates L M G] [DefinableMul L M G] :
    ∃ k : ℕ, ∀ H : Subgroup G, L.IsDefinableSetOver (univ : Set M) (H : Set G) →
      L.dimension M (H : Set G) = L.dimension M (univ : Set G) → H.index ≠ 0 ∧ H.index ≤ k := by
  classical
  let := coordTopology L M G
  obtain ⟨V, hV, hVd, hVc⟩ := exists_large_continuousAt (L := L) (M := M) (Y := G) (Z := G)
    (W := G) (f := fun p => p.1 * p.2) (by fun_prop)
  obtain ⟨T, hT, hVT⟩ := exists_finite_connected_cover hV
  refine ⟨T.card, fun H hH hd => ?_⟩
  have hbot : ⊥ < L.dimension M (univ : Set G) := by
    rw [bot_lt_iff_ne_bot, Ne, dimension_eq_bot_iff]
    exact univ_nonempty.ne_empty
  -- The interior points of the cosets.
  let I : Set G := {y | y ∈ interior {z | z * y⁻¹ ∈ H}}
  have hI : L.IsDefinableSetOver (univ : Set M) I :=
    IsDefinableSetOver.setOf_mem_interior (Γ := fun y z => z * y⁻¹ ∈ H)
      (hH.comp (g := fun p : G × G => p.2 * p.1⁻¹) (by fun_prop))
  have hcoset {y z : G} (h : z * y⁻¹ ∈ H) : {x | x * z⁻¹ ∈ H} = {x | x * y⁻¹ ∈ H} := by
    ext x
    have h₁ : x * y⁻¹ = x * z⁻¹ * (z * y⁻¹) := by group
    rw [mem_ofPred_eq, mem_ofPred_eq, h₁, H.mul_mem_cancel_right h]
  have hI' (y : G) : ∃ z ∈ I, z * y⁻¹ ∈ H := by
    by_contra! h
    have h₁ : {z | z * y⁻¹ ∈ H} \ interior {z | z * y⁻¹ ∈ H} = {z | z * y⁻¹ ∈ H} := by
      refine sdiff_eq_left.2 (disjoint_left.2 fun z hz hz' => h z ?_ hz)
      change z ∈ interior {x | x * z⁻¹ ∈ H}
      rwa [hcoset hz]
    have h₂ := dimension_diff_interior_lt (isDefinableSetOver_coset hH y).1
    rw [h₁, (isDefinableSetOver_coset hH y).2, hd] at h₂
    exact lt_irrefl _ h₂
  -- The index is finite.
  obtain ⟨T', hT', hIT'⟩ := exists_finite_connected_cover hI
  obtain ⟨hfin, -⟩ := card_quotient_le hH (fun y hy => mem_interior_iff_mem_nhds.1 hy) hI' hT' hIT'
  -- So almost every point is an interior point of its coset.
  have hId : L.dimension M Iᶜ < L.dimension M (univ : Set G) := by
    have := Fintype.ofFinite (G ⧸ H)
    let s (q : G ⧸ H) : Set G := {z | z * q.out ∈ H} \ interior {z | z * q.out ∈ H}
    have hs (q : G ⧸ H) : {z | z * q.out ∈ H} = {z | z * (q.out⁻¹)⁻¹ ∈ H} := by rw [inv_inv]
    have hsD (q : G ⧸ H) : L.IsDefinableSetOver (univ : Set M) (s q) := by
      have h₁ := (isDefinableSetOver_coset hH q.out⁻¹).1
      have h₂ : L.IsDefinableSetOver (univ : Set M) {y | y ∈ interior {z | z * q.out ∈ H}} := by
        refine (IsDefinableSetOver.setOf_mem_interior (L := L) (M := M) (Y := G)
          (Γ := fun _ z => z * q.out ∈ H) ?_)
        exact hH.comp (g := fun p : G × G => p.2 * q.out) (by fun_prop)
      rw [← hs] at h₁
      exact h₁.and h₂.not
    have h₁ := (dimension_biUnion_lt hsD hbot Finset.univ fun q _ => by
      have h₂ := dimension_diff_interior_lt (isDefinableSetOver_coset hH q.out⁻¹).1
      rwa [← hs] at h₂).2
    refine lt_of_le_of_lt (dimension_mono fun y hy => ?_) h₁
    have h₂ : y * ((y⁻¹ : G) : G ⧸ H).out ∈ H := by
      have h₃ := QuotientGroup.eq.1 (((y⁻¹ : G) : G ⧸ H).out_eq').symm
      rwa [inv_inv] at h₃
    refine mem_iUnion₂.2 ⟨((y⁻¹ : G) : G ⧸ H), Finset.mem_univ _, h₂, fun h => hy ?_⟩
    change y ∈ interior {z | z * y⁻¹ ∈ H}
    rw [hs] at h
    have h₄ : y * ((((y⁻¹ : G) : G ⧸ H).out)⁻¹)⁻¹ ∈ H := by rwa [inv_inv]
    rwa [hcoset h₄]
  -- Every point of `V` is an interior point of its coset.
  have hV₁ : ∀ y ∈ V, {z | z * y⁻¹ ∈ H} ∈ 𝓝 y := by
    intro y hy
    obtain ⟨P, hP, hPd, hPc⟩ := hVc y hy
    -- Choose `g` such that the multiplication by `g` is continuous at `y` and `y * g` is an
    -- interior point of its coset.
    obtain ⟨g, hgP, hgI⟩ : ∃ g, g ∉ P ∧ y * g ∈ I := by
      by_contra! h
      have h₁ : (univ : Set G) ⊆ P ∪ (y⁻¹ * ·) '' Iᶜ := fun g _ => by
        by_cases hg : g ∈ P
        · exact .inl hg
        · exact .inr ⟨y * g, h g hg, inv_mul_cancel_left y g⟩
      have h₂ := (dimension_mono (L := L) (M := M) h₁)
      rw [dimension_union hP, dimension_smul (A := Iᶜ) hI.not] at h₂
      exact (max_lt hPd hId).not_ge h₂
    have h₁ : {z | z * (y * g)⁻¹ ∈ H} ∈ 𝓝 (y * g) := mem_interior_iff_mem_nhds.1 hgI
    refine Filter.mem_of_superset ((hPc g hgP).preimage_mem_nhds h₁) fun z hz => ?_
    have h₃ : z * g * (y * g)⁻¹ ∈ H := hz
    have h₄ : z * g * (y * g)⁻¹ = z * y⁻¹ := by group
    rwa [h₄] at h₃
  have hV₂ (y : G) : ∃ z ∈ V, z * y⁻¹ ∈ H := by
    by_contra! h
    have h₁ : {z | z * y⁻¹ ∈ H} ⊆ Vᶜ := fun z hz hzV => h z hzV hz
    have h₂ := dimension_mono (L := L) (M := M) h₁
    rw [(isDefinableSetOver_coset hH y).2, hd] at h₂
    exact hVd.not_ge h₂
  have h₁ : H.index = Nat.card (G ⧸ H) := Subgroup.index_eq_card H
  exact ⟨by rw [h₁]; exact Nat.card_pos.ne', h₁ ▸ (card_quotient_le hH hV₁ hV₂ hT hVT).2⟩

/-- A definable subgroup of finite index has the same dimension as the group. -/
theorem dimension_eq_of_index_ne_zero {H : Subgroup G}
    (hH : L.IsDefinableSetOver (univ : Set M) (H : Set G)) (h : H.index ≠ 0) :
    L.dimension M (H : Set G) = L.dimension M (univ : Set G) := by
  have := Subgroup.index_ne_zero_iff_finite.1 h
  have := Fintype.ofFinite (G ⧸ H)
  refine (dimension_mono (subset_univ _)).antisymm (le_of_not_gt fun hlt => ?_)
  have hbot : ⊥ < L.dimension M (univ : Set G) := bot_le.trans_lt hlt
  have h₁ := (dimension_biUnion_lt (s := fun q : G ⧸ H => (q.out * ·) '' (H : Set G))
    (fun q => (euler_smul hH q.out).1) hbot Finset.univ fun q _ => by
      rwa [dimension_smul hH]).2
  refine h₁.not_ge (dimension_mono fun x _ => mem_iUnion₂.2 ⟨(x : G ⧸ H), Finset.mem_univ _, ?_⟩)
  have h₂ : ((x : G ⧸ H).out)⁻¹ * x ∈ H := QuotientGroup.eq.1 (x : G ⧸ H).out_eq'
  exact ⟨_, h₂, mul_inv_cancel_left _ _⟩

/-- If two definable subgroups `H ≤ K` have the same dimension, then `H` has finite index in `K`,
and the index is bounded by a number that depends only on `K`. -/
theorem exists_relIndex_le {K : Subgroup G}
    (hK : L.IsDefinableSetOver (univ : Set M) (K : Set G)) :
    ∃ k : ℕ, ∀ H : Subgroup G, L.IsDefinableSetOver (univ : Set M) (H : Set G) → H ≤ K →
      L.dimension M (H : Set G) = L.dimension M (K : Set G) →
        H.relIndex K ≠ 0 ∧ H.relIndex K ≤ k := by
  let := subgroupPlots L M K
  have := isSort_subgroupPlots hK
  have := hasCoordinates_subgroupPlots (L := L) (M := M) (H := K)
  have := definableMul_subgroupPlots (L := L) (M := M) (H := K)
  have hval := definableOver_subtype_val (L := L) (M := M) (H := K)
  obtain ⟨k, hk⟩ := exists_index_le L M K
  refine ⟨k, fun H hH hHK hd => hk (H.subgroupOf K) (hH.comp hval) ?_⟩
  have h₁ : (Subtype.val : K → G) '' (H.subgroupOf K : Set K) = H := by
    ext x
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun hx => ⟨⟨x, hHK hx⟩, hx, rfl⟩⟩
  have h₂ : (Subtype.val : K → G) '' univ = K := by rw [image_univ, Subtype.range_coe]
  rw [← dimension_image_of_injOn hval (A := (H.subgroupOf K : Set K)) (hH.comp hval)
    Subtype.val_injective.injOn, h₁, hd, ← dimension_image_of_injOn hval (A := (univ : Set K))
      isDefinableSetOver_univ Subtype.val_injective.injOn, h₂]

variable (L M G) in
/-- The definable subgroups of a definable group satisfy the descending chain condition. -/
theorem wellFoundedLT_definable :
    WellFoundedLT {H : Subgroup G // L.IsDefinableSetOver (univ : Set M) (H : Set G)} := by
  -- We use the pair of the dimension of `H` and the largest index of a definable subgroup of `H` of
  -- the same dimension.
  obtain ⟨_, hdim⟩ := exists_dimension_eq L M G
  choose d _ hd using fun H : {H : Subgroup G // L.IsDefinableSetOver (univ : Set M) (H : Set G)} =>
    hdim H.1 ⟨1, H.1.one_mem⟩
  let s (K : {H : Subgroup G // L.IsDefinableSetOver (univ : Set M) (H : Set G)}) : Set ℕ :=
    {n | ∃ H : Subgroup G, L.IsDefinableSetOver (univ : Set M) (H : Set G) ∧ H ≤ K.1 ∧
      L.dimension M (H : Set G) = L.dimension M (K.1 : Set G) ∧ H.relIndex K.1 = n}
  have hs (K) : (s K).Nonempty := ⟨_, K.1, K.2, le_rfl, rfl, rfl⟩
  have hs' (K) : BddAbove (s K) := by
    obtain ⟨k, hk⟩ := exists_relIndex_le K.2
    refine ⟨k, ?_⟩
    rintro _ ⟨H, hH, hHK, h, rfl⟩
    exact (hk H hH hHK h).2
  have hmono : StrictMono fun K => toLex (d K, sSup (s K)) := by
    intro K' K hK
    have hle : K'.1 ≤ K.1 := hK.le
    have hdle : d K' ≤ d K := by
      have h := dimension_mono (L := L) (M := M) (SetLike.coe_subset_coe.2 hle)
      rw [hd, hd] at h
      exact_mod_cast h
    refine Prod.Lex.lt_iff.2 (hdle.lt_or_eq.imp_right fun hdeq => ⟨hdeq, ?_⟩)
    have hdeq' : L.dimension M (K'.1 : Set G) = L.dimension M (K.1 : Set G) := by
      rw [hd, hd]
      exact congrArg _ hdeq
    obtain ⟨H, hH, hHK, h, hν⟩ := Nat.sSup_mem (hs K') (hs' K')
    obtain ⟨_, hk⟩ := exists_relIndex_le K.2
    obtain ⟨_, hk'⟩ := exists_relIndex_le K'.2
    have h₁ : K'.1.relIndex K.1 ≠ 0 := (hk K'.1 K'.2 hle hdeq').1
    have h₂ : K'.1.relIndex K.1 ≠ 1 := fun h => hK.not_ge (Subgroup.relIndex_eq_one.1 h)
    have h₃ : H.relIndex K'.1 ≠ 0 := (hk' H hH hHK h).1
    have h₄ : H.relIndex K.1 ≤ sSup (s K) :=
      le_csSup (hs' K) ⟨H, hH, hHK.trans hle, h.trans hdeq', rfl⟩
    rw [← Subgroup.relIndex_mul_relIndex H K'.1 K.1 hHK hle] at h₄
    change sSup (s K') < sSup (s K)
    rw [← hν]
    refine lt_of_lt_of_le ?_ h₄
    have h₅ : 2 ≤ K'.1.relIndex K.1 := by omega
    nlinarith [Nat.pos_of_ne_zero h₃]
  exact hmono.wellFoundedLT

end Definable

/-! ### Tame groups -/

section Tame

variable {Q : Type w} [Group Q] [PlotSpace L M Q] [IsSort L M Q] [DefinableMul L M Q]

namespace IsTameSort

/-- A tame group has a smallest definable subgroup of finite index. -/
theorem exists_smallest_finiteIndex (hQ : IsTameSort L M Q) :
    ∃ H₀ : Subgroup Q, L.IsDefinableSetOver (univ : Set M) (H₀ : Set Q) ∧ H₀.index ≠ 0 ∧
      ∀ H : Subgroup Q, L.IsDefinableSetOver (univ : Set M) (H : Set Q) → H.index ≠ 0 →
        H₀ ≤ H := by
  cases isEmpty_or_nonempty M with
  | inl hM =>
    have := subsingleton_of_isEmpty (L := L) (M := M) Q
    exact ⟨⊤, .const_prop True, by simp, fun H _ _ => (Subsingleton.elim _ _).le⟩
  | inr hM =>
    obtain ⟨G, _, _, f, _, _, _, hf, hfD, -⟩ := hQ
    obtain ⟨k, hk⟩ := exists_index_le L M G
    -- A definable subgroup of finite index with the largest index.
    let s : Set ℕ := {n | ∃ H : Subgroup Q, L.IsDefinableSetOver (univ : Set M) (H : Set Q) ∧
      H.index ≠ 0 ∧ H.index = n}
    have hs : s.Nonempty := ⟨1, ⊤, .const_prop True, by simp, Subgroup.index_top⟩
    have hs' : BddAbove s := by
      refine ⟨k, ?_⟩
      rintro _ ⟨H, hH, h, rfl⟩
      rw [← Subgroup.index_comap_of_surjective H hf] at h ⊢
      have hH' : L.IsDefinableSetOver (univ : Set M) (H.comap f : Set G) := hH.comp hfD
      exact (hk _ hH' (dimension_eq_of_index_ne_zero hH' h)).2
    obtain ⟨H₀, hH₀, h₀, h⟩ := Nat.sSup_mem hs hs'
    refine ⟨H₀, hH₀, h₀, fun H hH h' => ?_⟩
    have h₁ : (H₀ ⊓ H).index ≠ 0 := Subgroup.index_inf_ne_zero h₀ h'
    have hD : L.IsDefinableSetOver (univ : Set M) ((H₀ ⊓ H : Subgroup Q) : Set Q) := hH₀.and hH
    have h₂ : (H₀ ⊓ H).index ≤ H₀.index := h ▸ le_csSup hs' ⟨_, hD, h₁, rfl⟩
    have h₃ : (H₀ ⊓ H).relIndex H₀ * H₀.index = (H₀ ⊓ H).index :=
      Subgroup.relIndex_mul_index inf_le_left
    have h₄ : (H₀ ⊓ H).relIndex H₀ = 1 := by
      have h₅ : (H₀ ⊓ H).relIndex H₀ ≠ 0 := fun h => h₁ (by rw [← h₃, h, zero_mul])
      have h₆ := Nat.pos_of_ne_zero h₀
      by_contra hne
      have h₇ : 2 ≤ (H₀ ⊓ H).relIndex H₀ := by omega
      nlinarith
    exact (Subgroup.relIndex_eq_one.1 h₄).trans inf_le_right

/-- The definable subgroups of a tame group satisfy the descending chain condition. -/
theorem wellFoundedLT (hQ : IsTameSort L M Q) :
    WellFoundedLT {H : Subgroup Q // L.IsDefinableSetOver (univ : Set M) (H : Set Q)} := by
  cases isEmpty_or_nonempty M with
  | inl hM =>
    have := subsingleton_of_isEmpty (L := L) (M := M) Q
    exact inferInstance
  | inr hM =>
    obtain ⟨G, _, _, f, _, _, _, hf, hfD, -⟩ := hQ
    have := wellFoundedLT_definable L M G
    have h : StrictMono fun H : {H : Subgroup Q // L.IsDefinableSetOver (univ : Set M)
        (H : Set Q)} => (⟨H.1.comap f, H.2.comp hfD⟩ : {H : Subgroup G //
          L.IsDefinableSetOver (univ : Set M) (H : Set G)}) :=
      fun H H' h => (Subgroup.comap_lt_comap_of_surjective hf).2 h
    exact h.wellFoundedLT

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] in
/-- The centralizer of a finite set is definable. -/
theorem _root_.P0109.General.isDefinableSetOver_centralizer (F : Finset Q) :
    L.IsDefinableSetOver (univ : Set M) (Subgroup.centralizer (F : Set Q) : Set Q) := by
  have h : L.DefinableOver (univ : Set M) fun x : Q => ∀ a : F, (a : Q) * x = x * a :=
    .forall_finite fun a => by fun_prop
  refine (congrArg (L.DefinableOver (univ : Set M)) (funext fun x => propext ?_)).mp h
  exact ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a a.2⟩

/-- In a tame group the centralizer of a set `A` is the centralizer of a finite subset of `A`. -/
theorem exists_finset_centralizer_eq (hQ : IsTameSort L M Q) (A : Set Q) :
    ∃ F : Finset Q, (F : Set Q) ⊆ A ∧
      Subgroup.centralizer (F : Set Q) = Subgroup.centralizer A := by
  classical
  have := hQ.wellFoundedLT
  -- Among the centralizers of the finite subsets of `A` there is a smallest one.
  obtain ⟨_, ⟨⟨F, hF⟩, rfl⟩, hmin⟩ := WellFounded.has_min
    (wellFounded_lt (α := {H : Subgroup Q // L.IsDefinableSetOver (univ : Set M) (H : Set Q)}))
    (range fun F : {F : Finset Q // (F : Set Q) ⊆ A} => ⟨_, isDefinableSetOver_centralizer F.1⟩)
    ⟨_, ⟨∅, by simp⟩, rfl⟩
  refine ⟨F, hF, le_antisymm (fun x hx a ha => ?_) (Subgroup.centralizer_le hF)⟩
  have hF' : ((insert a F : Finset Q) : Set Q) ⊆ A := by
    rw [Finset.coe_insert]
    exact insert_subset ha hF
  have h₁ : Subgroup.centralizer ((insert a F : Finset Q) : Set Q) ≤
      Subgroup.centralizer (F : Set Q) :=
    Subgroup.centralizer_le (Finset.coe_subset.2 (Finset.subset_insert _ _))
  have h₂ := eq_of_le_of_not_lt h₁ fun h => hmin _ ⟨⟨insert a F, hF'⟩, rfl⟩ h
  rw [← h₂] at hx
  exact hx a (Finset.mem_insert_self a F)

/-- A family of definable subgroups without elements of finite order has a maximal element. -/
theorem exists_maximal_torsionFree (hQ : IsTameSort L M Q) {F : Set (Subgroup Q)}
    (hF : F.Nonempty) (h : ∀ N ∈ F, L.IsDefinableSetOver (univ : Set M) (N : Set Q) ∧
      ∀ x ∈ N, IsOfFinOrder x → x = 1) : ∃ N ∈ F, ∀ N' ∈ F, N ≤ N' → N' = N := by
  cases isEmpty_or_nonempty M with
  | inl hM =>
    have := subsingleton_of_isEmpty (L := L) (M := M) Q
    obtain ⟨N, hN⟩ := hF
    exact ⟨N, hN, fun N' _ _ => Subsingleton.elim _ _⟩
  | inr hM =>
    have hQ' := hQ
    obtain ⟨G, _, _, f, _, _, _, hf, hfD, -⟩ := hQ
    -- Take a member of the family whose preimage in the definable group has maximal dimension.
    obtain ⟨n, hdim⟩ := exists_dimension_eq L M G
    choose d hdn hd using fun N : Subgroup Q => hdim (N.comap f : Set G) ⟨1, one_mem _⟩
    have hfin : (d '' F).Finite := (finite_Iic n).subset (image_subset_iff.2 fun N _ => hdn N)
    obtain ⟨_, ⟨N, hN, rfl⟩, hmax⟩ := hfin.exists_maximal (hF.image d)
    refine ⟨N, hN, fun N' hN' hle => ?_⟩
    have h₁ : L.dimension M (N.comap f : Set G) = L.dimension M (N'.comap f : Set G) := by
      have h₂ : L.dimension M (N.comap f : Set G) ≤ L.dimension M (N'.comap f : Set G) :=
        dimension_mono (Subgroup.comap_mono hle)
      refine h₂.antisymm ?_
      rw [hd, hd] at h₂ ⊢
      exact_mod_cast hmax (mem_image_of_mem d hN') (by exact_mod_cast h₂)
    have hD : L.IsDefinableSetOver (univ : Set M) (N.comap f : Set G) := (h N hN).1.comp hfD
    obtain ⟨_, hk⟩ := exists_relIndex_le (K := N'.comap f) ((h N' hN').1.comp hfD)
    have h₂ := (hk _ hD (Subgroup.comap_mono hle) h₁).1
    rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective hf] at h₂
    exact (hQ'.eq_of_relIndex_ne_zero (h N hN).1 (h N' hN').1 hle (h N' hN').2 h₂).symm

end IsTameSort

end Tame

end P0109.General
