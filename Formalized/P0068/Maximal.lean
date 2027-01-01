module

public import Formalized.P0109.General.OMinimal.Components
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Order.Minimal

/-!
# Maximal definable normal subgroups of definable groups in o-minimal structures

Let `M` be an o-minimal expansion of a dense linear order without endpoints, and let `G` be a
definable group such that no proper definable normal subgroup of `G` has a commutative quotient. Then
every proper definable normal subgroup `N` of `G` is contained in a maximal one
(`P0068.exists_maximal`).

For the proof let `K` be a proper definable normal subgroup of the largest dimension that contains
`N`. If `K` has finite index, then there is one of the least index, and it is maximal. Suppose that
the index of `K` is infinite. Let `B` be a proper definable normal subgroup that contains `K`. It
has the same dimension as `K`, so `B/K` is finite, and the centralizer of `B/K` in `G/K` has finite
index. The preimage of this centralizer in `G` has the same dimension as `G`, which is larger than
the dimension of `K`. So it is `G` itself, that is, `B/K` lies in the centre of `G/K`. Hence the
preimage of the centre of `G/K` is the largest proper definable normal subgroup that contains `K`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set
open scoped commutatorElement

universe u v w

namespace P0068

/-! ### Centralizers modulo a normal subgroup -/

section Groups

variable {G : Type*} [Group G]

/-- The elements of `G` that commute with all elements of `K` modulo the normal subgroup `N`. -/
def centralizerMod (N K : Subgroup G) [N.Normal] : Subgroup G :=
  (Subgroup.centralizer (K.map (QuotientGroup.mk' N) : Set (G ⧸ N))).comap (QuotientGroup.mk' N)

variable {N K : Subgroup G} [N.Normal]

theorem mem_centralizerMod {x : G} : x ∈ centralizerMod N K ↔ ∀ k ∈ K, ⁅x, k⁆ ∈ N := by
  simp only [centralizerMod, Subgroup.mem_comap, Subgroup.mem_centralizer_iff, SetLike.mem_coe,
    Subgroup.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun k _ => ?_
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.coe_mk', map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm, eq_comm]

instance [K.Normal] : (centralizerMod N K).Normal := by
  have : (K.map (QuotientGroup.mk' N)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N)
  exact Subgroup.Normal.comap inferInstance _

theorem le_centralizerMod [K.Normal] : N ≤ centralizerMod N K := fun x hx =>
  mem_centralizerMod.2 fun k _ => by
    rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc k]
    exact N.mul_mem hx ((inferInstance : N.Normal).conj_mem _ (N.inv_mem hx) k)

/-- If `N` has finite index in `K`, then the centralizer of `K` modulo `N` has finite index in `G`,
because `G` acts on the finite group `KN/N` by conjugation. -/
theorem index_centralizerMod_ne_zero [K.Normal] (h : N.relIndex K ≠ 0) :
    (centralizerMod N K).index ≠ 0 := by
  have : (K.map (QuotientGroup.mk' N)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N)
  have : Finite (K.map (QuotientGroup.mk' N)) := by
    refine Nat.finite_of_card_ne_zero ?_
    rwa [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  rw [centralizerMod, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)]
  have h₁ : (MulAut.conjNormal (H := K.map (QuotientGroup.mk' N))).ker ≤
      Subgroup.centralizer (K.map (QuotientGroup.mk' N) : Set (G ⧸ N)) := by
    intro x hx
    refine Subgroup.mem_centralizer_iff.2 fun y hy => ?_
    have h₂ : ((MulAut.conjNormal x ⟨y, hy⟩ : K.map (QuotientGroup.mk' N)) : G ⧸ N) = y := by
      rw [MonoidHom.mem_ker.1 hx]
      rfl
    rw [MulAut.conjNormal_apply] at h₂
    exact (mul_inv_eq_iff_eq_mul.1 h₂).symm
  exact (Subgroup.finiteIndex_of_le h₁).index_ne_zero

end Groups

/-! ### Definable normal subgroups -/

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M] [Nonempty M]
  {G : Type w} [Group G] [PlotSpace L M G] [IsSort L M G] [HasCoordinates L M G]
  [DefinableMul L M G]

variable (L M G) in
/-- The family of all definable normal subgroups of `G`. -/
def definableNormal : Set (Subgroup G) :=
  {N | N.Normal ∧ L.IsDefinableSetOver (univ : Set M) (N : Set G)}

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] [Nonempty M] [HasCoordinates L M G] in
/-- The product of two definable normal subgroups is definable. -/
theorem sup_mem_definableNormal {A B : Subgroup G} (hA : A ∈ definableNormal L M G)
    (hB : B ∈ definableNormal L M G) : A ⊔ B ∈ definableNormal L M G := by
  have := hA.1
  have := hB.1
  have h : L.DefinableOver (univ : Set M) fun x : G =>
      ∃ a, a ∈ (A : Set G) ∧ a⁻¹ * x ∈ (B : Set G) :=
    .exists_sort (.and (hA.2.comp .snd)
      (hB.2.comp (g := fun p : G × G => p.2⁻¹ * p.1) (by fun_prop)))
  refine ⟨inferInstance, (congrArg _ (funext fun x => propext ?_)).mpr h⟩
  rw [SetLike.mem_coe, Subgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, by simpa using hb⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, _, h, mul_inv_cancel_left a x⟩

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] [Nonempty M] [HasCoordinates L M G] in
/-- The centralizer of a definable normal subgroup modulo another one is definable. -/
theorem centralizerMod_mem_definableNormal {N K : Subgroup G} [N.Normal]
    (hN : N ∈ definableNormal L M G) (hK : K ∈ definableNormal L M G) :
    centralizerMod N K ∈ definableNormal L M G := by
  have := hK.1
  have h : L.DefinableOver (univ : Set M) fun x : G =>
      ∀ k, k ∈ (K : Set G) → x * k * x⁻¹ * k⁻¹ ∈ (N : Set G) :=
    .forall_sort (.imp (hK.2.comp .snd)
      (hN.2.comp (g := fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) (by fun_prop)))
  exact ⟨inferInstance, (congrArg _ (funext fun x => propext mem_centralizerMod)).mpr h⟩

/-- **Maximal definable normal subgroups.** Suppose that no proper definable normal subgroup of `G`
contains all commutators. Then every proper definable normal subgroup of `G` is contained in a
maximal one. -/
theorem exists_maximal
    (hcomm : ∀ N ∈ definableNormal L M G, (∀ x y : G, ⁅x, y⁆ ∈ N) → N = ⊤) {N : Subgroup G}
    (hN : N ∈ definableNormal L M G) (hne : N ≠ ⊤) :
    ∃ A, Maximal (fun N => N ∈ definableNormal L M G ∧ N ≠ ⊤) A ∧ N ≤ A := by
  obtain ⟨n, hdim⟩ := exists_dimension_eq L M G
  choose d hdn hd using fun H : Subgroup G => hdim H ⟨1, H.one_mem⟩
  have hmono {H K : Subgroup G} (h : H ≤ K) : d H ≤ d K := by
    have h' := dimension_mono (L := L) (M := M) (SetLike.coe_subset_coe.2 h)
    rw [hd, hd] at h'
    exact_mod_cast h'
  -- a proper definable normal subgroup of the largest dimension
  let S : Set (Subgroup G) := {K | (K ∈ definableNormal L M G ∧ K ≠ ⊤) ∧ N ≤ K}
  have hS : (d '' S).Nonempty := ⟨_, N, ⟨⟨hN, hne⟩, le_rfl⟩, rfl⟩
  have hS' : BddAbove (d '' S) := ⟨n, by rintro _ ⟨K, -, rfl⟩; exact hdn K⟩
  obtain ⟨K, ⟨⟨hK, hKne⟩, hNK⟩, hKd⟩ := Nat.sSup_mem hS hS'
  have hmax {B : Subgroup G} (hB : B ∈ definableNormal L M G) (hBne : B ≠ ⊤) (hKB : K ≤ B) :
      d B ≤ d K := hKd ▸ le_csSup hS' ⟨B, ⟨⟨hB, hBne⟩, hNK.trans hKB⟩, rfl⟩
  have := hK.1
  by_cases hfin : K.index = 0
  · -- the preimage of the centre of `G/K`
    refine ⟨centralizerMod K ⊤, ⟨⟨centralizerMod_mem_definableNormal hK ?_, fun h => hKne ?_⟩, ?_⟩,
      hNK.trans le_centralizerMod⟩
    · exact ⟨inferInstance, by simpa using isDefinableSetOver_univ⟩
    · exact hcomm K hK fun x y =>
        mem_centralizerMod.1 (show x ∈ centralizerMod K ⊤ by rw [h]; trivial) y trivial
    · rintro B ⟨hB, hBne⟩ hle
      have hKB : K ≤ B := le_centralizerMod.trans hle
      have := hB.1
      have hdB : d K = d B := le_antisymm (hmono hKB) (hmax hB hBne hKB)
      obtain ⟨_, hk⟩ := P0109.General.exists_relIndex_le hB.2
      have h₁ : K.relIndex B ≠ 0 := (hk K hK.2 hKB (by rw [hd, hd, hdB])).1
      have hC := centralizerMod_mem_definableNormal hK hB
      have h₂ := P0109.General.dimension_eq_of_index_ne_zero hC.2 (index_centralizerMod_ne_zero h₁)
      have h₃ : centralizerMod K B = ⊤ := by
        by_contra hCne
        have h₄ := hmax hC hCne le_centralizerMod
        obtain ⟨_, hk'⟩ := P0109.General.exists_index_le L M G
        refine (hk' K hK.2 (le_antisymm (dimension_mono (subset_univ _)) ?_)).1 hfin
        rw [← h₂, hd, hd]
        exact_mod_cast h₄
      intro b hb
      refine mem_centralizerMod.2 fun x _ => ?_
      have h₅ := mem_centralizerMod.1 (show x ∈ centralizerMod K B by rw [h₃]; trivial) b hb
      rw [← commutatorElement_inv]
      exact K.inv_mem h₅
  · -- a subgroup of the least index
    obtain ⟨B, ⟨⟨hB, hBne⟩, hKB⟩, hmin⟩ := (measure (Subgroup.index (G := G))).wf.has_min
      {B | (B ∈ definableNormal L M G ∧ B ≠ ⊤) ∧ K ≤ B} ⟨K, ⟨hK, hKne⟩, le_rfl⟩
    refine ⟨B, ⟨⟨hB, hBne⟩, fun C hC hBC => ?_⟩, hNK.trans hKB⟩
    have h₁ := Subgroup.relIndex_mul_index hBC
    have h₂ : B.index ≠ 0 := fun h => hfin (by rw [← Subgroup.relIndex_mul_index hKB, h, mul_zero])
    have h₃ : B.index ≤ C.index := not_lt.1 (hmin C ⟨hC, hKB.trans hBC⟩)
    have h₄ : B.relIndex C = 1 := by
      have h₅ : C.index ≠ 0 := fun h => h₂ (by rw [← h₁, h, mul_zero])
      have h₆ : B.relIndex C ≠ 0 := fun h => h₂ (by rw [← h₁, h, zero_mul])
      nlinarith [Nat.pos_of_ne_zero h₅, Nat.pos_of_ne_zero h₆]
    exact Subgroup.relIndex_eq_one.1 h₄

end P0068
