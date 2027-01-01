module

public import Formalized.P0057.Semigroup
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.Semigroup

/-!
# P0057: minimal flows and idempotents exist

Let `X` be a group that is definable over the elementary substructure `M` of `U`, and let `U` be
saturated over `M`. The space of the external types on `X` over `M` is compact and Hausdorff, and
the product is continuous in the first variable. So every subflow contains a minimal flow
(`P0057.IsSubflow.exists_isMinimalFlow`), and every minimal flow contains an idempotent
(`P0057.IsMinimalFlow.exists_isProduct_self`), by the lemma of Ellis and Numakura. This is not
needed for the main theorem. It shows that there are Ellis groups.
-/

@[expose] public section

universe u v w

open Cardinal Filter FirstOrder FirstOrder.Language Set Topology

namespace P0057

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {n : ℕ} {X : Set (Fin n → U)} [Group X]
  {M : L.ElementarySubstructure U} [hX : Fact (IsDefinableGroup L X (M : Set U))]

/-- The space of the external types is a Hausdorff space. -/
instance : T2Space (ExternalType X M) := by
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨A, hA, hAq⟩ := not_subset.1 fun h => hpq (ExternalType.eq_of_subset h)
  refine ⟨_, _, isOpen_setOf_mem A, isOpen_setOf_mem (points X M \ A), hA,
    (ExternalType.diff_mem_iff (p.isExternallyDefinable hA)).2 hAq, ?_⟩
  exact Set.disjoint_left.2 fun r hr hr' =>
    (ExternalType.diff_mem_iff (r.isExternallyDefinable hr)).1 hr' hr

/-- The space of the external types is compact. -/
instance : CompactSpace (ExternalType X M) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝓤 _ => ?_⟩
  -- the limit consists of the sets that belong to almost all types
  let r : ExternalType X M :=
    { sets := {A | IsExternallyDefinable X M A ∧ {p : ExternalType X M | A ∈ p.sets} ∈ 𝓤}
      isExternallyDefinable := fun h => h.1
      empty_notMem := fun h => by
        obtain ⟨p, hp⟩ := 𝓤.nonempty_of_mem h.2
        exact p.empty_notMem hp
      inter_mem := fun h h' => ⟨h.1.inter h'.1,
        mem_of_superset (inter_mem h.2 h'.2) fun p hp => p.inter_mem hp.1 hp.2⟩
      mem_of_superset := fun h hAB hB =>
        ⟨hB, mem_of_superset h.2 fun p hp => p.mem_of_superset hp hAB hB⟩
      mem_or_diff_mem := fun {A} hA => by
        refine (𝓤.mem_or_compl_mem {p : ExternalType X M | A ∈ p.sets}).imp (fun h => ⟨hA, h⟩)
          fun h => ⟨hA.sdiff, mem_of_superset h fun p hp => ?_⟩
        exact (ExternalType.diff_mem_iff hA).2 hp }
  refine ⟨r, mem_univ r, ?_⟩
  rw [TopologicalSpace.nhds_generateFrom]
  refine le_iInf₂ fun S hS => ?_
  obtain ⟨hr, A, rfl⟩ := hS
  exact le_principal_iff.2 hr.2

/-- The product is continuous in the first variable. -/
theorem continuous_product (hs : L.SaturatedOver (M : Set U)) (q : ExternalType X M) :
    Continuous fun p => product hs p q := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨A, rfl⟩
  by_cases hA : IsExternallyDefinable X M A
  · refine (congrArg IsOpen (Set.ext fun p => ?_)).mp (isOpen_setOf_mem (largeSet q A))
    exact ⟨fun h => ⟨hA, h⟩, fun h => h.2⟩
  · refine (congrArg IsOpen (Set.ext fun p => ?_)).mp isOpen_empty
    exact ⟨False.elim, fun h => hA h.1⟩

/-- The whole space is a subflow. -/
theorem isSubflow_univ : IsSubflow (univ : Set (ExternalType X M)) :=
  ⟨⟨pointType 1 one_mem_points, mem_univ _⟩, isClosed_univ, fun _ _ _ _ _ _ => mem_univ _⟩

/-- **Minimal flows exist.** Every subflow contains a minimal one. -/
theorem IsSubflow.exists_isMinimalFlow {F : Set (ExternalType X M)} (hF : IsSubflow F) :
    ∃ F' ⊆ F, IsMinimalFlow F' := by
  refine zorn_superset_nonempty {F | IsSubflow F} (fun c hc hchain hne => ?_) F hF
  have := hne.to_subtype
  refine ⟨⋂₀ c, ⟨?_, isClosed_sInter fun K hK => (hc hK).2.1, ?_⟩,
    fun K hK => sInter_subset_of_mem hK⟩
  · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (fun K hK K' hK' => (hchain.total hK hK').elim (fun h => ⟨K, hK, subset_rfl, h⟩)
        fun h => ⟨K', hK', h, subset_rfl⟩)
      (fun K hK => (hc hK).1) (fun K hK => (hc hK).2.1.isCompact) fun K hK => (hc hK).2.1
  · exact fun g hg p hp q hq K hK => (hc hK).2.2 g hg p (hp K hK) q hq

/-- **Every minimal flow contains an idempotent.** -/
theorem IsMinimalFlow.exists_isProduct_self (hs : L.SaturatedOver (M : Set U))
    {F : Set (ExternalType X M)} (hF : IsMinimalFlow F) : ∃ e ∈ F, IsProduct e e e := by
  let := semigroup (X := X) hs
  obtain ⟨e, he, hee⟩ := exists_idempotent_in_compact_subsemigroup (continuous_product hs) F hF.1.1
    hF.1.2.1.isCompact fun p _ q hq => hF.1.product_mem hs p hq
  refine ⟨e, he, ?_⟩
  have h := isProduct_product hs e e
  rwa [show product hs e e = e from hee] at h

end P0057
