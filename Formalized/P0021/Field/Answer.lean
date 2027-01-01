module

public import Formalized.P0021.Field.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Formalized.P0021.Field.Graphs
import Formalized.P0021.Field.Induced
import Formalized.P0021.Field.SortIsomorphism

/-!
# Which field is interpreted

Let `M` be a strongly minimal structure that is interpretable in an algebraically closed valued
field `K` and that is not locally modular. By `P0021.exists_infinite_interpRing` an infinite field
is interpretable in `M`. Here we prove the stronger Theorem 1.2 (ii) of the paper on P0021
(`P0021.exists_field_isomorphism`): the field is isomorphic to `K` or to the residue field `k` by an
isomorphism that is definable in the valued field, according to whether `M` has a definable
embedding in a power of `K` or in a power of `k`, and `M` induces no other structure on it than that
of a field. The notions are defined in `Formalized.P0021.Field.Defs`.

The paper quotes this from B. Castle, A. Hasson and J. Ye, *Zilber's trichotomy in Hausdorff
geometric structures* (arXiv:2405.02209v2), Theorem 11.5 and Corollary 11.6. The proof here is a
direct one. By Theorem 1.2 (i) (`P0021.exists_definable_embedding`) we may assume that the elements
of `M` are represented by points of `K ^ n` or of `k ^ n`.

* *The isomorphism* (`Transfer`, `PureField`, `PointIsomorphism`, `SortIsomorphism`). In a
  saturated elementary extension the field `K` itself is interpretable in `M`, by a map that is
  definable in `K` (`P0021.Labels.exists_interpRing`). This is transferred to the given `K` and `M`.
  If the elements of `M` are points of `k ^ n`, we apply this to an elementary extension of the
  field `k` that has a valuation, and show that the isomorphism is definable without the valuation.
* *The induced structure* (`MinimalSort`, `Zeros`, `PlaneCurves`, `Families`, `Purity`,
  `Dimension`). The interpreted copy of `K` is a strongly minimal sort of `M`. We prove in general
  that a strongly minimal structure on a field `F` has no other definable sets than the field, if
  the definable subsets of `F ^ 2` with finite fibres lie on curves. For this we show that an
  irreducible plane curve over `F` contains no infinite definable set with an infinite complement,
  by counting the zeros of polynomials on it.
* *The two cases exclude each other* (`Graphs`). An infinite set has no definable embedding in a
  power of `K` and in a power of `k` at the same time.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti

universe u u' v' w'

namespace P0021

variable {K : Type u} [Field K] [IsAlgClosed K] (V : ValuationSubring K) {L' : Language.{u', v'}}
  {M : Type w'} [L'.Structure M]

/-- **Theorem 1.2 (ii) of the paper.** Let `K` be an algebraically closed field with a nontrivial
valuation, with the valuation ring `V` and the residue field `k`. Let `M` be a strongly minimal
structure that is interpreted in the valued field `K` and is not locally modular. Then there is an
infinite field `F` that is interpretable in `M` and has the following properties.

* If the universe of `M` has a definable embedding in a power of `K`, then there is an isomorphism
  from `F` onto `K` that is definable in the valued field `K`.
* If the universe of `M` has a definable embedding in a power of `k`, then there is an isomorphism
  from `F` onto `k` that is definable in the valued field `K`.
* Every subset of a power of `F` that is definable in `M` is definable in the field `F`. -/
theorem exists_field_isomorphism (hV : V ≠ ⊤) (hM : L'.IsStronglyMinimal M)
    (I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M)
    (hlm : ¬ Trichotomy.IsLocallyModular L' M) :
    ∃ (F : Type w') (_ : Field F) (_ : Infinite F) (D : Trichotomy.InterpRing L' M F),
      (EmbedsInField V I → ∃ e : F ≃+* K, IsDefinableToField V I D e) ∧
      (EmbedsInResidueField V I →
        ∃ e : F ≃+* IsLocalRing.ResidueField V, IsDefinableToResidueField V I D e) ∧
      ∀ (m : ℕ) (S : Set (Fin m → F)), D.IsDefinable S →
        letI := compatibleRingOfRing F; (univ : Set F).Definable Language.ring S := by
  let _ : ValuedField K := ⟨V, hV⟩
  have _ : Infinite M := hM.1
  let := interpPlotSpace I
  have := interp_isSort I
  have _ : IsInduced K L' M := ⟨fun hS => defSet_of_definable I hS⟩
  obtain ⟨n, emb, D, hemb, hdef, hD⟩ | ⟨n, emb, D, hemb, hdef, hD⟩ :=
    exists_interpRing_of_sort (K := K) hM hlm
  · -- the universe has an embedding in a power of `K`
    obtain ⟨F, _, ⟨e⟩⟩ := exists_ringEquiv_of_interpRing D
    have _ : Infinite K := IsAlgClosed.instInfinite
    refine ⟨F, _, .of_injective e.symm e.symm.injective, mapRing D e.symm, fun _ => ⟨e, ?_⟩,
      fun h => ?_, fun m S hS => ?_⟩
    · refine isDefinableToField_of_def hV (hD.congr fun p => and_congr_right fun _ => ?_)
      exact iff_of_eq (congrArg (· = p.2) (e.apply_symm_apply _).symm)
    · obtain ⟨m, emb', h₁, h₂⟩ := h.exists_def hV
      exact absurd (finite_of_embeds hemb hdef h₁ h₂) (not_finite_iff_infinite.2 hM.1)
    · let := compatibleRingOfRing F
      let := compatibleRingOfRing K
      have h₁ := definable_ring_preimage e (definable_ring_of_isDefinable hM hemb hdef D hD
        (S := {t : Fin m → K | (fun i => e.symm (t i)) ∈ S}) hS)
      exact (congrArg _ (Set.ext fun x => by simp)).mp h₁
  · -- the universe has an embedding in a power of the residue field
    obtain ⟨F, _, ⟨e⟩⟩ := exists_ringEquiv_of_interpRing D
    have _ : Infinite (k K) := IsAlgClosed.instInfinite
    refine ⟨F, _, .of_injective e.symm e.symm.injective, mapRing D e.symm, fun h => ?_,
      fun _ => ⟨e, ?_⟩, fun m S hS => ?_⟩
    · obtain ⟨m, emb', h₁, h₂⟩ := h.exists_def hV
      exact absurd (finite_of_embeds h₁ h₂ hemb hdef) (not_finite_iff_infinite.2 hM.1)
    · refine isDefinableToResidueField_of_def hV (hD.congr fun p => and_congr_right fun _ => ?_)
      exact iff_of_eq (congrArg (· = p.2) (e.apply_symm_apply _).symm)
    · let := compatibleRingOfRing F
      let := compatibleRingOfRing (k K)
      have h₁ := definable_ring_preimage e (definable_ring_of_isDefinable_k D hD
        (S := {t : Fin m → k K | (fun i => e.symm (t i)) ∈ S}) hS)
      exact (congrArg _ (Set.ext fun x => by simp)).mp h₁

end P0021
