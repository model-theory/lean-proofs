module

public import Formalized.P0021.Reduction
public import Formalized.P0021.Subsets.Extension
public import Formalized.P0021.Subsets.Field
public import Formalized.P0021.Subsets.LabelsExist
public import Formalized.P0021.Subsets.Transfer
public import Formalized.P0021.Subsets.Valuation
import Formalized.P0021.Subsets.PlaneFamilies

/-!
# The answer to the question of P0021

Let `K` be an algebraically closed field with a nontrivial valuation, of any characteristic, and let
`M` be a strongly minimal structure that is interpretable in the valued field `K` and that is not
locally modular. We prove that an infinite field is interpretable in `M`
(`P0021.exists_infinite_interpRing`). This is Zilber's trichotomy for the strongly minimal
structures that are interpretable in algebraically closed valued fields.

## The proof

* By `Formalized.P0021.Reduction` it is enough to prove this for a structure whose universe is a
  definable subset of a power of the valued field `K` or of the residue field.
* *Subsets of a power of a valued field* (`P0021.exists_interpRing_of_subset`). We may
  replace `K` and `M` by elementary extensions as in `P0021.BigPair` (`P0021.exists_bigPair`). In
  this situation there are labels in `M` for the elements of small balls in `K`
  (`P0021.BigPair.exists_labels`), and so the field `K` is interpretable in the extension of `M`
  (`P0021.Labels.nonempty_interpRing`). Therefore an infinite field is interpretable in `M`
  (`P0021.exists_interpRing_of_elementary`).
* *Subsets of a power of a field* (`P0021.exists_interpRing_of_subset_field`). An
  algebraically closed field without a valuation has an elementary extension with a nontrivial
  valuation (`P0021.exists_valuedField_extension`), so this case follows from the first one.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti

universe u u' v' w'

namespace P0021

variable {K : Type u} [Field K] [IsAlgClosed K] {L' : Language.{u', v'}} {M : Type w'}
  [L'.Structure M]

/-- **Subsets of a power of a valued field.** Let `K` be an algebraically closed field with a
nontrivial valuation, and let `M` be a strongly minimal structure that is not locally modular and
whose universe is a definable subset of a power of `K`, with relations that are definable in `K`.
Then a field in which all equations `x * x + x = a` have a solution is interpretable in `M`. This
field is infinite. -/
theorem exists_interpRing_of_subset (V : ValuationSubring K) (hV : V ≠ ⊤)
    (hM : L'.IsStronglyMinimal M) (hlm : ¬ Trichotomy.IsLocallyModular L' M)
    (J : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M)
    (hJ : letI := V.valStructure; InjOn J.proj J.carrier) :
    ∃ (F : Type w') (_ : Field F), (∀ a : F, ∃ x, x * x + x = a) ∧
      Nonempty (Trichotomy.InterpRing L' M F) := by
  let : ValuedField K := ⟨V, hV⟩
  obtain ⟨K₁, _, _, _, κ, M₁, _, ⟨j⟩, ⟨BP⟩⟩ := exists_bigPair hM hlm J hJ
  let := BP.plotSpace
  have := BP.isSort
  obtain ⟨G⟩ := BP.exists_labels
  obtain ⟨D⟩ := G.nonempty_interpRing BP.sm
    (fun A hA => BP.acl_ne_univ A (hA.mk_lt_aleph0.trans BP.aleph0_lt)) BP.defSet
  obtain ⟨F, _, hF, ⟨D'⟩⟩ := exists_interpRing_of_elementary j exists_mul_self_add_self D
  exact ⟨F, _, hF, nonempty_interpRing_of_definableRel D'⟩

/-- **Subsets of a power of a field.** Let `k` be an algebraically closed field, and let `M` be a
strongly minimal structure that is not locally modular and whose universe is a definable subset of a
power of `k`, with relations that are definable in the field `k`. Then a field in which all
equations `x * x + x = a` have a solution is interpretable in `M`. This field is infinite. -/
theorem exists_interpRing_of_subset_field (hM : L'.IsStronglyMinimal M)
    (hlm : ¬ Trichotomy.IsLocallyModular L' M)
    (J : letI := compatibleRingOfRing K; Trichotomy.InducedReduct Language.ring K L' M)
    (hJ : letI := compatibleRingOfRing K; InjOn J.proj J.carrier) :
    ∃ (F : Type w') (_ : Field F), (∀ a : F, ∃ x, x * x + x = a) ∧
      Nonempty (Trichotomy.InterpRing L' M F) := by
  obtain ⟨K₁, _, _, V, M₁, _, hV, ⟨j⟩, J₁, hJ₁⟩ := exists_valuedField_extension J hJ
  have hM₁ := j.elementarilyEquivalent.isStronglyMinimal_iff.1 (isStronglyMinimal_definableRel hM)
  obtain ⟨F₁, _, hF₁, ⟨D⟩⟩ := exists_interpRing_of_subset V hV hM₁
    (not_isLocallyModular_of_elementary hM j hlm) J₁ hJ₁
  obtain ⟨F, _, hF, ⟨D'⟩⟩ := exists_interpRing_of_elementary j hF₁ D
  exact ⟨F, _, hF, nonempty_interpRing_of_definableRel D'⟩

/-- **The answer to the question of P0021.** Let `K` be an algebraically closed field with a
nontrivial valuation, of any characteristic, and let `M` be a strongly minimal structure that is
interpretable in the valued field `K`. If `M` is not locally modular, then an infinite field is
interpretable in `M`. -/
theorem exists_infinite_interpRing (V : ValuationSubring K) (hV : V ≠ ⊤)
    (hM : L'.IsStronglyMinimal M)
    (I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M)
    (hlm : ¬ Trichotomy.IsLocallyModular L' M) :
    ∃ (F : Type w') (_ : Field F) (_ : Infinite F), Nonempty (Trichotomy.InterpRing L' M F) := by
  let : ValuedField K := ⟨V, hV⟩
  have : IsAlgClosed (IsLocalRing.ResidueField V) := inferInstanceAs (IsAlgClosed (k K))
  refine exists_infinite_interpRing_of_subsets V hV hM I hlm (fun J hJ => ?_) fun J hJ => ?_
  · obtain ⟨F, _, hF, D⟩ := exists_interpRing_of_subset V hV hM hlm J hJ
    exact ⟨F, _, infinite_of_exists_mul_self_add_self hF, D⟩
  · obtain ⟨F, _, hF, D⟩ := exists_interpRing_of_subset_field hM hlm J hJ
    exact ⟨F, _, infinite_of_exists_mul_self_add_self hF, D⟩

end P0021
