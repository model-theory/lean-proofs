module

public import Formalized.Common.Trichotomy.Defs
public import Formalized.P0021.Embedding
import Formalized.P0021.ResidueField

/-!
# From the embedding to the answer

The question of P0021 is whether every strongly minimal structure `M` that is interpreted in an
algebraically closed valued field `K` and is not locally modular interprets an infinite field. By
Theorem 1.2 (i) of the paper there is a definable embedding of the universe of `M` in a power of `K`
or of the residue field `k` (`P0021.exists_embedding`). So one of the following is true
(`P0021.exists_inducedReduct`).

1. The structure `M` has an interpretation in the valued field `K` whose universe is a definable
   subset of a power of `K`.
2. It has an interpretation in the pure field `k` whose universe is a definable subset of a power of
   `k`. Here the valuation plays no role any more, because all subsets of powers of `k` that are
   definable in `K` are definable in the field `k` (`P0021.definable_ring_of_defSet`).

So the answer to the question follows if an infinite field is interpretable in `M` in both cases
(`P0021.exists_infinite_interpRing_of_subsets`). For the two cases the paper quotes Theorem 11.5 and
Corollary 11.6 of B. Castle, A. Hasson and J. Ye, *Zilber's trichotomy in Hausdorff geometric
structures* (arXiv:2405.02209v2). What is needed of them is proved in
`Formalized.P0021.Subsets.Answer`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti

universe u u' v' w'

namespace P0021

section Interpretation

variable {L : Language} {F : Type u} [L.Structure F] {L' : Language.{u', v'}} {M : Type w'}
  [L'.Structure M]

/-- An injective map from `M` to a power of `F` gives an interpretation of `M` in `F`, if the images
of all relations that are definable in `M` are definable in `F`. -/
noncomputable def inducedReductOfInjective [Nonempty M] {n : ℕ} (e : M → Fin n → F)
    (he : Function.Injective e) (h : ∀ (k : ℕ) (S : Set (Fin k → M)),
      (univ : Set M).Definable L' S → (univ : Set F).Definable L {z : Fin k × Fin n → F |
        ∃ w ∈ S, ∀ i j, e (w i) j = z (i, j)}) : Trichotomy.InducedReduct L F L' M where
  n := n
  carrier := range e
  proj := Function.invFun e
  surjOn m _ := ⟨e m, mem_range_self m, Function.leftInverse_invFun he m⟩
  definable k S hS := by
    refine (congrArg _ (Set.ext fun z => ?_)).mp (h k S hS)
    constructor
    · rintro ⟨w, hw, hz⟩
      have h₁ (i) : (fun j => z (i, j)) = e (w i) := funext fun j => (hz i j).symm
      refine ⟨fun i => ⟨w i, (h₁ i).symm⟩, ?_⟩
      simpa only [h₁, Function.leftInverse_invFun he _] using hw
    · rintro ⟨h₁, h₂⟩
      refine ⟨_, h₂, fun i j => ?_⟩
      exact congrFun (Function.invFun_eq (h₁ i)) j

theorem injOn_inducedReductOfInjective [Nonempty M] {n : ℕ} (e : M → Fin n → F)
    (he : Function.Injective e) (h) :
    InjOn (inducedReductOfInjective (L := L) (L' := L') e he h).proj
      (inducedReductOfInjective (L := L) (L' := L') e he h).carrier := by
  rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ h'
  have h₁ : Function.invFun e (e m) = Function.invFun e (e m') := h'
  rw [Function.leftInverse_invFun he, Function.leftInverse_invFun he] at h₁
  rw [h₁]

end Interpretation

variable {K : Type u} [Field K] [IsAlgClosed K] (V : ValuationSubring K) {L' : Language.{u', v'}}
  {M : Type w'} [L'.Structure M]

/-- Let `K` be an algebraically closed field with a nontrivial valuation, and let `M` be a strongly
minimal structure that is interpreted in `K` and is not locally modular. Then `M` has an
interpretation in the valued field `K` whose universe is a definable subset of a power of `K`, or it
has an interpretation in the residue field `k` whose universe is a definable subset of a power of
`k`. In the second case all relations of `M` are definable in the field `k`. -/
theorem exists_inducedReduct (hV : V ≠ ⊤) (hM : L'.IsStronglyMinimal M)
    (I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M)
    (hlm : ¬ Trichotomy.IsLocallyModular L' M) :
    (letI := V.valStructure
      ∃ J : Trichotomy.InducedReduct valLang K L' M, InjOn J.proj J.carrier) ∨
    (letI := compatibleRingOfRing (IsLocalRing.ResidueField V)
      ∃ J : Trichotomy.InducedReduct Language.ring (IsLocalRing.ResidueField V) L' M,
        InjOn J.proj J.carrier) := by
  let : ValuedField K := ⟨V, hV⟩
  have : Infinite M := hM.1
  let := interpPlotSpace I
  have := interp_isSort I
  obtain ⟨n, ⟨e, he, hedef⟩ | ⟨e, he, hedef⟩⟩ := exists_definable_embedding hM I hlm
  · refine .inl ⟨inducedReductOfInjective e he fun l S hS => ?_,
      injOn_inducedReductOfInjective e he _⟩
    have hS' := defSet_of_definable I (isDefinableSetOver_iff_definable.2 hS)
    refine definableOver_iff_definable.1 (.exists_sort (.and (by fun_prop (disch := assumption))
      (.forall_finite fun i => .forall_finite fun j => .eq ?_ (by fun_prop))))
    fun_prop
  · let := compatibleRingOfRing (IsLocalRing.ResidueField V)
    refine .inr ⟨inducedReductOfInjective e he fun l S hS => ?_,
      injOn_inducedReductOfInjective e he _⟩
    have hS' := defSet_of_definable I (isDefinableSetOver_iff_definable.2 hS)
    have h : Def[K] fun z : Fin l × Fin n → k K => ∃ w, w ∈ S ∧ ∀ i j, e (w i) j = z (i, j) := by
      refine .exists_sort (.and (by fun_prop (disch := assumption)) (.forall_finite fun i =>
        .forall_finite fun j => .eq_sort ?_ (by fun_prop)))
      fun_prop
    exact definable_ring_of_defSet h

/-- **The connection with the answer to the question.** Let `M` be a strongly minimal structure that
is interpreted in the valued field `K` and is not locally modular. Suppose that an infinite field is
interpretable in `M` if `M` has an interpretation in the valued field `K` whose universe is a
definable subset of a power of `K` (hypothesis `h₁`), and also if `M` has an interpretation in the
pure field `k` whose universe is a definable subset of a power of `k` (hypothesis `h₂`). Then an
infinite field is interpretable in `M`.

The hypotheses are special cases of Theorem 11.5 and of Corollary 11.6 of Castle, Hasson and Ye.
They speak only of the given structure `M`, and they do not say that the infinite field is
isomorphic to `K` or to `k`. They are always satisfied, by `P0021.exists_interpRing_of_subset` and
`P0021.exists_interpRing_of_subset_field`, and so `P0021.exists_infinite_interpRing` gives the
answer without them. -/
theorem exists_infinite_interpRing_of_subsets (hV : V ≠ ⊤) (hM : L'.IsStronglyMinimal M)
    (I : letI := V.valStructure; Trichotomy.InducedReduct valLang K L' M)
    (hlm : ¬ Trichotomy.IsLocallyModular L' M)
    (h₁ : letI := V.valStructure
      ∀ J : Trichotomy.InducedReduct valLang K L' M, InjOn J.proj J.carrier →
        ∃ (F : Type w') (_ : Field F) (_ : Infinite F), Nonempty (Trichotomy.InterpRing L' M F))
    (h₂ : letI := compatibleRingOfRing (IsLocalRing.ResidueField V)
      ∀ J : Trichotomy.InducedReduct Language.ring (IsLocalRing.ResidueField V) L' M,
        InjOn J.proj J.carrier →
          ∃ (F : Type w') (_ : Field F) (_ : Infinite F), Nonempty (Trichotomy.InterpRing L' M F)) :
    ∃ (F : Type w') (_ : Field F) (_ : Infinite F), Nonempty (Trichotomy.InterpRing L' M F) := by
  obtain ⟨J, hJ⟩ | ⟨J, hJ⟩ := exists_inducedReduct V hV hM I hlm
  · exact h₁ J hJ
  · exact h₂ J hJ

end P0021
