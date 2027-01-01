module

public import Formalized.P0021.Interpretation
import Formalized.P0021.EmbedField
import Formalized.P0021.EmbedResidue
import Formalized.P0021.QuotientSorts

/-!
# The universe embeds into a power of the field or of the residue field

Let `M` be a strongly minimal structure that is interpreted in an algebraically closed valued field
`K` and is not locally modular. We show that there is a definable embedding of `M` into a power of
`K` or of the residue field `k` (`P0021.exists_definable_embedding`). Here *definable* means that
the embedding is a definable map from the sort `M` of `K`. The theorem in ordinary terms is
`P0021.exists_embedding` in `Formalized.P0021.Main`.

There are two cases.

* An infinite definable subset of `M` is covered by the residue field (`P0021.Cov`). Then `M` is
  covered by the residue field (`P0021.cov_univ`), and `P0021.exists_embedding_k` applies.
* Otherwise no infinite definable subset of `M` is covered by the residue field. No infinite
  definable subset corresponds to a subset of a power of `K/O` or of the value group, because `M` is
  not locally modular (`P0021.not_corr_of_infinite`). So `P0021.exists_embedding_K` applies.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u u' v' w'

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {L' : Language.{u', v'}}
  {M : Type w'} [L'.Structure M]

/-- **Theorem 1.2 (i) of the paper**, for the sort `M` of `K`. -/
theorem exists_definable_embedding [Nonempty M] (hM : L'.IsStronglyMinimal M)
    (I : Trichotomy.InducedReduct valLang K L' M) (hlm : ¬ Trichotomy.IsLocallyModular L' M) :
    letI := interpPlotSpace I
    ∃ n : ℕ, (∃ e : M → Fin n → K, Function.Injective e ∧ Def[K] e) ∨
      ∃ e : M → Fin n → k K, Function.Injective e ∧ Def[K] e := by
  let := interpPlotSpace I
  have := interp_isSort I
  obtain ⟨E⟩ := exists_planeFamily hM hlm
  have hE := defSet_pairs_of_definable I E.definable
  by_cases h : ∃ A : Set M, DefSet[K] A ∧ Cov K A ∧ A.Infinite
  · -- the universe of `M` is covered by the residue field
    obtain ⟨A, hA, hcov, hinf⟩ := h
    obtain ⟨n, e, he⟩ := exists_embedding_k (cov_univ E hE hA hinf hcov)
    exact ⟨n, .inr ⟨e, he⟩⟩
  · -- no infinite definable subset of `M` is related to `k`, to `K/O` or to the value group
    have hkinds : NoKinds K M :=
      { finite_of_cov := fun A hA hcov => not_infinite.1 fun hinf => h ⟨A, hA, hcov, hinf⟩
        finite_of_corr_D := fun A hA hcorr =>
          not_infinite.1 fun hinf => not_corr_of_infinite E hE hA hinf hcorr
        finite_of_corr_Γ := fun A hA hcorr =>
          not_infinite.1 fun hinf => not_corr_of_infinite E hE hA hinf hcorr }
    obtain ⟨n, e, he⟩ := exists_embedding_K hkinds
    exact ⟨n, .inl ⟨e, he⟩⟩

end P0021
