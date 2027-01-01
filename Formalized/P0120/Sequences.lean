module

public import Formalized.Common.Supersimple
public import Formalized.Common.Indiscernible
public import Mathlib.ModelTheory.Satisfiability
import Formalized.Common.NSOP1.Transfer
import Formalized.P0120.FiniteRank
import Mathlib.Data.Fintype.Pigeonhole
import PaperLib.ModelTheory.TypeSpace.RyllNardzewski

/-!
# Infinitely many types of indiscernible sequences

Let `T` be a countably categorical simple theory that is not supersimple of finite SU-rank. Then
some element `b` of a model of `T` is the first term of infinitely many indiscernible sequences of
elements that have pairwise different types (`P0120.exists_isIndiscernibleSeq_not_sameType`).

For theories that are not supersimple, and with a finite tuple `b`, this is Theorem 6.3 of J.
Baldwin, J. Freitag and S. Mutchnik, *Simple homogeneous structures and indiscernible sequence
invariants*, arXiv:2405.08211. For supersimple theories without a finite bound for the rank it is
their footnote 15.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- **The theorem of Ryll-Nardzewski**, in the direction that is needed here. Let `T` be a complete
countably categorical theory in a countable language, with an infinite model. Then the theory of
every model of `T` has only finitely many types of `k`-tuples. -/
theorem finite_completeType_of_categorical (hL : L.card ≤ ℵ₀) {T : L.Theory} (hT : T.IsComplete)
    (hinf : ∃ M : Theory.ModelType.{u, v, max u v} T, Infinite M)
    (hcat : (ℵ₀ : Cardinal.{max u v}).Categorical T) {M : Type w} [L.Structure M] [Nonempty M]
    [M ⊨ T] (k : ℕ) : Finite ((L.completeTheory M).CompleteType (Fin k)) := by
  have hcount : Countable L.Symbols := Cardinal.mk_le_aleph0_iff.1 hL
  have : Countable (Σ l, L.Functions l) := (Sum.inl_injective (β := Σ l, L.Relations l)).countable
  have : Countable (Σ l, L.Relations l) := (Sum.inr_injective (α := Σ l, L.Functions l)).countable
  obtain ⟨N, hN⟩ := Theory.exists_model_card_eq hinf (ℵ₀ : Cardinal.{max u v}) le_rfl
    (by simpa using hL)
  have hNi : Infinite N := Cardinal.infinite_iff.2 hN.ge
  have hNω : PaperLib.ModelTheory.IsOmegaCategorical L N := by
    refine ⟨Cardinal.mk_le_aleph0_iff.1 hN.le, hNi, fun K _ _ _ hK => ?_⟩
    have hKN : K ⊨ L.completeTheory N := hK
    have : Infinite K := PaperLib.ModelTheory.infinite_of_models_completeTheory (L := L) (M := N)
    have hKT : K ⊨ T := Theory.Model.mono hKN
      (Theory.model_iff_subset_completeTheory.1 (inferInstance : N ⊨ T))
    exact hcat (.of T K) N (le_antisymm (Cardinal.mk_le_aleph0_iff.2 ‹Countable K›)
      (Cardinal.aleph0_le_mk K)) hN
  have hMN : L.completeTheory M = L.completeTheory N := Set.ext fun φ =>
    (hT.realize_sentence_iff φ M).trans (hT.realize_sentence_iff φ N).symm
  rw [hMN]
  exact PaperLib.ModelTheory.finite_completeType_of_isOmegaCategorical hNω k

end FirstOrder.Language

namespace P0120

open FirstOrder FirstOrder.Language

variable {L : Language.{u, v}}

/-- **Infinitely many types of indiscernible sequences.** Let `T` be a complete countably
categorical theory in a countable language, with an infinite model. If `T` is simple, but not
supersimple of finite SU-rank, then there are an element `b` of a model `M` of `T` and indiscernible
sequences `I 0, I 1, I 2, …` of elements of `M` that all begin with `b` and that have pairwise
different types. -/
theorem exists_isIndiscernibleSeq_not_sameType (hL : L.card ≤ ℵ₀) {T : L.Theory} (hT : T.IsComplete)
    (hinf : ∃ M : Theory.ModelType.{u, v, max u v} T, Infinite M)
    (hcat : (ℵ₀ : Cardinal.{max u v}).Categorical T) (hs : T.IsSimple)
    (h : ¬ (T.IsSupersimple ∧ T.HasFiniteSURank)) :
    ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T) (b : M)
      (I : ℕ → ℕ → M), (∀ i, L.IsIndiscernibleSeq ∅ fun j (_ : Fin 1) => I i j) ∧
        (∀ i, I i 0 = b) ∧ ∀ i j, i ≠ j → ¬ L.SameType (I i) (I j) := by
  -- a monster model
  obtain ⟨M, -⟩ := id hinf
  obtain ⟨𝕄, _, f, κ, _, _, _, _⟩ :=
    exists_elementaryEmbedding_bigMonster.{u, v, max u v, 0} (L := L) M ∅ (Fin 0)
  have : Nonempty 𝕄 := .map f inferInstance
  have : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  have := hs.isSimpleIn (𝕄 := 𝕄)
  have hω (k : ℕ) := finite_completeType_of_categorical hL hT hinf hcat (M := 𝕄) k
  -- its indiscernible sequences have infinitely many types
  have h𝕄 : ((L.completeTheory 𝕄).indiscernibleTypes (Fin 1) 𝕄).Infinite := fun h𝕄 => by
    obtain ⟨k, hk⟩ := exists_forall_not_suRankGE hT hω h𝕄
    have h' : T.HasFiniteSURank := fun M _ _ _ m a C => ⟨m * k + 1, hk M m a C⟩
    exact h ⟨hs.isSupersimple h', h'⟩
  -- for infinitely many of these types the first terms have the same type
  have := h𝕄.to_subtype
  have := hω 1
  choose a ha hap using fun p : (L.completeTheory 𝕄).indiscernibleTypes (Fin 1) 𝕄 => p.2
  obtain ⟨d, hd⟩ := Finite.exists_infinite_fiber fun p => (L.completeTheory 𝕄).typeOf (a p 0)
  obtain ⟨p₀, hp₀⟩ := hd.nonempty
  have hσ (p : (fun p => (L.completeTheory 𝕄).typeOf (a p 0)) ⁻¹' {d}) :
      ∃ σ : 𝕄 ≃[L] 𝕄, σ ∘ a p 0 = a p₀ 0 := by
    have h₁ := Theory.typeOf_eq_typeOf_iff_sameType.1 (p.2.trans hp₀.symm)
    obtain ⟨σ, -, hσ⟩ := (conjOver_iff_sameTypeOver (C := ∅)).2 (sameTypeOver_empty_iff.2 h₁)
    exact ⟨σ, hσ⟩
  choose σ hσ using hσ
  -- we move the sequences, so that they begin with the same element
  let ν := Infinite.natEmbedding ((fun p => (L.completeTheory 𝕄).typeOf (a p 0)) ⁻¹' {d})
  have hk (i j : ℕ) (k : Fin 1) : a (ν i) j 0 = a (ν i) j k := by rw [Subsingleton.elim k 0]
  refine ⟨𝕄, inferInstance, inferInstance, inferInstance, a p₀ 0 0,
    fun i j => σ (ν i) (a (ν i) j 0), fun i => ?_, fun i => congrFun (hσ (ν i)) 0,
    fun i j hij h' => hij (ν.injective (Subtype.ext (Subtype.ext ?_)))⟩
  · have h₁ := (ha (ν i)).image (σ (ν i))
    rw [image_empty] at h₁
    rwa [show (fun j (_ : Fin 1) => σ (ν i) (a (ν i) j 0)) = fun j => σ (ν i) ∘ a (ν i) j from
      funext₂ fun j k => congrArg _ (hk i j k)]
  · have h₁ := h'.comp (Prod.fst : ℕ × Fin 1 → ℕ)
    rw [← hap (ν i), ← hap (ν j), Theory.typeOf_eq_typeOf_iff_sameType]
    refine ((σ (ν i)).sameType _).trans (SameType.trans ?_ ((σ (ν j)).sameType _).symm)
    have h₂ (i : ℕ) : (fun j => σ (ν i) (a (ν i) j 0)) ∘ (Prod.fst : ℕ × Fin 1 → ℕ) =
        σ (ν i) ∘ fun x : ℕ × Fin 1 => a (ν i) x.1 x.2 :=
      funext fun x => congrArg _ (hk i x.1 x.2)
    rwa [h₂, h₂] at h₁

end P0120
