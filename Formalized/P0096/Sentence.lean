module

public import Formalized.P0096.Statement
public import Mathlib.ModelTheory.Satisfiability
import Mathlib.Data.Set.Finite.Lattice

/-!
# P0096: the `n`-independence property is a property of the theory

The existence of an array of side `N` that witnesses the `n`-independence property of a formula is
expressed by a sentence. So the complete theory of a structure `M` is `n`-dependent, if for every
formula there is an `N` such that `M` does not contain such an array of side `N`.

## Main statements

* `FirstOrder.Language.Formula.realize_nIndependenceSentence`
* `FirstOrder.Language.Theory.isNDependent_completeTheory`
-/

@[expose] public section

universe u v u₁ u₂ w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} [Finite α] [Finite β] {n : ℕ}

open Classical in
/-- The sentence that says that there are tuples `a l i` for `l < n` and `i < N` such that for every
set `R` of `n`-tuples of indices some tuple `c` satisfies `φ(c; a 0 (i 0), …)` for the tuples `i` in
`R` and for no others. -/
noncomputable def Formula.nIndependenceSentence (φ : L.Formula (α ⊕ (Fin n × β))) (N : ℕ) :
    L.Sentence :=
  Formula.iExs ((Fin n × Fin N) × β) (Formula.iInf fun R : Set (Fin n → Fin N) ↦ Formula.iExs α
    (Formula.iInf fun i : Fin n → Fin N ↦
      let φ' : L.Formula ((Empty ⊕ (Fin n × Fin N) × β) ⊕ α) :=
        φ.relabel (Sum.elim Sum.inr fun p ↦ Sum.inl (Sum.inr ((p.1, i p.1), p.2)))
      if i ∈ R then φ' else φ'.not))

theorem Formula.realize_nIndependenceSentence (φ : L.Formula (α ⊕ (Fin n × β))) (N : ℕ)
    (M : Type w) [L.Structure M] : M ⊨ φ.nIndependenceSentence N ↔ φ.HasIPAt M N := by
  classical
  have key (b : (Fin n × Fin N) × β → M) (c : α → M) (R : Set (Fin n → Fin N))
      (i : Fin n → Fin N) :
      (let φ' : L.Formula ((Empty ⊕ (Fin n × Fin N) × β) ⊕ α) :=
        φ.relabel (Sum.elim Sum.inr fun p ↦ Sum.inl (Sum.inr ((p.1, i p.1), p.2)))
      if i ∈ R then φ' else φ'.not).Realize (Sum.elim (Sum.elim default b) c) ↔
        (φ.Realize (Sum.elim c fun p ↦ b ((p.1, i p.1), p.2)) ↔ i ∈ R) := by
    have h1 : (Sum.elim (Sum.elim (default : Empty → M) b) c ∘
        Sum.elim Sum.inr fun p : Fin n × β ↦ Sum.inl (Sum.inr ((p.1, i p.1), p.2))) =
        Sum.elim c fun p ↦ b ((p.1, i p.1), p.2) := by
      ext (j | j) <;> rfl
    by_cases hi : i ∈ R <;> simp [hi, h1]
  simp only [Sentence.Realize, nIndependenceSentence, Formula.realize_iExs, Formula.realize_iInf,
    key]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨fun l i j ↦ b ((l, i), j), hb⟩,
    fun ⟨b, hb⟩ ↦ ⟨fun p ↦ b p.1.1 p.1.2 p.2, hb⟩⟩

/-- The complete theory of a structure `M` is `n`-dependent, if for every formula in finitely many
variables there is a number `N` such that `M` does not contain an array of side `N`. -/
theorem Theory.isNDependent_completeTheory {M : Type w} [L.Structure M]
    (h : ∀ (p q : ℕ) (φ : L.Formula (Fin p ⊕ (Fin n × Fin q))), ∃ N, ¬ φ.HasIPAt M N) :
    (L.completeTheory M).IsNDependent n := by
  intro p q φ hφ
  obtain ⟨N, hN⟩ := h p q φ
  obtain ⟨M', _, _, _, hM'⟩ := hφ N
  have hmem : (φ.nIndependenceSentence N).not ∈ L.completeTheory M := by
    rw [mem_completeTheory, Sentence.Realize, Formula.realize_not]
    exact fun h ↦ hN ((φ.realize_nIndependenceSentence N M).1 h)
  have h1 := Theory.realize_sentence_of_mem (M := M') (L.completeTheory M) hmem
  rw [Sentence.Realize, Formula.realize_not] at h1
  exact h1 ((φ.realize_nIndependenceSentence N M').2 hM')

end FirstOrder.Language
