module

public import Formalized.Common.IndependenceProperty

/-!
# NIP can be checked in one model

For a formula `φ(x; y)` and a number `n`, one sentence says that there are tuples `b₁, …, bₙ` such
that every set of indices `i` is the set of all `i` for which `φ(a; bᵢ)` is true, for a suitable
tuple `a` (`FirstOrder.Language.Formula.independenceSentence`). So elementarily equivalent
structures agree on this property
(`FirstOrder.Language.ElementarilyEquivalent.hasIndependencePropertyAt_iff`), and the complete
theory of a structure `M` is NIP if for every formula `φ` there is a number `n` such that `M` does
not contain `n` such tuples (`FirstOrder.Language.Theory.isNIP_completeTheory`).
-/

@[expose] public section

universe u v u₁ u₂ w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} [Finite α] [Finite β]

open Classical in
/-- The sentence that says that there are `n` tuples `b₁, …, bₙ` such that for every set `I` of
indices some tuple `a` satisfies `φ(a; bᵢ)` for the indices `i ∈ I` and for no others. -/
noncomputable def Formula.independenceSentence (φ : L.Formula (α ⊕ β)) (n : ℕ) : L.Sentence :=
  Formula.iExs (Fin n × β) (Formula.iInf fun I : Set (Fin n) => Formula.iExs α
    (Formula.iInf fun i : Fin n =>
      let φ' : L.Formula ((Empty ⊕ Fin n × β) ⊕ α) :=
        φ.relabel (Sum.elim Sum.inr fun j => Sum.inl (Sum.inr (i, j)))
      if i ∈ I then φ' else φ'.not))

theorem Formula.realize_independenceSentence (φ : L.Formula (α ⊕ β)) (n : ℕ) (M : Type w)
    [L.Structure M] : M ⊨ φ.independenceSentence n ↔ φ.HasIndependencePropertyAt M n := by
  classical
  have key (b : Fin n × β → M) (a : α → M) (I : Set (Fin n)) (i : Fin n) :
      (let φ' : L.Formula ((Empty ⊕ Fin n × β) ⊕ α) :=
        φ.relabel (Sum.elim Sum.inr fun j => Sum.inl (Sum.inr (i, j)))
      if i ∈ I then φ' else φ'.not).Realize (Sum.elim (Sum.elim default b) a) ↔
        (φ.Realize (Sum.elim a fun j => b (i, j)) ↔ i ∈ I) := by
    have : (Sum.elim (Sum.elim (default : Empty → M) b) a ∘
        Sum.elim Sum.inr fun j => Sum.inl (Sum.inr (i, j))) = Sum.elim a fun j => b (i, j) := by
      ext (j | j) <;> rfl
    by_cases hi : i ∈ I <;> simp [hi, this]
  simp only [Sentence.Realize, independenceSentence, Formula.realize_iExs, Formula.realize_iInf,
    key]
  exact ⟨fun ⟨b, hb⟩ => ⟨fun i j => b (i, j), hb⟩, fun ⟨b, hb⟩ => ⟨fun p => b p.1 p.2, hb⟩⟩

/-- Elementarily equivalent structures satisfy the same instances of the independence property. -/
theorem ElementarilyEquivalent.hasIndependencePropertyAt_iff {M N : Type*} [L.Structure M]
    [L.Structure N] (h : M ≅[L] N) (φ : L.Formula (α ⊕ β)) (k : ℕ) :
    φ.HasIndependencePropertyAt M k ↔ φ.HasIndependencePropertyAt N k := by
  rw [← φ.realize_independenceSentence, ← φ.realize_independenceSentence]
  exact h.realize_sentence _

/-- The complete theory of a structure `M` is NIP if for every formula `φ(x; y)` in finitely many
variables there is a number `k` such that `M` does not contain tuples `b₁, …, bₖ` for which all sets
of indices are of the form `{i | φ(a; bᵢ)}`. -/
theorem Theory.isNIP_completeTheory {M : Type w} [L.Structure M]
    (h : ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ∃ k, ¬ φ.HasIndependencePropertyAt M k) :
    (L.completeTheory M).IsNIP := by
  intro m n φ hφ
  obtain ⟨k, hk⟩ := h m n φ
  obtain ⟨N, _, _, _, hN⟩ := hφ k
  have hmem : (φ.independenceSentence k).not ∈ L.completeTheory M := by
    rw [mem_completeTheory, Sentence.Realize, Formula.realize_not]
    exact fun h => hk ((φ.realize_independenceSentence k M).1 h)
  have := Theory.realize_sentence_of_mem (M := N) (L.completeTheory M) hmem
  rw [Sentence.Realize, Formula.realize_not] at this
  exact this ((φ.realize_independenceSentence k N).2 hN)

end FirstOrder.Language
