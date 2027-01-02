module

public import Formalized.Vendor.PaperLib.ModelTheory.Stability
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Satisfiability

/-!
# Stability of the complete theory of a structure

The existence of a half-graph of length `k` for a formula `φ(x; y)` is expressed by a sentence. So
the complete theory of a structure `M` is stable if and only if for every formula the lengths of the
half-graphs in `M` are bounded.

## Main definitions

* `FirstOrder.Language.Formula.halfGraphSentence φ k`: the sentence.

## Main statements

* `FirstOrder.Language.Formula.realize_halfGraphSentence`
* `FirstOrder.Language.Theory.isStable_completeTheory_iff`
-/

@[expose] public section

universe u v w u₁ u₂

namespace FirstOrder.Language

variable {L : Language.{u, v}}

section Sentence

variable {α : Type u₁} {β : Type u₂} [Finite α] [Finite β]

open Classical in
/-- The sentence that says that there are tuples `a 0, …, a (k - 1)` and `b 0, …, b (k - 1)` such
that `φ(a i; b j)` is true if and only if `i < j`. -/
noncomputable def Formula.halfGraphSentence (φ : L.Formula (α ⊕ β)) (k : ℕ) : L.Sentence :=
  Formula.iExs (Fin k × (α ⊕ β)) (Formula.iInf fun p : Fin k × Fin k ↦
    let φ' : L.Formula (Empty ⊕ Fin k × (α ⊕ β)) :=
      φ.relabel (Sum.elim (fun t ↦ Sum.inr (p.1, Sum.inl t)) fun t ↦ Sum.inr (p.2, Sum.inr t))
    if p.1 < p.2 then φ' else φ'.not)

theorem Formula.realize_halfGraphSentence (φ : L.Formula (α ⊕ β)) (k : ℕ) (M : Type w)
    [L.Structure M] : M ⊨ φ.halfGraphSentence k ↔ φ.HasOrderPropertyAt M k := by
  classical
  have key (c : Fin k × (α ⊕ β) → M) (p : Fin k × Fin k) :
      (let φ' : L.Formula (Empty ⊕ Fin k × (α ⊕ β)) :=
        φ.relabel (Sum.elim (fun t ↦ Sum.inr (p.1, Sum.inl t)) fun t ↦ Sum.inr (p.2, Sum.inr t))
      if p.1 < p.2 then φ' else φ'.not).Realize (Sum.elim default c) ↔
        (φ.Realize (Sum.elim (fun t ↦ c (p.1, Sum.inl t)) fun t ↦ c (p.2, Sum.inr t)) ↔
          p.1 < p.2) := by
    have h1 : ((Sum.elim (default : Empty → M) c) ∘
        Sum.elim (fun t ↦ Sum.inr (p.1, Sum.inl t)) fun t ↦ Sum.inr (p.2, Sum.inr t)) =
        Sum.elim (fun t ↦ c (p.1, Sum.inl t)) fun t ↦ c (p.2, Sum.inr t) := by
      ext (t | t) <;> rfl
    by_cases hp : p.1 < p.2 <;> simp [hp, h1]
  simp only [Sentence.Realize, halfGraphSentence, Formula.realize_iExs, Formula.realize_iInf, key]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨fun i t ↦ c (i, Sum.inl t), fun j t ↦ c (j, Sum.inr t),
      fun i j ↦ hc (i, j)⟩,
    fun ⟨a, b, hab⟩ ↦ ⟨fun x ↦ Sum.elim (a x.1) (b x.1) x.2, fun p ↦ hab p.1 p.2⟩⟩

end Sentence

/-- The complete theory of a structure `M` is stable if and only if for every formula in finitely
many variables there is a number `k` such that `M` does not contain a half-graph of length `k`. -/
theorem Theory.isStable_completeTheory_iff {M : Type w} [L.Structure M] [Nonempty M] :
    (L.completeTheory M).IsStable ↔
      ∀ (p q : ℕ) (φ : L.Formula (Fin p ⊕ Fin q)), ∃ k, ¬ φ.HasOrderPropertyAt M k := by
  constructor
  · intro h p q φ
    by_contra hcon
    push Not at hcon
    obtain ⟨N⟩ := Theory.Model.isSatisfiable (T := L.completeTheory M) M
    refine h p q φ (hasOrderProperty_iff_forall_nat.2 fun k ↦ ⟨N, inferInstance, inferInstance,
      inferInstance, (φ.realize_halfGraphSentence k N).1 ?_⟩)
    exact Theory.realize_sentence_of_mem (M := N) (L.completeTheory M)
      ((mem_completeTheory (M := M)).2 ((φ.realize_halfGraphSentence k M).2 (hcon k)))
  · intro h p q φ hφ
    obtain ⟨k, hk⟩ := h p q φ
    obtain ⟨M', _, _, _, hM'⟩ := hasOrderProperty_iff_forall_nat.1 hφ k
    have hmem : (φ.halfGraphSentence k).not ∈ L.completeTheory M := by
      rw [mem_completeTheory, Sentence.Realize, Formula.realize_not]
      exact fun h ↦ hk ((φ.realize_halfGraphSentence k M).1 h)
    have h1 := Theory.realize_sentence_of_mem (M := M') (L.completeTheory M) hmem
    rw [Sentence.Realize, Formula.realize_not] at h1
    exact h1 ((φ.realize_halfGraphSentence k M').2 hM')

end FirstOrder.Language
