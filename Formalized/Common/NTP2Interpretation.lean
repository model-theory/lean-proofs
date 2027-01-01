module

public import Formalized.Common.FiniteArrays
public import Formalized.Common.Interpretation
import Formalized.Common.UniversalClass

/-!
# NTP₂ passes to interpreted structures

We show that a structure that is interpreted in a model of an NTP₂ theory has an NTP₂ theory. The
statement is proved for a uniform family of interpretations: if the structures `N i` are interpreted
in models `M i` of an NTP₂ theory by formulas that do not depend on `i`, then the common theory of
all structures `N i` is NTP₂.

* `FirstOrder.Language.Theory.IsNTP2.of_uniformInterpretation`: **NTP₂ passes to interpreted
  structures**, uniformly in a family.
* `FirstOrder.Language.Theory.IsNTP2.completeTheory_of_interpretation`: the case of one structure.

The proof uses finite arrays for the tree property of the second kind; see
`Formalized.Common.FiniteArrays`.
-/

@[expose] public section

universe u v u' v' w w' u₁

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁}

namespace Theory

variable {T : L.Theory}

/-- Let the theory `S` contain every sentence that is true in all structures `N i`. If a formula is
satisfied by some tuple in a model of `S`, then it is satisfied by some tuple in one of the
structures `N i`. -/
theorem exists_realize_of_forall_mem {S : L.Theory} {I : Type*} {N : I → Type w'}
    [∀ i, L.Structure (N i)] [∀ i, Nonempty (N i)]
    (hS : ∀ σ : L.Sentence, (∀ i, N i ⊨ σ) → σ ∈ S) {A : Type w} [L.Structure A] [Nonempty A]
    [A ⊨ S] {χ : L.Formula α} {x : α → A} (h : χ.Realize x) :
    ∃ i, ∃ y : α → N i, χ.Realize y := by
  by_contra! hN
  have := realize_sentence_of_mem (M := A) S (hS χ.not.allClosure fun i =>
    Formula.realize_allClosure.2 fun y => Formula.realize_not.2 (hN i y))
  exact Formula.realize_not.1 (Formula.realize_allClosure.1 this x) h

/-- **NTP₂ passes to interpreted structures.** Let the structures `N i` be interpreted in models
`M i` of an NTP₂ theory `T`, by formulas that do not depend on `i`, with finitely many parameters.
Let the theory `S` contain every sentence that is true in all structures `N i`. Then `S` is
NTP₂. -/
theorem IsNTP2.of_uniformInterpretation (hT : T.IsNTP2) {L' : Language.{u', v'}} {I : Type*}
    {M : I → Type w} [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)] [∀ i, M i ⊨ T] {π κ : Type*}
    [Finite π] [Finite κ] {c : ∀ i, π → M i} {N : I → Type w'} [∀ i, L'.Structure (N i)]
    (D : UniformInterpretation L L' c N κ) {S : L'.Theory}
    (hS : ∀ σ : L'.Sentence, (∀ i, N i ⊨ σ) → σ ∈ S) : S.IsNTP2 := by
  rintro p q ψ ⟨A, _, _, _, hA⟩
  have (i : I) : Nonempty (N i) := ⟨D.proj i fun _ => Classical.arbitrary _⟩
  -- the formula `ψ` in terms of representing tuples, with the parameters as additional variables
  obtain ⟨θ, hθ⟩ := D.exists_formula ψ
  obtain ⟨δ, hδ⟩ := D.definable_domain
  let ψ' : L.Formula ((Fin p × κ) ⊕ ((Fin q × κ) ⊕ π)) :=
    (Formula.iInf fun j : Fin p => δ.relabel (Sum.map (Prod.mk j) Sum.inr)) ⊓
      θ.relabel (Sum.elim (fun x => Sum.elim (fun j => Sum.inl (j, x.2))
        (fun j => Sum.inr (Sum.inl (j, x.2))) x.1) (Sum.inr ∘ Sum.inr))
  have hψ' (i : I) (x : Fin p → κ → M i) (y : Fin q → κ → M i) (hy : ∀ j, y j ∈ D.domain i) :
      ψ'.Realize (Sum.elim (fun z => x z.1 z.2) (Sum.elim (fun z => y z.1 z.2) (c i))) ↔
        (∀ j, x j ∈ D.domain i) ∧
          ψ.Realize (Sum.elim (fun j => D.proj i (x j)) fun j => D.proj i (y j)) := by
    have e₁ (j : Fin p) : (Sum.elim (fun z : Fin p × κ => x z.1 z.2)
        (Sum.elim (fun z : Fin q × κ => y z.1 z.2) (c i))) ∘ Sum.map (Prod.mk j) Sum.inr =
          Sum.elim (x j) (c i) := by
      funext z
      rcases z with z | z <;> rfl
    have e₂ : (Sum.elim (fun z : Fin p × κ => x z.1 z.2)
        (Sum.elim (fun z : Fin q × κ => y z.1 z.2) (c i))) ∘
          Sum.elim (fun x => Sum.elim (fun j => Sum.inl (j, x.2))
            (fun j => Sum.inr (Sum.inl (j, x.2))) x.1) (Sum.inr ∘ Sum.inr) =
          Sum.elim (fun z : (Fin p ⊕ Fin q) × κ => Sum.elim x y z.1 z.2) (c i) := by
      funext z
      rcases z with ⟨z | z, _⟩ | z <;> rfl
    have e₃ : (fun a => D.proj i (Sum.elim x y a)) =
        Sum.elim (fun j => D.proj i (x j)) fun j => D.proj i (y j) := by
      funext z
      rcases z with z | z <;> rfl
    simp only [ψ', Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel, e₁, e₂, hδ]
    refine and_congr_right fun hx => ?_
    rw [hθ i (Sum.elim x y) (Sum.forall.2 ⟨hx, hy⟩), e₃]
  obtain ⟨k, hk⟩ := hA.exists_isArray
  refine hT.not_hasTreePropertyTwo ψ' (hasTreePropertyTwo_of_forall_exists_isArray (k := k)
    fun m => ?_)
  -- an array in one of the structures `N i`
  obtain ⟨b, hb⟩ := hk m
  obtain ⟨i, y, hy⟩ := exists_realize_of_forall_mem (A := A) hS
    (Formula.realize_arrayFormula (b := fun z => b z.1.1 z.1.2 z.2).2 hb)
  obtain ⟨hrow, hpath⟩ := Formula.realize_arrayFormula.1 hy
  -- the array of the representing tuples in `M i`
  choose r hr hr' using fun z => D.exists_proj_eq (y z)
  refine ⟨M i, inferInstance, inferInstance, inferInstance,
    fun j l => Sum.elim (fun z => r ((j, l), z.1) z.2) (c i), fun j s hs => ?_, fun f => ?_⟩
  · rintro ⟨a, ha⟩
    refine hrow j s hs ⟨fun j => D.proj i fun k => a (j, k), fun l hl => ?_⟩
    have := ((hψ' i (fun j k => a (j, k)) (fun z => r ((j, l), z)) fun _ => hr _).1 (ha l hl)).2
    simpa only [hr'] using this
  · obtain ⟨a, ha⟩ := hpath f
    choose x hx hx' using fun j => D.exists_proj_eq (a j)
    refine ⟨fun z => x z.1 z.2, fun j => ?_⟩
    refine (hψ' i x (fun z => r ((j, f j), z)) fun _ => hr _).2 ⟨hx, ?_⟩
    simpa only [hr', hx'] using ha j

/-- **NTP₂ passes to an interpreted structure.** Let the structure `N` be interpreted in a model `M`
of an NTP₂ theory, with finitely many parameters. Then the complete theory of `N` is NTP₂. -/
theorem IsNTP2.completeTheory_of_interpretation (hT : T.IsNTP2) {L' : Language.{u', v'}}
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] {π κ : Type*} [Finite π] [Finite κ]
    {c : π → M} {N : Type w'} [L'.Structure N]
    (D : UniformInterpretation L L' (fun _ : Unit => c) (fun _ => N) κ) :
    (L'.completeTheory N).IsNTP2 :=
  hT.of_uniformInterpretation D fun _ hσ => hσ ()

end Theory

end FirstOrder.Language
