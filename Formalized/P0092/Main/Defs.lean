module

public import Formalized.P0092.Basic
public import PaperLib.ModelTheory.Arithmetic.Provability
public import Mathlib.ModelTheory.Definability

/-!
# P0092: arithmetical theories, and models with isomorphic orders

The two notions that the main theorem of the paper needs in addition to those in
`Formalized.P0092.Basic`.

* `P0092.Arithmetical T`: the theory `T` is *arithmetical*, that is, it has a set `A` of axioms such
  that the Gödel numbers of the sentences in `A` form a definable subset of `ℕ`. The Gödel number
  of a sentence is `FirstOrder.Arithmetic.encodeSentence` from PaperLib. It is computed from the
  sentence by recursion, with the pairing function `Nat.pair`. For example, Peano arithmetic is
  arithmetical (`P0092.arithmetical_peanoTheory`).
* `P0092.SameOrder M N`: the orders of the structures `M` and `N` are isomorphic.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Arithmetic

universe u v

namespace P0092

/-- A theory `T` in the language of arithmetic is *arithmetical* if it has a set `A` of axioms whose
Gödel numbers form a subset of `ℕ` that is definable in the language of arithmetic. That `A` is a
set of axioms for `T` means that the same sentences follow from `A` and from `T`. -/
def Arithmetical (T : Lₐ.Theory) : Prop :=
  ∃ A : Lₐ.Theory, (∀ σ : Lₐ.Sentence, A ⊨ᵇ σ ↔ T ⊨ᵇ σ) ∧
    (∅ : Set ℕ).Definable₁ Lₐ (encodeSentence '' A)

/-- To be arithmetical depends only on the sentences that follow from the theory. -/
theorem Arithmetical.congr {T T' : Lₐ.Theory} (h : Arithmetical T)
    (hT : ∀ σ : Lₐ.Sentence, T ⊨ᵇ σ ↔ T' ⊨ᵇ σ) : Arithmetical T' := by
  obtain ⟨A, hA, hd⟩ := h
  exact ⟨A, fun σ => (hA σ).trans (hT σ), hd⟩

/-- A subset of `ℕ` is definable without parameters if and only if it is the set of all `n` that
satisfy some formula in one variable. -/
theorem definable₁_iff {S : Set ℕ} : (∅ : Set ℕ).Definable₁ Lₐ S ↔
    ∃ φ : Lₐ.BoundedFormula Empty 1, ∀ n : ℕ, φ.Realize Empty.elim ![n] ↔ n ∈ S := by
  rw [Set.Definable₁, Set.empty_definable_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨BoundedFormula.relabel (n := 1) (fun i : Fin 1 => .inr i) φ, fun n => ?_⟩
    rw [BoundedFormula.realize_relabel]
    refine Iff.trans ?_ (Set.ext_iff.1 hφ ![n]).symm
    refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ) (funext fun i => ?_)
      (Subsingleton.elim _ _))
    fin_cases i
    rfl
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.toFormula.relabel (Sum.elim Empty.elim id), ?_⟩
    ext x
    refine Iff.trans (hφ (x 0)).symm ?_
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel, BoundedFormula.realize_toFormula]
    refine iff_of_eq (congr_arg₂ φ.Realize (Subsingleton.elim _ _) (funext fun i => ?_))
    fin_cases i
    rfl

/-- Peano arithmetic is arithmetical. -/
theorem arithmetical_peanoTheory : Arithmetical peanoTheory :=
  ⟨peanoTheory, fun _ => Iff.rfl, definable₁_iff.2
    ⟨peanoPresentation.axiomFormula, fun n => peanoPresentation.realize_axiomFormula_iff n⟩⟩

/-- The orders of the structures `M` and `N` are isomorphic: some bijection from `M` to `N`
preserves the relation `≤` in both directions. -/
def SameOrder (M : Type u) (N : Type v) [Lₐ.Structure M] [Lₐ.Structure N] : Prop :=
  ∃ f : M ≃ N, ∀ x y : M, Structure.RelMap (leSymb : Lₐ.Relations 2) ![x, y] ↔
    Structure.RelMap (leSymb : Lₐ.Relations 2) ![f x, f y]

/-- If the order of `N` is isomorphic to the linear order `α`, then the order of `M` is isomorphic
to that of `N` if and only if it is isomorphic to `α`. -/
theorem HasOrder.sameOrder_iff {M : Type u} {N : Type v} [Lₐ.Structure M] [Lₐ.Structure N]
    {α : Type*} [LinearOrder α] (h : HasOrder N α) : SameOrder M N ↔ HasOrder M α := by
  obtain ⟨g, hg⟩ := h
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.trans g, fun x y => (hf x y).trans (hg _ _)⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.trans g.symm, fun x y => (hf x y).trans (by simp [hg])⟩

/-- For models of Peano arithmetic, whose orders are linear, `P0092.SameOrder M N` says that there
is an isomorphism of ordered sets. -/
theorem sameOrder_iff {M : Type u} {N : Type v} [Lₐ.Structure M] [Lₐ.Structure N]
    [M ⊨ paMinusTheory] [N ⊨ paMinusTheory] : SameOrder M N ↔ Nonempty (M ≃o N) :=
  (hasOrder_iff.2 ⟨OrderIso.refl N⟩).sameOrder_iff.trans hasOrder_iff

end P0092
