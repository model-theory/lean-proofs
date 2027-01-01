module

public import Foundation.FirstOrder.Arithmetic.HFS

/-!
# Induction in models of Peano arithmetic

A model `M` of Peano arithmetic satisfies induction for all predicates that are definable with
parameters (`definable_induction`). In many cases one sees that a predicate is definable because it
belongs to some level of the arithmetical hierarchy (`definable_of_hierarchy`).

Larger families of predicates on `M` can satisfy induction too, for example the predicates that a
suitable truth class evaluates. The structure `IsInductiveFamily` lists the closure properties of
such a family that are used most often. Order induction and the least number principle follow from
them (`IsInductiveFamily.strong_induction`, `IsInductiveFamily.least_number`). The definable
predicates are the first example (`isInductiveFamily_definable`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

/-- A relation that belongs to some level of the arithmetical hierarchy is definable. -/
lemma definable_of_hierarchy {M : Type*} [ORingStructure M] {k : ℕ}
    {ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]} {R : (Fin k → M) → Prop} (h : ℌ.Definable R) :
    (ℒₒᵣ).Definable R := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.val, hφ.df⟩

section

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- A model of `𝗣𝗔` satisfies induction for all predicates that are definable with parameters. -/
theorem definable_induction {P : M → Prop} (hP : ℒₒᵣ-predicate P) (h0 : P 0)
    (hs : ∀ x, P x → P (x + 1)) : ∀ x, P x := by
  classical
  have : M↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ fun _ ↦ True :=
    models_of_ss (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) Set.subset_union_right
  have : Inhabited M := Classical.inhabited_of_nonempty'
  obtain ⟨φ, hφ⟩ := hP.definable
  exact InductionScheme.succ_induction (C := fun _ ↦ True) (P := P)
    ⟨φ.enumerateFVar, Rew.rewriteMap φ.idxOfFVar ▹ φ, trivial, by
      intro x; simpa [Semiformula.eval_rewriteMap] using (hφ ![x]).symm⟩ h0 hs

end

/-- A family of predicates on `M` that contains the definable predicates, is closed under Boolean
operations and under quantifiers restricted by definable relations, and satisfies induction. -/
structure IsInductiveFamily {M : Type*} [ORingStructure M] (𝓔 : Set (M → Prop)) : Prop where
  of_definable {P : M → Prop} : (ℒₒᵣ-predicate P) → P ∈ 𝓔
  not {P : M → Prop} : P ∈ 𝓔 → (fun x ↦ ¬P x) ∈ 𝓔
  and {P Q : M → Prop} : P ∈ 𝓔 → Q ∈ 𝓔 → (fun x ↦ P x ∧ Q x) ∈ 𝓔
  exs {P : M → Prop} {A : M → M → Prop} :
    (ℒₒᵣ-relation A) → P ∈ 𝓔 → (fun x ↦ ∃ y, A x y ∧ P y) ∈ 𝓔
  induction {P : M → Prop} : P ∈ 𝓔 → P 0 → (∀ x, P x → P (x + 1)) → ∀ x, P x

namespace IsInductiveFamily

/-- Predicates that hold for the same elements are equal. -/
lemma congr {M : Type*} {𝓔 : Set (M → Prop)} {P Q : M → Prop} (hP : P ∈ 𝓔)
    (hPQ : ∀ x, P x ↔ Q x) : Q ∈ 𝓔 := by
  rwa [show P = Q from funext fun x ↦ propext (hPQ x)] at hP

section

variable {M : Type*} [ORingStructure M] {𝓔 : Set (M → Prop)} (h : IsInductiveFamily 𝓔)
  {P Q : M → Prop}

include h

/-- Closure under disjunction. -/
lemma or (hP : P ∈ 𝓔) (hQ : Q ∈ 𝓔) : (fun x ↦ P x ∨ Q x) ∈ 𝓔 :=
  congr (h.not (h.and (h.not hP) (h.not hQ))) fun x ↦ by tauto

/-- Closure under implication. -/
lemma imp (hP : P ∈ 𝓔) (hQ : Q ∈ 𝓔) : (fun x ↦ P x → Q x) ∈ 𝓔 :=
  congr (h.not (h.and hP (h.not hQ))) fun x ↦ by tauto

/-- Closure under equivalence. -/
lemma iff (hP : P ∈ 𝓔) (hQ : Q ∈ 𝓔) : (fun x ↦ P x ↔ Q x) ∈ 𝓔 :=
  congr (h.and (h.imp hP hQ) (h.imp hQ hP)) fun x ↦ by tauto

/-- Closure under universal quantifiers that are restricted by a definable relation. -/
lemma all {A : M → M → Prop} (hA : ℒₒᵣ-relation A) (hP : P ∈ 𝓔) :
    (fun x ↦ ∀ y, A x y → P y) ∈ 𝓔 :=
  congr (h.not (h.exs hA (h.not hP))) fun x ↦ by push Not; rfl

/-- Closure under substitution of a definable function. -/
lemma comp {f : M → M} (hf : ℒₒᵣ-function₁ f) (hP : P ∈ 𝓔) : (fun x ↦ P (f x)) ∈ 𝓔 := by
  have hA : ℒₒᵣ-relation fun x y ↦ y = f x :=
    (hf.retraction ![1, 0]).of_iff fun v ↦ by simp [Fin.isValue]
  exact congr (h.exs hA hP) fun x ↦ by simp

end

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {𝓔 : Set (M → Prop)}
  (h : IsInductiveFamily 𝓔) {P Q : M → Prop}

include h

/-- Closure under an unrestricted existential quantifier over a relation. The hypothesis says that
the relation, as a predicate of pairs, belongs to the family. -/
lemma exs₂ {R : M → M → Prop} (hR : (fun z ↦ R (π₁ z) (π₂ z)) ∈ 𝓔) : (fun x ↦ ∃ y, R x y) ∈ 𝓔 := by
  have hA : ℒₒᵣ-relation fun x z : M ↦ π₁ z = x :=
    ((Defined.mk (pi₁_defined (V := M)).df).to_definable.retraction ![0, 1]).of_iff
      fun v ↦ by simp [eq_comm]
  refine congr (h.exs hA hR) fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨z, rfl, hz⟩
    exact ⟨_, hz⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟪x, y⟫, by simp, by simpa using hy⟩

/-- Closure under an unrestricted universal quantifier over a relation; see `exs₂`. -/
lemma all₂ {R : M → M → Prop} (hR : (fun z ↦ R (π₁ z) (π₂ z)) ∈ 𝓔) : (fun x ↦ ∀ y, R x y) ∈ 𝓔 :=
  congr (h.not (h.exs₂ (R := fun x y ↦ ¬R x y) (h.not hR))) fun x ↦ by push Not; rfl

/-- Order induction. -/
theorem strong_induction (hP : P ∈ 𝓔) (ih : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x := by
  have hA : ℒₒᵣ-relation fun x y : M ↦ y < x :=
    Language.Definable.lt.retraction ![1, 0]
  suffices ∀ x, ∀ y, y < x → P y from fun x ↦ this (x + 1) x (by simp)
  refine h.induction (h.all hA hP) (by simp) fun x hx y hy ↦ ?_
  rcases lt_or_eq_of_le (le_iff_lt_succ.mpr hy) with hy | rfl
  · exact hx y hy
  · exact ih _ hx

/-- The least number principle. -/
theorem least_number (hP : P ∈ 𝓔) {x : M} (hx : P x) : ∃ y, P y ∧ ∀ z < y, ¬P z := by
  by_contra! hn
  exact h.strong_induction (h.not hP) (fun y hy hPy ↦ by
    obtain ⟨z, hz, hPz⟩ := hn y hPy
    exact hy z hz hPz) x hx

end IsInductiveFamily

/-- The definable predicates of a model of `𝗣𝗔` form such a family. -/
theorem isInductiveFamily_definable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    IsInductiveFamily {P : M → Prop | ℒₒᵣ-predicate P} where
  of_definable h := h
  not h := h.not
  and h h' := h.and h'
  exs {P A} hA hP := by
    apply Language.Definable.exs
    exact (hA.retraction ![1, 0]).and (hP.retraction ![0])
  induction := definable_induction

end FFL.FirstOrder.Arithmetic
