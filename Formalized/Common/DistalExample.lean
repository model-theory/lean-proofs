module

public import Formalized.Common.Distal
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# A theory that is not distal

The theory of an infinite set in the language without symbols is not distal
(`FirstOrder.Language.Theory.not_isDistal_empty`). We consider the set of the rational numbers and
the sequence of all its elements. Every increasing tuple of elements can be mapped to every other
one of the same length by a permutation, so this sequence is indiscernible. If the element `0` is
omitted, then the sequence is indiscernible over `{0}`, because the permutation can be chosen such
that it fixes `0`. But the whole sequence is not indiscernible over `{0}`.

This example shows that the condition in the definition of distal theories is not always true. It is
not used anywhere else.
-/

@[expose] public section

open Set

namespace FirstOrder.Language.Theory

attribute [local instance] emptyStructure

/-- **The theory of an infinite set is not distal.** -/
theorem not_isDistal_empty : ¬ (Language.empty.completeTheory ℚ).IsDistal := by
  intro h
  -- permutations are automorphisms
  let aut (σ : Equiv.Perm ℚ) : ℚ ≃[Language.empty] ℚ :=
    { σ with
      map_fun' := fun f => f.elim
      map_rel' := fun r => r.elim }
  have hperm {k : ℕ} {f g : Fin k → ℚ} (hf : Function.Injective f) (hg : Function.Injective g) :
      ∃ σ : Equiv.Perm ℚ, ∀ l, σ (f l) = g l := by
    have := Equiv.Perm.isMultiplyPretransitive ℚ k
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Equiv.Perm ℚ) (⟨f, hf⟩ : Fin k ↪ ℚ) ⟨g, hg⟩
    exact ⟨σ, fun l => DFunLike.congr_fun hσ l⟩
  have h₀ : Language.empty.IsIndiscernibleSeq ({0} : Set ℚ)
      fun (j : {j : ℚ // j ≠ 0}) (_ : Fin 1) => (j : ℚ) := by
    intro k f g hf hg
    have hinj {f : Fin k → {j : ℚ // j ≠ 0}} (hf : StrictMono f) :
        Function.Injective (Fin.cons 0 fun l => (f l : ℚ) : Fin (k + 1) → ℚ) :=
      Fin.cons_injective_iff.2 ⟨by rintro ⟨l, hl⟩; exact (f l).2 hl,
        Subtype.val_injective.comp hf.injective⟩
    obtain ⟨σ, hσ⟩ := hperm (hinj hf) (hinj hg)
    have h := (aut σ).sameTypeOver (A := {0}) (fun c hc => by
      rw [mem_singleton_iff.1 hc]; exact hσ 0) fun x : Fin k × Fin 1 => (f x.1 : ℚ)
    refine sameTypeOver_iff_withConstants.1 ?_
    convert h using 1
    funext x
    exact (hσ x.1.succ).symm
  have h₁ : Language.empty.IsIndiscernibleSeq (∅ : Set ℚ) fun (j : ℚ) (_ : Fin 1) => j := by
    intro k f g hf hg
    obtain ⟨σ, hσ⟩ := hperm hf.injective hg.injective
    have h := (aut σ).sameTypeOver (A := ∅) (fun c hc => hc.elim) fun x : Fin k × Fin 1 => f x.1
    refine sameTypeOver_iff_withConstants.1 ?_
    convert h using 1
    funext x
    exact (hσ x.1).symm
  -- the formula `x = 0` is true for the element `0` and false for the element `1`
  have h₂ := (h.2 ℚ ℚ 0 1 (fun j _ => j) {0} h₀ h₁).sameTypeOver (J := Unit) (e := fun _ => 0)
    (e' := fun _ => 1) (fun _ _ => iff_of_false (lt_irrefl _) (lt_irrefl _))
  have h₃ := h₂ ((Term.var (.inl ((), 0))).equal (Term.var (.inr ⟨0, rfl⟩)))
  simp [Formula.realize_equal] at h₃

end FirstOrder.Language.Theory
