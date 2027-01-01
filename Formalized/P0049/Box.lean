module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Fin.Basic

/-!
# The finite Ramsey theorem for products

Let the product of `N` sets with `J` elements be coloured with finitely many colours. If `J` is
large enough, then there are subsets with `q` elements of the factors whose product has only one
colour.

* `P0049.exists_box`: the theorem.
-/

public section

namespace P0049

/-- **The Ramsey theorem for products.** For every finite set `C` of colours and all numbers `q` and
`N` there is a number `J` such that for every colouring of the `N`-tuples from a set with `J`
elements there are injective sequences `r i` of length `q`, one for each coordinate `i`, such that
all tuples whose `i`-th coordinate is a member of `r i` have the same colour. The proof is by
induction on `N`: for the last coordinate one chooses `q` elements that give the same colouring of
the tuples of length `N`. -/
theorem exists_box (C : Type*) [Finite C] (q N : ℕ) : ∃ J : ℕ, ∀ χ : (Fin N → Fin J) → C,
    ∃ (r : Fin N → Fin q → Fin J) (γ : C), (∀ i, Function.Injective (r i)) ∧
      ∀ h : Fin N → Fin q, χ (fun i => r i (h i)) = γ := by
  classical
  have := Fintype.ofFinite C
  induction N with
  | zero => exact ⟨0, fun χ => ⟨fun i => i.elim0, χ fun i => i.elim0, fun i => i.elim0, fun h =>
      congrArg χ (funext fun i => i.elim0)⟩⟩
  | succ N ih =>
    obtain ⟨J₁, hJ₁⟩ := ih
    let D := Fintype.card ((Fin N → Fin J₁) → C)
    refine ⟨max J₁ (D * q + 1), fun χ => ?_⟩
    let c : Fin J₁ → Fin (max J₁ (D * q + 1)) := Fin.castLE (le_max_left _ _)
    -- many values of the last coordinate give the same colouring
    obtain ⟨χ', hχ'⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (n := q)
      (fun (x : Fin (max J₁ (D * q + 1))) (f : Fin N → Fin J₁) =>
        χ (Fin.snoc (α := fun _ => Fin (max J₁ (D * q + 1))) (fun i => c (f i)) x)) (by
          rw [Fintype.card_fin]
          exact (Nat.lt_succ_self _).trans_le (le_max_right _ _))
    obtain ⟨r', γ, hr', hγ⟩ := hJ₁ χ'
    obtain ⟨t, ht, ht'⟩ := Finset.exists_subset_card_eq hχ'.le
    let e : Fin q → Fin (max J₁ (D * q + 1)) := fun i => t.equivFin.symm (Fin.cast ht'.symm i)
    have he (i : Fin q) := (Finset.mem_filter.1 (ht (t.equivFin.symm (Fin.cast ht'.symm i)).2)).2
    refine ⟨Fin.snoc (α := fun _ => Fin q → Fin (max J₁ (D * q + 1))) (fun i j => c (r' i j)) e, γ,
      fun i => ?_, fun h => ?_⟩
    · induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact Subtype.val_injective.comp (t.equivFin.symm.injective.comp (Fin.cast_injective _))
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact (Fin.castLE_injective _).comp (hr' i)
    · rw [← hγ fun i => h i.castSucc, ← he (h (Fin.last N))]
      refine congrArg χ (funext fun i => ?_)
      induction i using Fin.lastCases with
      | last => simp [e]
      | cast i => simp

end P0049
