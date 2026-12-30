/-
Copyright (c) 2026 clareLab. Released under the MIT licence as described in the file LICENSE of
the folder Formalized/Vendor/ClareLabMath.

Copied from math (https://github.com/clareLab/math), commit 5b9b74b10407,
file batches/B0177/B0177/PositivePrimitive/Restriction.lean.
Changed: the names of the imports; only the first three lemmas are kept.
-/
module

public import Formalized.Vendor.ClareLabMath.B0177.PositivePrimitive.Calculus
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace B0177

open Matrix

universe u

variable {R : Type u} [Ring R]

section Action

variable {ι ι' κ κ' : Type*} [Fintype κ] [Fintype κ']
variable {M : Type*} [AddCommGroup M] [Module R M]

theorem smulVec_submatrix (A : Matrix ι κ R) (f : ι' → ι) (e : κ' ≃ κ) (x : κ' → M) :
    smulVec (A.submatrix f e) x = smulVec A (x ∘ e.symm) ∘ f := by
  ext i
  exact Fintype.sum_equiv e _ _ (fun j => by simp)

theorem smulVec_upperTriangular {m n s t : ℕ} (A : RM R m n) (C : RM R m t) (B : RM R s t)
    (x₁ : Fin n → M) (x₂ : Fin t → M) :
    smulVec (upperTriangular A C B) (Sum.elim x₁ x₂ ∘ finSumFinEquiv.symm) =
      Sum.elim (smulVec A x₁ + smulVec C x₂) (smulVec B x₂) ∘ finSumFinEquiv.symm := by
  have h : (Sum.elim x₁ x₂ ∘ finSumFinEquiv.symm) ∘ (finSumFinEquiv.symm.symm) =
      Sum.elim x₁ x₂ := by
    ext j
    simp
  rw [upperTriangular, smulVec_submatrix, h, fromBlocks_smulVec, zero_smulVec, zero_add]

end Action

theorem eq_sumElim_comp_finSumFinEquiv {X : Type*} {n t : ℕ} (x : Fin (n + t) → X) :
    x = Sum.elim (x ∘ finSumFinEquiv ∘ Sum.inl) (x ∘ finSumFinEquiv ∘ Sum.inr) ∘
      finSumFinEquiv.symm := by
  ext j
  obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective j
  cases k <;> simp

end B0177
