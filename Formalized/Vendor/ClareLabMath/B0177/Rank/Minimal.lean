/-
Copyright (c) 2026 clareLab. Released under the MIT licence as described in the file LICENSE of
the folder Formalized/Vendor/ClareLabMath.

Copied from math (https://github.com/clareLab/math), commit 5b9b74b10407,
file batches/B0177/B0177/Rank/Minimal.lean.
Changed: the names of the imports; only the lemmas `sub_smulVec`, `rankOf_mul_le` and
`rank_add_rank_one_sub` are kept.
-/
module

public import Formalized.Vendor.ClareLabMath.B0177.PositivePrimitive.Restriction

@[expose] public section

namespace B0177

open Matrix PPFormula

universe u

variable {R : Type u} [Ring R]

section Action

variable {ι κ : Type*} [Fintype κ] {M : Type*} [AddCommGroup M] [Module R M]

theorem sub_smulVec (A B : Matrix ι κ R) (x : κ → M) :
    smulVec (A - B) x = smulVec A x - smulVec B x := by
  rw [sub_eq_add_neg, add_smulVec, neg_smulVec, ← sub_eq_add_neg]

end Action

namespace SylvesterRank

theorem rankOf_mul_le (r : SylvesterRank R) (a b : R) : r.rankOf (a * b) ≤ r.rankOf a := by
  have h : (Matrix.of fun _ _ => a * b : RM R 1 1) =
      (Matrix.of fun _ _ => a : RM R 1 1) * (Matrix.of fun _ _ => b : RM R 1 1) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [rankOf, rankOf, h]
  exact r.rank_mul_le_left _ _

theorem rank_add_rank_one_sub (r : SylvesterRank R) {n : ℕ} (e : RM R n n) (he : e * e = e) :
    r.rank e + r.rank (1 - e) = n := by
  have h := dim_sup_add_dim_inf r (map e (top (Fin n))) (map (1 - e) (top (Fin n)))
  rw [dim_map_top, dim_map_top, rankOn_fin, rankOn_fin] at h
  have hsup : ((map e (top (Fin n))).sup (map (1 - e) (top (Fin n)))).dim r = n := by
    rw [show (n : ℝ) = (top (Fin n) : PPFormula R (Fin n)).dim r by
      rw [dim_top, Fintype.card_fin]]
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext z
    simp only [mem_sup_sol, mem_map_sol]
    refine ⟨fun _ => mem_top_sol z, fun _ => ?_⟩
    refine ⟨smulVec e z, ⟨z, mem_top_sol z, rfl⟩, smulVec (1 - e) z, ⟨z, mem_top_sol z, rfl⟩,
      ?_⟩
    rw [sub_smulVec, one_smulVec]
    abel
  have hinf : ((map e (top (Fin n))).inf (map (1 - e) (top (Fin n)))).dim r = 0 := by
    rw [← dim_bot r (ν := Fin n)]
    refine dim_eq_of_sol_eq r fun M _ _ => ?_
    ext z
    rw [mem_inf_sol, mem_map_sol, mem_map_sol, mem_bot_sol]
    constructor
    · rintro ⟨⟨a, _, rfl⟩, ⟨b, _, hb⟩⟩
      have h₁ : smulVec e (smulVec e a) = smulVec e a := by rw [← mul_smulVec, he]
      have h₂ : smulVec e (smulVec (1 - e) b) = 0 := by
        rw [← mul_smulVec, mul_sub, mul_one, he, sub_self, zero_smulVec]
      rw [← h₁, ← hb, h₂]
    · rintro rfl
      exact ⟨⟨0, mem_top_sol 0, smulVec_zero e⟩, ⟨0, mem_top_sol 0, smulVec_zero _⟩⟩
  rw [hsup, hinf, add_zero] at h
  exact h.symm

end SylvesterRank

end B0177
