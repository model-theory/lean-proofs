module

public import Formalized.P0102.FunctionField.Reduced
public import Formalized.P0102.FunctionField.PolynomialHeight

/-!
# Subspaces over a field of rational functions

Let `k` be a field and let `H` be a global height without Archimedean error on the field `k(t)`
for which the elements of `k` have the height `0`. Every subspace of `k(t)^m` has a basis whose
heights have a sum of at most the Plücker height of the subspace
(`P0102.GVFHeight.exists_colSum_le_plucker`). In the language of vector bundles: every vector
bundle on the projective line is a direct sum of line bundles.

The basis consists of the columns of a reduced matrix `U` of polynomials
(`P0102.exists_reduced`). If `dⱼ` is the largest degree of an entry of the `j`-th column, then the
height of this column is at most `dⱼ · ht t`. The minors of `U` have no common factor and their
largest degree is `∑ dⱼ`, so the Plücker height is `∑ dⱼ · ht t`.
-/

@[expose] public section

open Polynomial

universe u

namespace P0102.GVFHeight

variable {k : Type u} [Field k] (H : GVFHeight 0 (RatFunc k))
  (hk : ∀ c : k, H.ht (algebraMap k (RatFunc k) c) = 0) {ι : Type*} [Finite ι] {r : ℕ}

include hk in
/-- Every subspace of `k(t)^m` has a basis whose heights have a sum of at most the Plücker height
of the subspace. -/
theorem exists_colSum_le_plucker (Z : Matrix ι (Fin r) (RatFunc k))
    (hZ : LinearIndependent (RatFunc k) Z.col) :
    ∃ C : Matrix (Fin r) (Fin r) (RatFunc k), C.det ≠ 0 ∧ H.colSum (Z * C) ≤ H.plucker Z := by
  have := Fintype.ofFinite ι
  obtain ⟨U, C, hC, hZC, hπ, hL⟩ := exists_reduced Z hZ
  refine ⟨C, hC, ?_⟩
  have ha (p : k[X]) : algebraMap k[X] (RatFunc k) p = aeval (RatFunc.X : RatFunc k) p :=
    (RatFunc.aeval_X_left_eq_algebraMap p).symm
  have h1 : H.colSum (Z * C) ≤ ∑ j, (colDeg U j : ℝ) * H.ht RatFunc.X := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 : (fun i => (Z * C) i j) = fun i => aeval (RatFunc.X : RatFunc k) (U i j) := by
      funext i
      rw [hZC, ← ha]
      rfl
    rw [h2]
    exact H.height_aeval_le hk _ fun i => Finset.le_sup (f := fun i => (U i j).natDegree)
      (Finset.mem_univ i)
  obtain ⟨f, hf⟩ := exists_natDegree_minors_eq hL
  have h3 := H.le_height_aeval hk (RatFunc.X : RatFunc k) (natDegree_minors_le U) hf
    (exists_sum_mul_eq_one hπ)
  have h4 : H.plucker Z = H.height fun g => aeval (RatFunc.X : RatFunc k) (minors U g) := by
    rw [← H.plucker_mul Z hC, hZC, plucker, minors_map (algebraMap k[X] (RatFunc k)) U]
    exact congrArg H.height (funext fun g => ha _)
  rw [h4]
  refine h1.trans (le_trans (le_of_eq ?_) h3)
  rw [Nat.cast_sum, Finset.sum_mul]

end P0102.GVFHeight
