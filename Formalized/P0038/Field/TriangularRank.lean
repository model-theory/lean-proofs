module

public import Formalized.P0038.Field.Triangular
public import Formalized.Vendor.ClareLabMath.B0177.Discrete.Basic

/-!
# A Sylvester matrix rank on a triangular ring

Half of the least cost of a zero block is a Sylvester matrix rank on the triangular ring of a
bimodule `N` over the division rings `P` and `Q`. The two diagonal idempotents have rank at most
`1 / 2`, and the nonzero elements of `N` have rank at least `1 / 2`. A square matrix of size `n`
over `N` whose rank is smaller than `n / 2` is hollow.
-/

@[expose] public section

namespace P0038

open MulOpposite Matrix Module

namespace Triangular

section Dimension

variable {K : Type*} [DivisionRing K] {n : ℕ}

theorem finrank_quotient_bot : finrank K ((Fin n → K) ⧸ (⊥ : Submodule K (Fin n → K))) = n := by
  have h := (⊥ : Submodule K (Fin n → K)).finrank_quotient_add_finrank
  rwa [finrank_bot, add_zero, Module.finrank_fin_fun] at h

theorem finrank_quotient_top : finrank K ((Fin n → K) ⧸ (⊤ : Submodule K (Fin n → K))) = 0 := by
  have h := (⊤ : Submodule K (Fin n → K)).finrank_quotient_add_finrank
  rw [finrank_top] at h
  omega

theorem eq_top_of_finrank_quotient {S : Submodule K (Fin n → K)}
    (h : finrank K ((Fin n → K) ⧸ S) = 0) : S = ⊤ := by
  have h₁ := S.finrank_quotient_add_finrank
  exact Submodule.eq_top_of_finrank_eq (by omega)

/-- The vectors of the standard basis are linear combinations of `codim S` vectors modulo `S`. -/
theorem exists_matrix_quotient (S : Submodule K (Fin n → K)) :
    ∃ (A : Matrix (Fin n) (Fin (finrank K ((Fin n → K) ⧸ S))) K)
      (z : Fin (finrank K ((Fin n → K) ⧸ S)) → Fin n → K),
      ∀ i, Pi.single i 1 - ∑ k, A i k • z k ∈ S := by
  let b := Module.finBasis K ((Fin n → K) ⧸ S)
  choose z hz using fun k => S.mkQ_surjective (b k)
  refine ⟨Matrix.of fun i k => b.repr (S.mkQ (Pi.single i 1)) k, z, fun i => ?_⟩
  refine (Submodule.Quotient.mk_eq_zero S).1 ?_
  change S.mkQ _ = 0
  rw [map_sub, map_sum, sub_eq_zero]
  simp only [map_smul, hz, Matrix.of_apply]
  exact (b.sum_repr _).symm

end Dimension

variable {P Q N : Type*} [DivisionRing P] [DivisionRing Q] [AddCommGroup N] [Module P N]
  [Module Qᵐᵒᵖ N] {m n : ℕ}

theorem cost_zero : cost (0 : Matrix (Fin m) (Fin n) (Triangular P Q N)) = 0 := by
  have h : IsZeroBlock (0 : Matrix (Fin m) (Fin n) (Triangular P Q N)) ⊤ ⊤ :=
    ⟨fun x _ => by simp, fun y _ => by simp, fun x _ y _ => by simp⟩
  have := h.cost_le
  rw [finrank_quotient_top, finrank_quotient_top] at this
  omega

theorem cost_one : cost (1 : Matrix (Fin 1) (Fin 1) (Triangular P Q N)) = 2 := by
  obtain ⟨H, W, h, hc⟩ := exists_isZeroBlock (1 : Matrix (Fin 1) (Fin 1) (Triangular P Q N))
  have hH : H = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
    ext i
    have := congrFun (h.left x hx) 0
    rw [Subsingleton.elim i 0]
    simpa [Matrix.vecMul, dotProduct, matP] using this
  have hW : W = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
    ext i
    have := congrFun (h.right x hx) 0
    rw [Subsingleton.elim i 0]
    simpa [Matrix.vecMul, dotProduct, matQ] using this
  rw [← hc, hH, hW, finrank_quotient_bot, finrank_quotient_bot]

/-- The idempotent `(1, 0, 0)` has cost at most one. -/
theorem cost_inl_left_le : cost (Matrix.of fun _ _ => TrivSqZeroExt.inl (1, 0) :
    Matrix (Fin 1) (Fin 1) (Triangular P Q N)) ≤ 1 := by
  refine (IsZeroBlock.cost_le (H := ⊥) (W := ⊤) ⟨?_, ?_, ?_⟩).trans_eq ?_
  · rintro x rfl
    exact Matrix.zero_vecMul _
  · intro y _
    ext i
    simp [Matrix.vecMul, dotProduct, matQ]
  · rintro x rfl y -
    exact form_zero_left _ _
  · rw [finrank_quotient_bot, finrank_quotient_top]

/-- The idempotent `(0, 0, 1)` has cost at most one. -/
theorem cost_inl_right_le : cost (Matrix.of fun _ _ => TrivSqZeroExt.inl (0, 1) :
    Matrix (Fin 1) (Fin 1) (Triangular P Q N)) ≤ 1 := by
  refine (IsZeroBlock.cost_le (H := ⊤) (W := ⊥) ⟨?_, ?_, ?_⟩).trans_eq ?_
  · intro x _
    ext i
    simp [Matrix.vecMul, dotProduct, matP]
  · rintro y rfl
    exact Matrix.zero_vecMul _
  · rintro x - y rfl
    exact form_zero_right _ _
  · rw [finrank_quotient_bot, finrank_quotient_top]

/-- A nonzero element of the bimodule has positive cost. -/
theorem one_le_cost_inr {b : N} (hb : b ≠ 0) : 1 ≤ cost (Matrix.of fun _ _ => TrivSqZeroExt.inr b :
    Matrix (Fin 1) (Fin 1) (Triangular P Q N)) := by
  by_contra h0
  obtain ⟨H, W, h, hc⟩ := exists_isZeroBlock (Matrix.of fun _ _ => TrivSqZeroExt.inr b :
    Matrix (Fin 1) (Fin 1) (Triangular P Q N))
  have hH : H = ⊤ := eq_top_of_finrank_quotient (by omega)
  have hW : W = ⊤ := eq_top_of_finrank_quotient (by omega)
  subst hH hW
  refine hb ?_
  have := h.middle (fun _ => 1) trivial (fun _ => 1) trivial
  simpa [form] using this

variable [SMulCommClass P Qᵐᵒᵖ N]

/-- A square matrix over the bimodule whose cost is smaller than its size is hollow. -/
theorem isHollow_of_cost_lt {d : Matrix (Fin n) (Fin n) N}
    (h : cost (d.map TrivSqZeroExt.inr : Matrix (Fin n) (Fin n) (Triangular P Q N)) < n) :
    IsHollow P Q d := by
  obtain ⟨H, W, hHW, hc⟩ := exists_isZeroBlock
    (d.map TrivSqZeroExt.inr : Matrix (Fin n) (Fin n) (Triangular P Q N))
  obtain ⟨A, z, hz⟩ := exists_matrix_quotient H
  obtain ⟨D, w, hw⟩ := exists_matrix_quotient W
  have hl (x : Fin n → P) (y : Fin n → Qᵐᵒᵖ) :
      form (d.map TrivSqZeroExt.inr : Matrix (Fin n) (Fin n) (Triangular P Q N)) x y =
        Fintype.linearCombination P (fun i => ∑ j, y j • d i j) x := by
    simp [form, Fintype.linearCombination_apply, Finset.smul_sum]
  have hr (x : Fin n → P) (y : Fin n → Qᵐᵒᵖ) :
      Fintype.linearCombination P (fun i => ∑ j, y j • d i j) x =
        Fintype.linearCombination Qᵐᵒᵖ (fun j => ∑ i, x i • d i j) y := by
    simp only [Fintype.linearCombination_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [smul_comm (_ : P) (_ : Qᵐᵒᵖ)]
  refine ⟨_, _, A, Matrix.of fun k j => Fintype.linearCombination P
    (fun i => ∑ j', (Pi.single j 1 - ∑ l, D j l • w l : Fin n → Qᵐᵒᵖ) j' • d i j') (z k),
    Matrix.of fun i l => Fintype.linearCombination Qᵐᵒᵖ
      (fun j => ∑ i', (Pi.single i 1 : Fin n → P) i' • d i' j) (w l),
    Matrix.of fun l j => unop (D j l), hc.trans_lt h, fun i j => ?_⟩
  have h₀ := hHW.middle _ (hz i) _ (hw j)
  rw [hl, map_sub, hr (Pi.single i 1), map_sub, map_sum, map_sum] at h₀
  simp only [map_smul] at h₀
  have h₁ : Fintype.linearCombination Qᵐᵒᵖ (fun j => ∑ i', (Pi.single i 1 : Fin n → P) i' • d i' j)
      (Pi.single j 1) = d i j := by
    simp [Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
  rw [h₁, sub_sub, sub_eq_zero] at h₀
  exact h₀.trans (add_comm _ _)

/-- Half of the least cost of a zero block is a Sylvester matrix rank on the triangular ring. -/
noncomputable def rank : B0177.SylvesterRank (Triangular P Q N) where
  rank X := cost X / 2
  rank_nonneg X := by positivity
  rank_zero m n := by rw [cost_zero, Nat.cast_zero, zero_div]
  rank_one := by rw [cost_one]; norm_num
  rank_mul_le_left X Y := by
    have := cost_mul_le_left X Y
    gcongr
  rank_mul_le_right X Y := by
    have := cost_mul_le_right X Y
    gcongr
  rank_directSum X Y := by
    rw [← add_div, ← Nat.cast_add, le_antisymm (cost_directSum_le X Y) (cost_add_cost_le X 0 Y)]
  le_rank_upperTriangular X Z Y := by
    rw [← add_div, ← Nat.cast_add]
    have := cost_add_cost_le X Z Y
    gcongr

theorem rank_eq (X : Matrix (Fin m) (Fin n) (Triangular P Q N)) :
    (rank (P := P) (Q := Q) (N := N)).rank X = cost X / 2 := rfl

theorem rank_hasDenominator : (rank (P := P) (Q := Q) (N := N)).HasDenominator 2 := fun X =>
  ⟨cost X, by rw [rank_eq, mul_div_cancel₀ _ two_ne_zero, Int.cast_natCast]⟩

end Triangular

end P0038
