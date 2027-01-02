module

public import Formalized.P0160.MainEstimate.Finish
public import Formalized.P0160.MainEstimate.SmallVectorsEnd

/-!
# Changes of a matrix in the small vector estimate

We can multiply every row by the same nonzero tuple and reindex the result. We can also change
the basis of the columns over the composite field. In each case a small vector for the new matrix
gives a small vector for the original one, with the same constant.
-/

@[expose] public section

open P0102 MeasureTheory Matrix

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {E : Subfield S.L} {P : Finset ℚ}
  {C : ℝ} {R : S.H.Repr} {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
  {Y : Matrix ι κ S.L}

section Tuple

variable [Countable S.L] [Nonempty κ]

/-- Multiply every row by all entries of the same tuple, then reindex the rows and columns. -/
theorem HasSmall.of_tuple (hdet : ∃ f, (Y.submatrix f id).det ≠ 0)
    {α μ ν : Type*} [Finite α] [Finite μ] [Fintype ν] [DecidableEq ν]
    (e₁ : ι × α ≃ μ) (e₂ : κ ≃ ν) {d : α → S.L} (hd : d ≠ 0)
    (h : HasSmall R a b E P C ((Matrix.of fun (p : ι × α) i =>
      d p.2 * Y p.1 i).submatrix e₁.symm e₂.symm) fun _ _ => 0) :
    HasSmall R a b E P C Y fun _ _ => 0 := by
  obtain ⟨q, -⟩ := Function.ne_iff.1 hd
  have : Nonempty α := ⟨q⟩
  refine HasSmall.of_rowTuples hdet (fun _ => IsHeightFn.zero) e₁ e₂ (fun _ => d)
    (fun v => ⨆ i, v (d i)) (IsHeightFn.log_iSup d) (fun v => iSup_abv_pos v hd) ?_ h
  intro v s
  rw [Real.exp_zero, one_mul]

/-- In particular one can clear the denominators of the entries of a matrix. -/
theorem HasSmall.of_smul (hdet : ∃ f, (Y.submatrix f id).det ≠ 0)
    {c : S.L} (hc : c ≠ 0) (h : HasSmall R a b E P C (c • Y) fun _ _ => 0) :
    HasSmall R a b E P C Y fun _ _ => 0 := by
  have h' : (fun _ : Unit => c) ≠ 0 := Function.ne_iff.2 ⟨(), hc⟩
  exact HasSmall.of_tuple hdet (Equiv.prodUnique ι Unit) (Equiv.refl κ) h' h

/-- Reindexing alone is also allowed. -/
theorem HasSmall.of_reindex (hdet : ∃ f, (Y.submatrix f id).det ≠ 0)
    {μ ν : Type*} [Finite μ] [Fintype ν] [DecidableEq ν] (e₁ : ι ≃ μ) (e₂ : κ ≃ ν)
    (h : HasSmall R a b E P C (Y.submatrix e₁.symm e₂.symm) fun _ _ => 0) :
    HasSmall R a b E P C Y fun _ _ => 0 := by
  have hd : (fun _ : Unit => (1 : S.L)) ≠ 0 := Function.ne_iff.2 ⟨(), one_ne_zero⟩
  refine HasSmall.of_tuple hdet ((Equiv.prodUnique ι Unit).trans e₁) e₂ hd ?_
  simp only [one_mul]
  exact h

end Tuple

/-! ### Change of basis -/

omit [Finite ι] [Fintype κ] [DecidableEq κ] in
/-- The entries in each copy belong to the field used for the small vector. -/
theorem copyMatrix_mem_sup (ha : a < 0) (hE : E ≤ S.sector a b {0}) {n : ℕ}
    {σ : Fin n → ℚ ↪o ℚ} (hσ : IsCopies b P σ)
    (hY : ∀ s i, Y s i ∈ E ⊔ S.sector a b P) (j s i) :
    S.copyMatrix Y σ j s i ∈ E ⊔ S.sector a b (copiesOf P σ) :=
  shift_mem_sup ha hE (hσ.fix j) (fun p hp => Finset.mem_biUnion.2
    ⟨j, Finset.mem_univ _, Finset.mem_map.2 ⟨p, hp, rfl⟩⟩) (hY s i)

/-- Transfer a small vector through a change of basis in each copy. The determinant of the
change of basis contributes zero to the height of the minors by the product formula. -/
theorem HasSmall.of_mul_right (ha : a < 0) (hE : E ≤ S.sector a b {0})
    (hdet : ∃ f, (Y.submatrix f id).det ≠ 0) {ω : ι → (S.L → ℝ) → ℝ}
    (hω : ∀ s, IsHeightFn R (ω s)) {g : Matrix κ κ S.L}
    (hg : ∀ s i, g s i ∈ E ⊔ S.sector a b P) (hg' : g.det ≠ 0)
    (h : HasSmall R a b E P C (Y * g) ω) : HasSmall R a b E P C Y ω := by
  intro η hη
  obtain ⟨n, σ, x, hn, hσ, hx, hxE, hle⟩ := h η hη
  have h0 : ∃ f, (g.submatrix f id).det ≠ 0 := ⟨id, hg'⟩
  have hx' := tpow_mulVec_ne_zero (exists_minor_copyMatrix h0 σ) hx
  refine ⟨n, σ, tpow (S.copyMatrix g σ) *ᵥ x, hn, hσ, hx', ?_, ?_⟩
  · intro i
    refine sum_mem fun k _ => mul_mem ?_ (hxE k)
    change tpow (S.copyMatrix g σ) i k ∈ _
    rw [tpow_apply]
    exact prod_mem fun j _ => copyMatrix_mem_sup ha hE hσ hg j (i j) (k j)
  · obtain ⟨f, hf⟩ := hdet
    have hd (w : R.Ω) : Real.log (wminor (R.abv w) (Y * g) ω) =
        Real.log (wminor (R.abv w) Y ω) + Real.log (R.abv w g.det) := by
      rw [wminor_mul, Real.log_mul (wminor_pos _ hf).ne' ((R.abv w).pos hg').ne']
    have hcopy : tpow (S.copyMatrix (Y * g) σ) =
        tpow (S.copyMatrix Y σ) * tpow (S.copyMatrix g σ) := by
      rw [← tpow_mul]
      congr 1
      funext j
      exact Matrix.map_mul
    simp only [hcopy, wnorm_mul, hd] at hle
    rwa [integral_add (isHeightFn_log_wminor hω Y).integrable_abv
      (IsHeightFn.log g.det).integrable_abv, integral_log_abv_eq_zero R hg', add_zero] at hle

end P0160.System
