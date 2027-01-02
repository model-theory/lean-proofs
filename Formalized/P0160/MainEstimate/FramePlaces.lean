module

public import Formalized.P0160.MainEstimate.GaussBound
public import Formalized.P0160.MainEstimate.SmallVectorsTransport
import Mathlib.NumberTheory.NumberField.Ostrowski

/-!
# Integral frames at two kinds of places

A left inverse bounded by one gives a lower bound on maximal minors. At the Gauss places
we allow the entries of the inverse to be larger. A tuple of multipliers dominating these
entries restores the lower bound for the norm.
-/

@[expose] public section

open Matrix

universe w

namespace P0160

section LeftInverse

variable {L : Type*} [Field L] {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {X : Matrix ι κ L} {Z : Matrix κ ι L} {v : AbsoluteValue L ℝ}

/-- A bound on a left inverse gives a lower bound for the norm. -/
theorem abv_le_of_left_inverse (hv : IsNonarchimedean v) (hZX : Z * X = 1)
    {B : ℝ} (hB : 0 ≤ B) (hZ : ∀ i s, v (Z i s) ≤ B) (y : κ → L) (i : κ) :
    v (y i) ≤ B * ⨆ s, v ((X *ᵥ y) s) := by
  have h : Z *ᵥ (X *ᵥ y) = y := by rw [mulVec_mulVec, hZX, one_mulVec]
  conv_lhs => rw [← h]
  refine sum_le_of_isNonarchimedean hv _
    (mul_nonneg hB (Real.iSup_nonneg fun _ => v.nonneg _)) fun s _ => ?_
  rw [map_mul]
  exact mul_le_mul (hZ _ _) (le_iSup_of_finite (fun s => v ((X *ᵥ y) s)) s) (v.nonneg _) hB

/-- Expand the rows with the bounding tuple and change their indices. -/
def expandRows {μ : Type*} (e : ι × α ≃ μ) (c : α → L) (X : Matrix ι κ L) : Matrix μ κ L :=
  (Matrix.of fun (p : ι × α) i => c p.2 * X p.1 i).submatrix e.symm id

omit [Fintype ι] [DecidableEq κ] in
theorem expandRows_mulVec {μ : Type*} (e : ι × α ≃ μ) (c : α → L) (X : Matrix ι κ L)
    (y : κ → L) (s : ι) (q : α) :
    (expandRows e c X *ᵥ y) (e (s, q)) = c q * (X *ᵥ y) s := by
  simp [expandRows, mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- A tuple dominating the entries of the inverse gives a matrix whose norm dominates the
maximum norm. -/
theorem norm_expandRows {μ : Type*} [Finite μ] [Finite α] (e : ι × α ≃ μ) (c : α → L)
    (hv : IsNonarchimedean v) (hZX : Z * X = 1) (hZ : ∀ i s, v (Z i s) ≤ ⨆ q, v (c q))
    (y : κ → L) (i : κ) : v (y i) ≤ ⨆ s, v ((expandRows e c X *ᵥ y) s) := by
  refine (abv_le_of_left_inverse hv hZX (Real.iSup_nonneg fun _ => v.nonneg _) hZ y i).trans ?_
  rw [mul_comm, iSup_mul_iSup (fun _ => v.nonneg _) fun _ => v.nonneg _]
  refine Real.iSup_le (fun p => ?_) (Real.iSup_nonneg fun _ => v.nonneg _)
  refine le_trans ?_ (le_iSup_of_finite (fun s => v ((expandRows e c X *ᵥ y) s)) (e p))
  rw [expandRows_mulVec, map_mul, mul_comm]

/-- At places where the entries in the inverse are integral, the unmultiplied rows alone
give the required minor estimate. -/
theorem le_maxMinor_expandRows {μ : Type*} [Fintype μ] [Nonempty ι]
    (e : ι × α ≃ μ) {c : α → L} {q : α} (hq : c q = 1) (d : L)
    (hv : IsNonarchimedean v) (hZX : Z * X = 1) (hZ : ∀ i s, v (Z i s) ≤ 1) :
    v d ^ Fintype.card κ ≤ maxMinor v (expandRows e c (d • X)) := by
  refine pow_le_maxMinor hv (v.nonneg _) fun y _ ⟨i, hi⟩ => ?_
  obtain ⟨s, hs⟩ := exists_iSup_eq fun s => v ((X *ᵥ y) s)
  have h := abv_le_of_left_inverse hv hZX zero_le_one hZ y i
  rw [one_mul, hi, hs] at h
  refine ⟨e (s, q), ?_⟩
  rw [expandRows_mulVec, hq, one_mul, smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul]
  exact le_mul_of_one_le_right (v.nonneg _) h

omit [Fintype ι] in
/-- Choose the row of multiplier `1` for each row of a nonzero minor. -/
theorem exists_minor_expandRows {μ : Type*} (e : ι × α ≃ μ) {c : α → L}
    {q : α} (hq : c q = 1) (hX : ∃ f, (X.submatrix f id).det ≠ 0) :
    ∃ f, ((expandRows e c X).submatrix f id).det ≠ 0 := by
  obtain ⟨f, hf⟩ := hX
  have h : (expandRows e c X).submatrix (fun i => e (f i, q)) id = X.submatrix f id := by
    ext i j
    simp [expandRows, hq]
  exact ⟨_, by rw [h]; exact hf⟩

end LeftInverse

namespace System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {R : S.H.Repr}
  {u : R.Ω} {F : Subfield S.L} {t : S.L}

/-- At a place trivial on the coefficient field and bounded on `t`, every element integral
over `F[t]` has absolute value at most one. -/
theorem abv_le_one_of_integral (hv : IsNonarchimedean (R.abv u)) (hF : TrivialOn R F u)
    (ht : R.abv u t ≤ 1) {x : S.L} (hx : IsIntegral (Algebra.adjoin F {t}) x) :
    R.abv u x ≤ 1 := by
  refine hv.apply_le_one_of_isIntegral (fun y => ?_) hx
  change R.abv u (y : S.L) ≤ 1
  refine Algebra.adjoin_induction (p := fun z _ => R.abv u z ≤ 1) ?_ ?_ ?_ ?_ y.property
  · rintro _ rfl
    exact ht
  · exact fun c => TrivOn.abv_le_one (v := R.abv u) (E := F) hF c.property
  · exact fun x y _ _ hx hy => (hv x y).trans (max_le hx hy)
  · intro x y _ _ hx hy
    rw [map_mul]
    exact (mul_le_of_le_one_left ((R.abv u).nonneg _) hx).trans hy

end System

end P0160
