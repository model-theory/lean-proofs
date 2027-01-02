module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Adapted bases for a matrix over a field with a non-Archimedean absolute value

Let `v` be an absolute value of a field that is not Archimedean. A matrix is *integral* if all its
entries have an absolute value of at most `1`. For every matrix `Y` with `r` columns there is an
invertible matrix `μ` such that `μ` and its inverse are integral, and every column of `Y * μ` has
an entry of maximal absolute value in a row `f j`, such that the columns behind it have the entry
`0` in this row (`P0160.exists_pivot`). In particular the product of the largest absolute values
of the columns of `Y * μ` is the absolute value of a minor of `Y`.
-/

@[expose] public section

namespace P0160

variable {𝕜 : Type*} [Field 𝕜] {v : AbsoluteValue 𝕜 ℝ}

/-- A matrix is integral for the absolute value `v` if all its entries have an absolute value of at
most `1`. -/
def IntMat {m n : Type*} (v : AbsoluteValue 𝕜 ℝ) (A : Matrix m n 𝕜) : Prop :=
  ∀ i j, v (A i j) ≤ 1

theorem sum_le_of_isNonarchimedean (hv : IsNonarchimedean v) {α : Type*} (s : Finset α) {x : α → 𝕜}
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, v (x i) ≤ M) : v (∑ i ∈ s, x i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv _ _).trans (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem map_mul_le_one {x y : 𝕜} (hx : v x ≤ 1) (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
  rw [map_mul]
  exact (mul_le_mul hx hy (v.nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem IntMat.mul (hv : IsNonarchimedean v) {l m n : Type*} [Fintype m] {A : Matrix l m 𝕜}
    {B : Matrix m n 𝕜} (hA : IntMat v A) (hB : IntMat v B) : IntMat v (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact sum_le_of_isNonarchimedean hv _ zero_le_one fun k _ => map_mul_le_one (hA i k) (hB k j)

theorem intMat_one {n : Type*} [DecidableEq n] : IntMat v (1 : Matrix n n 𝕜) := fun i j => by
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem IntMat.submatrix {l m n o : Type*} {A : Matrix m n 𝕜} (hA : IntMat v A) (f : l → m)
    (g : o → n) : IntMat v (A.submatrix f g) := fun i j => hA (f i) (g j)

theorem IntMat.det_le (hv : IsNonarchimedean v) {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : IntMat v A) : v A.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine sum_le_of_isNonarchimedean hv _ zero_le_one fun σ _ => ?_
  have h1 : v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = ∏ i, v (A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2
    · rw [h2, one_smul, map_prod]
    · rw [h2, Units.neg_smul, one_smul, AbsoluteValue.map_neg, map_prod]
  rw [h1]
  exact Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun i _ => hA _ _

/-- The determinant of an integral matrix with an integral inverse is a unit. -/
theorem IntMat.det_eq_one (hv : IsNonarchimedean v) {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n 𝕜} (hA : IntMat v A) (hB : IntMat v B) (h : A * B = 1) : v A.det = 1 := by
  refine le_antisymm (hA.det_le hv) ?_
  have h1 : v A.det * v B.det = 1 := by rw [← map_mul, ← Matrix.det_mul, h, Matrix.det_one, map_one]
  by_contra! h2
  have h3 := hB.det_le hv
  have h4 := v.nonneg A.det
  nlinarith [v.nonneg B.det]

/-- **Pivoting.** For every matrix `Y` there is an integral matrix `μ` with an integral inverse such
that in every column `j` of `Y * μ` the entry in the row `f j` has the largest absolute value, and
the columns behind `j` have the entry `0` in this row. -/
theorem exists_pivot (hv : IsNonarchimedean v) {m : Type*} [Finite m] [Nonempty m] :
    ∀ (r : ℕ) (Y : Matrix m (Fin r) 𝕜), ∃ (μ μ' : Matrix (Fin r) (Fin r) 𝕜) (f : Fin r → m),
      μ * μ' = 1 ∧ IntMat v μ ∧ IntMat v μ' ∧ (∀ s j, v ((Y * μ) s j) ≤ v ((Y * μ) (f j) j)) ∧
        ∀ i j, i < j → (Y * μ) (f i) j = 0 := by
  have := Fintype.ofFinite m
  intro r
  induction r with
  | zero =>
    exact fun Y => ⟨1, 1, fun j => j.elim0, by simp, intMat_one, intMat_one, fun _ j => j.elim0,
      fun i => i.elim0⟩
  | succ r ih =>
    intro Y
    obtain ⟨⟨s₀, j₀⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (m × Fin (r + 1)))
      (fun p => v (Y p.1 p.2)) ⟨(Classical.arbitrary m, 0), Finset.mem_univ _⟩
    replace hmax (s j) : v (Y s j) ≤ v (Y s₀ j₀) := hmax (s, j) (Finset.mem_univ _)
    let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 j₀
    have hσ : σ 0 = j₀ := Equiv.swap_apply_left _ _
    let c (k : Fin r) : 𝕜 := Y s₀ (σ k.succ) / Y s₀ j₀
    have hc (k) : v (c k) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ (hmax _ _) (v.nonneg _)
    have hc' (k) : c k * Y s₀ j₀ = Y s₀ (σ k.succ) := by
      by_cases h0 : Y s₀ j₀ = 0
      · have h1 := hmax s₀ (σ k.succ)
        rw [h0, map_zero] at h1
        rw [h0, mul_zero, v.eq_zero.1 (le_antisymm h1 (v.nonneg _))]
      · exact div_mul_cancel₀ _ h0
    obtain ⟨μ, μ', f, h1, h2, h3, h4, h5⟩ :=
      ih (Matrix.of fun s k => Y s (σ k.succ) - c k * Y s j₀)
    set Y₂ : Matrix m (Fin r) 𝕜 := Matrix.of fun s k => Y s (σ k.succ) - c k * Y s j₀ with hY₂
    let E : Matrix (Fin (r + 1)) (Fin (r + 1)) 𝕜 := Matrix.of
      (Fin.cons (Fin.cons 1 fun k => -∑ l, c l * μ l k) fun l => Fin.cons 0 (μ l))
    let E' : Matrix (Fin (r + 1)) (Fin (r + 1)) 𝕜 := Matrix.of
      (Fin.cons (Fin.cons 1 c) fun l => Fin.cons 0 (μ' l))
    have hEE' : E * E' = 1 := by
      have h6 (i k) : ∑ l, μ i l * μ' l k = (1 : Matrix _ _ 𝕜) i k := by
        rw [← h1, Matrix.mul_apply]
      ext i k
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k
      · simp [E, E']
      · have h7 : ∑ l, (∑ i, c i * μ i l) * μ' l k = c k := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          simp_rw [mul_assoc, ← Finset.mul_sum, h6, Matrix.one_apply]
          simp
        simp only [E, E', Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul,
          Finset.sum_neg_distrib, h7]
        rw [Matrix.one_apply_ne (Fin.succ_ne_zero k).symm, add_neg_cancel]
      · simp [E, E']
      · simp only [E, E', Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add, h6]
        simp [Matrix.one_apply]
    have hE : IntMat v E := fun i k => by
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k
      · simp [E]
      · simp only [E, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, AbsoluteValue.map_neg]
        exact sum_le_of_isNonarchimedean hv _ zero_le_one fun l _ => map_mul_le_one (hc l) (h2 _ _)
      · simp [E]
      · simpa [E] using h2 i k
    have hE' : IntMat v E' := fun i k => by
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k
      · simp [E']
      · simpa [E'] using hc k
      · simp [E']
      · simpa [E'] using h3 i k
    -- the columns of the new matrix
    let P : Matrix (Fin (r + 1)) (Fin (r + 1)) 𝕜 := (1 : Matrix _ _ 𝕜).submatrix id σ
    let P' : Matrix (Fin (r + 1)) (Fin (r + 1)) 𝕜 := (1 : Matrix _ _ 𝕜).submatrix σ id
    have hPP' : P * P' = 1 := by
      rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_id_id]
    have hYP (s k) : (Y * P) s k = Y s (σ k) := by
      simp [P, Matrix.mul_apply, Matrix.one_apply]
    have hcol₀ (s) : (Y * (P * E)) s 0 = Y s j₀ := by
      rw [← Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [E, hYP, hσ]
    have hcol (s k) : (Y * (P * E)) s (Fin.succ k) = (Y₂ * μ) s k := by
      have h6 : (Y * (P * E)) s (Fin.succ k) =
          (Y * P) s 0 * E 0 k.succ + ∑ l : Fin r, (Y * P) s l.succ * E l.succ k.succ := by
        rw [← Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
      rw [h6, hYP, hσ, Matrix.mul_apply]
      simp only [hYP, E, hY₂, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, sub_mul,
        Finset.sum_sub_distrib, mul_neg, Finset.mul_sum]
      rw [neg_add_eq_sub]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    have hrow (k) : (Y₂ * μ) s₀ k = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      simp only [hY₂, Matrix.of_apply, hc', sub_self, zero_mul]
    refine ⟨P * E, E' * P', Fin.cons s₀ f, ?_, (intMat_one.submatrix _ _).mul hv hE,
      hE'.mul hv (intMat_one.submatrix _ _), fun s j => ?_, fun i j hij => ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, hEE', Matrix.one_mul, hPP']
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [hcol₀, Fin.cons_zero, hcol₀]
        exact hmax s j₀
      · rw [hcol, Fin.cons_succ, hcol]
        exact h4 s j
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
      refine Fin.cases (fun _ => ?_) (fun i hij => ?_) i hij
      · rw [Fin.cons_zero, hcol, hrow]
      · rw [Fin.cons_succ, hcol]
        exact h5 i j (Fin.succ_lt_succ_iff.1 hij)

end P0160
