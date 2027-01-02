module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Tensor products of matrices and domination of linear forms

* `P0160.tpow Y`: the tensor product of the matrices `Y j`, for `j < n`. Its rows and columns are
  the words of length `n` in the rows and columns of the `Y j`.
* `P0160.Dom v c ω Z ω' W`: the linear forms that are given by the rows of `Z`, with the weights
  `ω`, are bounded by `c` times the largest one of the linear forms that are given by the rows of
  `W`, with the weights `ω'`, for the absolute value `v`.

If the matrices `Z j` are dominated by the matrices `W j`, then the tensor product of the `Z j` is
dominated by the tensor product of the `W j`, and the constants are multiplied
(`P0160.Dom.tpow`).
-/

@[expose] public section

open Matrix

namespace P0160

variable {L : Type*} [Field L] {ι ι' κ : Type*}

/-- The tensor product of finitely many matrices. -/
def tpow {n : ℕ} (Y : Fin n → Matrix ι κ L) : Matrix (Fin n → ι) (Fin n → κ) L :=
  Matrix.of fun s i => ∏ j, Y j (s j) (i j)

theorem tpow_apply {n : ℕ} (Y : Fin n → Matrix ι κ L) (s : Fin n → ι) (i : Fin n → κ) :
    tpow Y s i = ∏ j, Y j (s j) (i j) := rfl

theorem tpow_mul [Fintype ι'] {n : ℕ} (Y : Fin n → Matrix ι ι' L) (Z : Fin n → Matrix ι' κ L) :
    tpow (fun j => Y j * Z j) = tpow Y * tpow Z := by
  classical
  ext s i
  rw [tpow_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, tpow_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum fun j k => Y j (s j) k * Z j k (i j)

theorem tpow_one [DecidableEq κ] {n : ℕ} :
    tpow (fun _ : Fin n => (1 : Matrix κ κ L)) = 1 := by
  ext s i
  rw [tpow_apply, Matrix.one_apply]
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, funext_iff,
    Finset.mem_univ, true_imp_iff]

theorem tpow_map {n : ℕ} (Y : Fin n → Matrix ι κ L) (τ : L →+* L) :
    (tpow Y).map τ = tpow fun j => (Y j).map τ := by
  ext s i
  simp [tpow_apply]

/-- The value of the tensor product at a vector, where the first factor is applied last. -/
theorem tpow_mulVec_cons [Fintype κ] {n : ℕ} (Y : Fin (n + 1) → Matrix ι κ L)
    (x : (Fin (n + 1) → κ) → L) (s : Fin (n + 1) → ι) :
    (tpow Y *ᵥ x) s = (Y 0 *ᵥ fun i₀ =>
      (tpow (fun j => Y j.succ) *ᵥ fun i => x (Fin.cons i₀ i)) (Fin.tail s)) (s 0) := by
  simp only [Matrix.mulVec, dotProduct, tpow_apply, Fin.prod_univ_succ, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.consEquiv fun _ => κ) _ _ fun p => ?_).symm
  simp [Fin.consEquiv, Fin.tail, mul_assoc]

/-- The value of the tensor product at a vector, where the first factor is applied first. -/
theorem tpow_mulVec_cons' [Fintype κ] {n : ℕ} (Y : Fin (n + 1) → Matrix ι κ L)
    (x : (Fin (n + 1) → κ) → L) (s : Fin (n + 1) → ι) :
    (tpow Y *ᵥ x) s = (tpow (fun j => Y j.succ) *ᵥ fun i =>
      (Y 0 *ᵥ fun i₀ => x (Fin.cons i₀ i)) (s 0)) (Fin.tail s) := by
  rw [tpow_mulVec_cons]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The linear forms of `Z`, with the weights `ω`, are dominated by `c` times the linear forms of
`W`, with the weights `ω'`. -/
def Dom [Fintype κ] (v : AbsoluteValue L ℝ) (c : ℝ) (ω : ι → ℝ) (Z : Matrix ι κ L) (ω' : ι' → ℝ)
    (W : Matrix ι' κ L) : Prop :=
  ∀ (x : κ → L) (s : ι), ω s * v ((Z *ᵥ x) s) ≤ c * ⨆ ρ, ω' ρ * v ((W *ᵥ x) ρ)

/-- **Domination of tensor products.** -/
theorem Dom.tpow [Fintype κ] [Finite ι'] {v : AbsoluteValue L ℝ} : ∀ {n : ℕ} {c : Fin n → ℝ}
    {ω : Fin n → ι → ℝ} {Z : Fin n → Matrix ι κ L} {ω' : Fin n → ι' → ℝ}
    {W : Fin n → Matrix ι' κ L}, (∀ j, 0 ≤ c j) → (∀ j s, 0 ≤ ω j s) → (∀ j s, 0 ≤ ω' j s) →
      (∀ j, Dom v (c j) (ω j) (Z j) (ω' j) (W j)) → Dom v (∏ j, c j)
        (fun s => ∏ j, ω j (s j)) (tpow Z) (fun s => ∏ j, ω' j (s j)) (tpow W) := by
  intro n
  induction n with
  | zero =>
    intro c ω Z ω' W _ _ _ _ x s
    have h (A : Fin 0 → Matrix ι κ L) (s) : (P0160.tpow A *ᵥ x) s = ∑ i, x i := by
      simp [Matrix.mulVec, dotProduct, tpow_apply]
    have h' (A : Fin 0 → Matrix ι' κ L) (s) : (P0160.tpow A *ᵥ x) s = ∑ i, x i := by
      simp [Matrix.mulVec, dotProduct, tpow_apply]
    simp [h, h']
  | succ n ih =>
    intro c ω Z ω' W hc hω hω' hd x s
    rw [tpow_mulVec_cons]
    have h1 := hd 0 (fun i₀ => (P0160.tpow (fun j => Z j.succ) *ᵥ
      fun i => x (Fin.cons i₀ i)) (Fin.tail s)) (s 0)
    have h2 (ρ₀ : ι') : (∏ j : Fin n, ω j.succ (s j.succ)) * (ω' 0 ρ₀ * v ((W 0 *ᵥ fun i₀ =>
        (P0160.tpow (fun j => Z j.succ) *ᵥ fun i => x (Fin.cons i₀ i)) (Fin.tail s)) ρ₀)) ≤
        (∏ j : Fin n, c j.succ) * ⨆ ρ, (∏ j, ω' j (ρ j)) * v ((P0160.tpow W *ᵥ x) ρ) := by
      have h3 : (W 0 *ᵥ fun i₀ => (P0160.tpow (fun j => Z j.succ) *ᵥ
          fun i => x (Fin.cons i₀ i)) (Fin.tail s)) ρ₀ =
          (P0160.tpow (fun j => Z j.succ) *ᵥ fun i =>
            (W 0 *ᵥ fun i₀ => x (Fin.cons i₀ i)) ρ₀) (Fin.tail s) := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have h4 := ih (fun j => hc j.succ) (fun j => hω j.succ) (fun j => hω' j.succ)
        (fun j => hd j.succ) (fun i => (W 0 *ᵥ fun i₀ => x (Fin.cons i₀ i)) ρ₀) (Fin.tail s)
      rw [h3, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left h4 (hω' 0 ρ₀)).trans ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun j _ => hc _)
      rw [Real.mul_iSup_of_nonneg (hω' 0 ρ₀)]
      rcases isEmpty_or_nonempty (Fin n → ι') with hE | hE
      · rw [Real.iSup_of_isEmpty]
        exact Real.iSup_nonneg fun ρ => mul_nonneg (Finset.prod_nonneg fun j _ => hω' _ _)
          (v.nonneg _)
      refine ciSup_le fun ρ => ?_
      have h5 := le_ciSup (Set.finite_range fun ρ : Fin (n + 1) → ι' =>
        (∏ j, ω' j (ρ j)) * v ((P0160.tpow W *ᵥ x) ρ)).bddAbove (Fin.cons (α := fun _ => ι') ρ₀ ρ)
      refine le_trans (le_of_eq ?_) h5
      simp only [tpow_mulVec_cons', Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Fin.tail_cons]
      ring
    beta_reduce
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ c]
    have h5 : 0 ≤ ∏ j : Fin n, ω j.succ (s j.succ) := Finset.prod_nonneg fun j _ => hω _ _
    calc ω 0 (s 0) * (∏ j : Fin n, ω j.succ (s j.succ)) * v _
        = (∏ j : Fin n, ω j.succ (s j.succ)) * (ω 0 (s 0) * v _) := by ring
      _ ≤ (∏ j : Fin n, ω j.succ (s j.succ)) * (c 0 * ⨆ ρ₀, _) := mul_le_mul_of_nonneg_left h1 h5
      _ = c 0 * ⨆ ρ₀, (∏ j : Fin n, ω j.succ (s j.succ)) * _ := by
          rw [← Real.mul_iSup_of_nonneg h5]
          ring
      _ ≤ c 0 * ((∏ j : Fin n, c j.succ) * ⨆ ρ, (∏ j, ω' j (ρ j)) * v ((P0160.tpow W *ᵥ x) ρ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (hc 0)
          rcases isEmpty_or_nonempty ι' with hE | hE
          · rw [Real.iSup_of_isEmpty]
            exact mul_nonneg (Finset.prod_nonneg fun j _ => hc _) (Real.iSup_nonneg fun ρ =>
              mul_nonneg (Finset.prod_nonneg fun j _ => hω' _ _) (v.nonneg _))
          · exact ciSup_le h2
      _ = _ := by ring

end P0160
