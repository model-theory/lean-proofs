module

public import Formalized.P0160.MainEstimate.Monomials
public import Formalized.P0160.MainEstimate.Nodes
public import Formalized.P0160.MainEstimate.Taylor
public import Formalized.P0160.MainEstimate.Words

/-!
# Estimates of a tensor product at one place

Let `Y j`, for `j < n`, be matrices with `r` columns over a field with an absolute value, and let
`y` be a vector with `r ^ n` coordinates. We estimate the entries of `(Y 0 ⊗ … ⊗ Y (n - 1)) y`.

* If the entries of the `Y j` are linear combinations of the same elements `x k`, then the estimate
  uses the values at copies of the `x k` (`P0160.nodes_tpow_dom`, see `P0160.nodes_dom`).
* If the coordinates of `y` with respect to the tensor products of adapted bases vanish for all
  unbalanced words, then the entries are close to the geometric mean (`P0160.balanced_dom`).

There is also the trivial estimate by the entries of the `Y j` (`P0160.trivial_dom`).
-/

@[expose] public section

open Matrix

namespace P0160

variable {L : Type*} [Field L] {K n m r : ℕ}

theorem map_monoCoeff {ι κ : Type*} (τ : L →+* L) (φ : Fin n → Fin K → Matrix ι κ L)
    (ν : Exponents K n) (s : Fin n → ι) (i : Fin n → κ) :
    τ (monoCoeff φ ν s i) = monoCoeff (fun j k => (φ j k).map τ) ν s i := by
  simp only [monoCoeff, Matrix.of_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · rw [map_prod]
    rfl
  · exact map_zero τ

/-- The monomials of degree `n`, numbered by natural numbers. -/
noncomputable def monomials (x : Fin K → L) (n : ℕ) : Fin (Fintype.card (Exponents K n)) → L :=
  fun i => monomialVal x ((Fintype.equivFin (Exponents K n)).symm i)

/-- **The estimate by the values at copies of the elements `x k`.** -/
theorem nodes_tpow_dom (v : AbsoluteValue L ℝ) (σ' : L →+* L) (x : Fin K → L)
    {φ : Fin n → Fin K → Matrix (Fin m) (Fin r) L} {Y : Fin n → Matrix (Fin m) (Fin r) L}
    (hY : ∀ j s i, Y j s i = ∑ k, x k * φ j k s i) {Γ W : (L → ℝ) → ℝ} {kn : ℕ}
    {u : Fin kn → L →+* L} (hu : ∀ l j k s i, u l (φ j k s i) = φ j k s i) {Ψ : Fin n → ℝ}
    (hφ : ∀ j k s i, v (σ' (φ j k s i)) ≤ Real.exp (Ψ j))
    (hΓ : archFactor v (r ^ n) * (archFactor v (K ^ n) * Real.exp (∑ j, Ψ j)) ≤
      Real.exp (Γ fun c => v (σ' c)))
    {y : (Fin n → Fin r) → L} {N' : ℝ} (hN0 : 0 ≤ N') (hN1 : ∀ i, v (y i) ≤ N')
    (hN2 : ∀ l s, v (∑ i, σ' (u l (tpow Y s i)) * y i) *
      Real.exp (-W fun c => v (σ' (u l c))) ≤ N') (s : Fin n → Fin m) :
    v (∑ i, σ' (tpow Y s i) * y i) ≤ archFactor v (Fintype.card (Exponents K n)) *
      Real.exp ((W fun c => v (σ' c)) + nodeGain (monomials x n) Γ W u fun c => v (σ' c)) * N' := by
  classical
  let e := Fintype.equivFin (Exponents K n)
  -- the coefficients of the monomials
  let h (ν : Exponents K n) : L := ∑ i, σ' (monoCoeff φ ν s i) * y i
  have hexp (τ : L →+* L) (hτ : ∀ ν i, τ (monoCoeff φ ν s i) = monoCoeff φ ν s i) :
      ∑ i, σ' (τ (tpow Y s i)) * y i = ∑ i, σ' (τ (monomials x n i)) * h (e.symm i) := by
    have hY' : Y = fun j => Matrix.of fun s i => ∑ k, x k * φ j k s i := by
      funext j
      ext s i
      exact hY j s i
    have h1 (i) : σ' (τ (tpow Y s i)) =
        ∑ ν, σ' (τ (monomialVal x ν)) * σ' (monoCoeff φ ν s i) := by
      rw [hY', tpow_eq_sum_monomials x φ, map_sum, map_sum]
      exact Finset.sum_congr rfl fun ν _ => by rw [map_mul, map_mul, hτ]
    simp only [h1, Finset.sum_mul, h, Finset.mul_sum]
    rw [Finset.sum_comm, ← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    exact mul_assoc _ _ _
  have huφ (l ν i) : u l (monoCoeff φ ν s i) = monoCoeff φ ν s i := by
    rw [map_monoCoeff]
    congr 1
    funext j k
    ext s i
    exact hu l j k s i
  have hh (ν) : v (h ν) ≤ Real.exp (Γ fun c => v (σ' c)) * N' := by
    have h1 (i) : v (σ' (monoCoeff φ ν s i)) ≤ archFactor v (K ^ n) * Real.exp (∑ j, Ψ j) := by
      rw [map_monoCoeff]
      exact abv_monoCoeff_le v (fun j k s i => hφ j k s i) ν s i
    have h2 := abv_dotProduct_le (v := v) (x := fun i => σ' (monoCoeff φ ν s i)) (y := y)
      (mul_nonneg (archFactor_nonneg _) (Real.exp_pos _).le) hN0 h1 hN1
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h2
    refine h2.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hΓ hN0
  have h1 := nodes_dom (Z := monomials x n) (Γ := Γ) (W := W) (u := u) v σ' fun i => h (e.symm i)
  have h2 := hexp (RingHom.id L) fun _ _ => rfl
  simp only [RingHom.id_apply] at h2
  rw [← h2] at h1
  have h3 : ⨆ s : Fin (Fintype.card (Exponents K n)) ⊕ Fin kn,
      Real.exp (nodeWeight Γ W u s fun c => v (σ' c)) *
        v (∑ i, σ' (nodeRow (monomials x n) u s i) * h (e.symm i)) ≤ N' := by
    refine Real.iSup_le (fun s' => ?_) hN0
    rcases s' with i | l
    · have h4 : ∑ i', σ' (nodeRow (monomials x n) u (.inl i) i') * h (e.symm i') =
          h (e.symm i) := by
        rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [nodeRow, hi']) (by simp)]
        simp [nodeRow]
      rw [h4]
      change Real.exp (-Γ fun c => v (σ' c)) * _ ≤ _
      refine (mul_le_mul_of_nonneg_left (hh _) (Real.exp_pos _).le).trans_eq ?_
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    · have h4 := hN2 l s
      rw [hexp (u l) (huφ l), mul_comm] at h4
      exact h4
  have h5 := h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3
    (Real.exp_pos _).le) (archFactor_nonneg _))
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h5
  refine h5.trans_eq ?_
  rw [Real.exp_add]
  ring

/-- **The estimate for vectors whose coordinates vanish for unbalanced words.** -/
theorem balanced_dom {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v) (hr : 0 < r)
    {Y : Fin n → Matrix (Fin m) (Fin r) L} {μ μ' : Fin n → Matrix (Fin r) (Fin r) L}
    (h1 : ∀ j, μ j * μ' j = 1) (hμ' : ∀ j i i', v (μ' j i i') ≤ 1) {β : Fin r → ℝ}
    (hβ : ∀ j s i, v ((Y j * μ j) s i) ≤ Real.exp (β i)) {B P ε : ℝ} (hB : ∀ i, -B ≤ β i)
    (hP : ∑ i, β i ≤ P) (hε : 0 ≤ ε) {y : (Fin n → Fin r) → L}
    (hy : ∀ l, ¬ IsBalanced ε l → (tpow μ' *ᵥ y) l = 0) {N' : ℝ} (hN0 : 0 ≤ N')
    (hN : ∀ i, v (y i) ≤ N') (s : Fin n → Fin m) :
    v ((tpow Y *ᵥ y) s) ≤ Real.exp (n * P / r + ε * n * (P + r * B)) * N' := by
  classical
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hYy : tpow Y *ᵥ y = tpow (fun j => Y j * μ j) *ᵥ (tpow μ' *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, ← tpow_mul]
    congr 2
    funext j
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [hYy]
  refine sum_le_of_isNonarchimedean hv _ (mul_nonneg (Real.exp_pos _).le hN0) fun l _ => ?_
  by_cases hl : IsBalanced ε l
  swap
  · rw [hy l hl, mul_zero, map_zero]
    exact mul_nonneg (Real.exp_pos _).le hN0
  rw [map_mul]
  refine mul_le_mul ?_ ?_ (v.nonneg _) (Real.exp_pos _).le
  · have h2 : v (tpow (fun j => Y j * μ j) s l) ≤ Real.exp (∑ j, β (l j)) := by
      rw [tpow_apply, map_prod, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ => hβ j _ _
    refine h2.trans (Real.exp_le_exp.2 ?_)
    have h3 := hl.sum_le (β := fun i => β i + B) fun i => by linarith [hB i]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h3
    have h4 : (n : ℝ) * ((∑ i, β i + r * B) / r) = n * (∑ i, β i) / r + n * B := by
      field_simp
    rw [h4] at h3
    have h5 : (n : ℝ) * (∑ i, β i) / r ≤ n * P / r := by gcongr
    have h6 : ε * n * (∑ i, β i + r * B) ≤ ε * n * (P + r * B) := by gcongr
    linarith
  · refine sum_le_of_isNonarchimedean hv _ hN0 fun i _ => ?_
    change v (tpow μ' l i * y i) ≤ N'
    rw [map_mul]
    refine (mul_le_mul ?_ (hN i) (v.nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [tpow_apply, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun j _ => hμ' j _ _

/-- The trivial estimate. -/
theorem trivial_dom {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {Y : Fin n → Matrix (Fin m) (Fin r) L} {A : Fin n → ℝ}
    (hA : ∀ j s i, v (Y j s i) ≤ Real.exp (A j)) {y : (Fin n → Fin r) → L} {N' : ℝ}
    (hN0 : 0 ≤ N') (hN : ∀ i, v (y i) ≤ N') (s : Fin n → Fin m) :
    v ((tpow Y *ᵥ y) s) ≤ Real.exp (∑ j, A j) * N' := by
  refine sum_le_of_isNonarchimedean hv _ (mul_nonneg (Real.exp_pos _).le hN0) fun i _ => ?_
  change v (tpow Y s i * y i) ≤ _
  rw [map_mul]
  refine mul_le_mul ?_ (hN i) (v.nonneg _) (Real.exp_pos _).le
  rw [tpow_apply, map_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ => hA j _ _

end P0160
