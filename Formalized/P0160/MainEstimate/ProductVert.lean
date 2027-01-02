module

public import Formalized.P0160.MainEstimate.Vertical

/-!
# The volume for a product of copies, of which only one is active

Let `Y j`, for `j < n`, be matrices of polynomials on a curve, and let `v` be an absolute value that
is not Archimedean. Suppose that the coefficients of `Y j` have absolute values of at most `1` for
all `j` except for `j₀`. We consider the tensor product of the `Y j` and the matrix `Z` of the
multiplication by it, with the identity matrix and other integral rows. Then the largest minor of
`Z` is at most the largest minor of the corresponding matrix for `Y j₀` alone, raised to the number
of the words in the other letters (`P0160.wminor_le_of_active`).
-/

@[expose] public section

open Polynomial Matrix

namespace P0160

variable {L : Type*} [Field L]

/-- The tensor product of matrices of polynomials. -/
noncomputable def prodMatrix {n : ℕ} {S₀ R₀ : Type}
    (Y : Fin n → Matrix S₀ R₀ (Polynomial (Polynomial L))) :
    Matrix (Fin n → S₀) (Fin n → R₀) (Polynomial (Polynomial L)) :=
  Matrix.of fun s i => ∏ j, Y j (s j) (i j)

/-- The matrix of the multiplication by `Y` together with the identity matrix. -/
noncomputable def vertOne {S₀ I : Type} [DecidableEq I] (G : Polynomial (Polynomial L))
    (Y : Matrix S₀ I (Polynomial (Polynomial L))) (D D' : ℕ) :
    Matrix ((S₀ × (Fin D' × Fin G.natDegree)) ⊕ ((Fin D × Fin G.natDegree) × I))
      ((Fin D × Fin G.natDegree) × I) L :=
  fromRows (vertMatrix G Y D D') 1

section Reindex

variable {𝕜 : Type*} [Field 𝕜] {ι κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
  [DecidableEq κ']

/-- The largest minor does not change if the columns are renumbered. -/
theorem wminor_submatrix_equiv (v : AbsoluteValue 𝕜 ℝ) (Z : Matrix ι κ 𝕜)
    (ω : ι → (𝕜 → ℝ) → ℝ) (e : κ' ≃ κ) : wminor v (Z.submatrix id e) ω = wminor v Z ω := by
  refine (Equiv.arrowCongr e (Equiv.refl ι)).iSup_congr fun f => ?_
  congr 1
  · congr 1
    rw [← det_submatrix_equiv_self e]
    congr 1
    ext i j
    simp
  · congr 1
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by simp

/-- If all entries of a matrix are integral, then the minors are integral. -/
theorem wminor_le_one {v : AbsoluteValue 𝕜 ℝ} (hv : IsNonarchimedean v) {Z : Matrix ι κ 𝕜}
    {ω : ι → (𝕜 → ℝ) → ℝ} (h : ∀ s p, v (Z s p) * Real.exp (ω s v) ≤ 1) : wminor v Z ω ≤ 1 := by
  have h1 := wminor_mul_le (v := v) (Z := Z) (ω := ω) (g := 1) (B := fun _ => 1)
    (fun _ => zero_le_one) fun s p => by
      rw [Matrix.mul_one]
      exact h s p
  simpa [archFactor_of_isNonarchimedean hv] using h1

end Reindex

section Active

variable {v : AbsoluteValue L ℝ} {G : Polynomial (Polynomial L)} {n r : ℕ} {S₀ : Type} [Finite S₀]

/-- The coefficients of the remainder of a combination of the columns of `Y * mono k`. -/
theorem abv_coeff_modByMonic_le (hG : G.Monic) {Y : Matrix S₀ (Fin r) (Polynomial (Polynomial L))}
    {D D' : ℕ} (hD' : ∀ s i (k : Fin D × Fin G.natDegree) l,
      ((Y s i * mono (↑k.1, ↑k.2) %ₘ G).coeff l).natDegree < D')
    (y : (Fin D × Fin G.natDegree) × Fin r → L) (s : S₀) (i l : ℕ) :
    v ((((∑ p, Polynomial.C (Polynomial.C (y p)) * (Y s p.2 * mono (↑p.1.1, ↑p.1.2))) %ₘ G).coeff
      l).coeff i) ≤ ⨆ t, v ((vertOne G Y D D' *ᵥ y) t) := by
  have h0 : 0 ≤ ⨆ t, v ((vertOne G Y D D' *ᵥ y) t) :=
    Real.iSup_nonneg fun _ => v.nonneg _
  by_cases hl : l < G.natDegree
  · have h1 : (((∑ p, Polynomial.C (Polynomial.C (y p)) * (Y s p.2 * mono (↑p.1.1, ↑p.1.2))) %ₘ
        G).coeff l).coeff i = ∑ p, y p * redCoeff G (Y s p.2 * mono (↑p.1.1, ↑p.1.2)) (i, l) := by
      have h2 := redCoeff_sum G Finset.univ (fun p : (Fin D × Fin G.natDegree) × Fin r =>
        Polynomial.C (Polynomial.C (y p)) * (Y s p.2 * mono (↑p.1.1, ↑p.1.2))) (i, l)
      refine h2.trans (Finset.sum_congr rfl fun p _ => ?_)
      rw [redCoeff_C_mul]
    rw [h1]
    by_cases hi : i < D'
    · have h2 := le_iSup_of_finite (fun t => v ((vertOne G Y D D' *ᵥ y) t))
        (.inl (s, (⟨i, hi⟩, ⟨l, hl⟩)))
      refine le_trans (le_of_eq ?_) h2
      congr 1
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    · rw [Finset.sum_eq_zero fun p _ => ?_, map_zero]
      · exact h0
      · rw [redCoeff, Polynomial.coeff_eq_zero_of_natDegree_lt ((hD' s p.2 p.1 l).trans_le
          (not_lt.1 hi)), mul_zero]
  · have h1 := Polynomial.coeff_eq_zero_of_degree_lt (n := l)
      ((Polynomial.degree_modByMonic_lt (∑ p, Polynomial.C (Polynomial.C (y p)) *
        (Y s p.2 * mono (↑p.1.1, ↑p.1.2))) hG).trans_le (by
          rw [Polynomial.degree_eq_natDegree hG.ne_zero]
          exact_mod_cast not_lt.1 hl))
    rw [h1, Polynomial.coeff_zero, map_zero]
    exact h0

/-- **One active copy.** See the explanation at the head of the file. -/
theorem wminor_le_of_active (hv : IsNonarchimedean v) (hG : G.Monic)
    (hGv : ∀ i j, v ((G.coeff j).coeff i) ≤ 1)
    {Y : Fin n → Matrix S₀ (Fin r) (Polynomial (Polynomial L))} {j₀ : Fin n}
    (hY : ∀ j ≠ j₀, ∀ s i k l, v (((Y j s i).coeff l).coeff k) ≤ 1) {D D' D'' : ℕ}
    (hD' : ∀ s i (k : Fin D × Fin G.natDegree) l,
      ((Y j₀ s i * mono (↑k.1, ↑k.2) %ₘ G).coeff l).natDegree < D') {ρ : Type*}
    {Z : Matrix ρ ((Fin D × Fin G.natDegree) × (Fin n → Fin r)) L} {ω : ρ → (L → ℝ) → ℝ}
    (hZ : ∀ s, (∃ s', Z s = vertMatrix G (prodMatrix Y) D D'' s' ∧ ω s v ≤ 0) ∨
      ∀ p, v (Z s p) * Real.exp (ω s v) ≤ 1) :
    wminor v Z ω ≤ maxMinor v (vertOne G (Y j₀) D D') ^ r ^ (n - 1) := by
  classical
  let J := {j : Fin n // j ≠ j₀} → Fin r
  let e₀ : (Fin r × J) ≃ (Fin n → Fin r) := (Equiv.funSplitAt j₀ (Fin r)).symm
  let E : ((Fin D × Fin G.natDegree) × Fin r) × J ≃
      (Fin D × Fin G.natDegree) × (Fin n → Fin r) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) e₀)
  have he₁ (c : Fin r) (i' : J) : e₀ (c, i') j₀ = c :=
    congrArg Prod.fst ((Equiv.funSplitAt j₀ (Fin r)).apply_symm_apply (c, i'))
  have he₂ (c : Fin r) (i' : J) (j : {j : Fin n // j ≠ j₀}) : e₀ (c, i') j = i' j :=
    congrFun (congrArg Prod.snd ((Equiv.funSplitAt j₀ (Fin r)).apply_symm_apply (c, i'))) j
  have hcard : Fintype.card J = r ^ (n - 1) := by
    simp only [J, Fintype.card_fun, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [← wminor_submatrix_equiv v Z ω E, ← hcard]
  refine wminor_le_pow hv ⟨Sum.inr, ?_⟩ fun i' y s => ?_
  · have h1 : (vertOne G (Y j₀) D D').submatrix Sum.inr id = 1 := by
      ext i j
      simp [vertOne]
    rw [h1, det_one]
    exact one_ne_zero
  set N := ⨆ t, v ((vertOne G (Y j₀) D D' *ᵥ y) t) with hN
  have hN0 : 0 ≤ N := Real.iSup_nonneg fun _ => v.nonneg _
  have hyN (p) : v (y p) ≤ N := by
    have h1 := le_iSup_of_finite (fun t => v ((vertOne G (Y j₀) D D' *ᵥ y) t)) (.inr p)
    have h2 : (vertOne G (Y j₀) D D' *ᵥ y) (.inr p) = y p := by
      rw [vertOne, Matrix.fromRows_mulVec, Matrix.one_mulVec]
      rfl
    rwa [h2] at h1
  rcases hZ s with ⟨⟨s', ν⟩, hs, hω⟩ | hs
  · -- the rows of the multiplication
    let Q : Polynomial (Polynomial L) := ∏ j : {j : Fin n // j ≠ j₀}, Y j (s' j) (i' j)
    let P : Polynomial (Polynomial L) := ∑ p : (Fin D × Fin G.natDegree) × Fin r,
      Polynomial.C (Polynomial.C (y p)) * (Y j₀ (s' j₀) p.2 * mono (↑p.1.1, ↑p.1.2))
    have h1 : ∑ p, Z.submatrix id E s (p, i') * y p = redCoeff G (Q * (P %ₘ G)) (↑ν.1, ↑ν.2) := by
      rw [redCoeff_mul_modByMonic hG, Finset.mul_sum, redCoeff_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h2 : prodMatrix Y s' (e₀ (p.2, i')) = Y j₀ (s' j₀) p.2 * Q := by
        rw [prodMatrix, Matrix.of_apply, Fintype.prod_eq_mul_prod_subtype_ne _ j₀]
        rw [he₁]
        congr 1
        exact Finset.prod_congr rfl fun j _ => by rw [he₂]
      have h3 : Z.submatrix id E s (p, i') =
          redCoeff G (prodMatrix Y s' (e₀ (p.2, i')) * mono (↑p.1.1, ↑p.1.2)) (↑ν.1, ↑ν.2) := by
        change Z s (E (p, i')) = _
        rw [hs]
        rfl
      rw [h3, h2, mul_left_comm, redCoeff_C_mul, mul_comm (y p)]
      congr 2
      ring
    have hQ (i l) : v ((Q.coeff l).coeff i) ≤ 1 := by
      have h2 : Q ∈ polyRing (integralSubring hv) :=
        prod_mem fun j _ => fun k l => hY j j.2 _ _ k l
      exact h2 i l
    rw [h1]
    have h2 : v (redCoeff G (Q * (P %ₘ G)) (↑ν.1, ↑ν.2)) ≤ N := by
      refine abv_redCoeff_le hv hG hGv (fun i l => ?_) _
      have h3 := abv_coeff_mul_le hv zero_le_one hN0 hQ
        (abv_coeff_modByMonic_le hG hD' y (s' j₀)) i l
      rwa [one_mul] at h3
    exact (mul_le_mul h2 (Real.exp_le_one_iff.2 hω) (Real.exp_pos _).le hN0).trans_eq (mul_one N)
  · -- the integral rows
    have h1 : v (∑ p, Z.submatrix id E s (p, i') * y p) ≤ N / Real.exp (ω s v) := by
      refine sum_le_of_isNonarchimedean hv _ (div_nonneg hN0 (Real.exp_pos _).le) fun p _ => ?_
      rw [map_mul, le_div_iff₀ (Real.exp_pos _)]
      calc v (Z.submatrix id E s (p, i')) * v (y p) * Real.exp (ω s v)
          = v (Z s (E (p, i'))) * Real.exp (ω s v) * v (y p) := by
            rw [submatrix_apply, id]
            ring
        _ ≤ 1 * N := mul_le_mul (hs _) (hyN p) (v.nonneg _) zero_le_one
        _ = N := one_mul N
    rwa [le_div_iff₀ (Real.exp_pos _)] at h1

end Active

end P0160
