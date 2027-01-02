module

public import Formalized.P0160.MainEstimate.LocalBases
public import Formalized.P0160.MainEstimate.SmallVectors

/-!
# Estimates of the largest minor of a matrix

Let `v` be an absolute value of a field, and let `Z` be a matrix with columns in `κ` and with
weights `ω` for its rows. The largest minor `P0160.wminor v Z ω` of full size is a measure for the
volume of the norm `P0160.wnorm v Z ω`.

* If `g` is a square matrix and the column `c` of `Z * g`, with the weights, is bounded by `B c`,
  then the largest minor times `|det g|` is at most the product of the `B c`
  (`P0160.wminor_mul_le`).
* If the norm of `Z` is bounded on every one of finitely many blocks by the norm of a matrix `Z'`,
  then the largest minor of `Z` is at most a power of the largest minor of `Z'`, for absolute values
  that are not Archimedean (`P0160.wminor_le_pow`).
* If the norm is small on the vectors that satisfy few linear conditions, then the largest minor is
  small (`P0160.wminor_le_of_conditions`).
* If some columns are bounded, then they can be completed to a basis by vectors of the standard
  basis (`P0160.wminor_mul_maxMinor_le`), and isometries have large minors
  (`P0160.pow_le_maxMinor`).
* The minors of a product `Z * A` are bounded by the minors of the same size of `Z` and the columns
  of `A` (`P0160.wminor_mul_le_columns`). If `Z` contains the rows of the identity matrix, then the
  smaller minors are bounded by the minors of full size (`P0160.sub_minor_le`).
-/

@[expose] public section

open Matrix

namespace P0160

variable {𝕜 : Type*} [Field 𝕜] {v : AbsoluteValue 𝕜 ℝ} {ι ι' κ κ' : Type*} [Fintype κ]
  [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-- The largest minor of full size. -/
noncomputable def maxMinor (v : AbsoluteValue 𝕜 ℝ) (Z : Matrix ι κ 𝕜) : ℝ :=
  ⨆ f : κ → ι, v (Z.submatrix f id).det

theorem maxMinor_nonneg (Z : Matrix ι κ 𝕜) : 0 ≤ maxMinor v Z :=
  Real.iSup_nonneg fun _ => v.nonneg _

theorem le_maxMinor [Finite ι] (Z : Matrix ι κ 𝕜) (f : κ → ι) :
    v (Z.submatrix f id).det ≤ maxMinor v Z :=
  le_iSup_of_finite (fun f : κ → ι => v (Z.submatrix f id).det) f

theorem maxMinor_mul (Z : Matrix ι κ 𝕜) (g : Matrix κ κ 𝕜) :
    maxMinor v (Z * g) = maxMinor v Z * v g.det := by
  rw [maxMinor, maxMinor, Real.iSup_mul_of_nonneg (v.nonneg _)]
  refine iSup_congr fun f => ?_
  have h1 : (Z * g).submatrix f id = Z.submatrix f id * g := rfl
  rw [h1, det_mul, map_mul]

/-- Determinants with weights for the rows. -/
theorem abv_det_mul_le {A : Matrix κ κ 𝕜} {β B : κ → ℝ} (hβ : ∀ s, 0 ≤ β s)
    (h : ∀ s c, v (A s c) * β s ≤ B c) :
    v A.det * ∏ s, β s ≤ archFactor v (Fintype.card κ).factorial * ∏ c, B c := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k⟩⟩
  · rw [det_isEmpty, map_one, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_empty, mul_one,
      mul_one]
    exact one_le_archFactor (Nat.factorial_pos _)
  rcases (Finset.prod_nonneg fun s (_ : s ∈ Finset.univ) => hβ s).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact mul_nonneg (archFactor_nonneg _) (Finset.prod_nonneg fun c _ =>
      (mul_nonneg (v.nonneg _) (hβ k)).trans (h k c))
  have hB (c) : 0 ≤ B c := (mul_nonneg (v.nonneg _) (hβ k)).trans (h k c)
  have h1 : v A.det ≤ archFactor v (Finset.univ : Finset (Equiv.Perm κ)).card *
      ((∏ c, B c) / ∏ s, β s) := by
    rw [det_apply]
    refine abv_sum_le_archFactor _ (div_nonneg (Finset.prod_nonneg fun c _ => hB c) h0.le)
      fun σ _ => ?_
    have h2 : v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = ∏ i, v (A (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2
      · rw [h2, one_smul, map_prod]
      · rw [h2, Units.neg_smul, one_smul, AbsoluteValue.map_neg, map_prod]
    rw [h2, le_div_iff₀ h0, ← Equiv.prod_comp σ β, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (v.nonneg _) (hβ _)) fun i _ => h _ i
  rw [Finset.card_univ, Fintype.card_perm] at h1
  refine (mul_le_mul_of_nonneg_right h1 h0.le).trans_eq ?_
  rw [mul_assoc, div_mul_cancel₀ _ h0.ne']

/-- **Volumes and bases.** If the columns of `Z * g` are bounded by `B`, then the largest minor of
`Z`, multiplied by `|det g|`, is at most the product of the bounds. -/
theorem wminor_mul_le {Z : Matrix ι κ 𝕜} {ω : ι → (𝕜 → ℝ) → ℝ} {g : Matrix κ κ 𝕜} {B : κ → ℝ}
    (hB : ∀ c, 0 ≤ B c) (h : ∀ s c, v ((Z * g) s c) * Real.exp (ω s v) ≤ B c) :
    wminor v Z ω * v g.det ≤ archFactor v (Fintype.card κ).factorial * ∏ c, B c := by
  rw [← wminor_mul]
  refine Real.iSup_le (fun f => ?_) (mul_nonneg (archFactor_nonneg _)
    (Finset.prod_nonneg fun c _ => hB c))
  rw [Real.exp_sum]
  exact abv_det_mul_le (fun _ => (Real.exp_pos _).le) fun s c => h (f s) c

/-- Adapted bases for matrices with columns in an arbitrary finite type. -/
theorem HasLocalBases.exists_adapted (hv : HasLocalBases v) [Finite ι] {Z : Matrix ι κ 𝕜}
    (hZ : ∃ f : κ → ι, (Z.submatrix f id).det ≠ 0) :
    ∃ (μ μ' : Matrix κ κ 𝕜) (d : κ → ℝ), μ * μ' = 1 ∧ IntMat v μ ∧ IntMat v μ' ∧ v μ.det = 1 ∧
      (∀ c, 0 < d c) ∧ (∀ s c, v ((Z * μ) s c) ≤ d c) ∧
        (∀ M, (∀ s i, v (Z s i) ≤ M) → ∀ c, d c ≤ archFactor v (Fintype.card κ ^ 3) * M) ∧
          ∏ c, d c ≤ archFactor v (Fintype.card κ ^ Fintype.card κ) * maxMinor v Z := by
  have := Fintype.ofFinite ι
  let e₁ := Fintype.equivFin ι
  let e₂ := Fintype.equivFin κ
  obtain ⟨f, hf⟩ := hZ
  have hsub (f : κ → ι) : ((Z.submatrix e₁.symm e₂.symm).submatrix (e₁ ∘ f ∘ e₂.symm) id).det =
      (Z.submatrix f id).det := by
    have h1 : (Z.submatrix e₁.symm e₂.symm).submatrix (e₁ ∘ f ∘ e₂.symm) id =
        (Z.submatrix f id).submatrix e₂.symm e₂.symm := by
      ext i j
      simp
    rw [h1, det_submatrix_equiv_self]
  obtain ⟨μ, μ', d, f', h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv.adapted _ _
    (Z.submatrix e₁.symm e₂.symm) ⟨_, by rw [hsub f]; exact hf⟩
  refine ⟨μ.submatrix e₂ e₂, μ'.submatrix e₂ e₂, d ∘ e₂, ?_, fun i j => h2 _ _, fun i j => h3 _ _,
    ?_, fun c => h5 _, fun s c => ?_, fun M hM c => h7 M (fun s i => hM _ _) _, ?_⟩
  · rw [submatrix_mul_equiv, h1, submatrix_one_equiv]
  · rw [det_submatrix_equiv_self, h4]
  · have h9 := h6 (e₁ s) (e₂ c)
    have h10 : (Z * μ.submatrix e₂ e₂) s c = (Z.submatrix e₁.symm e₂.symm * μ) (e₁ s) (e₂ c) := by
      rw [Matrix.mul_apply, Matrix.mul_apply, ← e₂.sum_comp]
      simp
    rw [h10]
    exact h9
  · rw [show ∏ c, (d ∘ e₂) c = ∏ c, d c from e₂.prod_comp d]
    refine h8.trans (mul_le_mul_of_nonneg_left ?_ (archFactor_nonneg _))
    have h9 := hsub (e₁.symm ∘ f' ∘ e₂)
    have h10 : e₁ ∘ (e₁.symm ∘ f' ∘ e₂) ∘ e₂.symm = f' := by
      funext i
      simp
    rw [h10] at h9
    rw [h9]
    exact le_maxMinor Z _

/-- **Norms on direct sums.** If on every block the norm of `Z`, with the weights, is at most the
norm of `Z'`, then the largest minor of `Z` is at most a power of the largest minor of `Z'`. -/
theorem wminor_le_pow (hv : IsNonarchimedean v) {J : Type*} [Fintype J] [DecidableEq J] [Finite ι']
    {Z : Matrix ι (κ × J) 𝕜} {ω : ι → (𝕜 → ℝ) → ℝ} {Z' : Matrix ι' κ 𝕜}
    (hZ' : ∃ f : κ → ι', (Z'.submatrix f id).det ≠ 0) (h : ∀ (j : J) (y : κ → 𝕜) (s : ι),
      v (∑ k, Z s (k, j) * y k) * Real.exp (ω s v) ≤ ⨆ s', v ((Z' *ᵥ y) s')) :
    wminor v Z ω ≤ maxMinor v Z' ^ Fintype.card J := by
  obtain ⟨μ, -, d, -, -, -, h1, h2, h3, -, h4⟩ :=
    (hasLocalBases_of_isNonarchimedean hv).exists_adapted hZ'
  rw [archFactor_of_isNonarchimedean hv, one_mul] at h4
  have h5 := wminor_mul_le (v := v) (Z := Z) (ω := ω) (g := blockDiagonal fun _ : J => μ)
    (B := fun p => d p.1) (fun p => (h2 _).le) fun s p => by
      have h6 := h p.2 (fun k => μ k p.1) s
      have h7 : (Z * blockDiagonal fun _ : J => μ) s p = ∑ k, Z s (k, p.2) * μ k p.1 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single p.2 (fun j _ hj => by simp [blockDiagonal_apply, hj]) (by simp)]
        simp [blockDiagonal_apply]
      rw [h7]
      refine h6.trans (Real.iSup_le (fun s' => ?_) (h2 _).le)
      exact h3 s' p.1
  rw [det_blockDiagonal, map_prod, Finset.prod_congr rfl fun _ _ => h1, Finset.prod_const_one,
    mul_one, archFactor_of_isNonarchimedean hv, one_mul, Fintype.prod_prod_type_right] at h5
  refine h5.trans ?_
  simp only [Finset.prod_const, Finset.card_univ]
  exact pow_le_pow_left₀ (Finset.prod_nonneg fun c _ => (h2 c).le) h4 _

/-- Adapted bases for few linear conditions, for arbitrary finite types. -/
theorem HasLocalBases.exists_echelon (hv : HasLocalBases v) {β : Type*} [Fintype β]
    (B : Matrix β κ 𝕜) : ∃ (V : Matrix κ κ 𝕜) (T : Finset κ), IntMat v V ∧ v V.det = 1 ∧
      T.card ≤ Fintype.card β ∧ ∀ i, ∀ j ∉ T, (B * V) i j = 0 := by
  let e₁ := Fintype.equivFin β
  let e₂ := Fintype.equivFin κ
  obtain ⟨V, T, h1, h2, h3, h4⟩ := hv.echelon _ _ (B.submatrix e₁.symm e₂.symm)
  refine ⟨V.submatrix e₂ e₂, T.map e₂.symm.toEmbedding, fun i j => h1 _ _, ?_, by simpa using h3,
    fun i j hj => ?_⟩
  · rw [det_submatrix_equiv_self, h2]
  · have h5 := h4 (e₁ i) (e₂ j) fun h => hj (Finset.mem_map.2 ⟨e₂ j, h, by simp⟩)
    rw [Matrix.mul_apply] at h5 ⊢
    rw [← h5, ← e₂.sum_comp]
    simp

/-- **Few linear conditions.** Suppose that on every block the norm of `Z`, with the weights, is at
most `a * exp A₁` on the vectors with coordinates of absolute value at most `1` that satisfy the
linear conditions `B`, and that all entries are at most `exp A₂`. Then the contribution of `A₂` to
the largest minor is proportional to the number of the conditions. -/
theorem wminor_le_of_conditions (hv : HasLocalBases v) {β J : Type*} [Fintype β] [Fintype J]
    [DecidableEq J] (B : Matrix β κ 𝕜) {Z : Matrix ι (κ × J) 𝕜} {ω : ι → (𝕜 → ℝ) → ℝ}
    {a A₁ A₂ : ℝ} (ha : 1 ≤ a) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (h1 : ∀ (j : J) (y : κ → 𝕜), (∀ i, v (y i) ≤ 1) → B *ᵥ y = 0 →
      ∀ s, v (∑ i, Z s (i, j) * y i) * Real.exp (ω s v) ≤ a * Real.exp A₁)
    (h2 : ∀ s p, v (Z s p) * Real.exp (ω s v) ≤ Real.exp A₂) :
    wminor v Z ω ≤ archFactor v (Fintype.card (κ × J)).factorial *
      ((a * max 1 (archFactor v (Fintype.card κ))) ^ Fintype.card (κ × J) *
        Real.exp (Fintype.card (κ × J) * A₁ + Fintype.card J * Fintype.card β * A₂)) := by
  obtain ⟨V, T, hV, hVdet, hT, hBV⟩ := hv.exists_echelon B
  set q := max 1 (archFactor v (Fintype.card κ)) with hq
  have hq1 : 1 ≤ q := le_max_left _ _
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  let D (p : κ × J) : ℝ := a * q * Real.exp (A₁ + if p.1 ∈ T then A₂ else 0)
  have hD (p) : 0 < D p := mul_pos (mul_pos ha0 (zero_lt_one.trans_le hq1)) (Real.exp_pos _)
  have h3 := wminor_mul_le (v := v) (Z := Z) (ω := ω) (g := blockDiagonal fun _ : J => V)
    (B := D) (fun p => (hD p).le) fun s p => by
      have h4 : (Z * blockDiagonal fun _ : J => V) s p = ∑ i, Z s (i, p.2) * V i p.1 := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single p.2 (fun j _ hj => by simp [blockDiagonal_apply, hj]) (by simp)]
        simp [blockDiagonal_apply]
      rw [h4]
      by_cases hp : p.1 ∈ T
      · have h5 := abv_dotProduct_le (v := v) (x := fun i => Z s (i, p.2)) (y := fun i => V i p.1)
          (M := Real.exp (A₂ - ω s v)) (Real.exp_pos _).le zero_le_one (fun i => by
            rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
            exact h2 s _) fun i => hV i _
        rw [mul_one] at h5
        simp only [D, hp, ite_true]
        calc v (∑ i, Z s (i, p.2) * V i p.1) * Real.exp (ω s v)
            ≤ archFactor v (Fintype.card κ) * Real.exp (A₂ - ω s v) * Real.exp (ω s v) :=
              mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
          _ = archFactor v (Fintype.card κ) * Real.exp A₂ := by
              rw [mul_assoc, ← Real.exp_add, sub_add_cancel]
          _ ≤ a * q * Real.exp (A₁ + A₂) := by
              refine mul_le_mul ((le_max_right _ _).trans (le_mul_of_one_le_left
                (zero_le_one.trans hq1) ha)) (Real.exp_le_exp.2 (by linarith))
                (Real.exp_pos _).le (by positivity)
      · refine (h1 p.2 (fun i => V i p.1) (fun i => hV i _) ?_ s).trans ?_
        · funext i
          have h5 := hBV i p.1 hp
          rw [Matrix.mul_apply] at h5
          exact h5
        · simp only [D, hp, ite_false, add_zero]
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha0.le hq1) (Real.exp_pos _).le
  rw [det_blockDiagonal, map_prod, Finset.prod_congr rfl fun _ _ => hVdet, Finset.prod_const_one,
    mul_one] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (archFactor_nonneg _))
  simp only [D]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  rw [Fintype.sum_prod_type_right]
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hA₂) (by positivity)
  exact_mod_cast hT

omit [DecidableEq κ] in
/-- The determinant of a product is a sum over all maps of the columns. -/
theorem det_mul_eq_sum (Z : Matrix κ' κ 𝕜) (A : Matrix κ κ' 𝕜) :
    (Z * A).det = ∑ g : κ' → κ, (∏ c, A (g c) c) * (Z.submatrix id g).det := by
  have h1 : (Z * A)ᵀ = fun c => ∑ i, A i c • Zᵀ i := by
    funext c s
    rw [Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← det_transpose, h1]
  have h2 := (detRowAlternating (R := 𝕜) (n := κ')).toMultilinearMap.map_sum
    fun c i => A i c • Zᵀ i
  refine h2.trans (Finset.sum_congr rfl fun g _ => ?_)
  have h3 := (detRowAlternating (R := 𝕜) (n := κ')).toMultilinearMap.map_smul_univ
    (fun c => A (g c) c) fun c => Zᵀ (g c)
  refine h3.trans ?_
  rw [smul_eq_mul]
  congr 1
  exact (det_transpose (Z.submatrix id g)).symm.trans rfl |>.symm

omit [DecidableEq κ] in
/-- **The minors of a product.** -/
theorem wminor_mul_le_columns {Z : Matrix ι κ 𝕜} {ω : ι → (𝕜 → ℝ) → ℝ} {A : Matrix κ κ' 𝕜}
    {α : κ' → ℝ} (hα : ∀ c, 0 ≤ α c) (hA : ∀ i c, v (A i c) ≤ α c) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (f : κ' → ι) (g : κ' → κ),
      v (Z.submatrix f g).det * Real.exp (∑ i, ω (f i) v) ≤ M) :
    wminor v (Z * A) ω ≤
      archFactor v (Fintype.card κ ^ Fintype.card κ') * ((∏ c, α c) * M) := by
  have hα' : 0 ≤ ∏ c, α c := Finset.prod_nonneg fun c _ => hα c
  refine Real.iSup_le (fun f => ?_) (mul_nonneg (archFactor_nonneg _) (mul_nonneg hα' hM0))
  have h1 : (Z * A).submatrix f id = Z.submatrix f id * A := rfl
  have h2 := abv_sum_le_archFactor (v := v) (Finset.univ : Finset (κ' → κ))
    (x := fun g => (∏ c, A (g c) c) * ((Z.submatrix f id).submatrix id g).det)
    (M := (∏ c, α c) * (M / Real.exp (∑ i, ω (f i) v)))
    (mul_nonneg hα' (div_nonneg hM0 (Real.exp_pos _).le)) fun g _ => by
      rw [map_mul, map_prod]
      refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun c _ => hA _ c) ?_
        (v.nonneg _) hα'
      rw [le_div_iff₀ (Real.exp_pos _)]
      exact hM f g
  rw [h1, det_mul_eq_sum]
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_fun]
  field_simp

/-- **Smaller minors.** If `Z` contains all rows of the identity matrix, with nonnegative weights,
then the minors of smaller size are bounded by those of full size. -/
theorem sub_minor_le [Finite ι] {Z : Matrix ι κ 𝕜} {ω : ι → (𝕜 → ℝ) → ℝ}
    (hZ : ∀ k, ∃ s, Z s = Pi.single k 1 ∧ 0 ≤ ω s v) (f : κ' → ι) (g : κ' → κ) :
    v (Z.submatrix f g).det * Real.exp (∑ i, ω (f i) v) ≤ wminor v Z ω := by
  by_cases hg : Function.Injective g
  swap
  · have h1 : (Z.submatrix f g).det = 0 := by
      rw [Function.Injective] at hg
      push Not at hg
      obtain ⟨i, j, hij, hne⟩ := hg
      exact det_zero_of_column_eq hne fun k => by simp [hij]
    rw [h1, map_zero, zero_mul]
    exact wminor_nonneg v Z ω
  choose r hr hr' using hZ
  let κ'' : Type _ := ((Set.range g)ᶜ : Set κ)
  let E : κ' ⊕ κ'' ≃ κ :=
    (Equiv.sumCongr (Equiv.ofInjective g hg) (.refl _)).trans (Equiv.Set.sumCompl (Set.range g))
  have hEl (c) : E (.inl c) = g c := rfl
  have hEr (c : κ'') : E (.inr c) = c := rfl
  have := Fintype.ofFinite κ''
  let F : κ' ⊕ κ'' → ι := Sum.elim f fun c => r c
  have hF (i) : (F ∘ E.symm) (E i) = F i := by rw [Function.comp_apply, Equiv.symm_apply_apply]
  have h1 : (Z.submatrix (F ∘ E.symm) id).submatrix E E =
      fromBlocks (Z.submatrix f g) (Z.submatrix f fun c : κ'' => (c : κ)) 0 1 := by
    ext i j
    rw [submatrix_apply, submatrix_apply, hF, id]
    rcases i with i | i <;> rcases j with j | j
    · rw [hEl]
      rfl
    · rw [hEr]
      rfl
    · rw [hEl, fromBlocks_apply₂₁]
      change Z (r i) (g j) = 0
      rw [hr]
      exact Pi.single_eq_of_ne (fun h => i.2 ⟨j, h⟩) _
    · rw [hEr, fromBlocks_apply₂₂, Matrix.one_apply]
      change Z (r i) j = _
      rw [hr, Pi.single_apply]
      by_cases hij : i = j
      · simp [hij]
      · rw [ite_eq_right hij, ite_eq_right fun h => hij (Subtype.ext h.symm)]
  have h2 : (Z.submatrix (F ∘ E.symm) id).det = (Z.submatrix f g).det := by
    rw [← det_submatrix_equiv_self E, h1, det_fromBlocks_zero₂₁, det_one, mul_one]
  refine le_trans ?_ (le_wminor v Z ω (F ∘ E.symm))
  rw [h2]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (v.nonneg _)
  rw [← E.sum_comp, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, F, Sum.elim_inl, Sum.elim_inr]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun c _ => hr' c)

/-- **The completion of a part of a basis.** The columns of `Φ` are completed by vectors of the
standard basis. If the columns of `Z * Φ` are bounded by `B` and the entries of `Z` by `b`, then the
largest minor of `Z`, multiplied by the largest minor of `Φ`, is bounded by the product. -/
theorem wminor_mul_maxMinor_le {Z : Matrix ι κ 𝕜} {ω : ι → (𝕜 → ℝ) → ℝ} {Φ : Matrix κ κ' 𝕜}
    {B : κ' → ℝ} {b : ℝ} (hB : ∀ c, 0 ≤ B c) (hb : 0 ≤ b)
    (h1 : ∀ s c, v ((Z * Φ) s c) * Real.exp (ω s v) ≤ B c)
    (h2 : ∀ s k, v (Z s k) * Real.exp (ω s v) ≤ b) :
    wminor v Z ω * maxMinor v Φ ≤ archFactor v (Fintype.card κ).factorial *
      ((∏ c, B c) * b ^ (Fintype.card κ - Fintype.card κ')) := by
  classical
  have hR : 0 ≤ archFactor v (Fintype.card κ).factorial *
      ((∏ c, B c) * b ^ (Fintype.card κ - Fintype.card κ')) :=
    mul_nonneg (archFactor_nonneg _) (mul_nonneg (Finset.prod_nonneg fun c _ => hB c)
      (pow_nonneg hb _))
  rw [maxMinor, Real.mul_iSup_of_nonneg (wminor_nonneg v Z ω)]
  refine Real.iSup_le (fun f => ?_) hR
  by_cases hf : Function.Injective f
  swap
  · have h3 : (Φ.submatrix f id).det = 0 := by
      rw [Function.Injective] at hf
      push Not at hf
      obtain ⟨i, j, hij, hne⟩ := hf
      exact det_zero_of_row_eq hne (by ext k; simp [hij])
    rw [h3, map_zero, mul_zero]
    exact hR
  let κ'' : Type _ := ((Set.range f)ᶜ : Set κ)
  have := Fintype.ofFinite κ''
  let E : κ' ⊕ κ'' ≃ κ :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (.refl _)).trans (Equiv.Set.sumCompl (Set.range f))
  have hEl (c) : E (.inl c) = f c := rfl
  have hEr (c : κ'') : E (.inr c) = c := rfl
  let e₀ : Matrix κ κ'' 𝕜 := Matrix.of fun i c => if i = c then 1 else 0
  let g : Matrix κ κ 𝕜 := (fromCols Φ e₀).submatrix id E.symm
  have hg : g.det = (Φ.submatrix f id).det := by
    have h3 : g.submatrix E E =
        fromBlocks (Φ.submatrix f id) 0 (Φ.submatrix (fun c : κ'' => (c : κ)) id) 1 := by
      ext i j
      change fromCols Φ e₀ (E i) (E.symm (E j)) = _
      rw [Equiv.symm_apply_apply]
      rcases i with i | i <;> rcases j with j | j
      · rw [hEl, fromCols_apply_inl]
        rfl
      · rw [hEl, fromCols_apply_inr]
        change (if f i = j then (1 : 𝕜) else 0) = 0
        exact ite_eq_right fun h => j.2 ⟨i, h⟩
      · rw [hEr, fromCols_apply_inl]
        rfl
      · rw [hEr, fromCols_apply_inr, fromBlocks_apply₂₂, Matrix.one_apply]
        change (if (i : κ) = j then (1 : 𝕜) else 0) = _
        by_cases hij : i = j
        · simp [hij]
        · rw [ite_eq_right hij, ite_eq_right fun h => hij (Subtype.ext h)]
    rw [← det_submatrix_equiv_self E, h3, det_fromBlocks_zero₁₂, det_one, mul_one]
  rw [← hg]
  refine (wminor_mul_le (v := v) (Z := Z) (ω := ω) (g := g)
    (B := fun k => Sum.elim B (fun _ => b) (E.symm k)) (fun k => ?_) fun s k => ?_).trans_eq ?_
  · rcases E.symm k with c | c
    exacts [hB c, hb]
  · obtain ⟨p, rfl⟩ := E.surjective k
    rw [Equiv.symm_apply_apply]
    have h4 : (Z * g) s (E p) = (Z * fromCols Φ e₀) s p := by
      simp only [Matrix.mul_apply, g, submatrix_apply, id, Equiv.symm_apply_apply]
    rw [h4, mul_fromCols]
    rcases p with c | c
    · exact h1 s c
    · rw [fromCols_apply_inr]
      have h5 : (Z * e₀) s c = Z s c := by simp [Matrix.mul_apply, e₀]
      rw [h5]
      exact h2 s c
  · congr 1
    rw [← E.prod_comp, Fintype.prod_sum_type]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Finset.prod_const,
      Finset.card_univ]
    congr 2
    have h6 := Fintype.card_congr E
    rw [Fintype.card_sum] at h6
    omega

omit [DecidableEq κ] in
/-- **Isometries have large minors.** If `Φ x` has an entry of absolute value at least `c₀`, for all
vectors `x` whose largest entry has absolute value `1`, then the largest minor of `Φ` is at least a
power of `c₀`. -/
theorem pow_le_maxMinor (hv : IsNonarchimedean v) {Φ : Matrix κ κ' 𝕜} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (h : ∀ x : κ' → 𝕜, (∀ c, v (x c) ≤ 1) → (∃ c, v (x c) = 1) → ∃ i, c₀ ≤ v ((Φ *ᵥ x) i)) :
    c₀ ^ Fintype.card κ' ≤ maxMinor v Φ := by
  classical
  rcases isEmpty_or_nonempty κ' with hκ' | hκ'
  · refine le_trans (le_of_eq ?_) (le_maxMinor Φ fun c => isEmptyElim c)
    rw [Fintype.card_eq_zero, pow_zero, det_isEmpty, map_one]
  let e := Fintype.equivFin κ'
  have hne : Nonempty κ := by
    obtain ⟨c⟩ := hκ'
    obtain ⟨i, -⟩ := h (Pi.single c 1) (fun c' => by
      rw [Pi.single_apply]
      split_ifs <;> simp) ⟨c, by simp⟩
    exact ⟨i⟩
  obtain ⟨μ, μ', f, h1, h2, h3, h4, h5⟩ := exists_pivot hv _ (Φ.submatrix id e.symm)
  have hcol (j) : c₀ ≤ v ((Φ.submatrix id e.symm * μ) (f j) j) := by
    obtain ⟨i, hi⟩ := h (fun c => μ (e c) j) (fun c => h2 _ _) (by
      by_contra! h6
      have h7 : v ((μ' * μ) j j) < 1 := by
        rw [Matrix.mul_apply]
        obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin _))
          (fun i => v (μ i j)) ⟨j, Finset.mem_univ j⟩
        have h8 : v (μ i j) < 1 := by
          have h9 := h6 (e.symm i)
          rw [Equiv.apply_symm_apply] at h9
          exact lt_of_le_of_ne (h2 _ _) h9
        refine (sum_le_of_isNonarchimedean hv _ (v.nonneg (μ i j)) fun k _ => ?_).trans_lt h8
        rw [map_mul]
        exact (mul_le_mul (h3 _ _) (hi k (Finset.mem_univ k)) (v.nonneg _)
          zero_le_one).trans_eq (one_mul _)
      rw [mul_eq_one_comm.1 h1, Matrix.one_apply_eq, map_one] at h7
      exact lt_irrefl _ h7)
    refine hi.trans (le_trans (le_of_eq ?_) (h4 i j))
    congr 1
    rw [Matrix.mul_apply, ← e.sum_comp]
    simp [Matrix.mulVec, dotProduct]
  have hdet : v ((Φ.submatrix (f ∘ e) id).det) = ∏ j, v ((Φ.submatrix id e.symm * μ) (f j) j) := by
    have h6 : (Φ.submatrix (f ∘ e) id).det =
        ((Φ.submatrix id e.symm).submatrix f id).det := by
      rw [← det_submatrix_equiv_self e.symm]
      congr 1
      ext i j
      simp
    have h7 : ((Φ.submatrix id e.symm * μ).submatrix f id).det =
        ∏ j, (Φ.submatrix id e.symm * μ) (f j) j :=
      det_of_isLowerTriangular _ fun i j hij => h5 i j hij
    have h8 : (Φ.submatrix id e.symm * μ).submatrix f id =
        (Φ.submatrix id e.symm).submatrix f id * μ := rfl
    rw [h8, det_mul] at h7
    rw [h6, ← map_prod, ← h7, map_mul, h2.det_eq_one hv h3 h1, mul_one]
  refine le_trans ?_ (le_maxMinor Φ (f ∘ e))
  rw [hdet]
  refine le_trans (le_of_eq ?_) (Finset.prod_le_prod₀ (fun _ _ => hc₀) fun j _ => hcol j)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end P0160
