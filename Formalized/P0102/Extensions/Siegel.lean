module

public import Formalized.P0102.Extensions.Tower
public import Formalized.P0102.V4.Defect
public import Formalized.P0102.V4.MatrixLemmaAux

/-!
# Siegel's lemma in extensions

Let `K` be a countable algebraically closed globally valued field, and assume the statement
`P0102.HasPlaneLift` on planes. Then every subspace `W` of dimension `r` of a space `K ^ m` has,
for every `ε > 0`, a basis over a countable algebraically closed extension of `K` whose heights
have a sum of at most `h(W) + c_r ρ + ε`. Here `h(W)` is the Plücker height, `ρ = ht 2 / log 2`,
and `c_r = P0102.siegelConst r` depends only on `r`
(`P0102.GVFHeight.exists_ext_colSum_le`).

The proof is an induction on `r`. Let `Λ` be the infimum of the heights of the nonzero vectors of
`W` over all extensions (`P0102.GVFHeight.minHeight`), and let `u` be a vector of `W` over an
extension with `h(u) ≤ Λ + ε`. The space `u ∧ W` has the dimension `r - 1` and a Plücker height of
at most `h(W) + (r - 2) h(u) + ρ r log 2`. By induction it has a basis `u ∧ v_j` with a small sum
of heights. In the plane that is spanned by `u` and `v_j` every nonzero vector has a height of at
least `Λ`, in every extension. So `P0102.HasPlaneLift` gives a vector `v_j + x_j u` with a height
of at most `h(u ∧ v_j) - Λ + (1 / 2 + log 2) ρ`. The vectors `u` and `v_j + x_j u` form the basis.
-/

@[expose] public section

universe w

namespace P0102

open scoped Matrix

/-- The constants of Siegel's lemma in extensions: `c_0 = 0` and
`c_(n + 1) = c_n + (n + 1) log 2 + n (1 / 2 + log 2)`. -/
noncomputable def siegelConst : ℕ → ℝ
  | 0 => 0
  | n + 1 => siegelConst n + (n + 1) * Real.log 2 + n * (1 / 2 + Real.log 2)

theorem siegelConst_succ (n : ℕ) :
    siegelConst (n + 1) = siegelConst n + (n + 1) * Real.log 2 + n * (1 / 2 + Real.log 2) := rfl

theorem siegelConst_nonneg (n : ℕ) : 0 ≤ siegelConst n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [siegelConst_succ]
    have := Real.log_nonneg one_le_two
    positivity

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K]

/-- The Plücker height of a plane is the height of `u ∧ v`, for a basis `u`, `v`. -/
theorem plucker_pair (H : GVFHeight e K) {ι : Type*} [Finite ι] (u v : ι → K) :
    H.plucker (Matrix.of ![u, v])ᵀ =
      H.height fun ab : ι × ι => u ab.1 * v ab.2 - u ab.2 * v ab.1 := by
  rw [plucker, ← H.height_comp_equiv (finTwoArrowEquiv ι).symm]
  congr 1
  funext ab
  change ((Matrix.of ![u, v])ᵀ.submatrix ![ab.1, ab.2] id).det = _
  rw [Matrix.det_fin_two]
  simp
  ring

/-- The infimum of the heights of the nonzero vectors of the column space of `Y` over all
countable algebraically closed extensions. -/
noncomputable def minHeight (H : GVFHeight e K) {ι : Type*} [Finite ι] {r : ℕ}
    (Y : Matrix ι (Fin r) K) : ℝ :=
  sInf {h | ∃ (X : Ext H) (z : ι → X.F), z ≠ 0 ∧
    z ∈ LinearMap.range (Y.map X.hom).mulVecLin ∧ X.height.height z = h}

theorem minHeight_le (H : GVFHeight e K) {ι : Type*} [Finite ι] {r : ℕ} (Y : Matrix ι (Fin r) K)
    (X : Ext H) (z : ι → X.F) (hz0 : z ≠ 0)
    (hz : z ∈ LinearMap.range (Y.map X.hom).mulVecLin) : H.minHeight Y ≤ X.height.height z :=
  csInf_le ⟨0, by
    rintro _ ⟨X, z, hz0, -, rfl⟩
    exact X.height.height_nonneg hz0⟩ ⟨X, z, hz0, hz, rfl⟩

theorem exists_lt_minHeight_add [Countable K] [IsAlgClosed K] (H : GVFHeight e K) {ι : Type*}
    [Finite ι] {r : ℕ} {Y : Matrix ι (Fin (r + 1)) K} (hY : LinearIndependent K Y.col) {ε : ℝ}
    (hε : 0 < ε) : ∃ (X : Ext H) (z : ι → X.F), z ≠ 0 ∧
      z ∈ LinearMap.range (Y.map X.hom).mulVecLin ∧ X.height.height z < H.minHeight Y + ε := by
  have hne : {h | ∃ (X : Ext H) (z : ι → X.F), z ≠ 0 ∧
      z ∈ LinearMap.range (Y.map X.hom).mulVecLin ∧ X.height.height z = h}.Nonempty :=
    ⟨_, Ext.refl H, Y.col 0, hY.ne_zero 0, col_mem_range_mulVecLin _ 0, rfl⟩
  obtain ⟨_, ⟨X, z, hz0, hz, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨X, z, hz0, hz, hlt⟩

variable {r : ℕ}

/-- The step of the induction for Siegel's lemma in extensions: a basis `u`, `v_j + x_j u` of the
space that is spanned by `u` and the columns of `W`, if the lemma holds in rank `r + 1`. -/
theorem exists_ext_step (hL : HasPlaneLift.{w})
    (ih : ∀ {K : Type w} [Field K] [Countable K] [IsAlgClosed K] (H : GVFHeight e K) {m : ℕ}
      (Y : Matrix (Fin m) (Fin (r + 1)) K), LinearIndependent K Y.col → ∀ ε : ℝ, 0 < ε →
      ∃ (X : Ext H) (C : Matrix (Fin (r + 1)) (Fin (r + 1)) X.F), C.det ≠ 0 ∧
        X.height.colSum (Y.map X.hom * C) ≤ H.plucker Y + siegelConst (r + 1) * H.rho + ε)
    [Countable K] [IsAlgClosed K] (H : GVFHeight e K) {m : ℕ} (u : Fin m → K)
    (W : Matrix (Fin m) (Fin (r + 1)) K) (hY : LinearIndependent K (consCol u W).col) (lam : ℝ)
    (hlam : ∀ (X : Ext H) (z : Fin m → X.F), z ≠ 0 →
      z ∈ LinearMap.range ((consCol u W).map X.hom).mulVecLin → lam ≤ X.height.height z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (X : Ext H) (B : Matrix (Fin m) (Fin (r + 2)) X.F), LinearIndependent X.F B.col ∧
      (∀ j, B.col j ∈ LinearMap.range ((consCol u W).map X.hom).mulVecLin) ∧
      X.height.colSum B ≤ H.plucker (consCol u W) + siegelConst (r + 2) * H.rho + ε +
        (r + 1) * (H.height u - lam) := by
  have hu : u ≠ 0 := hY.ne_zero 0
  have hZ := linearIndependent_col_wedge hY
  have hG := H.plucker_wedge_le hY
  -- the space `u ∧ W` has a basis with a small sum of heights
  let σ : Fin (m * m) ≃ Fin m × Fin m := finProdFinEquiv.symm
  have hZ' : LinearIndependent K ((wedge u W).submatrix σ id).col := by
    rw [linearIndependent_col_iff] at hZ ⊢
    obtain ⟨f, hf⟩ := Function.ne_iff.1 hZ
    refine Function.ne_iff.2 ⟨σ.symm ∘ f, ?_⟩
    have h : minors ((wedge u W).submatrix σ id) (σ.symm ∘ f) = minors (wedge u W) f := by
      simp [minors, Matrix.submatrix_submatrix, Function.comp_def]
    rwa [h]
  obtain ⟨X₂, C₂, hC₂, hsum⟩ := ih H _ hZ' ε hε
  have h1 : ((wedge u W).submatrix σ id).map X₂.hom * C₂ =
      (wedge (X₂.hom ∘ u) (W.map X₂.hom * C₂)).submatrix σ id := by
    rw [wedge_mul, ← wedge_map]
    ext i j
    simp [Matrix.mul_apply]
  rw [h1, colSum_submatrix_equiv, plucker_submatrix_equiv] at hsum
  generalize hu₂ : X₂.hom ∘ u = u₂ at hsum
  generalize hV : W.map X₂.hom * C₂ = V at hsum
  have hZ₂ : LinearIndependent X₂.F (wedge u₂ V).col := by
    rw [← hV, ← hu₂, wedge_mul, ← wedge_map]
    exact linearIndependent_col_mul (linearIndependent_col_map X₂.hom hZ) hC₂
  have hmem_u : u₂ ∈ LinearMap.range ((consCol u W).map X₂.hom).mulVecLin :=
    hu₂ ▸ comp_mem_range_mulVecLin X₂.hom (col_mem_range_mulVecLin (consCol u W) 0)
  have hmem_V (j : Fin (r + 1)) :
      V.col j ∈ LinearMap.range ((consCol u W).map X₂.hom).mulVecLin := by
    rw [consCol_map]
    refine ⟨Fin.cons 0 (C₂.col j), ?_⟩
    change (consCol _ _).mulVec _ = _
    rw [consCol_mulVec, ← hV]
    funext b
    simp only [Fin.cons_zero, Fin.tail_cons, zero_mul, zero_add]
    rw [mulVec_col]
  have hpair (j : Fin (r + 1)) : LinearIndependent X₂.F ![u₂, V.col j] :=
    linearIndependent_pair_of_wedge_ne_zero (hZ₂.ne_zero j)
  -- the vectors of the planes of `u` and `v_j` have heights of at least `lam`
  have hlam' (X : Ext X₂.height) (j : Fin (r + 1)) (a b : X.F) (hab : (a, b) ≠ 0) :
      lam ≤ X.height.height (a • (X.hom ∘ u₂) + b • (X.hom ∘ V.col j)) := by
    refine hlam (X₂.trans X) _ (fun h0 => ?_) ?_
    · have h2 := LinearIndependent.pair_iff.1 (linearIndependent_pair_map X.hom (hpair j)) a b h0
      exact hab (Prod.ext h2.1 h2.2)
    · have e1 : (consCol u W).map (X₂.trans X).hom = ((consCol u W).map X₂.hom).map X.hom := by
        ext
        rfl
      rw [e1]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (comp_mem_range_mulVecLin X.hom hmem_u))
        (Submodule.smul_mem _ _ (comp_mem_range_mulVecLin X.hom (hmem_V j)))
  obtain ⟨X₃, x, hx⟩ := exists_ext_lifts hL (r + 1) X₂.height u₂ (fun j => V.col j) lam hpair
    hlam'
  -- the new basis
  have hu₃ : X₃.hom ∘ u₂ ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hu
    exact Function.ne_iff.2 ⟨a, (map_ne_zero X₃.hom).2 (hu₂ ▸ (map_ne_zero X₂.hom).2 ha)⟩
  refine ⟨X₂.trans X₃, consCol (X₃.hom ∘ u₂)
    (Matrix.of fun i j => (V.map X₃.hom) i j + x j * (X₃.hom ∘ u₂) i), ?_, ?_, ?_⟩
  · refine linearIndependent_col_consCol hu₃ ?_
    rw [wedge_add_mul, ← wedge_map]
    exact linearIndependent_col_map X₃.hom hZ₂
  · have e1 : (consCol u W).map (X₂.trans X₃).hom = ((consCol u W).map X₂.hom).map X₃.hom := by
      ext
      rfl
    rw [e1]
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact comp_mem_range_mulVecLin X₃.hom hmem_u
    · exact Submodule.add_mem _ (comp_mem_range_mulVecLin X₃.hom (hmem_V j))
        (Submodule.smul_mem _ (x j) (comp_mem_range_mulVecLin X₃.hom hmem_u))
  · have hcs : (X₂.trans X₃).height.colSum (consCol (X₃.hom ∘ u₂)
        (Matrix.of fun i j => (V.map X₃.hom) i j + x j * (X₃.hom ∘ u₂) i)) =
        X₃.height.height (X₃.hom ∘ u₂) +
          ∑ j, X₃.height.height (fun i => X₃.hom (V i j) + x j * X₃.hom (u₂ i)) := by
      rw [colSum, Fin.sum_univ_succ]
      rfl
    have h3 : X₃.height.height (X₃.hom ∘ u₂) = H.height u := by
      rw [X₃.height_hom, ← hu₂, X₂.height_hom]
    have h4 (j : Fin (r + 1)) :
        X₃.height.height (fun i => X₃.hom (V i j) + x j * X₃.hom (u₂ i)) ≤
          X₂.height.height (fun ab : Fin m × Fin m => wedge u₂ V ab j) - lam +
            (1 / 2 + Real.log 2) * H.rho := by
      have h5 := hx j
      rw [plucker_pair, X₂.rho_eq] at h5
      exact h5
    have h6 : ∑ j, X₃.height.height (fun i => X₃.hom (V i j) + x j * X₃.hom (u₂ i)) ≤
        X₂.height.colSum (wedge u₂ V) - (r + 1) * lam +
          (r + 1) * ((1 / 2 + Real.log 2) * H.rho) := by
      refine (Finset.sum_le_sum fun j _ => h4 j).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, colSum]
      push_cast
      ring
    rw [hcs, h3, siegelConst_succ (r + 1)]
    push_cast
    nlinarith [h6, hsum, hG]

/-- **Siegel's lemma in extensions.** If planes have the lifting property `P0102.HasPlaneLift`,
then every subspace of dimension `r + 1` of a space `K ^ m` over a countable algebraically closed
globally valued field `K` has, for every `ε > 0`, a basis over a countable algebraically closed
extension whose heights have a sum of at most the Plücker height plus `c_(r + 1) ρ + ε`. -/
theorem exists_ext_colSum_le (hL : HasPlaneLift.{w}) (r : ℕ) :
    ∀ {K : Type w} [Field K] [Countable K] [IsAlgClosed K] (H : GVFHeight e K) {m : ℕ}
      (Y : Matrix (Fin m) (Fin (r + 1)) K), LinearIndependent K Y.col → ∀ ε : ℝ, 0 < ε →
      ∃ (X : Ext H) (C : Matrix (Fin (r + 1)) (Fin (r + 1)) X.F), C.det ≠ 0 ∧
        X.height.colSum (Y.map X.hom * C) ≤ H.plucker Y + siegelConst (r + 1) * H.rho + ε := by
  induction r with
  | zero =>
    intro K _ _ _ H m Y hY ε hε
    obtain ⟨C, hC, h⟩ := H.defectLE_one m Y hY ε hε
    refine ⟨Ext.refl H, C, hC, ?_⟩
    have h1 : Y.map (Ext.refl H).hom = Y := by
      ext
      rfl
    rw [h1]
    have h2 := mul_nonneg (siegelConst_nonneg 1) H.rho_nonneg
    linarith
  | succ r ih =>
    intro K _ _ _ H m Y hY ε hε
    have hε' : 0 < ε / (r + 2) := by positivity
    obtain ⟨X₁, z, hz0, hz, hlt⟩ := H.exists_lt_minHeight_add hY hε'
    obtain ⟨C₁, hC₁, hcol⟩ := exists_mul_col_zero hz0 hz
    have hLI : LinearIndependent X₁.F (Y.map X₁.hom * C₁).col :=
      linearIndependent_col_mul (linearIndependent_col_map X₁.hom hY) hC₁
    have hpl : X₁.height.plucker (Y.map X₁.hom * C₁) = H.plucker Y := by
      rw [plucker_mul _ _ hC₁, X₁.plucker_map]
    generalize hY' : Y.map X₁.hom * C₁ = Y' at hcol hLI hpl
    have hcons : consCol z (Y'.submatrix id Fin.succ) = Y' := by
      rw [← hcol]
      exact consCol_col_zero Y'
    have hsub (X : Ext X₁.height) : LinearMap.range (Y'.map X.hom).mulVecLin ≤
        LinearMap.range (Y.map (X₁.trans X).hom).mulVecLin := by
      have h1 : Y'.map X.hom = Y.map (X₁.trans X).hom * C₁.map X.hom := by
        rw [← hY', Matrix.map_mul]
        rfl
      rw [h1]
      exact range_mulVecLin_mul_le _ _
    obtain ⟨X, B, hB, hmem, hle⟩ := exists_ext_step hL ih X₁.height z (Y'.submatrix id Fin.succ)
      (hcons.symm ▸ hLI) (H.minHeight Y) (fun X z' hz'0 hz' => by
        rw [hcons] at hz'
        exact H.minHeight_le Y (X₁.trans X) z' hz'0 (hsub X hz')) hε'
    rw [hcons] at hmem hle
    obtain ⟨C, hC, hYC⟩ := exists_mul_eq_of_mem_range hB fun j => hsub X (hmem j)
    refine ⟨X₁.trans X, C, hC, ?_⟩
    rw [hYC]
    rw [hpl, X₁.rho_eq] at hle
    have h7 : (r + 1 : ℝ) * (X₁.height.height z - H.minHeight Y) ≤ (r + 1) * (ε / (r + 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h8 : ε / (r + 2) + (r + 1) * (ε / (r + 2)) = ε := by
      field_simp
      ring
    push_cast at hle ⊢
    linarith

end GVFHeight

end P0102
