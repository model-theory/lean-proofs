module

public import Formalized.P0102.V4.Plucker
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Elementary facts on defects

Let `K` be a globally valued field. This file contains the facts on the defects `Δ_r(K)` that do
not use the arithmetic: the monotonicity in the rank (Lemma 2.5(c) of the paper on P0102), the
comparison with the conditions `SatB r n` (Lemma 6.3), and the relations between the bound
`ρ r log r`, condition (S) and slow growth.

For the monotonicity let `W` be a subspace of dimension `r` of `K ^ m` and `r ≤ R`. The subspace
`W ⊕ K ^ (R - r)` of `K ^ (m + R - r)` has the same Plücker height. The projections to `K ^ m` of
the vectors of a basis of it span `W`, and a projection that is not zero has at most the height of
the vector.
-/

@[expose] public section

open FirstOrder GaugedLogic

universe w

namespace P0102.GVFHeight

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K)

variable {H} in
/-- The definition of `DefectLE` for matrices whose rows are indexed by an arbitrary finite type. -/
theorem DefectLE.exists_colSum_le {r : ℕ} {c : ℝ} (h : H.DefectLE r c) {ι : Type*} [Finite ι]
    {Y : Matrix ι (Fin r) K} (hY : LinearIndependent K Y.col) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Matrix (Fin r) (Fin r) K, C.det ≠ 0 ∧ H.colSum (Y * C) ≤ H.plucker Y + c + ε := by
  obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  have hY' : LinearIndependent K (Y.submatrix σ.symm id).col := by
    rw [← Matrix.mulVec_injective_iff] at hY ⊢
    intro v w hvw
    apply hY
    funext i
    simpa [Matrix.mulVec, dotProduct] using congrFun hvw (σ i)
  obtain ⟨C, hC, hle⟩ := h m _ hY' ε hε
  refine ⟨C, hC, ?_⟩
  rwa [show Y.submatrix σ.symm id * C = (Y * C).submatrix σ.symm id from by
    ext; simp [Matrix.mul_apply], H.colSum_submatrix_equiv, H.plucker_submatrix_equiv] at hle

/-- The defect in rank `1` is `0`. -/
theorem defectLE_one : H.DefectLE 1 0 := by
  intro m Y _ ε hε
  refine ⟨1, by simp, ?_⟩
  have h1 : H.plucker Y = H.height fun i => Y i 0 := by
    rw [plucker, ← H.height_comp_equiv (Equiv.funUnique (Fin 1) (Fin m)) fun i => Y i 0]
    congr 1
    funext f
    simp [minors]
  rw [Matrix.mul_one, colSum, Fin.sum_univ_one, h1]
  linarith

omit H in
/-- A minor of full size of the block matrix with the diagonal blocks `Y` and the identity matrix
is zero or, up to the sign, a minor of `Y`. -/
theorem det_submatrix_fromBlocks {m r s : ℕ} (Y : Matrix (Fin m) (Fin r) K)
    (g : Fin r ⊕ Fin s → Fin m ⊕ Fin s) :
    ((Matrix.fromBlocks Y 0 0 (1 : Matrix (Fin s) (Fin s) K)).submatrix g id).det = 0 ∨
      ∃ f : Fin r → Fin m,
        ((Matrix.fromBlocks Y 0 0 (1 : Matrix (Fin s) (Fin s) K)).submatrix g id).det =
            minors Y f ∨
          ((Matrix.fromBlocks Y 0 0 (1 : Matrix (Fin s) (Fin s) K)).submatrix g id).det =
            -minors Y f := by
  classical
  set G := Matrix.fromBlocks Y 0 0 (1 : Matrix (Fin s) (Fin s) K) with hG
  by_cases h0 : (G.submatrix g id).det = 0
  · exact Or.inl h0
  right
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    exact h0 (Matrix.det_zero_of_row_eq hne (by ext k; simp [hij]))
  have hsurj : ∀ j : Fin s, ∃ i, g i = Sum.inr j := by
    intro j
    by_contra hj
    push Not at hj
    refine h0 (Matrix.det_eq_zero_of_column_eq_zero (Sum.inr j) fun i => ?_)
    rcases hgi : g i with x | x
    · simp [hG, hgi]
    · have hx : x ≠ j := fun hx => hj i (hx ▸ hgi)
      simp [hG, hgi, hx]
  choose a ha using hsurj
  have hainj : Function.Injective a := fun j j' hjj => by
    have h1 := ha j
    rw [hjj, ha j'] at h1
    exact (Sum.inr_injective h1).symm
  have hcard : Fintype.card ↥(Set.range a)ᶜ = r := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective hainj]
    simp
  let b : Fin r ≃ ↥(Set.range a)ᶜ := (Fintype.equivFinOfCardEq hcard).symm
  let π : Fin r ⊕ Fin s ≃ Fin r ⊕ Fin s :=
    ((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.ofInjective a hainj) b)).trans
      (Equiv.Set.sumCompl (Set.range a))
  have hπr : ∀ j, g (π (Sum.inr j)) = Sum.inr j := fun j => by simp [π, ha]
  have hπl : ∀ l, ∃ x, g (π (Sum.inl l)) = Sum.inl x := by
    intro l
    rcases hgl : g (π (Sum.inl l)) with x | x
    · exact ⟨x, rfl⟩
    · exfalso
      have h1 : π (Sum.inl l) = a x := hinj (hgl.trans (ha x).symm)
      have h2 : π (Sum.inl l) = (b l : Fin r ⊕ Fin s) := by simp [π]
      exact (b l).2 ⟨x, by rw [← h1, h2]⟩
  choose f hf using hπl
  refine ⟨f, ?_⟩
  have h3 : (G.submatrix g id).submatrix π id = Matrix.fromBlocks (Y.submatrix f id) 0 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [hG, hf, hπr, Matrix.one_apply]
  have h4 := Matrix.det_permute π (G.submatrix g id)
  rw [h3, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at h4
  rw [minors, h4]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
  · left; simp [hs]
  · right; simp [hs]

variable {H} in
/-- The defects are monotone in the rank: `Δ_r(K) ≤ Δ_R(K)` for `1 ≤ r ≤ R`. This is Lemma 2.5(c)
of the paper. -/
theorem DefectLE.of_le {r R : ℕ} {c : ℝ} (h : H.DefectLE R c) (hr : 1 ≤ r) (hrR : r ≤ R) :
    H.DefectLE r c := by
  have _ := hr
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hrR
  intro m Y hY ε hε
  classical
  let τ : Fin (r + s) ≃ Fin r ⊕ Fin s := finSumFinEquiv.symm
  let G : Matrix (Fin m ⊕ Fin s) (Fin r ⊕ Fin s) K := Matrix.fromBlocks Y 0 0 1
  let Z : Matrix (Fin m ⊕ Fin s) (Fin (r + s)) K := G.submatrix id τ
  have hZ : LinearIndependent K Z.col := by
    rw [← Matrix.mulVec_injective_iff] at hY ⊢
    have key : ∀ v, Z.mulVec v =
        Sum.elim (Y.mulVec (v ∘ τ.symm ∘ Sum.inl)) (v ∘ τ.symm ∘ Sum.inr) := by
      intro v
      rw [Matrix.submatrix_mulVec_equiv, ← Sum.elim_comp_inl_inr (v ∘ τ.symm),
        Matrix.fromBlocks_mulVec]
      simp [Function.comp_assoc]
    intro v w hvw
    rw [key, key] at hvw
    have h1 := hY (congrArg (· ∘ Sum.inl) hvw)
    have h2 := congrArg (· ∘ Sum.inr) hvw
    simp only [Sum.elim_comp_inr] at h1 h2
    funext k
    obtain ⟨x, rfl⟩ := τ.symm.surjective k
    rcases x with x | x
    · exact congrFun h1 x
    · exact congrFun h2 x
  have hpl : H.plucker Z ≤ H.plucker Y := by
    refine H.height_le_of_forall fun g => ?_
    have h1 : Z.submatrix g id = (G.submatrix (g ∘ τ.symm) id).submatrix τ τ := by
      ext; simp [Z]
    rw [minors, h1, Matrix.det_submatrix_equiv_self]
    exact det_submatrix_fromBlocks Y _
  obtain ⟨C', hC', hle⟩ := h.exists_colSum_le hZ hε
  set U := Z * C' with hU
  have hUcol : ∀ k, (fun i => U i k) ≠ 0 := by
    intro k hk
    have h1 : Z.mulVec (fun l => C' l k) = 0 := by
      funext i
      simpa [hU, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hk i
    have h0 : (fun l => C' l k) = 0 :=
      Matrix.mulVec_injective_iff.mpr hZ (by rw [h1, Matrix.mulVec_zero])
    exact hC' (Matrix.det_eq_zero_of_column_eq_zero k fun i => congrFun h0 i)
  let D : Matrix (Fin r) (Fin (r + s)) K := fun j k => C' (τ.symm (Sum.inl j)) k
  have hD : LinearIndependent K D.transpose.col := by
    have h1 : LinearIndependent K C'.row :=
      Matrix.linearIndependent_row_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr hC'))
    exact h1.comp (τ.symm ∘ Sum.inl) (τ.symm.injective.comp Sum.inl_injective)
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin r → Fin (r + s), minors D.transpose φ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact minors_ne_zero hD (funext hcon)
  have hφinj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    exact hφ (Matrix.det_zero_of_row_eq hne (by ext k; simp [hij]))
  refine ⟨D.submatrix id φ, ?_, ?_⟩
  · rw [← Matrix.det_transpose]
    exact hφ
  have hent : ∀ i j, (Y * D.submatrix id φ) i j = U (Sum.inl i) (φ j) := by
    intro i j
    simp only [hU, Matrix.mul_apply, Z, G, D, Matrix.submatrix_apply, id]
    rw [← τ.symm.sum_comp, Fintype.sum_sum_type]
    simp
    rfl
  calc H.colSum (Y * D.submatrix id φ)
      = ∑ j, H.height fun i => U (Sum.inl i) (φ j) := by simp [colSum, hent]
    _ ≤ ∑ j, H.height fun i => U i (φ j) :=
      Finset.sum_le_sum fun j _ => H.height_comp_inl_le fun i => U i (φ j)
    _ = ∑ k ∈ Finset.univ.image φ, H.height fun i => U i k :=
      (Finset.sum_image (f := fun k => H.height fun i => U i k) (s := Finset.univ) (g := φ)
        fun _ _ _ _ hxy => hφinj hxy).symm
    _ ≤ H.colSum U :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ => H.height_nonneg (hUcol k)
    _ ≤ H.plucker Y + c + ε := by linarith

/-- The conditions `SatB r n` for all `n` say that the defect in rank `r` is at most `ρ r log r`.
For `r = 2 ^ k` this is Lemma 6.3(a) of the paper. -/
theorem forall_satB_iff_defectLE {r : ℕ} (hr : 1 ≤ r) :
    (∀ n, H.SatB r n) ↔ H.DefectLE r (H.rho * r * Real.log r) := by
  have _ := hr
  classical
  constructor
  · intro h m Y hY ε hε
    obtain ⟨f, hf⟩ : ∃ f : Fin r → Fin m, minors Y f ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact minors_ne_zero hY (funext hcon)
    have hfinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact hf (Matrix.det_zero_of_row_eq hne (by ext k; simp [hij]))
    set A := Y.submatrix f id with hA
    have hAdet : A.det ≠ 0 := hf
    have hAinv : A⁻¹.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv]
      simpa using hAdet
    obtain ⟨n, ⟨τ⟩⟩ := Finite.exists_equiv_fin ↥(Set.range f)ᶜ
    let σ : Fin r ⊕ Fin n ≃ Fin m :=
      (Equiv.sumCongr (Equiv.ofInjective f hfinj) τ.symm).trans
        (Equiv.Set.sumCompl (Set.range f))
    have hσ : ∀ j, σ (Sum.inl j) = f j := fun j => by simp [σ]
    let B : Matrix (Fin n) (Fin r) K := fun i j => (Y * A⁻¹) (σ (Sum.inr i)) j
    have hX : (Y * A⁻¹).submatrix σ id = Matrix.fromRows 1 B := by
      ext i j
      rcases i with i | i
      · have h1 :=
          congrFun (congrFun (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet)) i) j
        simpa [hσ, hA, Matrix.mul_apply] using h1
      · rfl
    obtain ⟨C, hC, hle⟩ := h n B ε hε
    refine ⟨A⁻¹ * C, by rw [Matrix.det_mul]; exact mul_ne_zero hAinv hC, ?_⟩
    have h2 : Matrix.fromRows 1 B * C = (Y * (A⁻¹ * C)).submatrix σ id := by
      rw [← hX, ← Matrix.mul_assoc]
      ext
      simp [Matrix.mul_apply]
    rwa [h2, H.colSum_submatrix_equiv, ← hX, H.plucker_submatrix_equiv,
      H.plucker_mul _ hAinv] at hle
  · intro h n B ε hε
    refine h.exists_colSum_le ?_ hε
    rw [← Matrix.mulVec_injective_iff]
    intro v w hvw
    have h1 := congrArg (· ∘ Sum.inl) hvw
    simpa [Matrix.fromRows_mulVec] using h1

/-- The bound `ρ r log r` for all ranks gives condition (S). -/
theorem hasS_of_forall_defectLE (h : ∀ r : ℕ, 1 ≤ r → H.DefectLE r (H.rho * r * Real.log r)) :
    H.HasS := by
  refine ⟨H.rho, fun r hr => (h r hr).mono ?_⟩
  have h1 : (0 : ℝ) < r := by exact_mod_cast hr
  exact mul_le_mul_of_nonneg_left (Real.log_le_log h1 (by linarith))
    (mul_nonneg H.rho_nonneg h1.le)

/-- The conditions `SatB (2 ^ k) n` for all `k` and `n` give condition (S). This is Lemma 6.3(b)
of the paper. The proof gives the constant `4 ρ` of the paper, which the statement does not
name. -/
theorem hasS_of_forall_satB (h : ∀ k n : ℕ, H.SatB (2 ^ k) n) : H.HasS := by
  refine ⟨4 * H.rho, fun r hr => ?_⟩
  set k := Nat.clog 2 r with hk
  have h1 : r ≤ 2 ^ k := Nat.le_pow_clog one_lt_two r
  have h2 : 2 ^ k ≤ 2 * r := by
    rcases hr.eq_or_lt with rfl | h'
    · simp [hk]
    · have h3 := Nat.pow_pred_clog_lt_self 2 h'
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.clog_pos one_lt_two h').ne'
      have hkj : k = j + 1 := hk.trans hj
      rw [hj] at h3
      rw [hkj]
      rw [pow_succ]
      simp only [Nat.pred_succ] at h3
      omega
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  refine (((H.forall_satB_iff_defectLE hpos).mp fun n => h k n).of_le hr h1).mono ?_
  have hρ := H.rho_nonneg
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hR1 : ((2 ^ k : ℕ) : ℝ) ≤ 2 * r := by exact_mod_cast h2
  have hR0 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hpos
  have hlog : Real.log ((2 ^ k : ℕ) : ℝ) ≤ 2 * Real.log (r + 1) := by
    have h4 : 2 * Real.log ((r : ℝ) + 1) = Real.log (((r : ℝ) + 1) ^ 2) := by
      rw [Real.log_pow]
      norm_num
    rw [h4]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hlog0 := Real.log_nonneg hR0
  calc H.rho * ((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ)
      ≤ H.rho * (2 * r) * (2 * Real.log (r + 1)) := by gcongr
    _ = 4 * H.rho * r * Real.log (r + 1) := by ring

variable {H} in
/-- Condition (S) implies that the defects have slow growth. -/
theorem HasS.slowGrowth (h : H.HasS) : H.SlowGrowth := by
  obtain ⟨C, hC⟩ := h
  intro κ hκ r₀
  have hc : 0 < 1 / ((|C| + 1) * (2 : ℝ) ^ κ) := by positivity
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp ((isLittleO_log_rpow_atTop hκ).bound hc)
  obtain ⟨N, hN⟩ := exists_nat_ge a
  refine ⟨max (max r₀ N) 1, le_trans (le_max_left _ _) (le_max_left _ _),
    (hC _ (le_max_right _ _)).mono ?_⟩
  set r := max (max r₀ N) 1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast le_max_right (max r₀ N) 1
  have hNr : (N : ℝ) ≤ r := by
    exact_mod_cast (le_max_right r₀ N).trans (le_max_left (max r₀ N) 1)
  have h1 := ha ((r : ℝ) + 1) (by linarith)
  have hL : 0 ≤ Real.log ((r : ℝ) + 1) := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hL,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  have h2 : ((r : ℝ) + 1) ^ κ ≤ 2 ^ κ * (r : ℝ) ^ κ := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hκ.le
  have hpos : 0 < (|C| + 1) * (2 : ℝ) ^ κ := by positivity
  have h3 : (|C| + 1) * Real.log ((r : ℝ) + 1) ≤ (r : ℝ) ^ κ := by
    calc (|C| + 1) * Real.log ((r : ℝ) + 1)
        ≤ (|C| + 1) * (1 / ((|C| + 1) * (2 : ℝ) ^ κ) * (2 ^ κ * (r : ℝ) ^ κ)) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = (r : ℝ) ^ κ := by field_simp
  calc C * r * Real.log ((r : ℝ) + 1)
      ≤ r * ((|C| + 1) * Real.log ((r : ℝ) + 1)) := by
        nlinarith [le_abs_self C, mul_nonneg (by linarith : (0 : ℝ) ≤ r) hL]
    _ ≤ r * (r : ℝ) ^ κ := by gcongr
    _ = (r : ℝ) ^ (1 + κ) := by rw [Real.rpow_add (by linarith), Real.rpow_one]

variable {H} in
/-- If the defects have slow growth, then all of them are finite. -/
theorem SlowGrowth.exists_defectLE (h : H.SlowGrowth) (r : ℕ) : ∃ c, H.DefectLE r c := by
  obtain ⟨R, hR, hd⟩ := h 1 one_pos r
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨1, fun m Y _ ε hε => ⟨1, by simp, ?_⟩⟩
    have h1 := H.neg_one_le_height (minors Y)
    simp only [colSum, Finset.univ_eq_empty, Finset.sum_empty, plucker]
    linarith
  · exact ⟨_, hd.of_le hr hR⟩

end P0102.GVFHeight
