module

public import Formalized.P0102.V4.Kernel
public import Formalized.P0160.LowerBound
public import Formalized.P0160.SmallBases

/-!
# Small bases of the kernel of a matrix

Let `B` be a matrix with few rows over a field with small bases, and let the heights of the rows be
at most `h`. Then the kernel of `B` has a basis whose heights have a sum of at most the number of
the rows times `h`, up to an error that depends only on the number of the columns
(`P0160.System.HasSmallBases.exists_kernel`).
-/

@[expose] public section

open P0102 Matrix

universe w

namespace P0160

section Field

variable {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K) {ι : Type} [Fintype ι]

/-- The kernel of a matrix over a field with small bases. -/
theorem exists_kernel_of_defect (hdef : ∀ k : ℕ, 1 ≤ k → H.DefectLE k (H.rho * k * Real.log k))
    [Nonempty ι] {β : Type} [Fintype β] (B : Matrix β ι K) {h : ℝ} (hh : 0 ≤ h)
    (hB : ∀ l, B l ≠ 0 → H.height (B l) ≤ h) :
    ∃ (k : ℕ) (f : Matrix ι (Fin k) K), (∃ g : Fin k → ι, (f.submatrix g id).det ≠ 0) ∧
      B * f = 0 ∧ k ≤ Fintype.card ι ∧ Fintype.card ι ≤ k + Fintype.card β ∧
        ∑ c, H.height (fun i => f i c) ≤ Fintype.card β * h +
          2 * H.rho * (Fintype.card ι * Real.log (Fintype.card ι)) + 1 := by
  classical
  -- independent rows
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K fun l => B l
  have : Fintype κ := Fintype.ofInjective a ha
  let e₀ := Fintype.equivFin κ
  set p := Fintype.card κ with hp
  let E : Matrix (Fin p) ι K := Matrix.of fun i => B (a (e₀.symm i))
  have hE : LinearIndependent K E.row := hli.comp _ e₀.symm.injective
  have hpβ : p ≤ Fintype.card β := Fintype.card_le_of_injective a ha
  -- the kernel
  have hrank : E.rank = p := by
    rw [hE.rank_matrix, Fintype.card_fin]
  let N := LinearMap.ker E.mulVecLin
  set k := Module.finrank K N with hk
  have hpk : p + k = Fintype.card ι := by
    have h1 := LinearMap.finrank_range_add_finrank_ker E.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have h2 : Module.finrank K (LinearMap.range E.mulVecLin) = p :=
      (finrank_range_mulVecLin E).trans hrank
    have h3 : Module.finrank K (LinearMap.ker E.mulVecLin) = k := rfl
    omega
  let b := Module.finBasis K N
  let Y : Matrix ι (Fin k) K := Matrix.of fun i c => (b c : ι → K) i
  have hY : LinearIndependent K Y.col :=
    b.linearIndependent.map' N.subtype (Submodule.ker_subtype N)
  have hEY : E * Y = 0 := by
    ext i c
    have h1 : E *ᵥ (b c : ι → K) = 0 := (b c).2
    exact congrFun h1 i
  have hBY (C : Matrix (Fin k) (Fin k) K) : B * (Y * C) = 0 := by
    have h1 : B * Y = 0 := by
      ext l c
      let φ : (ι → K) →ₗ[K] K := Fintype.linearCombination K fun i => (b c : ι → K) i
      have h2 : Submodule.span K (Set.range fun l => B l) ≤ LinearMap.ker φ := by
        rw [← hspan]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨i, rfl⟩
        have h3 := congrFun (congrFun hEY (e₀ i)) c
        rw [Matrix.mul_apply] at h3
        simpa [φ, Fintype.linearCombination_apply, E, Y] using h3
      have h3 := h2 (Submodule.subset_span ⟨l, rfl⟩)
      rw [Matrix.mul_apply]
      simpa [φ, Fintype.linearCombination_apply, Y] using h3
    rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]
  have hρ := H.rho_nonneg
  have hι : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hlogι : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg hι
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · have : IsEmpty (Fin k) := by
      rw [hk0]
      infer_instance
    refine ⟨k, Y, ⟨fun c => isEmptyElim c, ?_⟩, ?_, by omega, by omega, ?_⟩
    · rw [det_isEmpty]
      exact one_ne_zero
    · simpa using hBY 1
    · rw [Finset.univ_eq_empty, Finset.sum_empty]
      positivity
  -- the height of the kernel
  have h1 : H.plucker Y ≤ Fintype.card β * h + H.rho *
      (Fintype.card ι * Real.log (Fintype.card ι)) := by
    have h2 := H.plucker_eq_height_minors_of_mul_eq_zero hE hY hEY hpk
    have hET : LinearIndependent K Eᵀ.col := hE
    have h3 := H.plucker_le_colSum hET
    have h4 : H.colSum Eᵀ ≤ Fintype.card β * h := by
      refine (Finset.sum_le_card_nsmul _ _ h fun i _ => ?_).trans ?_
      · exact hB _ (hE.ne_zero i)
      · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpβ) hh
    have h5 : Real.log p.factorial ≤ Fintype.card ι * Real.log (Fintype.card ι) := by
      have h6 : (p.factorial : ℝ) ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι := by
        have h7 : p.factorial ≤ Fintype.card ι ^ Fintype.card ι :=
          (Nat.factorial_le_pow p).trans ((Nat.pow_le_pow_left (by omega) p).trans
            (Nat.pow_le_pow_right Fintype.card_pos (by omega)))
        exact_mod_cast h7
      refine (Real.log_le_log (by exact_mod_cast p.factorial_pos) h6).trans_eq ?_
      rw [Real.log_pow]
    rw [h2]
    exact h3.trans (add_le_add h4 (mul_le_mul_of_nonneg_left h5 hρ))
  -- a small basis
  let e := Fintype.equivFin ι
  have hY' : LinearIndependent K (Y.submatrix e.symm id).col := by
    rw [P0102.linearIndependent_col_iff] at hY ⊢
    obtain ⟨g, hg⟩ := Function.ne_iff.1 hY
    refine Function.ne_iff.2 ⟨e ∘ g, ?_⟩
    have h2 : ((Y.submatrix e.symm id).submatrix (e ∘ g) id) = Y.submatrix g id := by
      ext i j
      simp
    change ((Y.submatrix e.symm id).submatrix (e ∘ g) id).det ≠ 0
    rw [h2]
    exact hg
  obtain ⟨C, hC, hle⟩ := hdef k hk0 _ _ hY' 1 one_pos
  refine ⟨k, Y * C, ?_, hBY C, by omega, by omega, ?_⟩
  · rw [P0102.linearIndependent_col_iff] at hY
    obtain ⟨g, hg⟩ := Function.ne_iff.1 hY
    refine ⟨g, ?_⟩
    have h2 : (Y * C).submatrix g id = Y.submatrix g id * C := rfl
    rw [h2, det_mul]
    exact mul_ne_zero hg hC
  · have h2 : H.colSum (Y.submatrix e.symm id * C) = ∑ c, H.height fun i => (Y * C) i c := by
      refine Finset.sum_congr rfl fun c _ => ?_
      exact H.height_comp_equiv e.symm fun i => (Y * C) i c
    rw [h2, H.plucker_submatrix_equiv] at hle
    have h3 : H.rho * k * Real.log k ≤
        H.rho * (Fintype.card ι * Real.log (Fintype.card ι)) := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      have h4 : (k : ℝ) ≤ Fintype.card ι := by exact_mod_cast (by omega : k ≤ Fintype.card ι)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hρ
      exact mul_le_mul h4 (Real.log_le_log (by linarith) h4) (Real.log_nonneg hk1)
        (by linarith)
    linarith

end Field

namespace System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ}

/-- **Small bases of the kernel of a matrix.** See the explanation at the head of the file. -/
theorem HasSmallBases.exists_kernel (hsb : S.HasSmallBases) {J : Finset ℚ} {β ι : Type} [Fintype β]
    [Fintype ι] [Nonempty ι] {B : Matrix β ι S.L}
    (hBJ : ∀ l i, B l i ∈ S.sector a b J) {h : ℝ} (hh : 0 ≤ h)
    (hB : ∀ l, B l ≠ 0 → S.H.height (B l) ≤ h) :
    ∃ (k : ℕ) (f : Matrix ι (Fin k) S.L), (∀ i c, f i c ∈ S.sector a b J) ∧
      (∃ g : Fin k → ι, (f.submatrix g id).det ≠ 0) ∧
        B * f = 0 ∧ k ≤ Fintype.card ι ∧ Fintype.card ι ≤ k + Fintype.card β ∧
          ∑ c, S.H.height (fun i => f i c) ≤ Fintype.card β * h +
            2 * S.H.rho * (Fintype.card ι * Real.log (Fintype.card ι)) + 1 := by
  classical
  obtain ⟨F, hF, hBF⟩ := exists_forall_mem_sector (Finset.univ : Finset (β × ι))
    (c := fun p => B p.1 p.2) fun p _ => hBJ p.1 p.2
  let T := S.supp (J ∪ F)
  let B' : Matrix β ι T := Matrix.of fun l i => ⟨B l i, hBF (l, i) (Finset.mem_univ _)⟩
  have hBB' : B'.map T.subtype = B := rfl
  obtain ⟨k, f, ⟨g, hg⟩, h2, h3, h4, h5⟩ := exists_kernel_of_defect (S.H.comap T.subtype)
    (fun k hk => by
      rw [rho_comap]
      exact hsb (J ∪ F) k hk) B' hh fun l hl => hB l fun h0 => hl (by
        funext i
        exact Subtype.ext (congrFun h0 i))
  refine ⟨k, f.map T.subtype, fun i c => ⟨F, hF, (f i c).2⟩, ⟨g, ?_⟩, ?_, h3, h4, ?_⟩
  · have h6 : (f.map T.subtype).submatrix g id = T.subtype.mapMatrix (f.submatrix g id) := rfl
    rw [h6, ← RingHom.map_det]
    exact (map_ne_zero _).2 hg
  · rw [← hBB', ← Matrix.map_mul, h2]
    ext i j
    simp
  · rw [rho_comap] at h5
    exact h5

end System

end P0160
