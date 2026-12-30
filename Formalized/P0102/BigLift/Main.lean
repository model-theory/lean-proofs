module

public import Formalized.P0102.BigLift.Induction
public import Formalized.P0102.BigLift.Chain

/-!
# Bases of small height in extensions, with the constant `ρ r log r`

This file is the last step of the proof that is described below. One builds a tower of `r`
extensions; in each step one takes a vector of the column space whose height is almost the smallest
possible, over all extensions, among the vectors outside the span of the vectors chosen before
(`P0102.BigLift.IsStage`, `IsStage.succ`). The numbers obtained in this way satisfy the hypothesis
of `P0102.BigLift.sum_minima_le` (`IsStage.minHyp`).

* `P0102.BigLift.exists_ext_colSum_le` (Theorem A): a subspace of dimension `r` over a countable
  algebraically closed globally valued field has, in an extension, a basis whose heights have a sum
  of at most the Plücker height plus `ρ r log r + ε`.
* `P0102.BigLift.exists_extension_defectLE`: every globally valued field has an algebraically closed
  extension whose defect in every rank `r` is at most `ρ r log r`. It follows from Theorem A by
  `P0102.BigLift.exists_extension_defectLE_of_lift` (`Formalized.P0102.BigLift.Chain`).

The whole folder `BigLift` proves this without a hypothesis and without number fields. The proof has
six steps: 1. `Duality` (Proposition 1); 2. `Cost` (local norms, costs, Proposition 2); 3. `Forms`
(definitions), `Hilbert` (Proposition 3) and `Symmetric` (Lemma 5 and Proposition 4); 4. `Weights`
(Lemmas 6 and 7); 5. `Induction` (Proposition 8 and Theorem 9); 6. this file (Theorem A). Then
`Chain` goes from Theorem A to all fields and all ranks, and `Companion` has the linear criterion
and the model companion.
-/

@[expose] public section

universe w

namespace P0102.BigLift

open GVFHeight

variable {e : ℝ}

section LinearAlgebra

variable {F : Type*} [Field F]

/-- A subspace of dimension `r` is not contained in the span of fewer than `r` vectors. -/
theorem exists_notMem_span {m r k : ℕ} {M : Matrix (Fin m) (Fin r) F}
    (hM : LinearIndependent F M.col) (hk : k < r) (y : Fin k → Fin m → F) :
    ∃ z ∈ LinearMap.range M.mulVecLin, z ∉ Submodule.span F (Set.range y) := by
  by_contra hcon
  push Not at hcon
  have hmem (j : Fin r) : M.col j ∈ Submodule.span F (Set.range y) :=
    hcon _ (col_mem_range_mulVecLin M j)
  have hw : LinearIndependent F
      (fun j => (⟨M.col j, hmem j⟩ : Submodule.span F (Set.range y))) :=
    LinearIndependent.of_comp (Submodule.span F (Set.range y)).subtype hM
  have h1 := hw.fintype_card_le_finrank
  have h2 := finrank_range_le_card (R := F) y
  rw [Set.finrank] at h2
  simp only [Fintype.card_fin] at h1 h2
  omega

/-- A combination of linearly independent vectors whose last nonzero coefficient is the one of
`w k` is not in the span of the vectors before `w k`. -/
theorem sum_smul_notMem_span {V : Type*} [AddCommGroup V] [Module F V] {n : ℕ} {w : Fin n → V}
    (hw : LinearIndependent F w) (c : Fin n → F) (k : Fin n) (hk : c k ≠ 0)
    (h0 : ∀ j, k < j → c j = 0) : ∑ i, c i • w i ∉ Submodule.span F (w '' Set.Iio k) := by
  classical
  intro hmem
  have h1 : ∑ i ∈ Finset.univ.erase k, c i • w i ∈ Submodule.span F (w '' Set.Iio k) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with h | h
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
    · rw [h0 i h, zero_smul]
      exact Submodule.zero_mem _
  have h2 : c k • w k ∈ Submodule.span F (w '' Set.Iio k) := by
    have h3 := Submodule.sub_mem _ hmem h1
    rwa [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), add_sub_cancel_right] at h3
  exact hw.notMem_span_image (s := Set.Iio k) (lt_irrefl k) ((Submodule.smul_mem_iff _ hk).1 h2)

end LinearAlgebra

variable {K : Type w} [Field K] {H : GVFHeight e K} {m r : ℕ} {Y : Matrix (Fin m) (Fin r) K}
  {δ : ℝ}

/-- The first `k` steps of the tower: an extension `X`, linearly independent vectors `y j` of the
column space of `Y` over it, and numbers `ν j` such that the height of `y j` is at most `ν j + δ`
and every vector of the column space over a further extension that is not in the span of the
`y i` with `i < j` has height at least `ν j`. -/
structure IsStage (H : GVFHeight e K) (Y : Matrix (Fin m) (Fin r) K) (δ : ℝ) {k : ℕ}
    (X : Ext H) (y : Fin k → Fin m → X.F) (ν : Fin k → ℝ) : Prop where
  indep : LinearIndependent X.F y
  mem : ∀ j, y j ∈ LinearMap.range (Y.map X.hom).mulVecLin
  mono : ∀ i j, i ≤ j → ν i ≤ ν j
  nonneg : ∀ j, 0 ≤ ν j
  le : ∀ j, X.height.height (y j) ≤ ν j + δ
  min : ∀ (j : Fin k) (X' : Ext X.height) (z : Fin m → X'.F),
    z ∈ LinearMap.range (Y.map (X.trans X').hom).mulVecLin →
    z ∉ Submodule.span X'.F ((fun i => X'.hom ∘ y i) '' Set.Iio j) → ν j ≤ X'.height.height z

/-- The images of linearly independent vectors in an extension are linearly independent. -/
theorem linearIndependent_comp_hom {F F' : Type*} [Field F] [Field F'] (g : F →+* F') {k : ℕ}
    {y : Fin k → Fin m → F} (hy : LinearIndependent F y) :
    LinearIndependent F' fun i => g ∘ y i :=
  linearIndependent_col_map g (Y := (Matrix.of y).transpose) hy

/-- One more step of the tower. The new number is the infimum of the heights of the vectors of
the column space, over all extensions, that are not in the span of the vectors chosen before. -/
theorem IsStage.succ {k : ℕ} {X : Ext H} {y : Fin k → Fin m → X.F} {ν : Fin k → ℝ}
    (h : IsStage H Y δ X y ν) (hY : LinearIndependent K Y.col) (hδ : 0 < δ) (hk : k < r) :
    ∃ (X₁ : Ext H) (y₁ : Fin (k + 1) → Fin m → X₁.F) (ν₁ : Fin (k + 1) → ℝ),
      IsStage H Y δ X₁ y₁ ν₁ := by
  classical
  let S : Set ℝ := {t | ∃ (X' : Ext X.height) (z : Fin m → X'.F),
    z ∈ LinearMap.range (Y.map (X.trans X').hom).mulVecLin ∧
    z ∉ Submodule.span X'.F (Set.range fun i => X'.hom ∘ y i) ∧ X'.height.height z = t}
  have hS0 : ∀ t ∈ S, 0 ≤ t := by
    rintro t ⟨X', z, -, hz, rfl⟩
    exact X'.height.height_nonneg fun h0 => hz (h0 ▸ Submodule.zero_mem _)
  have hSne : S.Nonempty := by
    obtain ⟨z, hz, hz'⟩ := exists_notMem_span (linearIndependent_col_map X.hom hY) hk y
    exact ⟨_, Ext.refl X.height, z, hz, hz', rfl⟩
  have hSb : BddBelow S := ⟨0, hS0⟩
  obtain ⟨t, ⟨X', z, hz, hz', rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hSne (lt_add_of_pos_right (sInf S) hδ)
  have hνS : ∀ j, ν j ≤ sInf S := fun j => le_csInf hSne (by
    rintro t ⟨X'', z', hz1, hz2, rfl⟩
    exact h.min j X'' z' hz1 fun hc => hz2 (Submodule.span_mono (Set.image_subset_range _ _) hc))
  let y₁ : Fin (k + 1) → Fin m → X'.F := Fin.snoc (fun i => X'.hom ∘ y i) z
  let ν₁ : Fin (k + 1) → ℝ := Fin.snoc ν (sInf S)
  have hy₁ (i : Fin k) : y₁ i.castSucc = X'.hom ∘ y i := Fin.snoc_castSucc _ _ _
  have hy₁' : y₁ (Fin.last k) = z := Fin.snoc_last _ _
  have hν₁ (i : Fin k) : ν₁ i.castSucc = ν i := Fin.snoc_castSucc _ _ _
  have hν₁' : ν₁ (Fin.last k) = sInf S := Fin.snoc_last _ _
  refine ⟨X.trans X', y₁, ν₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact linearIndependent_finSnoc.2 ⟨linearIndependent_comp_hom X'.hom h.indep, hz'⟩
  · intro j
    induction j using Fin.lastCases with
    | last => rw [hy₁']; exact hz
    | cast j => rw [hy₁]; exact comp_mem_range_mulVecLin X'.hom (h.mem j)
  · intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact le_rfl
      | cast i => rw [hν₁, hν₁']; exact hνS i
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
      | cast i => rw [hν₁, hν₁]; exact h.mono i j (Fin.castSucc_le_castSucc_iff.1 hij)
  · intro j
    induction j using Fin.lastCases with
    | last => rw [hν₁']; exact le_csInf hSne hS0
    | cast j => rw [hν₁]; exact h.nonneg j
  · intro j
    induction j using Fin.lastCases with
    | last => rw [hν₁', hy₁']; exact hlt.le
    | cast j => rw [hν₁, hy₁]; exact (X'.height_hom (y j)).trans_le (h.le j)
  · intro j X'' z' hz1 hz2
    induction j using Fin.lastCases with
    | last =>
      rw [hν₁']
      refine csInf_le hSb ⟨X'.trans X'', z', hz1, fun hc => hz2 (Submodule.span_mono ?_ hc), rfl⟩
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, Fin.castSucc_lt_last i, by
        change X''.hom ∘ y₁ i.castSucc = _
        rw [hy₁]
        rfl⟩
    | cast j =>
      rw [hν₁]
      refine h.min j (X'.trans X'') z' hz1 fun hc => hz2 (Submodule.span_mono ?_ hc)
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.2 hi, by
        change X''.hom ∘ y₁ i.castSucc = _
        rw [hy₁]
        rfl⟩

/-- The tower exists up to every step `k ≤ r`. -/
theorem exists_isStage [Countable K] [IsAlgClosed K] (H : GVFHeight e K)
    (Y : Matrix (Fin m) (Fin r) K) (hY : LinearIndependent K Y.col) (hδ : 0 < δ) :
    ∀ k ≤ r, ∃ (X : Ext H) (y : Fin k → Fin m → X.F) (ν : Fin k → ℝ), IsStage H Y δ X y ν
  | 0, _ => ⟨Ext.refl H, Fin.elim0, Fin.elim0, linearIndependent_empty_type, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | k + 1, hk => by
    obtain ⟨X, y, ν, h⟩ := exists_isStage H Y hY hδ k (Nat.le_of_succ_le hk)
    exact h.succ hY hδ hk

/-- At the end of the tower the matrix of the chosen vectors satisfies the hypothesis on the
minima. -/
theorem IsStage.minHyp {X : Ext H} {y : Fin r → Fin m → X.F} {ν : Fin r → ℝ}
    (h : IsStage H Y δ X y ν) : MinHyp X.height (Matrix.of y).transpose ν := by
  intro F _ _ H' f hf c k hck hc0
  obtain ⟨H₁, hH₁⟩ := H'.exists_algebraicClosure
  have : Countable (AlgebraicClosure F) := countable_algebraicClosure F
  let g : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  let X' : Ext X.height := ⟨AlgebraicClosure F, H₁, g.comp f, fun x => (hH₁ (f ∘ x)).trans (hf x)⟩
  have key : g ∘ ((Matrix.of y).transpose.map f).mulVec c = ∑ i, g (c i) • (X'.hom ∘ y i) := by
    funext a
    simp [Matrix.mulVec, dotProduct, X', mul_comm]
  have h1 := h.min k X' (g ∘ ((Matrix.of y).transpose.map f).mulVec c) ?_ ?_
  · rwa [height_comp_ringHom hH₁] at h1
  · rw [key]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (comp_mem_range_mulVecLin X'.hom (h.mem i))
  · rw [key]
    exact sum_smul_notMem_span (linearIndependent_comp_hom X'.hom h.indep) (fun i => g (c i)) k
      ((map_ne_zero g).2 hck) fun j hj => by rw [hc0 j hj, map_zero]

/-- **Theorem A.** A subspace of dimension `r` over a countable algebraically closed globally valued
field has, for every `ε > 0`, a basis over a countable algebraically closed extension whose heights
have a sum of at most the Plücker height plus `ρ r log r + ε`. -/
theorem exists_ext_colSum_le {K : Type w} [Field K] [Countable K] [IsAlgClosed K]
    (H : GVFHeight e K) {m r : ℕ} (Y : Matrix (Fin m) (Fin r) K)
    (hY : LinearIndependent K Y.col) (ε : ℝ) (hε : 0 < ε) :
    ∃ (X : Ext H) (C : Matrix (Fin r) (Fin r) X.F), C.det ≠ 0 ∧
      X.height.colSum (Y.map X.hom * C) ≤ H.plucker Y + H.rho * r * Real.log r + ε := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  obtain ⟨X, y, ν, h⟩ := exists_isStage H Y hY (div_pos hε hr) r le_rfl
  have hB : LinearIndependent X.F (Matrix.of y).transpose.col := h.indep
  obtain ⟨C, hC, hYC⟩ := exists_mul_eq_of_mem_range hB fun j => h.mem j
  refine ⟨X, C, hC, ?_⟩
  have h1 := sum_minima_le X.height _ hB ν (fun i j hij => h.mono i j hij) h.nonneg h.minHyp
  have h2 : X.height.plucker (Matrix.of y).transpose = H.plucker Y := by
    rw [← hYC, plucker_mul _ _ hC, X.plucker_map]
  have h3 : X.height.colSum (Matrix.of y).transpose ≤ ∑ k, ν k + r * (ε / (r + 1)) :=
    calc X.height.colSum (Matrix.of y).transpose
        = ∑ j, X.height.height (y j) := rfl
      _ ≤ ∑ j, (ν j + ε / (r + 1)) := Finset.sum_le_sum fun j _ => h.le j
      _ = ∑ k, ν k + r * (ε / (r + 1)) := by simp [Finset.sum_add_distrib]
  have h4 : (r : ℝ) * (ε / (r + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ hr]
    nlinarith
  rw [hYC]
  rw [h2, X.rho_eq] at h1
  linarith

/-- Every globally valued field has an algebraically closed extension whose defect in every rank
`r` is at most `ρ r log r`. (From `exists_ext_colSum_le` as in `Extensions/Relative` and
`Extensions/Chain`, with the constant `r log r` in the place of `siegelConst r`.) -/
theorem exists_extension_defectLE {L : Type w} [Field L] (H : GVFHeight e L) :
    ∃ (U : Type w) (_ : Field U) (_ : IsAlgClosed U) (H' : GVFHeight e U) (g : L →+* U),
      (∀ {n : ℕ} (x : Fin n → L), H'.toFun (g ∘ x) = H.toFun x) ∧
        ∀ r : ℕ, H'.DefectLE r (H'.rho * r * Real.log r) := by
  obtain ⟨U, _, _, H', g, hg, h⟩ := exists_extension_defectLE_of_lift
    (c := fun r : ℕ => r * Real.log r)
    (fun K _ _ _ H₁ m r Y hY ε hε => by
      obtain ⟨X, C, hC, h⟩ := exists_ext_colSum_le H₁ Y hY ε hε
      exact ⟨X, C, hC, by rwa [← mul_assoc]⟩) H
  exact ⟨U, _, inferInstance, H', g, hg, fun r => by rw [mul_assoc]; exact h r⟩

end P0102.BigLift
