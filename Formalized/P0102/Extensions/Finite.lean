module

public import Formalized.P0102.Extensions.Siegel
public import Formalized.P0102.V4.Countable

/-!
# Short bases for finitely many subspaces at once

Assume the statement `P0102.HasPlaneLift` on planes.

* `P0102.GVFHeight.IsGoodBasis`: a matrix `B` whose columns form a basis of the column space of a
  matrix `Y`, with a bound for the sum of the heights of the columns, such that every column has
  an entry `1`. Then the heights of all entries of `B` are at most this bound.
* `P0102.GVFHeight.exists_ext_forall`: finitely many subspaces over a countable algebraically
  closed globally valued field have such bases over one countable algebraically closed extension.
* `P0102.GVFHeight.exists_stage`: for finitely many matrices over an algebraically closed globally
  valued field `L` of any cardinality there are a countable subfield that contains their entries
  and an extension of this subfield with such bases.
-/

@[expose] public section

universe w

namespace P0102

open scoped Matrix

/-- The type of all matrices over `K` with finitely many rows and columns. -/
abbrev Mat (K : Type w) : Type w := Σ m : ℕ, Σ r : ℕ, Matrix (Fin m) (Fin r) K

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K]

/-- The columns of `B` form a basis of the column space of `Y`, the sum of their heights is at
most `b`, and every column has an entry `1`. -/
def IsGoodBasis (H : GVFHeight e K) {m r : ℕ} (Y : Matrix (Fin m) (Fin r) K) (b : ℝ)
    (B : Matrix (Fin m) (Fin r) K) : Prop :=
  (∃ C : Matrix (Fin r) (Fin r) K, C.det ≠ 0 ∧ Y * C = B) ∧ H.colSum B ≤ b ∧ ∀ j, ∃ i, B i j = 1

variable {H : GVFHeight e K} {m r : ℕ} {Y B : Matrix (Fin m) (Fin r) K} {b : ℝ}

/-- A basis remains a basis of the same kind in an extension. -/
theorem IsGoodBasis.map (h : H.IsGoodBasis Y b B) {F : Type w} [Field F] {H' : GVFHeight e F}
    {g : K →+* F} (hg : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (g ∘ x) = H.toFun x) :
    H'.IsGoodBasis (Y.map g) b (B.map g) := by
  obtain ⟨⟨C, hC, hYC⟩, hle, h1⟩ := h
  refine ⟨⟨C.map g, ?_, ?_⟩, ?_, fun j => ?_⟩
  · have h2 : (C.map g).det = g C.det := (RingHom.map_det g C).symm
    rw [h2]
    exact (map_ne_zero g).2 hC
  · rw [← hYC, Matrix.map_mul]
  · refine le_of_eq_of_le ?_ hle
    exact Finset.sum_congr rfl fun j _ => height_comp_ringHom hg fun i => B i j
  · obtain ⟨i, hi⟩ := h1 j
    exact ⟨i, by rw [Matrix.map_apply, hi, map_one]⟩

/-- The heights of the entries of the basis are at most the bound for the sum. -/
theorem IsGoodBasis.ht_le (h : H.IsGoodBasis Y b B) (i : Fin m) (j : Fin r) :
    H.ht (B i j) ≤ b := by
  obtain ⟨-, hle, h1⟩ := h
  have h0 (l : Fin r) : (fun i => B i l) ≠ 0 := by
    obtain ⟨i', hi'⟩ := h1 l
    exact Function.ne_iff.2 ⟨i', by rw [hi']; exact one_ne_zero⟩
  obtain ⟨i', hi'⟩ := h1 j
  have h2 : H.ht (B i j) ≤ H.height fun i => B i j := by
    rw [← H.height_pair]
    have h3 : ![B i j, 1] = (fun i => B i j) ∘ ![i, i'] := by
      funext l
      fin_cases l
      · rfl
      · exact hi'.symm
    rw [h3]
    exact H.height_comp_le _ _
  have h4 : (H.height fun i => B i j) ≤ H.colSum B :=
    Finset.single_le_sum (f := fun l => H.height fun i => B i l)
      (fun l _ => H.height_nonneg (h0 l)) (Finset.mem_univ j)
  exact h2.trans (h4.trans hle)

/-- A basis with a small sum of heights can be changed so that every vector has an entry `1`. -/
theorem exists_isGoodBasis (hY : LinearIndependent K Y.col) {C : Matrix (Fin r) (Fin r) K}
    (hC : C.det ≠ 0) (h : H.colSum (Y * C) ≤ b) : ∃ B, H.IsGoodBasis Y b B := by
  have h0 := linearIndependent_col_mul hY hC
  choose i hi using fun j => Function.ne_iff.1 (h0.ne_zero j)
  have hi' (j : Fin r) : (Y * C) (i j) j ≠ 0 := hi j
  refine ⟨Y * C * Matrix.diagonal fun j => ((Y * C) (i j) j)⁻¹,
    ⟨C * Matrix.diagonal fun j => ((Y * C) (i j) j)⁻¹, ?_, (Matrix.mul_assoc _ _ _).symm⟩, ?_,
    fun j => ⟨i j, ?_⟩⟩
  · rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero hC (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero (hi' j))
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) h
    rw [← H.height_mul_left (inv_ne_zero (hi' j)) fun l => (Y * C) l j]
    congr 1
    funext l
    rw [Matrix.mul_diagonal, mul_comm]
  · rw [Matrix.mul_diagonal, mul_inv_cancel₀ (hi' j)]

/-- Finitely many subspaces over a countable algebraically closed globally valued field have
bases with small sums of heights over one countable algebraically closed extension. -/
theorem exists_ext_forall (hL : HasPlaneLift.{w}) [Countable K] [IsAlgClosed K]
    (H : GVFHeight e K) (T : Finset (Mat K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : Ext H, ∀ t ∈ T, LinearIndependent K t.2.2.col →
      ∃ B, X.height.IsGoodBasis (t.2.2.map X.hom)
        (H.plucker t.2.2 + siegelConst t.2.1 * H.rho + ε) B := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Ext.refl H, fun t ht => absurd ht (Finset.notMem_empty t)⟩
  | insert t T _ ih =>
    obtain ⟨X₁, h₁⟩ := ih
    have key : ∃ X₂ : Ext X₁.height, LinearIndependent K t.2.2.col →
        ∃ B, X₂.height.IsGoodBasis (t.2.2.map (X₁.trans X₂).hom)
          (H.plucker t.2.2 + siegelConst t.2.1 * H.rho + ε) B := by
      obtain ⟨m, r, Y⟩ := t
      by_cases hLI : LinearIndependent K Y.col
      swap
      · exact ⟨Ext.refl _, fun h => absurd h hLI⟩
      obtain _ | r := r
      · refine ⟨Ext.refl _, fun _ => ⟨Y.map (X₁.trans (Ext.refl _)).hom, ⟨1, by simp, ?_⟩, ?_,
          fun j => j.elim0⟩⟩
        · ext i j
          exact j.elim0
        · have h1 : 0 ≤ H.plucker Y := H.height_nonneg (minors_ne_zero hLI)
          have h2 := mul_nonneg (siegelConst_nonneg 0) H.rho_nonneg
          simp only [colSum, Finset.univ_eq_empty, Finset.sum_empty]
          linarith
      · obtain ⟨X₂, C, hC, hle⟩ := exists_ext_colSum_le hL r X₁.height (Y.map X₁.hom)
          (linearIndependent_col_map X₁.hom hLI) ε hε
        rw [X₁.plucker_map, X₁.rho_eq] at hle
        refine ⟨X₂, fun _ => exists_isGoodBasis ?_ hC hle⟩
        exact linearIndependent_col_map X₂.hom (linearIndependent_col_map X₁.hom hLI)
    obtain ⟨X₂, h₂⟩ := key
    refine ⟨X₁.trans X₂, fun s hs hLI => ?_⟩
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact h₂ hLI
    · obtain ⟨B, hB⟩ := h₁ s hs hLI
      exact ⟨B.map X₂.hom, hB.map X₂.toFun_hom⟩

/-- For finitely many matrices over an algebraically closed globally valued field `L` there are a
countable algebraically closed subfield that contains their entries, and an extension of this
subfield in which their column spaces have bases with small sums of heights. -/
theorem exists_stage (hL : HasPlaneLift.{w}) {L : Type w} [Field L] [IsAlgClosed L]
    (H : GVFHeight e L) (T : Finset (Mat L)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K₀ : Type w) (_ : Field K₀) (i : K₀ →+* L) (X : Ext (H.comap i)), ∀ t ∈ T,
      ∃ Y₀ : Matrix (Fin t.1) (Fin t.2.1) K₀, Y₀.map i = t.2.2 ∧
        (LinearIndependent L t.2.2.col → ∃ B, X.height.IsGoodBasis (Y₀.map X.hom)
          (H.plucker t.2.2 + siegelConst t.2.1 * H.rho + ε) B) := by
  classical
  have hA : (⋃ t ∈ T, Set.range fun p : Fin t.1 × Fin t.2.1 => t.2.2 p.1 p.2).Countable :=
    Set.Countable.biUnion T.countable_toSet fun t _ => Set.countable_range _
  obtain ⟨K₀, _, _, _, i, hi, -⟩ := H.exists_countable_isAlgClosed hA
  have hi' (t : Mat L) (ht : t ∈ T) (a : Fin t.1) (b : Fin t.2.1) : ∃ y, i y = t.2.2 a b :=
    hi (Set.mem_biUnion ht ⟨(a, b), rfl⟩)
  let pull (t : Mat L) : Mat K₀ :=
    if ht : t ∈ T then ⟨t.1, t.2.1, Matrix.of fun a b => (hi' t ht a b).choose⟩ else ⟨0, 0, 0⟩
  obtain ⟨X, hX⟩ := exists_ext_forall hL (H.comap i) (T.image pull) hε
  refine ⟨K₀, _, i, X, fun t ht => ?_⟩
  have hp : pull t = ⟨t.1, t.2.1, Matrix.of fun a b => (hi' t ht a b).choose⟩ := by
    simp only [pull, ht, ↓reduceDIte]
  have hmap : (Matrix.of fun a b => (hi' t ht a b).choose).map i = t.2.2 := by
    ext a b
    exact (hi' t ht a b).choose_spec
  refine ⟨_, hmap, fun hLI => ?_⟩
  have h1 := hX (pull t) (Finset.mem_image_of_mem _ ht)
  rw [hp] at h1
  have hf : ∀ {n : ℕ} (x : Fin n → K₀), H.toFun (i ∘ x) = (H.comap i).toFun x := fun _ => rfl
  have h2 : (H.comap i).plucker (Matrix.of fun a b => (hi' t ht a b).choose) =
      H.plucker t.2.2 := by
    rw [← plucker_map hf, hmap]
  have h3 : (H.comap i).rho = H.rho := (rho_eq_of_ringHom _ hf).symm
  rw [h2, h3] at h1
  refine h1 ?_
  rw [linearIndependent_col_iff] at hLI ⊢
  obtain ⟨f, hf'⟩ := Function.ne_iff.1 hLI
  refine Function.ne_iff.2 ⟨f, fun h0 => hf' ?_⟩
  have h4 : minors t.2.2 f =
      i (minors (Matrix.of fun a b => (hi' t ht a b).choose) f) :=
    (congrArg (fun M => minors M f) hmap).symm.trans (RingHom.map_det i _).symm
  rw [h4, h0]
  exact map_zero i

end GVFHeight

end P0102
