module

public import Formalized.P0160.ColumnChoice
public import Formalized.P0160.Recurrence
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Good representations of sums of products at an active place

Let `p` and `q` be two positions of a system, and let `K` be the field of the elements with support
outside of the interval. We consider sums `z i = ∑ k, e k * ψ i k` for elements `e k` with the
position `p` and elements `ψ i k` with the position `q`. For an invertible matrix `V` over `K` the
sum does not change if `e` is replaced by `V e` and `ψ i` by `ψ i V⁻¹`. We show that almost every
place at which the field of `p` is not trivial has the following property: the matrix can be chosen
such that the entries of `ψ i V⁻¹` have absolute values of at most `exp ε`, and those of `V e` have
absolute values of at most `exp ε` times the maximum of the `|z i|`
(`P0160.System.exists_matrix_of_active`).

The rows of `V` are images of vectors `ψ i` under shifts that fix `p` and move `q` out of the
interval, and among the images with almost the same absolute values we choose `r` vectors with an
almost maximal determinant (`P0160.exists_max_det`).
-/

@[expose] public section

open P0102 Function Matrix

universe w

namespace P0160

/-- Vectors with an almost maximal determinant. -/
theorem exists_max_det {L : Type*} [Field L] (v : AbsoluteValue L ℝ) {r : ℕ}
    {𝒱 U : Set (Fin r → L)} {M : ℝ} (hM : ∀ x ∈ 𝒱, ∀ k, v (x k) ≤ M)
    (hne : ∃ V : Matrix (Fin r) (Fin r) L, (∀ j, V j ∈ 𝒱) ∧ V.det ≠ 0)
    (h : ∀ V : Matrix (Fin r) (Fin r) L, (∀ j, V j ∈ 𝒱) → ∀ j, ∀ u ∈ U, ∀ ε > 0, ∃ u' ∈ 𝒱,
      v (V.updateRow j u).det ≤ Real.exp ε * v (V.updateRow j u').det) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Matrix (Fin r) (Fin r) L, (∀ j, V j ∈ 𝒱) ∧ V.det ≠ 0 ∧
      ∀ u ∈ U, ∀ j, v (V.updateRow j u).det ≤ Real.exp ε * v V.det := by
  set T : Set ℝ := {x | ∃ V : Matrix (Fin r) (Fin r) L, (∀ j, V j ∈ 𝒱) ∧ v V.det = x}
  have hbdd : BddAbove T := ⟨_, by
    rintro x ⟨V, hV, rfl⟩
    exact Matrix.det_le (x := M) fun i j => hM _ (hV i) j⟩
  obtain ⟨V₀, hV₀, hV₀d⟩ := hne
  have hpos : 0 < sSup T := (v.pos hV₀d).trans_le (le_csSup hbdd ⟨V₀, hV₀, rfl⟩)
  have hlt : Real.exp (-(ε / 2)) * sSup T < sSup T := by
    have : Real.exp (-(ε / 2)) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith)
    nlinarith
  have hT : T.Nonempty := ⟨_, V₀, hV₀, rfl⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hVT⟩ := exists_lt_of_lt_csSup hT hlt
  have hVpos : 0 < v V.det := lt_trans (by positivity) hVT
  refine ⟨V, hV, (v.pos_iff).1 hVpos, fun u hu j => ?_⟩
  obtain ⟨u', hu', h1⟩ := h V hV j u hu (ε / 2) (by linarith)
  have h2 : v (V.updateRow j u').det ≤ sSup T := le_csSup hbdd ⟨_, fun j' => by
    by_cases hj : j' = j
    · rw [hj, updateRow_self]
      exact hu'
    · rw [updateRow_ne hj]
      exact hV j', rfl⟩
  have h3 : sSup T ≤ Real.exp (ε / 2) * v V.det := by
    rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)] at hVT
    exact hVT.le
  calc v (V.updateRow j u).det ≤ Real.exp (ε / 2) * v (V.updateRow j u').det := h1
    _ ≤ Real.exp (ε / 2) * (Real.exp (ε / 2) * v V.det) := by
        gcongr
        exact h2.trans h3
    _ = Real.exp ε * v V.det := by
        rw [← mul_assoc, ← Real.exp_add, add_halves]

theorem abv_le_of_abs_lg_sub_lt {e : ℝ} {L : Type w} [Field L] {H : GVFHeight e L} (R : H.Repr)
    {w : R.Ω} {τ : L →+* L} {z : L} {ε : ℝ} (h : |lg R w (τ z) - lg R w z| < ε) :
    R.abv w (τ z) ≤ Real.exp ε * R.abv w z ∧ R.abv w z ≤ Real.exp ε * R.abv w (τ z) := by
  by_cases hz : z = 0
  · simp [hz]
  have hz' : τ z ≠ 0 := (map_ne_zero τ).2 hz
  rw [← exp_lg R w hz, ← exp_lg R w hz', ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
    Real.exp_le_exp]
  constructor <;> linarith [(abs_lt.1 h).1, (abs_lt.1 h).2]

namespace System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} (R : S.H.Repr)

/-- The property of a place that is proved in `P0160.System.ae_exists_shift_out`. -/
def Recurs (a b p q : ℚ) (w : R.Ω) : Prop :=
  ∀ F : Finset ℚ, IsOuter a b F → ∀ (n : ℕ) (z : Fin n → S.L),
    (∀ k, z k ∈ S.sector a b {p, q}) → ∀ ε > 0, ∃ ρ : ℚ ↪o ℚ, ρ q = q ∧ (∀ f ∈ F, ρ f = f) ∧
      (ρ p < a ∨ b < ρ p) ∧ ∀ k, |lg R w (S.shift ρ (z k)) - lg R w (z k)| < ε

theorem Recurs.exists_shift {p q : ℚ} {w : R.Ω} (h : Recurs R a b p q w) {F : Finset ℚ}
    (hF : IsOuter a b F) {ι : Type*} [Finite ι] {z : ι → S.L} (hz : ∀ k, z k ∈ S.sector a b {p, q})
    {ε : ℝ} (hε : 0 < ε) : ∃ ρ : ℚ ↪o ℚ, ρ q = q ∧ (∀ f ∈ F, ρ f = f) ∧ (ρ p < a ∨ b < ρ p) ∧
      ∀ k, R.abv w (S.shift ρ (z k)) ≤ Real.exp ε * R.abv w (z k) ∧
        R.abv w (z k) ≤ Real.exp ε * R.abv w (S.shift ρ (z k)) := by
  obtain ⟨n, ⟨E⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨ρ, h1, h2, h3, h4⟩ := h F hF n (z ∘ E.symm) (fun k => hz _) ε hε
  refine ⟨ρ, h1, h2, h3, fun k => ?_⟩
  have h5 := h4 (E k)
  rw [Function.comp_apply, Equiv.symm_apply_apply] at h5
  exact abv_le_of_abs_lg_sub_lt R h5

/-- At a place `w` at which the position `p` recurs when the position `q` is fixed, a sum of
products of elements with the position `q` and elements with the position `p` has a representation
without cancellation. -/
theorem exists_matrix_of_active {p q : ℚ} {w : R.Ω} (hrec : Recurs R a b p q w) {r : ℕ}
    {ι ι' : Type*} [Finite ι] [Finite ι'] {x : ι' → Fin r → S.L}
    (hx : ∀ i k, x i k ∈ S.sector a b {q}) {ψ : ι → Fin r → S.L}
    (hψ : ∀ i k, ψ i k ∈ S.sector a b {p})
    (hli : ∀ c : Fin r → S.sector a b ∅, (∀ i, ∑ k, (c k : S.L) * ψ i k = 0) → c = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ V : Matrix (Fin r) (Fin r) (S.sector a b ∅), V.det ≠ 0 ∧
      (∀ i' j, R.abv w (∑ k, (V j k : S.L) * x i' k) ≤
        Real.exp ε * ⨆ i, R.abv w (∑ k, x i' k * ψ i k)) ∧
      ∀ i j, R.abv w (∑ k, ψ i k * (V⁻¹ k j : S.sector a b ∅)) ≤ Real.exp ε := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  let K := S.sector a b ∅
  -- the supports
  obtain ⟨F₁, hF₁, hxF⟩ := exists_forall_mem_sector (Finset.univ : Finset (ι' × Fin r))
    (c := fun y => x y.1 y.2) fun y _ => hx y.1 y.2
  obtain ⟨F₂, hF₂, hψF⟩ := exists_forall_mem_sector (Finset.univ : Finset (ι × Fin r))
    (c := fun y => ψ y.1 y.2) fun y _ => hψ y.1 y.2
  set F₀ := F₁ ∪ F₂
  have hF₀ : IsOuter a b F₀ := hF₁.union hF₂
  have hpq : ({p} : Finset ℚ) ⊆ {p, q} := by simp
  have hqq : ({q} : Finset ℚ) ⊆ {p, q} := by simp
  -- the admissible shifts
  let Good (ρ : ℚ ↪o ℚ) : Prop := ρ q = q ∧ (∀ f ∈ F₀, ρ f = f) ∧ (ρ p < a ∨ b < ρ p) ∧
    (∀ i k, R.abv w (S.shift ρ (ψ i k)) ≤ Real.exp ε * R.abv w (ψ i k)) ∧
    ∀ i' i, R.abv w (S.shift ρ (∑ k, x i' k * ψ i k)) ≤
      Real.exp ε * R.abv w (∑ k, x i' k * ψ i k)
  have hfix {ρ} (hρ : Good ρ) (i' k) : S.shift ρ (x i' k) = x i' k := by
    refine shift_eq_self (hxF (i', k) (Finset.mem_univ _)) fun f hf => ?_
    rcases Finset.mem_union.1 hf with hf | hf
    · rw [Finset.mem_singleton.1 hf, hρ.1]
    · exact hρ.2.1 f (Finset.mem_union_left _ hf)
  have hout {ρ} (hρ : Good ρ) (i k) : S.shift ρ (ψ i k) ∈ S.sector a b ∅ := by
    refine ⟨insert (ρ p) F₂, fun f hf => ?_, mem_supp_of_subset (fun f hf => ?_)
      (S.shift_mem_supp ρ (hψF (i, k) (Finset.mem_univ _)))⟩
    · rcases Finset.mem_insert.1 hf with rfl | hf
      exacts [hρ.2.2.1, hF₂ f hf]
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hf
      rcases Finset.mem_union.1 hg with hg | hg
      · rw [Finset.mem_singleton.1 hg]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · refine Finset.mem_union_right _ (Finset.mem_insert_of_mem ?_)
        rwa [show ρ.toEmbedding g = g from hρ.2.1 g (Finset.mem_union_right _ hg)]
  -- admissible shifts that approximate finitely many further elements
  have hgood {F : Finset ℚ} (hF : IsOuter a b F) {ε' : ℝ} (hε' : 0 < ε') {κ : Type} [Finite κ]
      {z : κ → S.L} (hz : ∀ k, z k ∈ S.sector a b {p}) : ∃ ρ, Good ρ ∧ (∀ f ∈ F, ρ f = f) ∧
        ∀ k, R.abv w (z k) ≤ Real.exp ε' * R.abv w (S.shift ρ (z k)) := by
    obtain ⟨ρ, h1, h2, h3, h4⟩ := hrec.exists_shift R (hF₀.union hF)
      (ι := (ι × Fin r) ⊕ (ι' × ι) ⊕ κ) (z := Sum.elim (fun y => ψ y.1 y.2)
        (Sum.elim (fun y => ∑ k, x y.1 k * ψ y.2 k) z)) (by
          rintro (y | y | y)
          · exact sector_mono hpq (hψ y.1 y.2)
          · change ∑ k, x y.1 k * ψ y.2 k ∈ _
            exact sum_mem fun k _ => mul_mem (sector_mono hqq (hx y.1 k))
              (sector_mono hpq (hψ y.2 k))
          · exact sector_mono hpq (hz y)) (ε := min ε ε') (lt_min hε hε')
    have hle {ε₁ c : ℝ} (hc : 0 ≤ c) (h : min ε ε' ≤ ε₁) :
        Real.exp (min ε ε') * c ≤ Real.exp ε₁ * c :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) hc
    refine ⟨ρ, ⟨h1, fun f hf => h2 f (Finset.mem_union_left _ hf), h3,
      fun i k => (h4 (.inl (i, k))).1.trans (hle ((R.abv w).nonneg _) (min_le_left _ _)),
      fun i' i => (h4 (.inr (.inl (i', i)))).1.trans (hle ((R.abv w).nonneg _) (min_le_left _ _))⟩,
      fun f hf => h2 f (Finset.mem_union_right _ hf),
      fun k => (h4 (.inr (.inr k))).2.trans (hle ((R.abv w).nonneg _) (min_le_right _ _))⟩
  -- the vectors
  let 𝒱 : Set (Fin r → S.L) := {v | ∃ i ρ, Good ρ ∧ v = fun k => S.shift ρ (ψ i k)}
  have hV𝒱 {v} (hv : v ∈ 𝒱) (k) : v k ∈ S.sector a b ∅ := by
    obtain ⟨i, ρ, hρ, rfl⟩ := hv
    exact hout hρ i k
  obtain ⟨M, hM⟩ : ∃ M, ∀ i k, R.abv w (ψ i k) ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun y : ι × Fin r => R.abv w (ψ y.1 y.2)).bddAbove
    exact ⟨M, fun i k => hM ⟨(i, k), rfl⟩⟩
  have hbound : ∀ v ∈ 𝒱, ∀ k, R.abv w (v k) ≤ Real.exp ε * M := by
    rintro _ ⟨i, ρ, hρ, rfl⟩ k
    exact (hρ.2.2.2.1 i k).trans (mul_le_mul_of_nonneg_left (hM i k) (Real.exp_pos _).le)
  have hne : ∃ V : Matrix (Fin r) (Fin r) S.L, (∀ j, V j ∈ 𝒱) ∧ V.det ≠ 0 := by
    let X := {v : Fin r → K // (fun k => (v k : S.L)) ∈ 𝒱}
    have h1 : LinearIndependent K fun (k : Fin r) (v : X) => v.1 k := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      refine congrFun (hli c fun i => ?_)
      obtain ⟨F, hF, hcF⟩ := exists_forall_mem_sector Finset.univ (c := fun k => (c k : S.L))
        fun k _ => (c k).2
      obtain ⟨ρ, hρ, hρF, -⟩ := hgood hF one_pos (κ := Empty) (z := Empty.elim) fun k => k.elim
      refine (map_eq_zero (S.shift ρ)).1 ?_
      have h2 := congrFun hc ⟨fun k => ⟨_, hout hρ i k⟩, i, ρ, hρ, rfl⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      have h3 := congrArg ((↑) : K → S.L) h2
      rw [AddSubmonoidClass.coe_finsetSum] at h3
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h3
      rw [map_mul, shift_eq_self (hcF k (Finset.mem_univ k)) fun f hf => hρF f (by simpa using hf)]
      rfl
    obtain ⟨y, hy⟩ := exists_det_ne_zero h1
    refine ⟨Matrix.of fun j k => (((y j).1 k : K) : S.L), fun j => (y j).2, ?_⟩
    have h2 : Matrix.of (fun j k => (((y j).1 k : K) : S.L)) =
        K.subtype.mapMatrix (Matrix.of fun k k' => (y k').1 k)ᵀ := rfl
    rw [h2, ← RingHom.map_det, det_transpose]
    exact (map_ne_zero _).2 hy
  have hdag : ∀ V : Matrix (Fin r) (Fin r) S.L, (∀ j, V j ∈ 𝒱) → ∀ j, ∀ u ∈ Set.range ψ,
      ∀ ε' > 0, ∃ u' ∈ 𝒱, R.abv w (V.updateRow j u).det ≤
        Real.exp ε' * R.abv w (V.updateRow j u').det := by
    rintro V hV j _ ⟨i, rfl⟩ ε' hε'
    obtain ⟨F, hF, hVF⟩ := exists_forall_mem_sector (Finset.univ : Finset (Fin r × Fin r))
      (c := fun y => V y.1 y.2) fun y _ => hV𝒱 (hV y.1) y.2
    have hmem : (V.updateRow j (ψ i)).det ∈ S.sector a b {p} := by
      rw [det_apply]
      refine sum_mem fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      refine mul_mem (intCast_mem _ _) (prod_mem fun k _ => ?_)
      by_cases hk : σ k = j
      · rw [hk, updateRow_self]
        exact hψ i k
      · rw [updateRow_ne hk]
        exact sector_mono (Finset.empty_subset _) (hV𝒱 (hV _) k)
    obtain ⟨ρ, hρ, hρF, h1⟩ := hgood hF hε' (κ := Unit) (z := fun _ => (V.updateRow j (ψ i)).det)
      fun _ => hmem
    refine ⟨_, ⟨i, ρ, hρ, rfl⟩, (h1 ()).trans_eq ?_⟩
    rw [RingHom.map_det]
    congr 3
    ext j' k
    by_cases hj : j' = j
    · simp [hj]
    · rw [RingHom.mapMatrix_apply, map_apply, updateRow_ne hj, updateRow_ne hj]
      exact shift_eq_self (hVF (j', k) (Finset.mem_univ _)) fun f hf => hρF f (by simpa using hf)
  obtain ⟨V, hV, hVd, hVu⟩ := exists_max_det (R.abv w) hbound hne hdag hε
  let V' : Matrix (Fin r) (Fin r) K := Matrix.of fun j k => ⟨V j k, hV𝒱 (hV j) k⟩
  have hVV' : K.subtype.mapMatrix V' = V := rfl
  have hV'd : V'.det ≠ 0 := fun h => hVd (by rw [← hVV', ← RingHom.map_det, h, map_zero])
  refine ⟨V', hV'd, fun i' j => ?_, fun i j => ?_⟩
  · obtain ⟨i, ρ, hρ, hVj⟩ := hV j
    have h1 : ∑ k, (V' j k : S.L) * x i' k = S.shift ρ (∑ k, x i' k * ψ i k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, hfix hρ, mul_comm]
      exact congrArg (x i' k * ·) (congrFun hVj k)
    rw [h1]
    exact (hρ.2.2.2.2 i' i).trans (mul_le_mul_of_nonneg_left
      (le_ciSup (Set.finite_range fun i => R.abv w (∑ k, x i' k * ψ i k)).bddAbove i)
      (Real.exp_pos _).le)
  · have h1 : ∑ k, ψ i k * (V'⁻¹ k j : K) = (V.updateRow j (ψ i)).det / V.det := by
      have h2 : ∀ k, ((V'⁻¹ k j : K) : S.L) = V.det⁻¹ * V.adjugate k j := by
        intro k
        rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, ← hVV',
          ← RingHom.map_det, ← RingHom.map_adjugate]
        rfl
      simp only [h2]
      rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec,
        dotProduct, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [transpose_apply]
      ring
    rw [h1, map_div₀, div_le_iff₀ ((R.abv w).pos hVd)]
    exact hVu _ ⟨i, rfl⟩ j

end System

end P0160
