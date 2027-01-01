module

public import Formalized.P0160.Copies
public import Formalized.P0160.Intervals
public import Formalized.P0160.LimitInequality
public import Formalized.P0160.PlaceIntegrals
public import Formalized.P0160.TrivialPlaces

/-!
# Two independent conditions are almost never satisfied at the same place

Let `0` and `s` be two positions of a system. Let `z 1, …, z d, y₁, y₂` be elements with the
position `0` that are algebraically independent over the field of the elements with support outside
of the interval, and let `p(Z, Y)` and `r(Z, Y)` be two polynomials with coefficients of the
position `s`. We consider the places at which the fields of `0` and of `s` are trivial, the leading
coefficients of `p` and `r` at `z` are units, and both `p(z, y₁)` and `r(z, y₂)` have absolute
values less than `1`. They form a null set (`P0160.System.CodimData.ae_coll_eq_zero`, in
`Formalized.P0160.CodimensionLimit`).

For the proof one takes many copies of `(z, y₁, y₂)` and of the coefficients, in different
positions, and estimates a determinant. Its rows are constructed in this file
(`P0160.System.CodimData.exists_rows`). They are the values of the monomials with exponents of at
most `D` at the copies of `(z, y₁, y₂)`, and the coefficients of the remainders of these monomials
modulo copies of `p` and `r`. If a copy of `(z, y₁, y₂)` is close to a common zero of a copy of `p`
and `r`, then its row is close to a combination of the other rows; we prove the estimate for the
determinant in such a situation (`P0160.abv_det_le_of_row_congr`).
-/

@[expose] public section

open P0102 MeasureTheory Function MvPolynomial

universe w

namespace P0160

section Determinant

variable {L : Type*} [Field L] {m : Type*} [Fintype m] [DecidableEq m]

theorem det_updateRow_eq_zero_of_mem_span (A : Matrix m m L) (s₀ : m) {u : m → L}
    (hu : u ∈ Submodule.span L (A '' {s | s ≠ s₀})) : (A.updateRow s₀ u).det = 0 := by
  let f : (m → L) →ₗ[L] L :=
    (Matrix.detRowAlternating (R := L) (n := m)).toMultilinearMap.toLinearMap A s₀
  have hf (u) : f u = (A.updateRow s₀ u).det := rfl
  rw [← hf]
  have h : Submodule.span L (A '' {s | s ≠ s₀}) ≤ LinearMap.ker f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    change f (A s) = 0
    rw [hf]
    exact Matrix.det_updateRow_eq_zero hs
  exact h hu

/-- If a multiple of a row by a unit is a combination of vectors in the span of the other rows and
a small vector, then the determinant is small. -/
theorem abv_det_le_of_row_congr {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {A : Matrix m m L} (h1 : ∀ s t, v (A s t) ≤ 1) {s₀ : m} {c : L}
    (hc : v c = 1) {u : m → L} (hu : u ∈ Submodule.span L (A '' {s | s ≠ s₀}))
    (h2 : ∀ t, v (c * A s₀ t - u t) ≤ δ) : v A.det ≤ δ := by
  have h3 : c * A.det = (A.updateRow s₀ (c • A s₀ - u)).det := by
    have h4 : (A.updateRow s₀ (c • A s₀)).det = c * A.det := by
      rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    have h5 : c • A s₀ = (c • A s₀ - u) + u := by simp
    rw [← h4]
    conv_lhs => rw [h5]
    rw [Matrix.det_updateRow_add, det_updateRow_eq_zero_of_mem_span A s₀ hu, add_zero]
  have h6 : v A.det = v (A.updateRow s₀ (c • A s₀ - u)).det := by
    rw [← h3, map_mul, hc, one_mul]
  rw [h6]
  refine abv_det_le_of_row hv hδ0 (s₀ := s₀) (fun s t => ?_) fun t => ?_
  · by_cases hs : s = s₀
    · rw [hs, Matrix.updateRow_self]
      exact (h2 t).trans hδ1
    · rw [Matrix.updateRow_ne hs]
      exact h1 s t
  · rw [Matrix.updateRow_self]
    exact h2 t

end Determinant

namespace System

/-- Elements `z`, `y₁`, `y₂` with the position `0` that are algebraically independent, and two
polynomials `p` and `r` of positive degree with coefficients of the position `s`. -/
structure CodimData {e : ℝ} (S : System.{w} e) (a b s : ℚ) (d : ℕ) where
  z : Fin d → S.L
  y₁ : S.L
  y₂ : S.L
  p : Polynomial (MvPolynomial (Fin d) (S.sector a b {s}))
  r : Polynomial (MvPolynomial (Fin d) (S.sector a b {s}))
  δ₁ : ℕ
  δ₂ : ℕ
  hδ₁ : p.natDegree = δ₁ + 1
  hδ₂ : r.natDegree = δ₂ + 1
  hz : ∀ k, z k ∈ S.sector a b {0}
  hy₁ : y₁ ∈ S.sector a b {0}
  hy₂ : y₂ ∈ S.sector a b {0}
  hli : ∀ D : ℕ, LinearIndependent (S.sector a b ∅)
    fun ν : (Fin d → Fin (D + 1)) × Fin (D + 1) × Fin (D + 1) => boxMon z y₁ y₂ ν

namespace CodimData

variable {e : ℝ} {S : System.{w} e} {a b s : ℚ} {d : ℕ} (𝔇 : CodimData S a b s d)

/-- The leading coefficient of `p` at `z`. -/
noncomputable def lead₁ : S.L := aeval 𝔇.z 𝔇.p.leadingCoeff

/-- The leading coefficient of `r` at `z`. -/
noncomputable def lead₂ : S.L := aeval 𝔇.z 𝔇.r.leadingCoeff

/-- The value `p(z, y₁)`. -/
noncomputable def val₁ : S.L := val 𝔇.z 𝔇.y₁ 𝔇.p

/-- The value `r(z, y₂)`. -/
noncomputable def val₂ : S.L := val 𝔇.z 𝔇.y₂ 𝔇.r

open Classical in
/-- The function that measures how close the image of `(z, y₁, y₂)` under the embedding `ρ` is to a
common zero of the images of `p` and `r`. -/
noncomputable def coll (R : S.H.Repr) (ρ : S.L →+* S.L) (w : R.Ω) : ℝ :=
  if (∀ u ∈ S.sector a b {0}, lg R w (ρ u) = 0) ∧ (∀ u ∈ S.sector a b {s}, lg R w (ρ u) = 0) ∧
    R.abv w (ρ 𝔇.lead₁) = 1 ∧ R.abv w (ρ 𝔇.lead₂) = 1 then
      max 0 (min (-lg R w (ρ 𝔇.val₁)) (-lg R w (ρ 𝔇.val₂))) else 0

theorem coll_nonneg (R : S.H.Repr) (ρ : S.L →+* S.L) (w : R.Ω) : 0 ≤ 𝔇.coll R ρ w := by
  rw [coll]
  split
  exacts [le_max_left _ _, le_rfl]

/-- What we know if the function is positive. -/
theorem of_coll_pos {R : S.H.Repr} {ρ : S.L →+* S.L} {w : R.Ω} (h : 0 < 𝔇.coll R ρ w) :
    (∀ u ∈ S.sector a b {0}, lg R w (ρ u) = 0) ∧ (∀ u ∈ S.sector a b {s}, lg R w (ρ u) = 0) ∧
      R.abv w (ρ 𝔇.lead₁) = 1 ∧ R.abv w (ρ 𝔇.lead₂) = 1 ∧
        R.abv w (ρ 𝔇.val₁) ≤ Real.exp (-𝔇.coll R ρ w) ∧
          R.abv w (ρ 𝔇.val₂) ≤ Real.exp (-𝔇.coll R ρ w) ∧ ρ 𝔇.val₁ ≠ 0 := by
  rw [coll] at h ⊢
  split at h
  swap
  · exact absurd h (lt_irrefl _)
  · next hc =>
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have h5 : 0 < min (-lg R w (ρ 𝔇.val₁)) (-lg R w (ρ 𝔇.val₂)) := by
      by_contra h5
      rw [max_eq_left (not_lt.1 h5)] at h
      exact lt_irrefl _ h
    have key {u : S.L} (hu : 0 < -lg R w u) : u ≠ 0 := by
      rintro rfl
      rw [lg_zero, neg_zero] at hu
      exact lt_irrefl _ hu
    have h6 := key (h5.trans_le (min_le_left _ _))
    have h7 := key (h5.trans_le (min_le_right _ _))
    rw [ite_eq_left ⟨h1, h2, h3, h4⟩, max_eq_right h5.le, ← exp_lg R w h6, ← exp_lg R w h7]
    refine ⟨h1, h2, h3, h4, Real.exp_le_exp.2 ?_, Real.exp_le_exp.2 ?_, h6⟩
    · linarith [min_le_left (-lg R w (ρ 𝔇.val₁)) (-lg R w (ρ 𝔇.val₂))]
    · linarith [min_le_right (-lg R w (ρ 𝔇.val₁)) (-lg R w (ρ 𝔇.val₂))]

theorem lead₁_mem : 𝔇.lead₁ ∈ S.sector a b {0, s} := by
  rw [lead₁, aeval_eq_sum_prod]
  exact sum_mem fun γ _ => mul_mem (sector_mono (by simp) (Subtype.coe_prop _))
    (prod_mem fun k _ => pow_mem (sector_mono (by simp) (𝔇.hz k)) _)

theorem adjoin_le : ∀ u ∈ Algebra.adjoin (S.sector a b {s}) (Set.range 𝔇.z ∪ {𝔇.y₁, 𝔇.y₂}),
    u ∈ S.sector a b {0, s} := by
  intro u hu
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with ⟨k, rfl⟩ | rfl | hu
    · exact sector_mono (by simp) (𝔇.hz k)
    · exact sector_mono (by simp) 𝔇.hy₁
    · rw [Set.mem_singleton_iff.1 hu]
      exact sector_mono (by simp) 𝔇.hy₂
  | algebraMap u => exact sector_mono (by simp) u.2
  | add u v _ _ hu hv => exact add_mem hu hv
  | mul u v _ _ hu hv => exact mul_mem hu hv

theorem val₁_mem : 𝔇.val₁ ∈ S.sector a b {0, s} :=
  𝔇.adjoin_le _ (val_mem_adjoin _ Set.subset_union_left (by simp) _)

theorem boxMon_mem {n n₁ n₂ : ℕ} (ν : (Fin d → Fin n) × Fin n₁ × Fin n₂) :
    boxMon 𝔇.z 𝔇.y₁ 𝔇.y₂ ν ∈ S.sector a b {0} :=
  mul_mem (prod_mem fun k _ => pow_mem (𝔇.hz k) _) (mul_mem (pow_mem 𝔇.hy₁ _) (pow_mem 𝔇.hy₂ _))

/-- If the function is positive, then the images of polynomials in `z`, `y₁`, `y₂` with coefficients
of the position `s` are integral. -/
theorem abv_le_one_of_mem_adjoin {R : S.H.Repr} {ρ : S.L →+* S.L} {w : R.Ω}
    (hw : IsNonarchimedean (R.abv w)) (h1 : ∀ u ∈ S.sector a b {0}, R.abv w (ρ u) ≤ 1)
    (h2 : ∀ u ∈ S.sector a b {s}, R.abv w (ρ u) ≤ 1) : ∀ u ∈ Algebra.adjoin (S.sector a b {s})
      (Set.range 𝔇.z ∪ {𝔇.y₁, 𝔇.y₂}), R.abv w (ρ u) ≤ 1 := by
  intro u hu
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with ⟨k, rfl⟩ | rfl | hu
    · exact h1 _ (𝔇.hz k)
    · exact h1 _ 𝔇.hy₁
    · rw [Set.mem_singleton_iff.1 hu]
      exact h1 _ 𝔇.hy₂
  | algebraMap u => exact h2 _ u.2
  | add u v _ _ hu hv =>
    rw [map_add]
    exact (hw _ _).trans (max_le hu hv)
  | mul u v _ _ hu hv =>
    rw [map_mul, map_mul]
    exact (mul_le_mul hu hv ((R.abv w).nonneg _) zero_le_one).trans_eq (one_mul 1)

/-! ### The rows -/

/-- The exponents of the monomials. -/
abbrev Box (d D : ℕ) : Type := (Fin d → Fin (D + 1)) × Fin (D + 1) × Fin (D + 1)

/-- The sizes of the copy of `(z, y₁, y₂)` in the position `c`. -/
noncomputable def pointSize (R : S.H.Repr) (c : ℚ) (w : R.Ω) : ℝ :=
  ∑ k, max 0 (lg R w (S.copy a b 0 c (𝔇.z k))) +
    (max 0 (lg R w (S.copy a b 0 c 𝔇.y₁)) + max 0 (lg R w (S.copy a b 0 c 𝔇.y₂)))

theorem pointSize_nonneg (R : S.H.Repr) (c : ℚ) (w : R.Ω) : 0 ≤ 𝔇.pointSize R c w :=
  add_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _)
    (add_nonneg (le_max_left _ _) (le_max_left _ _))

variable (a b s) in
/-- The sizes of the copies in the position `j` of the elements of a finite set. -/
noncomputable def coeffSize (T : Finset S.L) (s₀ : ℕ) (R : S.H.Repr) (j : ℚ) (w : R.Ω) : ℝ :=
  setSize T ((R.abv w).comp (S.copy a b s j).injective) + Real.logb 2 (2 * s₀) * two R w

theorem coeffSize_nonneg (T : Finset S.L) (s₀ : ℕ) (R : S.H.Repr) (j : ℚ) (w : R.Ω) :
    0 ≤ coeffSize a b s T s₀ R j w :=
  add_nonneg (setSize_nonneg _ _) (mul_nonneg (logb_two_mul_nonneg _) (two_nonneg R w))

/-- The positions of the copies of `(z, y₁, y₂)` and of the coefficients. -/
def Ordered (a b s c j : ℚ) : Prop :=
  (a < c ∧ c < b) ∧ (a < j ∧ j < b) ∧ (0 < s ∧ c < 0 ∧ 0 < j ∨ s < 0 ∧ j < 0 ∧ 0 < c)

/-- The rows: the coefficients of remainders, and the values of the monomials. -/
noncomputable def row {n D : ℕ} {I B : Type} (ℓ : I → Box d D → S.sector a b {s}) (j : Fin n → ℚ)
    (β : B → Fin n × I) {m : ℕ} (c : Fin m → ℚ) : B ⊕ Fin m → Box d D → S.L :=
  Sum.elim (fun i ν => S.copy a b s (j (β i).1) (ℓ (β i).2 ν))
    fun k ν => S.copy a b 0 (c k) (boxMon 𝔇.z 𝔇.y₁ 𝔇.y₂ ν)

/-- The rows that belong to the remainders can be completed by rows that belong to copies of
`(z, y₁, y₂)` to a basis. -/
theorem exists_rows (h0 : a < 0 ∧ 0 < b) (hs : (a < s ∧ s < b) ∧ s ≠ 0) {n D : ℕ} {I : Type}
    [Finite I] (ℓ : I → Box d D → S.sector a b {s}) (j : Fin n → ℚ) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (β : B → Fin n × I) (m : ℕ) (c : Fin m → ℚ),
      Injective β ∧ Fintype.card B + m = Fintype.card (Box d D) ∧ Injective c ∧
      (∀ k, (a < c k ∧ c k < b) ∧ (0 < s ∧ c k < 0 ∨ s < 0 ∧ 0 < c k)) ∧
      (∀ l i, (fun ν => S.copy a b s (j l) (ℓ i ν)) ∈ Submodule.span S.L
        (Set.range fun (i : B) ν => S.copy a b s (j (β i).1) (ℓ (β i).2 ν))) ∧
      LinearIndependent S.L (𝔇.row ℓ j β c) := by
  classical
  obtain ⟨B, β, hβ, hspan, hli⟩ := exists_linearIndependent' S.L
    fun (x : Fin n × I) (ν : Box d D) => S.copy a b s (j x.1) (ℓ x.2 ν)
  have : Finite B := Finite.of_injective β hβ
  have := Fintype.ofFinite B
  have hcard : Fintype.card B ≤ Fintype.card (Box d D) := by
    have h1 := hli.fintype_card_le_finrank
    rwa [Module.finrank_fintype_fun_eq_card] at h1
  -- the admissible positions
  let X := {c : ℚ // (a < c ∧ c < b) ∧ (0 < s ∧ c < 0 ∨ s < 0 ∧ 0 < c)}
  have hex (H : Finset ℚ) : ∃ c : X, c.1 ∉ H := by
    rcases hs.2.lt_or_gt with h1 | h1
    · obtain ⟨c, hc, hcH⟩ := (Set.Ioo_infinite h0.2).exists_notMem_finset H
      exact ⟨⟨c, ⟨h0.1.trans hc.1, hc.2⟩, .inr ⟨h1, hc.1⟩⟩, hcH⟩
    · obtain ⟨c, hc, hcH⟩ := (Set.Ioo_infinite h0.1).exists_notMem_finset H
      exact ⟨⟨c, ⟨hc.1, hc.2.trans h0.2⟩, .inl ⟨h1, hc.2⟩⟩, hcH⟩
  have hnew : ∀ (n : ℕ) (x : Fin n → X) (α : Box d D → S.L), α ≠ 0 →
      ∃ y : X, (∀ i, x i ≠ y) ∧
        ∑ ν, α ν * S.copy a b 0 y.1 (boxMon 𝔇.z 𝔇.y₁ 𝔇.y₂ ν) ≠ 0 := by
    intro n x α hα
    -- a position outside of the support of the coefficients
    choose H hH using fun ν => S.exists_mem_supp (α ν)
    obtain ⟨c, hc⟩ := hex ((Finset.univ.biUnion H) ∪ Finset.univ.image fun i => (x i).1)
    refine ⟨c, fun i h => hc (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨i, Finset.mem_univ i, by rw [h]⟩)), fun hcon => hα ?_⟩
    have h1 : LinearIndependent (S.sector a b ∅) fun ν : Box d D =>
        S.copy a b 0 c.1 (boxMon 𝔇.z 𝔇.y₁ 𝔇.y₂ ν) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      refine Fintype.linearIndependent_iff.1 (𝔇.hli D) g ((map_eq_zero (S.copy a b 0 c.1)).1 ?_)
      rw [← hg, map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      change S.copy a b 0 c.1 (g ν * _) = g ν * _
      rw [map_mul]
      congr 1
      exact shift_eq_self_of_mem_sector (J := ∅) (by simp)
        (fun q hq => moveShift_outer h0 c.2.1 hq) (g ν).2
    have h2 := linearIndependent_supp c.2.1 (fun ν => copy_mem h0 c.2.1 (𝔇.boxMon_mem ν)) h1
      (H := Finset.univ.biUnion H) fun h => hc (Finset.mem_union_left _ h)
    funext ν
    exact congrArg Subtype.val (Fintype.linearIndependent_iff.1 h2 (fun ν => ⟨α ν,
      mem_supp_of_subset (Finset.subset_biUnion_of_mem H (Finset.mem_univ ν)) (hH ν)⟩) hcon ν)
  obtain ⟨x, hx, hxli⟩ := exists_points_linearIndependent hli
    (φ := fun (c : X) ν => S.copy a b 0 c.1 (boxMon 𝔇.z 𝔇.y₁ 𝔇.y₂ ν))
    (fun n x y => ∀ i, x i ≠ y) hnew
    (m := Fintype.card (Box d D) - Fintype.card B) (by omega)
  refine ⟨B, inferInstance, inferInstance, β, _, fun k => (x k).1, hβ, by omega,
    fun k k' hkk' => ?_, fun k => (x k).2, fun l i => ?_, hxli⟩
  · by_contra hne
    have h1 : x k = x k' := Subtype.ext hkk'
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact hx k' ⟨k, h2⟩ h1
    · exact hx k ⟨k', h2⟩ h1.symm
  · have h1 : (fun ν => S.copy a b s (j l) (ℓ i ν)) ∈ Submodule.span S.L (Set.range
        fun (x : Fin n × I) (ν : Box d D) => S.copy a b s (j x.1) (ℓ x.2 ν)) :=
      Submodule.subset_span ⟨(l, i), rfl⟩
    rwa [← hspan] at h1

end CodimData

end System

end P0160
