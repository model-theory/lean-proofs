module

public import Formalized.P0160.CurveFamily
public import Formalized.P0160.Intervals
public import Formalized.P0160.PlaceIntegrals
public import Formalized.P0160.TrivialPlaces
public import Formalized.P0160.TypedColumns

/-!
# An invertible matrix for a family of points of a curve

Let `Y` be a family of points of a plane curve (`P0160.System.CurveFamily`), `κ(P, Q)` the kernel of
the curve, and let `f i` be finitely many polynomials in two variables. We construct an invertible
matrix. Some rows belong to points `P = pt (p j)` of the family; they contain the values
`(f i(Q) / f i(P)) ^ N * κ(P, Q)`, where `i` may depend on `j`. The other rows contain the values of
some of the functions `f i ^ m * f i' ^ (N - 1 - m) * M`, where `M` is one of finitely many
monomials. The determinant does not depend on the choice of the indices `i`.

The columns belong to points `Q` of the family in positions on a given side of `0`. They are
numbered, and the type of the column with the number `n` is a given number `τ n`. The positions of
the columns approach `0`: the position of a column is closer to `0` than the positions of the
columns with smaller numbers (`P0160.System.CurveFamily.exists_matrix`).
-/

@[expose] public section

open MvPolynomial P0102 Function

universe w

namespace P0160

/-- The matrix of the values of the functions `𝔎.entry f N (P j) (i j)` and `regular f N B (ξ k)` at
the points `Q t`. -/
noncomputable def Kernel.matrix {k L : Type*} [Field k] [Field L] [Algebra k L]
    {G : MvPolynomial (Fin 2) k} {ι J κ : Type*} (𝔎 : Kernel L G) (f : ι → MvPolynomial (Fin 2) k)
    (N B : ℕ) (P : J → Fin 2 → L) (i : J → ι)
    (ξ : κ → (ι × ι) × Fin N × Fin (B + 1) × Fin (B + 1)) (Q : J ⊕ κ → Fin 2 → L) :
    Matrix (J ⊕ κ) (J ⊕ κ) L :=
  Matrix.of fun s t => Sum.elim (fun j => 𝔎.entry f N (P j) (i j) (Q t))
    (fun k => Kernel.regular f N B (ξ k) (Q t)) s

namespace System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {ρ : Type}

/-- There are positions on a given side of `0` that are closer to `0` than the elements of a finite
set. -/
theorem exists_position_near (h0 : a < 0 ∧ 0 < b) (H : Finset ℚ) {q₀ : ℚ}
    (hq₀ : (a < q₀ ∧ q₀ < b) ∧ q₀ ≠ 0) : ∃ v, SameSide a b v q₀ ∧
      (∀ h ∈ H, h ≤ min 0 v ∨ max 0 v ≤ h) ∧ v ∉ H := by
  rcases hq₀.2.lt_or_gt with h | h
  · obtain ⟨v, hv, hvH⟩ := exists_left_gap (insert a H) 0
    have hav : a < v := (hvH a (by simp)).resolve_left h0.1.not_ge
    refine ⟨v, .inl ⟨hav, hv, hq₀.1.1, h⟩, fun h hh => ?_, fun hh => ?_⟩
    · rw [min_eq_right hv.le, max_eq_left hv.le]
      exact (hvH h (by simp [hh])).symm.imp_left le_of_lt
    · rcases hvH v (by simp [hh]) with h1 | h1 <;> linarith
  · obtain ⟨v, hv, hvH⟩ := exists_right_gap (insert b H) 0
    have hav : v < b := (hvH b (by simp)).resolve_left h0.2.not_ge
    refine ⟨v, .inr ⟨hv, hav, h, hq₀.1.2⟩, fun h hh => ?_, fun hh => ?_⟩
    · rw [min_eq_left hv.le, max_eq_right hv.le]
      exact (hvH h (by simp [hh])).imp_right le_of_lt
    · rcases hvH v (by simp [hh]) with h1 | h1 <;> linarith

theorem _root_.P0160.System.SameSide.good {p p' : ℚ} (h : SameSide a b p p')
    (h0 : a < 0 ∧ 0 < b) : ((a < p ∧ p < b) ∧ p ≠ 0) ∧ (a < p' ∧ p' < b) ∧ p' ≠ 0 := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact ⟨⟨⟨h1, h2.trans h0.2⟩, h2.ne⟩, ⟨h3, h4.trans h0.2⟩, h4.ne⟩
  · exact ⟨⟨⟨h0.1.trans h1, h2⟩, h1.ne'⟩, ⟨h0.1.trans h3, h4⟩, h3.ne'⟩

namespace CurveFamily

variable {Y : CurveFamily S a b ρ} {ι : Type} (𝔎 : Kernel S.L Y.equation)
  (f : ι → MvPolynomial (Fin 2) (S.sector a b {0}))

/-- The rows that belong to points of the family are linearly independent modulo the regular
functions, as functions on the points of one type in positions that approach `0`. -/
theorem eq_zero_of_sum_entry [Fintype ι] (h0 : a < 0 ∧ 0 < b) {N B : ℕ} {J : Type*} [Fintype J]
    {p : J → ℚ × ρ} (hp : ∀ j, Good a b (p j)) (hinj : Injective fun j => (p j).1) {i₀ : J → ι}
    (hi₀ : ∀ j, aeval (Y.pt (p j)) (f (i₀ j)) ≠ 0) {c : J → S.L}
    {d : (ι × ι) × Fin N × Fin (B + 1) × Fin (B + 1) → S.L}
    (h : ∀ H : Finset ℚ, ∃ x : ℚ × ρ, Good a b x ∧ (∀ h ∈ H, h ≤ min 0 x.1 ∨ max 0 x.1 ≤ h) ∧
      x.1 ∉ H ∧ ∑ j, c j * 𝔎.entry f N (Y.pt (p j)) (i₀ j) (Y.pt x) =
        ∑ ξ, d ξ * Kernel.regular f N B ξ (Y.pt x)) : c = 0 := by
  classical
  funext j₀
  let φ := (S.sector a b {0}).subtype
  -- the relation, multiplied with the denominators, as a polynomial
  let Φ : MvPolynomial (Fin 2) S.L :=
    ∑ j, C (c j / aeval (Y.pt (p j)) (f (i₀ j)) ^ N) * map φ (f (i₀ j)) ^ N *
      aeval (Sum.elim (fun k => C (Y.pt (p j) k)) X) 𝔎.g₁ *
        ∏ j' ∈ Finset.univ.erase j, (C (Y.pt (p j') 0) - X 0) -
    (∑ ξ : (ι × ι) × Fin N × Fin (B + 1) × Fin (B + 1), C (d ξ) * (map φ (f ξ.1.1) ^ (ξ.2.1 : ℕ) *
      map φ (f ξ.1.2) ^ (N - 1 - ξ.2.1) * (X 0 ^ (ξ.2.2.1 : ℕ) * X 1 ^ (ξ.2.2.2 : ℕ)))) *
        ∏ j', (C (Y.pt (p j') 0) - X 0)
  have hg (P Q : Fin 2 → S.L) : eval Q (aeval (Sum.elim (fun k => C (P k)) X) 𝔎.g₁ :
      MvPolynomial (Fin 2) S.L) = aeval (Sum.elim P Q) 𝔎.g₁ := by
    rw [map_aeval, aeval_def, coe_eval₂Hom]
    congr 1
    · ext x
      exact eval_C _
    · funext x
      rcases x with x | x
      exacts [eval_C _, eval_X _]
  have hΦ (Q : Fin 2 → S.L) : eval Q Φ =
      ∑ j, c j / aeval (Y.pt (p j)) (f (i₀ j)) ^ N * aeval Q (f (i₀ j)) ^ N *
        aeval (Sum.elim (Y.pt (p j)) Q) 𝔎.g₁ *
          ∏ j' ∈ Finset.univ.erase j, (Y.pt (p j') 0 - Q 0) -
      (∑ ξ, d ξ * Kernel.regular f N B ξ Q) * ∏ j', (Y.pt (p j') 0 - Q 0) := by
    simp only [Φ, map_sub, map_sum, map_mul, map_pow, map_prod, eval_C, eval_X, hg,
      Kernel.regular, boxMonomial, aeval_eq_eval_map, φ]
  have h1 := Y.eval_eq_zero h0 (Φ := Φ) (fun H => ?_) (Y.aeval_equation (hp j₀).1 (hp j₀).2)
  · rw [hΦ, Finset.sum_eq_single j₀ (fun j _ hj => ?_) (by simp),
      Finset.prod_eq_zero (Finset.mem_univ j₀) (sub_self _), mul_zero, sub_zero] at h1
    · have h2 : ∏ j' ∈ Finset.univ.erase j₀, (Y.pt (p j') 0 - Y.pt (p j₀) 0) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2
          (Y.pt_ne h0 (hp j) (hp j₀) fun h => (Finset.mem_erase.1 hj).1 (hinj h))
      have h3 : aeval (Sum.elim (Y.pt (p j₀)) (Y.pt (p j₀))) 𝔎.g₁ ≠ 0 := by
        rw [𝔎.diagonal]
        exact Y.aeval_pderiv (hp j₀).1 (hp j₀).2
      have h4 := (mul_eq_zero.1 h1).resolve_right h2
      have h5 := (mul_eq_zero.1 h4).resolve_right h3
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (hi₀ j₀))] at h5
      exact h5
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hj, Finset.mem_univ j₀⟩) (sub_self _),
        mul_zero]
  · obtain ⟨x, hx, hxH, hxH', hxe⟩ := h (H ∪ Finset.univ.image fun j => (p j).1)
    refine ⟨x, hx, fun h hh => hxH h (Finset.mem_union_left _ hh),
      fun hh => hxH' (Finset.mem_union_left _ hh), ?_⟩
    rw [hΦ, ← hxe, Finset.sum_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : Y.pt (p j) 0 ≠ Y.pt x 0 := Y.pt_ne h0 (hp j) hx fun h => hxH' (by simp [← h])
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Kernel.sub_mul_kappa h2, Kernel.entry]
    ring

/-- There is an invertible matrix whose determinant does not depend on the choice of the indices
`i j`. The column `t` belongs to the point of the family with the position `q t` on the same side of
`0` as `q₀` and with the type `τ (E t)`. The number `B` does not depend on `N`. -/
theorem exists_matrix [Fintype ι] (h0 : a < 0 ∧ 0 < b) : ∃ B : ℕ, ∀ (N : ℕ) {J : Type}
    [Fintype J] [DecidableEq J] (p : J → ℚ × ρ), (∀ j, Good a b (p j)) →
    Injective (fun j => (p j).1) → ∀ i₀ : J → ι, (∀ j, aeval (Y.pt (p j)) (f (i₀ j)) ≠ 0) →
    ∀ q₀ : ℚ, (a < q₀ ∧ q₀ < b) ∧ q₀ ≠ 0 → ∀ τ : ℕ → ρ,
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (ξ : κ → (ι × ι) × Fin N × Fin (B + 1) × Fin (B + 1))
      (E : J ⊕ κ ≃ Fin (Fintype.card (J ⊕ κ))) (q : J ⊕ κ → ℚ) (δ : S.L),
      Injective ξ ∧ (∀ t, SameSide a b (q t) q₀) ∧ (∀ t t', E t' < E t → |q t| < |q t'|) ∧
      (∀ j t, (p j).1 ≠ q t) ∧ δ ≠ 0 ∧
      ∀ i : J → ι, (∀ j, aeval (Y.pt (p j)) (f (i j)) ≠ 0) →
        (𝔎.matrix f N B (fun j => Y.pt (p j)) i ξ fun t => Y.pt (q t, τ (E t))).det = δ := by
  classical
  obtain ⟨B, hB⟩ := 𝔎.exists_entry_sub_eq f
  refine ⟨B, fun N J _ _ p hp hinj i₀ hi₀ q₀ hq₀ τ => ?_⟩
  -- linearly independent regular functions on the curve
  let 𝒞 := {P : Fin 2 → S.L // aeval P Y.equation = 0}
  let r (ξ : (ι × ι) × Fin N × Fin (B + 1) × Fin (B + 1)) (x : 𝒞) : S.L :=
    Kernel.regular f N B ξ x.1
  obtain ⟨κ, ξ, hξ, hs, hκ⟩ := exists_linearIndependent' S.L r
  have : Finite κ := Finite.of_injective ξ hξ
  let _ : Fintype κ := Fintype.ofFinite κ
  have hcurve {x : ℚ × ρ} (hx : Good a b x) : aeval (Y.pt x) Y.equation = 0 :=
    Y.aeval_equation hx.1 hx.2
  let φ (s : J ⊕ κ) (x : ℚ × ρ) : S.L :=
    Sum.elim (fun j => 𝔎.entry f N (Y.pt (p j)) (i₀ j) (Y.pt x))
      (fun k => Kernel.regular f N B (ξ k) (Y.pt x)) s
  let Q (n : ℕ) (x : Fin n → ℚ × ρ) (y : ℚ × ρ) : Prop := SameSide a b y.1 q₀ ∧ y.2 = τ n ∧
    (∀ i, x i ∈ {z : ℚ × ρ | SameSide a b z.1 q₀} → |y.1| < |(x i).1|) ∧ ∀ j, (p j).1 ≠ y.1
  have hQ (n) (x : Fin n → ℚ × ρ) (c : J ⊕ κ → S.L) (hc : c ≠ 0) :
      ∃ y, Q n x y ∧ ∑ s, c s * φ s y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    -- the admissible points of the type `τ n`
    have h1 (H : Finset ℚ) : ∃ y : ℚ × ρ, Good a b y ∧
        (∀ h ∈ H, h ≤ min 0 y.1 ∨ max 0 y.1 ≤ h) ∧ y.1 ∉ H ∧ ∑ s, c s * φ s y = 0 := by
      obtain ⟨v, hv, hvH, hvH'⟩ := exists_position_near h0
        (H ∪ ((Finset.univ.image fun i => (x i).1) ∪ Finset.univ.image fun j => (p j).1)) hq₀
      refine ⟨(v, τ n), (hv.good h0).1, fun h hh => hvH h (Finset.mem_union_left _ hh),
        fun hh => hvH' (Finset.mem_union_left _ hh),
        hcon _ ⟨hv, rfl, fun i hi => ?_, fun j h => ?_⟩⟩
      · have h2 := hvH (x i).1 (by simp)
        have h3 : (x i).1 ≠ v := fun h => hvH' (by simp [← h])
        rcases hv with ⟨h4, h5, h6, h7⟩ | ⟨h4, h5, h6, h7⟩ <;>
          rcases hi with ⟨h8, h9, h10, h11⟩ | ⟨h8, h9, h10, h11⟩ <;> try linarith
        · rw [min_eq_right h5.le, max_eq_left h5.le] at h2
          rw [abs_of_neg h5, abs_of_neg h9]
          exact neg_lt_neg (lt_of_le_of_ne (h2.resolve_right h9.not_ge) h3)
        · rw [min_eq_left h4.le, max_eq_right h4.le] at h2
          rw [abs_of_pos h4, abs_of_pos h8]
          exact lt_of_le_of_ne (h2.resolve_left h8.not_ge) h3.symm
      · have h2 : (p j).1 = v := h
        exact hvH' (by simp [← h2])
    -- the coefficients of the rows that belong to points vanish
    have h2 : (fun j => c (.inl j)) = 0 := by
      obtain ⟨d, hd⟩ : ∃ d : (ι × ι) × Fin N × Fin (B + 1) × Fin (B + 1) → S.L,
          ∑ k, c (.inr k) • r (ξ k) = -∑ ξ, d ξ • r ξ := by
        have h3 : ∑ k, c (.inr k) • r (ξ k) ∈ Submodule.span S.L (Set.range r) :=
          Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
        obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h3
        exact ⟨-d, by simp [hd]⟩
      refine eq_zero_of_sum_entry 𝔎 f h0 hp hinj hi₀ (d := d) fun H => ?_
      obtain ⟨y, hy, hyH, hyH', hys⟩ := h1 H
      refine ⟨y, hy, hyH, hyH', ?_⟩
      have h3 := congrFun hd ⟨Y.pt y, hcurve hy⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h3
      rw [Fintype.sum_sum_type] at hys
      change ∑ j, c (.inl j) * 𝔎.entry f N (Y.pt (p j)) (i₀ j) (Y.pt y) +
        ∑ k, c (.inr k) * r (ξ k) ⟨Y.pt y, hcurve hy⟩ = 0 at hys
      rw [h3, add_neg_eq_zero] at hys
      exact hys
    have h3 : ∀ k, c (.inr k) = 0 := by
      refine Fintype.linearIndependent_iff.1 hκ (fun k => c (.inr k)) (funext fun P => ?_)
      let φ' := (S.sector a b {0}).subtype
      let Φ : MvPolynomial (Fin 2) S.L := ∑ k, C (c (.inr k)) * (map φ' (f (ξ k).1.1) ^
        ((ξ k).2.1 : ℕ) * map φ' (f (ξ k).1.2) ^ (N - 1 - (ξ k).2.1) *
          (X 0 ^ ((ξ k).2.2.1 : ℕ) * X 1 ^ ((ξ k).2.2.2 : ℕ)))
      have hΦ (Q : Fin 2 → S.L) : eval Q Φ =
          ∑ k, c (.inr k) * Kernel.regular f N B (ξ k) Q := by
        simp only [Φ, map_sum, map_mul, map_pow, eval_C, eval_X, Kernel.regular, boxMonomial,
          aeval_eq_eval_map, φ']
      have h4 := Y.eval_eq_zero h0 (Φ := Φ) (fun H => ?_) P.2
      · rw [hΦ] at h4
        simpa [Finset.sum_apply] using h4
      · obtain ⟨y, hy, hyH, hyH', hys⟩ := h1 H
        refine ⟨y, hy, hyH, hyH', ?_⟩
        rw [hΦ, ← hys, Fintype.sum_sum_type]
        simp [φ, fun j => congrFun h2 j]
    exact hc (funext fun s => by rcases s with j | k; exacts [congrFun h2 j, h3 k])
  obtain ⟨x, hx, hdet⟩ := exists_points_det_ne_zero (φ := φ) Q hQ (Fintype.equivFin (J ⊕ κ))
  set E := Fintype.equivFin (J ⊕ κ)
  have hxside (t) : SameSide a b (x t).1 q₀ := (hx t).1
  have hxt (t) : x t = ((x t).1, τ (E t)) := Prod.ext rfl (hx t).2.1
  have hgood (t) : Good a b (x t) := ((hxside t).good h0).1
  refine ⟨κ, inferInstance, inferInstance, ξ, E, fun t => (x t).1, _, hξ, hxside,
    fun t t' htt' => ?_, fun j t => (hx t).2.2.2 j, hdet, fun i hi => ?_⟩
  · have h1 := (hx t).2.2.1 ⟨E t', htt'⟩ (hxside _)
    simpa using h1
  · -- the determinant does not depend on the indices
    have h4 (j : J) : ∃ c : κ → S.L, ∀ P : 𝒞, Y.pt (p j) 0 ≠ P.1 0 →
        ∑ k, c k * r (ξ k) P = 𝔎.entry f N (Y.pt (p j)) (i j) P.1 -
          𝔎.entry f N (Y.pt (p j)) (i₀ j) P.1 := by
      obtain ⟨c, hc⟩ := hB N _ (hcurve (hp j)) (i₀ j) (i j) (hi₀ j) (hi j)
      have h5 : ∑ ξ, c ξ • r ξ ∈ Submodule.span S.L (Set.range (r ∘ ξ)) := by
        rw [hs]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, rfl⟩)
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h5
      refine ⟨d, fun P hP => ?_⟩
      rw [hc P.1 P.2 hP]
      simpa [Finset.sum_apply] using congrFun hd P
    choose c hc using h4
    have h5 : 𝔎.matrix f N B (fun j => Y.pt (p j)) i ξ (fun t => Y.pt ((x t).1, τ (E t))) =
        Matrix.fromBlocks 1 (Matrix.of c) 0 1 * Matrix.of fun s t => φ s (x t) := by
      ext s t
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have hxt' : Y.pt ((x t).1, τ (E t)) = Y.pt (x t) := by rw [← hxt t]
      rcases s with j | k
      · have h6 := hc j ⟨Y.pt (x t), hcurve (hgood t)⟩
          (Y.pt_ne h0 (hp j) (hgood t) ((hx t).2.2.2 j))
        simp only [Kernel.matrix, hxt', Matrix.of_apply, Sum.elim_inl, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, φ, Sum.elim_inr]
        rw [← sub_eq_iff_eq_add']
        exact h6.symm
      · simp [Kernel.matrix, hxt', Matrix.one_apply, φ]
    rw [h5, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁]
    simp

end CurveFamily

end System

end P0160
