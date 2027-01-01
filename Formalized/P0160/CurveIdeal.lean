module

public import Formalized.P0160.CurveKernel
public import Formalized.P0160.PlaceBounds
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Nullstellensatz

/-!
# The common zeros of polynomials on a plane curve

Let `G(T, Z) = 0` be a plane curve over an algebraically closed field `Ω` with a prime ideal `(G)`,
and let `f i` be finitely many polynomials that do not all vanish on the curve. There are finitely
many points `P r` of the curve with the following property. Let `θ` be an embedding of `Ω` into a
field `L` with an absolute value that is trivial on `Ω` and not Archimedean, and let `x` be a point
of the curve over `L` with integral coordinates such that the derivative of `G` in the second
variable is a unit at `x`. Then

`max i, |f i (x)| = ∏ r, dist (x, P r)`,

where `dist` is the maximum of the absolute values of the differences of the coordinates
(`P0160.exists_points_iSup_eq`). The points do not depend on `θ`, on the absolute value and on `x`.

For the proof we show the corresponding statement for all ideals that contain `G`, by induction on
the ideal. If the ideal `𝔞` is not the whole ring, then there is a polynomial `f` outside of `𝔞`
whose product with the derivative of `G` belongs to `𝔞`, or there is a common zero `P` of `𝔞` at
which the derivative of `G` does not vanish. In the first case we add `f` to the ideal. In the
second case we replace the ideal by the set of all `h` such that `(T - P 0) h` and `(Z - P 1) h`
belong to `𝔞`.
-/

@[expose] public section

open MvPolynomial Function

universe u w

namespace P0160

variable {Ω : Type u} [Field Ω]

/-- The difference of the values of a polynomial in the points `P` and `(X 0, X 1)`. -/
theorem exists_divided [Infinite Ω] (f : MvPolynomial (Fin 2) Ω) (P : Fin 2 → Ω) :
    ∃ A B : MvPolynomial (Fin 2) Ω,
      C (eval P f) - f = (C (P 0) - X 0) * A + (C (P 1) - X 1) * B ∧
        eval P B = eval P (pderiv 1 f) := by
  obtain ⟨D₀, D₁, h0, h1, h2⟩ := exists_quotients (L := Ω) f
  have hev (Q : Fin 2 → Ω) (D : MvPolynomial (Fin 2 ⊕ Fin 2) Ω) :
      eval Q (aeval (Sum.elim (fun k => C (P k)) X) D : MvPolynomial (Fin 2) Ω) =
        aeval (Sum.elim P Q) D := by
    rw [map_aeval, aeval_def, coe_eval₂Hom]
    congr 1
    · ext x
      exact eval_C _
    · funext x
      rcases x with x | x
      exacts [eval_C _, eval_X _]
  refine ⟨aeval (Sum.elim (fun k => C (P k)) X) D₀, aeval (Sum.elim (fun k => C (P k)) X) D₁,
    MvPolynomial.funext fun Q => ?_, ?_⟩
  · simp only [map_sub, map_add, map_mul, eval_C, eval_X, hev]
    rw [← h0 P Q, ← h1 P Q, ← aeval_eq_eval, ← aeval_eq_eval]
    ring
  · rw [hev, h2, ← aeval_eq_eval]

theorem eval₂_comp_eval {L : Type*} [Field L] (θ : Ω →+* L) (P : Fin 2 → Ω)
    (f : MvPolynomial (Fin 2) Ω) : eval₂ θ (θ ∘ P) f = θ (eval P f) := by
  have h := eval₂_comp_left θ (RingHom.id Ω) P f
  rw [RingHom.comp_id] at h
  exact h.symm

/-- A point `x` of the curve `G = 0` over a field `L` with an absolute value `v`, which is trivial
on the image of `Ω`. -/
structure PlaceAt (G : MvPolynomial (Fin 2) Ω) {L : Type w} [Field L] (θ : Ω →+* L)
    (v : AbsoluteValue L ℝ) (x : Fin 2 → L) : Prop where
  nonarchimedean : IsNonarchimedean v
  trivial : ∀ c : Ω, c ≠ 0 → v (θ c) = 1
  integral : ∀ k, v (x k) ≤ 1
  eval_eq : eval₂ θ x G = 0
  eval_pderiv : v (eval₂ θ x (pderiv 1 G)) = 1

/-- The distance of a point `x` over `L` and a point `P` over `Ω`. -/
noncomputable def distAt {L : Type w} [Field L] (θ : Ω →+* L) (v : AbsoluteValue L ℝ)
    (x : Fin 2 → L) (P : Fin 2 → Ω) : ℝ :=
  max (v (x 0 - θ (P 0))) (v (x 1 - θ (P 1)))

namespace PlaceAt

variable {G : MvPolynomial (Fin 2) Ω} {L : Type w} [Field L] {θ : Ω →+* L}
  {v : AbsoluteValue L ℝ} {x : Fin 2 → L}

theorem le_one (h : PlaceAt G θ v x) (c : Ω) : v (θ c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]
    exact zero_le_one
  · exact (h.trivial c hc).le

theorem close_eval₂ (h : PlaceAt G θ v x) {δ : ℝ} (hδ : 0 ≤ δ) {y : Fin 2 → L}
    (hy : ∀ k, Close v δ (x k) (y k)) (f : MvPolynomial (Fin 2) Ω) :
    Close v δ (eval₂ θ x f) (eval₂ θ y f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [eval₂_C, eval₂_C]
    exact .refl hδ (h.le_one c)
  | add f g hf hg =>
    rw [eval₂_add, eval₂_add]
    exact hf.add h.nonarchimedean hg
  | mul_X f k hf =>
    rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]
    exact hf.mul h.nonarchimedean (hy k)

theorem eval₂_le_one (h : PlaceAt G θ v x) (f : MvPolynomial (Fin 2) Ω) :
    v (eval₂ θ x f) ≤ 1 :=
  (h.close_eval₂ zero_le_one (fun k => .refl zero_le_one (h.integral k)) f).1

theorem distAt_le_one (h : PlaceAt G θ v x) (P : Fin 2 → Ω) : distAt θ v x P ≤ 1 := by
  have key (k : Fin 2) : v (x k - θ (P k)) ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (h.nonarchimedean _ _).trans (max_le (h.integral k)
      (by rw [AbsoluteValue.map_neg]; exact h.le_one _))
  exact max_le (key 0) (key 1)

/-- The statement that `c` is the largest absolute value of a polynomial in the ideal `𝔞` at the
point `x`. -/
def IsMax (θ : Ω →+* L) (v : AbsoluteValue L ℝ) (x : Fin 2 → L) (𝔞 : Ideal (MvPolynomial (Fin 2) Ω))
    (c : ℝ) : Prop :=
  (∀ f ∈ 𝔞, v (eval₂ θ x f) ≤ c) ∧ ∃ f ∈ 𝔞, v (eval₂ θ x f) = c

theorem exists_isMax (h : PlaceAt G θ v x) (𝔞 : Ideal (MvPolynomial (Fin 2) Ω)) :
    ∃ c, IsMax θ v x 𝔞 c := by
  obtain ⟨s, rfl⟩ := (isNoetherian_def.1 (inferInstance :
    IsNoetherian (MvPolynomial (Fin 2) Ω) (MvPolynomial (Fin 2) Ω))) 𝔞
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨0, fun f hf => ?_, 0, zero_mem _, by simp⟩
    rw [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hf
    simp [hf]
  · obtain ⟨g, hg, hmax⟩ := s.exists_max_image (fun f => v (eval₂ θ x f)) hs
    refine ⟨_, fun f hf => ?_, g, Submodule.subset_span hg, rfl⟩
    induction hf using Submodule.span_induction with
    | mem f hf => exact hmax f hf
    | zero => simp
    | add f f' _ _ hf hf' =>
      rw [eval₂_add]
      exact (h.nonarchimedean _ _).trans (max_le hf hf')
    | smul a f _ hf =>
      rw [smul_eq_mul, eval₂_mul, map_mul]
      calc v (eval₂ θ x a) * v (eval₂ θ x f) ≤ 1 * v (eval₂ θ x f) :=
            mul_le_mul_of_nonneg_right (h.eval₂_le_one a) (v.nonneg _)
        _ ≤ _ := by rwa [one_mul]

theorem IsMax.unique {𝔞 : Ideal (MvPolynomial (Fin 2) Ω)} {c c' : ℝ} (h : IsMax θ v x 𝔞 c)
    (h' : IsMax θ v x 𝔞 c') : c = c' := by
  obtain ⟨f, hf, hfc⟩ := h.2
  obtain ⟨g, hg, hgc⟩ := h'.2
  exact le_antisymm (hfc ▸ h'.1 f hf) (hgc ▸ h.1 g hg)

end PlaceAt

section Step

variable {G : MvPolynomial (Fin 2) Ω}

/-- The polynomials `h` such that `(T - P 0) h` and `(Z - P 1) h` belong to the ideal `𝔞`. -/
def quotientAt (𝔞 : Ideal (MvPolynomial (Fin 2) Ω)) (P : Fin 2 → Ω) :
    Ideal (MvPolynomial (Fin 2) Ω) where
  carrier := {h | ∀ k, (C (P k) - X k) * h ∈ 𝔞}
  zero_mem' k := by simp
  add_mem' hf hg k := by
    rw [mul_add]
    exact add_mem (hf k) (hg k)
  smul_mem' a f hf k := by
    rw [smul_eq_mul, mul_left_comm]
    exact 𝔞.mul_mem_left a (hf k)

theorem le_quotientAt (𝔞 : Ideal (MvPolynomial (Fin 2) Ω)) (P : Fin 2 → Ω) :
    𝔞 ≤ quotientAt 𝔞 P := fun _ hf _ => 𝔞.mul_mem_left _ hf

/-- Division of a polynomial in the ideal by the kernel with a pole at `P`. -/
theorem exists_mem_quotientAt [Infinite Ω] {𝔞 : Ideal (MvPolynomial (Fin 2) Ω)} (hG : G ∈ 𝔞)
    {P : Fin 2 → Ω} (hP : eval P G = 0) :
    ∃ g : Fin 2 → MvPolynomial (Fin 2) Ω, eval P (g 0) = eval P (pderiv 1 G) ∧
      ∀ f ∈ 𝔞, eval P f = 0 → ∃ Ψ ∈ quotientAt 𝔞 P,
        ∀ k, ∃ c, (C (P k) - X k) * Ψ = g k * f + c * G := by
  obtain ⟨A, B, hAB, hB⟩ := exists_divided G P
  rw [hP, C_0, zero_sub] at hAB
  refine ⟨![B, -A], hB, fun f hf hfP => ?_⟩
  obtain ⟨A', B', hAB', -⟩ := exists_divided f P
  rw [hfP, C_0, zero_sub] at hAB'
  have h0 : (C (P 0) - X 0) * (A * B' - B * A') = B * f + (-B') * G := by
    linear_combination (-B') * hAB + B * hAB'
  have h1 : (C (P 1) - X 1) * (A * B' - B * A') = -A * f + A' * G := by
    linear_combination A' * hAB - A * hAB'
  refine ⟨A * B' - B * A', fun k => ?_, fun k => ?_⟩
  · fin_cases k
    · change (C (P 0) - X 0) * (A * B' - B * A') ∈ 𝔞
      rw [h0]
      exact add_mem (𝔞.mul_mem_left _ hf) (𝔞.mul_mem_left _ hG)
    · change (C (P 1) - X 1) * (A * B' - B * A') ∈ 𝔞
      rw [h1]
      exact add_mem (𝔞.mul_mem_left _ hf) (𝔞.mul_mem_left _ hG)
  · fin_cases k
    exacts [⟨_, h0⟩, ⟨_, h1⟩]

/-- The new ideal is larger. -/
theorem lt_quotientAt [Infinite Ω] (hGp : (Ideal.span {G}).IsPrime)
    {𝔞 : Ideal (MvPolynomial (Fin 2) Ω)} (hG : G ∈ 𝔞) (h𝔞 : ¬ 𝔞 ≤ Ideal.span {G}) {P : Fin 2 → Ω}
    (hP : ∀ f ∈ 𝔞, eval P f = 0) (hP' : eval P (pderiv 1 G) ≠ 0) : 𝔞 < quotientAt 𝔞 P := by
  classical
  refine lt_of_le_of_ne (le_quotientAt 𝔞 P) fun heq => ?_
  obtain ⟨g, hg, hΨ⟩ := exists_mem_quotientAt hG (hP G hG)
  obtain ⟨s, hs⟩ := (isNoetherian_def.1 (inferInstance :
    IsNoetherian (MvPolynomial (Fin 2) Ω) (MvPolynomial (Fin 2) Ω))) 𝔞
  have hmem (f : s) : (f : MvPolynomial (Fin 2) Ω) ∈ 𝔞 := hs ▸ Submodule.subset_span f.2
  choose Ψ hΨ𝔞 hΨ' using fun f : s => hΨ f (hmem f) (hP f (hmem f))
  have h1 (f : s) : ∃ a : s → MvPolynomial (Fin 2) Ω, ∑ f', a f' * f' = Ψ f := by
    have h2 : Ψ f ∈ Submodule.span (MvPolynomial (Fin 2) Ω) (Set.range ((↑) : s → _)) := by
      rw [Subtype.range_coe, hs, heq]
      exact hΨ𝔞 f
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h2
    exact ⟨a, by simpa using ha⟩
  choose a ha using h1
  -- the matrix that kills the generators modulo the equation
  let N : Matrix s s (MvPolynomial (Fin 2) Ω) :=
    (C (P 0) - X 0 : MvPolynomial (Fin 2) Ω) • Matrix.of a -
      g 0 • (1 : Matrix s s (MvPolynomial (Fin 2) Ω))
  have hN (f : s) : ∑ f', N f f' * (f' : MvPolynomial (Fin 2) Ω) ∈ Ideal.span {G} := by
    obtain ⟨c, hc⟩ := hΨ' f 0
    have h3 : ∑ f', N f f' * (f' : MvPolynomial (Fin 2) Ω) = c * G := by
      have h4 : ∑ f', N f f' * (f' : MvPolynomial (Fin 2) Ω) =
          (C (P 0) - X 0) * ∑ f', a f f' * (f' : MvPolynomial (Fin 2) Ω) -
            g 0 * (f : MvPolynomial (Fin 2) Ω) := by
        simp only [N, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, sub_mul,
          Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc, Matrix.one_apply, mul_ite, mul_one,
          mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [h4, ha, hc]
      ring
    rw [h3]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self G)
  let π := Ideal.Quotient.mk (Ideal.span {G})
  have : IsDomain (MvPolynomial (Fin 2) Ω ⧸ Ideal.span {G}) := Ideal.Quotient.isDomain _
  have hdet : (N.map π).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1
      ⟨fun f => π (f : MvPolynomial (Fin 2) Ω), fun h => h𝔞 ?_, ?_⟩
    · rw [← hs]
      refine Submodule.span_le.2 fun f hf => ?_
      exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun h ⟨f, hf⟩)
    · funext f
      have h5 := Ideal.Quotient.eq_zero_iff_mem.2 (hN f)
      rw [map_sum] at h5
      simpa [Matrix.mulVec, dotProduct, π] using h5
  have hdet' : N.det ∈ Ideal.span {G} := by
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    rw [← hdet, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have h6 : MvPolynomial.eval P N.det = 0 := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hdet'
    rw [← hc, map_mul, hP G hG, mul_zero]
  rw [RingHom.map_det] at h6
  have h7 : (MvPolynomial.eval P).mapMatrix N =
      -(MvPolynomial.eval P (pderiv 1 G)) • (1 : Matrix s s Ω) := by
    ext f f'
    rw [← hg]
    by_cases h8 : f = f' <;> simp [N, h8]
  rw [h7, Matrix.det_smul, Matrix.det_one, mul_one] at h6
  exact pow_ne_zero _ (neg_ne_zero.2 hP') h6

/-- If a polynomial of the ideal does not vanish at `P`, or if the derivative of `G` vanishes at all
common zeros, then the ideal is not saturated. -/
theorem exists_zero_or_mul_mem [IsAlgClosed Ω] {𝔞 : Ideal (MvPolynomial (Fin 2) Ω)}
    (h𝔞 : 𝔞 ≠ ⊤) (D : MvPolynomial (Fin 2) Ω) :
    (∃ f ∉ 𝔞, D * f ∈ 𝔞) ∨ ∃ P : Fin 2 → Ω, (∀ f ∈ 𝔞, eval P f = 0) ∧ eval P D ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 : D ∈ 𝔞.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω), mem_vanishingIdeal_iff]
    intro P hP
    exact h2 P hP
  obtain ⟨n, hn⟩ := h3
  have h4 (m : ℕ) (hm : m ≤ n) : D ^ (n - m) ∈ 𝔞 := by
    induction m with
    | zero => exact hn
    | succ m ih =>
      by_contra h5
      refine h1 _ h5 ?_
      rw [← pow_succ', show n - (m + 1) + 1 = n - m by omega]
      exact ih (by omega)
  have h5 := h4 n le_rfl
  rw [Nat.sub_self, pow_zero] at h5
  exact h𝔞 ((Ideal.eq_top_iff_one _).2 h5)

end Step

open PlaceAt in
/-- The statement for ideals. -/
theorem exists_points_isMax [IsAlgClosed Ω] {G : MvPolynomial (Fin 2) Ω}
    (hGp : (Ideal.span {G}).IsPrime) (𝔞 : Ideal (MvPolynomial (Fin 2) Ω)) (hG : G ∈ 𝔞)
    (h𝔞 : ¬ 𝔞 ≤ Ideal.span {G}) : ∃ (n : ℕ) (P : Fin n → Fin 2 → Ω), (∀ r, eval (P r) G = 0) ∧
      ∀ (L : Type w) [Field L] (θ : Ω →+* L) (v : AbsoluteValue L ℝ) (x : Fin 2 → L),
        PlaceAt G θ v x → IsMax θ v x 𝔞 (∏ r, distAt θ v x (P r)) := by
  have : Infinite Ω := IsAlgClosed.instInfinite
  induction 𝔞 using WellFoundedGT.induction with
  | ind 𝔞 ih =>
    by_cases htop : 𝔞 = ⊤
    · refine ⟨0, Fin.elim0, fun r => r.elim0, fun L _ θ v x hx => ⟨fun f _ => ?_, 1, ?_, ?_⟩⟩
      · simpa using hx.eval₂_le_one f
      · rw [htop]
        trivial
      · simp
    rcases exists_zero_or_mul_mem htop (pderiv 1 G) with ⟨f, hf, hDf⟩ | ⟨P, hP, hPD⟩
    · -- a polynomial can be added to the ideal
      have hlt : 𝔞 < 𝔞 ⊔ Ideal.span {f} := lt_of_le_of_ne le_sup_left fun h => hf (by
        rw [h]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
      obtain ⟨n, P, hPG, h⟩ := ih _ hlt (hlt.le hG) fun h => h𝔞 (hlt.le.trans h)
      refine ⟨n, P, hPG, fun L _ θ v x hx => ?_⟩
      have h1 := h L θ v x hx
      refine ⟨fun g hg => h1.1 g (hlt.le hg), ?_⟩
      obtain ⟨g, hg, hgc⟩ := h1.2
      obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := Submodule.mem_sup.1 hg
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hg₂
      have h2 : v (eval₂ θ x (pderiv 1 G * f)) = v (eval₂ θ x f) := by
        rw [eval₂_mul, map_mul, hx.eval_pderiv, one_mul]
      have h3 : v (eval₂ θ x (c * f)) ≤ v (eval₂ θ x (pderiv 1 G * f)) := by
        rw [h2, eval₂_mul, map_mul]
        exact (mul_le_mul_of_nonneg_right (hx.eval₂_le_one c) (v.nonneg _)).trans_eq (one_mul _)
      have h4 := hx.nonarchimedean (eval₂ θ x g₁) (eval₂ θ x (c * f))
      rw [← eval₂_add, hgc] at h4
      rcases le_max_iff.1 h4 with h5 | h5
      · exact ⟨g₁, hg₁, le_antisymm (h1.1 g₁ (hlt.le hg₁)) h5⟩
      · exact ⟨_, hDf, le_antisymm (h1.1 _ (hlt.le hDf)) (h5.trans h3)⟩
    · -- the ideal is divided by the ideal of the point `P`
      have hlt := lt_quotientAt hGp hG h𝔞 hP hPD
      obtain ⟨n, Q, hQG, h⟩ := ih _ hlt (hlt.le hG) fun h => h𝔞 (hlt.le.trans h)
      refine ⟨n + 1, Fin.cons P Q, fun r => ?_, fun L _ θ v x hx => ?_⟩
      · cases r using Fin.cases with
        | zero => exact hP G hG
        | succ r => exact hQG r
      have h1 := h L θ v x hx
      obtain ⟨c, hc⟩ := hx.exists_isMax 𝔞
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      set d := distAt θ v x P with hd
      have hd0 : 0 ≤ d := (v.nonneg _).trans (le_max_left _ _)
      have hev (k : Fin 2) (Ψ : MvPolynomial (Fin 2) Ω) :
          v (eval₂ θ x ((C (P k) - X k) * Ψ)) = v (x k - θ (P k)) * v (eval₂ θ x Ψ) := by
        rw [eval₂_mul, map_mul, eval₂_sub, eval₂_C, eval₂_X, AbsoluteValue.map_sub]
      -- the largest value for the new ideal, multiplied with the distance
      have hle : d * ∏ r, distAt θ v x (Q r) ≤ c := by
        obtain ⟨Ψ, hΨ, hΨc⟩ := h1.2
        rw [← hΨc]
        rcases max_choice (v (x 0 - θ (P 0))) (v (x 1 - θ (P 1))) with h2 | h2
        · rw [hd, distAt, h2, ← hev 0]
          exact hc.1 _ (hΨ 0)
        · rw [hd, distAt, h2, ← hev 1]
          exact hc.1 _ (hΨ 1)
      have hge : c ≤ d * ∏ r, distAt θ v x (Q r) := by
        obtain ⟨f, hf, hfc⟩ := hc.2
        rcases (hx.distAt_le_one P).lt_or_eq with h2 | h2
        · obtain ⟨g, hg, hΨ⟩ := exists_mem_quotientAt hG (hP G hG)
          obtain ⟨Ψ, hΨ𝔞, hΨ'⟩ := hΨ f hf (hP f hf)
          obtain ⟨b, hb⟩ := hΨ' 0
          have h3 : v (eval₂ θ x (g 0)) = 1 := by
            have h4 := hx.close_eval₂ hd0 (y := θ ∘ P) (fun k => ⟨hx.integral k, hx.le_one _, by
              fin_cases k
              exacts [le_max_left _ _, le_max_right _ _]⟩) (g 0)
            have h5 : v (eval₂ θ (θ ∘ P) (g 0)) = 1 := by
              rw [eval₂_comp_eval, hg]
              exact hx.trivial _ hPD
            refine le_antisymm h4.1 ?_
            by_contra h6
            have h7 := hx.nonarchimedean (eval₂ θ x (g 0))
              (-(eval₂ θ x (g 0) - eval₂ θ (θ ∘ P) (g 0)))
            rw [show eval₂ θ x (g 0) + -(eval₂ θ x (g 0) - eval₂ θ (θ ∘ P) (g 0)) =
              eval₂ θ (θ ∘ P) (g 0) by ring, AbsoluteValue.map_neg, h5] at h7
            exact h7.not_gt (max_lt (not_le.1 h6) (h4.2.2.trans_lt h2))
          have h4 : v (x 0 - θ (P 0)) * v (eval₂ θ x Ψ) = c := by
            rw [← hev 0, hb, eval₂_add, eval₂_mul, eval₂_mul, hx.eval_eq, mul_zero, add_zero,
              map_mul, h3, one_mul, hfc]
          rw [← h4]
          exact mul_le_mul (le_max_left _ _) (h1.1 Ψ hΨ𝔞) (v.nonneg _) hd0
        · rw [hd, h2, one_mul, ← hfc]
          exact h1.1 f (hlt.le hf)
      rwa [le_antisymm hge hle] at hc

/-- **The common zeros of polynomials on a plane curve.** For finitely many polynomials that do not
all vanish on the curve there are finitely many points of the curve over the algebraically closed
field such that the largest absolute value of the polynomials at a point `x` is the product of the
distances of `x` and these points, for all absolute values that are trivial on the field. -/
theorem exists_points_iSup_eq [IsAlgClosed Ω] {G : MvPolynomial (Fin 2) Ω}
    (hGp : (Ideal.span {G}).IsPrime) {ι : Type*} [Finite ι] {f : ι → MvPolynomial (Fin 2) Ω}
    (hf : ∃ i, f i ∉ Ideal.span {G}) : ∃ (n : ℕ) (P : Fin n → Fin 2 → Ω),
      (∀ r, eval (P r) G = 0) ∧
        ∀ (L : Type w) [Field L] (θ : Ω →+* L) (v : AbsoluteValue L ℝ) (x : Fin 2 → L),
          PlaceAt G θ v x → ⨆ i, v (eval₂ θ x (f i)) = ∏ r, distAt θ v x (P r) := by
  obtain ⟨i₀, hi₀⟩ := hf
  have hfi (i : ι) : f i ∈ Ideal.span (insert G (Set.range f)) :=
    Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  obtain ⟨n, P, hP, h⟩ := exists_points_isMax.{u, w} hGp (Ideal.span (insert G (Set.range f)))
    (Ideal.subset_span (Set.mem_insert _ _)) fun h => hi₀ (h (hfi i₀))
  refine ⟨n, P, hP, fun L _ θ v x hx => ?_⟩
  have h1 := h L θ v x hx
  have hbdd : BddAbove (Set.range fun i => v (eval₂ θ x (f i))) := (Set.finite_range _).bddAbove
  have : Nonempty ι := ⟨i₀⟩
  refine le_antisymm (ciSup_le fun i => h1.1 _ (hfi i)) ?_
  obtain ⟨g, hg, hgc⟩ := h1.2
  rw [← hgc]
  have hsup : 0 ≤ ⨆ i, v (eval₂ θ x (f i)) := Real.iSup_nonneg fun i => v.nonneg _
  clear hgc
  induction hg using Submodule.span_induction with
  | mem g hg =>
    rcases hg with rfl | ⟨i, rfl⟩
    · rw [hx.eval_eq, map_zero]
      exact hsup
    · exact le_ciSup hbdd i
  | zero => simpa using hsup
  | add g g' _ _ hg hg' =>
    rw [eval₂_add]
    exact (hx.nonarchimedean _ _).trans (max_le hg hg')
  | smul a g _ hg =>
    rw [smul_eq_mul, eval₂_mul, map_mul]
    exact (mul_le_mul_of_nonneg_right (hx.eval₂_le_one a) (v.nonneg _)).trans
      (by rwa [one_mul])

end P0160
