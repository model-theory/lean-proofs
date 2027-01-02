module

public import Formalized.P0160.MainEstimate.Stage

/-!
# The comparison of the norms for a given number of copies

Let `B` be the data for `n` copies (`P0160.System.Stage`). We prove that at almost every place that
is not trivial on the elements with the position `0` the norm of the tensor product of the copies,
on the leading coefficients, is at most `exp c` times the norm that is given by the matrix `Z`
(`P0160.System.Stage.ae_dom`). There are three cases.

* The place is not trivial on the tuple `θ`: we use the interpolation at the nodes
  after clearing denominators (`P0160.nodes_tpow_dom_denom`).
* The place is trivial on the elements with support outside of the interval, and one of the bases in
  the finite list is adapted: we use the conditions for unbalanced words (`P0160.balanced_dom`).
* In the other cases we use the trivial estimate (`P0160.trivial_dom`).
-/

@[expose] public section

open P0102 MeasureTheory Matrix Polynomial

universe w

namespace P0160

/-- Interpolate after clearing a denominator in each copy. In the weighted bound at a node,
the extra logarithms cancel the absolute value of the product of the denominators. The same
cancellation at the original point leaves the adjusted weight only in the gain. -/
theorem nodes_tpow_dom_denom {L : Type*} [Field L] {K n m r : ℕ}
    (v : AbsoluteValue L ℝ) (σ' : L →+* L) (x : Fin K → L)
    {φ : Fin n → Fin K → Matrix (Fin m) (Fin r) L} {Y : Fin n → Matrix (Fin m) (Fin r) L}
    {D : Fin n → L} (hD : ∀ j, D j ≠ 0) (hY : ∀ j s i, D j * Y j s i = ∑ k, x k * φ j k s i)
    {Γ W : (L → ℝ) → ℝ} {kn : ℕ} {u : Fin kn → L →+* L}
    (hu : ∀ l j k s i, u l (φ j k s i) = φ j k s i) {Ψ : Fin n → ℝ}
    (hφ : ∀ j k s i, v (σ' (φ j k s i)) ≤ Real.exp (Ψ j))
    (hΓ : archFactor v (r ^ n) * (archFactor v (K ^ n) * Real.exp (∑ j, Ψ j)) ≤
      Real.exp (Γ fun c => v (σ' c)))
    {y : (Fin n → Fin r) → L} {N' : ℝ} (hN0 : 0 ≤ N') (hN1 : ∀ i, v (y i) ≤ N')
    (hN2 : ∀ l s, v (∑ i, σ' (u l (tpow Y s i)) * y i) *
      Real.exp (-W fun c => v (σ' (u l c))) ≤ N') (s : Fin n → Fin m) :
    v (∑ i, σ' (tpow Y s i) * y i) ≤ archFactor v (Fintype.card (Exponents K n)) *
      Real.exp ((W fun c => v (σ' c)) +
        nodeGain (monomials x n) Γ (denomWeight W D) u fun c => v (σ' c)) * N' := by
  let Y' (j) := D j • Y j
  let Δ (τ : L →+* L) := ∑ j, Real.log (v (τ (D j)))
  have hscale (τ : L →+* L) (t) : v (∑ i, τ (tpow Y' t i) * y i) =
      Real.exp (Δ τ) * v (∑ i, τ (tpow Y t i) * y i) := by
    have h1 (i) : tpow Y' t i = (∏ j, D j) * tpow Y t i := by
      simp only [Y', tpow_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    simp only [h1, map_mul, mul_assoc, ← Finset.mul_sum]
    congr 1
    dsimp only [Δ]
    rw [map_prod, map_prod, Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => (Real.exp_log (v.pos
      ((_root_.map_ne_zero τ).2 (hD j)))).symm
  have hnodes (l t) : v (∑ i, σ' (u l (tpow Y' t i)) * y i) *
      Real.exp (-denomWeight W D fun c => v (σ' (u l c))) ≤ N' := by
    change v (∑ i, (σ'.comp (u l)) (tpow Y' t i) * y i) *
      Real.exp (-(W _ + Δ (σ'.comp (u l)))) ≤ N'
    rw [hscale, add_comm (W _), neg_add, Real.exp_add, mul_mul_mul_comm, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_mul]
    exact hN2 l t
  have h := nodes_tpow_dom v σ' x (φ := φ) (Y := Y') hY hu hφ hΓ hN0 hN1 hnodes s
  rw [hscale] at h
  refine (mul_le_mul_iff_right₀ (Real.exp_pos (Δ σ'))).1 (h.trans_eq ?_)
  change _ * Real.exp ((W _ + Δ σ') + _) * _ = _
  rw [add_right_comm, Real.exp_add _ (Δ σ')]
  ring

/-- The values of an adapted basis are bounded from below. -/
theorem neg_low_le {L : Type*} [Field L] {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {m r : ℕ} {Y : Matrix (Fin m) (Fin r) L}
    (hY : ∃ f : Fin r → Fin m, (Y.submatrix f id).det ≠ 0) {μ μ' : Matrix (Fin r) (Fin r) L}
    (h : μ * μ' = 1) (hμ : ∀ i j, v (μ i j) ≤ 1) (hμ' : ∀ i j, v (μ' i j) ≤ 1) (i : Fin r) :
    -max 0 (r * lgEntry Y v - lgMinor Y v) ≤ Real.log (⨆ s, v ((Y * μ) s i)) := by
  obtain ⟨f, hf⟩ := hY
  have hdet : v μ.det = 1 := IntMat.det_eq_one hv hμ hμ' h
  have hdet0 : μ.det ≠ 0 := fun h0 => by simp [h0] at hdet
  let β (i : Fin r) : ℝ := Real.log (⨆ s, v ((Y * μ) s i))
  have hpos (i) : 0 < ⨆ s, v ((Y * μ) s i) := by
    obtain ⟨s, hs⟩ := exists_ne_zero_of_minor hf hdet0 i
    exact (v.pos hs).trans_le (le_iSup_of_finite (fun s => v ((Y * μ) s i)) s)
  have hβ (i) : Real.exp (β i) = ⨆ s, v ((Y * μ) s i) := Real.exp_log (hpos i)
  have h1 : lgMinor Y v ≤ ∑ i, β i := by
    have h2 := wminor_mul_le (v := v) (Z := Y) (ω := fun _ _ => 0) (g := μ)
      (B := fun c => Real.exp (β c)) (fun c => (Real.exp_pos _).le) fun s c => by
        rw [Real.exp_zero, mul_one, hβ]
        exact le_iSup_of_finite (fun s => v ((Y * μ) s c)) s
    rw [hdet, mul_one, archFactor_of_isNonarchimedean hv, one_mul, ← Real.exp_sum, wminor_zero,
      ← exp_lgMinor v ⟨f, hf⟩] at h2
    exact Real.exp_le_exp.1 h2
  have h2 (i) : β i ≤ lgEntry Y v := by
    refine (Real.log_le_iff_le_exp (hpos i)).2 (Real.iSup_le (fun s => ?_) (Real.exp_pos _).le)
    rw [Matrix.mul_apply]
    refine sum_le_of_isNonarchimedean hv _ (Real.exp_pos _).le fun k _ => ?_
    rw [map_mul]
    exact (mul_le_mul (abv_le_exp_lgEntry v Y s k) (hμ k i) (v.nonneg _)
      (Real.exp_pos _).le).trans_eq (mul_one _)
  have h3 := Finset.single_le_sum (f := fun k => lgEntry Y v - β k)
    (fun k _ => sub_nonneg.2 (h2 k)) (Finset.mem_univ i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h3
  have h4 := le_max_right 0 (r * lgEntry Y v - lgMinor Y v)
  have h5 := lgEntry_nonneg v Y
  change _ ≤ β i
  linarith

theorem System.CurvePoint.natDegree_pos {e : ℝ} {S : System.{w} e} {a b : ℚ} {T : Subfield S.L}
    (Γ : System.CurvePoint S a b T) : 0 < Γ.G.natDegree := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have h3 := Γ.root
  rw [Polynomial.eq_one_of_monic_natDegree_zero Γ.monic h, map_one] at h3
  exact one_ne_zero h3

namespace System.Stage

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T : Subfield S.L} {Γ : CurvePoint S a b T}
  {R : S.H.Repr} {P : Finset ℚ} {m r : ℕ} {M : GoodMatrix Γ R P m r} {U : Setup M}
  {ζ : PowerSeries S.L} (B : Stage U ζ)

/-- The values of the identity part of the matrix `Z`. -/
theorem Z_mulVec_inl (τ : S.L →+* S.L) (y : B.KD × (Fin B.n → Fin r) → S.L) (q) :
    (B.Z.map τ *ᵥ y) (.inl q) = y q := by
  change ∑ p, τ ((Pi.single q 1 : B.KD × (Fin B.n → Fin r) → S.L) p) * y p = y q
  rw [Finset.sum_eq_single q (fun p _ hp => ?_) (by simp)]
  · rw [Pi.single_eq_same, map_one, one_mul]
  · rw [Pi.single_eq_of_ne hp, map_zero, zero_mul]

/-- The values of the part of the matrix `Z` that belongs to the nodes. -/
theorem Z_mulVec_node (τ : S.L →+* S.L) (y : B.KD × (Fin B.n → Fin r) → S.L) (t) :
    (B.Z.map τ *ᵥ y) (.inr (.inl t)) =
      ∑ i, τ (S.shift (B.ρ t.1) (tpow B.val t.2.2 i)) * y (t.2.1, i) := by
  change ∑ p, τ (if p.1 = t.2.1 then S.shift (B.ρ t.1) (tpow B.val t.2.2 p.2) else 0) * y p = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t.2.1 (fun k _ hk => ?_) (by simp)]
  · exact Finset.sum_congr rfl fun i _ => by rw [ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right hk, map_zero, zero_mul]

theorem A_mulVec (τ : S.L →+* S.L) (x : B.KD × Fin B.k → S.L) (k i) :
    (B.A.map τ *ᵥ x) (k, i) = ∑ c, τ (B.f i c) * x (k, c) := by
  change ∑ p : B.KD × Fin B.k, τ (if k = p.1 then B.f i p.2 else 0) * x p = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k (fun k' _ hk => ?_) (by simp)]
  · exact Finset.sum_congr rfl fun i _ => by rw [ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right hk.symm, map_zero, zero_mul]

variable [Countable S.L]

/-- **The comparison of the norms.** See the explanation at the head of the file. -/
theorem ae_dom (h0 : a < 0 ∧ 0 < b) (hT : T ≤ S.sector a b {0}) (hr : 0 < r)
    (hP : ∀ p ∈ P, 0 < p ∧ p < b) (hζ : ∀ k, PowerSeries.coeff k ζ ∈ S.sector a b {0})
    {σ' : ℚ ↪o ℚ} (hσ' : ∀ x, x ≤ 0 ∨ b ≤ x → σ' x = x) :
    ∀ᵐ w ∂R.ν, ¬ IsTrivial R a b {0} w →
      ∀ α ≤ B.s₀, ∀ (x : B.KD × Fin B.k → S.L) (s : Fin B.n → Fin m),
        R.abv w ((((tpow (S.copyMatrix M.val B.σ)).map (S.shift σ') *
          coeffMatrix (expCoeff (PowerSeries.C Γ.t + PowerSeries.X) ζ) α *
            B.A.map (S.shift σ')) *ᵥ x) s) ≤
              Real.exp (B.c fun y => R.abv w (S.shift σ' y)) *
                ⨆ t, R.abv w (((B.Z * B.A).map (S.shift σ') *ᵥ x) t) *
                  Real.exp (B.ω t fun y => R.abv w (S.shift σ' y)) := by
  have hfix (j) : ∀ x, x ≤ 0 ∨ b ≤ x → (B.σ j).trans σ' x = x := fun x hx => by
    change σ' (B.σ j x) = x
    rw [B.copies.fix j x hx, hσ' x hx]
  have hτA (m') (k : B.KD) :
      expCoeff (PowerSeries.C Γ.t + PowerSeries.X) ζ m' k ∈ S.sector a b {0} := by
    refine expCoeff_mem (fun i => ?_) hζ _ _
    rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
    refine add_mem ?_ ?_
    · split_ifs
      exacts [Γ.t_mem, zero_mem _]
    · split_ifs
      exacts [one_mem _, zero_mem _]
  filter_upwards [ae_all_iff.2 fun j => ae_abv_shift_eq R h0 hP (hfix j),
    ae_abv_shift_eq R h0 hP hσ'] with w h1 h2 hA α hα x s
  have hfixA {c : S.L} (hc : c ∈ S.sector a b {0}) : S.shift σ' c = c :=
    shift_eq_self_of_mem_zero h0.1 hσ' hc
  let v : AbsoluteValue S.L ℝ := (R.abv w).comp (S.shift σ').injective
  have hvA : ¬ TrivOn v (S.sector a b {0}) := fun h => hA fun c hc => by
    have h3 := h c hc
    change Real.log (R.abv w (S.shift σ' c)) = 0 at h3
    rwa [hfixA hc] at h3
  have hvarch (N : ℕ) (hN : 0 < N) : archFactor (R.abv w) N = Real.exp (archLog N v) := by
    rw [← exp_archLog R w hN]
    exact congrArg Real.exp (archLog_comp N (S.shift σ') _).symm
  set y := B.A.map (S.shift σ') *ᵥ x with hy
  set N' := ⨆ t, R.abv w (((B.Z * B.A).map (S.shift σ') *ᵥ x) t) * Real.exp (B.ω t v) with hN'
  have hN0 : 0 ≤ N' := Real.iSup_nonneg fun t => mul_nonneg ((R.abv w).nonneg _) (Real.exp_pos _).le
  have hrow (t) : R.abv w ((B.Z.map (S.shift σ') *ᵥ y) t) * Real.exp (B.ω t v) ≤ N' := by
    have h3 : B.Z.map (S.shift σ') *ᵥ y = (B.Z * B.A).map (S.shift σ') *ᵥ x := by
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec]
    rw [h3]
    exact le_iSup_of_finite (fun t => R.abv w (((B.Z * B.A).map (S.shift σ') *ᵥ x) t) *
      Real.exp (B.ω t v)) t
  -- the leading coefficients
  let τ : B.KD → S.L := expCoeff (PowerSeries.C Γ.t + PowerSeries.X) ζ α
  let z (i : Fin B.n → Fin r) : S.L := ∑ k, τ k * y (k, i)
  set N'' := Real.exp (B.psi v - B.lT v) * N' with hN''
  have hN''0 : 0 ≤ N'' := mul_nonneg (Real.exp_pos _).le hN0
  have hδ : 0 < B.D * Γ.G.natDegree := Nat.mul_pos B.D_pos Γ.natDegree_pos
  have hτ (k) : R.abv w (τ k) ≤ Real.exp (posLog (fun p : Fin (B.s₀ + 1) × B.KD =>
      expCoeff (PowerSeries.C Γ.t + PowerSeries.X) ζ p.1 p.2) v) := by
    have h3 := abv_le_exp_posLog v (fun p : Fin (B.s₀ + 1) × B.KD =>
      expCoeff (PowerSeries.C Γ.t + PowerSeries.X) ζ p.1 p.2) (⟨α, by omega⟩, k)
    change R.abv w (S.shift σ' (τ k)) ≤ _ at h3
    rwa [hfixA (hτA α k)] at h3
  have hlin {y' : B.KD → S.L} {X : ℝ}
      (h : ∀ k, R.abv w (y' k) ≤ N' * Real.exp (X - B.lT v)) :
      R.abv w (∑ k, τ k * y' k) ≤ Real.exp X * N'' := by
    have h3 := abv_dotProduct_le (v := R.abv w) (x := τ) (y := y') (Real.exp_pos _).le
      (mul_nonneg hN0 (Real.exp_pos _).le) hτ h
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hvarch _ hδ] at h3
    refine h3.trans_eq ?_
    rw [hN'', psi, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add]
    ring
  have hz (i) : R.abv w (z i) ≤ N'' := by
    have h3 := hlin (y' := fun k => y (k, i)) (X := 0) fun k => by
      have h4 := hrow (.inl (k, i))
      rw [Z_mulVec_inl] at h4
      rw [zero_sub, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      exact h4
    rwa [Real.exp_zero, one_mul] at h3
  have hznode (l s') : R.abv w (∑ i, S.shift σ' (S.shift (B.ρ l) (tpow B.val s' i)) * z i) *
      Real.exp (-B.W fun c => v (S.shift (B.ρ l) c)) ≤ N'' := by
    have h3 := hlin (y' := fun k => ∑ i, S.shift σ' (S.shift (B.ρ l) (tpow B.val s' i)) *
      y (k, i)) (X := B.W fun c => v (S.shift (B.ρ l) c)) fun k => by
        have h4 := hrow (.inr (.inl (l, k, s')))
        rw [Z_mulVec_node] at h4
        rw [← neg_sub, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
        exact h4
    have h4 : ∑ k, τ k * ∑ i, S.shift σ' (S.shift (B.ρ l) (tpow B.val s' i)) * y (k, i) =
        ∑ i, S.shift σ' (S.shift (B.ρ l) (tpow B.val s' i)) * z i := by
      simp only [z, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h4] at h3
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), mul_comm N'']
    exact h3
  -- the value of the tensor product
  have hval : (((tpow (S.copyMatrix M.val B.σ)).map (S.shift σ') *
      coeffMatrix (expCoeff (PowerSeries.C Γ.t + PowerSeries.X) ζ) α *
        B.A.map (S.shift σ')) *ᵥ x) s = ∑ i, S.shift σ' (tpow B.val s i) * z i := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [coeffMatrix_mulVec]
    rfl
  rw [hval]
  have hcv : B.c v = B.psi v + B.c₀ v - B.lT v := by
    rw [c, ite_eq_right (show (v : S.L → ℝ) ∉ {v | TrivOn v (S.sector a b {0})} from hvA)]
  suffices hs : R.abv w (∑ i, S.shift σ' (tpow B.val s i) * z i) ≤ Real.exp (B.c₀ v) * N'' by
    refine hs.trans_eq ?_
    change _ = Real.exp (B.c v) * N'
    rw [hcv, hN'', ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hY (j) (s i) : B.den j * B.val j s i = ∑ k, U.x k * B.ψ j (k, s, i) := by
    change S.shift (B.σ j) U.D₀ * S.shift (B.σ j) (M.val s i) = _
    rw [← map_mul, U.val_eq, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, shift_eq_self_of_mem_zero h0.1 (B.copies.fix j) (U.x_mem k)]
    rfl
  by_cases hg : 0 < U.g v
  · -- the interpolation at the nodes
    have h3 := nodes_tpow_dom_denom (R.abv w) (S.shift σ') U.x
      (φ := fun j k => Matrix.of fun s i => B.ψ j (k, s, i)) (Y := B.val) B.den_ne hY
      (Γ := gammaFn B.ψ (r ^ B.n * (U.K₀ + 1) ^ B.n)) (W := B.W)
      (u := fun l => S.shift (B.ρ l)) (fun l j k s i => B.ρ_φ l j k s i)
      (Ψ := fun j => posLog (B.ψ j) v) (fun j k s i => abv_le_exp_posLog v (B.ψ j) (k, s, i)) (by
        change _ ≤ Real.exp (archLog _ v + ∑ j, posLog (B.ψ j) v)
        rw [Real.exp_add, ← hvarch _ (by positivity), archFactor_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
          (archFactor_nonneg _)
        exact archFactor_mono (Nat.pow_le_pow_left (Nat.le_succ _) _)) hN''0 hz hznode s
    refine h3.trans_eq ?_
    have hcard : 0 < Fintype.card (Exponents U.K₀ B.n) := by
      by_contra! h4
      have h5 : IsEmpty (Exponents U.K₀ B.n) := Fintype.card_eq_zero_iff.1 (by omega)
      have h6 : IsEmpty (Fin B.n → Fin U.K₀) := ⟨fun κ => h5.false (wordExponents κ)⟩
      have h7 : IsEmpty (Fin U.K₀) := ⟨fun k => h6.false fun _ => k⟩
      obtain ⟨f, hf⟩ := M.val_det
      refine hf ?_
      have h8 : M.val = 0 := by
        ext s i
        apply mul_left_cancel₀ U.D₀_ne
        rw [U.val_eq, Matrix.zero_apply, mul_zero]
        exact Finset.sum_eq_zero fun k _ => h7.elim k
      rw [h8]
      have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      exact det_zero
    rw [hvarch _ hcard, c₀, ite_eq_left (show (v : S.L → ℝ) ∈ {v | 0 < U.g v} from hg),
      ← Real.exp_add]
    congr 2
    rw [add_comm]
    rfl
  have hna : IsNonarchimedean (R.abv w) := by
    obtain ⟨i, hi⟩ := U.two
    have h3 := abv_le_exp_posLog v U.θ i
    have h4 : posLog U.θ v = 0 := le_antisymm (not_lt.1 hg) (posLog_nonneg v _)
    rw [h4, Real.exp_zero, hi] at h3
    change R.abv w (S.shift σ' 2) ≤ 1 at h3
    rw [map_ofNat] at h3
    exact isNonarchimedean_of_two_le w h3
  by_cases hgood : (v : S.L → ℝ) ∈ {v | TrivOn v (S.sector a b ∅)} ∩ U.good
  · -- the conditions for unbalanced words
    obtain ⟨hK, hgood'⟩ := hgood
    obtain ⟨t, ht1, ht2, ht3⟩ := Set.mem_iUnion.1 hgood'
    have hwK : IsTrivial R a b ∅ w := fun c hc => by
      have h3 := hK c hc
      change Real.log (R.abv w (S.shift σ' c)) = 0 at h3
      rwa [hfixA (sector_mono (Finset.empty_subset _) hc)] at h3
    have heq (j) {c : S.L} (hc : c ∈ S.sector a b {0} ⊔ S.sector a b P) :
        R.abv w (S.shift σ' (S.shift (B.σ j) c)) = v c := by
      rw [S.shift_shift, h1 j hwK hA c hc]
      exact (h2 hwK hA c hc).symm
    have hmem (s i) : (M.val * U.μ t) s i ∈ S.sector a b {0} ⊔ S.sector a b P := by
      rw [Matrix.mul_apply]
      exact sum_mem fun k _ => mul_mem (M.val_mem hT s k) (U.μ_mem t k i)
    obtain ⟨f, hf⟩ := M.val_det
    have hdet0 : (U.μ t).det ≠ 0 := left_ne_zero_of_mul_eq_one
      (by rw [← det_mul, U.μ_mul, det_one] : (U.μ t).det * (U.μ' t).det = 1)
    have hpos (i) : 0 < ⨆ s, v ((M.val * U.μ t) s i) := by
      obtain ⟨s, hs⟩ := exists_ne_zero_of_minor hf hdet0 i
      exact (v.pos hs).trans_le (le_iSup_of_finite (fun s => v ((M.val * U.μ t) s i)) s)
    have h3 := balanced_dom hna hr (Y := fun j => (B.val j).map (S.shift σ'))
      (μ := fun j => (S.copyMatrix (U.μ t) B.σ j).map (S.shift σ'))
      (μ' := fun j => (S.copyMatrix (U.μ' t) B.σ j).map (S.shift σ')) (fun j => by
        have h4 := congrArg ((S.shift σ').comp (S.shift (B.σ j))).mapMatrix (U.μ_mul t)
        rw [map_mul, map_one] at h4
        exact h4) (fun j i i' => (heq j (U.μ'_mem t i i')).trans_le (ht2 i i'))
      (β := fun i => Real.log (⨆ s, v ((M.val * U.μ t) s i))) (fun j s i => by
        have h4 : ((B.val j).map (S.shift σ') * (S.copyMatrix (U.μ t) B.σ j).map (S.shift σ')) s
            i = S.shift σ' (S.shift (B.σ j) ((M.val * U.μ t) s i)) := by
          rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, map_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [map_mul, map_mul]; rfl
        rw [h4, heq j (hmem s i), Real.exp_log (hpos i)]
        exact le_iSup_of_finite (fun s => v ((M.val * U.μ t) s i)) s) (B := M.low v)
      (fun i => neg_low_le (v := v) (fun c d => by
        change R.abv w (S.shift σ' (c + d)) ≤ _
        rw [map_add]
        exact hna _ _) M.val_det (U.μ_mul t) ht1 ht2 i) ht3
      (ε := (1 / U.N₀ : ℝ)) (by positivity) (y := z) (fun l hl => ?_) hN''0 hz s
    · have h4 : tpow (fun j => (B.val j).map (S.shift σ')) = (tpow B.val).map (S.shift σ') :=
        (tpow_map _ _).symm
      rw [h4] at h3
      refine h3.trans_eq ?_
      rw [c₀, ite_eq_right (show (v : S.L → ℝ) ∉ {v | 0 < U.g v} from hg),
        ite_eq_left ⟨hK, hgood'⟩]
      congr 2
      ring
    · -- the conditions
      have h4 : z = B.f.map (S.shift σ') *ᵥ fun c => ∑ k, τ k * x (k, c) := by
        funext i
        change ∑ k, τ k * y (k, i) = ∑ c, S.shift σ' (B.f i c) * ∑ k, τ k * x (k, c)
        simp only [hy, A_mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring
      have h5 : tpow (fun j => (S.copyMatrix (U.μ' t) B.σ j).map (S.shift σ')) =
          (tpow (S.copyMatrix (U.μ' t) B.σ)).map (S.shift σ') := (tpow_map _ _).symm
      rw [h4, h5, Matrix.mulVec_mulVec, ← Matrix.map_mul]
      change ∑ c, S.shift σ' ((tpow (S.copyMatrix (U.μ' t) B.σ) * B.f) l c) * _ = 0
      exact Finset.sum_eq_zero fun c _ => by rw [B.f_cond t l hl c, map_zero, zero_mul]
  · -- the trivial estimate
    have h3 := trivial_dom hna (Y := fun j => (B.val j).map (S.shift σ'))
      (A := fun j => lgEntry M.val fun c => v (S.shift (B.σ j) c)) (fun j s i =>
        abv_le_exp_lgEntry (v.comp (S.shift (B.σ j)).injective) M.val s i) hN''0 hz s
    have h4 : tpow (fun j => (B.val j).map (S.shift σ')) = (tpow B.val).map (S.shift σ') :=
      (tpow_map _ _).symm
    rw [h4] at h3
    refine h3.trans_eq ?_
    rw [c₀, ite_eq_right (show (v : S.L → ℝ) ∉ {v | 0 < U.g v} from hg), ite_eq_right hgood]

/-- **The block of copies** that is given by the data. -/
noncomputable def toBlock (hS : S.IsClosed) (h0 : a < 0 ∧ 0 < b) (hT : T ≤ S.sector a b {0})
    (hr : 0 < r) (hP : ∀ p ∈ P, 0 < p ∧ p < b)
    (hζ : ∀ k, PowerSeries.coeff k ζ ∈ S.sector a b {0}) : Block M ζ where
  D := B.D
  s₀ := B.s₀
  full := B.full
  n := B.n
  n_pos := B.n_pos
  σ := B.σ
  copies := B.copies
  κs := B.KD × Fin B.k
  nonemptyκ := ⟨((⟨0, B.D_pos⟩, ⟨0, Γ.natDegree_pos⟩), ⟨0, B.k_pos⟩)⟩
  ρ := B.Row
  D'' := B.D''
  degree_lt := B.degree_lt
  A := B.A
  A_mem := B.A_mem
  Z := B.Z
  Z_mem := B.Z_mem h0.1 hT
  ω := B.ω
  ω_tuple := B.ω_tuple hS hr
  ω_height := B.isHeightFn_ω
  det := B.det_ne_zero
  vert t := ⟨.inr (.inr t), rfl, fun _ => rfl⟩
  c := B.c
  c_height := B.isHeightFn_c
  c_triv v := B.c_triv v
  c_zero v := B.c_zero v
  dom _ hσ' := B.ae_dom h0 hT hr hP hζ hσ'

end System.Stage

end P0160
