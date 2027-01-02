module

public import Formalized.P0160.MainEstimate.ArchFactor
public import Formalized.P0160.MainEstimate.HeightFn

/-!
# Interpolation at copies of a point

Let `Z` be a vector of `d` elements of a field `L` with a global height, for example the values of
`d` monomials at a point `x`, and let `τ 0, τ 1, …` be embeddings of `L` into itself that preserve
the height. We consider the linear forms `h ↦ ∑ i, Z i * h i` and `h ↦ ∑ i, τ l (Z i) * h i` for
vectors `h` with coordinates in `L`; for a polynomial with the coefficients `h i` these are its
values at `x` and at the copies `τ l x`. If the copies `τ 0 x, …, τ (l - 1) x, x` have the same law
as `τ 0 x, …, τ l x`, for all `l`, then for some `l`, which is not greater than a given multiple of
`d`, the value at `x` is at almost all places not much larger than the largest one of the values at
the copies `τ 0 x, …, τ (l - 1) x` and of a small multiple of the coefficients
(`P0160.exists_small_gain`). The estimate holds for all coefficients `h i` in `L`.

For the proof let `P0160.nodeMinor` be the largest minor of the matrix whose rows are the vectors of
the copies, with weights, and multiples of the unit vectors. Its logarithm increases with the number
of the copies, and it is bounded. So for some `l` one more copy changes it very little. The
coefficients of `Z` with respect to the rows of the largest minor are quotients of minors, by the
rule of Cramer (`P0160.nodes_dom`).
-/

@[expose] public section

open P0102 MeasureTheory Matrix

universe w

namespace P0160

/-- Let `f₀` be rows of a maximal weighted minor of `W`. If the exchange of one of these rows with
the vector `y`, with the weight `c`, multiplies the weighted minor at most by `K`, then the linear
form `y` is bounded by the linear forms of `W`. -/
theorem dominated_of_minors {L : Type*} [Field L] (v : AbsoluteValue L ℝ) {ρ : Type*} [Finite ρ]
    {d : ℕ} {W : ρ → Fin d → L} {ω : ρ → ℝ} (hω : ∀ s, 0 < ω s) {y : Fin d → L} {c K : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) {f₀ : Fin d → ρ} (h0 : (Matrix.of fun i => W (f₀ i)).det ≠ 0)
    (h : ∀ k, v ((Matrix.of fun i => W (f₀ i)).updateRow k y).det *
      (c * ∏ i ∈ Finset.univ.erase k, ω (f₀ i)) ≤
        K * (v (Matrix.of fun i => W (f₀ i)).det * ∏ i, ω (f₀ i))) (x : Fin d → L) :
    c * v (y ⬝ᵥ x) ≤ archFactor v d * (K * ⨆ s, ω s * v (W s ⬝ᵥ x)) := by
  set A : Matrix (Fin d) (Fin d) L := Matrix.of fun i => W (f₀ i) with hA
  have hAu : IsUnit A.det := h0.isUnit
  set α := y ᵥ* A⁻¹ with hα
  have h1 (k) : c * v (α k) ≤ K * ω (f₀ k) := by
    have h2 := h k
    rw [← vecMul_inv_mul_det hAu, map_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)] at h2
    have h3 : 0 < v A.det * ∏ i ∈ Finset.univ.erase k, ω (f₀ i) :=
      mul_pos (v.pos h0) (Finset.prod_pos fun i _ => hω _)
    refine le_of_mul_le_mul_right ?_ h3
    calc c * v (α k) * (v A.det * ∏ i ∈ Finset.univ.erase k, ω (f₀ i))
        = v (α k) * v A.det * (c * ∏ i ∈ Finset.univ.erase k, ω (f₀ i)) := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  have h4 : y ⬝ᵥ x = ∑ k, α k * (W (f₀ k) ⬝ᵥ x) := by
    have h5 : y = α ᵥ* A := by rw [hα, vecMul_vecMul, nonsing_inv_mul _ hAu, vecMul_one]
    rw [h5, ← dotProduct_mulVec]
    rfl
  have hS (s) : ω s * v (W s ⬝ᵥ x) ≤ ⨆ s, ω s * v (W s ⬝ᵥ x) :=
    le_ciSup (f := fun s => ω s * v (W s ⬝ᵥ x)) (Set.finite_range _).bddAbove s
  have hS0 : 0 ≤ ⨆ s, ω s * v (W s ⬝ᵥ x) :=
    Real.iSup_nonneg fun s => mul_nonneg (hω s).le (v.nonneg _)
  have h6 := abv_sum_le_archFactor (v := v) Finset.univ (x := fun k => α k * (W (f₀ k) ⬝ᵥ x))
    (M := c⁻¹ * (K * ⨆ s, ω s * v (W s ⬝ᵥ x))) (by positivity) fun k _ => by
      rw [map_mul, inv_mul_eq_div, le_div_iff₀ hc]
      calc v (α k) * v (W (f₀ k) ⬝ᵥ x) * c = c * v (α k) * v (W (f₀ k) ⬝ᵥ x) := by ring
        _ ≤ K * ω (f₀ k) * v (W (f₀ k) ⬝ᵥ x) := mul_le_mul_of_nonneg_right (h1 k) (v.nonneg _)
        _ = K * (ω (f₀ k) * v (W (f₀ k) ⬝ᵥ x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hS _) hK
  rw [Finset.card_univ, Fintype.card_fin] at h6
  rw [h4]
  refine (mul_le_mul_of_nonneg_left h6 hc.le).trans_eq ?_
  field_simp

section Nodes

variable {e : ℝ} {L : Type w} [Field L] {d : ℕ}

/-- The rows that belong to the unit vectors and to finitely many copies of the vector `Z`. -/
def nodeRow (Z : Fin d → L) {k : ℕ} (u : Fin k → L →+* L) : Fin d ⊕ Fin k → Fin d → L
  | .inl i => Pi.single i 1
  | .inr l => fun i => u l (Z i)

/-- The logarithms of the weights of these rows. -/
def nodeWeight (Γ W : (L → ℝ) → ℝ) {k : ℕ} (u : Fin k → L →+* L) :
    Fin d ⊕ Fin k → (L → ℝ) → ℝ
  | .inl _ => fun v => -Γ v
  | .inr l => fun v => -W fun c => v (u l c)

/-- The largest weighted minor. -/
noncomputable def nodeMinor (Z : Fin d → L) (Γ W : (L → ℝ) → ℝ) {k : ℕ} (u : Fin k → L →+* L)
    (v : L → ℝ) : ℝ :=
  ⨆ f : Fin d → Fin d ⊕ Fin k, v (Matrix.of fun i => nodeRow Z u (f i)).det *
    Real.exp (∑ i, nodeWeight Γ W u (f i) v)

variable {Z : Fin d → L} {Γ W : (L → ℝ) → ℝ} {k : ℕ} {u : Fin k → L →+* L}

theorem le_nodeMinor (v : L → ℝ) (f : Fin d → Fin d ⊕ Fin k) :
    v (Matrix.of fun i => nodeRow Z u (f i)).det * Real.exp (∑ i, nodeWeight Γ W u (f i) v) ≤
      nodeMinor Z Γ W u v :=
  le_ciSup (f := fun f : Fin d → Fin d ⊕ Fin k => v (Matrix.of fun i => nodeRow Z u (f i)).det *
    Real.exp (∑ i, nodeWeight Γ W u (f i) v)) (Set.finite_range _).bddAbove f

theorem exp_le_nodeMinor (v : AbsoluteValue L ℝ) :
    Real.exp (-(d * Γ v)) ≤ nodeMinor Z Γ W u v := by
  have h1 := le_nodeMinor (Z := Z) (Γ := Γ) (W := W) (u := u) v fun i => .inl i
  have h2 : (Matrix.of fun i : Fin d => nodeRow Z u (.inl i)) = 1 := by
    ext i j
    simp [nodeRow, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [h2, det_one, map_one, one_mul] at h1
  simpa [nodeWeight] using h1

theorem nodeMinor_pos (v : AbsoluteValue L ℝ) : 0 < nodeMinor Z Γ W u v :=
  (Real.exp_pos _).trans_le (exp_le_nodeMinor v)

/-- If all rows, with their weights, have absolute values of at most `exp M`, then the minors are
bounded. -/
theorem nodeMinor_le (v : AbsoluteValue L ℝ) {M : ℝ}
    (h : ∀ s i, v (nodeRow Z u s i) * Real.exp (nodeWeight Γ W u s v) ≤ Real.exp M) :
    nodeMinor Z Γ W u v ≤ archFactor v d.factorial * Real.exp (d * M) := by
  rcases isEmpty_or_nonempty (Fin d → Fin d ⊕ Fin k) with hE | hE
  · rw [nodeMinor, Real.iSup_of_isEmpty]
    exact mul_nonneg (archFactor_nonneg _) (Real.exp_pos _).le
  refine ciSup_le fun f => ?_
  have h1 := abv_det_le_prod (v := v) (A := (Matrix.of fun i => nodeRow Z u (f i))ᵀ)
    (B := fun i => Real.exp (M - nodeWeight Γ W u (f i) v)) fun i s => by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
      exact h (f s) i
  rw [det_transpose, Fintype.card_fin] at h1
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_sum, mul_assoc, ← Real.exp_add, Finset.sum_sub_distrib]
  simp

/-- The change of the logarithm of the largest minor by one more row, the vector `Z` itself. -/
noncomputable def nodeGain (Z : Fin d → L) (Γ W : (L → ℝ) → ℝ) {k : ℕ} (u : Fin k → L →+* L)
    (v : L → ℝ) : ℝ :=
  Real.log (nodeMinor Z Γ W (Fin.snoc (α := fun _ => L →+* L) u (RingHom.id L)) v) -
    Real.log (nodeMinor Z Γ W u v)

/-- **Interpolation.** The linear form of the vector `σ Z` is bounded by the linear forms of its
copies and by a multiple of the coordinates, for all vectors `x` over `L`. -/
theorem nodes_dom (v : AbsoluteValue L ℝ) (σ : L →+* L) (x : Fin d → L) :
    Real.exp (-W fun c => v (σ c)) * v (∑ i, σ (Z i) * x i) ≤ archFactor v d *
      (Real.exp (nodeGain Z Γ W u fun c => v (σ c)) * ⨆ s : Fin d ⊕ Fin k,
        Real.exp (nodeWeight Γ W u s fun c => v (σ c)) * v (∑ i, σ (nodeRow Z u s i) * x i)) := by
  set vσ : AbsoluteValue L ℝ := v.comp σ.injective with hvσ
  have hvσ' : (fun c => v (σ c)) = vσ := rfl
  rw [hvσ']
  set u' : Fin (k + 1) → L →+* L := Fin.snoc (α := fun _ => L →+* L) u (RingHom.id L) with hu'
  -- a maximal minor
  have hne : Nonempty (Fin d → Fin d ⊕ Fin k) := ⟨fun i => .inl i⟩
  obtain ⟨f₀, hf₀⟩ := exists_eq_ciSup_of_finite (f := fun f : Fin d → Fin d ⊕ Fin k =>
    vσ (Matrix.of fun i => nodeRow Z u (f i)).det * Real.exp (∑ i, nodeWeight Γ W u (f i) vσ))
  change _ = nodeMinor Z Γ W u vσ at hf₀
  have hpos : 0 < nodeMinor Z Γ W u vσ := nodeMinor_pos vσ
  have hdet : (Matrix.of fun i => nodeRow Z u (f₀ i)).det ≠ 0 := fun h => by
    rw [h, map_zero, zero_mul] at hf₀
    exact hpos.ne hf₀
  have hσdet (A : Matrix (Fin d) (Fin d) L) : v (A.map σ).det = vσ A.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have h1 := dominated_of_minors v (W := fun s i => σ (nodeRow Z u s i))
    (ω := fun s => Real.exp (nodeWeight Γ W u s vσ)) (fun s => Real.exp_pos _)
    (y := fun i => σ (Z i)) (c := Real.exp (-W vσ)) (K := Real.exp (nodeGain Z Γ W u vσ))
    (Real.exp_pos _) (Real.exp_pos _).le (f₀ := f₀) (fun h => hdet ?_) (fun j => ?_) x
  · exact h1
  · have h2 := hσdet (Matrix.of fun i => nodeRow Z u (f₀ i))
    have h3 : (Matrix.of fun i => nodeRow Z u (f₀ i)).map σ =
        Matrix.of fun i j => σ (nodeRow Z u (f₀ i) j) := rfl
    rw [h3, h, map_zero] at h2
    exact vσ.eq_zero.1 h2.symm
  · -- the minor with the row `Z`
    let f' : Fin d → Fin d ⊕ Fin (k + 1) :=
      Function.update (fun i => Sum.map id Fin.castSucc (f₀ i)) j (.inr (Fin.last k))
    have hrow (s : Fin d ⊕ Fin k) : nodeRow Z u' (Sum.map id Fin.castSucc s) = nodeRow Z u s := by
      rcases s with i | l
      · rfl
      · funext i
        simp [nodeRow, hu']
    have hweight (s : Fin d ⊕ Fin k) :
        nodeWeight (d := d) Γ W u' (Sum.map id Fin.castSucc s) = nodeWeight Γ W u s := by
      rcases s with i | l
      · rfl
      · funext v
        simp [nodeWeight, hu']
    have h2 := le_nodeMinor (Z := Z) (Γ := Γ) (W := W) (u := u') vσ f'
    have h3 : (Matrix.of fun i => nodeRow Z u' (f' i)) =
        (Matrix.of fun i => nodeRow Z u (f₀ i)).updateRow j Z := by
      ext i l
      by_cases hi : i = j
      · subst hi
        simp [f', nodeRow, hu']
      · simp [f', hi, hrow]
    have h4 : ∑ i, nodeWeight Γ W u' (f' i) vσ =
        -W vσ + ∑ i ∈ Finset.univ.erase j, nodeWeight Γ W u (f₀ i) vσ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp only [f', Function.update_self, nodeWeight, hu', Fin.snoc_last]
        rfl
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [f', Function.update_of_ne (Finset.ne_of_mem_erase hi), hweight]
    rw [h3, h4, Real.exp_add, Real.exp_sum] at h2
    have h5 : Real.exp (nodeGain Z Γ W u vσ) * nodeMinor Z Γ W u vσ = nodeMinor Z Γ W u' vσ := by
      rw [nodeGain, Real.exp_sub, Real.exp_log hpos, Real.exp_log (nodeMinor_pos vσ),
        div_mul_cancel₀ _ hpos.ne']
    have h6 : (Matrix.of fun i l => σ (nodeRow Z u (f₀ i) l)).updateRow j (fun i => σ (Z i)) =
        ((Matrix.of fun i => nodeRow Z u (f₀ i)).updateRow j Z).map σ := by
      ext i l
      by_cases hi : i = j
      · subst hi
        simp
      · simp [hi]
    rw [h6, hσdet]
    refine h2.trans_eq ?_
    rw [← h5, ← hf₀, Real.exp_sum]
    congr 2
    exact (hσdet _).symm

/-! ### The mean change is small -/

variable [Countable L] {H : GVFHeight e L} {R : H.Repr}

omit [Countable L] in
theorem isHeightFn_log_nodeMinor (hΓ : IsHeightFn R Γ) (hW : IsHeightFn R W)
    (hu : ∀ l, Preserves H (u l)) : IsHeightFn R fun v => Real.log (nodeMinor Z Γ W u v) := by
  refine IsHeightFn.log_iSup_weighted
    (fun f : Fin d → Fin d ⊕ Fin k => (Matrix.of fun i => nodeRow Z u (f i)).det)
    (ω := fun f v => ∑ i, nodeWeight Γ W u (f i) v) fun f => ?_
  refine IsHeightFn.sum _ fun i _ => ?_
  rcases f i with j | l
  · exact hΓ.neg
  · exact (hW.comp (hu l)).neg

/-- **The mean change of the largest minor by one more copy is small.** The sets `𝒢` of absolute
values, the copies `τ l` and the functions `Γ`, `W`, `M` have the following properties: for every
`l` there is an embedding `θ` that preserves the height, moves `Z` to its copy `τ l Z`, fixes the
former copies, and does not change `Γ` and the set `𝒢`; the function `W` is the same for `θ` and for
`τ l`. On `𝒢` all copies, with their weights, have absolute values of at most `exp M`. Then for
every number `N > 0` there is a number `k < N` of copies such that the integral of `P0160.nodeGain`
over `𝒢` is at most the quotient of a fixed integral by `N`. -/
theorem exists_small_gain {τ : ℕ → L →+* L} (hτ : ∀ l, Preserves H (τ l)) (hΓ : IsHeightFn R Γ)
    (hW : IsHeightFn R W) {𝒢 : Set (L → ℝ)} (h𝒢 : MeasurableSet 𝒢)
    (h𝒢' : ∀ (s : ℝ) (v : L → ℝ), 0 < s → (∀ c, 0 ≤ v c) → ((fun c => v c ^ s) ∈ 𝒢 ↔ v ∈ 𝒢))
    (hθ : ∀ l, ∃ θ : L →+* L, Preserves H θ ∧ (∀ i, θ (Z i) = τ l (Z i)) ∧
      (∀ l' < l, ∀ i, θ (τ l' (Z i)) = τ l' (Z i)) ∧
      (∀ v : L → ℝ, Γ (fun c => v (θ c)) = Γ v) ∧
      (∀ v : L → ℝ, W (fun c => v (θ c)) = W fun c => v (τ l c)) ∧
      (∀ l' < l, ∀ v : L → ℝ, W (fun c => v (θ (τ l' c))) = W fun c => v (τ l' c)) ∧
      ∀ v : L → ℝ, (fun c => v (θ c)) ∈ 𝒢 ↔ v ∈ 𝒢)
    {M : (L → ℝ) → ℝ} (hM : IsHeightFn R M)
    (hb : ∀ w, (R.abv w : L → ℝ) ∈ 𝒢 → 0 ≤ M (R.abv w) ∧ 0 ≤ Γ (R.abv w) ∧
      ∀ l i, R.abv w (τ l (Z i)) * Real.exp (-W fun c => R.abv w (τ l c)) ≤
        Real.exp (M (R.abv w))) {N : ℕ} (hN : 0 < N) :
    ∃ k < N, ∫ w, 𝒢.indicator (nodeGain Z Γ W fun l : Fin k => τ l) (R.abv w) ∂R.ν ≤
      (∫ w, 𝒢.indicator (fun v => d * Γ v + d * M v + archLog d.factorial v) (R.abv w) ∂R.ν) /
        N := by
  let A (k : ℕ) (v : L → ℝ) : ℝ := Real.log (nodeMinor Z Γ W (fun l : Fin k => τ l) v)
  have hA (k) : IsHeightFn R (A k) := isHeightFn_log_nodeMinor hΓ hW fun l => hτ l
  let I (k : ℕ) : ℝ := ∫ w, 𝒢.indicator (A k) (R.abv w) ∂R.ν
  have hgain (k : ℕ) : ∫ w, 𝒢.indicator (nodeGain Z Γ W fun l : Fin k => τ l) (R.abv w) ∂R.ν =
      I (k + 1) - I k := by
    obtain ⟨θ, h1, h2, h3, h4, h5, h6, h7⟩ := hθ k
    let u' : Fin (k + 1) → L →+* L :=
      Fin.snoc (α := fun _ => L →+* L) (fun l : Fin k => τ l) (RingHom.id L)
    have hu' (l) : Preserves H (u' l) := by
      refine Fin.lastCases ?_ (fun l => ?_) l
      · simp only [u', Fin.snoc_last]
        exact preserves_id
      · simp only [u', Fin.snoc_castSucc]
        exact hτ l
    have hB : IsHeightFn R fun v => Real.log (nodeMinor Z Γ W u' v) :=
      isHeightFn_log_nodeMinor hΓ hW hu'
    -- the matrix with the row `Z` becomes the matrix with one more copy
    have hrow (s : Fin d ⊕ Fin (k + 1)) (j : Fin d) :
        θ (nodeRow Z u' s j) = nodeRow Z (fun l : Fin (k + 1) => τ l) s j := by
      rcases s with i | l
      · change θ ((Pi.single i 1 : Fin d → L) j) = (Pi.single i 1 : Fin d → L) j
        rw [Pi.single_apply]
        split_ifs <;> simp
      · refine Fin.lastCases ?_ (fun l => ?_) l
        · change θ (u' (Fin.last k) (Z j)) = τ k (Z j)
          simp only [u', Fin.snoc_last]
          exact h2 j
        · change θ (u' l.castSucc (Z j)) = τ l (Z j)
          simp only [u', Fin.snoc_castSucc]
          exact h3 l l.2 j
    have hweight (v : L → ℝ) (s : Fin d ⊕ Fin (k + 1)) :
        nodeWeight (d := d) Γ W u' s (fun c => v (θ c)) =
          nodeWeight Γ W (fun l : Fin (k + 1) => τ l) s v := by
      rcases s with i | l
      · exact congrArg Neg.neg (h4 v)
      · refine Fin.lastCases ?_ (fun l => ?_) l
        · change -W (fun c => v (θ (u' (Fin.last k) c))) = -W fun c => v (τ k c)
          simp only [u', Fin.snoc_last]
          exact congrArg Neg.neg (h5 v)
        · change -W (fun c => v (θ (u' l.castSucc c))) = -W fun c => v (τ l c)
          simp only [u', Fin.snoc_castSucc]
          exact congrArg Neg.neg (h6 l l.2 v)
    have h8 (v : L → ℝ) (hv : ∀ A : Matrix (Fin d) (Fin d) L, v (θ A.det) = v (A.map θ).det) :
        nodeMinor Z Γ W u' (fun c => v (θ c)) =
          nodeMinor Z Γ W (fun l : Fin (k + 1) => τ l) v := by
      refine iSup_congr fun f => ?_
      congr 1
      · refine (hv _).trans ?_
        congr 2
        ext i j
        exact hrow (f i) j
      · congr 1
        exact Finset.sum_congr rfl fun i _ => hweight v (f i)
    have h9 : ∫ w, 𝒢.indicator (fun v => Real.log (nodeMinor Z Γ W u' v)) (R.abv w) ∂R.ν =
        I (k + 1) := by
      rw [← (hB.indicator h𝒢 h𝒢').integral_comp h1]
      refine integral_congr_ae (.of_forall fun w => ?_)
      have h10 := h8 (R.abv w) fun A => by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      by_cases hw : (R.abv w : L → ℝ) ∈ 𝒢
      · simp only [Set.indicator_of_mem hw, Set.indicator_of_mem ((h7 _).2 hw), A, h10]
      · simp only [Set.indicator_of_notMem hw, Set.indicator_of_notMem fun h => hw ((h7 _).1 h)]
    rw [← h9, ← integral_sub (hB.indicator h𝒢 h𝒢').integrable_abv
      ((hA k).indicator h𝒢 h𝒢').integrable_abv]
    refine integral_congr_ae (.of_forall fun w => ?_)
    by_cases hw : (R.abv w : L → ℝ) ∈ 𝒢
    · simp only [Set.indicator_of_mem hw]
      rfl
    · simp only [Set.indicator_of_notMem hw, sub_zero]
  -- the bounds
  have hbound : IsHeightFn R (𝒢.indicator fun v => d * Γ v + d * M v + archLog d.factorial v) :=
    (((hΓ.const_mul _).add (hM.const_mul _)).add (isHeightFn_archLog _)).indicator h𝒢 h𝒢'
  have hIN : I N - I 0 ≤
      ∫ w, 𝒢.indicator (fun v => d * Γ v + d * M v + archLog d.factorial v) (R.abv w) ∂R.ν := by
    rw [← integral_sub ((hA N).indicator h𝒢 h𝒢').integrable_abv
      ((hA 0).indicator h𝒢 h𝒢').integrable_abv]
    refine integral_mono (((hA N).indicator h𝒢 h𝒢').integrable_abv.sub
      ((hA 0).indicator h𝒢 h𝒢').integrable_abv) hbound.integrable_abv fun w => ?_
    by_cases hw : (R.abv w : L → ℝ) ∈ 𝒢
    swap
    · simp only [Set.indicator_of_notMem hw, sub_zero, le_refl]
    simp only [Set.indicator_of_mem hw]
    obtain ⟨h1, h2, h3⟩ := hb w hw
    have h4 : -(d * Γ (R.abv w)) ≤ A 0 (R.abv w) :=
      (Real.le_log_iff_exp_le (nodeMinor_pos _)).2 (exp_le_nodeMinor _)
    have h5 : A N (R.abv w) ≤ archLog d.factorial (R.abv w) + d * M (R.abv w) := by
      refine (Real.log_le_iff_le_exp (nodeMinor_pos _)).2 ?_
      rw [Real.exp_add, exp_archLog R w (Nat.factorial_pos d)]
      refine nodeMinor_le _ fun s i => ?_
      rcases s with j | l
      · simp only [nodeRow, nodeWeight, Pi.single_apply]
        refine (mul_le_mul (b := 1) ?_ (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le
          zero_le_one).trans ?_
        · split_ifs <;> simp
        · rw [one_mul]
          exact Real.one_le_exp h1
      · exact h3 l i
    linarith
  -- one of the changes is at most the mean
  by_contra! h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ k ∈ Finset.range N, (I (k + 1) - I k) = I N - I 0 := Finset.sum_range_sub I N
  have h2 := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hN.ne') fun k hk =>
    (h k (Finset.mem_range.1 hk)).trans_eq (hgain k)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN'.ne', h1] at h2
  linarith

end Nodes

end P0160
