module

public import Formalized.P0102.PropertyU.Reembed.Cramer
public import Formalized.P0102.PropertyU.Reembed.Frame
public import Formalized.P0102.V4.MatrixLemma
public import Formalized.P0102.HeightDensity

/-!
# Sections of positive shifted weight

Let `K` be an algebraically closed field with a height `H`, with finite defects and with an
element of positive height. Let `ℓ` be a height on an extension `F` that extends `H`, `a` a tuple
of elements of `F`, `n` a number, `r` the dimension of the span `W_n` of the monomials of degree
`n` in `a`, and `σ ≥ 0`.

* `P0102.Reembed.pairTuple g γ lam`: the tuple of the elements `lam_i g_i` and `lam_i γ_i g_i`.
* `P0102.Reembed.exists_sections`: there are independent elements `g_1, …, g_j` of `W_n` and
  scalars `γ_i`, `lam_i` such that the heights of the `γ_i` add up to at least
  `h_a(n) - r σ - (c₀ + ρ log r! + η)`, where `c₀` bounds the defect in rank `r`, and such that
  the tuple `pairTuple g γ lam` has height at most `n ℓ(a) - σ + 1 + η + ρ log r`.

Proof. Write the monomials as `E f` (`P0102.Reembed.exists_frame`). Take a basis `c_1, …, c_r` of
`K ^ r` with `P0102.Reembed.exists_basis_adjRow_le`, and let `w_i = h(E) - h(adjRow E c_i)`; the
sum of the `w_i` is at least `h(E) - ρ log r! - c₀ - ε`. Take a tuple `κ = (ϖ, 1)` over `K` with
`σ - 1 ≤ h(κ) ≤ σ`. Keep the `i` with `w_i > h(κ)`, choose `γ_i` with
`w_i - h(κ) - ε < ht γ_i < w_i - h(κ)`, and order these `i` by the heights of the `γ_i`
(`P0102.Reembed.exists_scalars_of_weights`). Balancing by scalars
(`P0102.GVFHeight.exists_height_elim_lt`) gives `lam_i` such that adding the family
`lam_i (1, γ_i) ⊗ κ ⊗ adjRow E c_i` to the minors of `E` raises the height by at most `ε`
(`P0102.Reembed.exists_balancing_scalar`). Put `g_i = c_i · f`. By
`P0102.Reembed.height_sumElim_prod_le` and `P0102.Reembed.height_sections_le` the tuple
`pairTuple g γ lam ⊗ κ` has height at most `ℓ(E f) + r ε + ρ log r`
(`P0102.Reembed.height_pairTuple_add_le`), and `ℓ(E f) = n ℓ(a)` (`P0102.Reembed.height_monVal`).
-/

@[expose] public noncomputable section

universe w

namespace P0102.Reembed

variable {e : ℝ} {K : Type w} {F : Type*} [Field K] [Field F] [Algebra K F] (H : GVFHeight e K)
  {ι : Type*} [Finite ι]

/-- The tuple of the elements `lam_i g_i` and `lam_i γ_i g_i`. -/
def pairTuple {j : ℕ} (g : Fin j → F) (γ lam : Fin j → K) : Fin j × Fin 2 → F :=
  fun p => (lam p.1 * γ p.1 ^ (p.2 : ℕ)) • g p.1

/-! ### Constants and scalars in `K` -/

/-- There is a constant whose height is between `σ - 1` and `σ`. -/
theorem exists_ht_mem_Icc [IsAlgClosed K] (hpos : ∃ x, 0 < H.ht x) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ ϖ : K, σ - 1 ≤ H.ht ϖ ∧ H.ht ϖ ≤ σ := by
  obtain ⟨x, hx⟩ := hpos
  rcases lt_or_ge σ 1 with h | h
  · exact ⟨1, by rw [H.ht_one]; linarith, by rwa [H.ht_one]⟩
  · obtain ⟨y, hy⟩ := H.exists_ht_mem_Ioo hx (r := σ - 1) (s := σ) (by linarith) (by linarith)
    exact ⟨y, hy.1.le, hy.2.le⟩

/-- Let `w_1, …, w_r` and `t` be real numbers and `ε > 0`. For the indices `i` with `w_i > t`,
in a suitable order `s_1, …, s_j`, there are scalars `γ_1, …, γ_j`, not `0`, of decreasing heights
with `ht γ_i < w_{s_i} - t`, such that the sum of these heights is at least the sum of the numbers
`w_i - t - ε` over all `i`. -/
theorem exists_scalars_of_weights [IsAlgClosed K] (hpos : ∃ x, 0 < H.ht x) {r : ℕ}
    (w : Fin r → ℝ) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (j : ℕ) (s : Fin j → Fin r) (γ : Fin j → K), j ≤ r ∧ Function.Injective s ∧
      (∀ i, γ i ≠ 0) ∧ (∀ i, H.ht (γ i) + t < w (s i)) ∧ Antitone (fun i => H.ht (γ i)) ∧
      ∑ i, w i - r * (t + ε) ≤ ∑ i, H.ht (γ i) := by
  classical
  obtain ⟨x, hx⟩ := hpos
  have h1 (i : {i // t < w i}) :
      ∃ y : K, H.ht y ∈ Set.Ioo (max 0 (w i - t - ε)) (w i - t) :=
    H.exists_ht_mem_Ioo hx (le_max_left _ _) (max_lt (by linarith [i.2]) (by linarith))
  choose y hy using h1
  let e₀ : Fin (Fintype.card {i // t < w i}) ≃ {i // t < w i} := (Fintype.equivFin _).symm
  let e : Fin (Fintype.card {i // t < w i}) ≃ {i // t < w i} :=
    (Tuple.sortDesc fun i => H.ht (y (e₀ i))).trans e₀
  refine ⟨_, fun i => (e i).1, fun i => y (e i), ?_, Subtype.val_injective.comp e.injective,
    fun i h => ?_, fun i => ?_, Tuple.antitone_sortDesc fun i => H.ht (y (e₀ i)), ?_⟩
  · simpa using Fintype.card_subtype_le fun i => t < w i
  · have h2 := (hy (e i)).1
    rw [show y (e i) = 0 from h, H.ht_zero] at h2
    exact absurd (le_max_left _ _) h2.not_ge
  · linarith [(hy (e i)).2]
  · calc ∑ i, w i - r * (t + ε) = ∑ i, (w i - (t + ε)) := by
          rw [Finset.sum_sub_distrib, Fin.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i with t < w i, (w i - (t + ε)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with h
          · exact le_rfl
          · linarith
      _ = ∑ i : {i // t < w i}, (w i - (t + ε)) :=
          Finset.sum_subtype _ (fun i => by simp) _
      _ ≤ ∑ i : {i // t < w i}, H.ht (y i) :=
          Finset.sum_le_sum fun i _ => by
            linarith [(hy i).1, le_max_right 0 (w i - t - ε)]
      _ = ∑ i, H.ht (y (e i)) := (Equiv.sum_comp e fun i => H.ht (y i)).symm

/-- Condition (F) for tuples with arbitrary finite sets of indices. -/
theorem exists_height_elim_lt_of_finite [IsAlgClosed K]
    (hfin : ∀ r : ℕ, 1 ≤ r → ∃ c, H.DefectLE r c) {α β : Type*} [Finite α] [Finite β]
    {x : α → K} (hx : x ≠ 0) {y : β → K} (hy : y ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ : K, μ ≠ 0 ∧
      H.height (Sum.elim x fun i => μ * y i) < max (H.height x) (H.height y) + δ := by
  let eα := (Finite.equivFin α).symm
  let eβ := (Finite.equivFin β).symm
  have hx' : x ∘ eα ≠ 0 := fun h => hx (eα.surjective.injective_comp_right h)
  have hy' : y ∘ eβ ≠ 0 := fun h => hy (eβ.surjective.injective_comp_right h)
  obtain ⟨μ, hμ, hlt⟩ := H.exists_height_elim_lt hfin hx' hy' hδ
  refine ⟨μ, hμ, ?_⟩
  have h3 : Sum.elim (x ∘ eα) (fun i => μ * (y ∘ eβ) i) =
      (Sum.elim x fun i => μ * y i) ∘ Equiv.sumCongr eα eβ := by
    ext p
    cases p <;> rfl
  rwa [h3, H.height_comp_equiv, H.height_comp_equiv, H.height_comp_equiv] at hlt

/-- The height of the product of the tuples `(1, γ)` and `(ϖ, 1)` and of a tuple `z ≠ 0`. -/
theorem height_shift (γ ϖ : K) {β : Type*} [Finite β] {z : β → K} (hz : z ≠ 0) :
    H.height (fun q : (Fin 2 × Fin 2) × β => γ ^ (q.1.1 : ℕ) * ![ϖ, 1] q.1.2 * z q.2) =
      H.ht γ + H.ht ϖ + H.height z := by
  have h1 : (fun i : Fin 2 => γ ^ (i : ℕ)) ≠ 0 := Function.ne_iff.2 ⟨0, by simp⟩
  have h2 : ![ϖ, 1] ≠ 0 := Function.ne_iff.2 ⟨1, by simp⟩
  have h3 : (fun p : Fin 2 × Fin 2 => γ ^ (p.1 : ℕ) * ![ϖ, 1] p.2) ≠ 0 :=
    Function.ne_iff.2 ⟨(0, 1), by simp⟩
  have h4 : H.height (fun i : Fin 2 => γ ^ (i : ℕ)) = H.ht γ := by
    simpa using H.height_powers γ 1
  rw [H.height_prod h3 hz, H.height_prod h1 h2, h4, H.height_pair]

/-- Balancing by a scalar. Let `c ≠ 0` be a linear form whose weight
`h(E) - h(adjRow E c)` is at least `ht γ + ht ϖ`. Then for some `μ ≠ 0`, adding the family
`μ (1, γ) ⊗ (ϖ, 1) ⊗ adjRow E c` to the minors of `E` raises the height by at most `ε`. -/
theorem exists_balancing_scalar [IsAlgClosed K]
    (hfin : ∀ r : ℕ, 1 ≤ r → ∃ c, H.DefectLE r c) {M : Type*} [Finite M] {r : ℕ}
    {E : Matrix M (Fin r) K} (hE : LinearIndependent K E.col) {c : Fin r → K} (hc : c ≠ 0)
    {γ ϖ : K} (hw : H.ht γ + H.ht ϖ ≤ H.plucker E - H.height (adjRow E c)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ μ : K, μ ≠ 0 ∧ H.height (Sum.elim (minors E)
      fun q : (Fin 2 × Fin 2) × ((Fin r → M) × Fin r) =>
        μ * (γ ^ (q.1.1 : ℕ) * ![ϖ, 1] q.1.2 * adjRow E c q.2)) ≤ H.plucker E + ε := by
  have h1 := height_shift H γ ϖ (adjRow_ne_zero hE hc)
  have h2 : (fun q : (Fin 2 × Fin 2) × ((Fin r → M) × Fin r) =>
      γ ^ (q.1.1 : ℕ) * ![ϖ, 1] q.1.2 * adjRow E c q.2) ≠ 0 := fun h => by
    rw [h, H.height_zero] at h1
    linarith [H.ht_nonneg γ, H.ht_nonneg ϖ, H.height_nonneg (adjRow_ne_zero hE hc)]
  obtain ⟨μ, hμ, hlt⟩ :=
    exists_height_elim_lt_of_finite H hfin (GVFHeight.minors_ne_zero hE) h2 hε
  have h3 : max (H.height (minors E)) (H.height fun q : (Fin 2 × Fin 2) × ((Fin r → M) × Fin r) =>
      γ ^ (q.1.1 : ℕ) * ![ϖ, 1] q.1.2 * adjRow E c q.2) ≤ H.plucker E :=
    max_le le_rfl (by linarith)
  exact ⟨μ, hμ, by linarith⟩

/-! ### The height of the tuple of the sections -/

section

variable (ℓ : GVFHeight e F)
  (hℓ : ∀ {n : ℕ} (x : Fin n → K), ℓ.toFun (algebraMap K F ∘ x) = H.toFun x)

include hℓ in
/-- The main estimate. Let `c_i` be linear forms and `γ_i`, `lam_i`, `ϖ` scalars such that adding
the family `lam_i (1, γ_i) ⊗ (ϖ, 1) ⊗ adjRow E c_i` to the minors of `E` raises the height by at
most `ε`, for every `i`. Then the tuple of the elements `lam_i (c_i · f)` and
`lam_i γ_i (c_i · f)` has height at most `ℓ(E f) - ht ϖ + j ε + ρ log r`. -/
theorem height_pairTuple_add_le {M : Type*} [Finite M] {r : ℕ} {E : Matrix M (Fin r) K}
    (hE : LinearIndependent K E.col) (f : Fin r → F) {j : ℕ} (hj : 0 < j)
    (c : Fin j → Fin r → K) (hc : ∀ i, ∑ k, c i k • f k ≠ 0) (γ lam : Fin j → K)
    (hlam : ∀ i, lam i ≠ 0) (ϖ : K) {ε : ℝ}
    (h : ∀ i, H.height (Sum.elim (minors E)
      fun q : (Fin 2 × Fin 2) × ((Fin r → M) × Fin r) =>
        lam i * (γ i ^ (q.1.1 : ℕ) * ![ϖ, 1] q.1.2 * adjRow E (c i) q.2)) ≤
          H.plucker E + ε) :
    ℓ.height (pairTuple (fun i => ∑ k, c i k • f k) γ lam) + H.ht ϖ ≤
      ℓ.height (fun m => ∑ k, E m k • f k) + j * ε + H.rho * Real.log r := by
  set κ : Fin 2 → K := ![ϖ, 1] with hκ
  let g : Fin j → F := fun i => ∑ k, c i k • f k
  let μ : Fin j × (Fin 2 × Fin 2) → K := fun t => lam t.1 * γ t.1 ^ (t.2.1 : ℕ) * κ t.2.2
  let y : Fin j → (Fin 2 × Fin 2) × ((Fin r → M) × Fin r) → K := fun i q =>
    lam i * (γ i ^ (q.1.1 : ℕ) * κ q.1.2 * adjRow E (c i) q.2)
  -- the family of the elements `μ_t (c_t · f)` is the product of the tuple and of `(ϖ, 1)`
  have h1 : ℓ.height (fun t : Fin j × (Fin 2 × Fin 2) => μ t • ∑ k, c t.1 k • f k) =
      ℓ.height (pairTuple g γ lam) + H.ht ϖ := by
    have hQ : pairTuple g γ lam ≠ 0 := Function.ne_iff.2 ⟨(⟨0, hj⟩, 0), by
      simpa [pairTuple] using ⟨hlam _, hc _⟩⟩
    have hκ1 : algebraMap K F ∘ κ ≠ 0 := Function.ne_iff.2 ⟨1, by simp [hκ]⟩
    rw [← H.height_pair, ← GVFHeight.height_comp_ringHom (f := algebraMap K F) hℓ,
      ← ℓ.height_prod hQ hκ1, ← ℓ.height_comp_equiv (Equiv.prodAssoc (Fin j) (Fin 2) (Fin 2))]
    congr 1
    ext p
    simp only [Function.comp_apply, pairTuple, μ, g, Algebra.smul_def, map_mul,
      Equiv.prodAssoc_apply]
    ring
  -- the family `(μ_t adjRow E c_t)_t` raises the height of the minors by at most `j ε`
  have h2 : H.height (fun p : (Fin j × (Fin 2 × Fin 2)) × ((Fin r → M) × Fin r) =>
      μ p.1 * adjRow E (c p.1.1) p.2) ≤ H.plucker E + j * ε := by
    have h3 : (fun p : (Fin j × (Fin 2 × Fin 2)) × ((Fin r → M) × Fin r) =>
        μ p.1 * adjRow E (c p.1.1) p.2) =
        (Sum.elim (minors E) fun p : Fin j × ((Fin 2 × Fin 2) × ((Fin r → M) × Fin r)) =>
          y p.1 p.2) ∘ fun p => Sum.inr (p.1.1, p.1.2, p.2) := by
      ext p
      simp only [Function.comp_apply, Sum.elim_inr, μ, y]
      ring
    rw [h3]
    refine (H.height_comp_le _ _).trans
      ((height_sumElim_prod_le H (GVFHeight.minors_ne_zero hE) y).trans ?_)
    have h4 : ∑ i, (H.height (Sum.elim (minors E) (y i)) - H.height (minors E)) ≤
        ∑ _i : Fin j, ε :=
      Finset.sum_le_sum fun i _ => sub_le_iff_le_add'.2 (h i)
    have h5 : ∑ _i : Fin j, ε = j * ε := by simp
    exact add_le_add le_rfl (h4.trans h5.le)
  have h6 := height_sections_le H ℓ hℓ hE f (fun t : Fin j × (Fin 2 × Fin 2) => c t.1) μ
    ⟨(⟨0, hj⟩, 0, 1), by simpa [μ, hκ] using ⟨hlam _, hc _⟩⟩
  linarith

end

/-- Sections of degree `n` whose weights, lowered by `σ`, are positive and add up to almost
`h_a(n) - r σ`, with scalars for which the tuple of these sections has height almost
`n ℓ(a) - σ`. -/
theorem exists_sections [IsAlgClosed K] (hpos : ∃ x, 0 < H.ht x)
    (hfin : ∀ r : ℕ, 1 ≤ r → ∃ c, H.DefectLE r c) (ℓ : GVFHeight e F)
    (hℓ : ∀ {n : ℕ} (x : Fin n → K), ℓ.toFun (algebraMap K F ∘ x) = H.toFun x)
    {a : ι → F} {i : ι} (hi : a i ≠ 0) (n : ℕ) {c₀ : ℝ} (hΔ : H.DefectLE (secRank K a n) c₀)
    {σ : ℝ} (hσ : 0 ≤ σ) {η : ℝ} (hη : 0 < η) :
    ∃ (j : ℕ) (g : Fin j → F) (γ lam : Fin j → K), LinearIndependent K g ∧
      (∀ i, g i ∈ W K a n) ∧ (∀ i, γ i ≠ 0) ∧ (∀ i, lam i ≠ 0) ∧
      Antitone (fun i => H.ht (γ i)) ∧
      secHeight H a n - secRank K a n * σ -
          (c₀ + H.rho * Real.log (secRank K a n).factorial + η) ≤ ∑ i, H.ht (γ i) ∧
      (0 < j → ℓ.height (pairTuple g γ lam) ≤
        n * ℓ.height a - σ + 1 + η + H.rho * Real.log (secRank K a n)) := by
  obtain ⟨E, f, hE, hEh, hf, hfW, hmon⟩ := exists_frame H a n
  have hr : (0 : ℝ) < secRank K a n := by exact_mod_cast secRank_pos hi n
  have hη3 : 0 < η / 3 := by linarith
  obtain ⟨ε, hε, hrε⟩ : ∃ ε : ℝ, 0 < ε ∧ secRank K a n * ε = η / 3 :=
    ⟨η / 3 / secRank K a n, div_pos hη3 hr, mul_div_cancel₀ _ hr.ne'⟩
  -- the linear forms `c_i`, their weights, the constant `ϖ` and the scalars `γ_i`
  obtain ⟨C, hC, hCsum⟩ := exists_basis_adjRow_le H hΔ hE hη3
  obtain ⟨ϖ, hϖ1, hϖ2⟩ := exists_ht_mem_Icc H hpos hσ
  obtain ⟨j, s, γ, hjr, hs, hγ, hγw, hanti, hγsum⟩ := exists_scalars_of_weights H hpos
    (fun i => H.plucker E - H.height (adjRow E fun k => C k i)) (H.ht ϖ) hε
  have hCs : LinearIndependent K fun i => C.col (s i) :=
    (Matrix.linearIndependent_cols_of_det_ne_zero hC).comp s hs
  -- the sections `g_i = c_i · f`
  have hg : LinearIndependent K fun i => ∑ k, C k (s i) • f k := by
    refine hCs.map' (Fintype.linearCombination K f) (LinearMap.ker_eq_bot.2 ?_)
    exact hf.fintypeLinearCombination_injective
  -- the scalars `lam_i`
  have hlam (i : Fin j) := exists_balancing_scalar H hfin hE (hCs.ne_zero i) (hγw i).le hε
  choose lam hlam0 hlam using hlam
  refine ⟨j, fun i => ∑ k, C k (s i) • f k, γ, lam, hg,
    fun i => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hfW k), hγ, hlam0, hanti,
    ?_, fun hj => ?_⟩
  · rw [Finset.sum_sub_distrib, Fin.sum_const, nsmul_eq_mul] at hγsum
    linarith [mul_le_mul_of_nonneg_left hϖ2 hr.le]
  · have h1 := height_pairTuple_add_le H ℓ hℓ hE f hj (fun i k => C k (s i))
      (fun i => hg.ne_zero i) γ lam hlam0 ϖ hlam
    have h2 : ℓ.height (fun m => ∑ k, E m k • f k) = n * ℓ.height a := by
      rw [← height_monVal ℓ (Function.ne_iff.2 ⟨i, hi⟩) n]
      exact congrArg ℓ.height (funext fun m => (hmon m).symm)
    have h3 : (j : ℝ) * ε ≤ secRank K a n * ε := by gcongr
    linarith

end P0102.Reembed
