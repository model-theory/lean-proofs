module

public import Formalized.P0160.MainEstimate.StageChoice

/-!
# The choice of the number of copies

Let `M` be a matrix over the function field of a curve over `T` that satisfies the conditions
`P0160.System.GoodMatrix`. We choose the data for a block of copies of `M` such that the mean volume
of the matrix `Z * A`, divided by the number of its columns, together with the mean of the
comparison function, is at most `n` times the sum of the mean of the logarithm of the largest minor
of `M`, divided by `r`, of a multiple of `log r` and of a given error, where `n` is the number of
the copies (`P0160.System.exists_stage`).

Together with `P0160.System.Block.exists_small` this gives small vectors for `M`
(`P0160.System.GoodMatrix.hasSmall`).
-/

@[expose] public section

open P0102 MeasureTheory Matrix Polynomial Filter Topology

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T : Subfield S.L} {Γ : CurvePoint S a b T}
  {R : S.H.Repr} {P : Finset ℚ} {m r : ℕ} {M : GoodMatrix Γ R P m r}

variable [Countable S.L]

/-- **The number of the nodes** that is needed is at most a power of the number of the copies. -/
theorem Setup.exists_node_bound (U : Setup M) (hr : 0 < r) : ∃ c₃ : ℝ, 0 ≤ c₃ ∧
    ∀ (n : ℕ) (σ : Fin n → ℚ ↪o ℚ), mean R ({v | 0 < posLog U.θ v}.indicator fun v =>
      Fintype.card (Exponents U.K₀ n) * gammaFn (fun j (p : Fin U.K₀ × Fin m × Fin r) =>
        S.shift (σ j) (U.φ p.1 p.2.1 p.2.2)) (r ^ n * (U.K₀ + 1) ^ n) v +
          Fintype.card (Exponents U.K₀ n) * (n * ((U.C + 1) * posLog U.θ v)) +
            archLog (Fintype.card (Exponents U.K₀ n)).factorial v) ≤
              c₃ * ((n : ℝ) + 1) ^ (2 * U.K₀ + 1) := by
  have hρ := S.H.rho_nonneg
  let φ : Fin U.K₀ × Fin m × Fin r → S.L := fun p => U.φ p.1 p.2.1 p.2.2
  have hφ : IsHeightFn R (posLog φ) := isHeightFn_posLog _
  have hg : IsHeightFn R (posLog U.θ) := isHeightFn_posLog _
  have hφ0 : 0 ≤ mean R (posLog φ) := mean_nonneg (.of_forall fun w => posLog_nonneg _ _)
  have hg0 : 0 ≤ mean R (posLog U.θ) := mean_nonneg (.of_forall fun w => posLog_nonneg _ _)
  have hlogr : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have hlogK : 0 ≤ Real.log (U.K₀ + 1 : ℕ) := Real.log_natCast_nonneg _
  refine ⟨S.H.rho * (Real.log r + Real.log (U.K₀ + 1 : ℕ)) + mean R (posLog φ) +
    (U.C + 1) * mean R (posLog U.θ) + S.H.rho, by positivity, fun n σ => ?_⟩
  set d := Fintype.card (Exponents U.K₀ n) with hd
  set A := r ^ n * (U.K₀ + 1) ^ n with hA
  have hA0 : 0 < A := by positivity
  let ψ (j : Fin n) (p : Fin U.K₀ × Fin m × Fin r) : S.L := S.shift (σ j) (φ p)
  have hψ (j) : mean R (posLog (ψ j)) = mean R (posLog φ) := by
    rw [← mean_comp hφ (preserves_shift (σ j))]
    exact mean_congr (.of_forall fun w => (posLog_comp φ (S.shift (σ j)) _).symm)
  have hΓ : IsHeightFn R (gammaFn ψ A) :=
    (isHeightFn_archLog A).add (IsHeightFn.sum _ fun j _ => isHeightFn_posLog _)
  have hM : IsHeightFn R fun v : S.L → ℝ => n * ((U.C + 1) * posLog U.θ v) :=
    (hg.const_mul _).const_mul _
  have hf := ((hΓ.const_mul d).add (hM.const_mul d)).add (isHeightFn_archLog (R := R) d.factorial)
  have h1 : mean R ({v | 0 < posLog U.θ v}.indicator fun v => d * gammaFn ψ A v +
      d * (n * ((U.C + 1) * posLog U.θ v)) + archLog d.factorial v) ≤
        mean R fun v => d * gammaFn ψ A v + d * (n * ((U.C + 1) * posLog U.θ v)) +
          archLog d.factorial v := by
    refine mean_mono (hf.indicator' (IsHeightSet.pos hg)) hf (.of_forall fun w => ?_)
    refine Set.indicator_apply_le' (fun _ => le_rfl) fun _ => ?_
    have h2 : 0 ≤ gammaFn ψ A (R.abv w) := add_nonneg (archLog_nonneg R w _)
      (Finset.sum_nonneg fun j _ => posLog_nonneg _ _)
    have h3 := posLog_nonneg (R.abv w) U.θ
    have h4 := archLog_nonneg R w d.factorial
    positivity
  have h2 : mean R (gammaFn ψ A) = mean R (archLog A) + n * mean R (posLog φ) := by
    refine (mean_add (isHeightFn_archLog A)
      (IsHeightFn.sum _ fun j _ => isHeightFn_posLog _)).trans ?_
    rw [mean_sum _ fun j _ => isHeightFn_posLog _, Finset.sum_congr rfl fun j _ => hψ j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : mean R (archLog A) ≤ S.H.rho * (n * (Real.log r + Real.log (U.K₀ + 1 : ℕ))) := by
    refine (integral_archLog_le R hA0).trans_eq ?_
    rw [hA, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    ring
  have hdn : (d : ℝ) ≤ ((n : ℝ) + 1) ^ U.K₀ := by exact_mod_cast card_exponents_le U.K₀ n
  have h4 : mean R (archLog d.factorial) ≤ S.H.rho * (d * d) := by
    refine (integral_archLog_le R d.factorial_pos).trans (mul_le_mul_of_nonneg_left ?_ hρ)
    have h5 : Real.log d.factorial ≤ d * Real.log d := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by exact_mod_cast d.factorial_pos) ?_
      exact_mod_cast d.factorial_le_pow
    exact h5.trans (mul_le_mul_of_nonneg_left (Real.log_le_self d.cast_nonneg) d.cast_nonneg)
  refine h1.trans ?_
  rw [mean_add ((hΓ.const_mul d).add (hM.const_mul d)) (isHeightFn_archLog _),
    mean_add (hΓ.const_mul d) (hM.const_mul d), mean_const_mul, mean_const_mul, mean_const_mul,
    mean_const_mul, h2]
  set X := ((n : ℝ) + 1) ^ U.K₀ with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hX2 : ((n : ℝ) + 1) ^ (2 * U.K₀ + 1) = X * X * (n + 1) := by
    rw [hX, pow_succ, two_mul, pow_add]
  rw [hX2]
  have hn : (n : ℝ) ≤ n + 1 := by linarith
  have h5 : (d : ℝ) * n ≤ X * X * (n + 1) := by
    refine (mul_le_mul hdn hn (Nat.cast_nonneg _) (by positivity)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact le_mul_of_one_le_left (by positivity) hX1
  have h6 : (d : ℝ) * d ≤ X * X * (n + 1) := by
    refine (mul_le_mul hdn hdn (Nat.cast_nonneg _) (by positivity)).trans ?_
    exact le_mul_of_one_le_right (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  set y := S.H.rho * (Real.log r + Real.log (U.K₀ + 1 : ℕ)) + mean R (posLog φ) +
    (U.C + 1) * mean R (posLog U.θ) with hy
  have hy0 : 0 ≤ y := by positivity
  have h7 : (d : ℝ) * (mean R (archLog A) + n * mean R (posLog φ)) +
      d * (n * ((U.C + 1) * mean R (posLog U.θ))) ≤ y * (d * n) := by
    have h8 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) d)
    rw [hy]
    linarith
  have h8 := mul_le_mul_of_nonneg_left h5 hy0
  have h9 := mul_le_mul_of_nonneg_left h6 hρ
  linarith

omit [Countable S.L] in
/-- A sufficiently large number of copies. -/
theorem exists_number {δ c c₄ η K I ρ : ℝ} (q p : ℕ) (hδ : 0 < δ) (hη : 0 < η) : ∃ n : ℕ, 0 < n ∧
    c * (((n : ℝ) + 1) ^ q * Real.exp (-(δ * n))) ≤ 1 / 2 ∧
      (I + c) * (c * (((n : ℝ) + 1) ^ q * Real.exp (-(δ * n)))) ≤ η / 2 ∧ K ≤ η * n ∧
        ρ * (Real.log ((n : ℝ) + 1) / n) ≤ η ∧
          c₄ * (((n : ℝ) + 1) ^ p * Real.exp (-(δ * n))) ≤ 1 := by
  have h1 := (tendsto_pow_mul_exp q hδ).const_mul c
  have h2 := h1.const_mul (I + c)
  have h3 : Tendsto (fun n : ℕ => η * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hη
  have h4 := tendsto_log_div.const_mul ρ
  have h5 := (tendsto_pow_mul_exp p hδ).const_mul c₄
  simp only [mul_zero] at h1 h2 h4 h5
  exact ((eventually_gt_atTop 0).and ((h1.eventually (ge_mem_nhds (by norm_num))).and
    ((h2.eventually (ge_mem_nhds (by positivity))).and ((h3.eventually (eventually_ge_atTop K)).and
      ((h4.eventually (ge_mem_nhds hη)).and (h5.eventually (ge_mem_nhds one_pos))))))).exists

/-- **The choice of the number of copies.** See the explanation at the head of the file. -/
theorem exists_stage (hS : S.IsClosed) (hsb : S.HasSmallBases) (hT : IsBase S a b T)
    (h0 : a < 0 ∧ 0 < b) (hr : 0 < r) (hP : ∀ p ∈ P, 0 < p ∧ p < b) (M : GoodMatrix Γ R P m r)
    {ζ : PowerSeries S.L} (hζ : LinearIndependent S.L fun ν : ℕ × Fin Γ.G.natDegree =>
      (PowerSeries.C Γ.t + PowerSeries.X : PowerSeries S.L) ^ ν.1 * ζ ^ (ν.2 : ℕ)) {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) {η : ℝ} (hη : 0 < η) : ∃ (U : Setup M) (B : Stage U ζ),
      (∫ w, Real.log (wminor (R.abv w) (B.Z * B.A) B.ω) ∂R.ν) / Fintype.card (B.KD × Fin B.k) +
        C₀ * Real.log (Fintype.card (B.KD × Fin B.k)) + 1 + ∫ w, B.c (R.abv w) ∂R.ν ≤
          B.n * ((1 / r : ℝ) * mean R (lgMinor M.val) +
            (C₀ + 15 * S.H.rho) * Real.log r + η) := by
  classical
  have hρ := S.H.rho_nonneg
  have hη₁ : 0 < η / 7 := by positivity
  set η₁ := η / 7 with hη₁def
  obtain ⟨U, hU1, hU2⟩ := exists_setup hT.le M hη₁
  have hN₀ : (1 : ℝ) ≤ U.N₀ := by exact_mod_cast U.N₀_pos
  have hlogr : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  -- the degree
  have hdeg (D : ℕ) : ∃ D' : ℕ, ∀ s i (k : Fin D × Fin Γ.G.natDegree) l,
      ((M.Y s i * mono (↑k.1, ↑k.2) %ₘ Γ.G).coeff l).natDegree < D' := by
    obtain ⟨D', h⟩ := exists_degree_bound Γ.G
      fun p : Fin m × Fin r × (Fin D × Fin Γ.G.natDegree) => M.Y p.1 p.2.1 *
        mono (↑p.2.2.1, ↑p.2.2.2)
    exact ⟨D', fun s i k l => h (s, i, k) l⟩
  choose D' hD' using hdeg
  obtain ⟨D, hD0, hD⟩ := M.exists_degree hT h0 hP D' hη₁
  obtain ⟨s₀, hs₀⟩ := exists_coeff_bound (f := fun k : Fin D × Fin Γ.G.natDegree =>
    (PowerSeries.C Γ.t + PowerSeries.X : PowerSeries S.L) ^ (k.1 : ℕ) * ζ ^ (k.2 : ℕ))
      (hζ.comp (fun k : Fin D × Fin Γ.G.natDegree => ((k.1 : ℕ), k.2)) fun k k' h =>
        Prod.ext (Fin.ext (congrArg Prod.fst h)) (congrArg (fun p => p.2) h))
  -- the conditions and the nodes
  obtain ⟨c, q, hc, hker⟩ := exists_kernel_conditions hsb R h0 hr U.μ'_mem
    (ε := (1 / U.N₀ : ℝ)) (by positivity) ((div_le_one (by positivity)).2 hN₀)
  obtain ⟨c₃, hc₃, hnode⟩ := U.exists_node_bound hr
  -- the constants
  have hI := M.integral_lgMinor_nonneg hr
  set I := ∫ w in activePlaces R a b T P, lgMinor M.val (R.abv w) ∂R.ν with hIdef
  have hG : 0 ≤ mean R U.g := mean_nonneg (.of_forall fun w => posLog_nonneg _ _)
  let ψ₀ : ℝ := mean R fun v => posLog (fun p : Fin (s₀ + 1) × (Fin D × Fin Γ.G.natDegree) =>
    expCoeff (PowerSeries.C Γ.t + PowerSeries.X) ζ p.1 p.2) v +
      archLog (D * Γ.G.natDegree) v
  set J : ℝ := D * Γ.G.natDegree with hJdef
  have hJ : (1 : ℝ) ≤ J := by
    rw [hJdef]
    exact_mod_cast Nat.mul_pos hD0 Γ.natDegree_pos
  have hlogJ : 0 ≤ Real.log J := Real.log_nonneg hJ
  let δ : ℝ := (1 / U.N₀ : ℝ) ^ 2 / 4
  have hδ : 0 < δ := by
    have : (0 : ℝ) < U.N₀ := by positivity
    positivity
  let qn (n : ℕ) : ℝ := c * (((n : ℝ) + 1) ^ q * Real.exp (-(δ * n)))
  have hqn (n) : 0 ≤ qn n := by positivity
  let c₄ : ℝ := 2 * (c₃ + 1) * ((U.C + 1) * mean R U.g + 1)
  have hc₄ : 0 ≤ c₄ := by positivity
  let K : ℝ := 3 * (S.H.rho * Real.log J) + C₀ * Real.log J + ψ₀ + 6
  -- the number of the copies
  obtain ⟨n, hn0, hn1, hn2, hn3, hn4, hn5⟩ := exists_number (c := c) (c₄ := c₄) (K := K) (I := I)
    (ρ := S.H.rho * U.K₀) q (2 * U.K₀ + 2) hδ hη₁
  have hn : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  -- the copies and the basis of the space of the vectors that satisfy the conditions
  obtain ⟨σ, hσ⟩ := exists_copies h0.2 hP n
  obtain ⟨k, f, hf1, hf2, hk1, hk2, hf3, hf4⟩ := hker n σ hσ
  have hsize : kernelSize c q r (1 / U.N₀ : ℝ) n = qn n * (r : ℝ) ^ n := by
    have h1 : -((1 / U.N₀ : ℝ) ^ 2 * n / 4) = -(δ * n) := by
      change _ = -((1 / U.N₀ : ℝ) ^ 2 / 4 * n)
      ring
    rw [kernelSize, h1]
    change _ = c * _ * _
    ring
  have hrn : (0 : ℝ) < (r : ℝ) ^ n := by positivity
  have hk3 : (r : ℝ) ^ n ≤ 2 * k := by
    rw [hsize] at hk2
    have h1 := mul_le_mul_of_nonneg_right hn1 hrn.le
    linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hk0' : 0 < k := by exact_mod_cast hk0
  have hk4 : (r : ℝ) ^ n ≤ (1 + 2 * qn n) * k := by
    rw [hsize] at hk2
    have h1 := mul_le_mul_of_nonneg_left hk3 (hqn n)
    linarith
  -- the nodes
  have hQ : ∀ p ∈ copiesOf P σ, 0 < p := fun p hp => by
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hj
    have h1 := (σ j).strictMono (hP q hq).1
    rwa [hσ.fix j 0 (.inl le_rfl)] at h1
  have hcopy (j) {p : ℚ} (hp : p ∈ P) : σ j p ∈ copiesOf P σ :=
    Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_map_of_mem _ hp⟩
  have hφ (j k s i) : S.shift (σ j) (U.φ k s i) ∈ S.sector a b (copiesOf P σ) := by
    obtain ⟨F, hF, hl⟩ := U.φ_mem k s i
    refine shift_mem_sector_of hl fun z hz => ?_
    rcases Finset.mem_union.1 hz with hz | hz
    · exact .inl (hcopy j hz)
    · rw [hσ.fix j z ((hF z hz).imp (fun h => (h.trans h0.1).le) le_of_lt)]
      exact .inr (hF z hz)
  have hmem (j) {z} (hz : z ∈ S.sector a b {0} ⊔ S.sector a b P) : S.shift (σ j) z ∈
      S.sector a b (insert 0 (copiesOf P σ)) := by
    have hle : S.sector a b {0} ⊔ S.sector a b (copiesOf P σ) ≤
        S.sector a b (insert 0 (copiesOf P σ)) :=
      sup_le (sector_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))
        (sector_mono (Finset.subset_insert _ _))
    exact hle (shift_mem_sup h0.1 le_rfl (hσ.fix j) (fun p hp => hcopy j hp) hz)
  set X : ℝ := c₃ * ((n : ℝ) + 1) ^ (2 * U.K₀ + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  obtain ⟨kn, hkn, ρ, hρ1, hρ2, hρ3, hρD, hρ4, hgain⟩ := exists_nodes R h0 hQ U.N₀_pos
    (C := U.C) (A := r ^ n * (U.K₀ + 1) ^ n) (Y := S.copyMatrix M.val σ) (x := U.x) (θ := U.θ)
    (ψ := fun j (p : Fin U.K₀ × Fin m × Fin r) => S.shift (σ j) (U.φ p.1 p.2.1 p.2.2))
    (D := fun j => S.shift (σ j) U.D₀) (fun j => hmem j U.D₀_mem)
    (fun j => (_root_.map_ne_zero _).2 U.D₀_ne) (fun j s i => hmem j (M.val_mem hT.le s i))
    U.x_mem U.θ_mem (fun j p => hφ j _ _ _) (Nat.succ_pos ⌈X⌉₊)
  obtain ⟨D'', hD''⟩ := exists_degree_bound Γ.G
    fun p : (Fin n → Fin m) × (Fin n → Fin r) × (Fin D × Fin Γ.G.natDegree) =>
      prodMatrix (copyPoly M.Y σ) p.1 p.2.1 * mono (↑p.2.2.1, ↑p.2.2.2)
  let B₀ : Stage U ζ := {
    D := D
    D_pos := hD0
    s₀ := s₀
    full := hs₀
    n := n
    n_pos := hn0
    σ := σ
    copies := hσ
    k := k
    k_pos := hk0'
    f := f
    f_mem := hf1
    f_det := hf2
    f_cond := hf3
    le_card := hk3
    kn := kn
    ρ := ρ
    ρ_φ := fun l j k s i => hρ1 l j (k, s, i)
    ρ_θ := hρ2
    ρ_x := hρ3
    ρ_D₀ := hρD
    ρ_val := hρ4
    D'' := D''
    degree_lt := fun s i k j => hD'' (s, i, k) j
    cT := 0
    θT := fun i => i.elim0
    θT_mem := fun i => i.elim0
    CT := 0 }
  obtain ⟨cT, θT, hθT, CT, herrT⟩ := B₀.exists_tuple hT h0 hP
  let B : Stage U ζ := { B₀ with cT := cT, θT := θT, θT_mem := hθT, CT := CT }
  refine ⟨U, B, ?_⟩
  -- the single errors
  have h1 := B.cost_le hS hT h0 hr hP (D' := D' D) (hD' D)
  have h2 : mean R (B.err₃ (D' D)) ≤ 2 * qn n * I + (1 + 2 * qn n) * η₁ :=
    B.mean_err₃_le hr hη₁.le hD (mul_nonneg zero_le_two (hqn n)) hk4
  have h3 : mean R B.psi = ψ₀ := rfl
  have h4 : mean R ({v | 0 < U.g v}.indicator B.gain) ≤ 1 := by
    refine hgain.trans ?_
    rw [div_le_one (by positivity)]
    refine (hnode n σ).trans ((Nat.le_ceil X).trans ?_)
    exact_mod_cast Nat.le_succ _
  have h5 : S.H.rho * Real.log (Fintype.card (Exponents U.K₀ n)) ≤ η₁ * n := by
    have h6 : Real.log (Fintype.card (Exponents U.K₀ n)) ≤ U.K₀ * Real.log ((n : ℝ) + 1) := by
      rcases Nat.eq_zero_or_pos (Fintype.card (Exponents U.K₀ n)) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
      · rw [← Real.log_pow]
        refine Real.log_le_log (by exact_mod_cast h) ?_
        exact_mod_cast card_exponents_le U.K₀ n
    refine (mul_le_mul_of_nonneg_left h6 hρ).trans ?_
    have h7 := mul_le_mul_of_nonneg_right hn4 hn.le
    refine (le_of_eq ?_).trans h7
    field_simp
  have h6 : (1 / k : ℝ) * ∑ l, S.H.height (fun i => f i l) ≤
      2 * qn n * (n * c) + 4 * (S.H.rho * (n * Real.log r)) + 1 := by
    rw [hsize] at hf4
    have hk5 : (1 / k : ℝ) * (r : ℝ) ^ n ≤ 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hk0]
      exact hk3
    have hk6 : (1 / k : ℝ) ≤ 1 := (div_le_one hk0).2 (by exact_mod_cast hk0')
    refine (mul_le_mul_of_nonneg_left hf4 (by positivity)).trans ?_
    have h7 := mul_le_mul_of_nonneg_right hk5 (by positivity : 0 ≤ qn n * (n * c))
    have h8 := mul_le_mul_of_nonneg_right hk5
      (by positivity : 0 ≤ 2 * (S.H.rho * (n * Real.log r)))
    linarith
  have h7 : 2 * ((1 / U.N₀ : ℝ) * n * ((2 * U.C + 1) * mean R U.g)) ≤ η₁ * n := by
    have h8 : (1 / U.N₀ : ℝ) * (2 * (2 * U.C + 1) * mean R U.g) ≤ η₁ := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), mul_comm η₁]
      exact hU2
    have h9 := mul_le_mul_of_nonneg_right h8 hn.le
    linarith
  have h8 : 2 * (B.rate * (n * ((U.C + 1) * mean R U.g) + mean R B.errT')) ≤ 1 := by
    have h9 : B.rate ≤ (c₃ + 1) * ((n : ℝ) + 1) ^ (2 * U.K₀ + 1) * Real.exp (-(δ * n)) := by
      have h10 : -((1 / U.N₀ : ℝ) ^ 2 * n / 4) = -(δ * n) := by
        change _ = -((1 / U.N₀ : ℝ) ^ 2 / 4 * n)
        ring
      have h11 : (kn : ℝ) ≤ (c₃ + 1) * ((n : ℝ) + 1) ^ (2 * U.K₀ + 1) := by
        have h12 : (kn : ℝ) ≤ ⌈X⌉₊ := by exact_mod_cast Nat.lt_succ_iff.1 hkn
        have h13 := (Nat.ceil_lt_add_one hX0).le
        have h14 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (2 * U.K₀ + 1) := one_le_pow₀ (by linarith)
        linarith
      change (kn : ℝ) * Real.exp (-((1 / U.N₀ : ℝ) ^ 2 * n / 4)) ≤ _
      rw [h10]
      exact mul_le_mul_of_nonneg_right h11 (Real.exp_pos _).le
    have h10 : n * ((U.C + 1) * mean R U.g) + mean R B.errT' ≤
        ((n : ℝ) + 1) * ((U.C + 1) * mean R U.g + 1) := by
      have h11 : mean R B.errT' ≤ 1 := herrT
      have h12 : 0 ≤ (U.C + 1) * mean R U.g := by positivity
      linarith
    have h11 : 0 ≤ mean R B.errT' := mean_nonneg (.of_forall fun w =>
      Set.indicator_apply_nonneg fun _ => B.errT_nonneg _)
    refine le_trans ?_ hn5
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h9 h10 (by positivity) (by positivity))
      zero_le_two).trans_eq ?_
    change _ = 2 * (c₃ + 1) * ((U.C + 1) * mean R U.g + 1) * _
    ring
  have h9 : C₀ * Real.log (Fintype.card (B.KD × Fin B.k)) ≤
      C₀ * (Real.log J + n * Real.log r) := by
    refine mul_le_mul_of_nonneg_left ?_ hC₀
    have h10 : (Fintype.card (B.KD × Fin B.k) : ℝ) = J * k := by
      change (Fintype.card ((Fin D × Fin Γ.G.natDegree) × Fin k) : ℝ) = J * k
      simp [J]
    rw [h10, Real.log_mul (by positivity) hk0.ne', ← Real.log_pow]
    refine add_le_add le_rfl (Real.log_le_log hk0 ?_)
    exact_mod_cast hk1
  have h10 : mean R B.errT' ≤ 1 := herrT
  have h11 : n * mean R U.err ≤ n * η₁ := mul_le_mul_of_nonneg_left hU1 hn.le
  have h12 := mul_le_mul_of_nonneg_left h2 hn.le
  have h13 := mul_le_mul_of_nonneg_left hn2 hn.le
  have h14 := mul_le_mul_of_nonneg_left hn1 (mul_nonneg hn.le hη₁.le)
  change (∫ w, Real.log (wminor (R.abv w) (B.Z * B.A) B.ω) ∂R.ν) /
    Fintype.card (B.KD × Fin B.k) + ∫ w, B.c (R.abv w) ∂R.ν ≤
        n * ((1 / r : ℝ) * mean R (lgMinor M.val) + (mean R U.err + mean R (B.err₃ (D' D)))) +
          3 * (S.H.rho * (Real.log J + n * Real.log r)) + 8 * (S.H.rho * (n * Real.log r)) +
            (1 / k : ℝ) * ∑ l, S.H.height (fun i => f i l) +
              2 * ((1 / U.N₀ : ℝ) * n * ((2 * U.C + 1) * mean R U.g) + mean R B.errT') +
                2 * (B.rate * (n * ((U.C + 1) * mean R U.g) + mean R B.errT')) + mean R B.psi +
                  mean R ({v | 0 < U.g v}.indicator B.gain) +
                    S.H.rho * Real.log (Fintype.card (Exponents U.K₀ n)) at h1
  change _ ≤ n * ((1 / r : ℝ) * mean R (lgMinor M.val) + (C₀ + 15 * S.H.rho) * Real.log r + η)
  have h15 : η = 7 * η₁ := by rw [hη₁def]; ring
  rw [h15]
  rw [h3] at h1
  have h16 : 3 * (S.H.rho * Real.log J) + C₀ * Real.log J + ψ₀ + 6 ≤ η₁ * n := hn3
  linarith

/-- **Small vectors over the function field of a curve**, for matrices that satisfy the conditions
`P0160.System.GoodMatrix`. Let small vectors exist over the field `T`, with the constant `C₀`. Then
they exist for `M`, with the constant `C₀ + 15 * ρ`. -/
theorem GoodMatrix.hasSmall (hS : S.IsClosed) (hsb : S.HasSmallBases) (hT : IsBase S a b T)
    (h0 : a < 0 ∧ 0 < b) (hr : 0 < r) (hP : ∀ p ∈ P, 0 < p ∧ p < b) (M : GoodMatrix Γ R P m r)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hC : SmallVectors R a b T C₀) {E : Subfield S.L} (hTE : T ≤ E)
    (hEA : E ≤ S.sector a b {0}) (htE : Γ.t ∈ E) (hzE : Γ.z ∈ E) :
    HasSmall R a b E P (C₀ + 15 * S.H.rho) M.val fun _ _ => 0 := by
  intro η hη
  have := hT.closed
  obtain ⟨Q, hQ, hQ1⟩ := Γ.exists_equation
  have hroot : aevalAeval Γ.t Γ.z Q = 0 := by
    rw [← aevalAeval_map_subtype, hQ]
    exact Γ.root
  have hsimple : aevalAeval Γ.t Γ.z (derivative Q) ≠ 0 := by
    rw [← aevalAeval_map_subtype, ← Polynomial.derivative_map, hQ]
    exact Γ.simple
  obtain ⟨ζ, hζ1, hζ2, hζ3, hζ4⟩ :=
    exists_expansion hTE htE hzE hQ1 hroot hsimple Γ.linearIndependent
  replace hζ3 : aevalAeval (PowerSeries.C Γ.t + PowerSeries.X) ζ Γ.G = 0 := by
    rw [aevalAeval_eq_eval₂_of_commRing] at hζ3
    rw [← hQ, aevalAeval_eq_eval₂_of_commRing, Polynomial.eval₂_map, ← hζ3]
    congr 1
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · change Polynomial.aeval _ (Polynomial.map T.subtype (Polynomial.C c)) =
        Polynomial.aeval _ (Polynomial.C c)
      rw [Polynomial.map_C, Polynomial.aeval_C, Polynomial.aeval_C, PowerSeries.algebraMap_apply,
        PowerSeries.algebraMap_apply]
      rfl
    · change Polynomial.aeval _ (Polynomial.map T.subtype Polynomial.X) =
        Polynomial.aeval _ Polynomial.X
      rw [Polynomial.map_X, Polynomial.aeval_X, Polynomial.aeval_X]
  obtain ⟨U, B, hB⟩ := exists_stage hS hsb hT h0 hr hP M hζ4 hC₀ hη
  obtain ⟨n', σ, x, h1, h2, h3, h4, h5⟩ := (B.toBlock hS h0 hT.le hr hP
    fun k => hEA (hζ2 k)).exists_small hT h0 hP hC hζ1 hζ3 hTE hEA htE hζ2 one_pos
  refine ⟨n' * B.n, σ, x, Nat.mul_pos h1 B.n_pos, h2, h3, h4, h5.trans ?_⟩
  have h6 : mean R (lgMinor M.val) = ∫ w, Real.log (wminor (R.abv w) M.val fun _ _ => 0) ∂R.ν :=
    mean_congr (g := fun v => Real.log (wminor v M.val fun _ _ => 0)) (.of_forall fun w => by
      rw [wminor_zero, lgMinor])
  have h7 : mean R (lgMinor M.val) / r = (1 / r : ℝ) * mean R (lgMinor M.val) := by ring
  rw [Nat.cast_mul, mul_assoc, Fintype.card_fin, ← h6, h7]
  exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)

end P0160.System
