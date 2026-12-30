module

public import Formalized.P0102.PropertyU.Tuples
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# The Hilbert function and the degree of a tuple

Let `F` be an extension of `K` of finite transcendence degree `d`, and `a` a tuple of elements of
`F`. The Hilbert function `r_a(n) = dim W_n(a)` grows at most like `n ^ d`, and exactly like
`n ^ d` if the quotients of the entries of `a` generate `F`.

* `P0102.exists_secRank_le`: `r_a(n) ≤ C (n + 1) ^ d`. Proof: by Noether normalization the algebra
  `K[a_i]` is a finitely generated module, with generators `b_1, …, b_r`, over a polynomial ring
  `K[z_1, …, z_t]`, and `t ≤ d`. There is a number `c` such that `1` and all products `a_i b_k` are
  combinations of the `b_k` with coefficients of degree at most `c` in every `z_j`. So a product of
  `n` entries of `a` is a combination of the `b_k` with coefficients of degree at most `c (n + 1)`
  in every `z_j`. These combinations form a space of dimension at most `r (c (n + 1) + 1) ^ t`
  (`P0102.exists_finrank_span_prod_le`).
* `P0102.Deg_nonneg`, `P0102.Deg_pos`: the degree is not negative, and positive for an embedding
  tuple. Proof: `d` of the quotients `a_i / a_{i₀}` are algebraically independent. Their monomials
  with all exponents at most `n / d` are linearly independent, and they give sections of degree
  `n`. So `r_a(n) ≥ (n / d) ^ d` (`P0102.pow_le_secRank`).
* `P0102.Deg_tpow`: `Deg (a ^ ⊗m) = m ^ d Deg a`. Proof: the Hilbert function of `a ^ ⊗m` is
  `n ↦ r_a(m n)`. For a nondecreasing sequence `u` the upper limit of `u(n) / n ^ D` can be computed
  on the multiples of `m` (`P0102.limsup_comp_mul_div_pow`).
* `P0102.Deg_le_of_below`: the degree is monotone for the order of metrics.
* `P0102.Deg_tmul_const`: a constant factor does not change the degree.
* `P0102.frequently_le_secRank`, `P0102.eventually_secRank_le`: the degree as an upper limit.
-/

@[expose] public noncomputable section

open Filter

namespace P0102

/-! ### The growth of a finitely generated algebra -/

section Growth

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {σ τ : Type*} [Fintype σ]

variable (K) in
/-- The span of the products of a monomial in the `z i`, with all exponents at most `m`, and an
entry of `b`. -/
def monSpan (z : σ → A) (b : τ → A) (m : ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ (β : σ → ℕ) (k : τ), (∀ i, β i ≤ m) ∧ x = (∏ i, z i ^ β i) * b k}

variable {z : σ → A} {b : τ → A}

theorem monSpan_mono : Monotone (monSpan K z b) := fun m m' h => Submodule.span_mono <| by
  rintro x ⟨β, k, hβ, rfl⟩
  exact ⟨β, k, fun i => (hβ i).trans h, rfl⟩

theorem monSpan_eq_span_range (m : ℕ) : monSpan K z b m = Submodule.span K
    (Set.range fun p : (σ → Fin (m + 1)) × τ => (∏ i, z i ^ (p.1 i : ℕ)) * b p.2) := by
  refine congrArg (Submodule.span K) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨β, k, hβ, rfl⟩
    exact ⟨(fun i => ⟨β i, Nat.lt_succ_of_le (hβ i)⟩, k), rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨fun i => p.1 i, p.2, fun i => Nat.le_of_lt_succ (p.1 i).2, rfl⟩

instance finite_monSpan [Finite τ] (m : ℕ) : Module.Finite K (monSpan K z b m) := by
  rw [monSpan_eq_span_range]
  exact FiniteDimensional.span_of_finite K (Set.finite_range _)

/-- The dimension of `monSpan` is at most the number of its generators. -/
theorem finrank_monSpan_le [Fintype τ] (m : ℕ) :
    Module.finrank K (monSpan K z b m) ≤ (m + 1) ^ Fintype.card σ * Fintype.card τ := by
  classical
  rw [monSpan_eq_span_range]
  refine (finrank_range_le_card _).trans ?_
  simp

theorem prod_pow_mul_mem_monSpan {β : σ → ℕ} {m c : ℕ} (hβ : ∀ i, β i ≤ m) {u : A}
    (hu : u ∈ monSpan K z b c) : (∏ i, z i ^ β i) * u ∈ monSpan K z b (m + c) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, k, hγ, rfl⟩ := hx
    refine Submodule.subset_span ⟨β + γ, k, fun i => Nat.add_le_add (hβ i) (hγ i), ?_⟩
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_assoc]
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

/-- If the products of `x` with the entries of `b` have exponents at most `c`, then the
multiplication by `x` raises the bound for the exponents by at most `c`. -/
theorem mul_mem_monSpan {x : A} {c : ℕ} (hx : ∀ k, x * b k ∈ monSpan K z b c) {m : ℕ} {u : A}
    (hu : u ∈ monSpan K z b m) : x * u ∈ monSpan K z b (m + c) := by
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨β, k, hβ, rfl⟩ := hy
    rw [mul_left_comm]
    exact prod_pow_mul_mem_monSpan hβ (hx k)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem prod_mem_monSpan {ι : Type*} {y : ι → A} {c : ℕ} (h1 : (1 : A) ∈ monSpan K z b c)
    (hy : ∀ i k, y i * b k ∈ monSpan K z b c) (n : ℕ) (f : Fin n → ι) :
    ∏ j, y (f j) ∈ monSpan K z b ((n + 1) * c) := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [Fin.prod_univ_succ, Nat.succ_mul (n + 1) c]
    exact mul_mem_monSpan (hy (f 0)) (ih fun j => f j.succ)

theorem aeval_mul_mem_monSpan (p : MvPolynomial σ K) (k : τ) :
    MvPolynomial.aeval z p * b k ∈ monSpan K z b p.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
  refine Submodule.sum_mem _ fun β hβ => ?_
  rw [mul_assoc, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, k, fun i =>
    (MvPolynomial.monomial_le_degreeOf i hβ).trans (MvPolynomial.degreeOf_le_totalDegree p i), rfl⟩)

/-- In a finitely generated algebra `A ≠ 0` over a field `K` the products of `n` elements of a
finite family span a space of dimension at most `C (n + 1) ^ t`, where `t` is the number of
elements of an algebraically independent family in `A`. -/
theorem exists_finrank_span_prod_le [Nontrivial A] [Algebra.FiniteType K A] {ι : Type*} [Finite ι]
    (y : ι → A) : ∃ (t C : ℕ) (x : Fin t → A), AlgebraicIndependent K x ∧ ∀ n : ℕ,
      Module.finrank K (Submodule.span K (Set.range fun f : Fin n → ι => ∏ j, y (f j))) ≤
        C * (n + 1) ^ t := by
  obtain ⟨t, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg K A
  let : Algebra (MvPolynomial (Fin t) K) A := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin t) K) A := hfin
  obtain ⟨r, b, hb⟩ := Module.Finite.exists_fin (R := MvPolynomial (Fin t) K) (M := A)
  let z : Fin t → A := fun i => g (MvPolynomial.X i)
  have hz : MvPolynomial.aeval z = g := MvPolynomial.algHom_ext fun i => by simp [z]
  -- every element of `A` is in one of the spaces
  have hall : ∀ x : A, ∃ c, x ∈ monSpan K z b c := by
    intro x
    have hx : x ∈ Submodule.span (MvPolynomial (Fin t) K) (Set.range b) := hb ▸ trivial
    obtain ⟨p, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
    refine ⟨∑ k, (p k).totalDegree, Submodule.sum_mem _ fun k hk => ?_⟩
    refine monSpan_mono (Finset.single_le_sum (f := fun k => (p k).totalDegree)
      (fun _ _ => Nat.zero_le _) hk) ?_
    have : p k • b k = MvPolynomial.aeval z (p k) * b k := by rw [hz]; rfl
    rw [this]
    exact aeval_mul_mem_monSpan (p k) k
  -- one bound for `1` and all products `y i * b k`
  have := Fintype.ofFinite ι
  choose c hc using hall
  let c₀ : ℕ := c 1 + ∑ i, ∑ k, c (y i * b k)
  have h1 : (1 : A) ∈ monSpan K z b c₀ := monSpan_mono (Nat.le_add_right _ _) (hc 1)
  have h2 : ∀ i k, y i * b k ∈ monSpan K z b c₀ := fun i k => by
    refine monSpan_mono ?_ (hc (y i * b k))
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact (Finset.single_le_sum (f := fun k => c (y i * b k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun i => ∑ k, c (y i * b k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  refine ⟨t, (c₀ + 1) ^ t * r, z, ?_, fun n => ?_⟩
  · rw [AlgebraicIndependent, hz]
    exact hg
  · have hle : Submodule.span K (Set.range fun f : Fin n → ι => ∏ j, y (f j)) ≤
        monSpan K z b ((n + 1) * c₀) := Submodule.span_le.2 <| by
      rintro _ ⟨f, rfl⟩
      exact prod_mem_monSpan h1 h2 n f
    refine (Submodule.finrank_mono hle).trans ((finrank_monSpan_le _).trans ?_)
    rw [Fintype.card_fin, Fintype.card_fin, mul_right_comm]
    refine Nat.mul_le_mul_right r ?_
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) t

end Growth

/-! ### Upper limits of sequences divided by a power -/

section Limsup

variable {u : ℕ → ℝ} {D : ℕ}

theorem isBoundedUnder_div_pow (h : ∃ C : ℝ, ∀ n : ℕ, u n ≤ C * ((n : ℝ) + 1) ^ D) :
    IsBoundedUnder (· ≤ ·) atTop fun n : ℕ => u n / (n : ℝ) ^ D := by
  obtain ⟨C, hC⟩ := h
  refine isBoundedUnder_of_eventually_le (a := |C| * 2 ^ D) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity), mul_assoc, ← mul_pow]
  refine (hC n).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
  gcongr
  linarith

theorem isCoboundedUnder_div_pow (hu : ∀ n, 0 ≤ u n) :
    IsCoboundedUnder (· ≤ ·) atTop fun n : ℕ => u n / (n : ℝ) ^ D :=
  (isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
    (Eventually.of_forall fun n => div_nonneg (hu n) (by positivity))).isCoboundedUnder_le

theorem limsup_div_pow_nonneg (hu : ∀ n, 0 ≤ u n)
    (hb : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ => u n / (n : ℝ) ^ D) :
    0 ≤ limsup (fun n : ℕ => u n / (n : ℝ) ^ D) atTop :=
  le_limsup_of_frequently_le
    (Frequently.of_forall fun n => div_nonneg (hu n) (by positivity)) hb

theorem comp_mul_div_pow {m : ℕ} (hm : 0 < m) (n : ℕ) :
    u (m * n) / (n : ℝ) ^ D = (m : ℝ) ^ D * (u (m * n) / ((m * n : ℕ) : ℝ) ^ D) := by
  have : (m : ℝ) ^ D ≠ 0 := by positivity
  rw [Nat.cast_mul, mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ this]

theorem isBoundedUnder_comp_mul_div_pow
    (hb : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ => u n / (n : ℝ) ^ D) {m : ℕ} (hm : 0 < m) :
    IsBoundedUnder (· ≤ ·) atTop fun n : ℕ => u (m * n) / (n : ℝ) ^ D := by
  obtain ⟨B, hB⟩ := hb.eventually_le
  refine isBoundedUnder_of_eventually_le (a := (m : ℝ) ^ D * B) ?_
  filter_upwards [(tendsto_id.const_mul_atTop' hm).eventually hB] with n hn
  rw [comp_mul_div_pow hm]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

/-- The upper limit along the multiples of `m` is at most the upper limit. -/
theorem limsup_comp_mul_div_pow_le (hu : ∀ n, 0 ≤ u n)
    (hb : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ => u n / (n : ℝ) ^ D) {m : ℕ} (hm : 0 < m) :
    limsup (fun n : ℕ => u (m * n) / (n : ℝ) ^ D) atTop ≤
      (m : ℝ) ^ D * limsup (fun n : ℕ => u n / (n : ℝ) ^ D) atTop := by
  have hm' : (0 : ℝ) < (m : ℝ) ^ D := by positivity
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  refine limsup_le_of_le (isCoboundedUnder_div_pow fun n => hu (m * n)) ?_
  have h := eventually_lt_of_limsup_lt (lt_add_of_pos_right
    (limsup (fun n : ℕ => u n / (n : ℝ) ^ D) atTop) (div_pos hδ hm')) hb
  filter_upwards [(tendsto_id.const_mul_atTop' hm).eventually h] with n hn
  rw [comp_mul_div_pow hm]
  refine (mul_le_mul_of_nonneg_left hn.le hm'.le).trans (le_of_eq ?_)
  rw [mul_add, mul_div_cancel₀ _ hm'.ne']

/-- For a nondecreasing sequence the upper limit is at most the upper limit along the multiples of
`m`: compare `n` with the next multiple of `m`. -/
theorem mul_limsup_div_pow_le (hu : ∀ n, 0 ≤ u n) (hmono : ∀ n n', 0 < n → n ≤ n' → u n ≤ u n')
    (hb : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ => u n / (n : ℝ) ^ D) {m : ℕ} (hm : 0 < m) :
    (m : ℝ) ^ D * limsup (fun n : ℕ => u n / (n : ℝ) ^ D) atTop ≤
      limsup (fun n : ℕ => u (m * n) / (n : ℝ) ^ D) atTop := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb' := isBoundedUnder_comp_mul_div_pow hb hm
  have h0 := limsup_div_pow_nonneg (fun n => hu (m * n)) hb'
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set L := limsup (fun n : ℕ => u (m * n) / (n : ℝ) ^ D) atTop
  have h1 : ∀ᶠ n : ℕ in atTop, u (m * n) / (n : ℝ) ^ D < L + δ :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hδ) hb'
  have h2 : Tendsto (fun n : ℕ => n / m + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop hm.ne')
  have h3 : ∀ᶠ n : ℕ in atTop, u n / (n : ℝ) ^ D ≤ (L + δ) * (1 / (m : ℝ) + 1 / n) ^ D := by
    filter_upwards [h2.eventually h1, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h4 : u n ≤ u (m * (n / m + 1)) := hmono n _ hn0 (Nat.lt_mul_div_succ n hm).le
    rw [div_lt_iff₀ (by positivity)] at hn
    have h5 : ((n / m + 1 : ℕ) : ℝ) ≤ (1 / (m : ℝ) + 1 / n) * n := by
      rw [add_mul, one_div_mul_cancel hn0'.ne', Nat.cast_add, Nat.cast_one, one_div_mul_eq_div]
      exact add_le_add_left Nat.cast_div_le 1
    rw [div_le_iff₀ (by positivity), mul_assoc, ← mul_pow]
    refine h4.trans (hn.le.trans ?_)
    gcongr
  have h4 : Tendsto (fun n : ℕ => (L + δ) * (1 / (m : ℝ) + 1 / n) ^ D) atTop
      (nhds ((L + δ) * (1 / (m : ℝ) + 0) ^ D)) :=
    ((tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).pow D).const_mul _
  have h5 := (limsup_le_limsup h3 (isCoboundedUnder_div_pow hu) h4.isBoundedUnder_le).trans_eq
    h4.limsup_eq
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
  rw [add_zero, mul_left_comm, ← mul_pow, mul_one_div_cancel hm'.ne', one_pow, mul_one]

/-- For a nondecreasing sequence `u` the upper limit of `u n / n ^ D` can be computed on the
multiples of `m`. -/
theorem limsup_comp_mul_div_pow (hu : ∀ n, 0 ≤ u n)
    (hmono : ∀ n n', 0 < n → n ≤ n' → u n ≤ u n')
    (hb : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ => u n / (n : ℝ) ^ D) {m : ℕ} (hm : 0 < m) :
    limsup (fun n : ℕ => u (m * n) / (n : ℝ) ^ D) atTop =
      (m : ℝ) ^ D * limsup (fun n : ℕ => u n / (n : ℝ) ^ D) atTop :=
  le_antisymm (limsup_comp_mul_div_pow_le hu hb hm) (mul_limsup_div_pow_le hu hmono hb hm)

end Limsup

/-! ### The Hilbert function -/

variable {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] {ι κ : Type*} [Finite ι]
  [Finite κ]

/-- The Hilbert function of a tuple grows at most like `n ^ d`. -/
theorem exists_secRank_le (hF : Algebra.trdeg K F < Cardinal.aleph0) (a : ι → F) :
    ∃ C : ℝ, ∀ n : ℕ, (secRank K a n : ℝ) ≤ C * ((n : ℝ) + 1) ^ dimF K F := by
  let A := Algebra.adjoin K (Set.range a)
  have : Algebra.FiniteType K A := .adjoin_of_finite (Set.finite_range a)
  let y : ι → A := fun i => ⟨a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  obtain ⟨t, C, x, hx, hC⟩ := exists_finrank_span_prod_le (K := K) y
  have ht : t ≤ dimF K F := by
    have h := (hx.map' (f := A.val) Subtype.val_injective).lift_cardinalMk_le_trdeg
    rw [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at h
    exact (Cardinal.toNat_natCast t).symm.le.trans (Cardinal.toNat_le_toNat h hF)
  refine ⟨C, fun n => ?_⟩
  have h1 : W K a n = (Submodule.span K (Set.range fun f : Fin n → ι =>
      ∏ j, y (f j))).map A.val.toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp, W]
    congr 2
    funext f
    simp [tpow, y]
  have h2 : secRank K a n ≤ C * (n + 1) ^ t := by
    have : Module.Finite K (Submodule.span K (Set.range fun f : Fin n → ι => ∏ j, y (f j))) :=
      FiniteDimensional.span_of_finite K (Set.finite_range _)
    rw [secRank, h1]
    exact (Submodule.finrank_map_le _ _).trans (hC n)
  calc (secRank K a n : ℝ) ≤ C * ((n : ℝ) + 1) ^ t := by exact_mod_cast h2
    _ ≤ C * ((n : ℝ) + 1) ^ dimF K F := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_ ht) (Nat.cast_nonneg C)
      linarith [Nat.cast_nonneg (α := ℝ) n]

theorem finite_W (a : ι → F) (n : ℕ) : Module.Finite K (W K a n) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

omit [Finite ι] in
/-- If all entries of `a` are `0`, there are no nonzero sections of positive degree. -/
theorem secRank_eq_zero {a : ι → F} (ha : ∀ i, a i = 0) {n : ℕ} (hn : 0 < n) :
    secRank K a n = 0 := by
  have h : W K a n = ⊥ := by
    rw [W, Submodule.span_eq_bot]
    rintro _ ⟨f, rfl⟩
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) (ha _)
  rw [secRank, h, finrank_bot]

/-- The Hilbert function of every tuple is nondecreasing in the degrees `n ≥ 1`. -/
theorem secRank_le_secRank (a : ι → F) {n n' : ℕ} (hn : 0 < n) (h : n ≤ n') :
    secRank K a n ≤ secRank K a n' := by
  by_cases ha : ∃ i, a i ≠ 0
  · obtain ⟨i, hi⟩ := ha
    exact secRank_mono hi h
  · push Not at ha
    rw [secRank_eq_zero ha hn]
    exact Nat.zero_le _

omit [Finite ι] in
/-- The space of the sections of degree `n` is the `n`-th power of the span of the entries. -/
theorem W_eq_span_pow (a : ι → F) (n : ℕ) : W K a n = Submodule.span K (Set.range a) ^ n := by
  rw [Submodule.span_pow, W]
  congr 1
  ext x
  rw [Set.mem_pow]
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun j => ⟨a (f j), f j, rfl⟩, by rw [List.prod_ofFn]; rfl⟩
  · rintro ⟨f, rfl⟩
    choose g hg using fun j => (f j).2
    exact ⟨g, by rw [List.prod_ofFn]; exact Finset.prod_congr rfl fun j _ => hg j⟩

omit [Finite ι] in
/-- A monomial of degree at most `n` in the quotients `a i / a i₀`, multiplied by `a i₀ ^ n`, is a
section of degree `n`. -/
theorem pow_mul_prod_div_pow_mem_W {τ : Type*} [Fintype τ] (a : ι → F) {i₀ : ι} (h₀ : a i₀ ≠ 0)
    (i : τ → ι) (β : τ → ℕ) {n : ℕ} (hn : ∑ x, β x ≤ n) :
    a i₀ ^ n * ∏ x, (a (i x) / a i₀) ^ β x ∈ W K a n := by
  have ha : ∀ i, a i ∈ Submodule.span K (Set.range a) ^ 1 := fun i => by
    rw [pow_one]
    exact Submodule.subset_span ⟨i, rfl⟩
  have h1 := SetLike.pow_mem_graded (A := fun k : ℕ => Submodule.span K (Set.range a) ^ k)
    (n - ∑ x, β x) (ha i₀)
  have h2 := SetLike.prod_pow_mem_graded (fun k : ℕ => Submodule.span K (Set.range a) ^ k)
    (fun _ : τ => 1) (fun x => a (i x)) β (F := Finset.univ) fun x _ => ha (i x)
  simp only [smul_eq_mul, mul_one] at h1 h2
  have h3 := Submodule.mul_mem_mul h1 h2
  rw [← pow_add, Nat.sub_add_cancel hn, ← W_eq_span_pow] at h3
  have h4 : ∏ x, (a (i x) / a i₀) ^ β x = (∏ x, a (i x) ^ β x) / a i₀ ^ ∑ x, β x := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun x _ => div_pow _ _ _
  rwa [h4, ← mul_div_assoc, mul_div_right_comm, div_eq_mul_inv (a i₀ ^ n), ← pow_sub₀ _ h₀ hn]

/-- Among the quotients `a i / a i₀` of an embedding tuple there are `d` algebraically independent
ones. -/
theorem IsEmb.exists_algebraicIndependent {a : ι → F} (ha : IsEmb K a) :
    ∃ (i₀ : ι) (i : Fin (dimF K F) → ι), AlgebraicIndependent K fun x => a (i x) / a i₀ := by
  obtain ⟨⟨i₀⟩, hne, hadj⟩ := ha
  let s : Set F := Set.range fun i => a i / a i₀
  have hs : IntermediateField.adjoin K s = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, j, rfl⟩
    rw [← div_div_div_cancel_right₀ (hne i₀)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin K s) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := K) s
  have : Finite t := ((Set.finite_range _).subset hts).to_subtype
  have hcard : Nat.card t = dimF K F := by rw [dimF, ← ht.cardinalMk_eq_trdeg]; rfl
  let e : Fin (dimF K F) ≃ t := (Finite.equivFinOfCardEq hcard).symm
  choose i hi using fun x : t => hts x.2
  refine ⟨i₀, i ∘ e, ?_⟩
  convert ht.1.comp e e.injective using 1
  exact funext fun x => hi (e x)

/-- The Hilbert function of an embedding tuple is at least `(⌊n / d⌋ + 1) ^ d`: the monomials with
all exponents at most `n / d` in `d` algebraically independent quotients give linearly independent
sections of degree `n`. -/
theorem pow_le_secRank {a : ι → F} (ha : IsEmb K a) (n : ℕ) :
    (n / dimF K F + 1) ^ dimF K F ≤ secRank K a n := by
  obtain ⟨i₀, i, hi⟩ := ha.exists_algebraicIndependent
  have h₀ : a i₀ ≠ 0 := ha.2.1 i₀
  have h1 : LinearIndependent K fun β : Fin (dimF K F) →₀ ℕ =>
      ∏ x, (a (i x) / a i₀) ^ β x := by
    have h := (MvPolynomial.basisMonomials (Fin (dimF K F)) K).linearIndependent.map'
      (MvPolynomial.aeval fun x => a (i x) / a i₀).toLinearMap (LinearMap.ker_eq_bot.2 hi)
    convert h using 1
    funext β
    simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  let e : (Fin (dimF K F) → Fin (n / dimF K F + 1)) → Fin (dimF K F) →₀ ℕ := fun β =>
    Finsupp.equivFunOnFinite.symm fun x => (β x : ℕ)
  have he : Function.Injective e := fun β γ h =>
    funext fun x => Fin.ext (congrArg (fun f : Fin (dimF K F) →₀ ℕ => f x) h)
  have h2 := (h1.comp e he).map' (LinearMap.mulLeft K (a i₀ ^ n))
    (LinearMap.ker_eq_bot.2 fun x y hxy => mul_left_cancel₀ (pow_ne_zero n h₀) hxy)
  have hW : ∀ β : Fin (dimF K F) → Fin (n / dimF K F + 1),
      a i₀ ^ n * ∏ x, (a (i x) / a i₀) ^ (β x : ℕ) ∈ W K a n := fun β => by
    refine pow_mul_prod_div_pow_mem_W a h₀ i (fun x => (β x : ℕ)) ?_
    refine (Finset.sum_le_card_nsmul _ _ (n / dimF K F) fun x _ =>
      Nat.le_of_lt_succ (β x).2).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_div_le n _
  have h3 : LinearIndependent K fun β : Fin (dimF K F) → Fin (n / dimF K F + 1) =>
      (⟨_, hW β⟩ : W K a n) := LinearIndependent.of_comp (W K a n).subtype h2
  have := finite_W (K := K) a n
  simpa [secRank] using h3.fintype_card_le_finrank

/-! ### The degree -/

omit [Finite ι] in
theorem factorial_mul_secRank_nonneg (a : ι → F) (n : ℕ) :
    0 ≤ ((dimF K F).factorial * (secRank K a n : ℝ) : ℝ) := by positivity

theorem factorial_mul_secRank_mono (a : ι → F) (n n' : ℕ) (hn : 0 < n) (h : n ≤ n') :
    ((dimF K F).factorial * (secRank K a n : ℝ) : ℝ) ≤ (dimF K F).factorial * secRank K a n' :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.2 (secRank_le_secRank a hn h)) (Nat.cast_nonneg _)

/-- The sequence whose upper limit is the degree is bounded. -/
theorem isBoundedUnder_secRank (hF : Algebra.trdeg K F < Cardinal.aleph0) (a : ι → F) :
    IsBoundedUnder (· ≤ ·) atTop fun n : ℕ =>
      (dimF K F).factorial * (secRank K a n : ℝ) / (n : ℝ) ^ dimF K F := by
  obtain ⟨C, hC⟩ := exists_secRank_le hF a
  refine isBoundedUnder_div_pow (u := fun n => (dimF K F).factorial * (secRank K a n : ℝ))
    ⟨(dimF K F).factorial * C, fun n => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC n) (Nat.cast_nonneg _)

/-- The degree is not negative. -/
theorem Deg_nonneg (hF : Algebra.trdeg K F < Cardinal.aleph0) (a : ι → F) : 0 ≤ Deg K a :=
  limsup_div_pow_nonneg (factorial_mul_secRank_nonneg a) (isBoundedUnder_secRank hF a)

/-- The degree of an embedding tuple is positive: it is at least `d! / d ^ d`. -/
theorem Deg_pos (hF : Algebra.trdeg K F < Cardinal.aleph0) {a : ι → F} (ha : IsEmb K a) :
    0 < Deg K a := by
  have hd : 0 < dimF K F ^ dimF K F := Nat.pow_self_pos
  have h : ∀ n : ℕ, n ^ dimF K F ≤ dimF K F ^ dimF K F * secRank K a n := by
    intro n
    refine le_trans ?_ (Nat.mul_le_mul_left _ (pow_le_secRank ha n))
    rw [← Nat.mul_pow]
    rcases Nat.eq_zero_or_pos (dimF K F) with h0 | h0
    · simp [h0]
    · exact Nat.pow_le_pow_left (Nat.lt_mul_div_succ n h0).le _
  refine lt_of_lt_of_le (show (0 : ℝ) < (dimF K F).factorial / (dimF K F : ℝ) ^ dimF K F from
    div_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast hd))
    (le_limsup_of_frequently_le (Eventually.frequently ?_) (isBoundedUnder_secRank hF a))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ dimF K F ≤ (dimF K F : ℝ) ^ dimF K F * secRank K a n := by
    exact_mod_cast h n
  rw [div_le_div_iff₀ (by exact_mod_cast hd) (by positivity), mul_assoc,
    mul_comm (secRank K a n : ℝ)]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

/-- For every `δ > 0` the Hilbert function is at most `(Deg a + δ) n ^ d / d!` for large `n`. -/
theorem eventually_secRank_le (hF : Algebra.trdeg K F < Cardinal.aleph0) (a : ι → F) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (dimF K F).factorial * (secRank K a n : ℝ) / (n : ℝ) ^ dimF K F ≤ Deg K a + δ :=
  (eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hδ) (isBoundedUnder_secRank hF a)).mono
    fun _ => le_of_lt

/-- For every `δ > 0` the Hilbert function is at least `(Deg a - δ) n ^ d / d!` for infinitely
many `n`. -/
theorem frequently_le_secRank (hF : Algebra.trdeg K F < Cardinal.aleph0) (a : ι → F) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ᶠ n : ℕ in atTop,
      Deg K a - δ ≤ (dimF K F).factorial * (secRank K a n : ℝ) / (n : ℝ) ^ dimF K F :=
  (le_limsup_iff' (isCoboundedUnder_div_pow (factorial_mul_secRank_nonneg a))
    (isBoundedUnder_secRank hF a)).1 le_rfl _ (sub_lt_self _ hδ)

/-- The degree of the tuple of the products of `m` entries is `m ^ d Deg a`. -/
theorem Deg_tpow (hF : Algebra.trdeg K F < Cardinal.aleph0) (a : ι → F) {m : ℕ} (hm : 0 < m) :
    Deg K (tpow a m) = (m : ℝ) ^ dimF K F * Deg K a := by
  simp only [Deg, secRank_tpow]
  exact limsup_comp_mul_div_pow (factorial_mul_secRank_nonneg a) (factorial_mul_secRank_mono a)
    (isBoundedUnder_secRank hF a) hm

/-- The product with a constant tuple does not change the degree. -/
theorem Deg_tmul_const (a : ι → F) {c : κ → K} (hc : c ≠ 0) :
    Deg K (tmul a (algebraMap K F ∘ c)) = Deg K a := by
  have h : ∀ n, secRank K (tmul a (algebraMap K F ∘ c)) n = secRank K a n := fun n =>
    congrArg (fun V : Submodule K F => Module.finrank K V) (W_tmul_const a hc n)
  simp only [Deg, h]

/-- The degree is monotone for the order of metrics. -/
theorem Deg_le_of_below (hF : Algebra.trdeg K F < Cardinal.aleph0) {a : ι → F} {h : κ → F}
    (hah : Below K a h) : Deg K a ≤ Deg K h := by
  obtain ⟨m, hm, f, hf, hW⟩ := hah
  have hr : ∀ n, secRank K (tpow a m) n ≤ secRank K (tpow h m) n := by
    intro n
    rw [secRank_tpow, secRank_tpow, Nat.mul_comm]
    have := finite_W (K := K) h (n * m)
    have hinj : Function.Injective (LinearMap.mulLeft K (f ^ n)) := fun x y hxy =>
      mul_left_cancel₀ (pow_ne_zero n hf) hxy
    have hle : (W K a (n * m)).map (LinearMap.mulLeft K (f ^ n)) ≤ W K h (n * m) := by
      rintro _ ⟨s, hs, rfl⟩
      exact hW n s hs
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).trans_le
      (Submodule.finrank_mono hle)
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (m : ℝ) ^ dimF K F by positivity)
  rw [← Deg_tpow hF a hm, ← Deg_tpow hF h hm]
  refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
    (isCoboundedUnder_div_pow (factorial_mul_secRank_nonneg (tpow a m)))
    (isBoundedUnder_secRank hF (tpow h m))
  have := hr n
  gcongr

end P0102
