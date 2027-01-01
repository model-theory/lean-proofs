module

public import Formalized.P0109.General.Twist.Letters
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

/-!
# Uniform bounds for all compact Lie algebras of a given dimension

The local theorems on twist moves (`eventually_exists_gradMoves`, `eventually_exists_prodAt`) hold
near every compact bracket `c₀`, with bounds that do not depend on the bracket `c` near `c₀`. The
set of all compact brackets on the Euclidean space `V` is compact
(`isCompact_setOf_isCompactBracket`). So finitely many bounds suffice for all of them
(`exists_uniform`).

The result is formulated without exponentials, in terms of the group `autGroup c` only.

* `MoveChain m H b l x y`: the tuple `y` arises from `x` by twist moves, one for each set of indices
  in the list `l`. The move with the set `I` uses the `m`-th power of an element `a ∈ H` that
  commutes with the product of the elements `xᵢ bᵢ xᵢ⁻¹`, `i ∈ I`.
* `LocalData c m N ε δ`: the elements of `autGroup c` in the `ε`-ball and in the `δ`-ball are
  `m`-th powers, and there are `m`-th powers `b₁, …, b_N` in `autGroup c` with product `1` such that
  the following holds. The products of tuples in the `ε`-ball for the sequence `b` fill the
  `δ`-ball. Two tuples `x`, `x'` in the `ε`-ball for the sequence `b₁, …, b_N, b₁, …, b_N` with the
  same product are connected by a chain of twist moves.

The numbers `ε` and `δ` are rational. So the condition `LocalData c m N ε δ` is a first-order
formula on the structure constants of `c`, and the statement `exists_uniform` can be transferred
from `ℝ` to all real closed fields.
-/

@[expose] public section

open NormedSpace TauCeti Filter Topology Set
open scoped RealInnerProductSpace

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace P0109.Twist

/-! ### Chains of twist moves -/

section Chain

variable {G : Type*} [Group G] {M : ℕ}

/-- The tuple `y` arises from the tuple `x` by twist moves, one for each set of indices in the list.
Each move uses the `m`-th power of an element of `H` that commutes with the corresponding
product. -/
def MoveChain (m : ℕ) (H : Subgroup G) (b : Fin M → G) :
    List (Finset (Fin M)) → (Fin M → G) → (Fin M → G) → Prop
  | [], x, y => x = y
  | I :: l, x, y => ∃ a ∈ H, Commute a (subProd (· ∈ I) fun i => x i * b i * (x i)⁻¹) ∧
      MoveChain m H b l (twistMove (· ∈ I) (a ^ m) b x) y

/-- **Chains of twist moves do not change the lift of the product.** The assumption says that lifts
of `a ^ m` and `p` commute, if `a ∈ H` commutes with `p`. -/
theorem MoveChain.liftProd_eq {E : Type*} [Group E] {q : E →* G} (hq : Function.Surjective q)
    (hZ : q.ker ≤ Subgroup.center E) {m : ℕ} {H : Subgroup G}
    (h : ∀ (e f : E), ∀ a ∈ H, Commute a (q f) → q e = a ^ m → Commute e f) {b : Fin M → E}
    {l : List (Finset (Fin M))} {x y : Fin M → G}
    (hxy : MoveChain m H (fun i => q (b i)) l x y) :
    liftProd hq hZ b y = liftProd hq hZ b x := by
  induction l generalizing x with
  | nil => rw [show x = y from hxy]
  | cons I l ih =>
    obtain ⟨a, ha, hap, hy⟩ := hxy
    rw [ih hy]
    exact liftProd_twistMove hq hZ fun e f he hf => h e f a ha (hf ▸ hap) he

end Chain

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {c : V →L[ℝ] V →L[ℝ] V}

/-! ### The set of all compact brackets is compact -/

/-- For a skew-symmetric endomorphism `X` one has `‖X‖² ≤ - tr X²`. -/
theorem norm_sq_apply_le {X : V →L[ℝ] V} (hX : ∀ y z, ⟪X y, z⟫ = -⟪y, X z⟫) (v : V) :
    ‖X v‖ ^ 2 ≤ -traceL (X * X) * ‖v‖ ^ 2 := by
  set b := stdOrthonormalBasis ℝ V
  have h₁ : -traceL (X * X) = ∑ i, ‖X (b i)‖ ^ 2 := by
    rw [traceL_apply, LinearMap.trace_eq_sum_inner _ b, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← real_inner_self_eq_norm_sq, hX]
    rfl
  rw [h₁, ← b.sum_sq_inner_right (X v), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₂ : ⟪b i, X v⟫ = -⟪X (b i), v⟫ := by rw [hX, neg_neg]
  rw [h₂, neg_sq, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

theorem isCompact_setOf_isCompactBracket :
    IsCompact {c : V →L[ℝ] V →L[ℝ] V | IsCompactBracket c} := by
  have : ProperSpace (V →L[ℝ] V →L[ℝ] V) := FiniteDimensional.proper ℝ (V →L[ℝ] V →L[ℝ] V)
  refine Metric.isCompact_of_isClosed_isBounded (α := V →L[ℝ] V →L[ℝ] V) ?_ ?_
  · have h : {c : V →L[ℝ] V →L[ℝ] V | IsCompactBracket c} =
        (⋂ x, ⋂ y, {c | c x y = -c y x}) ∩ (⋂ x, ⋂ y, {c | c (c x y) = c x * c y - c y * c x}) ∩
          ⋂ x, ⋂ y, {c | traceL (c x * c y) = -⟪x, y⟫} := by
      ext c
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.3⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [h]
    refine ((isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ ?_).inter
      (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ ?_)).inter
        (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ continuous_const)
    all_goals fun_prop
  · refine isBounded_iff_forall_norm_le.2 ⟨1, fun c hc => ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h := norm_sq_apply_le (hc.inner_apply x) v
    rw [hc.trace, neg_neg, real_inner_self_eq_norm_sq, ← mul_pow] at h
    rw [one_mul]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-! ### The local data -/

/-- All automorphisms in the `ε`-ball around `1` are `m`-th powers of automorphisms. -/
def PowBall (c : V →L[ℝ] V →L[ℝ] V) (m : ℕ) (ε : ℚ) : Prop :=
  ∀ g ∈ autGroup c, ‖(g : V →L[ℝ] V) - 1‖ < ε → ∃ a ∈ autGroup c, a ^ m = g

/-- All automorphisms in the `ε`-ball and in the `δ`-ball around `1` are `m`-th powers. Moreover,
there are `m`-th powers `b₁, …, b_N` of automorphisms with product `1` such that the products of the
elements `xₖ bₖ xₖ⁻¹` with `xₖ` in the `ε`-ball around `1` fill the `δ`-ball, and such that two
tuples in the `ε`-ball with the same product for the sequence `b`, written twice, are connected by a
chain of twist moves. -/
def LocalData (c : V →L[ℝ] V →L[ℝ] V) (m N : ℕ) (ε δ : ℚ) : Prop :=
  PowBall c m ε ∧ PowBall c m δ ∧
  ∃ b : Fin N → (V →L[ℝ] V)ˣ, (∀ k, ∃ a ∈ autGroup c, a ^ m = b k) ∧ (List.ofFn b).prod = 1 ∧
    (∀ g ∈ autGroup c, ‖(g : V →L[ℝ] V) - 1‖ < δ → ∃ x : Fin N → (V →L[ℝ] V)ˣ,
      (∀ k, x k ∈ autGroup c ∧ ‖(x k : V →L[ℝ] V) - 1‖ < ε) ∧
        (List.ofFn fun k => x k * b k * (x k)⁻¹).prod = g) ∧
    ∀ x y : Fin (N + N) → (V →L[ℝ] V)ˣ,
      (∀ k, x k ∈ autGroup c ∧ ‖(x k : V →L[ℝ] V) - 1‖ < ε) →
      (∀ k, y k ∈ autGroup c ∧ ‖(y k : V →L[ℝ] V) - 1‖ < ε) →
      (List.ofFn fun k => x k * Fin.append b b k * (x k)⁻¹).prod =
          (List.ofFn fun k => y k * Fin.append b b k * (y k)⁻¹).prod →
        MoveChain m (autGroup c) (Fin.append b b) Finset.univ.toList x y

/-- The automorphism `exp (s v)` is the `m`-th power of `exp ((s / m) v)`. -/
theorem expUnit_div_pow {m : ℕ} (hm : 0 < m) (s : ℝ) (X : V →L[ℝ] V) :
    expUnit ((s / m) • X) ^ m = expUnit (s • X) := by
  rw [← expUnit_natCast_smul, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne')]

theorem moveChain_gradMoves (hc : IsCompactBracket c) {m M : ℕ} (hm : 0 < m) (z : Fin M → V)
    (s : Finset (Fin M) → ℝ) (l : List (Finset (Fin M))) {x : Fin M → (V →L[ℝ] V)ˣ}
    (hx : ∀ k, x k ∈ autGroup c) :
    MoveChain m (autGroup c) (exps c z) l x (gradMoves c z s l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons I l ih =>
    refine ⟨expUnit ((s I / m) • c (grad c (subProd (· ∈ I) (conjs c z x) : (V →L[ℝ] V)ˣ))), ?_,
      commute_expUnit_grad (subProd_mem _ _ (conjs_mem hc hx)) hc _, ?_⟩
    · rw [← map_smul]
      exact hc.expUnit_mem _
    · rw [expUnit_div_pow hm]
      exact ih (gradMove_mem hc hx I (s I))

/-- Automorphisms near `1` are exponentials of small vectors, uniformly for the brackets near
`c₀`. -/
theorem exists_eventually_expUnit_eq (c₀ : V →L[ℝ] V →L[ℝ] V) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ᶠ c in 𝓝 c₀, IsCompactBracket c → ∀ g ∈ autGroup c,
      ‖(g : V →L[ℝ] V) - 1‖ < ε → ∃ w : V, ‖w‖ < η ∧ expUnit (c w) = g := by
  have h₁ : ∀ᶠ p : (V →L[ℝ] V →L[ℝ] V) × (V →L[ℝ] V) in 𝓝 c₀ ×ˢ 𝓝 1,
      ‖grad p.1 (log p.2)‖ < η ∧ ∀ (c : V →L[ℝ] V →L[ℝ] V) (g : (V →L[ℝ] V)ˣ),
        (g : V →L[ℝ] V) = p.2 → IsCompactBracket c → g ∈ autGroup c →
          expUnit (c (grad c (log p.2))) = g := by
    rw [← nhds_prod_eq]
    have h : ContDiffAt ℝ 1 (fun p : (V →L[ℝ] V →L[ℝ] V) × (V →L[ℝ] V) => grad p.1 (log p.2))
        (c₀, 1) := by
      refine contDiffAt_grad contDiffAt_fst ?_
      exact (analyticAt_log_one ℝ (V →L[ℝ] V)).contDiffAt.comp (c₀, (1 : V →L[ℝ] V)) contDiffAt_snd
    have h₂ : Tendsto (fun p : (V →L[ℝ] V →L[ℝ] V) × (V →L[ℝ] V) => ‖grad p.1 (log p.2)‖)
        (𝓝 (c₀, 1)) (𝓝 0) := by
      have h₃ := h.continuousAt.norm.tendsto
      simpa only [log_one, grad_zero, norm_zero] using h₃
    exact (h₂.eventually (gt_mem_nhds hη)).and ((continuous_snd.tendsto
      (c₀, (1 : V →L[ℝ] V))).eventually eventually_eq_expUnit)
  obtain ⟨pa, ha, pb, hb, h⟩ := eventually_prod_iff.1 h₁
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hb
  obtain ⟨r, hr, hrε⟩ := exists_rat_btwn hε
  refine ⟨r, by exact_mod_cast hr, ha.mono fun c hc hcc g hg hgε => ?_⟩
  obtain ⟨h₂, h₃⟩ := h hc (hεb (by
    rw [dist_eq_norm]
    exact hgε.trans hrε) : pb (g : V →L[ℝ] V))
  exact ⟨_, h₂, h₃ c g rfl hcc hg⟩

/-- A property that holds near `((c₀, 0), 0)` holds for all `c` near `c₀` and all vectors in a ball
that does not depend on `c`. -/
theorem exists_ball_of_eventually {T X Y : Type*} [TopologicalSpace T] [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {t₀ : T} {P : (T × X) × Y → Prop} (h : ∀ᶠ p in 𝓝 ((t₀, 0), 0), P p) :
    ∃ η > 0, ∀ᶠ t in 𝓝 t₀, ∀ x y, ‖x‖ < η → ‖y‖ < η → P ((t, x), y) := by
  rw [nhds_prod_eq, nhds_prod_eq, eventually_prod_iff] at h
  obtain ⟨pa, ha, pb, hb, h₁⟩ := h
  obtain ⟨pc, hc, pd, hd, h₂⟩ := eventually_prod_iff.1 ha
  obtain ⟨η₁, hη₁, h₃⟩ := Metric.eventually_nhds_iff.1 hb
  obtain ⟨η₂, hη₂, h₄⟩ := Metric.eventually_nhds_iff.1 hd
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, hc.mono fun t ht x y hx hy => ?_⟩
  refine h₁ (h₂ ht (h₄ ?_)) (h₃ ?_)
  · rw [dist_zero_right]
    exact hx.trans_le (min_le_right _ _)
  · rw [dist_zero_right]
    exact hy.trans_le (min_le_left _ _)

/-- The local data exist near every compact bracket. -/
theorem exists_eventually_localData {c₀ : V →L[ℝ] V →L[ℝ] V} (hc₀ : IsCompactBracket c₀) {m : ℕ}
    (hm : 0 < m) : ∃ (N : ℕ) (ε δ : ℚ), 0 < ε ∧ 0 < δ ∧
      ∀ᶠ c in 𝓝 c₀, IsCompactBracket c → LocalData c m N ε δ := by
  obtain ⟨N, z, hone, hrange, hspan⟩ := exists_isSpanning hc₀
  -- The number `η` for the transitivity of the twist moves, in the coordinates `ξ`.
  obtain ⟨η, hη, h₁⟩ := exists_ball_of_eventually (eventually_exists_gradMoves hc₀ hspan)
  obtain ⟨ε, hε, h₂⟩ := exists_eventually_expUnit_eq c₀ hη
  -- The exponentials of small vectors are in the `ε`-ball.
  have h₃ : ∀ᶠ p : (V →L[ℝ] V →L[ℝ] V) × (Fin N → V) in 𝓝 c₀ ×ˢ 𝓝 0,
      ∀ k, ‖(exps p.1 p.2 k : V →L[ℝ] V) - 1‖ < ε := by
    rw [← nhds_prod_eq]
    refine eventually_all.2 fun k => ?_
    have h : ContinuousAt (fun p : (V →L[ℝ] V →L[ℝ] V) × (Fin N → V) =>
        ‖(exps p.1 p.2 k : V →L[ℝ] V) - 1‖) (c₀, 0) :=
      ((smoothUnitAt_exps contDiffAt_fst contDiffAt_snd k).1.continuousAt.sub
        continuousAt_const).norm
    have h' : Tendsto (fun p : (V →L[ℝ] V →L[ℝ] V) × (Fin N → V) =>
        ‖(exps p.1 p.2 k : V →L[ℝ] V) - 1‖) (𝓝 (c₀, 0)) (𝓝 0) := by
      simpa [ContinuousAt, exps_zero] using h
    exact h'.eventually (gt_mem_nhds (by exact_mod_cast hε))
  obtain ⟨pa, ha, pb, hb, h₃⟩ := eventually_prod_iff.1 h₃
  have h₄ := eventually_exists_prodAt hc₀ hone hrange hb
  rw [nhds_prod_eq, eventually_prod_iff] at h₄
  obtain ⟨pc, hpc, pd, hpd, h₄⟩ := h₄
  obtain ⟨δ, hδ, h₅⟩ := Metric.eventually_nhds_iff.1 hpd
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := exists_rat_btwn hδ
  obtain ⟨δ', hδ', h₆⟩ := exists_eventually_expUnit_eq c₀ one_pos
  refine ⟨N, ε, min δ₁ δ', hε, lt_min (by exact_mod_cast hδ₁) hδ', ?_⟩
  filter_upwards [h₁, h₂, ha, hpc, h₆] with c hc₁ hc₂ hc₃ hc₄ hc₅ hcc
  refine ⟨fun g hg hgε => ?_, fun g hg hgδ => ?_, exps c z,
    fun k => ⟨expUnit (((1 : ℝ) / m) • c (z k)), ?_, ?_⟩, hone c, fun g hg hgδ => ?_,
    fun x y hx hy hxy => ?_⟩
  · obtain ⟨w, -, rfl⟩ := hc₂ hcc g hg hgε
    refine ⟨expUnit (((1 : ℝ) / m) • c w), ?_, by rw [expUnit_div_pow hm, one_smul]⟩
    rw [← map_smul]
    exact hcc.expUnit_mem _
  · obtain ⟨w, -, rfl⟩ := hc₅ hcc g hg
      (hgδ.trans_le (by exact_mod_cast min_le_right δ₁ δ'))
    refine ⟨expUnit (((1 : ℝ) / m) • c w), ?_, by rw [expUnit_div_pow hm, one_smul]⟩
    rw [← map_smul]
    exact hcc.expUnit_mem _
  · rw [← map_smul]
    exact hcc.expUnit_mem _
  · rw [expUnit_div_pow hm, one_smul]
    rfl
  · obtain ⟨ξ, hξ, h⟩ := h₄ hc₄ (h₅ (by
      rw [dist_eq_norm]
      exact (hgδ.trans_le (by exact_mod_cast min_le_left δ₁ δ')).trans hδ₁') :
        pd (g : V →L[ℝ] V)) hcc g hg rfl
    exact ⟨exps c ξ, fun k => ⟨exps_mem hcc ξ k, h₃ hc₃ hξ k⟩, h⟩
  · -- The tuples `x` and `y` are given by small vectors.
    choose ξ hξ hξ' using fun k => hc₂ hcc (x k) (hx k).1 (hx k).2
    choose ζ hζ hζ' using fun k => hc₂ hcc (y k) (hy k).1 (hy k).2
    have hx' : exps c ξ = x := funext hξ'
    have hy' : exps c ζ = y := funext hζ'
    have happ : Fin.append (exps c z) (exps c z) = exps c (Fin.append z z) :=
      (exps_append_self c z).symm
    rw [happ, ← hx', ← hy'] at hxy
    obtain ⟨s, hs⟩ := hc₁ ξ ζ ((pi_norm_lt_iff hη).2 hξ) ((pi_norm_lt_iff hη).2 hζ) hcc hxy
    rw [happ, ← hy', ← hs, ← hx']
    exact moveChain_gradMoves hcc hm _ s _ (exps_mem hcc ξ)

/-- **Uniform bounds for all compact Lie algebras of a given dimension.** Let `m` be positive. There
are finitely many triples `(N, ε, δ)` with positive rational `ε` and `δ` such that
`LocalData c m N ε δ` holds with one of them, for every compact bracket `c` on `V`. -/
theorem exists_uniform (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {m : ℕ} (hm : 0 < m) :
    ∃ J : Finset (ℕ × ℚ × ℚ), (∀ j ∈ J, 0 < j.2.1 ∧ 0 < j.2.2) ∧
      ∀ c : V →L[ℝ] V →L[ℝ] V, IsCompactBracket c → ∃ j ∈ J, LocalData c m j.1 j.2.1 j.2.2 := by
  classical
  have h : ∀ c₀ : V →L[ℝ] V →L[ℝ] V, ∃ j : ℕ × ℚ × ℚ, 0 < j.2.1 ∧ 0 < j.2.2 ∧
      (IsCompactBracket c₀ → ∀ᶠ c in 𝓝 c₀, IsCompactBracket c → LocalData c m j.1 j.2.1 j.2.2) := by
    intro c₀
    by_cases hc₀ : IsCompactBracket c₀
    · obtain ⟨N, ε, δ, hε, hδ, h⟩ := exists_eventually_localData hc₀ hm
      exact ⟨(N, ε, δ), hε, hδ, fun _ => h⟩
    · exact ⟨(0, 1, 1), one_pos, one_pos, fun h => absurd h hc₀⟩
  choose j hj₁ hj₂ hj using h
  obtain ⟨t, ht, hcover⟩ := (isCompact_setOf_isCompactBracket (V := V)).elim_nhds_subcover
    (fun c₀ => {c | IsCompactBracket c → LocalData c m (j c₀).1 (j c₀).2.1 (j c₀).2.2})
    fun c₀ hc₀ => hj c₀ hc₀
  refine ⟨t.image j, fun i hi => ?_, fun c hc => ?_⟩
  · obtain ⟨c₀, -, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨hj₁ c₀, hj₂ c₀⟩
  · obtain ⟨c₀, hc₀, h⟩ := mem_iUnion₂.1 (hcover hc)
    exact ⟨j c₀, Finset.mem_image_of_mem j hc₀, h hc⟩

end P0109.Twist
