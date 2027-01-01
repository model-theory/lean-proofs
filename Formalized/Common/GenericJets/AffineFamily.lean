module

public import Formalized.Common.GenericJets.Category
public import Formalized.Common.GenericJets.Smooth
import Formalized.Common.GenericJets.Rank
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Generic functions in affine spaces of smooth functions

Let `E` be a linear space of smooth functions with compact support on the real line. Suppose that
for any `N` different numbers in `[0, 1]` and every `h` the functions in `E` can have arbitrary
values at these numbers, together with their derivatives of order less than `h`. Then for every
smooth function `f₀` there is a series of functions in `E`, convergent with all derivatives, such
that the sum of `f₀` and this series is generic on `[0, 1]` (`exists_isGeneric_add_tsum`).

The space `E` may be given by linear conditions. If these conditions pass to limits, then the
generic function `f` satisfies the same inhomogeneous linear conditions as `f₀`.

For the proof one finds countably many functions in `E` that suffice for all points
(`exists_sequence`): if some functions have independent jets at given points, then this is also true
for points nearby. With small factors the series with these functions and with arbitrary
coefficients in `[-1, 1]` converge, and one can apply `GenericJets.ParamFamily.eventually_residual`.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped ContDiff

namespace GenericJets

/-- For the jets of order less than `h` at the points `z t` the functions `g (K s)` are linearly
independent. -/
noncomputable def jetMat {N h : ℕ} (g : Fin N × Fin h → ℝ → ℝ) (z : Fin N → ℝ) :
    Matrix (Fin N × Fin h) (Fin N × Fin h) ℝ :=
  Matrix.of fun s s' => iteratedDeriv s.2 (g s') (z s.1)

variable {E : Submodule ℝ (ℝ → ℝ)}

/-- There are countably many functions in `E` that suffice for all points. -/
theorem exists_sequence (hE : ∀ e ∈ E, ContDiff ℝ ∞ e)
    (hjet : ∀ (N h : ℕ) (z : Fin N → ℝ), Function.Injective z → (∀ t, z t ∈ Icc (0 : ℝ) 1) →
      ∀ y : Fin N × Fin h → ℝ, ∃ e ∈ E, ∀ s : Fin N × Fin h, iteratedDeriv s.2 e (z s.1) = y s) :
    ∃ g : ℕ → ℝ → ℝ, (∀ k, g k ∈ E) ∧ ∀ (N h : ℕ) (z : Fin N → ℝ), Function.Injective z →
      (∀ t, z t ∈ Icc (0 : ℝ) 1) →
        ∃ K : Fin N × Fin h → ℕ, (jetMat (fun s => g (K s)) z).det ≠ 0 := by
  let P (N : ℕ) : Set (Fin N → ℝ) := {z | Function.Injective z ∧ ∀ t, z t ∈ Icc (0 : ℝ) 1}
  -- functions with an invertible matrix for given points
  have h1 (N h : ℕ) (z : Fin N → ℝ) : ∃ g : Fin N × Fin h → ℝ → ℝ, (∀ s, g s ∈ E) ∧
      (z ∈ P N → (jetMat g z).det ≠ 0) := by
    by_cases hz : z ∈ P N
    · choose g hgE hg using fun s' : Fin N × Fin h =>
        hjet N h z hz.1 hz.2 fun s => if s = s' then 1 else 0
      refine ⟨g, hgE, fun _ => ?_⟩
      have h2 : jetMat g z = 1 := by
        ext s s'
        rw [jetMat, Matrix.of_apply, hg s' s, Matrix.one_apply]
      rw [h2, Matrix.det_one]
      exact one_ne_zero
    · exact ⟨fun _ => 0, fun _ => E.zero_mem, fun h => absurd h hz⟩
  choose g hgE hg using h1
  -- countably many neighbourhoods cover all points
  have h2 (N h : ℕ) : ∃ T ⊆ P N, T.Countable ∧
      P N ⊆ ⋃ z ∈ T, {w | (jetMat (g N h z) w).det ≠ 0} := by
    refine TopologicalSpace.countable_cover_nhdsWithin fun z hz => mem_nhdsWithin_of_mem_nhds ?_
    refine IsOpen.mem_nhds (isOpen_ne_fun (Continuous.matrix_det (continuous_matrix fun s s' => ?_))
      continuous_const) (hg N h z hz)
    exact ((hE _ (hgE N h z s')).continuous_iteratedDeriv s.2
      (by exact_mod_cast (ENat.natCast_lt_top s.2).le)).comp (continuous_apply s.1)
  choose T hTP hT hcover using h2
  let G : Set (ℝ → ℝ) := insert 0 (⋃ (N : ℕ) (h : ℕ), ⋃ z ∈ T N h, range (g N h z))
  have hG : G.Countable := (countable_iUnion fun N => countable_iUnion fun h =>
    (hT N h).biUnion fun z _ => countable_range _).insert 0
  obtain ⟨e, he⟩ := hG.exists_eq_range ⟨0, mem_insert _ _⟩
  refine ⟨e, fun k => ?_, fun N h z hz hzI => ?_⟩
  · have h3 : e k ∈ G := he ▸ mem_range_self k
    rcases h3 with h3 | h3
    · exact h3 ▸ E.zero_mem
    · simp only [mem_iUnion] at h3
      obtain ⟨N, h, z, _, s, h3⟩ := h3
      exact h3 ▸ hgE N h z s
  · obtain ⟨w, hw, hdet⟩ := mem_iUnion₂.1 (hcover N h (⟨hz, hzI⟩ : z ∈ P N))
    have h3 (s) : ∃ k, e k = g N h w s := by
      have h4 : g N h w s ∈ G := .inr (mem_iUnion.2 ⟨N, mem_iUnion.2 ⟨h, mem_iUnion₂.2
        ⟨w, hw, mem_range_self s⟩⟩⟩)
      rwa [he] at h4
    choose K hK using h3
    exact ⟨K, by simp only [hK]; exact hdet⟩

/-! ### Convergent series -/

theorem _root_.HasCompactSupport.iteratedDeriv {f : ℝ → ℝ} (hf : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (_root_.iteratedDeriv n f) := by
  induction n with
  | zero => rwa [iteratedDeriv_zero]
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- A smooth function with compact support has a small multiple such that the derivatives of order
at most `k` are bounded by a given number. -/
theorem exists_small_multiple {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) (he' : HasCompactSupport e) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n ≤ k, ∀ x, |iteratedDeriv n (fun x => ε * e x) x| ≤ δ := by
  choose C hC using fun n => (he.continuous_iteratedDeriv n
    (by exact_mod_cast (ENat.natCast_lt_top n).le)).bounded_above_of_compact_support
      (he'.iteratedDeriv n)
  have h0 : 0 ≤ ∑ n ∈ Finset.range (k + 1), |C n| := Finset.sum_nonneg fun n _ => abs_nonneg _
  refine ⟨δ / (1 + ∑ n ∈ Finset.range (k + 1), |C n|), by positivity, fun n hn x => ?_⟩
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ hδ.le
  have h1 := Finset.single_le_sum (f := fun n => |C n|) (fun n _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have h2 : |iteratedDeriv n e x| ≤ C n := hC n x
  linarith [le_abs_self (C n)]

/-- If every member of a sequence of functions is the derivative of the one before it, then the
first one is smooth, and the members are its derivatives. -/
theorem contDiff_of_hasDerivAt {F : ℕ → ℝ → ℝ} (hF : ∀ i x, HasDerivAt (F i) (F (i + 1) x) x) :
    ContDiff ℝ ∞ (F 0) ∧ ∀ i, iteratedDeriv i (F 0) = F i := by
  have h1 (i : ℕ) : iteratedDeriv i (F 0) = F i := by
    induction i with
    | zero => exact iteratedDeriv_zero
    | succ i ih => rw [iteratedDeriv_succ, ih]; exact funext fun x => (hF i x).deriv
  refine ⟨contDiff_of_differentiable_iteratedDeriv fun i _ x => ?_, h1⟩
  rw [h1]
  exact (hF i x).differentiableAt

/-- A sequence of smooth functions such that for every `n` the derivatives of order `n` are bounded
by the members of a convergent series. -/
structure IsRapid (e : ℕ → ℝ → ℝ) (B : ℕ → ℕ → ℝ) : Prop where
  contDiff : ∀ k, ContDiff ℝ ∞ (e k)
  summable : ∀ n, Summable (B n)
  le : ∀ n k x, |iteratedDeriv n (e k) x| ≤ B n k

namespace IsRapid

variable {e : ℕ → ℝ → ℝ} {B : ℕ → ℕ → ℝ} (he : IsRapid e B) {f₀ : ℝ → ℝ} (hf₀ : ContDiff ℝ ∞ f₀)

/-- The derivative of order `i` of the series with the coefficients `c k`. -/
noncomputable def deriv (_ : IsRapid e B) (f₀ : ℝ → ℝ) (c : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv i f₀ x + ∑' k, c k * iteratedDeriv i (e k) x

include he in
theorem norm_le {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1) (i k : ℕ) (x : ℝ) :
    ‖c k * iteratedDeriv i (e k) x‖ ≤ B i k := by
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hc k)).trans (he.le i k x)

include hf₀ in
theorem hasDerivAt {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1) (i : ℕ) (x : ℝ) :
    HasDerivAt (he.deriv f₀ c i) (he.deriv f₀ c (i + 1) x) x := by
  refine (hasDerivAt_iteratedDeriv hf₀ i x).add ?_
  exact hasDerivAt_tsum (he.summable (i + 1))
    (fun k y => (hasDerivAt_iteratedDeriv (he.contDiff k) i y).const_mul (c k))
    (fun k y => he.norm_le hc (i + 1) k y)
    (.of_norm_bounded (he.summable i) fun k => he.norm_le hc i k 0) x

/-- The functions `f₀ + ∑ c k * e k` with their derivatives on the interval `[0, 1]`. -/
noncomputable def family : ParamFamily Unit where
  Z _ := Icc 0 1
  isCompact _ := isCompact_Icc
  v c _ i x := he.deriv f₀ c i x
  e k _ i x := iteratedDeriv i (e k) x
  add c hc κ _ K u _ i x _ := by
    have h1 (k : ℕ) : (c k + ∑ s, if K s = k then u s else 0) * iteratedDeriv i (e k) x =
        c k * iteratedDeriv i (e k) x +
          ∑ s, if K s = k then u s * iteratedDeriv i (e k) x else 0 := by
      rw [add_mul, Finset.sum_mul]
      simp only [ite_mul, zero_mul]
    have h2 : HasSum (fun k => ∑ s, if K s = k then u s * iteratedDeriv i (e k) x else 0)
        (∑ s, u s * iteratedDeriv i (e (K s)) x) := by
      refine hasSum_sum fun s _ => ?_
      convert hasSum_ite_eq (K s) (u s * iteratedDeriv i (e (K s)) x) using 2 with k
      by_cases h : K s = k
      · subst h; simp
      · simp [h, Ne.symm h]
    have h3 : HasSum (fun k => c k * iteratedDeriv i (e k) x)
        (∑' k, c k * iteratedDeriv i (e k) x) :=
      (Summable.of_norm_bounded (he.summable i) fun k => he.norm_le hc i k x).hasSum
    rw [IsRapid.deriv, IsRapid.deriv, add_assoc]
    congr 1
    simp only [h1]
    exact (h3.add h2).tsum_eq
  continuousOn _ i := by
    refine Continuous.continuousOn (Continuous.add ?_ ?_)
    · exact (hf₀.continuous_iteratedDeriv i
        (by exact_mod_cast (ENat.natCast_lt_top i).le)).comp continuous_snd
    · refine continuous_tsum (fun k => ?_) (he.summable i)
        fun k p => he.norm_le (c := fun k => p.1 k) (fun k => abs_le.2 (p.1 k).2) i k p.2
      exact (continuous_subtypeVal.comp ((continuous_apply k).comp continuous_fst)).mul
        (((he.contDiff k).continuous_iteratedDeriv i
          (by exact_mod_cast (ENat.natCast_lt_top i).le)).comp continuous_snd)
  differentiableOn_v c hc _ i x _ :=
    (he.hasDerivAt hf₀ hc i x).differentiableAt.differentiableWithinAt
  differentiableOn_e k _ i x _ :=
    (hasDerivAt_iteratedDeriv (he.contDiff k) i x).differentiableAt.differentiableWithinAt

end IsRapid

/-- Small multiples of the members of a sequence of smooth functions with compact support form a
sequence as in `IsRapid`, and the members themselves are bounded by `(1 / 2) ^ k`. -/
theorem exists_isRapid {g : ℕ → ℝ → ℝ} (hg : ∀ k, ContDiff ℝ ∞ (g k) ∧ HasCompactSupport (g k)) :
    ∃ ε : ℕ → ℝ, (∀ k, 0 < ε k) ∧ (∃ B, IsRapid (fun k x => ε k * g k x) B) ∧
      ∀ k x, |ε k * g k x| ≤ (1 / 2) ^ k := by
  choose ε hε hεg using fun k =>
    exists_small_multiple (hg k).1 (hg k).2 k (pow_pos (one_half_pos (α := ℝ)) k)
  have hs (k : ℕ) : ContDiff ℝ ∞ fun x => ε k * g k x := contDiff_const.mul (hg k).1
  have hs' (k : ℕ) : HasCompactSupport fun x => ε k * g k x := (hg k).2.mul_left
  choose C hC using fun n k => ((hs k).continuous_iteratedDeriv n
    (by exact_mod_cast (ENat.natCast_lt_top n).le)).bounded_above_of_compact_support
      ((hs' k).iteratedDeriv n)
  refine ⟨ε, hε, ⟨fun n k => if n ≤ k then (1 / 2) ^ k else C n k, hs, fun n => ?_,
    fun n k x => ?_⟩, fun k x => by simpa using hεg k 0 (Nat.zero_le k) x⟩
  · refine summable_geometric_two.congr_atTop ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [ite_eq_left hk]
  · split_ifs with h
    exacts [hεg k n h x, hC n k x]

/-- **Generic functions in affine spaces.** Let `E` be a linear space of smooth functions with
compact support such that for finitely many different numbers in `[0, 1]` and every `h` the
functions in `E` can have arbitrary values at these numbers, together with their derivatives of
order less than `h`. Then for every smooth function `f₀` there is a generic function on `[0, 1]`
that is the sum of `f₀` and of a series of functions in `E`, where the member number `k` of the
series is bounded by `(1 / 2) ^ k`. -/
theorem exists_isGeneric_add_tsum (hE : ∀ e ∈ E, ContDiff ℝ ∞ e ∧ HasCompactSupport e)
    (hjet : ∀ (N h : ℕ) (z : Fin N → ℝ), Function.Injective z → (∀ t, z t ∈ Icc (0 : ℝ) 1) →
      ∀ y : Fin N × Fin h → ℝ, ∃ e ∈ E, ∀ s : Fin N × Fin h, iteratedDeriv s.2 e (z s.1) = y s)
    {f₀ : ℝ → ℝ} (hf₀ : ContDiff ℝ ∞ f₀) :
    ∃ (g : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f), (∀ k, g k ∈ E) ∧
      (∀ k x, |g k x| ≤ (1 / 2) ^ k) ∧ (∀ x, f x = f₀ x + ∑' k, g k x) ∧
      (JetData.ofUnit f hf).IsGeneric := by
  obtain ⟨g, hgE, hg⟩ := exists_sequence (fun e he => (hE e he).1) hjet
  obtain ⟨ε, hε, ⟨B, hB⟩, hbound⟩ := exists_isRapid fun k => hE _ (hgE k)
  have : Nonempty (Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  -- a sequence of coefficients outside of the meagre set
  obtain ⟨c, hc⟩ : ∃ c, c ∈ {c : ℕ → Icc (-1 : ℝ) 1 | ∀ (N h : ℕ) (l : Fin N → Unit)
      (z : Fin N → ℝ), (∀ t, z t ∈ (hB.family hf₀).Z (l t)) →
      (∃ K : Fin N × Fin h → ℕ, ((hB.family hf₀).jetMatrix l K z).det ≠ 0) →
        N * h ≤ (acl ℝ).rk ∅ (range ((hB.family hf₀).coords h l (fun k => c k) z))} :=
    (dense_of_mem_residual (hB.family hf₀).eventually_residual).nonempty
  have hc1 (k : ℕ) : |(c k : ℝ)| ≤ 1 := abs_le.2 (c k).2
  obtain ⟨hf, hfi⟩ := contDiff_of_hasDerivAt fun i x => hB.hasDerivAt hf₀ hc1 i x
  refine ⟨fun k x => c k * (ε k * g k x), hB.deriv f₀ (fun k => c k) 0, hf,
    fun k => E.smul_mem _ (E.smul_mem _ (hgE k)), fun k x => ?_, fun x => ?_, fun Y hY h => ?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc1 k)).trans (hbound k x)
  · simp only [IsRapid.deriv, iteratedDeriv_zero]
  · let e : Fin Y.card ≃ Y := Y.equivFin.symm
    have hz : Function.Injective fun t => (e t).1.2 := fun s t hst =>
      e.injective (Subtype.ext (Prod.ext rfl hst))
    have hzI (t) : (e t).1.2 ∈ Icc (0 : ℝ) 1 := by
      have h1 := hY _ (e t).2
      change _ ∈ Icc ((0 : ℚ) : ℝ) ((1 : ℚ) : ℝ) at h1
      rwa [Rat.cast_zero, Rat.cast_one] at h1
    obtain ⟨K, hK⟩ := hg Y.card h _ hz hzI
    refine (hc Y.card h (fun _ => ()) _ hzI ⟨K, ?_⟩).trans_eq (congrArg _ ?_)
    · have h1 : (hB.family hf₀).jetMatrix (fun _ => ()) K (fun t => (e t).1.2) =
          Matrix.of fun s s' => ε (K s') * jetMat (fun s => g (K s)) (fun t => (e t).1.2) s s' := by
        ext s s'
        exact iteratedDeriv_const_mul_field _ _
      rw [h1, Matrix.det_mul_row]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => (hε _).ne') hK
    · have h1 (P) (hP : P ∈ Y) (i : ℕ) : crd (JetData.ofUnit _ hf).f P.1 P.2 i =
          crd ((hB.family hf₀).v fun k => c k) P.1 P.2 i := by
        cases i with
        | zero => rfl
        | succ i =>
          refine (indicator_of_mem (hY P hP) _).trans ?_
          rw [hfi]; rfl
      ext a
      constructor
      · rintro ⟨⟨t, i⟩, rfl⟩
        exact ⟨_, (e t).2, i, Nat.lt_succ_iff.1 i.2, (h1 _ (e t).2 i).symm⟩
      · rintro ⟨P, hP, i, hi, rfl⟩
        refine ⟨(e.symm ⟨P, hP⟩, ⟨i, Nat.lt_succ_iff.2 hi⟩), Eq.trans ?_ (h1 P hP i).symm⟩
        simp [ParamFamily.coords]

end GenericJets
