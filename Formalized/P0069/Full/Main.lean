module

public import Formalized.Common.GenericJets.Smooth
public import Formalized.P0069.Full.Operators
import Formalized.P0069.Full.Extend
import Mathlib.Algebra.Order.Archimedean.IndicatorCard
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Real.Cardinality

/-!
# Integrals and fractional integrals of functions in o-minimal structures

For a function `h` on `[0, 1]` we consider the structure `(ℝ, ≤, +, ·, h)`, where `h` is extended by
zero to the real line (`P0069.onUnit`).

* There is a smooth function `h` such that this structure is o-minimal and polynomially bounded, but
  for every `n ≥ 1` the function

      B x = ∫ t in 0..1, h (1 / (1 + x₁² + ... + xₙ² + t²))

  on `ℝⁿ` is not definable in any o-minimal structure on the real numbers. In `(ℝ, ≤, +, ·, B)` even
  the set of integers is definable without parameters (`exists_smooth_counterexample`).
* Let `α > 0` be a number that is not an integer, and let `0 < c` and `d ≤ 1`. Then for every smooth
  function `φ` on `[c, d]` there is a smooth function `h` such that the structure
  `(ℝ, ≤, +, ·, h)` is o-minimal and polynomially bounded and the fractional integral of order `α`
  of `h` is equal to `φ` on `[c, d]` (`exists_oMinimal_fracIntegral_eq`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language MeasureTheory Set
open scoped ContDiff

universe u v

namespace P0069

/-- The function on `ℝ` that is equal to `h` on `[0, 1]` and zero elsewhere. -/
noncomputable def onUnit (h : ℝ → ℝ) (v : Fin 1 → ℝ) : ℝ := Set.indicator (Icc (0 : ℝ) 1) h (v 0)

/-- The fractional integral of order `α` of `f`, in the sense of Riemann and Liouville. -/
noncomputable def fracIntegral (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / Real.Gamma α * ∫ u in (0 : ℝ)..x, (x - u) ^ (α - 1) * f u

theorem fracIntegral_eq_fracInt (α : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    fracIntegral α f x = fracInt α f x := by
  rw [fracIntegral, fracInt, riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hx,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [smul_eq_mul]
  ring

/-- **Theorem 1.4, second part.** Let `α > 0` be a number that is not an integer, and let `0 < c`
and `d ≤ 1`. Every smooth function `φ` on `[c, d]` is equal to the fractional integral of order `α`
of a smooth function `h` such that the structure `(ℝ, ≤, +, ·, h)`, where `h` is restricted to
`[0, 1]`, is o-minimal and polynomially bounded. -/
theorem exists_oMinimal_fracIntegral_eq {α : ℝ} (hα : 0 < α) (hα' : ∀ k : ℤ, α ≠ k) {c d : ℝ}
    (hc : 0 < c) (hd : d ≤ 1) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ (Icc c d)) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
      (letI := realFieldWith (onUnit h);
        (realFieldLang 1).IsOMinimal ℝ ∧ (realFieldLang 1).IsPolynomiallyBounded) ∧
      ∀ x ∈ Icc c d, fracIntegral α h x = φ x := by
  obtain ⟨ψ, hψ, hψφ⟩ := exists_contDiff_eqOn hφ
  rcases le_or_gt c d with hcd | hcd
  · obtain ⟨h, hh, hgen, hhψ⟩ := exists_generic_fracInt_eq hα hα' hc hcd hd hψ
    refine ⟨h, hh, GenericJets.isOMinimal_isPolynomiallyBounded_indicator hh hgen,
      fun x hx => ?_⟩
    rw [fracIntegral_eq_fracInt α h (hc.le.trans hx.1), hhψ x hx, hψφ hx]
  · obtain ⟨h, hh, hgen, -⟩ := exists_generic_fracInt_eq hα hα' one_pos le_rfl le_rfl hψ
    exact ⟨h, hh, GenericJets.isOMinimal_isPolynomiallyBounded_indicator hh hgen,
      fun x hx => absurd (hx.1.trans hx.2) hcd.not_ge⟩

/-! ### The integral of Theorem 1.3 -/

/-- There is a smooth function whose zeros are `3 / 5` and the numbers `3 / 5 + 1 / (k + 5)`. -/
theorem exists_smooth_zeros : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
    ∀ x, φ x = 0 ↔ x = 3 / 5 ∨ ∃ k : ℕ, x = 3 / 5 + 1 / (k + 5) := by
  have h : Filter.Tendsto (fun k : ℕ => (3 / 5 : ℝ) + 1 / (k + 5)) Filter.atTop (nhds (3 / 5)) := by
    have h1 := ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (Filter.tendsto_add_atTop_nat 5)).const_add (3 / 5 : ℝ)
    simpa using h1
  obtain ⟨φ, hsupp, hφ, -⟩ :=
    IsOpen.exists_contDiff_support_eq (n := ⊤) h.isCompact_insert_range.isClosed.isOpen_compl
  refine ⟨φ, hφ, fun x => ?_⟩
  rw [← Function.notMem_support, hsupp, notMem_compl_iff]
  exact or_congr_right (exists_congr fun k => eq_comm)

section Integral

variable {h φ : ℝ → ℝ} {n : ℕ} {B : (Fin n → ℝ) → ℝ}
  (hzero : ∀ x, φ x = 0 ↔ x = 3 / 5 ∨ ∃ k : ℕ, x = 3 / 5 + 1 / (k + 5))
  (hφ : ∀ y ∈ Icc (3 / 5 : ℝ) (4 / 5), ∫ t in (0 : ℝ)..1, h (y / (1 + y * t ^ 2)) = φ y)
  (hB : ∀ x, B x = ∫ t in (0 : ℝ)..1, h (1 / (1 + ∑ i, x i ^ 2 + t ^ 2)))

include hφ hB in
/-- The values of the integral on one of the axes. -/
theorem apply_single_eq (i : Fin n) {s : ℝ} (hs : 1 ≤ 4 * s ^ 2) (hs' : 3 * s ^ 2 ≤ 2) :
    B (Pi.single i s) = φ (1 / (1 + s ^ 2)) := by
  have h1 : ∑ j, (Pi.single i s : Fin n → ℝ) j ^ 2 = s ^ 2 := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [hB, h1, ← hφ]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    have h2 : 0 < 1 + s ^ 2 := by positivity
    have h3 : 0 < 1 + s ^ 2 + t ^ 2 := by positivity
    congr 1
    field_simp
  · constructor
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith

include hzero hφ hB in
/-- The zeros of the integral on one of the axes. -/
theorem apply_single_eq_zero_iff (i : Fin n) {s : ℝ} (hs : 1 ≤ 4 * s ^ 2) (hs' : 3 * s ^ 2 < 2) :
    B (Pi.single i s) = 0 ↔ ∃ k : ℕ, 1 / (1 + s ^ 2) = 3 / 5 + 1 / (k + 5) := by
  rw [apply_single_eq hφ hB i hs hs'.le, hzero, or_iff_right]
  have h1 : 3 / 5 < 1 / (1 + s ^ 2) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  exact h1.ne'

/-- The positive zeros of the integral on one of the axes. -/
noncomputable def zeroAt (k : ℕ) : ℝ := √(1 / (3 / 5 + 1 / (k + 5)) - 1)

theorem zeroAt_spec (k : ℕ) : 0 < zeroAt k ∧ 1 ≤ 4 * zeroAt k ^ 2 ∧ 3 * zeroAt k ^ 2 < 2 ∧
    1 / (1 + zeroAt k ^ 2) = 3 / 5 + 1 / (k + 5) := by
  have h1 : (0 : ℝ) < k + 5 := by positivity
  have h2 : (1 : ℝ) / (k + 5) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by simp)
  have h3 : 0 < 1 / ((k : ℝ) + 5) := by positivity
  have h4 : 5 / 4 ≤ 1 / (3 / 5 + 1 / ((k : ℝ) + 5)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have h5 : 1 / (3 / 5 + 1 / ((k : ℝ) + 5)) < 5 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h6 : zeroAt k ^ 2 = 1 / (3 / 5 + 1 / (k + 5)) - 1 := Real.sq_sqrt (by linarith)
  refine ⟨Real.sqrt_pos.2 (by linarith), by linarith, by linarith, ?_⟩
  rw [h6, add_sub_cancel, one_div_one_div]

include hzero hφ hB in
/-- The restriction of the integral to the unit cube is not definable in any o-minimal structure on
the real numbers. -/
theorem not_definable_integral_cube (hn : 1 ≤ n) {L : Language.{u, v}} [L.IsOrdered]
    [L.Structure ℝ] [L.OrderedStructure ℝ] [L.IsOMinimal ℝ] : ¬ (univ : Set ℝ).Definable L
      {v : Fin n ⊕ Unit → ℝ | (∀ i, v (.inl i) ∈ Icc (0 : ℝ) 1) ∧
        v (.inr ()) = B fun i => v (.inl i)} := by
  intro hD
  let i₀ : Fin n := ⟨0, hn⟩
  let Q : Set ℝ := {s | (∀ i, (Pi.single i₀ s : Fin n → ℝ) i ∈ Icc (0 : ℝ) 1) ∧
    0 = B (Pi.single i₀ s)}
  have h1 : (univ : Set ℝ).Definable₁ L Q := by
    refine hD.preimage_map
      (F := fun w : Fin 1 → ℝ => Sum.elim (Pi.single i₀ (w 0)) fun _ => 0) ?_
    rintro (i | i)
    · by_cases hi : i = i₀
      · subst hi
        simpa using DefinableFun.proj L
      · simpa [hi] using L.definableFun_const _ (mem_univ _)
    · exact L.definableFun_const _ (mem_univ _)
  have h2 {s : ℝ} (hs : s ∈ Ioo (1 / 2) √(2 / 3)) : 1 ≤ 4 * s ^ 2 ∧ 3 * s ^ 2 < 2 := by
    have h3 := (Real.lt_sqrt (by linarith [hs.1])).1 hs.2
    constructor <;> nlinarith [hs.1]
  have hsqrt : √(2 / 3 : ℝ) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
  have h3 : (Q ∩ Ioo (1 / 2) √(2 / 3)).Infinite := by
    refine infinite_of_injective_forall_mem (f := fun k : ℕ => zeroAt (k + 1)) (fun k k' hk => ?_)
      fun k => ?_
    · have h4 := (zeroAt_spec (k + 1)).2.2.2.symm
      rw [show zeroAt (k + 1) = zeroAt (k' + 1) from hk, (zeroAt_spec (k' + 1)).2.2.2] at h4
      have h5 : (1 : ℝ) / ((k + 1 : ℕ) + 5) = 1 / ((k' + 1 : ℕ) + 5) := add_left_cancel h4
      simpa using h5
    · obtain ⟨h4, h5, h6, h7⟩ := zeroAt_spec (k + 1)
      have hlt : zeroAt (k + 1) < √(2 / 3) := (Real.lt_sqrt h4.le).2 (by linarith)
      refine ⟨⟨fun i => ?_, ((apply_single_eq_zero_iff hzero hφ hB i₀ h5 h6).2 ⟨k + 1, h7⟩).symm⟩,
        ?_, hlt⟩
      · by_cases hi : i = i₀
        · subst hi
          simpa using ⟨h4.le, hlt.le.trans hsqrt⟩
        · simp [hi]
      have h8 : (1 : ℝ) / ((k + 1 : ℕ) + 5) < 1 / 5 :=
        one_div_lt_one_div_of_lt (by norm_num) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
      have h9 : 1 / (1 + zeroAt (k + 1) ^ 2) < 4 / 5 := by rw [h7]; linarith
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at h9
      nlinarith
  obtain ⟨a, b, hab, hsub⟩ := (h1.isFiniteUnionOfPointsAndIntervals.inter
    (.Ioo _ _)).infinite_iff_exists_Ioo_subset.1 h3
  -- the set contains no interval, because it is countable
  have h4 : (Q ∩ Ioo (1 / 2) √(2 / 3)).Countable := by
    refine (countable_range zeroAt).mono fun s hs => ?_
    obtain ⟨k, hk⟩ := (apply_single_eq_zero_iff hzero hφ hB i₀ (h2 hs.2).1
      (h2 hs.2).2).1 hs.1.2.symm
    refine ⟨k, ?_⟩
    obtain ⟨h4, -, -, h5⟩ := zeroAt_spec k
    have hs0 : 0 < s := lt_trans (by norm_num) hs.2.1
    rw [← hk, one_div, one_div, inv_inj] at h5
    exact (pow_left_inj₀ h4.le hs0.le two_ne_zero).1 (add_left_cancel h5)
  exact hab.not_ge (Cardinal.Real.Ioo_countable_iff.1 (h4.mono hsub))

include hzero hφ hB in
/-- The integral is not definable in any o-minimal structure on the real numbers. -/
theorem not_definable_integral (hn : 1 ≤ n) {L : Language.{u, v}} [L.IsOrdered] [L.Structure ℝ]
    [L.OrderedStructure ℝ] [L.IsOMinimal ℝ] : ¬ (univ : Set ℝ).Definable L
      {v : Fin n ⊕ Unit → ℝ | v (.inr ()) = B fun i => v (.inl i)} := fun hD =>
  not_definable_integral_cube hzero hφ hB hn (by
    have h1 : L.DefinableOver (univ : Set ℝ) fun v : Fin n ⊕ Unit → ℝ =>
        ∀ i, v (.inl i) ∈ Icc (0 : ℝ) 1 := by
      have h2 (c : ℝ) : c ∈ L.dcl ℝ univ := (L.dcl ℝ).le_closure _ (mem_univ c)
      have h3 := h2 0
      have h4 := h2 1
      simp only [mem_Icc]
      fun_prop (disch := assumption)
    exact (definableOver_iff_definable.1 h1).inter hD)

include hzero hφ hB in
/-- The set of integers is definable without parameters from the integral. -/
theorem definable_int (hn : 1 ≤ n) :
    letI := realFieldWith B
    (∅ : Set ℝ).Definable₁ (realFieldLang n) (range ((↑) : ℤ → ℝ)) := by
  let := realFieldWith B
  have := orderedStructure_realFieldWith B
  have := definableField_realFieldWith B
  have hBd := definableOver_realFieldWith B
  let i₀ : Fin n := ⟨0, hn⟩
  let G : ℝ → ℝ := fun s => B (Pi.single i₀ s)
  have hG : (realFieldLang n).DefinableOver (∅ : Set ℝ) G := by
    refine hBd.comp (g := fun s : ℝ => Pi.single i₀ s) (.pi fun i => ?_)
    by_cases hi : i = i₀
    · subst hi
      simpa using DefinableOver.id
    · simpa [hi] using DefinableOver.zero
  -- the numbers `k + 5`
  let K : Set ℝ := {r | ∃ s : ℝ, 0 < s ∧ 1 ≤ 4 * s ^ 2 ∧ 3 * s ^ 2 < 2 ∧ G s = 0 ∧
    r * (1 / (1 + s ^ 2) - 3 / 5) = 1}
  have hK (r : ℝ) : r ∈ K ↔ ∃ k : ℕ, r = k + 5 := by
    simp only [K, G, mem_ofPred_eq]
    constructor
    · rintro ⟨s, -, h1, h2, h3, h4⟩
      obtain ⟨k, hk⟩ := (apply_single_eq_zero_iff hzero hφ hB i₀ h1 h2).1 h3
      refine ⟨k, ?_⟩
      rw [hk, add_sub_cancel_left, mul_one_div, div_eq_one_iff_eq (by positivity)] at h4
      exact h4
    · rintro ⟨k, rfl⟩
      obtain ⟨h4, h5, h6, h7⟩ := zeroAt_spec k
      refine ⟨zeroAt k, h4, h5, h6, (apply_single_eq_zero_iff hzero hφ hB i₀ h5 h6).2 ⟨k, h7⟩, ?_⟩
      rw [h7, add_sub_cancel_left, mul_one_div, div_self (by positivity)]
  have hZ : range ((↑) : ℤ → ℝ) = {z : ℝ | z + 5 ∈ K ∨ 5 - z ∈ K} := by
    ext z
    simp only [hK, mem_ofPred_eq, mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
      · exact .inl ⟨m, by push_cast; ring⟩
      · exact .inr ⟨m, by push_cast; ring⟩
    · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
      · exact ⟨m, by push_cast; linarith⟩
      · exact ⟨-m, by push_cast; linarith⟩
  rw [hZ]
  have hnum (k : ℕ) : (k : ℝ) ∈ (realFieldLang n).dcl ℝ ∅ := by
    refine DefinableOver.mem_dcl ?_
    induction k with
    | zero => simpa using DefinableOver.zero
    | succ k ih => simpa using ih.add DefinableOver.one
  have h2 : (2 : ℝ) ∈ (realFieldLang n).dcl ℝ ∅ := hnum 2
  have h3 : (3 : ℝ) ∈ (realFieldLang n).dcl ℝ ∅ := hnum 3
  have h4 : (4 : ℝ) ∈ (realFieldLang n).dcl ℝ ∅ := hnum 4
  have h5 : (5 : ℝ) ∈ (realFieldLang n).dcl ℝ ∅ := hnum 5
  have hKd : (realFieldLang n).DefinableOver (∅ : Set ℝ) fun r : ℝ => r ∈ K := by
    simp only [K, mem_ofPred_eq, pow_two]
    fun_prop (disch := assumption)
  refine definableOver_iff_definable₁.1 (((hKd.comp ?_).or (hKd.comp ?_)) :
    (realFieldLang n).DefinableOver (∅ : Set ℝ) fun z : ℝ => z + 5 ∈ K ∨ 5 - z ∈ K) <;>
  fun_prop (disch := assumption)

end Integral

/-- **Theorem 1.3.** There is a smooth function `h` with the following properties. The structure
`(ℝ, ≤, +, ·, h)`, where `h` is restricted to `[0, 1]`, is o-minimal and polynomially bounded. For
every `n ≥ 1` the function

    B x = ∫ t in 0..1, h (1 / (1 + x₁² + ... + xₙ² + t²))

on `ℝⁿ` is not definable in any o-minimal structure on the real numbers, even with parameters. The
set of integers is definable without parameters in `(ℝ, ≤, +, ·, B)`. -/
theorem exists_smooth_counterexample :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
      (letI := realFieldWith (onUnit h);
        (realFieldLang 1).IsOMinimal ℝ ∧ (realFieldLang 1).IsPolynomiallyBounded) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ B : (Fin n → ℝ) → ℝ,
        (∀ x, B x = ∫ t in (0 : ℝ)..1, h (1 / (1 + ∑ i, x i ^ 2 + t ^ 2))) →
        (∀ (L : Language.{u, v}) [L.IsOrdered] [L.Structure ℝ] [L.OrderedStructure ℝ],
          L.IsOMinimal ℝ → ¬ (univ : Set ℝ).Definable L {v : Fin n ⊕ Unit → ℝ |
            v (.inr ()) = B fun i => v (.inl i)}) ∧
        letI := realFieldWith B
        (∅ : Set ℝ).Definable₁ (realFieldLang n) (range ((↑) : ℤ → ℝ)) := by
  obtain ⟨φ, hφ, hzero⟩ := exists_smooth_zeros
  obtain ⟨h, hh, hgen, hhφ⟩ := exists_generic_integral_eq (c := 3 / 5) (d := 4 / 5) (by norm_num)
    (by norm_num) (by norm_num) hφ
  refine ⟨h, hh, GenericJets.isOMinimal_isPolynomiallyBounded_indicator hh hgen,
    fun n hn B hB => ⟨fun L _ _ _ _ => not_definable_integral hzero hhφ hB hn,
      definable_int hzero hhφ hB hn⟩⟩

/-- **The original question.** There are an o-minimal structure `L` on the real numbers that expands
the field of real numbers and a continuous function `f : ℝ × ℝ → ℝ`, definable in it without
parameters, such that the function `x ↦ ∫ t in 0..1, f x t` on `[0, 1]` is not definable in any
o-minimal structure on the ordered set of real numbers, even with parameters. Here `L` is the
structure of Theorem 1.3, and `f x t = h (1 / (1 + x ^ 2 + t ^ 2))`. -/
theorem exists_counterexample_square :
    ∃ (L : Language.{0, 0}) (_ : L.IsOrdered) (_ : L.Structure ℝ) (_ : L.OrderedStructure ℝ)
      (f : ℝ → ℝ → ℝ),
      L.IsOMinimal ℝ ∧
      (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 + v 1 = v 2} ∧
      (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 * v 1 = v 2} ∧
      Continuous (Function.uncurry f) ∧
      (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 2 = f (v 0) (v 1)} ∧
      ∀ (L' : Language.{u, v}) [L'.IsOrdered] [L'.Structure ℝ] [L'.OrderedStructure ℝ],
        L'.IsOMinimal ℝ → ¬ (univ : Set ℝ).Definable L' {v : Fin 2 → ℝ |
          v 0 ∈ Icc (0 : ℝ) 1 ∧ v 1 = ∫ t in (0 : ℝ)..1, f (v 0) t} := by
  obtain ⟨φ, hφ, hzero⟩ := exists_smooth_zeros
  obtain ⟨h, hh, hgen, hhφ⟩ := exists_generic_integral_eq (c := 3 / 5) (d := 4 / 5) (by norm_num)
    (by norm_num) (by norm_num) hφ
  let := realFieldWith (onUnit h)
  have := orderedStructure_realFieldWith (onUnit h)
  have := definableField_realFieldWith (onUnit h)
  have hpos (x t : ℝ) : 0 < 1 + x ^ 2 + t ^ 2 := by positivity
  refine ⟨realFieldLang 1, inferInstance, realFieldWith (onUnit h), inferInstance,
    fun x t => h (1 / (1 + x ^ 2 + t ^ 2)),
    (GenericJets.isOMinimal_isPolynomiallyBounded_indicator hh hgen).1,
    definableOver_iff_definable.1 (by fun_prop), definableOver_iff_definable.1 (by fun_prop),
    ?_, ?_, fun L' _ _ _ hL' hD => ?_⟩
  · exact hh.continuous.comp (continuous_const.div (by fun_prop) fun p => (hpos p.1 p.2).ne')
  · -- the argument of `h` is in `[0, 1]`
    have h1 (x t : ℝ) : h (1 / (1 + x ^ 2 + t ^ 2)) =
        onUnit h fun _ => 1 / (1 + x * x + t * t) := by
      have h2 : 1 / (1 + x ^ 2 + t ^ 2) ∈ Icc (0 : ℝ) 1 :=
        ⟨(div_pos one_pos (hpos x t)).le, (div_le_one (hpos x t)).2 (by nlinarith)⟩
      rw [onUnit, ← pow_two, ← pow_two, indicator_of_mem h2]
    have h2 := definableOver_realFieldWith (onUnit h)
    simp only [h1]
    refine definableOver_iff_definable.1 (DefinableOver.eq (by fun_prop) (h2.comp
      (g := fun v : Fin 3 → ℝ => fun _ : Fin 1 => 1 / (1 + v 0 * v 0 + v 1 * v 1)) ?_))
    fun_prop
  · refine not_definable_integral_cube (n := 1) (L := L') hzero hhφ (fun _ => rfl) le_rfl ?_
    have h1 := hD.preimage_comp (![.inl 0, .inr ()] : Fin 2 → Fin 1 ⊕ Unit)
    refine Eq.mp (congrArg _ (Set.ext fun v => ?_)) h1
    simp [Fin.forall_fin_one]

end P0069
