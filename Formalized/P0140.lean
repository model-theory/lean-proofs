module

public import Formalized.P0140.Definable
public import Formalized.P0140.ErrorBound
public import Formalized.P0140.Classical

/-!
# P0140: randomly generically stable Keisler measures are generically stable

Let `T` be a complete theory in classical or continuous logic, let `U` be a monster model of `T`,
and let `M` be a small elementary submodel of `U`. A global Keisler measure `μ` is *randomly
generically stable* over `M` if, for some atomless probability space `Ω`, there is a type over a
monster model of the randomization `Tᴿ` that extends `μ` and is generically stable over `M^Ω`. This
notion was introduced by K. Khanaki (*Keisler measures and generically stable random types*,
arXiv:2605.15870, Definition 3.1). Question 3.9 of that paper asks whether the canonical extension
of such a measure is always generically stable, too. By a theorem of G. Conant, K. Gannon and
J. E. Hanson (*Generically stable Keisler measures*, arXiv:2608.24605, Theorem 1.1), this means that
`μ` itself is generically stable over `M`, that is, a *frequency interpretation measure* over `M`.
In this form the question is Question 6.5 of the second paper, and we consider it in this form.

The answer is yes: this is `P0140.isFim_of_isRandomlyGenericallyStable`. The conclusion contains
that `μ` is definable over `M`, which is not assumed, and that the expected error of a random sample
tends to zero. The theorem `P0140.isFimOriginal_of_isRandomlyGenericallyStable` gives the conclusion
in the form of the original definition, with formulas over `M` whose realizations approximate `μ`
uniformly. The two forms are equivalent by `P0140.isFim_iff`. For classical theories,
`P0140.isFimClassical_of_isRandomlyGenericallyStable` states the result with classical formulas.

## Definitions

The definitions are in the folder `Formalized.Common.ContinuousLogic`, and in the files
`Formalized.P0140.Defs`, `Formalized.P0140.Original` and `Formalized.P0140.Classical`.

* `ContinuousLogic.Structure`, `ContinuousLogic.Formula`: the structures and the formulas of
  continuous logic. The formulas have real values. The theory `T` is not mentioned: it is the theory
  of `U`.
* `ContinuousLogic.IsMonster L κ U`: the structure `U` is `κ`-saturated and strongly
  `κ`-homogeneous. The small sets are those with fewer than `κ` elements.
* `ContinuousLogic.KeislerMeasure L U x`: the regular Borel probability measures on the space of the
  global types in the finite tuple `x` of variables.
* `ContinuousLogic.KeislerMeasure.IsFim μ M`, `P0140.IsFimOriginal μ M`: the two forms of the
  definition of frequency interpretation measures. Both contain that `μ` is definable over `M`.
* `ContinuousLogic.RandomElement P U`: the structure `U^Ω` of the measurable maps with finitely many
  values, in the language with a relation symbol `𝔼[φ]` for every formula `φ`.
* `ContinuousLogic.GlobalType.IsGenericallyStable p A`: the global type `p` is invariant over `A`,
  and the types of the elements of every Morley sequence in `p` over `A` converge to `p`.
* `P0140.IsRandomlyGenericallyStable μ M`: the measure `μ` is randomly generically stable over `M`.

A structure of classical logic is regarded as a structure of continuous logic whose relations, among
them the equality relation, have the values `0` and `1`. Then all formulas of classical logic are
formulas of continuous logic, and conversely the formulas of continuous logic have only finitely
many values, which are described by classical formulas
(`Formalized.Common.ContinuousLogic.Classical`). So the expected value `𝔼[φ]` of such a formula is a
linear combination of the probabilities of finitely many classical formulas. In
`P0140.IsFimClassical` the original definition of frequency interpretation measures is stated with
classical formulas.

The theorem is more general than the question in three points. The set `M` can be any small subset
of `U`. It is not used that the probability space has no atoms. And it suffices that the monster
model of the randomization is saturated (`P0140.isFim_of_isGenericallyStable`).

## Differences from the paper

The paper on P0140 is *Randomly generically stable Keisler measures are generically stable*. The
formalization differs from it in the following points.

* All structures have only one sort, whereas the paper admits theories with several sorts. No metric
  is singled out, and the formulas have real values instead of values in `[0, 1]` (see
  `Formalized.Common.ContinuousLogic.Basic`).
* The structure `U^Ω` is not completed, and it has no second sort for random variables. The file
  `Formalized.Common.ContinuousLogic.Randomization` explains why this makes no difference.
* The monster models are given. It is a standard fact that every structure has an elementary map to
  a monster model. For continuous logic, and so for the randomization, this is not proved here.
* The theorem of Conant, Gannon and Hanson, by which a frequency interpretation measure has a
  generically stable canonical extension, is not formalized. It is needed to pass from
  `P0140.isFim_of_isRandomlyGenericallyStable` to the original form of the question of Khanaki.
* The paper has two consequences, for Morley products and for dependent measures, and a second main
  theorem, which characterizes generically stable measures by order patterns. They are not
  formalized.

## The proof

Let `p` be a type over the monster model `𝒞` of the randomization that extends `μ` and is
generically stable over `M^Ω`.

1. (`Formalized.Common.ContinuousLogic.GenericallyStable`) Long Morley sequences in `p` approximate
   `p` uniformly: for every formula `Φ(x, z)` and every `ε > 0` there is a number `n₀` such that the
   average of `Φ(a i, c)` over at least `n₀` indices `i` differs from the value of `Φ(x, c)` at `p`
   by at most `ε`, for every Morley sequence `(a i)` and every tuple `c` in `𝒞`. This follows from
   the definition by compactness.
2. (`Formalized.Common.ContinuousLogic.Samples`) By elementarity, finitely many elements of a Morley
   sequence can be replaced by random elements of `U` with finitely many values.
3. (`Formalized.P0140.Cells`) These random elements have only finitely many values. So they give a
   partition of the probability space into finitely many events, the *cells*, on which all of them
   are constant. For every cell, the type `p` determines a conditional expected value. So `μ` is a
   convex combination of means `ν s`, one for each cell. If we apply step 1 to the formulas
   `𝔼[σ(w) φ(x, y)]`, where the random variable `σ(w)` can take the values `1` and `-1`, then we see
   that for most cells `s` the mean `ν s` is approximated uniformly by the average over finitely
   many points of `U`.
4. (`Formalized.P0140.Sampling`) The same holds for the formulas that arise if one replaces one
   variable in `sup_y |∑ i ≤ k, φ(x i, y) - ∑ i > k, φ(x i, y)|`. We replace the variables `x i` one
   after the other, and we see that random samples of length `k` from `ν s` approximate `ν s`, for
   most cells `s`. This uses the usual symmetrization.
5. (`Formalized.P0140.Mixture`) A random sample from a convex combination is a random mixture of
   samples from the single means, where the numbers of elements are close to their expected values.
   So the expected error of long samples from `μ` is small.
6. (`Formalized.P0140.Definable`) By step 3, the function `b ↦ μ(φ(x, b))` is a uniform limit of
   formulas over `U`. It is invariant under the automorphisms of `U` that fix `M`, since they act on
   the random elements of `U`. So it is a uniform limit of formulas over `M`.
7. (`Formalized.P0140.Link`) Therefore the Morley powers of `μ` are defined, and they agree with the
   powers of the convex combination in step 3.

A *mean* is a finitely additive probability measure on the set of the tuples from `U`
(`Formalized.P0140.Mean`). Means have the advantage that all bounded functions can be integrated, so
that no question of measurability arises.

The proof in the paper has the same idea, but there the cells give Keisler measures instead of
means, and the Morley powers of these measures are compared with the Morley powers of `p`. Here
step 4 takes the place of this comparison. Step 5 corresponds to the estimate for convex
combinations in the paper. As in the paper, the random signs in step 3 are taken from the proof of
Theorem 3.4 in *Generically stable Keisler measures* by Conant, Gannon and Hanson.
-/

public section

open FirstOrder Set Filter Topology MeasureTheory Cardinal ContinuousLogic

universe u v w w₁ w₂

namespace P0140

variable {L : Language.{u, v}} {U : Type w} [Structure L U] [Nonempty U] {x : Type} [Finite x]
  {κ : Cardinal.{w}} {M : Set U} {μ : KeislerMeasure L U x}

omit [Finite x] in
/-- If `μ` has the same values as the mean `m` at all formulas, then the error of a sample is a
multiple of the norm of a sum of vectors. -/
theorem sampleError_eq {m : Mean (x → U)} {e : ℕ} {φ : Formula L (x ⊕ Fin e)}
    (hm : ∀ b : Fin e → U, μ.eval φ b = m fun a => φ.realize (Sum.elim a b)) {n : ℕ} (hn : 0 < n)
    (a : Fin n → x → U) :
    μ.sampleError φ n a = (n : ℝ)⁻¹ * ‖∑ i, (row φ (a i) - meanRow φ m)‖ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [KeislerMeasure.sampleError, lp.norm_eq_ciSup, Real.mul_iSup_of_nonneg (inv_pos.2 hn').le]
  refine iSup_congr fun b => ?_
  rw [Real.norm_eq_abs, ← abs_of_pos (inv_pos.2 hn'), ← abs_mul, abs_of_pos (inv_pos.2 hn')]
  congr 1
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [FunLike.coe_sub, Pi.sub_apply, row_apply, meanRow_apply, hm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub, inv_mul_cancel_left₀ hn'.ne']

/-- Let `𝒞` be a saturated elementary extension of the structure of the random elements of a monster
model `U`. If a global type over `𝒞` extends the measure `μ` and is generically stable over the set
of the random elements with values in the small set `M`, then `μ` is a frequency interpretation
measure over `M`. -/
theorem isFim_of_isGenericallyStable {Ω : Type w₁} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒞 : Type w₂} [Structure (randomization L) 𝒞] [Nonempty 𝒞]
    {j : RandomElement P U → 𝒞} {p : GlobalType (randomization L) 𝒞 x} {κ' : Cardinal.{w₂}}
    (hU : IsMonster L κ U) (hκ : ℵ₀ ≤ κ) (hM : #M < κ)
    (h𝒞 : IsSaturated (randomization L) κ' 𝒞) (hκ' : ℵ₀ ≤ κ')
    (hj : IsElementary (randomization L) j) (hA : #(j '' randomElements P M) < κ')
    (hext : Extends j p μ) (hp : p.IsGenericallyStable (j '' randomElements P M)) :
    μ.IsFim M := by
  obtain ⟨size, hsize⟩ := exists_cells h𝒞 hκ' hj hA (image_subset_range _ _) hp
  have hdef := isDefinable hU hκ hM hj hext hp.1 hsize
  refine ⟨hdef, fun e φ => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, D, hm, hD⟩ := exists_mean_error_le hsize φ (half_pos hε)
  have hm' : ∀ {η : Type} [Finite η] (ψ : Formula L (x ⊕ η)) (b : η → U),
      μ.eval ψ b = m fun a => ψ.realize (Sum.elim a b) := by
    intro η _ ψ b
    obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin η
    have h1 := (hext n (ψ.relabel (Sum.map id f)) (b ∘ f.symm)).symm.trans (hm _ _)
    simpa [μ.eval_relabel, Sum.elim_comp_map, Function.comp_assoc] using h1
  have h1 : Tendsto (fun n : ℕ => D * (1 / (n : ℝ) + (√n)⁻¹)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (tendsto_one_div_atTop_nhds_zero_nat.add h2).const_mul D
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h1) (ε / 2) (half_pos hε)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have h2 := hN n (by omega)
  rw [morleyPow_eq_pow hm' hdef (isPredicate_sampleError hdef φ n)]
  simp only [funext (sampleError_eq (hm' φ) hn0), Mean.map_const_mul]
  rw [Real.dist_eq, sub_zero] at h2 ⊢
  obtain ⟨C, hC⟩ := φ.exists_abs_realize_le (N := U)
  have h3 : 0 ≤ m.pow n fun a => ‖∑ i, (row φ (a i) - meanRow φ m)‖ :=
    (m.pow n).nonneg' _ ⟨n * (C + ‖meanRow φ m‖), fun a =>
      Mean.norm_sum_le_mul (h := fun a => row φ a - meanRow φ m) (fun a =>
        (norm_sub_le _ _).trans (add_le_add_left (norm_row_le hC a) _)) a⟩ fun _ => norm_nonneg _
  rw [abs_of_nonneg (mul_nonneg (inv_pos.2 hn').le h3)]
  calc (n : ℝ)⁻¹ * m.pow n (fun a => ‖∑ i, (row φ (a i) - meanRow φ m)‖)
      ≤ (n : ℝ)⁻¹ * (ε / 2 * n + D * (1 + √n)) :=
        mul_le_mul_of_nonneg_left (hD n) (inv_pos.2 hn').le
    _ = ε / 2 + D * (1 / (n : ℝ) + (√n)⁻¹) := by
        have h4 : (n : ℝ)⁻¹ * √n = (√n)⁻¹ := by
          rw [inv_mul_eq_div, Real.sqrt_div_self', one_div]
        rw [mul_add, mul_comm (ε / 2), inv_mul_cancel_left₀ hn'.ne', mul_left_comm, mul_add, h4,
          mul_one, one_div]
    _ < ε := by linarith [(abs_lt.1 h2).2]

/-- **Randomly generically stable measures are generically stable.** Let `U` be a monster model, and
let `M` be a small subset of `U`. If a global Keisler measure `μ` is randomly generically stable
over `M`, then `μ` is definable over `M`, and it is a frequency interpretation measure over `M`: the
expected error of a random sample tends to zero. -/
theorem isFim_of_isRandomlyGenericallyStable (hU : IsMonster L κ U) (hκ : ℵ₀ ≤ κ) (hM : #M < κ)
    (hμ : IsRandomlyGenericallyStable.{u, v, w, w₁, w₂} μ M) : μ.IsFim M := by
  obtain ⟨Ω, _, P, _, 𝒞, _, _, κ', j, p, -, hκ', h𝒞, hj, hA, hext, hp⟩ := hμ
  exact isFim_of_isGenericallyStable hU hκ hM h𝒞.isSaturated hκ' hj hA hext hp

/-- **Randomly generically stable measures are generically stable**, with the original definition of
frequency interpretation measures: for every formula `φ(x, y)` there are formulas `θₙ(x₁, …, xₙ)`
over `M` such that `μ⁽ⁿ⁾(θₙ)` tends to `1`, and such that the realizations of `θₙ` for large `n`
approximate `μ` uniformly at the formulas `φ(x, b)`. -/
theorem isFimOriginal_of_isRandomlyGenericallyStable (hU : IsMonster L κ U) (hκ : ℵ₀ ≤ κ)
    (hM : #M < κ) (hμ : IsRandomlyGenericallyStable.{u, v, w, w₁, w₂} μ M) : IsFimOriginal μ M :=
  isFim_iff.1 (isFim_of_isRandomlyGenericallyStable hU hκ hM hμ)

/-- **Randomly generically stable measures are generically stable**, for classical logic. Let `U` be
a monster model of a classical theory, and let `M` be a small subset of `U`. If a global Keisler
measure `μ` is randomly generically stable over `M`, then `μ` is a frequency interpretation measure
over `M`. Here the definition of frequency interpretation measures is stated with classical
formulas. -/
theorem isFimClassical_of_isRandomlyGenericallyStable {L : Language.{u, v}} {U : Type w}
    [L.Structure U] [Nonempty U] {κ : Cardinal.{w}} {M : Set U}
    {μ : KeislerMeasure (classical L) U x} (hU : L.IsMonster κ U) (hκ : ℵ₀ ≤ κ) (hM : #M < κ)
    (hμ : IsRandomlyGenericallyStable.{u, v, w, w₁, w₂} μ M) : IsFimClassical μ M :=
  (isFimOriginal_of_isRandomlyGenericallyStable (isMonster_classical hU hκ) hκ hM hμ).isFimClassical

end P0140
