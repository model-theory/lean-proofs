module

public import Formalized.P0095.Translates
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# P0095: averages of products of translates

Let the additive group of a field `K` act on a probability space `X`, let `B` be a finite subset of
`K`, and let `f b`, for `b` in `B`, be bounded functions on `X`. For every `u` in `K` let `c u` be
an injective function on `K`. The object of this file is the limit of the averages over `l` of the
integrals of the products of the functions `f b ((l * c u b) +ᵥ x)` over `b` in `B`, where `l` is
averaged with an invariant mean and `u` goes to infinity along an ultrafilter
(`P0095.jointAvg`, `P0095.IsLimitMean`).

* `P0095.norm_jointAvg_pow_le`: the average is bounded by the averages of the cubes of translates of
  each of the functions `f b₀`.
* `P0095.exists_dual_jointAvg`: as a function of `f b₀` the average is the integral against a
  bounded function, the dual function at `b₀`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ComplexConjugate BigOperators

universe u

namespace P0095

/-- The functional `M` is an invariant mean on the bounded functions on `K`, and `L` is a limit of
`M` in the following sense: it is a mean on the bounded functions of two variables, and its value at
`a` depends only on the values of `M` at the functions `a (u, ·)` for all but finitely many `u`. -/
structure IsLimitMean {K : Type*} [AddCommGroup K] (M : (K → ℂ) → ℂ) (L : (K × K → ℂ) → ℂ) :
    Prop where
  /-- The functional `M` is a mean. -/
  isMean : IsMean M
  /-- The functional `M` is invariant under translations. -/
  shift : ∀ {a : K → ℂ}, IsBddFun a → ∀ s, M (fun l => a (l + s)) = M a
  /-- The functional `L` is a mean. -/
  isMean_prod : IsMean L
  /-- The values of `L` depend only on almost all values of `M`. -/
  congr : ∀ {a a' : K × K → ℂ}, IsBddFun a → IsBddFun a' →
    {u | M (fun l => a (u, l)) ≠ M fun l => a' (u, l)}.Finite → L a = L a'

theorem exists_isLimitMean (K : Type*) [AddCommGroup K] [Infinite K] :
    ∃ (M : (K → ℂ) → ℂ) (L : (K × K → ℂ) → ℂ), IsLimitMean M L := by
  obtain ⟨M, hM, hs⟩ := exists_isMean_invariant K
  obtain ⟨L, hL, hlim⟩ := hM.exists_ultralimit (Filter.hyperfilter K)
  refine ⟨M, L, hM, fun {a} ha s => hs a ha s, hL, fun {a a'} ha ha' h =>
    tendsto_nhds_unique (hlim a ha) ((hlim a' ha').congr' ?_)⟩
  have h₁ : ∀ᶠ u in (Filter.hyperfilter K : Filter K),
      u ∈ {u | M (fun l => a (u, l)) ≠ M fun l => a' (u, l)}ᶜ :=
    Filter.hyperfilter_le_cofinite h.compl_mem_cofinite
  exact h₁.mono fun u hu => (not_not.1 hu).symm

/-! ### Linear combinations of the entries of a tuple -/

section Lin

variable {K : Type u} [Field K]

/-- The sum of the entries of `h`, multiplied with the values of `w` at the elements of `l`. -/
def lin (w : K → K) : (l : List K) → Tup K l.length → K
  | [], _ => 0
  | b :: l, h => lin w l h.2 + w b * h.1

theorem mul_lin_sub_lin (β c : K → K) (c₀ : K) : ∀ (l : List K)
    (_ : ∀ b ∈ l, β b * (c₀ - c b) = 1) (h : Tup K l.length),
    c₀ * lin β l h - lin (fun b => β b * c b) l h = tupSum l.length h
  | [], _, _ => by
    change c₀ * 0 - 0 = (0 : K)
    ring
  | b :: l, hl, (k, h) => by
    change c₀ * (lin β l h + β b * k) - (lin (fun b => β b * c b) l h + β b * c b * k) =
      tupSum l.length h + k
    rw [← mul_lin_sub_lin β c c₀ l (fun b hb => hl b (List.mem_cons_of_mem _ hb)) h]
    linear_combination k * hl b List.mem_cons_self

/-- A product over a list `l` of bounded functions, such that the factor at `b` depends only on the
linear combination of the entries with the coefficients `β b' * (c b - c b')`, has lower complexity:
this factor does not depend on the entry that belongs to `b`. -/
theorem isLow_prod (β c : K → K) : ∀ (l : List K) (G : K → K → ℂ) (_ : ∀ b ∈ l, ∀ t, ‖G b t‖ ≤ 1),
    IsLow l.length fun h =>
      (l.map fun b => G b (c b * lin β l h - lin (fun b => β b * c b) l h)).prod
  | [], _, _ => rfl
  | b :: l, G, hG =>
    ⟨fun h => G b (c b * lin β l h - lin (fun b => β b * c b) l h),
      fun k h => (l.map fun b' => G b' (c b' * lin β l h - lin (fun b => β b * c b) l h +
        β b * k * (c b' - c b))).prod,
      fun h => hG b List.mem_cons_self _,
      fun k => isLow_prod β c l (fun b' t => G b' (t + β b * k * (c b' - c b)))
        fun b' hb' t => hG b' (List.mem_cons_of_mem _ hb') _,
      fun k h => by
        change ((b :: l).map fun b' => G b' (c b' * (lin β l h + β b * k) -
          (lin (fun b => β b * c b) l h + β b * c b * k))).prod = _
        rw [List.map_cons, List.prod_cons]
        congr 2
        · ring
        · congr 1
          funext b'
          congr 1
          ring⟩

end Lin

/-! ### Joint averages -/

section Joint

variable {K : Type u} [Field K] {X : Type*} [MeasurableSpace X] [AddAction K X]
  {μ : Measure X} {M : (K → ℂ) → ℂ} {L : (K × K → ℂ) → ℂ} {c : K → K → K} {B : Finset K}
  {f : K → X → ℂ}

/-- The limit of the averages of the integrals of the products of the functions
`f b ((l * c u b) +ᵥ x)` over `b` in `B`. The pair `p` consists of `u` and `l`. -/
noncomputable def jointAvg (L : (K × K → ℂ) → ℂ) (μ : Measure X) (c : K → K → K) (B : Finset K)
    (f : K → X → ℂ) : ℂ :=
  L fun p => ∫ x, ∏ b ∈ B, f b ((p.2 * c p.1 b) +ᵥ x) ∂μ

theorem jointAvg_eq [DecidableEq K] {b₀ : K} (hb₀ : b₀ ∈ B) :
    jointAvg L μ c B f = L fun p => ∫ x, f b₀ ((p.2 * c p.1 b₀) +ᵥ x) *
      ∏ b ∈ B.erase b₀, f b ((p.2 * c p.1 b) +ᵥ x) ∂μ := by
  unfold jointAvg
  refine congrArg L (funext fun p => integral_congr_ae (.of_forall fun x => ?_))
  exact (mul_prod_erase B (fun b => f b ((p.2 * c p.1 b) +ᵥ x)) hb₀).symm

theorem jointAvg_update [DecidableEq K] {b₀ : K} (hb₀ : b₀ ∈ B) (g : X → ℂ) :
    jointAvg L μ c B (Function.update f b₀ g) = L fun p => ∫ x, g ((p.2 * c p.1 b₀) +ᵥ x) *
      ∏ b ∈ B.erase b₀, f b ((p.2 * c p.1 b) +ᵥ x) ∂μ := by
  rw [jointAvg_eq hb₀]
  refine congrArg L (funext fun p => integral_congr_ae (.of_forall fun x => ?_))
  simp only [Function.update_self]
  congr 1
  exact prod_congr rfl fun b hb => by rw [Function.update_of_ne (ne_of_mem_erase hb)]

variable [MeasurableConstVAdd K X]

theorem bdd_prod_vadd (hf : ∀ b ∈ B, Bdd (f b)) (t : K → K) :
    Bdd fun x => ∏ b ∈ B, f b (t b +ᵥ x) :=
  Bdd.prod fun b hb => (hf b hb).vadd (t b)

variable [IsProbabilityMeasure μ]

theorem norm_jointAvg_le (hL : IsLimitMean M L) (hf : ∀ b ∈ B, Bdd (f b)) :
    ‖jointAvg L μ c B f‖ ≤ 1 :=
  hL.isMean_prod.norm_le fun p =>
    (bdd_prod_vadd hf fun b => p.2 * c p.1 b).norm_integral_le

variable [VAddInvariantMeasure K X μ]

/-- The joint average does not change if `l` is translated by `s u` and `x` is translated by
`-t u`. -/
theorem jointAvg_eq_shift (hL : IsLimitMean M L) (hf : ∀ b ∈ B, Bdd (f b)) (s t : K → K) :
    jointAvg L μ c B f = L fun p => ∫ x, ∏ b ∈ B,
      f b ((c p.1 b * s p.1 - t p.1) +ᵥ ((p.2 * c p.1 b) +ᵥ x)) ∂μ := by
  have hb₁ : IsBddFun fun p : K × K => ∫ x, ∏ b ∈ B, f b ((p.2 * c p.1 b) +ᵥ x) ∂μ :=
    ⟨1, fun p => (bdd_prod_vadd hf fun b => p.2 * c p.1 b).norm_integral_le⟩
  have hb₂ : IsBddFun fun p : K × K => ∫ x, ∏ b ∈ B,
      f b ((c p.1 b * s p.1 - t p.1) +ᵥ ((p.2 * c p.1 b) +ᵥ x)) ∂μ :=
    ⟨1, fun p => (Bdd.prod fun b hb =>
      ((hf b hb).vadd (c p.1 b * s p.1 - t p.1)).vadd (p.2 * c p.1 b)).norm_integral_le⟩
  refine hL.congr hb₁ hb₂ (Set.finite_empty.subset fun u hu => hu ?_)
  have h₁ := hL.shift (a := fun l => ∫ x, ∏ b ∈ B, f b ((l * c u b) +ᵥ x) ∂μ)
    ⟨1, fun l => (bdd_prod_vadd hf fun b => l * c u b).norm_integral_le⟩ (s u)
  refine h₁.symm.trans (congrArg M (funext fun l => ?_))
  rw [← integral_vadd_eq_self (fun x => ∏ b ∈ B, f b (((l + s u) * c u b) +ᵥ x))
    (g := -t u)]
  refine integral_congr_ae (.of_forall fun x => prod_congr rfl fun b _ => ?_)
  rw [vadd_vadd, vadd_vadd]
  exact congrArg (fun k => f b (k +ᵥ x)) (by ring)

/-- The joint average is bounded by the averages of the cubes of translates of one of the functions
over an arbitrary box. The number of variables is the number of the other functions. -/
theorem norm_jointAvg_pow_le [DecidableEq K] (hL : IsLimitMean M L)
    (hc : ∀ u, Function.Injective (c u)) {b₀ : K} (hb₀ : b₀ ∈ B) (hf : ∀ b ∈ B, Bdd (f b))
    {l : List K} (hl : (B.erase b₀).toList = l) (hl₀ : l ≠ []) {H : Finset (Tup K l.length)}
    (hH : IsBox l.length H) :
    ‖jointAvg L μ c B f‖ ^ 2 ^ (l.length + 1) ≤ boxAvg μ l.length (f b₀) H := by
  have hmem : ∀ b ∈ l, b ∈ B ∧ b ≠ b₀ := fun b hb => by
    rw [← hl, mem_toList, mem_erase] at hb
    exact ⟨hb.2, hb.1⟩
  have hf₀ := hf b₀ hb₀
  -- the translations that remove the variable of `b` from the factor at `b`
  let β : K → K → K := fun u b => (c u b₀ - c u b)⁻¹
  let s : Tup K l.length → K → K := fun h u => lin (β u) l h
  let t : Tup K l.length → K → K := fun h u => lin (fun b => β u b * c u b) l h
  have hβ : ∀ u, ∀ b ∈ l, β u b * (c u b₀ - c u b) = 1 := fun u b hb =>
    inv_mul_cancel₀ (sub_ne_zero.2 fun h => (hmem b hb).2 (hc u h).symm)
  have hst : ∀ h u, c u b₀ * s h u - t h u = tupSum l.length h := fun h u =>
    mul_lin_sub_lin (β u) (c u) (c u b₀) l (hβ u) h
  let A : K × K → X → Tup K l.length → ℂ := fun p x h =>
    f b₀ (tupSum l.length h +ᵥ ((p.2 * c p.1 b₀) +ᵥ x))
  let ψ : K × K → X → Tup K l.length → ℂ := fun p x h =>
    (l.map fun b => f b ((c p.1 b * s h p.1 - t h p.1) +ᵥ ((p.2 * c p.1 b) +ᵥ x))).prod
  have hψ' : ∀ p x h, ψ p x h = ∏ b ∈ B.erase b₀,
      f b ((c p.1 b * s h p.1 - t h p.1) +ᵥ ((p.2 * c p.1 b) +ᵥ x)) := fun p x h => by
    simp only [ψ]
    rw [← hl]
    exact prod_map_toList _ _
  have hA : ∀ p h, Bdd fun x => A p x h := fun p h => (hf₀.vadd _).vadd _
  have hψ : ∀ p h, Bdd fun x => ψ p x h := fun p h => by
    simp only [hψ']
    exact Bdd.prod fun b hb => ((hf b (mem_of_mem_erase hb)).vadd _).vadd _
  have hlow : ∀ p x, IsLow l.length (ψ p x) := fun p x =>
    isLow_prod (β p.1) (c p.1) l (fun b t => f b (t +ᵥ ((p.2 * c p.1 b) +ᵥ x)))
      fun b hb t => (hf b (hmem b hb).1).norm_le _
  have hcube : ∀ p h h', Bdd fun x => cube l.length (A p x) h h' := fun p h h' =>
    Bdd.cube (hA p) h h'
  have h₁ : ∀ h, jointAvg L μ c B f = L fun p => ∫ x, A p x h * ψ p x h ∂μ := fun h => by
    rw [jointAvg_eq_shift hL hf (s h) (t h)]
    refine congrArg L (funext fun p => integral_congr_ae (.of_forall fun x => ?_))
    simp only [hψ', A]
    rw [← mul_prod_erase B _ hb₀, hst]
  have h₂ : jointAvg L μ c B f = L fun p => ∫ x, 𝔼 h ∈ H, A p x h * ψ p x h ∂μ := by
    have e : ∀ p, ∫ x, 𝔼 h ∈ H, A p x h * ψ p x h ∂μ = 𝔼 h ∈ H, ∫ x, A p x h * ψ p x h ∂μ :=
      fun p => integral_expect H fun h _ => ((hA p h).mul (hψ p h)).integrable
    simp only [e]
    rw [hL.isMean_prod.expect fun h _ =>
      ⟨1, fun p => ((hA p h).mul (hψ p h)).norm_integral_le⟩,
      expect_congr rfl fun h _ => (h₁ h).symm, expect_const hH.nonempty]
  have h₃ : (L fun p => ∫ x, 𝔼 h ∈ H, 𝔼 h' ∈ H, cube l.length (A p x) h h' ∂μ) =
      𝔼 h ∈ H, 𝔼 h' ∈ H, ∫ x, cubeOf l.length (f b₀) h h' x ∂μ := by
    have e : ∀ p : K × K, ∫ x, 𝔼 h ∈ H, 𝔼 h' ∈ H, cube l.length (A p x) h h' ∂μ =
        𝔼 h ∈ H, 𝔼 h' ∈ H, ∫ x, cubeOf l.length (f b₀) h h' x ∂μ := fun p => by
      rw [integral_expect H fun h _ => (Bdd.expect H fun h' _ => hcube p h h').integrable]
      refine expect_congr rfl fun h _ => ?_
      rw [integral_expect H fun h' _ => (hcube p h h').integrable]
      refine expect_congr rfl fun h' _ => ?_
      exact integral_vadd_eq_self (cubeOf l.length (f b₀) h h') (g := p.2 * c p.1 b₀)
    simp only [e]
    exact hL.isMean_prod.const _
  have h₄ := hL.isMean_prod.norm_integral_pow_le (μ := μ)
    (fun p => Bdd.expect H fun h _ => (hA p h).mul (hψ p h))
    (fun p => Bdd.expect H fun h _ => Bdd.expect H fun h' _ => hcube p h h') l.length fun p x =>
      norm_expect_mul_pow_le (List.length_pos_iff.2 hl₀).ne' hH (A p x) (hlow p x)
  rw [← h₂, h₃] at h₄
  calc ‖jointAvg L μ c B f‖ ^ 2 ^ (l.length + 1)
      = (‖jointAvg L μ c B f‖ ^ 2 ^ l.length) ^ 2 := by rw [pow_succ, pow_mul]
    _ ≤ (𝔼 h ∈ H, 𝔼 h' ∈ H, ‖∫ x, cubeOf l.length (f b₀) h h' x ∂μ‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (h₄.trans ((Complex.re_le_norm _).trans
        ((norm_expect_le _ _).trans (expect_le_expect fun h _ => norm_expect_le _ _)))) 2
    _ ≤ 𝔼 h ∈ H, (𝔼 h' ∈ H, ‖∫ x, cubeOf l.length (f b₀) h h' x ∂μ‖) ^ 2 := sq_expect_le H _
    _ ≤ boxAvg μ l.length (f b₀) H := expect_le_expect fun h _ => sq_expect_le H _

/-- **The dual function.** Let `b₀` be an element of `B`. As a function of the factor at `b₀` the
joint average is the integral against a bounded function `F`, which depends on the other factors.
The translates of `F` belong to the translates of the other factors. -/
theorem exists_dual_jointAvg [DecidableEq K] (hL : IsLimitMean M L) {b₀ : K} (hb₀ : b₀ ∈ B)
    (hf : ∀ b ∈ B, Bdd (f b)) : ∃ F : X → ℂ, Bdd F ∧ ∀ (t : K) (g : X → ℂ), Bdd g →
      ∫ x, F (t +ᵥ x) * g x ∂μ =
        jointAvg L μ c B (Function.update (fun b x => f b (t +ᵥ x)) b₀ g) := by
  have hf' : ∀ b ∈ B.erase b₀, Bdd (f b) := fun b hb => hf b (mem_of_mem_erase hb)
  let Q : K × K → X → ℂ := fun p x =>
    ∏ b ∈ B.erase b₀, f b ((p.2 * c p.1 b - p.2 * c p.1 b₀) +ᵥ x)
  obtain ⟨F, hF, hFQ⟩ := exists_dual (μ := μ) hL.isMean_prod (Q := Q)
    fun p => bdd_prod_vadd hf' fun b => p.2 * c p.1 b - p.2 * c p.1 b₀
  refine ⟨F, hF, fun t g hg => ?_⟩
  rw [jointAvg_update hb₀, ← integral_vadd_eq_self (fun x => F (t +ᵥ x) * g x) (g := -t)]
  have h₁ : ∫ x, F (t +ᵥ (-t +ᵥ x)) * g (-t +ᵥ x) ∂μ = ∫ x, g (-t +ᵥ x) * F x ∂μ :=
    integral_congr_ae (.of_forall fun x => by
      change F (t +ᵥ (-t +ᵥ x)) * g (-t +ᵥ x) = _
      rw [vadd_neg_vadd, mul_comm])
  rw [h₁, hFQ _ (hg.vadd (-t))]
  refine congrArg L (funext fun p => ?_)
  rw [← integral_vadd_eq_self (fun x => g (-t +ᵥ x) * Q p x) (g := t + p.2 * c p.1 b₀)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change g (-t +ᵥ ((t + p.2 * c p.1 b₀) +ᵥ x)) * Q p ((t + p.2 * c p.1 b₀) +ᵥ x) = _
  congr 1
  · rw [add_vadd, neg_vadd_vadd]
  · refine prod_congr rfl fun b _ => ?_
    rw [vadd_vadd, vadd_vadd]
    exact congrArg (fun k => f b (k +ᵥ x)) (by ring)

end Joint

end P0095
