module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# P0095: averages of rank-one operators and common eigenvectors

Let `U` be a unitary representation of a commutative group `K` on a complex Hilbert space `H`, and
let `v` be a vector of norm at most one. For finitely supported weights `c` on `K` let `A c` be the
average, with these weights, of the rank-one operators `x ↦ ⟪U k v, x⟫ • U k v`. The square of the
Hilbert-Schmidt norm of `A c` is the average of the numbers `‖⟪U k v, U l v⟫‖ ^ 2`, taken with the
weights `c k * c l`. Let `δ` be the greatest lower bound of these squares for all weights `c`. The
main result, `P0095.RankOne.exists_eigenvector_ge`, says that, if `δ` is positive, there is a common
eigenvector `φ` of the operators `U k` with `‖φ‖ = 1` and `δ ≤ ‖⟪φ, v⟫‖ ^ 2`.

The proof is the following. The Hilbert-Schmidt norm belongs to an inner product. By the
parallelogram law the operators `A c` converge in norm if their Hilbert-Schmidt norms tend to the
greatest lower bound, and the limit `A` does not depend on the weights. Hence `A` commutes with the
representation. It is compact and positive, and `δ ≤ ‖A‖`, because the square of the Hilbert-Schmidt
norm of `A c` is at most the operator norm of `A c`. The eigenspace of `A` for the largest
eigenvalue `‖A‖` has finite dimension and is invariant under the commuting operators `U k`, so it
contains a common eigenvector `φ` of norm one, and `‖A‖ = ⟪φ, A φ⟫ = ‖⟪φ, v⟫‖ ^ 2`.

The Hilbert-Schmidt norm is written as the norm of a tensor in `H ⊗ H`. For this one needs a
conjugation of the space, a map `J` with `⟪J x, J y⟫ = ⟪y, x⟫`; on a space of square integrable
functions this is the complex conjugation.

The second result, `P0095.RankOne.norm_tens_average_le`, compares the average over a finite set that
is almost invariant under translations with the average for arbitrary weights.
-/

@[expose] public section

open Filter Topology TensorProduct Module
open scoped InnerProductSpace ComplexOrder ComplexConjugate

namespace P0095.RankOne

/-- Commuting linear maps that leave a nonzero finite-dimensional complex space invariant have a
common eigenvector in this space. -/
theorem exists_common_eigenvector {K H : Type*} [AddCommGroup H] [Module ℂ H] {U : K → End ℂ H}
    (hU : ∀ s t x, U s (U t x) = U t (U s x)) {E : Submodule ℂ H} [FiniteDimensional ℂ E]
    (hE : E ≠ ⊥) (h : ∀ t, ∀ x ∈ E, U t x ∈ E) :
    ∃ φ ∈ E, φ ≠ 0 ∧ ∀ t, ∃ ω : ℂ, U t φ = ω • φ := by
  induction hn : finrank ℂ E using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    by_cases hs : ∀ t, ∃ ω : ℂ, ∀ x ∈ E, U t x = ω • x
    · obtain ⟨φ, hφ, h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
      exact ⟨φ, hφ, h₀, fun t => (hs t).imp fun ω hω => hω φ hφ⟩
    push Not at hs
    obtain ⟨t, ht⟩ := hs
    have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.2 hE
    obtain ⟨c, hc⟩ := End.exists_eigenvalue ((U t).restrict (h t))
    obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
    have hx₁ : U t x = c • (x : H) := congrArg Subtype.val hx.apply_eq_smul
    have hlt : E ⊓ End.eigenspace (U t) c < E := by
      refine lt_of_le_of_ne inf_le_left fun he => ?_
      obtain ⟨y, hy, hyc⟩ := ht c
      rw [← he] at hy
      exact hyc (End.mem_eigenspace_iff.1 hy.2)
    have : FiniteDimensional ℂ (E ⊓ End.eigenspace (U t) c : Submodule ℂ H) :=
      Submodule.finiteDimensional_of_le inf_le_left
    obtain ⟨φ, hφ, h₀, hφ'⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt)
      (E := E ⊓ End.eigenspace (U t) c)
      (fun he => hx.2 (Subtype.ext ((Submodule.eq_bot_iff _).1 he x
        ⟨x.2, End.mem_eigenspace_iff.2 hx₁⟩)))
      (fun s y hy => ⟨h s y hy.1, End.mem_eigenspace_iff.2 (by
        rw [hU, End.mem_eigenspace_iff.1 hy.2, map_smul])⟩) rfl
    exact ⟨φ, hφ.1, h₀, hφ'⟩

/-! ### Weights -/

section Weight

variable {K : Type*}

/-- A finitely supported family of nonnegative real numbers with sum one. The numbers are regarded
as complex numbers. -/
structure IsWeight (c : K →₀ ℂ) : Prop where
  /-- The weights are nonnegative. -/
  nonneg : ∀ k, 0 ≤ c k
  /-- The sum of the weights is one. -/
  sum_eq : (c.sum fun _ a => a) = 1

variable {c c' : K →₀ ℂ}

/-- The absolute values of the weights have sum one. -/
theorem IsWeight.sum_norm (hc : IsWeight c) : ∑ k ∈ c.support, ‖c k‖ = 1 := by
  have h : ((∑ k ∈ c.support, ‖c k‖ : ℝ) : ℂ) = 1 := by
    rw [← hc.sum_eq, Finsupp.sum]
    push_cast
    exact Finset.sum_congr rfl fun k _ => (Complex.eq_coe_norm_of_nonneg (hc.nonneg k)).symm
  exact_mod_cast h

/-- An average of vectors of norm at most `M` has norm at most `M`. -/
theorem IsWeight.norm_linearCombination_le (hc : IsWeight c) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : K → E} {M : ℝ} (hf : ∀ k, ‖f k‖ ≤ M) :
    ‖Finsupp.linearCombination ℂ f c‖ ≤ M := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ c.support, ‖c k • f k‖ ≤ ∑ k ∈ c.support, ‖c k‖ * M := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hf k) (norm_nonneg _)
    _ = M := by rw [← Finset.sum_mul, hc.sum_norm, one_mul]

/-- The average of a constant family is the constant. -/
theorem IsWeight.linearCombination_const (hc : IsWeight c) {E : Type*} [AddCommGroup E]
    [Module ℂ E] (e : E) : Finsupp.linearCombination ℂ (fun _ : K => e) c = e := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_smul]
  have h := hc.sum_eq
  rw [Finsupp.sum] at h
  rw [h, one_smul]

/-- All the weight at one point. -/
theorem IsWeight.single (k : K) : IsWeight (Finsupp.single k (1 : ℂ)) where
  nonneg j := by
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  sum_eq := by simp

/-- The mean of two families of weights. -/
theorem IsWeight.midpoint (hc : IsWeight c) (hc' : IsWeight c') :
    IsWeight ((2⁻¹ : ℂ) • (c + c')) where
  nonneg k := by
    have h₂ : (0 : ℂ) ≤ 2⁻¹ := by
      rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    simpa [mul_add] using mul_nonneg h₂ (add_nonneg (hc.nonneg k) (hc'.nonneg k))
  sum_eq := by
    have h : ∀ d : K →₀ ℂ,
        (d.sum fun _ a => a) = Finsupp.linearCombination ℂ (fun _ => (1 : ℂ)) d :=
      fun d => by simp [Finsupp.linearCombination_apply]
    rw [h, map_smul, map_add, ← h, ← h, hc.sum_eq, hc'.sum_eq]
    norm_num

/-- The image of a family of weights under an injective map. -/
theorem IsWeight.mapDomain (hc : IsWeight c) {f : K → K} (hf : Function.Injective f) :
    IsWeight (c.mapDomain f) where
  nonneg k := by
    by_cases hk : k ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hk
      rw [Finsupp.mapDomain_apply_of_injective hf]
      exact hc.nonneg j
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hk]
  sum_eq := by rw [Finsupp.sum_mapDomain_index_inj hf, hc.sum_eq]

end Weight

/-! ### Averages of rank-one operators -/

section Hilbert

open Finsupp InnerProductSpace

variable {K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The average, with the weights `c`, of the rank-one operators `x ↦ ⟪u k, x⟫ • u k`. -/
noncomputable def oper (u : K → H) (c : K →₀ ℂ) : H →L[ℂ] H :=
  linearCombination ℂ (fun k => rankOne ℂ (u k) (u k)) c

/-- The average, with the weights `c`, of the tensors `u k ⊗ J (u k)`. Here `J` is a conjugation of
the space, and the norm of the average is the Hilbert-Schmidt norm of the operator
`P0095.RankOne.oper u c`. -/
noncomputable def tens (J : H → H) (u : K → H) (c : K →₀ ℂ) : H ⊗[ℂ] H :=
  linearCombination ℂ (fun k => u k ⊗ₜ[ℂ] J (u k)) c

variable {J : H → H} {u : K → H} {c c' : K →₀ ℂ}

/-- A conjugation preserves the norm. -/
theorem norm_conjugation (hJ : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (x : H) : ‖J x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_sq_eq_re_inner ℂ, hJ,
    ← @norm_sq_eq_re_inner ℂ]

theorem norm_tmul_conjugation_le (hJ : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) {x : H} (hx : ‖x‖ ≤ 1) :
    ‖x ⊗ₜ[ℂ] J x‖ ≤ 1 := by
  rw [TensorProduct.norm_tmul, norm_conjugation hJ]
  exact (mul_le_mul hx hx (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The inner product with the tensor `P0095.RankOne.tens J u c` is given by the operator
`P0095.RankOne.oper u c`. -/
theorem inner_tmul_tens (hJ : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (x y : H) :
    ⟪y ⊗ₜ[ℂ] J x, tens J u c⟫_ℂ = ⟪y, oper u c x⟫_ℂ := by
  simp only [tens, oper, linearCombination_apply, Finsupp.sum, inner_sum, _root_.sum_apply,
    inner_smul_right, TensorProduct.inner_tmul, hJ, _root_.smul_apply, rankOne_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The operator norm is at most the Hilbert-Schmidt norm. -/
theorem norm_oper_le (hJ : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) : ‖oper u c‖ ≤ ‖tens J u c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  by_cases h₀ : ‖oper u c x‖ = 0
  · rw [h₀]
    positivity
  have h := norm_inner_le_norm (𝕜 := ℂ) (oper u c x ⊗ₜ[ℂ] J x) (tens J u c)
  rw [inner_tmul_tens hJ, inner_self_eq_norm_sq_to_K, TensorProduct.norm_tmul,
    norm_conjugation hJ] at h
  have h₁ : ‖oper u c x‖ * ‖oper u c x‖ ≤ ‖oper u c x‖ * (‖tens J u c‖ * ‖x‖) := by
    calc ‖oper u c x‖ * ‖oper u c x‖ = ‖((‖oper u c x‖ : ℂ)) ^ 2‖ := by simp [sq]
      _ ≤ _ := h
      _ = _ := by ring
  exact le_of_mul_le_mul_left h₁ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₀))

/-- The square of the Hilbert-Schmidt norm of an average of rank-one operators is at most its
operator norm. -/
theorem norm_tens_sq_le (hJ : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hu : ∀ k, ‖u k‖ ≤ 1)
    (hc : IsWeight c) : ‖tens J u c‖ ^ 2 ≤ ‖oper u c‖ := by
  have h : ⟪tens J u c, tens J u c⟫_ℂ =
      ∑ k ∈ c.support, conj (c k) * ⟪u k, oper u c (u k)⟫_ℂ := by
    conv_lhs => rw [tens, linearCombination_apply, Finsupp.sum, sum_inner]
    exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_left, ← inner_tmul_tens hJ]; rfl
  have h₁ : ‖tens J u c‖ ^ 2 = ‖⟪tens J u c, tens J u c⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (tens J u c)]
    simp
  rw [h₁, h]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ c.support, ‖conj (c k) * ⟪u k, oper u c (u k)⟫_ℂ‖
      ≤ ∑ k ∈ c.support, ‖c k‖ * ‖oper u c‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, RCLike.norm_conj]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖⟪u k, oper u c (u k)⟫_ℂ‖ ≤ ‖u k‖ * ‖oper u c (u k)‖ := norm_inner_le_norm _ _
          _ ≤ 1 * (‖oper u c‖ * 1) := by
              refine mul_le_mul (hu k) ?_ (norm_nonneg _) zero_le_one
              exact ((oper u c).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (hu k) (norm_nonneg _))
          _ = ‖oper u c‖ := by ring
    _ = ‖oper u c‖ := by rw [← Finset.sum_mul, hc.sum_norm, one_mul]

/-- An average of rank-one operators is a compact operator. -/
theorem isCompactOperator_oper : IsCompactOperator (oper u c) := by
  have h : ∀ x y : H, rankOne ℂ x y ∈ compactOperator (RingHom.id ℂ) H H := fun x y =>
    (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℂ x)).comp_clm (innerSL ℂ y)
  have h' : oper u c ∈ compactOperator (RingHom.id ℂ) H H := by
    rw [oper, linearCombination_apply]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h _ _)
  exact h'

/-- The quadratic form of an average of rank-one operators. -/
theorem inner_oper_self (φ : H) :
    ⟪φ, oper u c φ⟫_ℂ = linearCombination ℂ (fun k => ((‖⟪φ, u k⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) c := by
  simp only [oper, linearCombination_apply, Finsupp.sum, inner_sum, _root_.sum_apply,
    inner_smul_right, _root_.smul_apply, rankOne_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← inner_conj_symm, RCLike.conj_mul]
  push_cast
  rfl

/-- The norm of a linear combination depends only on the inner products of the vectors. -/
theorem norm_linearCombination_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {a : K → E} {b : K → F}
    (h : ∀ k l, ⟪a k, a l⟫_ℂ = ⟪b k, b l⟫_ℂ) (c : K →₀ ℂ) :
    ‖linearCombination ℂ a c‖ = ‖linearCombination ℂ b c‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ]
  simp only [linearCombination_apply, Finsupp.sum, inner_sum, sum_inner, inner_smul_left,
    inner_smul_right, h]

/-- Two weights with almost minimal Hilbert-Schmidt norm give almost the same operator. -/
theorem norm_oper_sub_sq_le (hJ : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) {δ : ℝ}
    (h : ∀ c, IsWeight c → δ ≤ ‖tens J u c‖ ^ 2) (hc : IsWeight c) (hc' : IsWeight c') :
    ‖oper u c - oper u c'‖ ^ 2 ≤ 2 * (‖tens J u c‖ ^ 2 - δ) + 2 * (‖tens J u c'‖ ^ 2 - δ) := by
  have h₁ : oper u c - oper u c' = oper u (c - c') := by simp [oper]
  have h₂ : tens J u (c - c') = tens J u c - tens J u c' := by simp [tens]
  have h₃ : tens J u ((2⁻¹ : ℂ) • (c + c')) = (2⁻¹ : ℂ) • (tens J u c + tens J u c') := by
    simp [tens]
  have h₄ := h _ (hc.midpoint hc')
  rw [h₃, norm_smul, mul_pow] at h₄
  have h₅ : ‖(2⁻¹ : ℂ)‖ ^ 2 = 4⁻¹ := by
    rw [norm_inv, RCLike.norm_ofNat]
    norm_num
  rw [h₅] at h₄
  have h₆ := parallelogram_law_with_norm ℂ (tens J u c) (tens J u c')
  have h₇ : ‖oper u c - oper u c'‖ ^ 2 ≤ ‖tens J u c - tens J u c'‖ ^ 2 := by
    rw [h₁, ← h₂]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_oper_le hJ) 2
  nlinarith

/-- An average of rank-one operators is a positive operator. -/
theorem isPositive_oper (hc : IsWeight c) : (oper u c).IsPositive := by
  rw [oper, linearCombination_apply]
  exact ContinuousLinearMap.isPositive_sum _ fun k _ =>
    (isPositive_rankOne_self (𝕜 := ℂ) (u k)).smul_of_nonneg (hc.nonneg k)

/-- The absolute value of the inner product of an eigenvector with a translate of `v` does not
depend on the translate. -/
theorem norm_inner_translate {U : K → H →ₗᵢ[ℂ] H} {v φ : H}
    (hφ : ∀ t, ∃ ω : ℂ, U t φ = ω • φ) (h₀ : φ ≠ 0) (k : K) :
    ‖⟪φ, U k v⟫_ℂ‖ = ‖⟪φ, v⟫_ℂ‖ := by
  obtain ⟨ω, hω⟩ := hφ k
  have h₁ : ‖ω‖ = 1 := by
    have h₂ := congrArg norm hω
    rw [LinearIsometry.norm_map, norm_smul] at h₂
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 h₀) (by rw [← h₂, one_mul])
  calc ‖⟪φ, U k v⟫_ℂ‖ = ‖⟪ω • φ, U k v⟫_ℂ‖ := by
        rw [inner_smul_left, norm_mul, RCLike.norm_conj, h₁, one_mul]
    _ = ‖⟪φ, v⟫_ℂ‖ := by rw [← hω, LinearIsometry.inner_map_map]

variable [AddCommGroup K] {U : K → H →ₗᵢ[ℂ] H} {v : H}

/-- The Hilbert-Schmidt norm does not change if the weights are translated. -/
theorem norm_tens_mapDomain (hU : ∀ s t x, U (s + t) x = U s (U t x))
    (hJ : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (t : K) :
    ‖tens J (fun k => U k v) (c.mapDomain (t + ·))‖ = ‖tens J (fun k => U k v) c‖ := by
  rw [tens, linearCombination_mapDomain]
  refine norm_linearCombination_eq (fun k l => ?_) c
  simp only [Function.comp_apply, TensorProduct.inner_tmul, hJ, hU, LinearIsometry.inner_map_map]

/-- Translating the weights conjugates the operator with a member of the representation. -/
theorem oper_mapDomain (hU : ∀ s t x, U (s + t) x = U s (U t x)) (t : K) (x : H) :
    oper (fun k => U k v) (c.mapDomain (t + ·)) (U t x) = U t (oper (fun k => U k v) c x) := by
  rw [oper, linearCombination_mapDomain]
  simp only [oper, linearCombination_apply, Finsupp.sum, Function.comp_apply, _root_.sum_apply,
    _root_.smul_apply, rankOne_apply, hU, LinearIsometry.inner_map_map, map_sum, map_smul]

/-- Let `U` be a unitary representation of a commutative group on a Hilbert space and let `v` be a
vector of norm at most one. Assume that the greatest lower bound `δ` of the squares of the
Hilbert-Schmidt norms of the averages of the rank-one operators given by the vectors `U k v` is
positive. Then there is a common eigenvector `φ` of norm one such that the square of the inner
product of `φ` and `v` is at least `δ`. -/
theorem exists_eigenvector_ge [CompleteSpace H] (hU : ∀ s t x, U (s + t) x = U s (U t x))
    (hJ : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hv : ‖v‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ c, IsWeight c → δ ≤ ‖tens J (fun k => U k v) c‖ ^ 2)
    (h' : ∀ ε > 0, ∃ c, IsWeight c ∧ ‖tens J (fun k => U k v) c‖ ^ 2 < δ + ε) :
    ∃ φ : H, ‖φ‖ = 1 ∧ (∀ t, ∃ ω : ℂ, U t φ = ω • φ) ∧ δ ≤ ‖⟪φ, v⟫_ℂ‖ ^ 2 := by
  set u : K → H := fun k => U k v with hu
  have hu₁ : ∀ k, ‖u k‖ ≤ 1 := fun k => by rwa [hu, LinearIsometry.norm_map]
  -- a minimising sequence of weights
  choose c hc hc' using fun n : ℕ => h' (1 / ((n : ℝ) + 1)) (by positivity)
  have h₀ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- the operators converge
  have hdiff : ∀ m n, ‖oper u (c m) - oper u (c n)‖ ^ 2 ≤
      2 * (1 / ((m : ℝ) + 1)) + 2 * (1 / ((n : ℝ) + 1)) := fun m n =>
    (norm_oper_sub_sq_le hJ h (hc m) (hc n)).trans (by linarith [hc' m, hc' n])
  have hcauchy : CauchySeq fun n => oper u (c n) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε ^ 2 / 4 by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm_sub]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ((hdiff n N).trans_lt ?_)
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    linarith
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- the limit commutes with the representation
  have hcomm : ∀ t x, A (U t x) = U t (A x) := by
    intro t x
    have h₁ : Tendsto (fun n => oper u ((c n).mapDomain (t + ·)) - oper u (c n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h₂ : Tendsto (fun n : ℕ => √(4 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
        have := (h₀.const_mul 4).sqrt
        simpa using this
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le ?_) h₂
      refine (norm_oper_sub_sq_le hJ h ((hc n).mapDomain (add_right_injective t)) (hc n)).trans ?_
      rw [norm_tens_mapDomain hU hJ]
      linarith [hc' n]
    have h₃ : Tendsto (fun n => oper u ((c n).mapDomain (t + ·))) atTop (𝓝 A) := by
      simpa using h₁.add hA
    have h₄ := ((ContinuousLinearMap.apply ℂ H (U t x)).continuous.tendsto A).comp h₃
    have h₅ := (((U t).continuous.comp
      (ContinuousLinearMap.apply ℂ H x).continuous).tendsto A).comp hA
    refine tendsto_nhds_unique h₄ (h₅.congr fun n => ?_)
    exact (oper_mapDomain hU t x).symm
  -- the limit is compact and positive, and its norm is at least `δ`
  have hcomp : IsCompactOperator A :=
    isCompactOperator_of_tendsto hA (.of_forall fun n => isCompactOperator_oper)
  have hpos : 0 ≤ A := ge_of_tendsto' hA fun n => (isPositive_oper (hc n)).nonneg
  have hnorm : δ ≤ ‖A‖ := ge_of_tendsto' hA.norm fun n =>
    (h _ (hc n)).trans (norm_tens_sq_le hJ hu₁ (hc n))
  have hA₀ : (‖A‖ : ℂ) ≠ 0 := by exact_mod_cast (hδ.trans_le hnorm).ne'
  have : Nontrivial (H →L[ℂ] H) := ⟨A, 0, norm_ne_zero_iff.1 (hδ.trans_le hnorm).ne'⟩
  -- the largest eigenvalue
  have heig : End.HasEigenvalue (A : End ℂ H) (‖A‖ : ℂ) := by
    rw [hcomp.hasEigenvalue_iff_mem_spectrum hA₀]
    exact spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg A hpos)
  have hfin : FiniteDimensional ℂ (End.eigenspace (A : End ℂ H) (‖A‖ : ℂ)) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hcomp _ hA₀
  obtain ⟨φ₀, hφ₀, hne, hφ₁⟩ := exists_common_eigenvector (U := fun t => (U t).toLinearMap)
    (fun s t x => by
      change U s (U t x) = U t (U s x)
      rw [← hU, ← hU, add_comm]) heig (fun t x hx => by
      rw [End.mem_eigenspace_iff] at hx ⊢
      change A (U t x) = (‖A‖ : ℂ) • U t x
      rw [hcomm, ← map_smul]
      exact congrArg (U t) hx)
  -- normalise the eigenvector
  have hn₀ : (‖φ₀‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hne
  set φ : H := (‖φ₀‖ : ℂ)⁻¹ • φ₀ with hφ
  have hφn : ‖φ‖ = 1 := by
    rw [hφ, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)
  have hφe : ∀ t, ∃ ω : ℂ, U t φ = ω • φ := fun t => by
    obtain ⟨ω, hω⟩ := hφ₁ t
    refine ⟨ω, ?_⟩
    change U t φ₀ = ω • φ₀ at hω
    rw [hφ, map_smul, hω, smul_comm]
  have hφA : A φ = (‖A‖ : ℂ) • φ := by
    have : A φ₀ = (‖A‖ : ℂ) • φ₀ := End.mem_eigenspace_iff.1 hφ₀
    rw [hφ, map_smul, this, smul_comm]
  refine ⟨φ, hφn, hφe, hnorm.trans_eq ?_⟩
  -- the largest eigenvalue is the square of the inner product
  have h₁ : Tendsto (fun n => ⟪φ, oper u (c n) φ⟫_ℂ) atTop (𝓝 ⟪φ, A φ⟫_ℂ) :=
    ((innerSL ℂ φ).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℂ H φ).continuous.tendsto A).comp hA)
  have h₂ : ∀ n, ⟪φ, oper u (c n) φ⟫_ℂ = ((‖⟪φ, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun n => by
    rw [inner_oper_self]
    simp only [hu, norm_inner_translate hφe (norm_ne_zero_iff.1 (hφn ▸ one_ne_zero))]
    exact (hc n).linearCombination_const _
  have h₃ : ⟪φ, A φ⟫_ℂ = ((‖⟪φ, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
    tendsto_nhds_unique h₁ (by simp only [h₂]; exact tendsto_const_nhds)
  rw [hφA, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) φ, hφn] at h₃
  have h₄ : ((‖A‖ : ℝ) : ℂ) = ((‖⟪φ, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by simpa using h₃
  exact_mod_cast h₄

open scoped Pointwise symmDiff Finset in
/-- The Hilbert-Schmidt norm of the average over a finite set that is almost invariant under the
support of `c` is almost at most the Hilbert-Schmidt norm of the average with the weights `c`. -/
theorem norm_tens_average_le [DecidableEq K] (hU : ∀ s t x, U (s + t) x = U s (U t x))
    (hJ : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ) (hv : ‖v‖ ≤ 1) (hc : IsWeight c) {Φ : Finset K}
    (hΦ : Φ.Nonempty) {ε : ℝ} (h : ∀ t ∈ c.support, (#((t +ᵥ Φ) ∆ Φ) : ℝ) ≤ ε * #Φ) :
    ‖(#Φ : ℂ)⁻¹ • ∑ k ∈ Φ, U k v ⊗ₜ[ℂ] J (U k v)‖ ≤ ‖tens J (fun k => U k v) c‖ + ε := by
  set w : K → H ⊗[ℂ] H := fun k => U k v ⊗ₜ[ℂ] J (U k v) with hw
  have hw₁ : ∀ k, ‖w k‖ ≤ 1 := fun k =>
    norm_tmul_conjugation_le hJ ((LinearIsometry.norm_map _ _).trans_le hv)
  have hpos : (0 : ℝ) < #Φ := by exact_mod_cast hΦ.card_pos
  -- the translates of the set give almost the same sum
  have h₁ : ∀ t ∈ c.support, ‖∑ k ∈ Φ, w (t + k) - ∑ k ∈ Φ, w k‖ ≤ ε * #Φ := by
    intro t ht
    refine le_trans ?_ (h t ht)
    have h₂ : ∑ k ∈ Φ, w (t + k) = ∑ k ∈ t +ᵥ Φ, w k := by
      rw [← Finset.image_vadd, Finset.sum_image fun _ _ _ _ h => by simpa using h]
      rfl
    have hbound : ∀ S : Finset K, ‖∑ k ∈ S, w k‖ ≤ #S := fun S =>
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hw₁ k).trans_eq (by simp))
    rw [h₂, ← Finset.sum_sdiff_sub_sum_sdiff, symmDiff_def,
      Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    push_cast
    exact (norm_sub_le _ _).trans (add_le_add (hbound _) (hbound _))
  -- the average of the translates has norm at most the norm of the given average
  have h₃ : ‖∑ t ∈ c.support, c t • ∑ k ∈ Φ, w (t + k)‖ ≤ #Φ * ‖tens J (fun k => U k v) c‖ := by
    have h₄ : ∑ t ∈ c.support, c t • ∑ k ∈ Φ, w (t + k) =
        ∑ k ∈ Φ, tens J (fun k => U k v) (c.mapDomain (k + ·)) := by
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [tens, linearCombination_mapDomain, linearCombination_apply, Finsupp.sum]
      exact Finset.sum_congr rfl fun t _ => by rw [add_comm t k]; rfl
    rw [h₄]
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [norm_tens_mapDomain hU hJ, Finset.sum_const, nsmul_eq_mul]
  have h₅ : ‖∑ k ∈ Φ, w k‖ ≤ #Φ * (‖tens J (fun k => U k v) c‖ + ε) := by
    have h₆ : ∑ k ∈ Φ, w k = ∑ t ∈ c.support, c t • ∑ k ∈ Φ, w (t + k) -
        ∑ t ∈ c.support, c t • (∑ k ∈ Φ, w (t + k) - ∑ k ∈ Φ, w k) := by
      have h₇ := hc.linearCombination_const (∑ k ∈ Φ, w k)
      rw [linearCombination_apply, Finsupp.sum] at h₇
      simp only [smul_sub, Finset.sum_sub_distrib, h₇, sub_sub_cancel]
    have h₈ : ‖∑ t ∈ c.support, c t • (∑ k ∈ Φ, w (t + k) - ∑ k ∈ Φ, w k)‖ ≤ ε * #Φ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ t ∈ c.support, ‖c t • (∑ k ∈ Φ, w (t + k) - ∑ k ∈ Φ, w k)‖
          ≤ ∑ t ∈ c.support, ‖c t‖ * (ε * #Φ) := Finset.sum_le_sum fun t ht => by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (h₁ t ht) (norm_nonneg _)
        _ = ε * #Φ := by rw [← Finset.sum_mul, hc.sum_norm, one_mul]
    rw [h₆]
    exact (norm_sub_le _ _).trans ((add_le_add h₃ h₈).trans_eq (by ring))
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hpos]
  exact h₅

end Hilbert

end P0095.RankOne
