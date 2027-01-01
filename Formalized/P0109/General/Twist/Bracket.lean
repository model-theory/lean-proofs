module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Geometry.Lie.Exponential.Units.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse
import TauCeti.Geometry.Lie.Adjoint.OperatorExponential

/-!
# Real Lie algebras with negative definite Killing form, as brackets on a Euclidean space

Let `V` be a finite-dimensional real inner product space. A bilinear map `c : V × V → V` is regarded
as an element of the normed space of all continuous linear maps from `V` to the algebra `End V` of
continuous endomorphisms; so `c x` is the endomorphism `y ↦ c x y`. If `c` is the bracket of a Lie
algebra, then `c x` is the adjoint endomorphism of `x`.

We consider the brackets of Lie algebras such that the inner product is the negative of the Killing
form (`IsCompactBracket`). They form a compact set of brackets, and every real Lie algebra with
negative definite Killing form is of this kind, for a suitable inner product. We never fix a Lie
algebra: `c` is a variable, and all bounds are uniform in `c`.

* `grad c X` is the vector `w` with `⟪w, y⟫ = - tr (X ∘ c y)`. We have `grad c (c w) = w`, and for
  an automorphism `X = p` this is the negative of the gradient of the character `p ↦ tr p`.
* Every derivation of the Lie algebra is inner (`IsCompactBracket.eq_of_isDeriv`).
* `autGroup c` is the group of all automorphisms. It contains `exp (c x)`
  (`IsCompactBracket.expUnit_mem`), and all automorphisms near `1` are of this form
  (`eventually_eq_expUnit`).
-/

@[expose] public section

open NormedSpace TauCeti Filter Topology Set
open scoped RealInnerProductSpace

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace P0109.Twist

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The trace and the gradient of the character -/

/-- The trace of an endomorphism, as a continuous linear functional. -/
noncomputable def traceL : (V →L[ℝ] V) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.trace ℝ V ∘ₗ ContinuousLinearMap.coeLM ℝ)

theorem traceL_apply (X : V →L[ℝ] V) : traceL X = LinearMap.trace ℝ V (X : V →ₗ[ℝ] V) := rfl

theorem traceL_mul_comm (X Y : V →L[ℝ] V) : traceL (X * Y) = traceL (Y * X) :=
  LinearMap.trace_mul_comm ℝ (X : V →ₗ[ℝ] V) (Y : V →ₗ[ℝ] V)

theorem traceL_mul_cycle (X Y Z : V →L[ℝ] V) : traceL (X * Y * Z) = traceL (Z * X * Y) := by
  rw [traceL_mul_comm, mul_assoc]

/-- The vector `w` with `⟪w, y⟫ = - tr (X ∘ c y)` for all `y`. -/
noncomputable def grad (c : V →L[ℝ] V →L[ℝ] V) (X : V →L[ℝ] V) : V :=
  ∑ i, (-traceL (X * c (stdOrthonormalBasis ℝ V i))) • stdOrthonormalBasis ℝ V i

theorem inner_grad (c : V →L[ℝ] V →L[ℝ] V) (X : V →L[ℝ] V) (y : V) :
    ⟪grad c X, y⟫ = -traceL (X * c y) := by
  conv_rhs => rw [← (stdOrthonormalBasis ℝ V).sum_repr' y]
  simp only [grad, sum_inner, real_inner_smul_left, map_sum, map_smul, Finset.mul_sum,
    mul_smul_comm, smul_eq_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Compact Lie algebras -/

/-- The bilinear map `c` is the bracket of a Lie algebra, and the inner product of `V` is the
negative of its Killing form. -/
structure IsCompactBracket (c : V →L[ℝ] V →L[ℝ] V) : Prop where
  skew : ∀ x y, c x y = -c y x
  jacobi : ∀ x y, c (c x y) = c x * c y - c y * c x
  trace : ∀ x y, traceL (c x * c y) = -⟪x, y⟫

/-- The endomorphism `X` is a derivation of the bracket `c`. -/
def IsDeriv (c : V →L[ℝ] V →L[ℝ] V) (X : V →L[ℝ] V) : Prop :=
  ∀ y, c (X y) = X * c y - c y * X

namespace IsCompactBracket

variable {c : V →L[ℝ] V →L[ℝ] V} (hc : IsCompactBracket c)

include hc

theorem grad_apply (w : V) : grad c (c w) = w :=
  ext_inner_right ℝ fun y => by rw [inner_grad, hc.trace, neg_neg]

theorem isDeriv (w : V) : IsDeriv c (c w) := hc.jacobi w

theorem inner_apply (x y z : V) : ⟪c x y, z⟫ = -⟪y, c x z⟫ := by
  have h₁ := hc.trace (c x y) z
  have h₂ := hc.trace y (c x z)
  rw [hc.jacobi, sub_mul, map_sub] at h₁
  rw [hc.jacobi, mul_sub, map_sub, ← mul_assoc, ← mul_assoc] at h₂
  have h₃ : traceL (c y * c z * c x) = traceL (c x * c y * c z) := traceL_mul_cycle _ _ _
  linarith

/-- Every derivation is inner. -/
theorem eq_of_isDeriv {X : V →L[ℝ] V} (hX : IsDeriv c X) : X = c (grad c X) := by
  -- The derivation `E` is orthogonal to all inner derivations.
  set E := X - c (grad c X) with hE
  have hE₁ : IsDeriv c E := fun y => by
    rw [hE, _root_.sub_apply, map_sub, hX, hc.jacobi]
    noncomm_ring
  have hE₂ : ∀ y, traceL (E * c y) = 0 := fun y => by
    rw [hE, sub_mul, map_sub, hc.trace, inner_grad]
    ring
  have hE₃ : E = 0 := by
    ext x
    refine ext_inner_right ℝ fun y => ?_
    have h₁ := hc.trace (E x) y
    rw [hE₁, sub_mul, map_sub, mul_assoc, traceL_mul_cycle (c x) E (c y),
      traceL_mul_comm (c y * c x)] at h₁
    have h₂ := hE₂ (c x y)
    rw [hc.jacobi, mul_sub, map_sub] at h₂
    rw [_root_.zero_apply, inner_zero_left]
    linarith
  exact sub_eq_zero.1 hE₃

end IsCompactBracket

/-! ### Automorphisms -/

/-- The group of the automorphisms of the bracket `c`. -/
def autGroup (c : V →L[ℝ] V →L[ℝ] V) : Subgroup (V →L[ℝ] V)ˣ where
  carrier := {g | ∀ y, c ((g : V →L[ℝ] V) y) = g * c y * (g⁻¹ : (V →L[ℝ] V)ˣ)}
  one_mem' := fun y => by simp
  mul_mem' := fun {g h} hg hh y => by
    rw [Units.val_mul, mul_apply_eq_comp, hg, hh, mul_inv_rev, Units.val_mul]
    simp only [mul_assoc]
  inv_mem' := fun {g} hg y => by
    have h := hg (((g⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) y)
    rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self] at h
    rw [h, inv_inv]
    simp [← mul_assoc]

variable {c : V →L[ℝ] V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem mem_autGroup {g : (V →L[ℝ] V)ˣ} :
    g ∈ autGroup c ↔ ∀ y, c ((g : V →L[ℝ] V) y) = g * c y * (g⁻¹ : (V →L[ℝ] V)ˣ) := Iff.rfl

/-- The exponential of a derivation is an automorphism. -/
theorem IsDeriv.expUnit_mem {X : V →L[ℝ] V} (hX : IsDeriv c X) : expUnit X ∈ autGroup c :=
  fun y => by
    rw [← expUnit_neg, expUnit_coe, expUnit_coe]
    exact Lie.apply_exp_apply_eq_exp_mul_mul_exp_neg c hX y

theorem IsCompactBracket.expUnit_mem (hc : IsCompactBracket c) (w : V) :
    expUnit (c w) ∈ autGroup c :=
  (hc.isDeriv w).expUnit_mem

namespace IsCompactBracket

variable (hc : IsCompactBracket c) {g : (V →L[ℝ] V)ˣ} (hg : g ∈ autGroup c)

include hc hg

/-- Automorphisms preserve the inner product. -/
theorem inner_map_map (x y : V) : ⟪(g : V →L[ℝ] V) x, (g : V →L[ℝ] V) y⟫ = ⟪x, y⟫ := by
  rw [← neg_inj, ← hc.trace, ← hc.trace, hg x, hg y]
  have h : (g : V →L[ℝ] V) * c x * (g⁻¹ : (V →L[ℝ] V)ˣ) * (g * c y * (g⁻¹ : (V →L[ℝ] V)ˣ)) =
      g * (c x * c y) * (g⁻¹ : (V →L[ℝ] V)ˣ) := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [h, traceL_mul_cycle, Units.inv_mul, one_mul]

theorem norm_map (x : V) : ‖(g : V →L[ℝ] V) x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hc.inner_map_map hg]

/-- The gradient of the character is equivariant. -/
theorem grad_conj (X : V →L[ℝ] V) :
    grad c (g * X * (g⁻¹ : (V →L[ℝ] V)ˣ)) = (g : V →L[ℝ] V) (grad c X) := by
  refine ext_inner_right ℝ fun y => ?_
  obtain ⟨z, rfl⟩ : ∃ z, (g : V →L[ℝ] V) z = y :=
    ⟨((g⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) y, by rw [← mul_apply_eq_comp, Units.mul_inv]; rfl⟩
  rw [hc.inner_map_map hg, inner_grad, inner_grad, hg z]
  have h : (g : V →L[ℝ] V) * X * (g⁻¹ : (V →L[ℝ] V)ˣ) * (g * c z * (g⁻¹ : (V →L[ℝ] V)ˣ)) =
      g * (X * c z) * (g⁻¹ : (V →L[ℝ] V)ˣ) := by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [h, traceL_mul_cycle, Units.inv_mul, one_mul]

/-- An automorphism fixes the gradient of the character at this automorphism. -/
theorem map_grad_self : (g : V →L[ℝ] V) (grad c g) = grad c g := by
  rw [← hc.grad_conj hg, mul_assoc, Units.mul_inv, mul_one]

end IsCompactBracket

/-! ### Automorphisms near `1` -/

/-- If a linear map intertwines two endomorphisms, then it intertwines their logarithms. -/
theorem comp_log_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : E →L[ℝ] F) {A : E →L[ℝ] E}
    {B : F →L[ℝ] F} (h : f ∘L A = B ∘L f) (hA : ‖A - 1‖ < 1) (hB : ‖B - 1‖ < 1) :
    f ∘L log A = log B ∘L f := by
  have h₁ := (ContinuousLinearMap.compL ℝ E E F f).hasSum
    (hasSum_log_of_norm_sub_one_lt_one ℝ hA)
  have h₂ := ((ContinuousLinearMap.compL ℝ E F F).flip f).hasSum
    (hasSum_log_of_norm_sub_one_lt_one ℝ hB)
  refine h₁.unique ((congrArg (fun u => HasSum u _) (funext fun n => ?_)).mp h₂)
  have h₃ : ∀ (n : ℕ) (x : E), f (((A - 1) ^ n) x) = ((B - 1) ^ n) (f x) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro x
      have h₄ : f ((A - 1) x) = (B - 1) (f x) := by
        have h₅ := congrArg (fun T : E →L[ℝ] F => T x) h
        simpa using h₅
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih, h₄]
  ext x
  simp [h₃]

/-- The logarithm of an automorphism near `1` is a derivation. The neighbourhood does not depend on
the bracket. -/
theorem eventually_isDeriv_log : ∀ᶠ X : V →L[ℝ] V in 𝓝 1,
    ∀ (c : V →L[ℝ] V →L[ℝ] V) (g : (V →L[ℝ] V)ˣ), (g : V →L[ℝ] V) = X → g ∈ autGroup c →
      IsDeriv c (log X) := by
  have h₁ : ∀ᶠ X : V →L[ℝ] V in 𝓝 1, ‖Lie.continuousCommutator ℝ (log X)‖ < Real.log 2 := by
    have h : Tendsto (fun X : V →L[ℝ] V => ‖Lie.continuousCommutator ℝ (log X)‖) (𝓝 1) (𝓝 0) := by
      have h : ContinuousAt (fun X : V →L[ℝ] V => ‖Lie.continuousCommutator ℝ (log X)‖) 1 :=
        ((Lie.continuousCommutator ℝ (R := V →L[ℝ] V)).continuous.continuousAt.comp
          (analyticAt_log_one ℝ (V →L[ℝ] V)).continuousAt).norm
      simpa [ContinuousAt] using h
    exact h.eventually (gt_mem_nhds (Real.log_pos one_lt_two))
  have h₂ : ∀ᶠ X : V →L[ℝ] V in 𝓝 1, ‖X - 1‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (1 : V →L[ℝ] V) one_pos] with X hX
    rwa [Metric.mem_ball, dist_eq_norm] at hX
  filter_upwards [h₁, h₂] with X hT hX c g hgX hg y
  set T := Lie.continuousCommutator ℝ (log X) with hTdef
  -- The endomorphism `exp T` of `End V` is the conjugation by `g`.
  have hexp : expUnit (log X) = g := Units.ext (by
    rw [expUnit_coe, exp_log_of_norm_sub_one_lt_one hX, hgX])
  have h₃ : c ∘L X = exp T ∘L c := by
    ext1 v
    change c (X v) = exp T (c v)
    rw [hTdef, Lie.exp_continuousCommutator_apply, ← expUnit_coe, ← expUnit_coe, expUnit_neg, hexp,
      ← hgX, hg v]
  have h₄ : ‖exp T - 1‖ < 1 := by
    refine (norm_exp_sub_one_le T).trans_lt ?_
    have h := Real.exp_lt_exp.2 hT
    rw [Real.exp_log two_pos] at h
    linarith
  have h₅ := comp_log_eq c h₃ hX h₄
  rw [log_exp_of_norm_lt_log_two hT] at h₅
  have h₆ : c (log X y) = T (c y) := congrArg (fun f : V →L[ℝ] V →L[ℝ] V => f y) h₅
  rw [h₆, hTdef, Lie.continuousCommutator_apply]

/-- All automorphisms near `1` are exponentials of inner derivations. The neighbourhood does not
depend on the bracket. -/
theorem eventually_eq_expUnit : ∀ᶠ X : V →L[ℝ] V in 𝓝 1,
    ∀ (c : V →L[ℝ] V →L[ℝ] V) (g : (V →L[ℝ] V)ˣ), (g : V →L[ℝ] V) = X → IsCompactBracket c →
      g ∈ autGroup c → expUnit (c (grad c (log X))) = g := by
  have h₂ : ∀ᶠ X : V →L[ℝ] V in 𝓝 1, ‖X - 1‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (1 : V →L[ℝ] V) one_pos] with X hX
    rwa [Metric.mem_ball, dist_eq_norm] at hX
  filter_upwards [eventually_isDeriv_log, h₂] with X h₁ hX c g hgX hc hg
  rw [← hc.eq_of_isDeriv (h₁ c g hgX hg)]
  exact Units.ext (by rw [expUnit_coe, exp_log_of_norm_sub_one_lt_one hX, hgX])

end P0109.Twist
