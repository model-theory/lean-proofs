module

public import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Primitive elements in the range of a polynomial

Given a finite separable extension of infinite fields, the value at a nonzero input of
any polynomial with nonzero derivative at one can be chosen to generate the extension.
-/

@[expose] public section

universe u v

open Polynomial Filter IntermediateField

namespace P0037

variable {B : Type u} [Field B] {E : Type v} [Field E] [Algebra B E]

private theorem eventually_nonzero {p : E[X]} (hp : p ≠ 0) :
    ∀ᶠ c in (cofinite : Filter B), eval (algebraMap B E c) p ≠ 0 :=
  ((finite_setOfPred_isRoot hp).preimage (algebraMap B E).injective.injOn).compl_mem_cofinite

/-- Two different conjugates give different polynomials in the parameter, by taking
the derivative at zero. -/
private theorem separate_polynomials {p : B[X]} (hp : eval 1 (derivative p) ≠ 0) :
    Function.Injective (fun x : E => (p.map (algebraMap B E)).comp (1 + X * C x)) := by
  let ι := algebraMap B E
  have h (x : E) :
      eval 0 (derivative ((p.map ι).comp (1 + X * C x))) = x * ι (eval 1 (derivative p)) := by
    rw [derivative_comp, eval_mul, eval_comp, derivative_add, derivative_mul]
    simp
  intro x y hxy
  exact mul_right_cancel₀ ((map_ne_zero ι).2 hp)
    ((h x).symm.trans ((congrArg (fun q => eval 0 (derivative q)) hxy).trans (h y)))

/-- For a primitive element `θ`, almost all values of `p(1+cθ)` with `c` in the base
field are primitive. -/
theorem primitive_value [Infinite B] [FiniteDimensional B E] [Algebra.IsSeparable B E]
    {p : B[X]} (hp : eval 1 (derivative p) ≠ 0) :
    ∃ u : E, u ≠ 0 ∧ B⟮aeval u p⟯ = ⊤ := by
  let A := AlgebraicClosure B
  have split (x : E) : ((minpoly B x).map (algebraMap B A)).Splits :=
    IsAlgClosed.splits _
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element B E
  have inj := (Field.primitive_element_iff_algHom_eq_of_eval' B A split θ).1 hθ
  let q (σ : E →ₐ[B] A) := (p.map (algebraMap B A)).comp (1 + X * C (σ θ))
  have hq : Function.Injective q := (separate_polynomials (E := A) hp).comp inj
  have hall : ∀ᶠ c in (cofinite : Filter B), ∀ σ τ : E →ₐ[B] A,
      eval (algebraMap B A c) (q σ) = eval (algebraMap B A c) (q τ) → σ = τ := by
    refine eventually_all.2 fun σ => eventually_all.2 fun τ => ?_
    by_cases e : σ = τ
    · exact Eventually.of_forall fun _ _ => e
    filter_upwards [eventually_nonzero (B := B) (sub_ne_zero.mpr (hq.ne e))] with c h
    rw [eval_sub] at h
    exact fun h' => (h (sub_eq_zero.mpr h')).elim
  have hne : (1 + X * C θ : E[X]) ≠ 0 := by
    intro h
    simpa using congrArg (eval 0) h
  obtain ⟨c, hc, hc'⟩ := (hall.and (eventually_nonzero (B := B) hne)).exists
  refine ⟨1 + algebraMap B E c * θ, by simpa only [eval_add, eval_one, eval_mul, eval_X, eval_C]
    using hc',
    (Field.primitive_element_iff_algHom_eq_of_eval' B A split _).2 ?_⟩
  intro σ τ he
  apply hc
  change σ (aeval _ p) = τ (aeval _ p) at he
  simp only [← aeval_algHom_apply, map_add, map_one, map_mul, AlgHom.commutes] at he
  simpa only [q, eval_comp, eval_add, eval_one, eval_mul, eval_X, eval_C, eval_map_algebraMap]
    using he

end P0037
