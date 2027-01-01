module

public import Formalized.P0109.General.Twist.Bracket
public import Formalized.P0109.General.Twist.Moves
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Twist moves are smooth

Families of units of a Banach algebra `R` that are continuously differentiable at a point, together
with their inverses (`SmoothUnitAt`). They are closed under products, inverses, exponentials, and
twist moves (`SmoothUnitAt.twistMove`).
-/

@[expose] public section

open NormedSpace TauCeti Filter Topology Set

attribute [local instance] TauCeti.normedAlgebraRatOfReal

open scoped commutatorElement

namespace P0109.Twist

variable {Z R : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedRing R] [NormedAlgebra ℝ R]
  {z₀ : Z} {u v : Z → Rˣ} {N : ℕ}

/-- A family of units of a normed algebra that is continuously differentiable at a point, together
with the family of the inverses. -/
def SmoothUnitAt (u : Z → Rˣ) (z₀ : Z) : Prop :=
  ContDiffAt ℝ 1 (fun z => (u z : R)) z₀ ∧ ContDiffAt ℝ 1 (fun z => (((u z)⁻¹ : Rˣ) : R)) z₀

namespace SmoothUnitAt

theorem const (g : Rˣ) : SmoothUnitAt (fun _ : Z => g) z₀ := ⟨contDiffAt_const, contDiffAt_const⟩

theorem inv (hu : SmoothUnitAt u z₀) : SmoothUnitAt (fun z => (u z)⁻¹) z₀ :=
  ⟨hu.2, by simpa using hu.1⟩

theorem mul (hu : SmoothUnitAt u z₀) (hv : SmoothUnitAt v z₀) :
    SmoothUnitAt (fun z => u z * v z) z₀ :=
  ⟨by simpa using hu.1.mul hv.1, by simpa [mul_inv_rev] using hv.2.mul hu.2⟩

theorem commutator (hu : SmoothUnitAt u z₀) (hv : SmoothUnitAt v z₀) :
    SmoothUnitAt (fun z => ⁅u z, v z⁆) z₀ := by
  simp only [commutatorElement_def]
  exact ((hu.mul hv).mul hu.inv).mul hv.inv

theorem expUnit [CompleteSpace R] {X : Z → R} (hX : ContDiffAt ℝ 1 X z₀) :
    SmoothUnitAt (fun z => TauCeti.expUnit (X z)) z₀ := by
  have h : ∀ {Y : Z → R}, ContDiffAt ℝ 1 Y z₀ → ContDiffAt ℝ 1 (fun z => exp (Y z)) z₀ :=
    fun {Y} hY => (exp_analytic (𝕂 := ℝ) (Y z₀)).contDiffAt.comp z₀ hY
  refine ⟨by simpa using h hX, ?_⟩
  simp only [← expUnit_neg, expUnit_coe]
  exact h hX.neg

theorem subProd {a : Z → Fin N → Rˣ} (I : Fin N → Prop) [DecidablePred I]
    (ha : ∀ k, SmoothUnitAt (fun z => a z k) z₀) :
    SmoothUnitAt (fun z => Twist.subProd I (a z)) z₀ := by
  induction N with
  | zero => simpa [Twist.subProd] using const (z₀ := z₀) (1 : Rˣ)
  | succ N ih =>
    simp only [subProd_succ]
    refine mul ?_ (ih (a := fun z i => a z i.succ) _ fun k => ha k.succ)
    by_cases h : I 0
    · simpa [h] using ha 0
    · simpa [h] using const (z₀ := z₀) (1 : Rˣ)

/-- The product of a sequence of smooth families is smooth. -/
theorem prod {a : Z → Fin N → Rˣ} (ha : ∀ k, SmoothUnitAt (fun z => a z k) z₀) :
    SmoothUnitAt (fun z => (List.ofFn (a z)).prod) z₀ := by
  simpa [Twist.subProd] using subProd (fun _ => True) ha

/-- Twist moves are smooth. -/
theorem twistMove {t : Z → Rˣ} {b x : Z → Fin N → Rˣ} (I : Fin N → Prop) [DecidablePred I]
    (ht : SmoothUnitAt t z₀) (hb : ∀ k, SmoothUnitAt (fun z => b z k) z₀)
    (hx : ∀ k, SmoothUnitAt (fun z => x z k) z₀) (k : Fin N) :
    SmoothUnitAt (fun z => Twist.twistMove I (t z) (b z) (x z) k) z₀ := by
  refine mul ?_ (hx k)
  by_cases h : I k
  · simpa [twistFactor, h] using ht
  · simp only [twistFactor, h, ite_false]
    exact ht.commutator (subProd _ fun k => ((hx k).mul (hb k)).mul (hx k).inv)

end SmoothUnitAt

/-- The gradient of the character is a smooth function of the bracket and the endomorphism. -/
theorem contDiffAt_grad {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {c : Z → V →L[ℝ] V →L[ℝ] V} {X : Z → V →L[ℝ] V}
    (hc : ContDiffAt ℝ 1 c z₀) (hX : ContDiffAt ℝ 1 X z₀) :
    ContDiffAt ℝ 1 (fun z => grad (c z) (X z)) z₀ := by
  unfold grad
  refine ContDiffAt.sum fun i _ => ContDiffAt.smul (ContDiffAt.neg ?_) contDiffAt_const
  exact traceL.contDiff.contDiffAt.comp z₀ (hX.mul (hc.clm_apply contDiffAt_const))

/-! ### Equations with parameters -/

section Implicit

variable {T Y : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [CompleteSpace Z] {t₀ : T}
  {f : T × Z → Y}

/-- Let `f (t, z)` be continuously differentiable at `(t₀, z₀)`, and let the partial derivative with
respect to `z` be surjective. Then for all `(t, y)` near `(t₀, f (t₀, z₀))` there is a `z` near `z₀`
with `f (t, z) = y`. -/
theorem eventually_exists_eq (hf : ContDiffAt ℝ 1 f (t₀, z₀))
    (hs : ∀ y, ∃ z, fderiv ℝ f (t₀, z₀) (0, z) = y) {Q : T × Z → Prop}
    (hQ : ∀ᶠ p in 𝓝 (t₀, z₀), Q p) :
    ∀ᶠ q : T × Y in 𝓝 (t₀, f (t₀, z₀)), ∃ z, Q (q.1, z) ∧ f (q.1, z) = q.2 := by
  have h₁ : HasStrictFDerivAt (fun p : T × Z => (p.1, f p))
      ((ContinuousLinearMap.fst ℝ T Z).prod (fderiv ℝ f (t₀, z₀))) (t₀, z₀) :=
    hasStrictFDerivAt_fst.prodMk (hf.hasStrictFDerivAt_fderiv one_ne_zero)
  have h₂ : LinearMap.range ((ContinuousLinearMap.fst ℝ T Z).prod (fderiv ℝ f (t₀, z₀)) :
      T × Z →ₗ[ℝ] T × Y) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ⟨t, y⟩ => ?_
    obtain ⟨z, hz⟩ := hs (y - fderiv ℝ f (t₀, z₀) (t, 0))
    refine ⟨(t, z), Prod.ext rfl ?_⟩
    change fderiv ℝ f (t₀, z₀) (t, z) = y
    have h : ((t, z) : T × Z) = (t, 0) + (0, z) := by simp
    rw [h, map_add, hz, add_sub_cancel]
  have h₃ := h₁.map_nhds_eq_of_surj h₂
  have h₄ : (fun p : T × Z => (p.1, f p)) '' {p | Q p} ∈ 𝓝 (t₀, f (t₀, z₀)) := by
    rw [← h₃]
    exact image_mem_map hQ
  filter_upwards [h₄] with q hq
  obtain ⟨⟨t, z⟩, hz, rfl⟩ := hq
  exact ⟨z, hz, rfl⟩

omit [CompleteSpace T] [CompleteSpace Y] [CompleteSpace Z] in
/-- Let `f (t, z)` be continuously differentiable at `(t₀, 0)`, and suppose that the partial
derivative with respect to `z` does not decrease the norm. Then for all `(t, z)` near `(t₀, 0)` the
equation `f (t, z) = f (t, 0)` implies `z = 0`. -/
theorem eventually_eq_zero_of_eq (hf : ContDiffAt ℝ 1 f (t₀, (0 : Z)))
    (hs : ∀ z, ‖z‖ ≤ ‖fderiv ℝ f (t₀, (0 : Z)) (0, z)‖) :
    ∀ᶠ q : T × Z in 𝓝 (t₀, 0), f q = f (q.1, 0) → q.2 = 0 := by
  have h₁ := (hf.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.def (half_pos one_pos)
  have h₂ : Tendsto (fun q : T × Z => (q, ((q.1, 0) : T × Z))) (𝓝 (t₀, 0))
      (𝓝 ((t₀, 0), (t₀, 0))) := by
    have h : Continuous fun q : T × Z => (q, ((q.1, 0) : T × Z)) := by fun_prop
    exact h.tendsto (t₀, 0)
  filter_upwards [h₂.eventually h₁] with q hq hfq
  have h₃ : q - ((q.1, 0) : T × Z) = (0, q.2) := by ext <;> simp
  simp only [h₃, hfq, sub_self, zero_sub, norm_neg] at hq
  have h₄ : ‖((0, q.2) : T × Z)‖ = ‖q.2‖ := by simp [Prod.norm_def]
  rw [h₄] at hq
  have h₅ := (hs q.2).trans hq
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg q.2])

omit [CompleteSpace T] [CompleteSpace Y] [CompleteSpace Z] in
/-- The partial derivative with respect to `z` is the derivative of the function on a line. -/
theorem hasDerivAt_partial (hf : ContDiffAt ℝ 1 f (t₀, (0 : Z))) (z : Z) :
    HasDerivAt (fun s : ℝ => f (t₀, s • z)) (fderiv ℝ f (t₀, (0 : Z)) (0, z)) 0 := by
  have h₁ : HasDerivAt (fun s : ℝ => ((t₀, s • z) : T × Z)) (0, z) 0 :=
    HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) t₀)
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const z)
  have h₂ := (hf.differentiableAt one_ne_zero).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h₂ h₁ (by simp)

end Implicit

end P0109.Twist
