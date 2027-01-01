module

public import Formalized.P0109.General.Twist.Curves
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

/-!
# Twist moves act transitively near the base point

We use the notation of `Formalized.P0109.General.Twist.Curves`: `c` is a bracket, the vectors
`z₁, …, z_M` give the automorphisms `bₖ = exp (c zₖ)`, and `prodAt c z x` is the product of the
elements `xₖ bₖ xₖ⁻¹`.

Let `c₀` be the bracket of a compact Lie algebra, and suppose that the product of the `bₖ` is `1`
and that the directions of the twist moves at `x = 1` span the kernel of the derivative of the
product (`IsSpanning`). Then there is a neighbourhood of `(c₀, 1)` such that for all compact
brackets `c` and all tuples `x`, `x'` of automorphisms in this neighbourhood with the same product
there is a sequence of twist moves that transforms `x` into `x'` (`eventually_exists_gradMoves`).
The number of the moves is bounded. Moreover, the products of tuples near `1` fill a neighbourhood
of `1` (`eventually_exists_prodAt`).

The proof is an application of the implicit function theorem. All maps are smooth functions of the
bracket `c` too. So the neighbourhoods do not depend on `c`, as long as `c` is near `c₀`. This is
important for the transfer to other real closed fields.
-/

@[expose] public section

open NormedSpace TauCeti Filter Topology Set
open scoped RealInnerProductSpace

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace P0109.Twist

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {M : ℕ}

/-- The product of the automorphisms `exp (c (z k))` is `1` for every bracket `c`. For the bracket
`c₀` the directions of the twist moves span the kernel of the derivative of the product, and this
derivative is surjective. -/
structure IsSpanning (c₀ : V →L[ℝ] V →L[ℝ] V) (z : Fin M → V) : Prop where
  prod_eq_one : ∀ c : V →L[ℝ] V →L[ℝ] V, (List.ofFn (exps c z)).prod = 1
  span_eq : Submodule.span ℝ (range fun I : Finset (Fin M) => twistVec unitsRep (· ∈ I) (exps c₀ z)
    (grad c₀ (subProd (· ∈ I) (exps c₀ z) : (V →L[ℝ] V)ˣ))) =
      LinearMap.ker (prodDeriv unitsRep (exps c₀ z))
  range_eq : LinearMap.range (prodDeriv unitsRep (exps c₀ z)) = ⊤

/-! ### Trivial moves -/

section Trivial

variable {c : V →L[ℝ] V →L[ℝ] V} {z : Fin M → V}

theorem exps_zero : exps c (0 : Fin M → V) = 1 := by
  ext1 k
  simp [exps]

theorem gradMove_zero (I : Finset (Fin M)) (x : Fin M → (V →L[ℝ] V)ˣ) : gradMove c z I 0 x = x := by
  ext1 k
  simp [gradMove, twistMove, twistFactor]

theorem gradMoves_of_forall_eq_zero {s : Finset (Fin M) → ℝ} {l : List (Finset (Fin M))}
    (hs : ∀ I ∈ l, s I = 0) (x : Fin M → (V →L[ℝ] V)ˣ) : gradMoves c z s l x = x := by
  induction l generalizing x with
  | nil => rfl
  | cons I l ih =>
    rw [gradMoves, hs I List.mem_cons_self, gradMove_zero]
    exact ih (fun J hJ => hs J (List.mem_cons_of_mem _ hJ)) x

/-- If only one time is not `0`, then there is only one move. -/
theorem gradMoves_single {l : List (Finset (Fin M))} (hl : l.Nodup) {I : Finset (Fin M)}
    (hI : I ∈ l) (t : ℝ) (x : Fin M → (V →L[ℝ] V)ˣ) :
    gradMoves c z (Pi.single I t) l x = gradMove c z I t x := by
  induction l generalizing x with
  | nil => simp at hI
  | cons J l ih =>
    obtain ⟨hJ, hl⟩ := List.nodup_cons.1 hl
    rw [gradMoves]
    by_cases h : I = J
    · subst h
      rw [Pi.single_eq_same]
      refine gradMoves_of_forall_eq_zero (fun K hK => ?_) _
      rw [Pi.single_eq_of_ne (show K ≠ I from fun h => hJ (h ▸ hK))]
    · rw [Pi.single_eq_of_ne (Ne.symm h), gradMove_zero]
      exact ih hl (List.mem_of_ne_of_mem h hI) x

end Trivial

/-! ### Smoothness -/

section Smooth

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {p₀ : Z}
  {c : Z → V →L[ℝ] V →L[ℝ] V} (hc : ContDiffAt ℝ 1 c p₀)

include hc

theorem smoothUnitAt_exps {ξ : Z → Fin M → V} (hξ : ContDiffAt ℝ 1 ξ p₀) (k : Fin M) :
    SmoothUnitAt (fun p => exps (c p) (ξ p) k) p₀ :=
  SmoothUnitAt.expUnit (hc.clm_apply (contDiffAt_pi.1 hξ k))

theorem smoothUnitAt_conjs (z : Fin M → V) {x : Z → Fin M → (V →L[ℝ] V)ˣ}
    (hx : ∀ k, SmoothUnitAt (fun p => x p k) p₀) (k : Fin M) :
    SmoothUnitAt (fun p => conjs (c p) z (x p) k) p₀ :=
  ((hx k).mul (smoothUnitAt_exps hc contDiffAt_const k)).mul (hx k).inv

theorem smoothUnitAt_gradMoves (z : Fin M → V) {s : Z → Finset (Fin M) → ℝ}
    (hs : ContDiffAt ℝ 1 s p₀) (l : List (Finset (Fin M))) {x : Z → Fin M → (V →L[ℝ] V)ˣ}
    (hx : ∀ k, SmoothUnitAt (fun p => x p k) p₀) (k : Fin M) :
    SmoothUnitAt (fun p => gradMoves (c p) z (s p) l (x p) k) p₀ := by
  induction l generalizing x with
  | nil => exact hx k
  | cons I l ih =>
    refine ih (x := fun p => gradMove (c p) z I (s p I) (x p)) fun k => ?_
    refine SmoothUnitAt.twistMove _ (SmoothUnitAt.expUnit ((contDiffAt_pi.1 hs I).smul
      (hc.clm_apply (contDiffAt_grad hc ?_)))) (smoothUnitAt_exps hc contDiffAt_const) hx k
    exact (SmoothUnitAt.subProd _ (smoothUnitAt_conjs hc z hx)).1

/-- The coordinate `grad c (log g)` of an automorphism near `1` is a smooth function. -/
theorem contDiffAt_grad_log {g : Z → (V →L[ℝ] V)ˣ} (hg : SmoothUnitAt g p₀) (h1 : g p₀ = 1) :
    ContDiffAt ℝ 1 (fun p => grad (c p) (log (g p : V →L[ℝ] V))) p₀ := by
  refine contDiffAt_grad hc ?_
  have h : ContDiffAt ℝ 1 (log : (V →L[ℝ] V) → V →L[ℝ] V) (g p₀) := by
    rw [h1, Units.val_one]
    exact (analyticAt_log_one ℝ (V →L[ℝ] V)).contDiffAt
  exact h.comp p₀ hg.1

end Smooth

/-- The derivative of the coordinate `grad c (log g)` of a curve through `1`. -/
theorem hasDerivAt_grad_log {c : V →L[ℝ] V →L[ℝ] V} (hc : IsCompactBracket c)
    {g : ℝ → V →L[ℝ] V} {w : V} (hg : HasDerivAt g (c w) 0) (h1 : g 0 = 1) :
    HasDerivAt (fun t => grad c (log (g t))) w 0 := by
  have h₁ : DifferentiableAt ℝ (fun X : V →L[ℝ] V => grad c (log X)) 1 :=
    (contDiffAt_grad contDiffAt_const
      (analyticAt_log_one ℝ (V →L[ℝ] V)).contDiffAt).differentiableAt one_ne_zero
  have h₂ : ∀ {g : ℝ → V →L[ℝ] V}, HasDerivAt g (c w) 0 → g 0 = 1 →
      HasDerivAt (fun t => grad c (log (g t)))
        (fderiv ℝ (fun X : V →L[ℝ] V => grad c (log X)) 1 (c w)) 0 := fun {g} hg h1 => by
    have h := h₁.hasFDerivAt
    rw [← h1] at h ⊢
    exact h.comp_hasDerivAt 0 hg
  -- Compare with the curve `exp (t c w)`.
  have h₃ : HasDerivAt (fun t : ℝ => grad c (log (expUnit (t • c w) : V →L[ℝ] V))) w 0 := by
    have h : HasDerivAt (fun t : ℝ => t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    refine h.congr_of_eventuallyEq ?_
    have h₄ : Tendsto (fun t : ℝ => t • c w) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ => t • c w := by fun_prop
      simpa using h.tendsto 0
    filter_upwards [h₄.eventually (eventually_log_exp (V →L[ℝ] V))] with t ht
    rw [expUnit_coe, ht, ← map_smul, hc.grad_apply]
  have h₅ := (h₂ (hasDerivAt_expUnit (c w)) (by simp)).unique h₃
  rw [← h₅]
  exact h₂ hg h1

/-! ### The implicit function theorem -/

section Main

variable {c₀ : V →L[ℝ] V →L[ℝ] V} {z : Fin M → V}

/-- The element `prodAt` at `x = 1`. -/
theorem prodAt_one (hz : IsSpanning c₀ z) (c : V →L[ℝ] V →L[ℝ] V) : prodAt c z 1 = 1 := by
  rw [prodAt, conjs_one, hz.prod_eq_one]

/-- The coordinates of the product of the elements `xₖ bₖ xₖ⁻¹`, where `x` is
`exp (c (σ v)) exp (c ξ)`. -/
noncomputable def prodCoord (z : Fin M → V) (σ : V →L[ℝ] Fin M → V)
    (p : ((V →L[ℝ] V →L[ℝ] V) × (Fin M → V)) × V) : V :=
  grad p.1.1 (log (prodAt p.1.1 z (fun k => exps p.1.1 (σ p.2) k * exps p.1.1 p.1.2 k) :
    (V →L[ℝ] V)ˣ))

/-- The coordinates of the tuple that arises from `exp (c ξ)` by all twist moves with the times `s`,
followed by the multiplication by `exp (c (σ v))`. -/
noncomputable def moveCoord (z : Fin M → V) (σ : V →L[ℝ] Fin M → V)
    (p : ((V →L[ℝ] V →L[ℝ] V) × (Fin M → V)) × ((Finset (Fin M) → ℝ) × V)) (k : Fin M) : V :=
  grad p.1.1 (log ((exps p.1.1 (σ p.2.2) k *
    gradMoves p.1.1 z p.2.1 Finset.univ.toList (exps p.1.1 p.1.2) k : (V →L[ℝ] V)ˣ) :
      V →L[ℝ] V))

theorem contDiffAt_prodCoord (hz : IsSpanning c₀ z) (σ : V →L[ℝ] Fin M → V) :
    ContDiffAt ℝ 1 (prodCoord z σ) ((c₀, 0), 0) := by
  have hc : ContDiffAt ℝ 1 (fun p : ((V →L[ℝ] V →L[ℝ] V) × (Fin M → V)) × V => p.1.1)
      ((c₀, 0), 0) := by fun_prop
  refine contDiffAt_grad_log hc (SmoothUnitAt.prod (smoothUnitAt_conjs hc z fun k =>
    (smoothUnitAt_exps hc (by fun_prop) k).mul (smoothUnitAt_exps hc (by fun_prop) k))) ?_
  simp only [map_zero, exps_zero, Pi.one_apply, mul_one]
  exact prodAt_one hz c₀

theorem contDiffAt_moveCoord (z : Fin M → V) (σ : V →L[ℝ] Fin M → V) :
    ContDiffAt ℝ 1 (moveCoord z σ) ((c₀, 0), (0, 0)) := by
  have hc : ContDiffAt ℝ 1 (fun p : ((V →L[ℝ] V →L[ℝ] V) × (Fin M → V)) ×
      ((Finset (Fin M) → ℝ) × V) => p.1.1) ((c₀, 0), (0, 0)) := by fun_prop
  refine contDiffAt_pi.2 fun k => contDiffAt_grad_log hc ((smoothUnitAt_exps hc (by fun_prop) k).mul
    (smoothUnitAt_gradMoves hc z (by fun_prop) _ (smoothUnitAt_exps hc (by fun_prop)) k)) ?_
  simp only [map_zero, exps_zero]
  rw [gradMoves_of_forall_eq_zero (s := 0) fun _ _ => rfl]
  simp

/-- The partial derivative of `prodCoord` with respect to `v`. -/
theorem fderiv_prodCoord (hc₀ : IsCompactBracket c₀) (hz : IsSpanning c₀ z)
    (σ : V →L[ℝ] Fin M → V) (v : V) :
    fderiv ℝ (prodCoord z σ) ((c₀, 0), 0) (0, v) = prodDeriv unitsRep (exps c₀ z) (σ v) := by
  refine (hasDerivAt_partial (contDiffAt_prodCoord hz σ) v).unique ?_
  have h₄ := hasDerivAt_prodAt hc₀ z (σ v)
  rw [prodAt_one hz, Units.val_one, mul_one] at h₄
  refine (hasDerivAt_grad_log hc₀ h₄ ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · simp only [zero_smul, exps_zero, prodAt_one hz, Units.val_one]
  · simp only [prodCoord, exps_zero, Pi.one_apply, mul_one, map_smul]

/-- The partial derivative of `moveCoord` with respect to the time of one move. -/
theorem fderiv_moveCoord_single (hc₀ : IsCompactBracket c₀) (z : Fin M → V)
    (σ : V →L[ℝ] Fin M → V) (I : Finset (Fin M)) :
    fderiv ℝ (moveCoord z σ) ((c₀, 0), 0) (0, (Pi.single I 1, 0)) =
      twistVec unitsRep (· ∈ I) (exps c₀ z)
        (grad c₀ (subProd (· ∈ I) (exps c₀ z) : (V →L[ℝ] V)ˣ)) := by
  refine (hasDerivAt_partial (contDiffAt_moveCoord z σ) (Pi.single I 1, 0)).unique ?_
  refine hasDerivAt_pi.2 fun k => ?_
  refine (hasDerivAt_grad_log hc₀ (hasDerivAt_gradMove hc₀ z I k) ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  · rw [gradMove_zero]
    simp
  · have h : t • (Pi.single I 1 : Finset (Fin M) → ℝ) = Pi.single I t := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    simp only [moveCoord, Prod.smul_mk, smul_zero, map_zero, exps_zero, Pi.one_apply, one_mul, h]
    rw [gradMoves_single (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ I))]

/-- The partial derivative of `moveCoord` with respect to `v`. -/
theorem fderiv_moveCoord_right (hc₀ : IsCompactBracket c₀) (z : Fin M → V)
    (σ : V →L[ℝ] Fin M → V) (v : V) :
    fderiv ℝ (moveCoord z σ) ((c₀, 0), 0) (0, (0, v)) = σ v := by
  refine (hasDerivAt_partial (contDiffAt_moveCoord z σ) (0, v)).unique ?_
  refine hasDerivAt_pi.2 fun k => ?_
  refine (hasDerivAt_grad_log hc₀ (hasDerivAt_expUnit (c₀ (σ v k))) ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_)
  · simp
  · simp only [moveCoord, Prod.smul_mk, smul_zero, exps_zero, map_smul]
    rw [gradMoves_of_forall_eq_zero (s := 0) fun _ _ => rfl]
    simp [exps]

/-- If `σ` is a right inverse of the derivative of the product, then the partial derivative of
`moveCoord` with respect to the times and `v` is surjective. -/
theorem exists_fderiv_moveCoord_eq (hc₀ : IsCompactBracket c₀) (hz : IsSpanning c₀ z)
    {σ : V →L[ℝ] Fin M → V} (hσ : ∀ v, prodDeriv unitsRep (exps c₀ z) (σ v) = v)
    (y : Fin M → V) :
    ∃ q : (Finset (Fin M) → ℝ) × V, fderiv ℝ (moveCoord z σ) ((c₀, 0), 0) (0, q) = y := by
  let A : ((Finset (Fin M) → ℝ) × V) →ₗ[ℝ] Fin M → V :=
    (fderiv ℝ (moveCoord z σ) ((c₀, 0), 0)).toLinearMap ∘ₗ LinearMap.inr ℝ _ _
  suffices h : y ∈ LinearMap.range A from h
  have h₁ : y - σ (prodDeriv unitsRep (exps c₀ z) y) ∈ LinearMap.range A := by
    have h : y - σ (prodDeriv unitsRep (exps c₀ z) y) ∈
        LinearMap.ker (prodDeriv unitsRep (exps c₀ z)) := by
      rw [LinearMap.mem_ker, map_sub, hσ, sub_self]
    rw [← hz.span_eq] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨I, rfl⟩
    exact ⟨(Pi.single I 1, 0), fderiv_moveCoord_single hc₀ z σ I⟩
  have h₂ : σ (prodDeriv unitsRep (exps c₀ z) y) ∈ LinearMap.range A :=
    ⟨(0, _), fderiv_moveCoord_right hc₀ z σ _⟩
  simpa using Submodule.add_mem _ h₁ h₂

theorem grad_zero (c : V →L[ℝ] V →L[ℝ] V) : grad c 0 = 0 := by simp [grad]

/-- The coordinates of the tuple `gradMoves c z s l (exp (c ξ))` tend to `0`. -/
theorem tendsto_grad_log_gradMoves (z : Fin M → V) :
    Tendsto (fun p : ((V →L[ℝ] V →L[ℝ] V) × (Fin M → V)) × ((Finset (Fin M) → ℝ) × V) =>
      (((p.1.1, fun k => grad p.1.1 (log (gradMoves p.1.1 z p.2.1 Finset.univ.toList
        (exps p.1.1 p.1.2) k : V →L[ℝ] V))), p.2.2) :
          ((V →L[ℝ] V →L[ℝ] V) × (Fin M → V)) × V))
      (𝓝 ((c₀, 0), 0)) (𝓝 ((c₀, 0), 0)) := by
  have hc : ContDiffAt ℝ 1 (fun p : ((V →L[ℝ] V →L[ℝ] V) × (Fin M → V)) ×
      ((Finset (Fin M) → ℝ) × V) => p.1.1) ((c₀, 0), 0) := by fun_prop
  have h₁ : ∀ k, gradMoves c₀ z (0 : Finset (Fin M) → ℝ) Finset.univ.toList
      (exps c₀ (0 : Fin M → V)) k = 1 := fun k => by
    rw [gradMoves_of_forall_eq_zero (s := 0) fun _ _ => rfl, exps_zero]
    rfl
  have h₂ : ContDiffAt ℝ 1 (fun p : ((V →L[ℝ] V →L[ℝ] V) × (Fin M → V)) ×
      ((Finset (Fin M) → ℝ) × V) => (((p.1.1, fun k => grad p.1.1 (log (gradMoves p.1.1 z p.2.1
        Finset.univ.toList (exps p.1.1 p.1.2) k : V →L[ℝ] V))), p.2.2) :
          ((V →L[ℝ] V →L[ℝ] V) × (Fin M → V)) × V)) ((c₀, 0), 0) :=
    (hc.prodMk (contDiffAt_pi.2 fun k => contDiffAt_grad_log hc
      (smoothUnitAt_gradMoves hc z (by fun_prop) _ (smoothUnitAt_exps hc (by fun_prop)) k)
        (h₁ k))).prodMk (by fun_prop)
  have h₃ := h₂.continuousAt.tendsto
  simp only [Prod.fst_zero, Prod.snd_zero, h₁, Units.val_one, log_one, grad_zero] at h₃
  exact h₃

/-- If `g p` is a smooth family of units with `g p₀ = 1`, then for `p` near `p₀` the element `g p`
is an exponential for every compact bracket that has it as an automorphism. -/
theorem eventually_expUnit_eq_self {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p₀ : Z} {g : Z → (V →L[ℝ] V)ˣ} (hg : SmoothUnitAt g p₀) (h1 : g p₀ = 1) :
    ∀ᶠ p in 𝓝 p₀, ∀ c : V →L[ℝ] V →L[ℝ] V, IsCompactBracket c → g p ∈ autGroup c →
      expUnit (c (grad c (log (g p : V →L[ℝ] V)))) = g p := by
  have h : Tendsto (fun p => (g p : V →L[ℝ] V)) (𝓝 p₀) (𝓝 1) := by
    simpa [ContinuousAt, h1] using hg.1.continuousAt
  filter_upwards [h.eventually Twist.eventually_eq_expUnit] with p hp c hc hgc
  exact hp c (g p) rfl hc hgc

/-- **Twist moves act transitively near the base point.** For all compact brackets `c` near `c₀` and
all small vectors `ξₖ`, `ξ'ₖ` such that the tuples `exp (c ξₖ)` and `exp (c ξ'ₖ)` have the same
product, there are twist moves that transform the first tuple into the second one. There is one move
for every set of indices. -/
theorem eventually_exists_gradMoves (hc₀ : IsCompactBracket c₀) (hz : IsSpanning c₀ z) :
    ∀ᶠ p : ((V →L[ℝ] V →L[ℝ] V) × (Fin M → V)) × (Fin M → V) in 𝓝 ((c₀, 0), 0),
      IsCompactBracket p.1.1 →
        prodAt p.1.1 z (exps p.1.1 p.1.2) = prodAt p.1.1 z (exps p.1.1 p.2) →
          ∃ s, gradMoves p.1.1 z s Finset.univ.toList (exps p.1.1 p.1.2) = exps p.1.1 p.2 := by
  -- A right inverse `σ` of the derivative of the product.
  obtain ⟨σ₀, hσ₀⟩ := (prodDeriv unitsRep (exps c₀ z)).exists_rightInverse_of_surjective hz.range_eq
  let σ : V →L[ℝ] Fin M → V := LinearMap.toContinuousLinearMap σ₀
  have hσ : ∀ v, prodDeriv unitsRep (exps c₀ z) (σ v) = v := fun v => LinearMap.congr_fun hσ₀ v
  have hc : ContDiffAt ℝ 1 (fun p : ((V →L[ℝ] V →L[ℝ] V) × (Fin M → V)) ×
      ((Finset (Fin M) → ℝ) × V) => p.1.1) ((c₀, 0), 0) := by fun_prop
  have hy : ∀ k, SmoothUnitAt (fun p : ((V →L[ℝ] V →L[ℝ] V) × (Fin M → V)) ×
      ((Finset (Fin M) → ℝ) × V) => gradMoves p.1.1 z p.2.1 Finset.univ.toList
        (exps p.1.1 p.1.2) k) ((c₀, 0), 0) :=
    smoothUnitAt_gradMoves hc z (by fun_prop) _ (smoothUnitAt_exps hc (by fun_prop))
  have hy1 : ∀ k, gradMoves c₀ z (0 : Finset (Fin M) → ℝ) Finset.univ.toList
      (exps c₀ (0 : Fin M → V)) k = 1 := fun k => by
    rw [gradMoves_of_forall_eq_zero (s := 0) fun _ _ => rfl, exps_zero]
    rfl
  -- The automorphisms that occur are near `1`.
  have h₁ := eventually_all.2 fun k => eventually_expUnit_eq_self
    ((smoothUnitAt_exps hc (ξ := fun p => σ p.2.2) (by fun_prop) k).mul (hy k)) (by
      have h := hy1 k
      rw [exps_zero] at h
      simp [h, exps_zero])
  have h₂ := eventually_all.2 fun k => eventually_expUnit_eq_self (hy k) (hy1 k)
  -- The equation for the product determines `v`.
  have h₃ := (tendsto_grad_log_gradMoves (c₀ := c₀) z).eventually
    (eventually_eq_zero_of_eq (contDiffAt_prodCoord hz σ) fun v => by
      rw [fderiv_prodCoord hc₀ hz, hσ])
  have h₄ := eventually_exists_eq (contDiffAt_moveCoord (c₀ := c₀) z σ)
    (exists_fderiv_moveCoord_eq hc₀ hz hσ) (h₁.and (h₂.and h₃))
  have h₅ : moveCoord z σ ((c₀, 0), (0, 0)) = 0 := by
    ext1 k
    have h := hy1 k
    simp only [moveCoord, map_zero, exps_zero, Pi.one_apply, one_mul] at h ⊢
    rw [h, Units.val_one, log_one, grad_zero]
    rfl
  rw [h₅] at h₄
  filter_upwards [h₄] with ⟨⟨c, ξ⟩, ξ'⟩ hq hcc hP
  obtain ⟨⟨s, v⟩, ⟨hq₁, hq₂, hq₃⟩, hq₄⟩ := hq
  simp only at hcc hP hq₁ hq₂ hq₃ hq₄
  have hyc : ∀ k, gradMoves c z s Finset.univ.toList (exps c ξ) k ∈ autGroup c :=
    gradMoves_mem hcc s _ (exps_mem hcc ξ)
  -- The tuple `exp (c ξ')` is `exp (c (σ v)) y`, where `y` arises by the moves.
  have h₆ : ∀ k, exps c ξ' k =
      exps c (σ v) k * gradMoves c z s Finset.univ.toList (exps c ξ) k := fun k => by
    rw [← hq₁ k c hcc (Subgroup.mul_mem _ (exps_mem hcc _ k) (hyc k)), ← hq₄]
    rfl
  have h₇ : exps c (fun k => grad c (log (gradMoves c z s Finset.univ.toList (exps c ξ) k :
      V →L[ℝ] V))) = gradMoves c z s Finset.univ.toList (exps c ξ) :=
    funext fun k => hq₂ k c hcc (hyc k)
  -- The two tuples have the same product, so `v = 0`.
  have hv : v = 0 := by
    refine hq₃ ?_
    simp only [prodCoord, h₇, map_zero, exps_zero, Pi.one_apply, one_mul, ← h₆]
    rw [← hP]
    exact congrArg (fun g : (V →L[ℝ] V)ˣ => grad c (log (g : V →L[ℝ] V)))
      (prodAt_gradMoves hcc s _ (exps_mem hcc ξ)).symm
  refine ⟨s, funext fun k => ?_⟩
  rw [h₆ k, hv, map_zero, exps_zero, Pi.one_apply, one_mul]

/-- **The products of tuples near `1` fill a neighbourhood of `1`.** The neighbourhood does not
depend on the compact bracket `c` near `c₀`. -/
theorem eventually_exists_prodAt (hc₀ : IsCompactBracket c₀)
    (hprod : ∀ c : V →L[ℝ] V →L[ℝ] V, (List.ofFn (exps c z)).prod = 1)
    (hrange : LinearMap.range (prodDeriv unitsRep (exps c₀ z)) = ⊤) {U : Set (Fin M → V)}
    (hU : U ∈ 𝓝 0) :
    ∀ᶠ p : (V →L[ℝ] V →L[ℝ] V) × (V →L[ℝ] V) in 𝓝 (c₀, 1), IsCompactBracket p.1 →
      ∀ g ∈ autGroup p.1, (g : V →L[ℝ] V) = p.2 → ∃ ξ ∈ U, prodAt p.1 z (exps p.1 ξ) = g := by
  have hone : ∀ c : V →L[ℝ] V →L[ℝ] V, prodAt c z 1 = 1 := fun c => by
    rw [prodAt, conjs_one, hprod]
  have hc : ContDiffAt ℝ 1 (fun p : (V →L[ℝ] V →L[ℝ] V) × (Fin M → V) => p.1) (c₀, 0) := by
    fun_prop
  have hP : SmoothUnitAt (fun p : (V →L[ℝ] V →L[ℝ] V) × (Fin M → V) =>
      prodAt p.1 z (exps p.1 p.2)) (c₀, 0) :=
    SmoothUnitAt.prod (smoothUnitAt_conjs hc z (smoothUnitAt_exps hc (by fun_prop)))
  have hP1 : prodAt c₀ z (exps c₀ (0 : Fin M → V)) = 1 := by rw [exps_zero, hone]
  have hF := contDiffAt_grad_log hc hP hP1
  -- The partial derivative with respect to `ξ` is surjective.
  have hd : ∀ y : V, ∃ ξ : Fin M → V, fderiv ℝ (fun p : (V →L[ℝ] V →L[ℝ] V) × (Fin M → V) =>
      grad p.1 (log (prodAt p.1 z (exps p.1 p.2) : V →L[ℝ] V))) (c₀, 0) (0, ξ) = y := fun y => by
    obtain ⟨ξ, hξ⟩ := LinearMap.range_eq_top.1 hrange y
    refine ⟨ξ, ?_⟩
    have h := hasDerivAt_prodAt hc₀ z ξ
    rw [hone, Units.val_one, mul_one, hξ] at h
    exact (hasDerivAt_partial hF ξ).unique (hasDerivAt_grad_log hc₀ h (by
      rw [zero_smul, hP1, Units.val_one]))
  have hU' : ∀ᶠ p : (V →L[ℝ] V →L[ℝ] V) × (Fin M → V) in 𝓝 (c₀, 0), p.2 ∈ U :=
    (continuous_snd.tendsto (c₀, (0 : Fin M → V))).eventually hU
  have h₁ := eventually_exists_eq hF hd (hU'.and (eventually_expUnit_eq_self hP hP1))
  -- The coordinates of an automorphism near `1` are small.
  have h₂ : Tendsto (fun p : (V →L[ℝ] V →L[ℝ] V) × (V →L[ℝ] V) => (p.1, grad p.1 (log p.2)))
      (𝓝 (c₀, 1)) (𝓝 (c₀, grad c₀ (log (prodAt c₀ z (exps c₀ (0 : Fin M → V)) :
        V →L[ℝ] V)))) := by
    have h : ContDiffAt ℝ 1 (fun p : (V →L[ℝ] V →L[ℝ] V) × (V →L[ℝ] V) =>
        (p.1, grad p.1 (log p.2))) (c₀, 1) := by
      refine contDiffAt_fst.prodMk (contDiffAt_grad contDiffAt_fst ?_)
      exact (analyticAt_log_one ℝ (V →L[ℝ] V)).contDiffAt.comp (c₀, (1 : V →L[ℝ] V)) contDiffAt_snd
    rw [hP1, Units.val_one]
    exact h.continuousAt.tendsto
  have h₃ := (continuous_snd.tendsto (c₀, (1 : V →L[ℝ] V))).eventually
    (eventually_eq_expUnit (V := V))
  filter_upwards [h₂.eventually h₁, h₃] with ⟨c, X⟩ hp hX hcc g hg hgX
  obtain ⟨ξ, ⟨hξ, hξ'⟩, h⟩ := hp
  refine ⟨ξ, hξ, ?_⟩
  simp only at h hξ' hX hgX
  rw [← hξ' c hcc (prodAt_mem hcc (exps_mem hcc ξ)), h]
  exact hX c g hgX hcc hg

end Main

end P0109.Twist
