module

public import Formalized.P0109.General.Twist.Smooth
public import Formalized.P0109.General.Twist.Span
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Products of conjugates, twist moves, and their derivatives

Let `c` be a bracket on `V` as in `Formalized.P0109.General.Twist.Bracket`, and let `z₁, …, z_M` be
vectors. They give the automorphisms `bₖ = exp (c zₖ)` (`exps c z`). For automorphisms
`x₁, …, x_M` let `prodAt c z x` be the product of the elements `xₖ bₖ xₖ⁻¹`.

Let `I` be a set of indices, and let `p` be the product of the `xₖ bₖ xₖ⁻¹` with `k ∈ I`. The
automorphisms `exp (s c (grad c p))`, `s ∈ ℝ`, commute with `p`. So the twist move with this
automorphism (`gradMove`) does not change the product (`prodAt_gradMove`).

We compute two derivatives at the point `x = 1`: the derivative of the product
(`hasDerivAt_prodAt`), and the derivative of a twist move with respect to `s`
(`hasDerivAt_gradMove`). They are given by the linear maps `prodDeriv` and the vectors `twistVec`
of `Formalized.P0109.General.Twist.Span`.
-/

@[expose] public section

open NormedSpace TauCeti Filter Topology Set
open scoped RealInnerProductSpace commutatorElement

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace P0109.Twist

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {M : ℕ}

/-- The automorphisms `exp (c (ξ k))`. -/
noncomputable def exps (c : V →L[ℝ] V →L[ℝ] V) (ξ : Fin M → V) (k : Fin M) : (V →L[ℝ] V)ˣ :=
  expUnit (c (ξ k))

/-- The elements `xₖ bₖ xₖ⁻¹` with `bₖ = exp (c (z k))`. -/
noncomputable def conjs (c : V →L[ℝ] V →L[ℝ] V) (z : Fin M → V) (x : Fin M → (V →L[ℝ] V)ˣ)
    (k : Fin M) : (V →L[ℝ] V)ˣ :=
  x k * exps c z k * (x k)⁻¹

/-- The product of the elements `xₖ bₖ xₖ⁻¹`. -/
noncomputable def prodAt (c : V →L[ℝ] V →L[ℝ] V) (z : Fin M → V) (x : Fin M → (V →L[ℝ] V)ˣ) :
    (V →L[ℝ] V)ˣ :=
  (List.ofFn (conjs c z x)).prod

/-- The twist move `(I, t)` with `t = exp (s c (grad c p))`, where `p` is the product of the
elements `xₖ bₖ xₖ⁻¹` with `k ∈ I`. -/
noncomputable def gradMove (c : V →L[ℝ] V →L[ℝ] V) (z : Fin M → V) (I : Finset (Fin M)) (s : ℝ)
    (x : Fin M → (V →L[ℝ] V)ˣ) : Fin M → (V →L[ℝ] V)ˣ :=
  twistMove (· ∈ I) (expUnit (s • c (grad c (subProd (· ∈ I) (conjs c z x) : (V →L[ℝ] V)ˣ))))
    (exps c z) x

/-- Several twist moves, one after the other. The move with the set `I` has the time `s I`. -/
noncomputable def gradMoves (c : V →L[ℝ] V →L[ℝ] V) (z : Fin M → V) (s : Finset (Fin M) → ℝ) :
    List (Finset (Fin M)) → (Fin M → (V →L[ℝ] V)ˣ) → Fin M → (V →L[ℝ] V)ˣ
  | [], x => x
  | I :: l, x => gradMoves c z s l (gradMove c z I (s I) x)

/-- The natural representation of the units of `End V` on `V`. -/
noncomputable def unitsRep : Representation ℝ (V →L[ℝ] V)ˣ V :=
  (ContinuousLinearMap.toLinearMapRingHom : (V →L[ℝ] V) →+* V →ₗ[ℝ] V).toMonoidHom.comp
    (Units.coeHom (V →L[ℝ] V))

omit [FiniteDimensional ℝ V] in
theorem unitsRep_apply (g : (V →L[ℝ] V)ˣ) (v : V) : unitsRep g v = (g : V →L[ℝ] V) v := rfl

theorem conjs_one (c : V →L[ℝ] V →L[ℝ] V) (z : Fin M → V) : conjs c z 1 = exps c z := by
  ext1 k
  simp [conjs]

/-! ### Twist moves and automorphisms -/

section Aut

variable {c : V →L[ℝ] V →L[ℝ] V} (hc : IsCompactBracket c) {z : Fin M → V}
  {x : Fin M → (V →L[ℝ] V)ˣ}

theorem subProd_mem {G : Type*} [Group G] (H : Subgroup G) {N : ℕ} (I : Fin N → Prop)
    [DecidablePred I] {a : Fin N → G} (ha : ∀ k, a k ∈ H) : subProd I a ∈ H := by
  refine Subgroup.list_prod_mem _ fun g hg => ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hg
  by_cases h : I k
  · simpa [h] using ha k
  · simp [h]

theorem twistMove_mem {G : Type*} [Group G] (H : Subgroup G) {N : ℕ} (I : Fin N → Prop)
    [DecidablePred I] {t : G} {b x : Fin N → G} (ht : t ∈ H) (hb : ∀ k, b k ∈ H)
    (hx : ∀ k, x k ∈ H) (k : Fin N) : twistMove I t b x k ∈ H := by
  refine H.mul_mem ?_ (hx k)
  by_cases h : I k
  · simpa [twistFactor, h] using ht
  · simp only [twistFactor, h, ite_false]
    have hr := subProd_mem H (fun i => I i ∧ k < i) fun i =>
      H.mul_mem (H.mul_mem (hx i) (hb i)) (H.inv_mem (hx i))
    exact H.mul_mem (H.mul_mem (H.mul_mem ht hr) (H.inv_mem ht)) (H.inv_mem hr)

/-- The automorphism `exp (s c (grad c p))` commutes with `p`. -/
theorem commute_expUnit_grad {p : (V →L[ℝ] V)ˣ} (hp : p ∈ autGroup c) (hc : IsCompactBracket c)
    (s : ℝ) : Commute (expUnit (s • c (grad c p))) p := by
  have h : (p : V →L[ℝ] V) * (s • c (grad c p)) * (p⁻¹ : (V →L[ℝ] V)ˣ) = s • c (grad c p) := by
    rw [mul_smul_comm, smul_mul_assoc, ← hp, hc.map_grad_self hp]
  have h₁ := expUnit_units_conj p (s • c (grad c p))
  rw [h] at h₁
  exact (eq_mul_inv_iff_mul_eq.1 h₁)

include hc

theorem exps_mem (ξ : Fin M → V) (k : Fin M) : exps c ξ k ∈ autGroup c := hc.expUnit_mem _

theorem conjs_mem (hx : ∀ k, x k ∈ autGroup c) (k : Fin M) : conjs c z x k ∈ autGroup c :=
  Subgroup.mul_mem _ (Subgroup.mul_mem _ (hx k) (exps_mem hc z k)) (Subgroup.inv_mem _ (hx k))

theorem prodAt_mem (hx : ∀ k, x k ∈ autGroup c) : prodAt c z x ∈ autGroup c := by
  refine Subgroup.list_prod_mem _ fun g hg => ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hg
  exact conjs_mem hc hx k

theorem gradMove_mem (hx : ∀ k, x k ∈ autGroup c) (I : Finset (Fin M)) (s : ℝ) (k : Fin M) :
    gradMove c z I s x k ∈ autGroup c := by
  refine twistMove_mem _ _ ?_ (exps_mem hc z) hx k
  rw [← map_smul]
  exact hc.expUnit_mem _

/-- Twist moves do not change the product. -/
theorem prodAt_gradMove (hx : ∀ k, x k ∈ autGroup c) (I : Finset (Fin M)) (s : ℝ) :
    prodAt c z (gradMove c z I s x) = prodAt c z x :=
  prod_conj_twistMove (commute_expUnit_grad (subProd_mem _ _ (conjs_mem hc hx)) hc s)

theorem gradMoves_mem (s : Finset (Fin M) → ℝ) (l : List (Finset (Fin M)))
    (hx : ∀ k, x k ∈ autGroup c) (k : Fin M) : gradMoves c z s l x k ∈ autGroup c := by
  induction l generalizing x with
  | nil => exact hx k
  | cons I l ih => exact ih (gradMove_mem hc hx I (s I))

theorem prodAt_gradMoves (s : Finset (Fin M) → ℝ) (l : List (Finset (Fin M)))
    (hx : ∀ k, x k ∈ autGroup c) : prodAt c z (gradMoves c z s l x) = prodAt c z x := by
  induction l generalizing x with
  | nil => rfl
  | cons I l ih => exact (ih (gradMove_mem hc hx I (s I))).trans (prodAt_gradMove hc hx I (s I))

end Aut

/-! ### Derivatives -/

section Deriv

variable {c : V →L[ℝ] V →L[ℝ] V}

theorem hasDerivAt_expUnit (X : V →L[ℝ] V) :
    HasDerivAt (fun t : ℝ => (expUnit (t • X) : V →L[ℝ] V)) X 0 := by
  simpa using hasDerivAt_exp_smul_const X (0 : ℝ)

theorem hasDerivAt_expUnit_inv (X : V →L[ℝ] V) :
    HasDerivAt (fun t : ℝ => (((expUnit (t • X))⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)) (-X) 0 := by
  simpa [← expUnit_neg] using hasDerivAt_expUnit (-X)

omit [FiniteDimensional ℝ V] in
/-- For an automorphism `g` one has `g (c v) = c (g v) g`. -/
theorem mul_map_eq {g : (V →L[ℝ] V)ˣ} (hg : g ∈ autGroup c) (v : V) :
    (g : V →L[ℝ] V) * c v = c ((g : V →L[ℝ] V) v) * g := by
  rw [hg v, mul_assoc, Units.inv_mul, mul_one]

/-- The derivative of a product of conjugates. -/
theorem hasDerivAt_prod_conj {N : ℕ} {b : Fin N → (V →L[ℝ] V)ˣ} (hb : ∀ k, b k ∈ autGroup c)
    (ξ : Fin N → V) :
    HasDerivAt (fun t : ℝ => (((List.ofFn fun k =>
      expUnit (t • c (ξ k)) * b k * (expUnit (t • c (ξ k)))⁻¹).prod : (V →L[ℝ] V)ˣ) : V →L[ℝ] V))
      (c (prodDeriv unitsRep b ξ) * ((List.ofFn b).prod : (V →L[ℝ] V)ˣ)) 0 := by
  induction N with
  | zero => simpa [prodDeriv_apply] using hasDerivAt_const (0 : ℝ) (1 : V →L[ℝ] V)
  | succ N ih =>
    have h₁ : HasDerivAt (fun t : ℝ => (expUnit (t • c (ξ 0)) : V →L[ℝ] V) * b 0 *
        ((expUnit (t • c (ξ 0)))⁻¹ : (V →L[ℝ] V)ˣ)) (c (ξ 0) * b 0 - b 0 * c (ξ 0)) 0 := by
      convert ((hasDerivAt_expUnit (c (ξ 0))).mul_const (b 0 : V →L[ℝ] V)).mul
        (hasDerivAt_expUnit_inv (c (ξ 0))) using 1
      simp [sub_eq_add_neg]
    have h₂ := h₁.mul (ih (fun k => hb k.succ) fun k => ξ k.succ)
    simp only [List.ofFn_succ, List.prod_cons, Units.val_mul]
    convert h₂ using 1
    set D := prodDeriv unitsRep (fun i => b i.succ) fun i => ξ i.succ with hD
    have h₃ : ((List.ofFn fun k : Fin N => expUnit ((0 : ℝ) • c (ξ k.succ)) * b k.succ *
        (expUnit ((0 : ℝ) • c (ξ k.succ)))⁻¹).prod : (V →L[ℝ] V)ˣ) =
          (List.ofFn fun i => b i.succ).prod := by simp
    rw [h₃, prodDeriv_succ, ← hD, map_add, map_sub, unitsRep_apply, unitsRep_apply, add_mul,
      sub_mul, ← mul_assoc (c ((b 0 : V →L[ℝ] V) (ξ 0))), ← mul_assoc (c ((b 0 : V →L[ℝ] V) D)),
      ← mul_map_eq (hb 0), ← mul_map_eq (hb 0)]
    simp only [zero_smul, expUnit_zero, inv_one, Units.val_one, mul_one, one_mul]
    noncomm_ring

/-- The derivative of the product at `x = 1`. -/
theorem hasDerivAt_prodAt (hc : IsCompactBracket c) (z ξ : Fin M → V) :
    HasDerivAt (fun t : ℝ => (prodAt c z (exps c (t • ξ)) : V →L[ℝ] V))
      (c (prodDeriv unitsRep (exps c z) ξ) * prodAt c z 1) 0 := by
  have h := hasDerivAt_prod_conj (exps_mem hc z) ξ
  have h₂ : ∀ t : ℝ, conjs c z (exps c (t • ξ)) = fun k =>
      expUnit (t • c (ξ k)) * exps c z k * (expUnit (t • c (ξ k)))⁻¹ := fun t => by
    ext1 k
    simp only [conjs, exps, Pi.smul_apply, map_smul]
  rw [prodAt, conjs_one]
  simpa only [prodAt, h₂] using h

/-- The derivative of a twist move at `x = 1`. -/
theorem hasDerivAt_gradMove (hc : IsCompactBracket c) (z : Fin M → V) (I : Finset (Fin M))
    (k : Fin M) :
    HasDerivAt (fun t : ℝ => (gradMove c z I t 1 k : V →L[ℝ] V))
      (c (twistVec unitsRep (· ∈ I) (exps c z)
        (grad c (subProd (· ∈ I) (exps c z) : (V →L[ℝ] V)ˣ)) k)) 0 := by
  set w := grad c (subProd (· ∈ I) (exps c z) : (V →L[ℝ] V)ˣ) with hw
  have h₂ : ∀ t : ℝ, gradMove c z I t 1 k =
      if k ∈ I then expUnit (t • c w) else ⁅expUnit (t • c w), tailProd (· ∈ I) (exps c z) k⁆ := by
    intro t
    simp only [gradMove, conjs_one, twistMove, twistFactor, Pi.one_apply, mul_one, one_mul, inv_one]
    rfl
  simp only [h₂]
  by_cases h : k ∈ I
  · simpa [h, twistVec] using hasDerivAt_expUnit (c w)
  · set r := tailProd (· ∈ I) (exps c z) k with hr
    have hrmem : r ∈ autGroup c := subProd_mem _ _ (exps_mem hc z)
    have h₃ := (((hasDerivAt_expUnit (c w)).mul_const (r : V →L[ℝ] V)).mul
      (hasDerivAt_expUnit_inv (c w))).mul_const ((r⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)
    simp only [h, ite_false, commutatorElement_def, Units.val_mul, twistVec]
    convert h₃ using 1
    simp only [zero_smul, expUnit_zero, inv_one, Units.val_one, mul_one, one_mul, mul_neg]
    rw [map_sub, unitsRep_apply, hrmem w, add_mul, neg_mul, mul_assoc (c w), Units.mul_inv,
      mul_one, sub_eq_add_neg]

end Deriv

end P0109.Twist
