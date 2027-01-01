module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import PaperLib.RingTheory.LaurentSeries.CoeffDerivation
public import TauCeti.RingTheory.HahnSeries.Derivation

/-!
# P0117: the defect of a linear functional

Let `F` be a finite extension of a field `E`, and let `w` be a derivation of `F`. Let `e` be an
embedding of `E` in the field of Laurent series in `T = y⁻¹` over a field `K`. We think of `E` as a
field of rational functions in a variable `y`, and of `e` as the expansion at `y = ∞`. Suppose that
the derivation `w` acts on `E` as `D + ρ d/dy`, where `D` is a derivation of `K` and `ρ = w y` is an
element of `F`.

The **defect** of an `E`-linear functional `ℓ : F → E` is the map
`f ↦ D (ℓ f) + d/dy (ℓ (ρ f)) - ℓ (w f)` from `F` to the field of Laurent series.

* `P0117.Curves.coeffDeriv D`, `P0117.Curves.derivInfty`: the derivations `D` and `d/dy` of Laurent
  series in `T = y⁻¹`.
* `P0117.Curves.defect_smul`: the defect is linear over `E`.
* `P0117.Curves.exists_forall_defect_eq_zero`: a criterion for the vanishing of the defect. It has
  the form that finitely many coefficients of `ℓ` vanish, and their number does not depend on `ℓ`.
* `P0117.Curves.exists_eq_mul_of_defect_eq_zero`: if `ℓ ≠ 0` and `ℓ'` have defect zero, then `ℓ'` is
  `f ↦ ℓ (g f)` for a constant `g` of `w`.

We work with additive maps instead of derivations of the field of Laurent series, because Lean finds
two algebra structures on this field, which are equal only up to a proof.
-/

@[expose] public section

open HahnSeries

namespace P0117.Curves

/-! ### Derivations of Laurent series -/

section Laurent

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The product rule for the action of a derivation on the coefficients. -/
theorem coeffDerivation_mul {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (D : Derivation k K K) (x y : K⟦Γ⟧) : HahnSeries.coeffDerivation D (x * y) =
      x * HahnSeries.coeffDerivation D y + y * HahnSeries.coeffDerivation D x := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

/-- The product rule for the derivation that multiplies the coefficient at `γ` by `w γ`. -/
theorem weightDerivation_mul {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : Γ →+ K) (x y : K⟦Γ⟧) :
    weightDerivation w (x * y) = x * weightDerivation w y + y * weightDerivation w x := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

/-- The derivation `D` of `K`, applied to the coefficients of a Laurent series. -/
noncomputable def coeffDeriv (D : Derivation k K K) : K⟦ℤ⟧ →+ K⟦ℤ⟧ where
  toFun x := HahnSeries.coeffDerivation (Γ := ℤ) D x
  map_zero' := map_zero _
  map_add' := map_add _

@[simp]
theorem coeff_coeffDeriv (D : Derivation k K K) (x : K⟦ℤ⟧) (m : ℤ) :
    (coeffDeriv D x).coeff m = D (x.coeff m) :=
  HahnSeries.coeff_coeffDerivation D x m

/-- The product rule for `coeffDeriv D`. -/
theorem coeffDeriv_mul (D : Derivation k K K) (x y : K⟦ℤ⟧) :
    coeffDeriv D (x * y) = x * coeffDeriv D y + y * coeffDeriv D x :=
  coeffDerivation_mul D x y

/-- The derivation `d/dy` of the field of Laurent series in `T = y⁻¹`. It maps `T ^ n` to
`- n T ^ (n + 1)`. -/
noncomputable def derivInfty : K⟦ℤ⟧ →+ K⟦ℤ⟧ where
  toFun x := -(single 1 1 * weightDerivation (Int.castAddHom K) x)
  map_zero' := by rw [map_zero, mul_zero, neg_zero]
  map_add' x y := by rw [map_add, mul_add, neg_add]

/-- The derivative of `y ^ (-m)` with respect to `y` is `-m y ^ (-m - 1)`. -/
theorem coeff_derivInfty (x : K⟦ℤ⟧) (m : ℤ) :
    (derivInfty x).coeff (m + 1) = -(m * x.coeff m) := by
  change (-(single 1 1 * weightDerivation (Int.castAddHom K) x)).coeff (m + 1) = _
  rw [coeff_neg, coeff_single_mul_add, coeff_weightDerivation, one_mul, Int.coe_castAddHom]

/-- A derivative with respect to `y` has no residue: the coefficient of `y⁻¹` is zero. -/
theorem coeff_one_derivInfty (x : K⟦ℤ⟧) : (derivInfty x).coeff 1 = 0 := by
  have h := coeff_derivInfty x 0
  rwa [zero_add, Int.cast_zero, zero_mul, neg_zero] at h

/-- The product rule for `d/dy`. -/
theorem derivInfty_mul (x y : K⟦ℤ⟧) :
    derivInfty (x * y) = x * derivInfty y + y * derivInfty x := by
  change -(single 1 1 * weightDerivation (Int.castAddHom K) (x * y)) =
    x * -(single 1 1 * weightDerivation (Int.castAddHom K) y) +
      y * -(single 1 1 * weightDerivation (Int.castAddHom K) x)
  rw [weightDerivation_mul]
  ring

/-- If `x` starts at `a` and `y` starts at `b`, then `x y` does not start before `a + b`. -/
theorem coeff_mul_eq_zero {x y : K⟦ℤ⟧} {a b : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) {m : ℤ} (hm : m < a + b) : (x * y).coeff m = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have h1 := (Finset.mem_antidiagonal.1 hij).2.2
  by_cases h2 : ij.1 < a
  · rw [hx _ h2, zero_mul]
  · rw [hy _ (by omega), mul_zero]

end Laurent

/-! ### The defect -/

section Defect

variable {k K E F : Type*} [Field k] [Field K] [Field E] [Field F] [Algebra k K] [Algebra k F]
  [Algebra E F]

/-- The **defect** of a linear functional `ℓ : F → E`. Here `E` is embedded in the field of Laurent
series over `K` by `e`, and `ρ = w y`. -/
noncomputable def defect (D : Derivation k K K) (w : Derivation k F F) (ρ : F) (e : E →+* K⟦ℤ⟧)
    (ℓ : F →ₗ[E] E) : F →+ K⟦ℤ⟧ where
  toFun f := coeffDeriv D (e (ℓ f)) + derivInfty (e (ℓ (ρ * f))) - e (ℓ (w f))
  map_zero' := by simp
  map_add' f g := by
    simp only [map_add, mul_add]
    abel

variable {D : Derivation k K K} {w : Derivation k F F} {ρ : F} {e : E →+* K⟦ℤ⟧}

theorem defect_apply (ℓ : F →ₗ[E] E) (f : F) : defect D w ρ e ℓ f =
    coeffDeriv D (e (ℓ f)) + derivInfty (e (ℓ (ρ * f))) - e (ℓ (w f)) := rfl

/-- The coefficient of the defect at `T = y⁻¹`. -/
theorem coeff_one_defect (ℓ : F →ₗ[E] E) (f : F) : (defect D w ρ e ℓ f).coeff 1 =
    D ((e (ℓ f)).coeff 1) - (e (ℓ (w f))).coeff 1 := by
  rw [defect_apply, coeff_sub, coeff_add, coeff_one_derivInfty, add_zero, coeff_coeffDeriv]

/-- The defect is linear over `E`, if the derivation `w` acts on `E` as `D + ρ d/dy`. -/
theorem defect_smul (hE : ∀ z : E, ∃ z₁ z₂ : E,
      w (algebraMap E F z) = algebraMap E F z₁ + ρ * algebraMap E F z₂ ∧
      e z₁ = coeffDeriv D (e z) ∧ e z₂ = derivInfty (e z)) (ℓ : F →ₗ[E] E) (z : E) (f : F) :
    defect D w ρ e ℓ (z • f) = e z * defect D w ρ e ℓ f := by
  obtain ⟨z₁, z₂, h, h₁, h₂⟩ := hE z
  have h3 : w (z • f) = z • w f + z₁ • f + z₂ • (ρ * f) := by
    rw [Algebra.smul_def, w.leibniz, h, smul_eq_mul, smul_eq_mul, Algebra.smul_def,
      Algebra.smul_def, Algebra.smul_def]
    ring
  rw [defect_apply, defect_apply, h3, mul_smul_comm]
  simp only [map_add, map_smul, smul_eq_mul, map_mul, coeffDeriv_mul, derivInfty_mul, h₁, h₂]
  ring

/-- If two functionals have defect zero, then they differ by a constant of `w`. -/
theorem exists_eq_mul_of_defect_eq_zero [FiniteDimensional E F] {ℓ ℓ' : F →ₗ[E] E} (h0 : ℓ ≠ 0)
    (h : ∀ f, defect D w ρ e ℓ f = 0) (h' : ∀ f, defect D w ρ e ℓ' f = 0) :
    ∃ g : F, w g = 0 ∧ ∀ f, ℓ' f = ℓ (g * f) := by
  let Φ : F →ₗ[E] Module.Dual E F := (LinearMap.mul E F).compr₂ ℓ
  have hΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    by_contra hg0
    refine h0 (LinearMap.ext fun f => ?_)
    have h1 : Φ g (g⁻¹ * f) = 0 := by rw [hg]; rfl
    rwa [LinearMap.compr₂_apply, LinearMap.mul_apply', mul_inv_cancel_left₀ hg0] at h1
  have hn : ∀ g : F, (∀ f, ℓ (g * f) = 0) → g = 0 := fun g hg =>
    hΦ ((LinearMap.ext hg).trans (map_zero Φ).symm)
  obtain ⟨g, hg⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := E) (V := F)).symm).1 hΦ ℓ'
  have hg' : ∀ f, ℓ' f = ℓ (g * f) := fun f => (LinearMap.congr_fun hg f).symm
  refine ⟨g, hn _ fun f => e.injective ?_, hg'⟩
  have h1 := h' f
  have h2 := h (g * f)
  rw [defect_apply] at h1 h2
  rw [hg', hg', hg', ← mul_assoc, mul_comm g ρ, mul_assoc] at h1
  rw [w.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_add] at h2
  rw [map_zero, mul_comm (w g) f]
  linear_combination h1 - h2

/-- The coefficients of finitely many Laurent series vanish below a common bound. -/
theorem exists_forall_coeff_eq_zero {ι : Type*} [Finite ι] (x : ι → K⟦ℤ⟧) :
    ∃ n : ℕ, ∀ i, ∀ m < -(n : ℤ), (x i).coeff m = 0 := by
  cases nonempty_fintype ι
  refine ⟨Finset.univ.sup fun i => (-(x i).order).toNat, fun i m hm => ?_⟩
  have h : (-(x i).order).toNat ≤ Finset.univ.sup fun i => (-(x i).order).toNat :=
    Finset.le_sup (f := fun i => (-(x i).order).toNat) (Finset.mem_univ i)
  exact coeff_eq_zero_of_lt_order (by omega)

/-- A criterion for the vanishing of the defect. Let `b` be a basis of `F` over `E`. There is a
bound `c`, which does not depend on the functional `ℓ`, with the following property. Suppose that
the expansions of all `ℓ (b j)` start after `T ^ c`, and that the coefficient of the defect at `T`
is zero for all elements `e₁ y ^ a (b j)`. Then the defect is zero. -/
theorem exists_forall_defect_eq_zero {ι : Type*} [Finite ι] (b : Module.Basis ι E F)
    (hE : ∀ z : E, ∃ z₁ z₂ : E,
      w (algebraMap E F z) = algebraMap E F z₁ + ρ * algebraMap E F z₂ ∧
      e z₁ = coeffDeriv D (e z) ∧ e z₂ = derivInfty (e z))
    {y e₁ : E} (hy : e y = single (-1) 1) (he₁ : e₁ ≠ 0) :
    ∃ c : ℕ, ∀ ℓ : F →ₗ[E] E, (∀ j, ∀ m < (c : ℤ) + 1, (e (ℓ (b j))).coeff m = 0) →
      (∀ j, ∀ a : ℕ, (defect D w ρ e ℓ ((e₁ * y ^ a) • b j)).coeff 1 = 0) →
      ∀ f, defect D w ρ e ℓ f = 0 := by
  cases nonempty_fintype ι
  obtain ⟨n₁, hn₁⟩ := exists_forall_coeff_eq_zero fun p : ι × ι => e (b.repr (ρ * b p.1) p.2)
  obtain ⟨n₂, hn₂⟩ := exists_forall_coeff_eq_zero fun p : ι × ι => e (b.repr (w (b p.1)) p.2)
  obtain ⟨n₃, hn₃⟩ := exists_forall_coeff_eq_zero fun _ : Unit => e e₁
  refine ⟨n₁ + n₂ + n₃, fun ℓ h0 h1 => ?_⟩
  have key : ∀ (f : F) (n : ℕ), (∀ i, ∀ m < -(n : ℤ), (e (b.repr f i)).coeff m = 0) →
      ∀ m < ((n₁ + n₂ + n₃ : ℕ) : ℤ) + 1 - n, (e (ℓ f)).coeff m = 0 := fun f n hf m hm => by
    rw [← b.sum_repr f, map_sum, map_sum, coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul, map_mul]
    exact coeff_mul_eq_zero (hf i) (h0 i) (by omega)
  have h2 : ∀ j, ∀ m < (n₃ : ℤ) + 1, (defect D w ρ e ℓ (b j)).coeff m = 0 := fun j m hm => by
    have h3 := coeff_derivInfty (e (ℓ (ρ * b j))) (m - 1)
    rw [sub_add_cancel, key _ n₁ (fun i => hn₁ (j, i)) _ (by push_cast; omega), mul_zero,
      neg_zero] at h3
    rw [defect_apply, coeff_sub, coeff_add, coeff_coeffDeriv, h3,
      h0 j m (by push_cast; omega), key _ n₂ (fun i => hn₂ (j, i)) _ (by push_cast; omega),
      map_zero, add_zero, sub_zero]
  have h3 : ∀ j, defect D w ρ e ℓ (b j) = 0 := fun j => by
    have h4 : e e₁ * defect D w ρ e ℓ (b j) = 0 := by
      ext m
      rw [coeff_zero]
      rcases lt_or_ge m 1 with hm | hm
      · exact coeff_mul_eq_zero (hn₃ ()) (h2 j) (by omega)
      · obtain ⟨a, rfl⟩ : ∃ a : ℕ, m = a + 1 := ⟨(m - 1).toNat, by omega⟩
        have h5 := h1 j a
        rwa [defect_smul hE, map_mul, map_pow, hy, single_pow, one_pow, mul_comm (e e₁), mul_assoc,
          coeff_single_mul, one_mul, nsmul_eq_mul, mul_neg_one, sub_neg_eq_add, add_comm] at h5
    exact (mul_eq_zero.1 h4).resolve_left ((map_ne_zero e).2 he₁)
  intro f
  rw [← b.sum_repr f, map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [defect_smul hE, h3, mul_zero]

end Defect

end P0117.Curves
