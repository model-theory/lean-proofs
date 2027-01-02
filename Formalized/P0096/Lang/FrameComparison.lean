module

public import Formalized.P0096.Lang.RatioCriterion

/-!
# Checking regular pluricanonical forms on a system of local rings

The coordinate ring at a point is represented as a subring of the function
field. We separate two inputs: prime divisors with centers, and detection of
poles in height-one localizations. This file uses only elementary operations
on the local rings, together with P0096's chain rule.
-/

@[expose] public section

namespace P0096.RatioCriterion

variable {k K : Type} [Field k] [Field K] [Algebra k K] {d : ℕ}

/-- A tuple of local coordinates whose dual rational vector fields preserve
the local ring. -/
structure Frame (k : Type) [Field k] {K : Type} [Field K] [Algebra k K]
    (A : Subring K) (d : ℕ) extends Coordinates k K d where
  regular : ∀ i, x i ∈ A
  stable : ∀ i, ∀ z ∈ A, partialDeriv i z ∈ A

/-- Express a localization inside the function field, recording the inverse
of the denominator. -/
structure Localizes (A V : Subring K) : Prop where
  le : A ≤ V
  frac : ∀ z ∈ V, ∃ a ∈ A, ∃ b ∈ A, b⁻¹ ∈ V ∧ z = a / b

variable {A : Subring K} (u : Frame k A d)

theorem Frame.stable_localization {V : Subring K} (h : Localizes A V)
    (i : Fin d) (z : K) (hz : z ∈ V) : u.partialDeriv i z ∈ V := by
  obtain ⟨a, ha, b, hb, hbi, rfl⟩ := h.frac z hz
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact V.mul_mem (V.pow_mem hbi _) (V.sub_mem
    (V.mul_mem (h.le hb) (h.le (u.stable _ _ ha)))
    (V.mul_mem (h.le ha) (h.le (u.stable _ _ hb))))

variable [CharZero K] (c : Coordinates k K d)

theorem Frame.jac_ne_zero : c.jacobian u.x ≠ 0 :=
  u.toCoordinates.coord.jac_ne_zero c.coord

theorem Frame.jac_chain (v : Fin d → K) :
    c.jacobian v = c.jacobian u.x * u.jacobian v :=
  u.toCoordinates.coord.jac_chain c.coord.der (fun _ ↦ trivial)

theorem Frame.regular_at_localization {V : ValuationSubring K}
    (h : Localizes A V.toSubring) (hV : IsPrimeDivisor k d V)
    {m : ℕ} {g : K} (hg : c.IsRegular m g) :
    g / c.jacobian u.x ^ m ∈ V := by
  obtain ⟨a, ha, v, hv, hgv⟩ := hg V hV
  have hdet : u.jacobian v ∈ V.toSubring :=
    jac_mem (V := V.toSubring) (δ := fun i ↦ u.partialDeriv i) (u := v)
      fun i j ↦ u.stable_localization h i _ (hv j)
  have hcmp : g / c.jacobian u.x ^ m = a * u.jacobian v ^ m := by
    rw [hgv, u.jac_chain c v, mul_pow]
    have hn := u.jac_ne_zero c
    field_simp
  rw [hcmp]
  exact V.toSubring.mul_mem ha (V.toSubring.pow_mem hdet _)

/-- The pointwise condition for an arbitrary local frame. -/
theorem Frame.at_center {V : ValuationSubring K} (h : A ≤ V.toSubring)
    {m : ℕ} {g : K} (hg : g / c.jacobian u.x ^ m ∈ A) :
    ∃ a ∈ V, ∃ v : Fin d → K, (∀ j, v j ∈ V) ∧ g = a * c.jacobian v ^ m :=
  ⟨_, h hg, u.x, fun j ↦ h (u.regular j),
    (div_mul_cancel₀ _ (pow_ne_zero _ (u.jac_ne_zero c))).symm⟩

end P0096.RatioCriterion
