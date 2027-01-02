module

public import Formalized.P0149.Perturbation

/-!
# Matches modulo a plane

Write down the two possible obstructions to lifting a basis of the readouts of the
match set back to that set. A defect of additivity has to land in the plane. Failure
of independence after applying the readout forces an extra match in a thin subspace.
-/

@[expose] public section

open Module Function LinearMap

namespace P0149

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X E Y : Type*} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup E] [Module (ZMod p) E] [AddCommGroup Y] [Module (ZMod p) Y]
  (T : X →ₗ[ZMod p] E →ₗ[ZMod p] Y) (ℓ : E →ₗ[ZMod p] ZMod p) (a : E → Y)

/-- A point on the affine hyperplane where we get the prescribed value modulo the plane. -/
def hits (u : Plane p →ₗ[ZMod p] Y) (z : X) : Set E :=
  {y | ℓ y = 1 ∧ T z y - a y ∈ u.range}

/-- No match on the affine hyperplane, before passing to the quotient. -/
def Escapes (L : E →ₗ[ZMod p] Y) : Prop :=
  ∀ y, ℓ y = 1 → L y ≠ a y

/-- Error of interpolation at a linear combination. -/
def defect {s : ℕ} (v : Fin s → E) (c : Fin s → ZMod p) : Y :=
  a (∑ i, c i • v i) - ∑ i, c i • a (v i)

/-- A nonzero interpolation error in the image of the plane. -/
def BadA (u : Plane p →ₗ[ZMod p] Y) (z : X) (s : ℕ) : Prop :=
  ∃ (v : Fin s → E) (c : Fin s → ZMod p),
    LinearIndependent (ZMod p) v ∧ (∀ i, v i ∈ hits T ℓ a u z) ∧
      defect a v c ≠ 0 ∧ defect a v c ∈ u.range

variable [Finite E] [Finite Y] {T}

/-- The readout kills a nontrivial linear combination of independent matches. -/
def Rich.BadB (h : Rich T) (u : Plane p →ₗ[ZMod p] Y) (z : X) (s : ℕ) : Prop :=
  ∃ (v : Fin s → E) (c : Fin s → ZMod p) (f : (h.readout u).ker),
    let w := Fin.cons (f.val + ∑ i, c i • v i) v
    LinearIndependent (ZMod p) w ∧ ∀ i, w i ∈ hits T ℓ a u z

/-- Matches on a small set can be treated at once if both obstructions are absent. -/
def Rich.Good (h : Rich T) (K : ℕ) (u : Plane p →ₗ[ZMod p] Y) (z : X) : Prop :=
  Injective u ∧ Nat.card (hits T ℓ a u z) < K ∧
    (∀ s ≤ K, ¬ BadA T ℓ a u z s) ∧ ∀ s ≤ K, ¬ h.BadB ℓ a u z s

end

end P0149
