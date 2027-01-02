module

public import Formalized.P0149.Rank

/-!
# Rigidity of the packing test on a single coset

For an approximating representative g the functions Q(z+h+x) and Q(z+h+g) agree
identically in h, provided the scalar ranks of the polar form are sufficiently high.
The single equation at h = 0 and the vanishing of the linear term will be used separately.
-/

@[expose] public section

open Module Function LinearMap

namespace P0149

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y : Type*}
  [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y]

theorem polar_comm (B : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (x y : X) :
    polar B x y = polar B y x := by
  simp only [polar, LinearMap.add_apply, flip_apply, add_comm]

theorem quad_increment (B : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (k h w : X) :
    quad B (k + h + w) = quad B (h + w) ↔
      polar B k h = -(quad B k + polar B k w) := by
  rw [add_assoc, quad_add B k, map_add]
  constructor
  · intro he
    calc
      _ = (quad B k + quad B (h + w) + (polar B k h + polar B k w)) -
            quad B (h + w) - (quad B k + polar B k w) := by abel
      _ = _ := by rw [he]; abel
  · intro he
    rw [he]
    abel

theorem quad_difference (B : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (z h x g : X) :
    quad B (z + h + x) - quad B (z + h + g) =
      polar B (x - g) h - (quad B g - quad B x - polar B z (x - g)) := by
  rw [quad_add, quad_add B (z + h) g, map_sub, LinearMap.sub_apply,
    map_sub, map_add, LinearMap.add_apply, LinearMap.add_apply,
    polar_comm B h x, polar_comm B h g]
  abel

variable [Finite X] [Finite Y]

omit [Finite Y] in
theorem errors_freq (A : Set X) (H : Submodule (ZMod p) X) (x g z : X) {ε : ℝ}
    (h : (errors A H x g z : ℝ) < ε * Nat.card H) :
    freq (fun t : H => ¬(z + t.val + x ∈ A ↔ z + t.val + g ∈ A)) < ε := by
  rw [freq_card, div_lt_iff₀ (real_card_pos H)]
  exact h

theorem quad_collision (B : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (H : Submodule (ZMod p) X)
    (z x : X) (k : H) (hk : Surjective (cut (polar B) H k)) :
    freq (fun h : H => quad B (z + ((k + h : H) : X) + x) = quad B (z + h.val + x)) =
      (Nat.card Y : ℝ)⁻¹ := by
  rw [← freq_surj (cut (polar B) H k) hk (-(quad B k + polar B k (z + x)))]
  apply freq_congr
  intro h
  rw [Submodule.coe_add, show z + (k.val + h.val) + x = k.val + h.val + (z + x) by abel,
    show z + h.val + x = h.val + (z + x) by abel, quad_increment]
  rfl

/-- An approximation with error less than one quarter of the uniform density
forces equality of the two quadratic functions everywhere on that coset. -/
theorem rigid (B : X →ₗ[ZMod p] X →ₗ[ZMod p] Y) (H : Submodule (ZMod p) X)
    (x g z : X) (d : Y) {r : ℕ} (hr : HighRank (polar B) r)
    (hd : 3 * finrank (ZMod p) Y + 6 + 2 * finrank (ZMod p) (X ⧸ H) ≤ r)
    (he : (errors {v | quad B v = d} H x g z : ℝ) < (Nat.card Y : ℝ)⁻¹ / 4 * Nat.card H) :
    (polar B (x - g)).comp H.subtype = 0 ∧
      polar B z (x - g) = quad B g - quad B x := by
  have hb := (hr.cut H hd).small_bad le_rfl
  let f (h : H) := quad B (z + h.val + x)
  have hi (k : H) (hk : ¬¬ Surjective (cut (polar B) H k)) :
      freq (fun h => f (k + h) = f h) ≤ (Nat.card Y : ℝ)⁻¹ :=
    (quad_collision B H z x k (not_not.mp hk)).le
  have hc := rigid_fibre f _ hb hi ((polar B (x - g)).comp H.subtype)
    d (quad B g - quad B x - polar B z (x - g)) _ (errors_freq _ _ _ _ _ he)
  have hm : ∀ h : H, f h = d →
      ¬¬ (quad B (z + h.val + x) = d ↔ quad B (z + h.val + g) = d) →
      polar B (x - g) h.val = quad B g - quad B x - polar B z (x - g) := by
    intro h h₁ heq
    have h₂ := (not_not.mp heq).mp h₁
    change quad B (z + h.val + x) = d at h₁
    apply sub_eq_zero.mp
    rw [← quad_difference, h₁, h₂, sub_self]
  exact ⟨(hc hm).1, (sub_eq_zero.mp (hc hm).2).symm⟩

end

end P0149
