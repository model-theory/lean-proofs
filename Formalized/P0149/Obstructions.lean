module

public import Formalized.P0149.HitCounts

/-!
# Bounding the two obstructions to interpolation

For the first obstruction we charge a fixed nonzero defect to the random plane,
then use the uniform bound on the chance of a tuple of hits for the given plane.
For the second one we fix the plane first. Only the small kernel of its readout
enters the count for the additional hit.
-/

@[expose] public section

open Module Function LinearMap

namespace P0149

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X E Y : Type*} [AddCommGroup X] [Module (ZMod p) X]
  [AddCommGroup E] [Module (ZMod p) E] [AddCommGroup Y] [Module (ZMod p) Y]
  [Finite X] [Finite E] [Finite Y] {T : X →ₗ[ZMod p] E →ₗ[ZMod p] Y}
  (ℓ : E →ₗ[ZMod p] ZMod p) (a : E → Y)

/-- A two-stage union bound. First the first coordinate has to pass a test, then the
second-coordinate event is bounded uniformly whenever the test succeeds. -/
theorem freq_joint_le {α β : Type*} [Finite α] [Finite β] (P : α × β → Prop)
    {S : α → Prop} {u v : ℝ} (hv : 0 ≤ v) (hs : freq S ≤ u)
    (hp : ∀ x, P x → S x.1) (hb : ∀ y, S y → freq (fun z => P (y, z)) ≤ v) :
    freq P ≤ u * v := by
  rw [freq_prod]
  refine le_trans (avg_mono ?_) ((avg_flag_mul_le hb).trans (mul_le_mul_of_nonneg_right hs hv))
  intro y
  by_cases hy : S y
  · simp [hy]
  · rw [freq_zero (fun z hz => hy (hp (y, z) hz))]
    simp

omit [Finite E] in
theorem Rich.freq_tuple_defect (h : Rich T) {s : ℕ} (v : Fin s → E)
    (d : Fin s → ZMod p) :
    freq (fun x : (Plane p →ₗ[ZMod p] Y) × X =>
      LinearIndependent (ZMod p) v ∧ (∀ i, v i ∈ hits T ℓ a x.1 x.2) ∧
        defect a v d ≠ 0 ∧ defect a v d ∈ x.1.range) ≤
      ((p : ℝ) ^ 2 * ((p : ℝ) ^ finrank (ZMod p) Y)⁻¹) *
        ((p : ℝ) ^ (2 * s) * ((p : ℝ) ^ ((finrank (ZMod p) Y - 1) * s))⁻¹) := by
  by_cases hv : LinearIndependent (ZMod p) v ∧ defect a v d ≠ 0
  · refine freq_joint_le _ (by positivity) (freq_plane_fixed (p := p) hv.2)
      (fun _ hx => hx.2.2.2) fun u _ => ?_
    exact (freq_mono fun _ hx => hx.2.1).trans (h.freq_tuple ℓ a u hv.1)
  rw [freq_zero (fun _ hx => hv ⟨hx.1, hx.2.2.1⟩)]
  positivity

theorem Rich.freq_A (h : Rich T) {s r : ℕ}
    (he : finrank (ZMod p) E * s + s + (2 + 2 * s) + r ≤
      finrank (ZMod p) Y + (finrank (ZMod p) Y - 1) * s) :
    freq (fun x : (Plane p →ₗ[ZMod p] Y) × X => BadA T ℓ a x.1 x.2 s) ≤
      ((p : ℝ) ^ r)⁻¹ := by
  let F (x : (Plane p →ₗ[ZMod p] Y) × X) (v : Fin s → E) (d : Fin s → ZMod p) :=
    LinearIndependent (ZMod p) v ∧ (∀ i, v i ∈ hits T ℓ a x.1 x.2) ∧
      defect a v d ≠ 0 ∧ defect a v d ∈ x.1.range
  have hb := freq_exists_le (fun x v => ∃ d, F x v d) fun v =>
    freq_exists_le (fun x d => F x v d) (h.freq_tuple_defect ℓ a v)
  rw [cardVec_real p, dim_tuple, cardVec_real p, dim_tuple, finrank_self, one_mul] at hb
  apply hb.trans
  refine le_trans (le_of_eq ?_) (powers_product_le_inv p he)
  rw [pow_add, pow_add, pow_add, mul_inv]
  ring

omit [Finite E] in
theorem Rich.freq_independent_hits (h : Rich T) (u : Plane p →ₗ[ZMod p] Y)
    {s : ℕ} (w : Fin s → E) :
    freq (fun z => LinearIndependent (ZMod p) w ∧ ∀ i, w i ∈ hits T ℓ a u z) ≤
      (p : ℝ) ^ (2 * s) * ((p : ℝ) ^ ((finrank (ZMod p) Y - 1) * s))⁻¹ := by
  by_cases hw : LinearIndependent (ZMod p) w
  · exact (freq_mono fun _ hx => hx.2).trans (h.freq_tuple ℓ a u hw)
  rw [freq_zero (fun _ hx => hw hx.1)]
  positivity

theorem Rich.freq_B (h : Rich T) (u : Plane p →ₗ[ZMod p] Y) {s r : ℕ}
    (he : finrank (ZMod p) E * s + s + finrank (ZMod p) (h.readout u).ker +
      2 * (s + 1) + r ≤ (finrank (ZMod p) Y - 1) * (s + 1)) :
    freq (fun z => h.BadB ℓ a u z s) ≤ ((p : ℝ) ^ r)⁻¹ := by
  let w (v : Fin s → E) (d : Fin s → ZMod p) (f : (h.readout u).ker) :
      Fin (s + 1) → E :=
    Fin.cons (f.val + ∑ i, d i • v i) v
  let F (z : X) (v : Fin s → E) (d : Fin s → ZMod p) (f : (h.readout u).ker) :=
    LinearIndependent (ZMod p) (w v d f) ∧ ∀ i, w v d f i ∈ hits T ℓ a u z
  have hb := freq_exists_le (fun z v => ∃ d f, F z v d f) fun v =>
    freq_exists_le (fun z d => ∃ f, F z v d f) fun d =>
      freq_exists_le (fun z f => F z v d f) fun f =>
        h.freq_independent_hits ℓ a u (w v d f)
  rw [cardVec_real p, dim_tuple, cardVec_real p, dim_tuple, finrank_self, one_mul,
    cardVec_real p] at hb
  apply hb.trans
  refine le_trans (le_of_eq ?_) (powers_product_le_inv p he)
  simp only [pow_add, mul_assoc]

end

end P0149
