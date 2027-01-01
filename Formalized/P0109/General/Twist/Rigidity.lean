module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Topology.MetricSpace.CATZero.Circumcenter

/-!
# Cocycles that are orthogonal to the gradient of the character

Let a compact group `K` act continuously and by isometries on a finite-dimensional real inner
product space `V`. Let `φ : K → V` be a continuous map whose values span `V`. In the application `V`
is the Lie algebra of `K` with the adjoint action, and `φ` is the gradient of the character of this
action.

Let `D` be a dense subgroup of `K`, and let `u : D → V` be a cocycle, that is,
`u (g h) = u g + g (u h)`. Nothing is assumed on the continuity of `u`. We show: if `u g` is
orthogonal to `φ g` for all `g ∈ D`, then `u` is a coboundary, that is, `u g = Y - g Y` for
some `Y ∈ V` (`exists_eq_sub_of_inner_eq_zero`).

For the proof let `g` tend to `1` in `D`, and let `d ∈ D`. Then `u g + g (u d)` is orthogonal to
`φ (g d)`, and `u d` is orthogonal to `φ d`. So the inner product of `u g` and `φ (g d)` tends to
`0`. As finitely many vectors `φ d` span `V`, it follows that `u g` tends to `0`. Since `K` is
compact, `u` is bounded. So the maps `v ↦ g v + u g` form a group of isometries of `V` with bounded
orbits, and this group has a fixed point.
-/

@[expose] public section

open Filter Topology Set
open scoped RealInnerProductSpace

namespace P0109.Twist

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : Representation ℝ K V} {φ : K → V} {D : Subgroup K} {u : K → V}

omit [FiniteDimensional ℝ V] in
/-- A vector that is orthogonal to a spanning set is `0`. -/
theorem eq_zero_of_forall_inner_eq_zero {S : Set V} (hS : Submodule.span ℝ S = ⊤) {v : V}
    (h : ∀ w ∈ S, ⟪v, w⟫ = 0) : v = 0 := by
  have h' : ∀ w ∈ Submodule.span ℝ S, ⟪v, w⟫ = 0 := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw => exact h w hw
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]
  exact inner_self_eq_zero.1 (h' v (hS ▸ Submodule.mem_top))

/-- A cocycle on a dense subgroup that is orthogonal to `φ` tends to `0` at `1`. -/
theorem tendsto_zero_of_inner_eq_zero (hρ : Continuous fun p : K × V => ρ p.1 p.2)
    (hφ : Continuous φ) (hspan : Submodule.span ℝ (φ '' D) = ⊤)
    (hu : ∀ g ∈ D, ∀ h ∈ D, u (g * h) = u g + ρ g (u h)) (hort : ∀ g ∈ D, ⟪u g, φ g⟫ = 0) :
    Tendsto u (𝓝[D] 1) (𝓝 0) := by
  -- Finitely many elements `d w` of `D` such that the vectors `φ (d w) = w` span `V`.
  obtain ⟨s, hsD, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (φ '' D)).1
    (hspan ▸ Module.Finite.fg_top)
  rw [hspan] at hs
  choose! d hdD hd using fun w (hw : w ∈ (s : Set V)) => hsD hw
  -- A vector is controlled by its inner products with the vectors in `s`.
  let T : V →ₗ[ℝ] s → ℝ :=
    { toFun := fun v w => ⟪v, w⟫
      map_add' := fun v v' => by ext w; exact inner_add_left _ _ _
      map_smul' := fun c v => by ext w; exact real_inner_smul_left _ _ _ }
  have hT : LinearMap.ker T = ⊥ :=
    LinearMap.ker_eq_bot'.2 fun v hv =>
      eq_zero_of_forall_inner_eq_zero hs.symm fun w hw => congrFun hv ⟨w, hw⟩
  obtain ⟨C, hC, hTC⟩ := T.exists_antilipschitzWith hT
  have hbound : ∀ v, ‖v‖ ≤ C * ‖T v‖ := fun v => by
    simpa using hTC.le_mul_dist v 0
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have hC' : (0 : ℝ) < C := hC
  -- Two conditions that hold for all elements near `1`.
  have h₁ : ∀ w ∈ s, ∀ᶠ g in 𝓝[D] (1 : K), ‖φ (g * d w) - w‖ < 1 / (4 * C) := fun w hw => by
    have h : Tendsto (fun g : K => ‖φ (g * d w) - w‖) (𝓝 1) (𝓝 0) := by
      have h : Continuous fun g : K => ‖φ (g * d w) - w‖ := by fun_prop
      simpa [hd w hw] using h.tendsto 1
    exact (h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity))
  have h₂ : ∀ w ∈ s, ∀ᶠ g in 𝓝[D] (1 : K), |⟪ρ g (u (d w)), φ (g * d w)⟫| < ε / (4 * C) :=
    fun w hw => by
      have h : Tendsto (fun g : K => |⟪ρ g (u (d w)), φ (g * d w)⟫|) (𝓝 1) (𝓝 0) := by
        have h : Continuous fun g : K => |⟪ρ g (u (d w)), φ (g * d w)⟫| := by
          have h' : Continuous fun g : K => ρ g (u (d w)) :=
            hρ.comp (continuous_id.prodMk continuous_const)
          fun_prop
        simpa [hort (d w) (hdD w hw)] using h.tendsto 1
      exact (h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin, (Filter.eventually_all_finset s).2 h₁,
    (Filter.eventually_all_finset s).2 h₂] with g hgD hg₁ hg₂
  have hle : ‖T (u g)‖ ≤ ε / (4 * C) + ‖u g‖ * (1 / (4 * C)) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_
    have h₃ : ⟪u g, φ (g * d w)⟫ = -⟪ρ g (u (d w)), φ (g * d w)⟫ := by
      have h := hort (g * d w) (D.mul_mem hgD (hdD w w.2))
      rw [hu g hgD _ (hdD w w.2), inner_add_left] at h
      linarith
    have h₄ : T (u g) w = -⟪ρ g (u (d w)), φ (g * d w)⟫ - ⟪u g, φ (g * d w) - w⟫ := by
      change ⟪u g, (w : V)⟫ = _
      rw [inner_sub_right, h₃]
      ring
    rw [h₄, Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg]
      exact (hg₂ w w.2).le
    · refine (abs_real_inner_le_norm _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (hg₁ w w.2).le (norm_nonneg _)
  have h₅ := (hbound (u g)).trans (mul_le_mul_of_nonneg_left hle hC'.le)
  have h₆ : (C : ℝ) * (ε / (4 * C) + ‖u g‖ * (1 / (4 * C))) = ε / 4 + ‖u g‖ / 4 := by
    field_simp
  rw [h₆] at h₅
  linarith [norm_nonneg (u g)]

/-- A cocycle on a dense subgroup of a compact group that is orthogonal to `φ` is bounded. -/
theorem exists_norm_le_of_inner_eq_zero [CompactSpace K]
    (hρ : Continuous fun p : K × V => ρ p.1 p.2) (hiso : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hφ : Continuous φ) (hD : Dense (D : Set K)) (hspan : Submodule.span ℝ (φ '' D) = ⊤)
    (hu : ∀ g ∈ D, ∀ h ∈ D, u (g * h) = u g + ρ g (u h)) (hort : ∀ g ∈ D, ⟪u g, φ g⟫ = 0) :
    ∃ C, ∀ g ∈ D, ‖u g‖ ≤ C := by
  have h := tendsto_zero_of_inner_eq_zero hρ hφ hspan hu hort
  rw [NormedAddGroup.tendsto_nhds_zero] at h
  obtain ⟨U, hUD, hU, h1U⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (h 1 one_pos))
  -- Finitely many translates `d U` with `d ∈ D` cover `K`.
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun d : D => {g : K | (d : K)⁻¹ * g ∈ U})
    (fun d => hU.preimage (continuous_const.mul continuous_id)) fun g _ => by
      have hV : IsOpen {d : K | d⁻¹ * g ∈ U} := hU.preimage (continuous_inv.mul continuous_const)
      obtain ⟨d, hdU, hdD⟩ := hD.inter_open_nonempty _ hV ⟨g, by simpa using h1U⟩
      exact mem_iUnion.2 ⟨⟨d, hdD⟩, hdU⟩
  refine ⟨∑ d ∈ t, ‖u d‖ + 1, fun g hg => ?_⟩
  obtain ⟨d, hdt, hdU⟩ := mem_iUnion₂.1 (ht (mem_univ g))
  have hdg : (d : K)⁻¹ * g ∈ D := D.mul_mem (D.inv_mem d.2) hg
  have h₁ : u g = u d + ρ d (u ((d : K)⁻¹ * g)) := by
    rw [← hu d d.2 _ hdg, mul_inv_cancel_left]
  rw [h₁]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact Finset.single_le_sum (f := fun d : D => ‖u d‖) (fun _ _ => norm_nonneg _) hdt
  · rw [hiso]
    exact (hUD _ hdU hdg).le

/-- **Rigidity.** Let `D` be a dense subgroup of the compact group `K`, and let `u` be a cocycle on
`D` with `⟪u g, φ g⟫ = 0` for all `g ∈ D`. Then `u` is a coboundary. -/
theorem exists_eq_sub_of_inner_eq_zero [CompactSpace K]
    (hρ : Continuous fun p : K × V => ρ p.1 p.2) (hiso : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hφ : Continuous φ) (hD : Dense (D : Set K)) (hspan : Submodule.span ℝ (φ '' D) = ⊤)
    (hu : ∀ g ∈ D, ∀ h ∈ D, u (g * h) = u g + ρ g (u h)) (hort : ∀ g ∈ D, ⟪u g, φ g⟫ = 0) :
    ∃ Y, ∀ g ∈ D, u g = Y - ρ g Y := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_inner_eq_zero hρ hiso hφ hD hspan hu hort
  have hu1 : u 1 = 0 := by
    have h := hu 1 D.one_mem 1 D.one_mem
    rw [mul_one, map_one, one_apply_eq_self] at h
    simpa using h
  -- The affine isometric action of `D` on `V`.
  let act : MulAction D V :=
    { smul := fun g v => ρ g v + u g
      one_smul := fun v => by
        change ρ ((1 : D) : K) v + u ((1 : D) : K) = v
        rw [OneMemClass.coe_one, map_one, hu1, add_zero, one_apply_eq_self]
      mul_smul := fun g h v => by
        change ρ ((g * h : D) : K) v + u ((g * h : D) : K) = ρ g (ρ h v + u h) + u g
        rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp, hu g g.2 h h.2, map_add]
        abel }
  have hsmul : ∀ (g : D) (v : V), g • v = ρ g v + u g := fun _ _ => rfl
  have : IsIsometricSMul D V := ⟨fun g => Isometry.of_dist_eq fun x y => by
    rw [hsmul, hsmul, dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub, hiso]⟩
  have hb : Bornology.IsBounded (MulAction.orbit D (0 : V)) := by
    refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
    rintro _ ⟨g, rfl⟩
    change ‖g • (0 : V)‖ ≤ C
    rw [hsmul, map_zero, zero_add]
    exact hC g g.2
  obtain ⟨Y, hY⟩ := TauCeti.exists_forall_smul_eq_of_isBounded_orbit hb
  refine ⟨Y, fun g hg => ?_⟩
  have h := hY ⟨g, hg⟩
  rw [hsmul] at h
  exact eq_sub_of_add_eq' h

end P0109.Twist
