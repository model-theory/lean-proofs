module

public import Formalized.P0109.General.Field.Translates
import Mathlib.Tactic.Group

/-!
# Curves in a definable group that commute with many elements

Let `G` be a definable group in an o-minimal structure without proper definable subgroups of finite
index, let `a` be a definable curve in `G`, and let `x` be a point. Consider the maps
`t ↦ c w * a t * c' w`, where `c w` and `c' w` are elements of `G` that depend on a point `w` of a
definable set `W` whose dimension is twice the dimension of `G`. Suppose that two of these maps are
equal to the right of `x` whenever they have the same value at `x`. Then `a t * (a x)⁻¹` lies in the
centre of `G` for all `t > x` that are close to `x` (`eventually_mem_center_of_coherent`).

For the proof consider a subset `E` of `W` on which `c w * a x * c' w` does not depend on `w`, and
whose dimension is at least the dimension of `G`. For `w` and `w'` in `E` the element
`(c w')⁻¹ * c w` commutes with `a t * (a x)⁻¹` for `t` close to `x`. So the elements that commute
with `a t * (a x)⁻¹` for `t` close to `x` form a subgroup of full dimension, so this is the case for
all elements of `G`. By the chain condition for centralizers it suffices to consider finitely many
elements (`eventually_mem_center`).

So the maps are not coherent in this sense if `a` is injective modulo the centre. This is the
beginning of the construction of a field in the file `OfGroup`.
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w w'

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {G : Type w} [Group G] [PlotSpace L M G] [IsSort L M G] [HasCoordinates L M G]
  [DefinableMul L M G]

omit [PlotSpace L M G] [IsSort L M G] [HasCoordinates L M G] [DefinableMul L M G] in
/-- If the maps `t ↦ u * t * v` and `t ↦ u' * t * v'` have the same values at `s` and `t`, then
`u'⁻¹ * u` commutes with `t * s⁻¹`. -/
theorem commute_of_mul_mul_eq {u u' v v' s t : G} (h₁ : u * s * v = u' * s * v')
    (h₂ : u * t * v = u' * t * v') : Commute (u'⁻¹ * u) (t * s⁻¹) := by
  have h₃ : u * (t * s⁻¹) * u⁻¹ = u' * (t * s⁻¹) * u'⁻¹ :=
    calc u * (t * s⁻¹) * u⁻¹ = (u * t * v) * (u * s * v)⁻¹ := by group
      _ = (u' * t * v') * (u' * s * v')⁻¹ := by rw [h₁, h₂]
      _ = u' * (t * s⁻¹) * u'⁻¹ := by group
  calc u'⁻¹ * u * (t * s⁻¹) = u'⁻¹ * (u * (t * s⁻¹) * u⁻¹) * u := by group
    _ = u'⁻¹ * (u' * (t * s⁻¹) * u'⁻¹) * u := by rw [h₃]
    _ = t * s⁻¹ * (u'⁻¹ * u) := by group

variable [TopologicalSpace M] [OrderTopology M]

variable (L) in
include L in
/-- If every element of `G` commutes with `δ t` for all `t > x` that are close to `x`, then `δ t`
lies in the centre for all `t > x` that are close to `x`. -/
theorem eventually_mem_center {δ : M → G} {x : M}
    (h : ∀ g : G, ∀ᶠ t in 𝓝[>] x, Commute g (δ t)) :
    ∀ᶠ t in 𝓝[>] x, δ t ∈ Subgroup.center G := by
  -- The centre is the centralizer of a finite set.
  obtain ⟨F, -, hF⟩ := (isTameSort_self L M G).exists_finset_centralizer_eq univ
  rw [← Subgroup.centralizer_univ, ← hF]
  filter_upwards [(eventually_all_finset F).2 fun g _ => h g] with t ht g hg using ht g hg

/-- **Coherent families give central elements.** -/
theorem eventually_mem_center_of_coherent
    (hc : ∀ H : Subgroup G, L.IsDefinableSetOver (univ : Set M) (H : Set G) → H.index ≠ 0 → H = ⊤)
    {a : M → G} (ha : L.DefinableOver (univ : Set M) a) {Y : Type w'} [PlotSpace L M Y]
    [IsSort L M Y] [HasCoordinates L M Y] {W : Set Y} (hW : L.IsDefinableSetOver (univ : Set M) W)
    {d : ℕ} (hd : L.dimension M (univ : Set G) = d) (hWd : L.dimension M W = (d + d : ℕ))
    {c c' : Y → G} (hcD : L.DefinableOver (univ : Set M) c)
    (hcD' : L.DefinableOver (univ : Set M) c') (hinj : InjOn (fun w => (c w, c' w)) W) {x : M}
    (h : ∀ w ∈ W, ∀ w' ∈ W, c w * a x * c' w = c w' * a x * c' w' →
      ∀ᶠ t in 𝓝[>] x, c w * a t * c' w = c w' * a t * c' w') :
    ∀ᶠ t in 𝓝[>] x, a t * (a x)⁻¹ ∈ Subgroup.center G := by
  have hF : L.DefinableOver (univ : Set M) fun w => c w * a x * c' w := by fun_prop
  obtain ⟨g, hg⟩ := exists_le_dimension_fiber hF hW hWd hd
  set E : Set Y := {w | w ∈ W ∧ c w * a x * c' w = g} with hE
  have hED : L.IsDefinableSetOver (univ : Set M) E := .and hW (.eq_sort hF (.const_sort g))
  obtain ⟨w₀, hw₀⟩ : E.Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← dimension_eq_bot_iff (L := L) (M := M)]
    intro h₁
    rw [h₁, le_bot_iff] at hg
    exact WithBot.coe_ne_bot hg
  -- The subgroup of all elements that commute with `a t * (a x)⁻¹` for `t` close to `x`.
  let C : Subgroup G :=
    { carrier := {g | ∀ᶠ t in 𝓝[>] x, Commute g (a t * (a x)⁻¹)}
      one_mem' := by
        change ∀ᶠ t in 𝓝[>] x, Commute (1 : G) (a t * (a x)⁻¹)
        exact .of_forall fun t => Commute.one_left _
      mul_mem' := fun {g g'} h₁ h₂ => by
        change ∀ᶠ t in 𝓝[>] x, Commute (g * g') (a t * (a x)⁻¹)
        filter_upwards [h₁, h₂] with t h₁ h₂ using h₁.mul_left h₂
      inv_mem' := fun {g} h => by
        change ∀ᶠ t in 𝓝[>] x, Commute g⁻¹ (a t * (a x)⁻¹)
        filter_upwards [h] with t h using h.inv_left }
  have hC : L.IsDefinableSetOver (univ : Set M) (C : Set G) := by
    refine definableOver_eventually_nhdsGT (.const_sort x)
      (P := fun (g : G) t => Commute g (a t * (a x)⁻¹)) ?_
    refine .eq_sort (f := fun p : G × M => p.1 * (a p.2 * (a x)⁻¹))
      (g := fun p : G × M => a p.2 * (a x)⁻¹ * p.1) ?_ ?_
    · fun_prop
    · fun_prop
  have hφ : L.DefinableOver (univ : Set M) fun w => (c w₀)⁻¹ * c w := by fun_prop
  have hEC : (fun w => (c w₀)⁻¹ * c w) '' E ⊆ C := by
    rintro _ ⟨w, hw, rfl⟩
    have h₁ := hw.2.trans hw₀.2.symm
    filter_upwards [h w hw.1 w₀ hw₀.1 h₁] with t ht using commute_of_mul_mul_eq h₁ ht
  have hEi : InjOn (fun w => (c w₀)⁻¹ * c w) E := by
    intro w hw w' hw' h₁
    have h₂ : c w = c w' := mul_left_cancel h₁
    have h₃ := hw.2.trans hw'.2.symm
    rw [h₂] at h₃
    exact hinj hw.1 hw'.1 (Prod.ext h₂ (mul_left_cancel h₃))
  have hdim : L.dimension M (C : Set G) = L.dimension M (univ : Set G) := by
    refine (dimension_mono (subset_univ _)).antisymm ?_
    rw [hd]
    refine hg.trans ?_
    rw [← dimension_image_of_injOn hφ hED hEi]
    exact dimension_mono hEC
  obtain ⟨_, hk⟩ := exists_index_le L M G
  have htop : C = ⊤ := hc C hC (hk C hC hdim).1
  exact eventually_mem_center L fun g => (htop ▸ Subgroup.mem_top g : g ∈ C)

end P0109.General
