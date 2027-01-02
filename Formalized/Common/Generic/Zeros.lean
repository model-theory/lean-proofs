module

public import Formalized.Common.Generic.Points
public import Formalized.Common.Generic.StrictDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Extr
import Formalized.Common.DefinableChoice
import Formalized.Common.Generic.Nhds
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Lattice

/-!
# Zeros of definable maps with an invertible derivative

Let `K` be an o-minimal expansion of an ordered field.

* `exists_isMinOn_closedBox`: a definable function that is continuous on a closed box has a minimum
  there. The usual proof by compactness is not available, because closed boxes in `K` are in general
  not compact. Instead one chooses a definable function `z` with `φ (z ε) < inf φ + ε` for all
  `ε > 0`, and takes its limit for `ε → 0+`.
* `CoordSpace.HasSD.exists_zero`: let `Ψ : X × Y → X` be a definable map with `Ψ (a, y) = 0` that is
  strictly differentiable at `(a, y)`, and let the partial derivative with respect to the first
  variable be invertible. Then for every `u` near `y` the map `Ψ (·, u)` has a zero near `a`. The
  proof takes a point near `a` where the maximum of the coordinates of `A⁻¹ Ψ (·, u)` is minimal,
  and shows that a nonzero value could be made smaller.
* `CoordSpace.HasSD.exists_inverse`: let `f : X → X` be a definable map that is strictly
  differentiable at `a` with an invertible derivative `A`. Then every `y` near `f a` has a preimage
  `x` near `a`, and `x - a` is equal to `A⁻¹ (y - f a)` up to a small error.

These two theorems take the place of the implicit function theorem. The structure `K` need not be
saturated here.

At the beginning there are some auxiliary lemmas: the strict derivatives of the two projections of a
product, and the maximum `maxAbs v` of the absolute values of the coordinates of `v`.
-/

@[expose] public section

open Set Filter Topology CoordSpace

universe u v w

/-! ### Strict derivatives of the projections -/

namespace CoordSpace.HasSD

variable {K : Type w} [Field K] [TopologicalSpace K] [LinearOrder K] [IsStrictOrderedRing K]
  {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]

/-- The strict derivative of the projection to the first component. -/
theorem fst (a : X × Y) : HasSD (K := K) (fun z : X × Y => z.1)
    (Matrix.fromCols (1 : Matrix (Idx K X) (Idx K X) K) (0 : Matrix (Idx K X) (Idx K Y) K)) a := by
  refine fun ε hε => ⟨1, one_pos, fun x y _ _ r hr _ j => ?_⟩
  have h : (Matrix.fromCols (1 : Matrix (Idx K X) (Idx K X) K)
      (0 : Matrix (Idx K X) (Idx K Y) K)).mulVec (coord K (x - y)) = coord K (x.1 - y.1) := by
    rw [Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
    rfl
  rw [h, sub_self]
  simpa using mul_nonneg hε.le hr

/-- The strict derivative of the projection to the second component. -/
theorem snd (a : X × Y) : HasSD (K := K) (fun z : X × Y => z.2)
    (Matrix.fromCols (0 : Matrix (Idx K Y) (Idx K X) K) (1 : Matrix (Idx K Y) (Idx K Y) K)) a := by
  refine fun ε hε => ⟨1, one_pos, fun x y _ _ r hr _ j => ?_⟩
  have h : (Matrix.fromCols (0 : Matrix (Idx K Y) (Idx K X) K)
      (1 : Matrix (Idx K Y) (Idx K Y) K)).mulVec (coord K (x - y)) = coord K (x.2 - y.2) := by
    rw [Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add]
    rfl
  rw [h, sub_self]
  simpa using mul_nonneg hε.le hr

end CoordSpace.HasSD

namespace FirstOrder.Language

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K]

variable {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
  [PlotSpace L K X] [PlotSpace L K Y] [DefinableCoord L K X] [DefinableCoord L K Y]
  {a : X} {y : Y}

/-! ### The maximum of the absolute values of the coordinates -/

section MaxAbs

variable {I : Type} [Fintype I] {v : I → K} {r : K}

/-- The maximum of the absolute values of finitely many elements, and `0` if there are none. -/
noncomputable def maxAbs (v : I → K) : K :=
  Finset.univ.sup' ⟨none, Finset.mem_univ _⟩ fun o : Option I => o.elim 0 fun i => |v i|

omit [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
/-- The absolute values are at most equal to their maximum. -/
theorem abs_le_maxAbs (v : I → K) (i : I) : |v i| ≤ maxAbs v :=
  Finset.le_sup' (fun o : Option I => o.elim 0 fun i => |v i|) (Finset.mem_univ (some i))

omit [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
/-- The maximum of absolute values is not negative. -/
theorem maxAbs_nonneg (v : I → K) : 0 ≤ maxAbs v :=
  Finset.le_sup' (fun o : Option I => o.elim 0 fun i => |v i|) (Finset.mem_univ none)

omit [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
/-- The maximum of absolute values is at most `r` if all of them are. -/
theorem maxAbs_le (hr : 0 ≤ r) (h : ∀ i, |v i| ≤ r) : maxAbs v ≤ r :=
  Finset.sup'_le _ _ fun o _ => by
    cases o with
    | none => exact hr
    | some i => exact h i

/-- The maximum of the absolute values depends continuously on the elements. -/
theorem continuous_maxAbs : Continuous (maxAbs : (I → K) → K) := by
  refine Continuous.finset_sup'_apply _ fun o _ => ?_
  cases o with
  | none => exact continuous_const
  | some i => exact (continuous_apply i).abs

omit [TopologicalSpace K] [OrderTopology K] [L.IsOMinimal K] in
/-- The maximum of the absolute values is a definable function. -/
theorem definableOver_maxAbs {A : Set K} :
    L.DefinableOver A (maxAbs : (I → K) → K) := by
  refine .of_graph ((congrArg (L.DefinableOver A) (funext fun p : (I → K) × K =>
    propext ?_)).mp (?_ : L.DefinableOver A fun p : (I → K) × K =>
      (0 ≤ p.2 ∧ ∀ i, |p.1 i| ≤ p.2) ∧ ∀ r : K, 0 ≤ r → (∀ i, |p.1 i| ≤ r) → p.2 ≤ r))
  · constructor
    · exact fun h => le_antisymm (maxAbs_le h.1.1 h.1.2)
        (h.2 _ (maxAbs_nonneg _) (abs_le_maxAbs _))
    · rintro h
      rw [← h]
      exact ⟨⟨maxAbs_nonneg _, abs_le_maxAbs _⟩, fun r => maxAbs_le⟩
  · fun_prop

end MaxAbs

/-! ### Minima on closed boxes -/

omit [OrderTopology K] in
/-- Definable choice for points: if `P` is a definable condition, then there is a definable function
`g : K → X` such that `P ε (g ε)` holds for all `ε` for which `P ε x` holds for some `x`. -/
theorem exists_definableOver_choice {P : K → X → Prop}
    (hP : L.DefinableOver (univ : Set K) fun p : K × X => P p.1 p.2) :
    ∃ g : K → X, L.DefinableOver (univ : Set K) g ∧ ∀ ε, (∃ x, P ε x) → P ε (g ε) := by
  -- the points of `X` as tuples
  let e : Fin (Fintype.card (Idx K X)) ≃ Idx K X := (Fintype.equivFin _).symm
  let q : (Fin (Fintype.card (Idx K X)) → K) → X := fun v => (coordEquiv K X).symm (v ∘ e.symm)
  have hq : L.DefinableOver (univ : Set K) q :=
    (DefinableCoord.symm.mono (empty_subset _)).comp (by fun_prop)
  have hP' : L.DefinableOver (univ : Set K) fun p : K × (Fin (Fintype.card (Idx K X)) → K) =>
      P p.1 (q p.2) := hP.comp (DefinableOver.fst.prodMk (hq.comp .snd))
  refine ⟨fun ε => q (pickTuple {v | P ε (q v)}),
    hq.comp (definableOver_pickTuple (.ofPred hP')), fun ε hε => ?_⟩
  obtain ⟨x, hx⟩ := hε
  refine pickTuple_mem (L := L) (S := {v | P ε (q v)}) ?_ ⟨coord K x ∘ e, ?_⟩
  · change L.DefinableOver (univ : Set K) fun v => P ε (q v)
    exact hP'.comp ((DefinableOver.const ((L.dcl K).le_closure _ (mem_univ ε))).prodMk .id)
  · change P ε ((coordEquiv K X).symm ((coord K x ∘ e) ∘ e.symm))
    rwa [Function.comp_assoc, e.self_comp_symm, Function.comp_id, coordEquiv_symm_coord]

/-- A definable function `φ ≥ 0` that is continuous on a closed box has a minimum on this box. -/
theorem exists_isMinOn_closedBox {φ : X → K} (hφ : L.DefinableOver (univ : Set K) φ) {δ : K}
    (hδ : 0 ≤ δ) (h₀ : ∀ x, 0 ≤ φ x) (hc : ContinuousOn φ {x | ∀ i, |coord K (x - a) i| ≤ δ}) :
    ∃ z ∈ {x | ∀ i, |coord K (x - a) i| ≤ δ}, IsMinOn φ {x | ∀ i, |coord K (x - a) i| ≤ δ} z := by
  set Z : Set X := {x | ∀ i, |coord K (x - a) i| ≤ δ} with hZ
  have hu : ∀ c : K, c ∈ L.dcl K (univ : Set K) := fun c => (L.dcl K).le_closure _ (mem_univ c)
  have hu' : ∀ x : X, crd x ⊆ L.dcl K (univ : Set K) := fun x c _ => hu c
  have hZd : L.DefinableOver (univ : Set K) fun x : X => x ∈ Z := by
    have h₁ : L.DefinableOver (univ : Set K) fun x : X => coord K x := DefinableOver.id.coord
    have h₂ := hu δ
    have h₃ := fun i => hu (coord K a i)
    change L.DefinableOver (univ : Set K) fun x : X => ∀ i, |coord K (x - a) i| ≤ δ
    simp only [coord_sub, Pi.sub_apply]
    fun_prop (disch := first | assumption | apply h₃)
  -- the infimum `ρ` of `φ` on the box
  obtain ⟨ρ, hρ⟩ : ∃ ρ, IsGLB (φ '' Z) ρ := by
    refine exists_isGLB_of_definable₁ (L := L) (definableOver_iff_definable₁.1 ?_)
      ⟨φ a, a, by simp [hZ, hδ], rfl⟩ ⟨0, by rintro _ ⟨x, -, rfl⟩; exact h₀ x⟩
    change L.DefinableOver (univ : Set K) fun r : K => ∃ x : X, x ∈ Z ∧ φ x = r
    exact .exists_point (.and (hZd.comp .snd) ((hφ.comp .snd).eq .fst))
  -- a definable function `z` with `z ε ∈ Z` and `φ (z ε) < ρ + ε`
  obtain ⟨z, hz, hzZ, hzφ⟩ : ∃ z : K → X, L.DefinableOver (univ : Set K) z ∧
      (∀ ε, 0 < ε → z ε ∈ Z) ∧ ∀ ε, 0 < ε → φ (z ε) < ρ + ε := by
    have hφ' : L.DefinableOver (univ : Set K) fun p : K × X => φ p.2 := hφ.comp .snd
    have hρ' := hu ρ
    obtain ⟨z, hz, h⟩ := exists_definableOver_choice (L := L)
      (P := fun (ε : K) (x : X) => x ∈ Z ∧ φ x < ρ + ε)
      (.and (hZd.comp .snd) (by fun_prop (disch := assumption)))
    have h' : ∀ ε, 0 < ε → z ε ∈ Z ∧ φ (z ε) < ρ + ε := fun ε hε => h ε <| by
      obtain ⟨_, ⟨x, hx, rfl⟩, -, hxε⟩ := hρ.exists_between (lt_add_of_pos_right ρ hε)
      exact ⟨x, hx, hxε⟩
    exact ⟨z, hz, fun ε hε => (h' ε hε).1, fun ε hε => (h' ε hε).2⟩
  -- its limit for `ε → 0+`
  have hlim : ∀ i, ∃ l, Tendsto (fun ε => coord K (z ε) i) (𝓝[>] 0) (𝓝 l) := fun i => by
    refine exists_tendsto_of_bounded (L := L) (C := δ + |coord K a i|)
      ((DefinableOver.apply i).comp hz.coord) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h₁ := hzZ ε hε i
    rw [coord_sub, Pi.sub_apply] at h₁
    linarith [abs_sub_abs_le_abs_sub (coord K (z ε) i) (coord K a i)]
  choose l hl using hlim
  have hzl : Tendsto z (𝓝[>] 0) (𝓝 ((coordEquiv K X).symm l)) := by
    have h₁ := (continuous_coordEquiv_symm (K := K) (X := X)).tendsto l |>.comp
      (tendsto_pi_nhds.2 hl)
    exact h₁.congr fun ε => coordEquiv_symm_coord (z ε)
  have hlZ : (coordEquiv K X).symm l ∈ Z := fun i => by
    rw [coord_sub, coord_coordEquiv_symm, Pi.sub_apply]
    refine le_of_tendsto ((hl i).sub tendsto_const_nhds).abs ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa using hzZ ε hε i
  refine ⟨_, hlZ, fun x hx => ?_⟩
  have h₁ : Tendsto (fun ε => φ (z ε)) (𝓝[>] 0) (𝓝 (φ ((coordEquiv K X).symm l))) :=
    (hc _ hlZ).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hzl, by
      filter_upwards [self_mem_nhdsWithin] with ε hε using hzZ ε hε⟩)
  have h₂ : Tendsto (fun ε : K => ρ + ε) (𝓝[>] 0) (𝓝 (ρ + 0)) :=
    (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
  rw [add_zero] at h₂
  refine (le_of_tendsto_of_tendsto h₁ h₂ ?_).trans (hρ.1 (mem_image_of_mem φ hx))
  filter_upwards [self_mem_nhdsWithin] with ε hε using (hzφ ε hε).le

/-! ### Zeros persist -/

/-- Zeros persist: let `Ψ` be a definable map with `Ψ (a, y) = 0` that is strictly differentiable at
`(a, y)`, and suppose that the partial derivative with respect to the first variable is invertible.
Then for all `u` near `y` there is a point `z` near `a` with `Ψ (z, u) = 0`. -/
theorem _root_.CoordSpace.HasSD.exists_zero {Ψ : X × Y → X} (hΨ : L.DefinableOver (univ : Set K) Ψ)
    {A : Matrix (Idx K X) (Idx K (X × Y)) K} (hA : HasSD Ψ A (a, y)) (h : IsUnit A.fstPart.det)
    (h₀ : Ψ (a, y) = 0) {N : Set X} (hN : N ∈ 𝓝 a) :
    ∀ᶠ u in 𝓝 y, ∃ z ∈ N, Ψ (z, u) = 0 := by
  -- replace `Ψ` by its product `Φ` with the inverse of the partial derivative
  set B := A.fstPart⁻¹ with hB
  let Φ : X × Y → Idx K X → K := fun p => B.mulVec (coord K (Ψ p))
  have hΦ₀ : ∀ p, Φ p = 0 → Ψ p = 0 := fun p hp => by
    have h₁ : A.fstPart.mulVec (Φ p) = coord K (Ψ p) := by
      rw [Matrix.mulVec_mulVec, hB, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]
    rw [hp, Matrix.mulVec_zero] at h₁
    exact coord_injective (by rw [← h₁, coord_zero])
  -- `Φ (z, u) - Φ (z', u)` is equal to `z - z'` up to an error of at most `r / 2`
  obtain ⟨C, hC, hCB⟩ := exists_abs_mulVec_le B
  obtain ⟨δ₁, hδ₁, h₁⟩ := hA (1 / (2 * C)) (by positivity)
  have h₂ : ∀ (z z' : X) (u : Y), (∀ i, |coord K (z - a) i| < δ₁) →
      (∀ i, |coord K (z' - a) i| < δ₁) → (∀ i, |coord K (u - y) i| < δ₁) → ∀ r, 0 ≤ r →
      (∀ i, |coord K (z - z') i| ≤ r) →
      ∀ i, |Φ (z, u) i - Φ (z', u) i - coord K (z - z') i| ≤ r / 2 := by
    intro z z' u hz hz' hu r hr hzz' i
    have h₃ : ∀ i, |coord K (u - u) i| ≤ r := fun i => by simpa using hr
    have h₄ := hCB _ _ (by positivity)
      (h₁ (z, u) (z', u) (Sum.rec hz hu) (Sum.rec hz' hu) r hr (Sum.rec hzz' h₃)) i
    rw [Matrix.mulVec_sub, coord_sub, Matrix.mulVec_sub, Prod.mk_sub_mk, mulVec_coord_prodMk,
      sub_self u, coord_zero, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec, hB,
      Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec] at h₄
    refine h₄.trans_eq ?_
    field_simp
  -- a closed box around `a` that is contained in `N` and on which `Φ (·, u)` is continuous
  obtain ⟨δ₂, hδ₂, h₃⟩ := (mem_nhds_iff_exists_box (K := K)).1 hN
  obtain ⟨δ₃, hδ₃, h₄⟩ := (eventually_nhds_iff_exists_box (K := K)).1 hA.eventually_continuousAt
  obtain ⟨δ, hδ, hδδ₁, hδδ₂, hδδ₃⟩ : ∃ δ > 0, δ < δ₁ ∧ δ < δ₂ ∧ δ < δ₃ := by
    obtain ⟨δ, hδ, h⟩ := exists_between (lt_min (lt_min hδ₁ hδ₂) hδ₃)
    exact ⟨δ, hδ, h.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      h.trans_le ((min_le_left _ _).trans (min_le_right _ _)), h.trans_le (min_le_right _ _)⟩
  have hBc : Continuous fun v : Idx K X → K => B.mulVec v :=
    continuous_iff_continuousAt.2 fun v => (HasSD.mulVec B v).continuousAt
  -- the condition on `u`
  have h₅ : ∀ᶠ u in 𝓝 y, ∀ i, |Φ (a, u) i| < δ / 8 := by
    refine eventually_all.2 fun i => ?_
    have h₆ : ContinuousAt (fun u => |Φ (a, u) i|) y :=
      (((continuous_apply i).comp (hBc.comp continuous_coord)).abs.continuousAt).comp
        (hA.continuousAt.comp (f := fun u : Y => (a, u))
          (continuous_const.prodMk continuous_id).continuousAt)
    refine h₆.eventually_lt continuousAt_const ?_
    simp only [Φ, h₀, coord_zero, Matrix.mulVec_zero, Pi.zero_apply, abs_zero]
    positivity
  have h₆ : ∀ᶠ u in 𝓝 y, ∀ i, |coord K (u - y) i| < min δ₁ δ₃ :=
    (eventually_nhds_iff_exists_box (K := K)).2 ⟨_, lt_min hδ₁ hδ₃, fun u hu => hu⟩
  filter_upwards [h₅, h₆] with u hu hu'
  have hu₁ : ∀ i, |coord K (u - y) i| < δ₁ := fun i => (hu' i).trans_le (min_le_left _ _)
  have hu₃ : ∀ i, |coord K (u - y) i| < δ₃ := fun i => (hu' i).trans_le (min_le_right _ _)
  -- the maximum norm of `Φ (·, u)` has a minimum on the box, at `z`
  obtain ⟨z, hz, hmin⟩ := exists_isMinOn_closedBox (L := L) (a := a) (δ := δ)
    (φ := fun z => maxAbs (Φ (z, u))) (by
      have h₇ : L.DefinableOver (univ : Set K) fun z : X => coord K (Ψ (z, u)) :=
        (hΨ.comp (DefinableOver.id.prodMk (.const_point fun c _ =>
          (L.dcl K).le_closure _ (mem_univ c)))).coord
      have h₈ : ∀ i j, B i j ∈ L.dcl K (univ : Set K) := fun i j =>
        (L.dcl K).le_closure _ (mem_univ _)
      have h₉ : L.DefinableOver (univ : Set K) fun z : X => Φ (z, u) := by
        change L.DefinableOver (univ : Set K) fun z : X =>
          (Matrix.of fun i j => B i j).mulVec (coord K (Ψ (z, u)))
        exact .mulVec (.pi fun i => .pi fun j => .const (h₈ i j)) h₇
      exact definableOver_maxAbs.comp h₉) hδ.le (fun _ => maxAbs_nonneg _) (by
      intro z hz
      refine ContinuousAt.continuousWithinAt ?_
      refine (continuous_maxAbs.comp (hBc.comp continuous_coord)).continuousAt.comp
        (ContinuousAt.comp (f := fun z : X => (z, u)) (g := Ψ) ?_
          (continuous_id.prodMk continuous_const).continuousAt)
      exact h₄ (z, u) (Sum.rec (fun i => (hz i).trans_lt hδδ₃) hu₃))
  change ∀ i, |coord K (z - a) i| ≤ δ at hz
  have ha : ∀ i, |coord K (a - a) i| ≤ δ := fun i => by simpa using hδ.le
  refine ⟨z, h₃ z fun i => (hz i).trans_lt hδδ₂, hΦ₀ _ ?_⟩
  -- the minimum `m` is at most `δ / 8`, so the distance of `z` from `a` is at most `δ / 2`
  set m := maxAbs (Φ (z, u)) with hm
  have hm₁ : m ≤ δ / 8 := (hmin ha).trans (maxAbs_le (by positivity) fun i => (hu i).le)
  have hz₁ : ∀ i, |coord K (z - a) i| ≤ δ / 2 := by
    have h₇ := h₂ z a u (fun i => (hz i).trans_lt hδδ₁) (fun i => (ha i).trans_lt hδδ₁) hu₁ _
      (maxAbs_nonneg _) (abs_le_maxAbs (coord K (z - a)))
    have h₈ : maxAbs (coord K (z - a)) ≤ δ / 8 + δ / 8 + maxAbs (coord K (z - a)) / 2 := by
      refine maxAbs_le (by have := maxAbs_nonneg (coord K (z - a)); positivity) fun i => ?_
      have h₉ := abs_le.1 (h₇ i)
      have h₁₀ := abs_le.1 ((abs_le_maxAbs (Φ (z, u)) i).trans hm₁)
      have h₁₁ := abs_lt.1 (hu i)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    exact fun i => (abs_le_maxAbs _ i).trans (by linarith)
  -- the point `z' = z - Φ (z, u)` belongs to the box as well, and there the norm is at most `m / 2`
  let z' : X := z - (coordEquiv K X).symm (Φ (z, u))
  have hz' : ∀ i, |coord K (z' - a) i| ≤ δ := fun i => by
    have h₇ : coord K (z' - a) i = coord K (z - a) i - Φ (z, u) i := by
      simp only [z', coord_sub, coord_coordEquiv_symm, Pi.sub_apply]
      ring
    have h₈ := abs_le.1 (hz₁ i)
    have h₉ := abs_le.1 ((abs_le_maxAbs (Φ (z, u)) i).trans hm₁)
    rw [h₇]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h₇ := h₂ z' z u (fun i => (hz' i).trans_lt hδδ₁) (fun i => (hz i).trans_lt hδδ₁) hu₁ m
    (maxAbs_nonneg _) fun i => by
      simpa [z'] using abs_le_maxAbs (Φ (z, u)) i
  have h₈ : maxAbs (Φ (z', u)) ≤ m / 2 := by
    refine maxAbs_le (by have := maxAbs_nonneg (Φ (z, u)); positivity) fun i => ?_
    have h₉ : Φ (z', u) i - Φ (z, u) i - coord K (z' - z) i = Φ (z', u) i := by simp [z']
    exact h₉ ▸ h₇ i
  -- so `m = 0`
  have h₉ : m ≤ m / 2 := (hmin hz').trans h₈
  have h₁₀ : m = 0 := le_antisymm (by linarith) (maxAbs_nonneg _)
  ext i
  exact abs_nonpos_iff.1 ((abs_le_maxAbs (Φ (z, u)) i).trans h₁₀.le)

/-- A definable map `f : X → X` with an invertible strict derivative `A` at `a` takes all values
near `f a`: if `|y - f a| ≤ r` and `r` is small, then there is `x` with `f x = y` such that
`x - a - A⁻¹ (y - f a)` is at most `ε * r`. -/
theorem _root_.CoordSpace.HasSD.exists_inverse {f : X → X} (hf : L.DefinableOver (univ : Set K) f)
    {A : Matrix (Idx K X) (Idx K X) K} (hA : HasSD f A a) (h : IsUnit A.det) {ε : K} (hε : 0 < ε) :
    ∃ η > 0, ∀ r ≤ η, ∀ y : X, (∀ i, |coord K (y - f a) i| ≤ r) →
      ∃ x, f x = y ∧ ∀ i, |(coord K (x - a) - A⁻¹.mulVec (coord K (y - f a))) i| ≤ ε * r := by
  obtain ⟨C, hC, hCA⟩ := exists_abs_mulVec_le A⁻¹
  -- the error of the linear approximation near `a`
  obtain ⟨ε', hε', hε₁, hε₂⟩ : ∃ ε' > 0, C * ε' ≤ 1 / 2 ∧ 2 * C ^ 2 * ε' ≤ ε := by
    refine ⟨min (1 / (2 * C)) (ε / (2 * C ^ 2)), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · calc C * min (1 / (2 * C)) (ε / (2 * C ^ 2)) ≤ C * (1 / (2 * C)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le
        _ = 1 / 2 := by field_simp
    · calc 2 * C ^ 2 * min (1 / (2 * C)) (ε / (2 * C ^ 2)) ≤ 2 * C ^ 2 * (ε / (2 * C ^ 2)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε := by field_simp
  obtain ⟨δ, hδ, h₁⟩ := hA ε' hε'
  -- a solution of `f x = y` near `a`
  have h₂ : ∀ᶠ y in 𝓝 (f a), ∃ x ∈ {x | ∀ i, |coord K (x - a) i| < δ}, f x - y = 0 := by
    have h₃ : HasSD (fun p : X × X => f p.1 - p.2) _ (a, f a) :=
      (HasSD.comp (f := fun p : X × X => p.1) hA (HasSD.fst _)).sub (HasSD.snd _)
    refine HasSD.exists_zero (L := L) (Ψ := fun p => f p.1 - p.2) (.of_coord ?_) h₃ ?_
      (sub_self _) ((hasBasis_nhds a).mem_of_mem hδ)
    · simp only [coord_sub]
      exact .sub_tuple (hf.comp .fst).coord DefinableOver.snd.coord
    · refine (congrArg (fun A : Matrix (Idx K X) (Idx K X) K => IsUnit A.det) ?_).mpr h
      ext i j
      simp [Matrix.fstPart]
  obtain ⟨η, hη, h₃⟩ := (eventually_nhds_iff_exists_box (K := K)).1 h₂
  refine ⟨η / 2, by positivity, fun r hr y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := h₃ y fun i => (hy i).trans_lt (by linarith)
  have hxy : f x = y := sub_eq_zero.1 hxy
  refine ⟨x, hxy, fun i => ?_⟩
  have hr₀ : 0 ≤ r := (abs_nonneg _).trans (hy i)
  -- the norm of `x - a` is at most `2 * C * r`
  set ρ := maxAbs (coord K (x - a)) with hρ
  have hρ₀ : 0 ≤ ρ := maxAbs_nonneg _
  have h₄ : ∀ i, |(coord K (x - a) - A⁻¹.mulVec (coord K (y - f a))) i| ≤ C * (ε' * ρ) := by
    intro i
    have h₅ := hCA _ _ (by positivity) (h₁ x a hx (fun i => by simpa using hδ) ρ hρ₀
      (abs_le_maxAbs _)) i
    rwa [hxy, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h,
      Matrix.one_mulVec, ← neg_sub, Pi.neg_apply, abs_neg] at h₅
  have h₆ : ρ ≤ C * r + ρ / 2 := by
    refine maxAbs_le (by positivity) fun i => ?_
    have h₇ := abs_le.1 (h₄ i)
    have h₈ := abs_le.1 (hCA _ _ hr₀ hy i)
    have h₉ : C * (ε' * ρ) ≤ ρ / 2 := by
      calc C * (ε' * ρ) = C * ε' * ρ := by ring
        _ ≤ 1 / 2 * ρ := mul_le_mul_of_nonneg_right hε₁ hρ₀
        _ = ρ / 2 := by ring
    rw [Pi.sub_apply] at h₇
    exact abs_le.2 ⟨by linarith, by linarith⟩
  calc |(coord K (x - a) - A⁻¹.mulVec (coord K (y - f a))) i| ≤ C * (ε' * ρ) := h₄ i
    _ ≤ C * (ε' * (2 * C * r)) := by
        have : ρ ≤ 2 * C * r := by linarith
        gcongr
    _ = 2 * C ^ 2 * ε' * r := by ring
    _ ≤ ε * r := mul_le_mul_of_nonneg_right hε₂ hr₀

end FirstOrder.Language
