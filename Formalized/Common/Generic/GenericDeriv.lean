module

public import Formalized.Common.Generic.OneVariable
public import Formalized.Common.Generic.Points
public import Formalized.Common.Generic.StrictDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
import Formalized.Common.Generic.Continuity
import Formalized.Common.Generic.Nhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Field

/-!
# Definable functions are strictly differentiable at generic points

Let `K` be a saturated o-minimal expansion of an ordered field, let `f : X → Y` be a map between
spaces with coordinates that is definable over a small set `D`, and let `a` be a point that is
generic over `D`.

* `IsGen.exists_hasSD`: near `a` the map `f` is strictly differentiable, and its derivative is a
  function that is definable over `D` and continuous. The entries of the derivative at `x` are the
  right derivatives of `f` in the directions of the coordinates. By the theorem on continuity they
  are continuous near `a`, and then the mean value inequality for one coordinate after the other
  gives the strict derivative.
* `IsGen.isUnit_det`: if `X = Y` and `a` is definable over `D` and `f a`, then the derivative of `f`
  at `a` is invertible. Indeed there is a definable function `g` with `g (f a) = a`, so that
  `g (f x) = x` for all `x` near `a`; now use the chain rule.

So no cell decomposition and no inverse function theorem is needed.
-/

@[expose] public section

open Set Filter Topology Cardinal CoordSpace

universe u v w

namespace CoordSpace

variable (K : Type w) [Field K] [TopologicalSpace K] {X : Type w} [AddCommGroup X] [Module K X]
  [TopologicalSpace X] [CoordSpace K X]

/-- The unit vector in the direction of the coordinate `i`. -/
def unitVec (i : Idx K X) : X := (coordEquiv K X).symm (Pi.single i 1)

variable {K}

/-- The coordinates of a point that is moved in the direction of a unit vector. -/
theorem coord_add_smul_unitVec (x : X) (t : K) (i : Idx K X) :
    coord K (x + t • unitVec K i) = coord K x + t • Pi.single i 1 := by
  simp [unitVec]

/-- The coordinate in the direction of the unit vector changes by `t`. -/
theorem coord_add_smul_unitVec_self (x : X) (t : K) (i : Idx K X) :
    coord K (x + t • unitVec K i) i = coord K x i + t := by
  rw [coord_add_smul_unitVec]
  simp

/-- The other coordinates do not change. -/
theorem coord_add_smul_unitVec_of_ne (x : X) (t : K) {i k : Idx K X} (h : k ≠ i) :
    coord K (x + t • unitVec K i) k = coord K x k := by
  rw [coord_add_smul_unitVec]
  simp [h]

/-- Moving a point in the direction of a unit vector is continuous. -/
theorem continuous_add_smul_unitVec [IsTopologicalRing K] (x : X) (i : Idx K X) :
    Continuous fun t : K => x + t • unitVec K i := by
  have h : Continuous fun t : K => coord K x + t • (Pi.single i 1 : Idx K X → K) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simp only [← coord_add_smul_unitVec] at h
  simpa only [Function.comp_def, coordEquiv_symm_coord] using
    (continuous_coordEquiv_symm (K := K) (X := X)).comp h

end CoordSpace

namespace FirstOrder.Language

section Rules

variable {L : Language.{u, v}} {K : Type w} [Field K] [TopologicalSpace K] [L.Structure K]
  {X : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X] {D : Set K}

/-- If `a` is generic over `D`, then a coordinate of `a` is not definable over `D` and the other
coordinates. -/
theorem IsGen.coord_notMem_dcl {a : X} (ha : IsGen L D a) (i : Idx K X) :
    coord K a i ∉ L.dcl K (D ∪ {c | ∃ k ≠ i, coord K a k = c}) := by
  refine fun h => ha.2 _ (coord_mem_crd a i) ((L.dcl K).monotone (union_subset_union_right _ ?_) h)
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨coord_mem_crd a k, fun h => hk (ha.1 h)⟩

/-- Moving a point in the direction of a coordinate is definable. -/
@[fun_prop]
theorem DefinableOver.add_smul_unitVec [DefinableField L K] [PlotSpace L K X]
    [DefinableCoord L K X] {Z : Type*} [PlotSpace L K Z] {f : Z → X} {g : Z → K}
    (hf : L.DefinableOver D f) (hg : L.DefinableOver D g) (i : Idx K X) :
    L.DefinableOver D fun z => f z + g z • unitVec K i := by
  have h : ∀ k, (Pi.single i 1 : Idx K X → K) k ∈ L.dcl K D := fun k => by
    rw [Pi.single_apply]
    split_ifs
    · exact DefinableOver.mem_dcl .one
    · exact DefinableOver.mem_dcl .zero
  refine .of_coord ?_
  simp only [coord_add_smul_unitVec]
  fun_prop (disch := assumption)

end Rules

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}

variable {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
  [PlotSpace L K X] [PlotSpace L K Y] [DefinableCoord L K X] [DefinableCoord L K Y]
  {D : Set K} {a : X}

omit [OrderTopology K] [L.IsOMinimal K] in
attribute [local fun_prop] DefinableOver.forall_point in
/-- Strict differentiability of `F z` at the point `f z` with the derivative `A z` is a definable
condition on `z`. -/
theorem DefinableOver.hasSD {Z : Type*} [PlotSpace L K Z] {F : Z → X → Y}
    {A : Z → Matrix (Idx K Y) (Idx K X) K} {f : Z → X}
    (hF : L.DefinableOver D fun p : Z × X => F p.1 p.2)
    (hA : ∀ j i, L.DefinableOver D fun z => A z j i) (hf : L.DefinableOver D f) :
    L.DefinableOver D fun z => HasSD (F z) (A z) (f z) := by
  simp only [HasSD, coord_sub, Pi.sub_apply, Matrix.mulVec, dotProduct]
  fun_prop

/-- The mean value inequality for one coordinate: on a box around `a`, let the function `h` be
continuous and grow in the direction of the coordinate `i` at most with the speed `B`. Then
`h (y + s • unitVec K i) - h y ≤ B * s` for `s ≥ 0`. -/
private theorem sub_le_mul_of_box {h : X → K} (hh : L.DefinableOver (Set.univ : Set K) h)
    {i : Idx K X} {B δ : K}
    (hc : ∀ x : X, (∀ k, |coord K (x - a) k| < δ) → ContinuousAt h x)
    (hr : ∀ x : X, (∀ k, |coord K (x - a) k| < δ) → ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : K),
      h (x + t • unitVec K i) - h x ≤ (B + ε) * t) {y : X} {s : K} (h₀ : 0 ≤ s)
    (hy : ∀ k, |coord K (y - a) k| < δ) (hs : ∀ k, |coord K (y + s • unitVec K i - a) k| < δ) :
    h (y + s • unitVec K i) - h y ≤ B * s := by
  -- the points between `y` and `y + s • unitVec K i` belong to the box
  have hbox : ∀ t ∈ Icc 0 s, ∀ k, |coord K (y + t • unitVec K i - a) k| < δ := by
    intro t ht k
    have h₁ := hy k
    have h₂ := hs k
    rw [coord_sub, Pi.sub_apply] at h₁ h₂ ⊢
    rcases eq_or_ne k i with rfl | hk
    · rw [coord_add_smul_unitVec_self, abs_lt] at h₂ ⊢
      rw [abs_lt] at h₁
      constructor <;> linarith [ht.1, ht.2]
    · rwa [coord_add_smul_unitVec_of_ne _ _ hk]
  have hmem : ∀ c : K, c ∈ L.dcl K Set.univ := fun c => (L.dcl K).le_closure _ (mem_univ c)
  have hg : L.DefinableOver (Set.univ : Set K) fun t : K => h (y + t • unitVec K i) :=
    hh.comp (.add_smul_unitVec (.const_point fun c _ => hmem c) .id i)
  have h₁ := sub_le_mul_of_forall_eventually hg h₀ (B := B)
    (fun t ht => ((hc _ (hbox t ht)).comp
      (f := fun t : K => y + t • unitVec K i)
      (continuous_add_smul_unitVec y i).continuousAt).continuousWithinAt)
    fun t ht ε hε => by
      simpa only [add_assoc, ← add_smul] using hr _ (hbox t ⟨ht.1, ht.2.le⟩) ε hε
  simpa using h₁

/-- The estimate for one coordinate: on a box around `a`, let the function `h` be continuous, and
let its right derivatives in the direction of the coordinate `i` differ from `r` by at most `ε`.
Then `h (y + s • unitVec K i) - h y` differs from `r * s` by at most `ε * |s|`. -/
private theorem abs_sub_sub_mul_le {h : X → K} (hh : L.DefinableOver (Set.univ : Set K) h)
    {i : Idx K X} {r ε δ : K}
    (hc : ∀ x : X, (∀ k, |coord K (x - a) k| < δ) → ContinuousAt h x)
    (hr : ∀ x : X, (∀ k, |coord K (x - a) k| < δ) →
      ∃ r', IsRightDeriv (fun t => h (x + t • unitVec K i)) 0 r' ∧ |r' - r| ≤ ε) {y : X} {s : K}
    (hy : ∀ k, |coord K (y - a) k| < δ) (hs : ∀ k, |coord K (y + s • unitVec K i - a) k| < δ) :
    |h (y + s • unitVec K i) - h y - r * s| ≤ ε * |s| := by
  have key : ∀ {y : X} {s : K}, 0 ≤ s → (∀ k, |coord K (y - a) k| < δ) →
      (∀ k, |coord K (y + s • unitVec K i - a) k| < δ) →
      |h (y + s • unitVec K i) - h y - r * s| ≤ ε * s := by
    intro y s h₀ hy hs
    have h₁ : h (y + s • unitVec K i) - h y ≤ (r + ε) * s :=
      sub_le_mul_of_box hh hc (fun x hx η hη => by
        obtain ⟨r', hr', hrr'⟩ := hr x hx
        filter_upwards [hr' η hη, self_mem_nhdsWithin] with t ht ht₀
        have h₂ := ht.2
        simp only [zero_add, zero_smul, add_zero] at h₂
        refine h₂.trans (mul_le_mul_of_nonneg_right ?_ (mem_Ioi.1 ht₀).le)
        linarith [(abs_le.1 hrr').2]) h₀ hy hs
    have h₂ : -h (y + s • unitVec K i) - -h y ≤ (-r + ε) * s :=
      sub_le_mul_of_box (h := fun x => -h x) hh.neg (fun x hx => (hc x hx).neg) (fun x hx η hη => by
        obtain ⟨r', hr', hrr'⟩ := hr x hx
        filter_upwards [hr' η hη, self_mem_nhdsWithin] with t ht ht₀
        have h₂ := ht.1
        simp only [zero_add, zero_smul, add_zero] at h₂
        have h₃ : (r - ε - η) * t ≤ (r' - η) * t :=
          mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 hrr').1]) (mem_Ioi.1 ht₀).le
        linarith) h₀ hy hs
    rw [abs_le]
    constructor <;> linarith
  rcases le_total 0 s with h₀ | h₀
  · rw [abs_of_nonneg h₀]
    exact key h₀ hy hs
  · have h₁ : y + s • unitVec K i + -s • unitVec K i = y := by simp
    have h₂ := key (neg_nonneg.2 h₀) hs (h₁.symm ▸ hy)
    rw [h₁, ← abs_neg] at h₂
    rw [abs_of_nonpos h₀]
    convert h₂ using 2
    ring

/-- At a generic point a definable function has a right derivative in the direction of every
coordinate. -/
theorem IsGen.exists_isRightDeriv (ha : IsGen L D a) {h : X → K} (hh : L.DefinableOver D h)
    (i : Idx K X) : ∃ r, IsRightDeriv (fun t => h (a + t • unitVec K i)) 0 r := by
  -- `g s` is the value of `h` at the point `a` with the `i`-th coordinate replaced by `s`
  let g : K → K := fun s => h ((coordEquiv K X).symm fun k => if k = i then s else coord K a k)
  have hg : L.DefinableOver (D ∪ {c | ∃ k ≠ i, coord K a k = c}) g := by
    refine (hh.mono subset_union_left).comp
      ((DefinableCoord.symm.mono (empty_subset _)).comp (.pi fun k => ?_))
    by_cases hk : k = i
    · simpa only [hk, ite_true] using DefinableOver.id
    · have h₁ : coord K a k ∈ L.dcl K (D ∪ {c | ∃ k ≠ i, coord K a k = c}) :=
        (L.dcl K).le_closure _ (mem_union_right _ ⟨k, hk, rfl⟩)
      simpa only [hk, ite_false] using DefinableOver.const h₁
  have h₁ := (eventually_isRightDeriv hg (ha.coord_notMem_dcl i)).self_of_nhds
  have h₂ : ∀ t, g (coord K a i + t) = h (a + t • unitVec K i) := fun t => by
    refine congrArg h (coord_injective (K := K) ?_)
    rw [coord_coordEquiv_symm]
    ext k
    by_cases hk : k = i
    · rw [hk, ite_eq_left rfl, coord_add_smul_unitVec_self]
    · rw [ite_eq_right hk, coord_add_smul_unitVec_of_ne _ _ hk]
  have h₃ := h₂ 0
  rw [add_zero] at h₃
  refine ⟨rightDeriv g (coord K a i), fun ε hε => (h₁ ε hε).mono fun t ht => ?_⟩
  simpa only [zero_add, h₂, h₃] using ht

/-- On a box around `a`, let `f` be continuous, and let the right derivative of the coordinate `j`
of `f` in the direction of the coordinate `i` differ from `A j i` by at most `ε`. Then the error of
the linear approximation of `f` with the matrix `A` is at most `card (Idx K X) * ε * r` for all
pairs of points of the box with distance at most `r`. -/
private theorem abs_sub_mulVec_le {f : X → Y} (hf : L.DefinableOver (Set.univ : Set K) f)
    {A : Matrix (Idx K Y) (Idx K X) K} {ε δ : K} (hε : 0 ≤ ε)
    (hc : ∀ x : X, (∀ k, |coord K (x - a) k| < δ) → ContinuousAt f x)
    (hr : ∀ x : X, (∀ k, |coord K (x - a) k| < δ) → ∀ j i,
      ∃ r, IsRightDeriv (fun t => coord K (f (x + t • unitVec K i)) j) 0 r ∧ |r - A j i| ≤ ε)
    {x y : X} (hx : ∀ k, |coord K (x - a) k| < δ) (hy : ∀ k, |coord K (y - a) k| < δ) {r : K}
    (hxy : ∀ i, |coord K (x - y) i| ≤ r) (j : Idx K Y) :
    |(coord K (f x - f y) - A.mulVec (coord K (x - y))) j| ≤ Fintype.card (Idx K X) * ε * r := by
  -- `z S` has the coordinates of `x` in `S` and the coordinates of `y` outside of `S`
  let z : Finset (Idx K X) → X := fun S =>
    (coordEquiv K X).symm fun k => if k ∈ S then coord K x k else coord K y k
  have hz : ∀ S k, coord K (z S) k = if k ∈ S then coord K x k else coord K y k := fun S k => by
    rw [coord_coordEquiv_symm]
  have hbox : ∀ S k, |coord K (z S - a) k| < δ := fun S k => by
    have h₁ := hx k
    have h₂ := hy k
    rw [coord_sub, Pi.sub_apply] at h₁ h₂ ⊢
    rw [hz]
    split_ifs <;> assumption
  -- we change one coordinate after the other
  have key : ∀ S : Finset (Idx K X), |coord K (f (z S)) j - coord K (f y) j -
      ∑ i ∈ S, A j i * coord K (x - y) i| ≤ S.card * ε * r := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h₁ : z ∅ = y := coord_injective (K := K) (funext fun k => by simp [hz])
      simp [h₁]
    | insert i S hi ih =>
      have h₁ : z (insert i S) = z S + coord K (x - y) i • unitVec K i := by
        refine coord_injective (K := K) (funext fun k => ?_)
        rcases eq_or_ne k i with rfl | hk
        · rw [coord_add_smul_unitVec_self, hz, hz, ite_eq_left (Finset.mem_insert_self k S),
            ite_eq_right hi, coord_sub, Pi.sub_apply, add_sub_cancel]
        · rw [coord_add_smul_unitVec_of_ne _ _ hk, hz, hz]
          simp [hk]
      have h₂ := abs_sub_sub_mul_le (h := fun x => coord K (f x) j)
        ((DefinableOver.apply j).comp hf.coord) (r := A j i) (ε := ε)
        (fun x hx => ((continuous_apply j).comp continuous_coord).continuousAt.comp (hc x hx))
        (fun x hx => hr x hx j i) (hbox S) (s := coord K (x - y) i) (h₁ ▸ hbox (insert i S))
      rw [← h₁] at h₂
      have h₃ : ε * |coord K (x - y) i| ≤ ε * r := mul_le_mul_of_nonneg_left (hxy i) hε
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_succ]
      rw [abs_le] at h₂ ih ⊢
      constructor <;> linarith
  have h₁ : z Finset.univ = x := coord_injective (K := K) (funext fun k => by simp [hz])
  have h₂ := key Finset.univ
  rw [h₁] at h₂
  rw [Pi.sub_apply, coord_sub, Pi.sub_apply]
  exact h₂

/-- A map that is definable over `D` is strictly differentiable near every point that is generic
over `D`, and the derivative is definable over `D` and continuous. -/
theorem IsGen.exists_hasSD (hK : IsBig L K κ) (hD : #D < κ) (ha : IsGen L D a) {f : X → Y}
    (hf : L.DefinableOver D f) :
    ∃ Df : X → Idx K Y → Idx K X → K, L.DefinableOver D Df ∧
      ∀ᶠ x in 𝓝 a, HasSD f (Matrix.of (Df x)) x ∧ ContinuousAt Df x := by
  let Df : X → Idx K Y → Idx K X → K := fun x j i =>
    rightDeriv (fun t => coord K (f (x + t • unitVec K i)) j) 0
  have hDf : ∀ j i, L.DefinableOver D fun x => Df x j i := fun j i =>
    definableOver_rightDeriv (F := fun x t => coord K (f (x + t • unitVec K i)) j) (by fun_prop)
      (by fun_prop)
  have hDf' : L.DefinableOver D Df := .pi fun j => .pi (hDf j)
  refine ⟨Df, hDf', ?_⟩
  -- the entries of the derivative are continuous near `a`
  have hcont : ∀ᶠ x in 𝓝 a, ContinuousAt Df x := by
    have h₁ := eventually_all.2 fun j => eventually_all.2 fun i =>
      ha.eventually_continuousAt hK hD (hDf j i)
    exact h₁.mono fun x hx => continuousAt_pi.2 fun j => continuousAt_pi.2 (hx j)
  refine Eventually.and ?_ hcont
  -- strict differentiability is a definable condition, so it is enough to look at the point `a`
  refine ha.eventually hK hD (.hasSD (F := fun _ => f) (by fun_prop)
    (fun j i => hDf j i) .id) fun ε hε => ?_
  -- near `a` the function `f` is continuous, the right derivatives in the directions of the
  -- coordinates exist, and they differ from those at `a` only a little
  have hr : ∀ᶠ x in 𝓝 a, ∀ j i,
      IsRightDeriv (fun t => coord K (f (x + t • unitVec K i)) j) 0 (Df x j i) := by
    refine eventually_all.2 fun j => eventually_all.2 fun i => ?_
    refine (ha.eventually hK hD (P := fun x => ∃ r : K,
      IsRightDeriv (fun t => coord K (f (x + t • unitVec K i)) j) 0 r) ?_
      (ha.exists_isRightDeriv (h := fun x => coord K (f x) j) (by fun_prop) i)).mono fun x hx =>
        isRightDeriv_rightDeriv hx
    simp only [IsRightDeriv, eventually_nhdsGT_zero_iff]
    fun_prop
  obtain ⟨ε', hε', hεN⟩ : ∃ ε' > 0, (Fintype.card (Idx K X) : K) * ε' ≤ ε := by
    refine ⟨ε / (Fintype.card (Idx K X) + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have hnear : ∀ᶠ x in 𝓝 a, ∀ j i, |Df x j i - Df a j i| < ε' := by
    refine eventually_all.2 fun j => eventually_all.2 fun i => ?_
    have h₁ : ContinuousAt (fun x => Df x j i) a :=
      continuousAt_pi.1 (continuousAt_pi.1 hcont.self_of_nhds j) i
    exact h₁.eventually ((nhds_basis_abs_sub_lt _).mem_of_mem hε')
  obtain ⟨δ, hδ, hbox⟩ := (eventually_nhds_iff_exists_box (K := K)).1
    ((ha.eventually_continuousAt hK hD hf).and (hr.and hnear))
  refine ⟨δ, hδ, fun x y hx hy r hr hxy j => ?_⟩
  exact (abs_sub_mulVec_le (hf.mono (subset_univ D)) hε'.le (fun x hx => (hbox x hx).1)
    (fun x hx j i => ⟨Df x j i, (hbox x hx).2.1 j i, ((hbox x hx).2.2 j i).le⟩) hx hy hxy j).trans
      (mul_le_mul_of_nonneg_right hεN hr)

/-- Let `f : X → X` be definable over `D`, and let `a` be generic over `D` and definable over `D`
and `f a`. Then the derivative of `f` at `a` is invertible. -/
theorem IsGen.isUnit_det (hK : IsBig L K κ) (hD : #D < κ) (ha : IsGen L D a) {f : X → X}
    (hf : L.DefinableOver D f) (h : crd a ⊆ L.dcl K (D ∪ crd (f a)))
    {A : Matrix (Idx K X) (Idx K X) K} (hA : HasSD f A a) : IsUnit A.det := by
  -- there is a definable function `g` with `g (f x) = x` for all `x` near `a`
  obtain ⟨g, hg, hga⟩ := exists_definableOver_eq h
  have hgf : ∀ᶠ x in 𝓝 a, g (f x) = x := by
    have h₁ : L.DefinableOver D fun x => coord K (g (f x)) = coord K x := by fun_prop
    exact (ha.eventually hK hD h₁ (congrArg _ hga)).mono fun x hx => coord_injective hx
  -- so the product of the derivatives of `g` and `f` is `1`
  obtain ⟨Dg, -, hDg⟩ := (ha.of_crd_subset rfl h).exists_hasSD hK hD hg
  have h₁ := (hDg.self_of_nhds.1.comp hA).congr (g := fun x => x) hgf
  have h₂ : Matrix.of (Dg (f a)) * A = 1 := h₁.unique (.id a)
  have h₃ := congrArg Matrix.det h₂
  rw [Matrix.det_mul, Matrix.det_one, mul_comm] at h₃
  exact isUnit_iff_exists_inv.2 ⟨_, h₃⟩

end FirstOrder.Language
