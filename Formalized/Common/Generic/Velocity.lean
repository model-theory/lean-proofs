module

public import Formalized.Common.Generic.Dimension
public import Formalized.Common.Generic.GenericDeriv
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Velocities of curves, and derivatives of definable maps

Let `K` be an ordered field with the order topology and let `V` be a topological vector space
over `K`. A curve `c : K → V` has the *velocity* `v` (`CoordSpace.HasVel`) if
`t⁻¹ • (c t - c 0)` tends to `v` for `t → 0`. The rules for velocities are consequences of the rules
for limits. A map `f` has the *differential* `T` at the point `a` (`CoordSpace.HasDiff`), where `T`
is a linear map, if it maps every curve through `a` with velocity `v` to a curve with velocity
`T v`. With this definition the chain rule is obvious.

In a saturated o-minimal expansion of an ordered field a definable map has a differential at every
generic point (`IsGen.exists_hasDiff`). We use differentials in the following two situations. Let
`f` be definable over `D` and let `a` be generic over `D`.

* `IsGen.injective_of_hasDiff`: if `a` is definable over `D` and `f a`, then the differential of `f`
  at `a` is injective.
* `IsGen.crd_subset_of_hasDiff_zero`: if the differential of `f` at `a` is `0`, then `f a` is
  definable over `D`.
-/

@[expose] public section

open Set Filter Topology Cardinal

universe u v w

namespace CoordSpace

/-! ### Velocities -/

section Velocity

variable {K : Type*} [Field K] [TopologicalSpace K] {V W U : Type*} [AddCommGroup V] [Module K V]
  [TopologicalSpace V] [AddCommGroup W] [Module K W] [TopologicalSpace W] [AddCommGroup U]
  [Module K U] [TopologicalSpace U]

/-- The curve `c` has the velocity `X` at the time `0`. -/
def HasVel (c : K → V) (X : V) : Prop := Tendsto (fun t => t⁻¹ • (c t - c 0)) (𝓝[≠] 0) (𝓝 X)

/-- The map `f` has the differential `T` at the point `a`: it maps curves through `a` with the
velocity `v` to curves with the velocity `T v`. -/
def HasDiff (f : V → W) (T : V →ₗ[K] W) (a : V) : Prop :=
  ∀ (c : K → V) (v : V), c 0 = a → HasVel c v → HasVel (f ∘ c) (T v)

variable {c d : K → V} {X Y : V}

theorem HasVel.unique [NeBot (𝓝[≠] (0 : K))] [T2Space V] (h : HasVel c X) (h' : HasVel c Y) :
    X = Y :=
  tendsto_nhds_unique h h'

theorem hasVel_const (v : V) : HasVel (fun _ : K => v) 0 := by
  simp only [HasVel, sub_self, smul_zero]
  exact tendsto_const_nhds

theorem HasVel.congr (h : HasVel c X) (h₀ : c 0 = d 0) (hcd : ∀ᶠ t in 𝓝[≠] (0 : K), c t = d t) :
    HasVel d X :=
  Tendsto.congr' (hcd.mono fun t ht => by rw [ht, h₀]) h

theorem HasVel.add [ContinuousAdd V] (h : HasVel c X) (h' : HasVel d Y) :
    HasVel (fun t => c t + d t) (X + Y) := by
  refine (Tendsto.add h h').congr fun t => ?_
  rw [← smul_add, add_sub_add_comm]

theorem HasVel.sum [ContinuousAdd V] {ι : Type*} (s : Finset ι) {c : ι → K → V} {X : ι → V}
    (h : ∀ i ∈ s, HasVel (c i) (X i)) : HasVel (fun t => ∑ i ∈ s, c i t) (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasVel_const (K := K) (0 : V)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem HasVel.sub [IsTopologicalAddGroup V] (h : HasVel c X) (h' : HasVel d Y) :
    HasVel (fun t => c t - d t) (X - Y) := by
  refine (Tendsto.sub h h').congr fun t => ?_
  rw [← smul_sub, sub_sub_sub_comm]

/-- Continuous linear maps. -/
theorem HasVel.map (h : HasVel c X) (T : V →ₗ[K] W) (hT : Continuous T) :
    HasVel (fun t => T (c t)) (T X) := by
  refine ((hT.tendsto X).comp h).congr fun t => ?_
  simp

/-- A curve with a velocity is continuous at `0`. -/
theorem HasVel.tendsto [ContinuousAdd V] [ContinuousSMul K V] (h : HasVel c X) :
    Tendsto c (𝓝[≠] 0) (𝓝 (c 0)) := by
  have h₁ : Tendsto (fun t : K => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₂ := (h₁.smul h).add_const (c 0)
  rw [zero_smul, zero_add] at h₂
  refine Tendsto.congr' ?_ h₂
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [smul_inv_smul₀ ht, sub_add_cancel]

/-- The line through `a` in the direction `v`. -/
theorem hasVel_line (a v : V) : HasVel (fun t : K => a + t • v) v := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [zero_smul, add_zero, add_sub_cancel_left, inv_smul_smul₀ ht]

/-- The product rule in a topological algebra. -/
theorem HasVel.mul {A : Type*} [Ring A] [Algebra K A] [TopologicalSpace A] [IsTopologicalRing A]
    [ContinuousSMul K A] {c d : K → A} {X Y : A} (h : HasVel c X) (h' : HasVel d Y) :
    HasVel (fun t => c t * d t) (X * d 0 + c 0 * Y) := by
  refine ((Tendsto.mul h h'.tendsto).add (h'.const_mul (c 0))).congr fun t => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub, sub_add_sub_cancel]

/-- The velocity of a curve of conjugates. Let `c` be a curve of invertible elements with the
velocity `X * c 0`, and let `d` be the curve of the inverses. Then the curve `c t * y * d t` has the
velocity `X * y' - y' * X`, where `y' = c 0 * y * d 0`. -/
theorem HasVel.conj [NeBot (𝓝[≠] (0 : K))] {A : Type*} [Ring A] [Algebra K A] [TopologicalSpace A]
    [IsTopologicalRing A] [ContinuousSMul K A] [T2Space A] {c d : K → A} {X Z : A}
    (h : HasVel c (X * c 0)) (h' : HasVel d Z) (hcd : ∀ t, c t * d t = 1)
    (hdc : ∀ t, d t * c t = 1) (y : A) :
    HasVel (fun t => c t * y * d t) (X * (c 0 * y * d 0) - c 0 * y * d 0 * X) := by
  -- the velocity of `d`
  have hZ : Z = -(d 0 * X) := by
    have h₁ := (h.mul h').unique ((hasVel_const (1 : A)).congr (hcd 0).symm
      (.of_forall fun t => (hcd t).symm))
    have h₂ : d 0 * (X * c 0 * d 0 + c 0 * Z) = 0 := by rw [h₁, mul_zero]
    rw [mul_add, mul_assoc X, hcd, mul_one, ← mul_assoc, hdc, one_mul, add_comm] at h₂
    exact eq_neg_of_add_eq_zero_left h₂
  have h₃ := (h.mul (hasVel_const y)).mul h'
  rw [hZ, mul_zero, add_zero] at h₃
  convert h₃ using 1
  simp only [mul_assoc, mul_neg, sub_eq_add_neg]

/-- If a curve stays in a subspace, and all linear functionals are continuous, then the velocity
belongs to the subspace. -/
theorem HasVel.mem [NeBot (𝓝[≠] (0 : K))] [T2Space K] (h : HasVel c X)
    (hV : ∀ l : Module.Dual K V, Continuous l) {p : Submodule K V} (h₀ : c 0 ∈ p)
    (hp : ∀ᶠ t in 𝓝[≠] (0 : K), c t ∈ p) : X ∈ p := by
  by_contra hX
  obtain ⟨l, hl, hl'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hX inferInstance
  have hl₀ : ∀ x ∈ p, l x = 0 := fun x hx => by
    have h₁ := Submodule.mem_map_of_mem (f := l) hx
    rwa [hl', Submodule.mem_bot] at h₁
  refine hl ((h.map l (hV l)).unique ((hasVel_const (0 : K)).congr (hl₀ _ h₀).symm ?_))
  exact hp.mono fun t ht => (hl₀ _ ht).symm

/-- Velocities of curves of matrices can be computed for every entry. -/
theorem hasVel_matrix_iff {m n : Type*} {c : K → Matrix m n K} {X : Matrix m n K} :
    HasVel c X ↔ ∀ i j, HasVel (fun t => c t i j) (X i j) := by
  have h : HasVel c X ↔ Tendsto (fun t i j => t⁻¹ • (c t i j - c 0 i j)) (𝓝[≠] (0 : K))
      (𝓝 fun i j => X i j) := Iff.rfl
  rw [h]
  simp only [tendsto_pi_nhds]
  exact Iff.rfl

theorem HasVel.prodMk {c : K → V} {d : K → W} {X : V} {Y : W} (h : HasVel c X) (h' : HasVel d Y) :
    HasVel (fun t => (c t, d t)) (X, Y) := by
  refine (Tendsto.prodMk_nhds h h').congr fun t => ?_
  rw [Prod.mk_sub_mk, Prod.smul_mk]

/-! ### Differentials -/

namespace HasDiff

variable {f g : V → W} {T : V →ₗ[K] W} {a : V}

/-- The chain rule. -/
theorem comp {g : W → U} {S : W →ₗ[K] U} (hg : HasDiff g S (f a)) (hf : HasDiff f T a) :
    HasDiff (g ∘ f) (S ∘ₗ T) a :=
  fun c v h₀ hc => hg (f ∘ c) (T v) (congrArg f h₀) (hf c v h₀ hc)

theorem unique [NeBot (𝓝[≠] (0 : K))] [T2Space W] {S : V →ₗ[K] W} (h : HasDiff f T a)
    (h' : HasDiff f S a) : T = S :=
  LinearMap.ext fun v => (h (fun t => a + t • v) v (by simp) (hasVel_line a v)).unique
    (h' (fun t => a + t • v) v (by simp) (hasVel_line a v))

theorem congr [ContinuousAdd V] [ContinuousSMul K V] (h : HasDiff f T a) (hfg : f =ᶠ[𝓝 a] g) :
    HasDiff g T a := by
  intro c v h₀ hc
  refine (h c v h₀ hc).congr ?_ ?_
  · rw [Function.comp_apply, Function.comp_apply, h₀, hfg.self_of_nhds]
  · have h₁ := hc.tendsto
    rw [h₀] at h₁
    exact h₁.eventually hfg

theorem prodMk {g : V → U} {S : V →ₗ[K] U} (h : HasDiff f T a) (h' : HasDiff g S a) :
    HasDiff (fun x => (f x, g x)) (T.prod S) a :=
  fun c v h₀ hc => (h c v h₀ hc).prodMk (h' c v h₀ hc)

/-- A continuous linear map is its own differential. -/
theorem linear (T : V →ₗ[K] W) (hT : Continuous T) (a : V) : HasDiff T T a :=
  fun _ _ _ hc => hc.map T hT

variable (a) in
theorem const (w : W) : HasDiff (fun _ : V => w) (0 : V →ₗ[K] W) a :=
  fun _ _ _ _ => hasVel_const w

end HasDiff

end Velocity

/-! ### Strict derivatives -/

section StrictDeriv

variable {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K]
  [OrderTopology K] {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X]
  [CoordSpace K X] [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]

/-- The linear map with a given matrix with respect to the coordinates. -/
def matrixMap (A : Matrix (Idx K Y) (Idx K X) K) : X →ₗ[K] Y :=
  (coordEquiv K Y).symm.toLinearMap ∘ₗ A.mulVecLin ∘ₗ (coordEquiv K X).toLinearMap

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
theorem coord_matrixMap (A : Matrix (Idx K Y) (Idx K X) K) (x : X) :
    coord K (matrixMap A x) = A.mulVec (coord K x) := by
  simp only [matrixMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coord_coordEquiv_symm]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
@[simp] theorem matrixMap_one : (matrixMap 1 : X →ₗ[K] X) = LinearMap.id := by
  refine LinearMap.ext fun x => coord_injective (K := K) ?_
  rw [coord_matrixMap, Matrix.one_mulVec, LinearMap.id_apply]

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
/-- Velocities can be computed in coordinates. -/
theorem hasVel_iff_coord {c : K → X} {v : X} :
    HasVel c v ↔ ∀ i, HasVel (fun t => coord K (c t) i) (coord K v i) := by
  have h₁ : ∀ i, (fun t => t⁻¹ • (coord K (c t) i - coord K (c 0) i)) =
      fun t => coord K (t⁻¹ • (c t - c 0)) i := fun i => by
    funext t
    simp
  simp only [HasVel, h₁]
  constructor
  · intro h i
    exact ((continuous_apply i).comp continuous_coord).continuousAt.tendsto.comp h
  · intro h
    have h₂ := ((continuous_coordEquiv_symm (K := K) (X := X)).tendsto (coord K v)).comp
      (tendsto_pi_nhds.2 h)
    rw [coordEquiv_symm_coord] at h₂
    refine h₂.congr fun t => ?_
    exact coordEquiv_symm_coord _

/-- Velocities in a space with coordinates are unique. -/
theorem HasVel.unique_coord {c : K → X} {v w : X} (h : HasVel c v) (h' : HasVel c w) : v = w :=
  coord_injective (K := K) (funext fun i =>
    (hasVel_iff_coord.1 h i).unique (hasVel_iff_coord.1 h' i))

/-- A strict derivative is a differential. -/
theorem HasSD.hasDiff {f : X → Y} {A : Matrix (Idx K Y) (Idx K X) K} {a : X} (h : HasSD f A a) :
    HasDiff f (matrixMap A) a := by
  intro c v h₀ hc
  rw [hasVel_iff_coord] at hc ⊢
  intro j
  rw [coord_matrixMap]
  -- the quotients of differences of the coordinates of the curve
  let w : K → Idx K X → K := fun t i => t⁻¹ • (coord K (c t) i - coord K (c 0) i)
  have hw : ∀ i, Tendsto (fun t => w t i) (𝓝[≠] 0) (𝓝 (coord K v i)) := hc
  have h₁ : Tendsto (fun t => A.mulVec (w t) j) (𝓝[≠] 0) (𝓝 (A.mulVec (coord K v) j)) :=
    tendsto_finsetSum _ fun i _ => (hw i).const_mul (A j i)
  -- the error of the linear approximation
  let E : K → K := fun t =>
    t⁻¹ • (coord K (f (c t)) j - coord K (f (c 0)) j) - A.mulVec (w t) j
  suffices hE : Tendsto E (𝓝[≠] 0) (𝓝 0) by
    refine ((h₁.add hE).congr fun t => ?_).trans (by rw [add_zero])
    simp only [E, add_sub_cancel]
    rfl
  rw [LinearOrderedAddCommGroup.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC, hvC⟩ : ∃ C : K, 0 < C ∧ ∀ i, |coord K v i| < C := by
    refine ⟨∑ i, |coord K v i| + 1, add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun i _ => abs_nonneg _) one_pos, fun i => ?_⟩
    exact (Finset.single_le_sum (f := fun i => |coord K v i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)).trans_lt (lt_add_one _)
  have h₂ : ∀ᶠ t in 𝓝[≠] (0 : K), ∀ i, |w t i| < C :=
    eventually_all.2 fun i => ((continuous_abs.tendsto _).comp (hw i)).eventually
      (gt_mem_nhds (hvC i))
  obtain ⟨δ, hδ, hδ'⟩ := h (ε / (2 * C)) (by positivity)
  have h₃ : ∀ᶠ t in 𝓝[≠] (0 : K), ∀ i, |coord K (c t - a) i| < δ := by
    refine eventually_all.2 fun i => ?_
    have h₄ := LinearOrderedAddCommGroup.tendsto_nhds.1 (hc i).tendsto δ hδ
    refine h₄.mono fun t ht => ?_
    rwa [coord_sub, Pi.sub_apply, ← h₀]
  filter_upwards [h₂, h₃, self_mem_nhdsWithin] with t ht₂ ht₃ ht
  have ht₀ : t ≠ 0 := ht
  have h₅ : ∀ i, coord K (c t - a) i = t * w t i := fun i => by
    simp only [w, smul_eq_mul, coord_sub, Pi.sub_apply, ← h₀]
    rw [mul_inv_cancel_left₀ ht₀]
  have h₆ := hδ' (c t) a ht₃ (by simp [hδ]) (C * |t|) (by positivity) (fun i => by
    rw [h₅, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (ht₂ i).le (abs_nonneg t)) j
  have h₇ : E t = t⁻¹ * (coord K (f (c t) - f a) - A.mulVec (coord K (c t - a))) j := by
    have h₈ : A.mulVec (coord K (c t - a)) j = t * A.mulVec (w t) j := by
      rw [show coord K (c t - a) = t • w t from funext h₅, Matrix.mulVec_smul]
      rfl
    simp only [E, smul_eq_mul, Pi.sub_apply, coord_sub] at h₈ ⊢
    rw [h₈, h₀, mul_sub t⁻¹ _ (t * _), inv_mul_cancel_left₀ ht₀]
  rw [sub_zero, h₇, abs_mul, abs_inv]
  have ht' : 0 < |t| := abs_pos.2 ht₀
  calc |t|⁻¹ * _ ≤ |t|⁻¹ * (ε / (2 * C) * (C * |t|)) :=
        mul_le_mul_of_nonneg_left h₆ (inv_nonneg.2 ht'.le)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

end StrictDeriv

end CoordSpace

/-! ### Differentials of definable maps at generic points -/

namespace FirstOrder.Language

open CoordSpace

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}

variable {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
  [PlotSpace L K X] [PlotSpace L K Y] [DefinableCoord L K X] [DefinableCoord L K Y]
  {D : Set K} {a : X}

/-- A map that is definable over `D` has a differential at every point that is generic over `D`. -/
theorem IsGen.exists_hasDiff (hK : IsBig L K κ) (hD : #D < κ) (ha : IsGen L D a) {f : X → Y}
    (hf : L.DefinableOver D f) : ∃ T : X →ₗ[K] Y, HasDiff f T a := by
  obtain ⟨Df, -, h⟩ := ha.exists_hasSD hK hD hf
  exact ⟨_, h.self_of_nhds.1.hasDiff⟩

omit [DefinableField L K] in
/-- If a condition that is definable over `D` holds at a generic point `a`, then it holds on every
curve through `a` with a velocity, for small times. -/
theorem IsGen.eventually_curve (hK : IsBig L K κ) (hD : #D < κ) (ha : IsGen L D a) {P : X → Prop}
    (hP : L.DefinableOver D P) (h : P a) {c : K → X} {v : X} (h₀ : c 0 = a) (hc : HasVel c v) :
    ∀ᶠ t in 𝓝[≠] (0 : K), P (c t) := by
  have h₁ := ha.eventually hK hD hP h
  have h₂ : Tendsto (fun t => coord K (c t)) (𝓝[≠] 0) (𝓝 (coord K a)) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h₃ := (hasVel_iff_coord.1 hc i).tendsto
    rwa [h₀] at h₃
  have h₃ := (continuous_coordEquiv_symm.tendsto _).comp h₂
  rw [coordEquiv_symm_coord] at h₃
  refine (h₃.eventually h₁).mono fun t ht => ?_
  rwa [Function.comp_apply, coordEquiv_symm_coord] at ht

/-- Let `f` be definable over `D`, let `a` be generic over `D`, and suppose that `a` is definable
over `D` and `f a`. Then the differential of `f` at `a` is injective. -/
theorem IsGen.injective_of_hasDiff (hK : IsBig L K κ) (hD : #D < κ) (ha : IsGen L D a) {f : X → Y}
    (hf : L.DefinableOver D f) (h : crd a ⊆ L.dcl K (D ∪ crd (f a))) {T : X →ₗ[K] Y}
    (hT : HasDiff f T a) : Function.Injective T := by
  -- `a` is a definable function `g` of independent coordinates of `f a`
  obtain ⟨σ, hσ, hσ'⟩ := exists_coords (L := L) D (f a)
  let π : Y → Fin (dim L D (f a)) → K := fun y i => coord K y (σ i)
  have hπ : L.DefinableOver D π :=
    .pi fun i => (DefinableOver.apply (σ i)).comp DefinableOver.id.coord
  have h₁ : crd a ⊆ L.dcl K (D ∪ crd (π (f a))) := h.trans
    (dcl_subset_dcl (union_subset (subset_union_left.trans ((L.dcl K).le_closure _)) hσ'))
  obtain ⟨g, hg, hga⟩ := exists_definableOver_eq h₁
  obtain ⟨S, hS⟩ := IsGen.exists_hasDiff hK hD hσ hg
  rw [injective_iff_map_eq_zero]
  intro v hv
  let c : K → X := fun t => a + t • v
  have h₀ : c 0 = a := by simp [c]
  have hc : HasVel c v := hasVel_line a v
  have h₂ : HasVel (fun t => π (f (c t))) (π (T v)) :=
    hasVel_iff_coord.2 fun i => hasVel_iff_coord.1 (hT c v h₀ hc) (σ i)
  have h₃ : HasVel (fun t => g (π (f (c t)))) (S (π (T v))) :=
    hS _ _ (congrArg (fun x => π (f x)) h₀) h₂
  have h₄ : ∀ᶠ t in 𝓝[≠] (0 : K), g (π (f (c t))) = c t := by
    refine ha.eventually_curve hK hD (P := fun x => g (π (f x)) = x) ?_ hga h₀ hc
    have h₅ : L.DefinableOver D fun x => coord K (g (π (f x))) = coord K x := by fun_prop
    exact (congrArg _ (funext fun x => propext coord_injective.eq_iff)).mp h₅
  have h₅ := (h₃.congr (by rw [h₀]; exact hga) h₄).unique_coord hc
  rw [← h₅, hv]
  have h₆ : π 0 = 0 := funext fun i => by simp [π]
  rw [h₆, map_zero]

/-- Let `f` be definable over `D`, let `a` be generic over `D`, and suppose that the differential of
`f` at `a` is `0`. Then `f a` is definable over `D`. -/
theorem IsGen.crd_subset_of_hasDiff_zero (hK : IsBig L K κ) (hD : #D < κ) (ha : IsGen L D a)
    {f : X → Y} (hf : L.DefinableOver D f) (hT : HasDiff f (0 : X →ₗ[K] Y) a) :
    crd (f a) ⊆ L.dcl K D := by
  rintro _ ⟨j, rfl⟩
  by_contra hj
  -- `a` is a definable function `g` of `e = coord K (f a) j` and fewer coordinates of `a`
  let e : X → K := fun x => coord K (f x) j
  have he : L.DefinableOver D e := (DefinableOver.apply j).comp hf.coord
  have hj' : IsGen L D (e a) := isGen_self_iff.2 hj
  have hdim : dim L (D ∪ crd (e a)) a + 1 = Fintype.card (Idx K X) := by
    have h₁ := dim_add_dim_comm (L := L) (D := D) a (e a)
    have h₂ : dim L (D ∪ crd a) (e a) = 0 := dim_eq_zero_iff.2 (he.crd_subset a)
    have h₃ : dim L D (e a) = 1 := by
      rw [isGen_iff_dim.1 hj']
      exact Fintype.card_unit
    have h₄ := isGen_iff_dim.1 ha
    omega
  obtain ⟨σ, hσ, hσ'⟩ := exists_coords (L := L) (D ∪ crd (e a)) a
  let π : X → Fin (dim L (D ∪ crd (e a)) a) → K := fun y i => coord K y (σ i)
  have hπ : L.DefinableOver D π :=
    .pi fun i => (DefinableOver.apply (σ i)).comp DefinableOver.id.coord
  have hgen : IsGen L D (e a, π a) := isGen_prod_iff.2 ⟨hj', hσ⟩
  have h₁ : crd a ⊆ L.dcl K (D ∪ crd (e a, π a)) := by
    rw [crd_prodMk, ← union_assoc]
    exact hσ'
  obtain ⟨g, hg, hga⟩ := exists_definableOver_eq h₁
  obtain ⟨S, hS⟩ := IsGen.exists_hasDiff hK hD hgen hg
  -- the differentials show that a vector is determined by fewer coordinates
  let πl : X →ₗ[K] Fin (dim L (D ∪ crd (e a)) a) → K :=
    LinearMap.pi fun i => LinearMap.proj (σ i) ∘ₗ (coordEquiv K X).toLinearMap
  have hinj : Function.Injective πl := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let c : K → X := fun t => a + t • v
    have h₀ : c 0 = a := by simp [c]
    have hc : HasVel c v := hasVel_line a v
    have h₂ : HasVel (fun t => π (c t)) (πl v) :=
      hasVel_iff_coord.2 fun i => hasVel_iff_coord.1 hc (σ i)
    have h₃ : HasVel (fun t => e (c t)) 0 := by
      have h₄ := hasVel_iff_coord.1 (hT c v h₀ hc) j
      simpa using h₄
    have h₄ : HasVel (fun t => g (e (c t), π (c t))) (S (0, πl v)) :=
      hS _ _ (by rw [h₀]) (h₃.prodMk h₂)
    have h₅ : ∀ᶠ t in 𝓝[≠] (0 : K), g (e (c t), π (c t)) = c t := by
      refine ha.eventually_curve hK hD (P := fun x => g (e x, π x) = x) ?_ hga h₀ hc
      have h₆ : L.DefinableOver D fun x => coord K (g (e x, π x)) = coord K x := by fun_prop
      exact (congrArg _ (funext fun x => propext coord_injective.eq_iff)).mp h₆
    have h₆ := (h₄.congr (by rw [h₀]; exact hga) h₅).unique_coord hc
    rw [← h₆, hv]
    exact map_zero S
  have h₂ := LinearMap.finrank_le_finrank_of_injective hinj
  rw [(coordEquiv K X).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h₂
  omega

end FirstOrder.Language
