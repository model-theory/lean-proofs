module

public import Formalized.P0109.General.Linear.Adjoint
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The Lie algebra of a representation

Let `S` be a group of points of `K ^ n` of dimension `n` in a saturated o-minimal expansion of an
ordered field `K`, and let `ρ` be a representation of `S` by matrices whose entries are definable
over a small set `D`. At an element `z` that is generic over `D` the map `ρ` has a differential `T`.
The space of all matrices `T v * ρ(z)⁻¹` does not depend on `z` (`mem_tangent`), it is invariant
under conjugation with the matrices `ρ g` (`conj_mem_tangent`), and it is a Lie algebra
(`lie_mem_tangent`). This is the Lie algebra of the group `ρ(S)`, defined without a topology on `S`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology Cardinal CoordSpace

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {S : Type w} [Group S] {n : ℕ} [PointGroup L K S n]
  {κ : Cardinal.{w}} {N : ℕ}

variable (L) in
/-- A representation as a function of points. -/
noncomputable def repMap (ρ : S →* Matrix (Fin N) (Fin N) K) (x : Fin n → K) :
    Matrix (Fin N) (Fin N) K := ρ (ofPt L S x)

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
@[simp] theorem repMap_pt (ρ : S →* Matrix (Fin N) (Fin N) K) (s : S) :
    repMap L ρ (pt L K s) = ρ s := by rw [repMap, ofPt_pt]

variable (hK : IsBig L K κ) (hS : ∃ s : S, IsGen L (∅ : Set K) (pt L K s))
  (ρ : S →* Matrix (Fin N) (Fin N) K) {D : Set K} (hD : #D < κ)
  (hρ : ∀ i j, L.DefinableOver D fun g => ρ g i j)

include hK hD in
omit [PointGroup L K S n] [Group S] in
/-- At a generic point a matrix whose entries are definable functions has a differential. -/
theorem exists_hasDiff_matrix {r : ℕ} {a : Fin r → K} (ha : IsGen L D a)
    {f : (Fin r → K) → Matrix (Fin N) (Fin N) K} (hf : ∀ i j, L.DefinableOver D fun x => f x i j) :
    ∃ T, HasDiff (K := K) f T a := by
  obtain ⟨T, hT⟩ := ha.exists_hasDiff hK hD (f := fun x (q : Fin N × Fin N) => f x q.1 q.2)
    (.pi fun q => hf q.1 q.2)
  let T' : (Fin r → K) →ₗ[K] Matrix (Fin N) (Fin N) K :=
    { toFun := fun v => Matrix.of fun i j => T v (i, j)
      map_add' := fun v w => by ext i j; simp
      map_smul' := fun c v => by ext i j; simp }
  refine ⟨T', fun c v h₀ hc => ?_⟩
  rw [hasVel_matrix_iff]
  exact fun i j => hasVel_iff_coord.1 (hT c v h₀ hc) (i, j)

include hK hD hρ in
/-- At a generic element a representation has a differential. -/
theorem exists_hasDiff_repMap {z : S} (hz : IsGen L D (pt L K z)) :
    ∃ T, HasDiff (K := K) (repMap L ρ) T (pt L K z) :=
  exists_hasDiff_matrix hK hD hz fun i j => (hρ i j).comp definableOver_ofPt

/-- The space of the matrices `T v * ρ(z)⁻¹`, where `T` is the differential of the representation
at `z`. -/
noncomputable def tangent (z : S) (T : (Fin n → K) →ₗ[K] Matrix (Fin N) (Fin N) K) :
    Submodule K (Matrix (Fin N) (Fin N) K) :=
  LinearMap.range (LinearMap.mulRight K (ρ z⁻¹) ∘ₗ T)

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] [L.IsOrdered]
  [L.Structure K] [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K]
  [PointGroup L K S n] in
theorem mem_tangent_iff {z : S} {T : (Fin n → K) →ₗ[K] Matrix (Fin N) (Fin N) K}
    {X : Matrix (Fin N) (Fin N) K} : X ∈ tangent ρ z T ↔ ∃ v, T v * ρ z⁻¹ = X := Iff.rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] [L.IsOrdered]
  [L.Structure K] [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
theorem map_mul_map_inv (g : S) : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] [L.IsOrdered]
  [L.Structure K] [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
theorem map_inv_mul_map (g : S) : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

variable {ρ} {z z₀ : S} {T T₀ : (Fin n → K) →ₗ[K] Matrix (Fin N) (Fin N) K}

include hK hD in
/-- The tangent space at two independent generic elements: use the right translation that maps one
to the other. -/
theorem mem_tangent_of_indep (hz₀ : IsGen L D (pt L K z₀))
    (hT₀ : HasDiff (K := K) (repMap L ρ) T₀ (pt L K z₀))
    (hz : IsGen L (D ∪ crd (pt L K z₀)) (pt L K z))
    (hT : HasDiff (K := K) (repMap L ρ) T (pt L K z)) (v : Fin n → K) :
    T v * ρ z⁻¹ ∈ tangent ρ z₀ T₀ := by
  obtain ⟨hz', hz₀'⟩ := isGen_pair_comm hz₀ hz
  let h : S := z⁻¹ * z₀
  have hzD := definableOver_const_self (L := L) D z
  have hh : IsGen L (D ∪ crd (pt L K z)) (pt L K h) := isGen_mul_left hz₀' hzD.inv_pointGroup
  have hzh := (isGen_pair_comm hz' hh).2
  obtain ⟨P, hP⟩ := exists_hasDiff_liftMap hK (hK.mk_union_lt hD (hK.mk_crd_lt _)) hzh
    (F := fun x => x * h)
    (.mul_pointGroup .id (definableOver_const_of_const (definableOver_const_self _ h)))
  let c : K → Fin n → K := fun t => pt L K z + t • v
  have h₀ : c 0 = pt L K z := by simp [c]
  have hc : HasVel c v := hasVel_line _ v
  have h₁ := (hT c v h₀ hc).mul (hasVel_const (ρ h))
  rw [mul_zero, add_zero] at h₁
  have h₂ := hT₀ (liftMap L K (fun x => x * h) ∘ c) (P v) (by
    rw [Function.comp_apply, h₀, liftMap_pt]
    simp [h]) (hP c v h₀ hc)
  have h₃ : T v * ρ h = T₀ (P v) := by
    refine h₁.unique (h₂.congr ?_ (.of_forall fun t => ?_)) <;>
      simp [repMap, liftMap]
  refine (mem_tangent_iff ρ).2 ⟨P v, ?_⟩
  rw [← h₃, mul_assoc, ← map_mul]
  simp [h]

include hK hS hD in
/-- **The tangent space does not depend on the generic element.** -/
theorem mem_tangent (hρ : ∀ i j, L.DefinableOver D fun g => ρ g i j)
    (hz₀ : IsGen L D (pt L K z₀)) (hT₀ : HasDiff (K := K) (repMap L ρ) T₀ (pt L K z₀))
    (hz : IsGen L D (pt L K z)) (hT : HasDiff (K := K) (repMap L ρ) T (pt L K z))
    (v : Fin n → K) : T v * ρ z⁻¹ ∈ tangent ρ z₀ T₀ := by
  -- compare with an element `z₁` that is independent from `z` and `z₀`
  obtain ⟨z₁, hz₁⟩ := exists_isGen_pt hK hS (hK.mk_union_lt (hK.mk_union_lt hD
    (hK.mk_crd_lt (pt L K z))) (hK.mk_crd_lt (pt L K z₀)))
  have h₁ : IsGen L (D ∪ crd (pt L K z)) (pt L K z₁) :=
    hz₁.mono (subset_union_left.trans ((L.dcl K).le_closure _))
  have h₂ : IsGen L (D ∪ crd (pt L K z₀)) (pt L K z₁) := by
    refine hz₁.mono (Subset.trans ?_ ((L.dcl K).le_closure _))
    exact union_subset (subset_union_left.trans subset_union_left) subset_union_right
  obtain ⟨hz₁', h₃⟩ := isGen_pair_comm hz h₁
  obtain ⟨T₁, hT₁⟩ := exists_hasDiff_repMap hK ρ hD hρ hz₁'
  obtain ⟨w, hw⟩ := (mem_tangent_iff ρ).1 (mem_tangent_of_indep hK hD hz₁' hT₁ h₃ hT v)
  rw [← hw]
  exact mem_tangent_of_indep hK hD hz₀ hT₀ h₂ hT₁ w

include hK hS hD in
/-- **The tangent space is invariant under conjugation.** -/
theorem conj_mem_tangent (hρ : ∀ i j, L.DefinableOver D fun g => ρ g i j)
    (hz₀ : IsGen L D (pt L K z₀)) (hT₀ : HasDiff (K := K) (repMap L ρ) T₀ (pt L K z₀)) (g : S)
    {X : Matrix (Fin N) (Fin N) K} (hX : X ∈ tangent ρ z₀ T₀) :
    ρ g * X * ρ g⁻¹ ∈ tangent ρ z₀ T₀ := by
  -- it is enough to consider generic elements `g`
  have key : ∀ g : S, IsGen L (D ∪ crd (pt L K z₀)) (pt L K g) →
      ∀ X ∈ tangent ρ z₀ T₀, ρ g * X * ρ g⁻¹ ∈ tangent ρ z₀ T₀ := by
    intro g hg X hX
    obtain ⟨v, rfl⟩ := (mem_tangent_iff ρ).1 hX
    obtain ⟨hg', hz₀'⟩ := isGen_pair_comm hz₀ hg
    have hgD := definableOver_const_self (L := L) D g
    have hgz : IsGen L D (pt L K (g * z₀)) := (isGen_mul_left hz₀' hgD).mono
      (subset_union_left.trans ((L.dcl K).le_closure _))
    obtain ⟨P, hP⟩ := exists_hasDiff_liftMap hK (hK.mk_union_lt hD (hK.mk_crd_lt _)) hz₀'
      (F := fun x => g * x) (.mul_pointGroup (definableOver_const_of_const hgD) .id)
    obtain ⟨T, hT⟩ := exists_hasDiff_repMap hK ρ hD hρ hgz
    let c : K → Fin n → K := fun t => pt L K z₀ + t • v
    have h₀ : c 0 = pt L K z₀ := by simp [c]
    have hc : HasVel c v := hasVel_line _ v
    have h₁ := (hasVel_const (ρ g)).mul (hT₀ c v h₀ hc)
    rw [zero_mul, zero_add] at h₁
    have h₂ := hT (liftMap L K (fun x => g * x) ∘ c) (P v) (by
      rw [Function.comp_apply, h₀, liftMap_pt]) (hP c v h₀ hc)
    have h₃ : ρ g * T₀ v = T (P v) := by
      refine h₁.unique (h₂.congr ?_ (.of_forall fun t => ?_)) <;>
        simp [repMap, liftMap]
    have h₄ := mem_tangent hK hS hD hρ hz₀ hT₀ hgz hT (P v)
    rwa [← h₃, mul_inv_rev, map_mul, ← mul_assoc, mul_assoc (ρ g)] at h₄
  obtain ⟨g₁, g₂, rfl, h₁, h₂⟩ := exists_mul_isGen hK hS (hK.mk_union_lt hD
    (hK.mk_crd_lt (pt L K z₀))) g
  have h₃ := key g₁ h₁ _ (key g₂ h₂ X hX)
  rw [mul_inv_rev, map_mul, map_mul]
  simpa only [mul_assoc] using h₃

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
/-- A linear functional on a space of matrices is a combination of the entries. -/
theorem dual_matrix_apply {m : Type*} [Fintype m] [DecidableEq m]
    (l : Module.Dual K (Matrix m m K)) (M : Matrix m m K) :
    l M = ∑ i, ∑ j, M i j * l (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] in
/-- All linear functionals on a space of matrices are continuous. -/
theorem continuous_dual_matrix [IsTopologicalRing K] {m : Type*} [Finite m]
    (l : Module.Dual K (Matrix m m K)) : Continuous l := by
  classical
  have := Fintype.ofFinite m
  rw [show (l : Matrix m m K → K) = _ from funext (dual_matrix_apply l)]
  fun_prop

include hK hS hD in
/-- **The tangent space is a Lie algebra.** -/
theorem lie_mem_tangent (hρ : ∀ i j, L.DefinableOver D fun g => ρ g i j)
    (hz₀ : IsGen L D (pt L K z₀)) (hT₀ : HasDiff (K := K) (repMap L ρ) T₀ (pt L K z₀))
    {X Y : Matrix (Fin N) (Fin N) K} (hX : X ∈ tangent ρ z₀ T₀) (hY : Y ∈ tangent ρ z₀ T₀) :
    X * Y - Y * X ∈ tangent ρ z₀ T₀ := by
  obtain ⟨v, hv⟩ := (mem_tangent_iff ρ).1 hX
  -- a curve through `z₀` such that the matrices have the velocity `X * ρ z₀`
  let c : K → Fin n → K := fun t => pt L K z₀ + t • v
  have h₀ : c 0 = pt L K z₀ := by simp [c]
  have hc : HasVel c v := hasVel_line _ v
  have h₁ : HasVel (repMap L ρ ∘ c) (X * (repMap L ρ ∘ c) 0) := by
    have h₂ := hT₀ c v h₀ hc
    rwa [Function.comp_apply, h₀, repMap_pt, ← hv, mul_assoc, map_inv_mul_map, mul_one]
  -- the inverse matrices
  obtain ⟨P, hP⟩ := exists_hasDiff_liftMap hK hD hz₀ (F := fun x => x⁻¹) (.inv_pointGroup .id)
  obtain ⟨T, hT⟩ := exists_hasDiff_repMap hK ρ hD hρ (isGen_inv hz₀)
  have h₂ := hT (liftMap L K (fun x => x⁻¹) ∘ c) (P v) (by
    rw [Function.comp_apply, h₀, liftMap_pt]) (hP c v h₀ hc)
  let d : K → Matrix (Fin N) (Fin N) K := fun t => ρ (ofPt L S (c t))⁻¹
  have h₃ : HasVel d (T (P v)) := by
    refine h₂.congr ?_ (.of_forall fun t => ?_) <;> simp [d, repMap, liftMap]
  -- the curve of conjugates of `Y' = ρ(z₀)⁻¹ * Y * ρ(z₀)`
  have h₄ := h₁.conj h₃ (fun t => map_mul_map_inv ρ _) (fun t => map_inv_mul_map ρ _)
    (ρ z₀⁻¹ * Y * ρ z₀)
  have h₅ : (repMap L ρ ∘ c) 0 * (ρ z₀⁻¹ * Y * ρ z₀) * d 0 = Y := by
    simp only [Function.comp_apply, d, h₀, repMap_pt, ofPt_pt]
    rw [← mul_assoc, ← mul_assoc, map_mul_map_inv, one_mul, mul_assoc, map_mul_map_inv, mul_one]
  rw [h₅] at h₄
  refine h₄.mem continuous_dual_matrix (by rwa [h₅]) (.of_forall fun t => ?_)
  have h₆ : ρ z₀⁻¹ * Y * ρ z₀ ∈ tangent ρ z₀ T₀ := by
    have h₇ := conj_mem_tangent hK hS hD hρ hz₀ hT₀ z₀⁻¹ hY
    rwa [inv_inv] at h₇
  exact conj_mem_tangent hK hS hD hρ hz₀ hT₀ _ h₆

end P0109.General
