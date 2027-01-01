module

public import Formalized.Common.Generic.Velocity
public import Formalized.P0109.General.Linear.Constants
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The dimension of the automorphism group of a semisimple Lie algebra

Let `K` be a saturated o-minimal expansion of an ordered field, and let `c` be the structure
constants of a Lie algebra on `K ^ n` whose Killing form is non-degenerate. We show that every
automorphism, as a point of the space of matrices, has at most the dimension `n` over the
parameters `c` (`dim_isConstAut_le`). The reason is that the velocities of curves of automorphisms
are derivations, and all derivations are inner.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology Cardinal CoordSpace

universe u v w

namespace P0109.General

variable {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] {n : ℕ}

theorem hasVel_mulVec {A : K → Matrix (Fin n) (Fin n) K} {Z : Matrix (Fin n) (Fin n) K}
    (hA : HasVel A Z) (x : Fin n → K) :
    HasVel (fun t => (A t).mulVec x) (Z.mulVec x) := by
  refine hasVel_iff_coord.2 fun i => ?_
  change HasVel (fun t => ∑ j, A t i j * x j) (∑ j, Z i j * x j)
  refine HasVel.sum _ fun j _ => ?_
  have h := (hasVel_matrix_iff.1 hA i j).mul (hasVel_const (x j))
  rwa [mul_zero, add_zero] at h

theorem hasVel_brk (c : Fin n → Fin n → Fin n → K) {p q : K → Fin n → K} {X Y : Fin n → K}
    (hp : HasVel p X) (hq : HasVel q Y) :
    HasVel (fun t => brk c (p t) (q t)) (brk c X (q 0) + brk c (p 0) Y) := by
  refine hasVel_iff_coord.2 fun k => ?_
  have h : HasVel (fun t => ∑ i, ∑ j, p t i * q t j * c i j k)
      (∑ i, ∑ j, (X i * q 0 j + p 0 i * Y j) * c i j k) := by
    refine HasVel.sum _ fun i _ => HasVel.sum _ fun j _ => ?_
    have h₁ := ((hasVel_iff_coord.1 hp i).mul (hasVel_iff_coord.1 hq j)).mul
      (hasVel_const (c i j k))
    rwa [mul_zero, add_zero] at h₁
  have h₂ : (brk c X (q 0) + brk c (p 0) Y) k =
      ∑ i, ∑ j, (X i * q 0 j + p 0 i * Y j) * c i j k := by
    simp only [Pi.add_apply, brk, add_mul, Finset.sum_add_distrib]
  change HasVel (fun t => ∑ i, ∑ j, p t i * q t j * c i j k) ((brk c X (q 0) + brk c (p 0) Y) k)
  rwa [h₂]

/-- The velocity of a curve of automorphisms is a derivation, up to the multiplication with an
automorphism. -/
theorem velocity_aut {c : Fin n → Fin n → Fin n → K} {A : K → Matrix (Fin n) (Fin n) K}
    {Z : Matrix (Fin n) (Fin n) K} (hA : HasVel A Z) (h₀ : IsConstAut c (A 0))
    (h : ∀ᶠ t in 𝓝[≠] (0 : K), IsConstAut c (A t)) (x y : Fin n → K) :
    Z.mulVec (brk c x y) = brk c (Z.mulVec x) ((A 0).mulVec y) +
      brk c ((A 0).mulVec x) (Z.mulVec y) := by
  have h₁ := hasVel_mulVec hA (brk c x y)
  have h₂ := hasVel_brk c (hasVel_mulVec hA x) (hasVel_mulVec hA y)
  exact h₁.unique_coord (h₂.congr (h₀.2 x y).symm (h.mono fun t ht => (ht.2 x y).symm))

variable {L : Language.{u, v}} [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}} {D : Set K}
  {c : Fin n → Fin n → Fin n → K}

/-- A family of matrix entries as a matrix. -/
def toMat {K : Type*} (a : Fin n × Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => a (i, j)

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] in
theorem definableOver_isConstAut (hc : ∀ i j k, c i j k ∈ L.dcl K D) :
    L.DefinableOver D fun a : Fin n × Fin n → K => IsConstAut c (toMat a) := by
  have h : ∀ i j : Fin n, (if i = j then (1 : K) else 0) ∈ L.dcl K D := fun i j => by
    split_ifs
    · exact DefinableOver.one.mem_dcl
    · exact DefinableOver.zero.mem_dcl
  have h₁ : L.DefinableOver D fun a : Fin n × Fin n → K =>
      (∃ b : Fin n × Fin n → K, (∀ i j, ∑ k, a (i, k) * b (k, j) = if i = j then 1 else 0) ∧
        ∀ i j, ∑ k, b (i, k) * a (k, j) = if i = j then 1 else 0) ∧
      ∀ x y : Fin n → K, ∀ l, ∑ k, a (l, k) * (∑ i, ∑ j, x i * y j * c i j k) =
        ∑ i, ∑ j, (∑ k, a (i, k) * x k) * (∑ k, a (j, k) * y k) * c i j l := by
    fun_prop (disch := first | exact h _ _ | exact hc _ _ _)
  refine (congrArg _ (funext fun a => propext (and_congr ?_ ?_))).mp h₁
  · constructor
    · rintro ⟨b, h₂, h₃⟩
      refine ⟨toMat b, Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
      · rw [Matrix.mul_apply, Matrix.one_apply]
        exact h₂ i j
      · rw [Matrix.mul_apply, Matrix.one_apply]
        exact h₃ i j
    · rintro ⟨B, h₂, h₃⟩
      refine ⟨fun p => B p.1 p.2, fun i j => ?_, fun i j => ?_⟩
      · have h₄ := congrFun (congrFun h₂ i) j
        rwa [Matrix.mul_apply, Matrix.one_apply] at h₄
      · have h₄ := congrFun (congrFun h₃ i) j
        rwa [Matrix.mul_apply, Matrix.one_apply] at h₄
  · exact forall_congr' fun x => forall_congr' fun y => funext_iff.symm

/-- **The dimension of the automorphism group.** Let `c` be the structure constants of a Lie algebra
on `K ^ n` whose Killing form is non-degenerate, and suppose that they are definable over `D`. Then
every automorphism has at most the dimension `n` over `D`. -/
theorem dim_isConstAut_le (hK : IsBig L K κ) (hD : #D < κ) (hcD : ∀ i j k, c i j k ∈ L.dcl K D)
    (hc : IsLieConst c) (hn : IsNondegConst c) {a : Fin n × Fin n → K}
    (ha : IsConstAut c (toMat a)) : dim L D a ≤ n := by
  obtain ⟨σ, f, hf, hu, hfu⟩ := exists_param (L := L) D a
  set u : Fin (dim L D a) → K := fun i => coord K a (σ i) with hu_def
  obtain ⟨T, hT⟩ := hu.exists_hasDiff hK hD hf
  have hinj : Function.Injective T := by
    refine hu.injective_of_hasDiff hK hD hf ?_ hT
    rintro _ ⟨i, rfl⟩
    rw [hfu]
    exact coord_mem_dcl a (σ i)
  obtain ⟨B, hAB, hBA⟩ := ha.1
  -- the velocities are inner derivations, up to the multiplication with an automorphism
  have key : ∀ v, ∃ z, ∀ x, (toMat (T v)).mulVec (B.mulVec x) = brk c z x := by
    intro v
    let p : K → Fin (dim L D a) → K := fun t => u + t • v
    have h₀ : p 0 = u := by simp [p]
    have hp : HasVel p v := hasVel_line _ v
    have h₁ : HasVel (fun t => toMat (f (p t))) (toMat (T v)) :=
      hasVel_matrix_iff.2 fun i j => hasVel_iff_coord.1 (hT p v h₀ hp) (i, j)
    have h₂ : ∀ᶠ t in 𝓝[≠] (0 : K), IsConstAut c (toMat (f (p t))) :=
      hu.eventually_curve hK hD (P := fun x => IsConstAut c (toMat (f x)))
        ((definableOver_isConstAut hcD).comp hf) (hfu.symm ▸ ha) h₀ hp
    have h₃ := velocity_aut h₁ (by rw [h₀, hfu]; exact ha) h₂
    simp only [h₀, hfu] at h₃
    refine exists_eq_brk_of_derivation hc hn
      ((toMat (T v)).mulVecLin ∘ₗ B.mulVecLin) fun x y => ?_
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    -- `B` is the inverse automorphism
    have hB : ∀ x, (toMat a).mulVec (B.mulVec x) = x := fun x => by
      rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
    have hB' : ∀ x, B.mulVec ((toMat a).mulVec x) = x := fun x => by
      rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
    have h₄ : B.mulVec (brk c x y) = brk c (B.mulVec x) (B.mulVec y) := by
      have h₅ := ha.2 (B.mulVec x) (B.mulVec y)
      rw [hB, hB] at h₅
      rw [← h₅, hB']
    rw [h₄, h₃, hB, hB]
  let Φ : (Fin (dim L D a) → K) →ₗ[K] (Fin n → K) →ₗ[K] Fin n → K :=
    { toFun := fun v => (toMat (T v)).mulVecLin ∘ₗ B.mulVecLin
      map_add' := fun v w => LinearMap.ext fun x => by
        have h₁ : toMat (T (v + w)) = toMat (T v) + toMat (T w) := by rw [map_add]; rfl
        change (toMat (T (v + w))).mulVec (B.mulVec x) = (toMat (T v)).mulVec (B.mulVec x) +
          (toMat (T w)).mulVec (B.mulVec x)
        rw [h₁, Matrix.add_mulVec]
      map_smul' := fun c v => LinearMap.ext fun x => by
        have h₁ : toMat (T (c • v)) = c • toMat (T v) := by rw [map_smul]; rfl
        change (toMat (T (c • v))).mulVec (B.mulVec x) = c • (toMat (T v)).mulVec (B.mulVec x)
        rw [h₁, Matrix.smul_mulVec] }
  let ad : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] Fin n → K :=
    LinearMap.mk₂ K (brk c) (brk_add_left c) (brk_smul_left c) (brk_add_right c) (brk_smul_right c)
  have hΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h₁ : ∀ x, (toMat (T v)).mulVec x = 0 := fun x => by
      have h₂ := LinearMap.congr_fun hv ((toMat a).mulVec x)
      have h₃ : (toMat (T v)).mulVec (B.mulVec ((toMat a).mulVec x)) = 0 := h₂
      rwa [Matrix.mulVec_mulVec x B, hBA, Matrix.one_mulVec] at h₃
    refine hinj ?_
    rw [map_zero]
    funext p
    have h₂ := congrFun (h₁ (Pi.single p.2 1)) p.1
    rw [Matrix.mulVec_single_one] at h₂
    exact h₂
  have hrange : LinearMap.range Φ ≤ LinearMap.range ad := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨z, hz⟩ := key v
    exact ⟨z, LinearMap.ext fun x => (hz x).symm⟩
  have h₁ := LinearMap.finrank_range_of_inj hΦ
  have h₂ := Submodule.finrank_mono hrange
  have h₃ := LinearMap.finrank_range_le ad
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h₁ h₃
  omega

end P0109.General
