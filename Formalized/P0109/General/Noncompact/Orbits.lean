module

public import Formalized.Common.SameFormulaField
public import Formalized.P0109.General.Noncompact.Eigen
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Lie.Hom
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.FieldTheory.IsRealClosed.Real
import Formalized.Common.RealClosedComplete
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Geometry.Lie.Adjoint.OperatorExponential
import TauCeti.Geometry.Lie.Exponential.Units.Basic

/-!
# Orbits of automorphism groups of Lie algebras over real closed fields

Let `𝔰` be a finite-dimensional Lie algebra over a real closed field `F`, let `h` and `X` be
elements with `[h, X] = X`, and suppose that `[y, X]`, for the elements `y` that commute with `h`,
runs through the whole eigenspace of `ad h` for the eigenvalue `1`. Then the orbit of `X` under the
automorphisms that fix `h` contains all elements of this eigenspace that are sufficiently close to
`X` (`exists_box_subset_orbit`). Over `ℝ` this follows from the inverse function theorem for the map
`y ↦ exp (ad y) X`. The statement can be expressed by a sentence in the language of rings, so it
holds for all real closed fields.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set
open scoped Matrix

namespace P0109.Noncompact

section Defs

variable {K : Type*} [Field K] {n : ℕ}

/-- The product on `Kⁿ` such that the multiplication by the `i`-th unit vector from the left has the
matrix `c i`. -/
def tmul (c : Fin n → Matrix (Fin n) (Fin n) K) (x y : Fin n → K) : Fin n → K :=
  fun k => ∑ i, x i * (c i *ᵥ y) k

/-- The product with the table `c` satisfies the Jacobi identity in the form of a Leibniz rule. -/
def IsLeibniz (c : Fin n → Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ x y z k, tmul c x (tmul c y z) k = tmul c (tmul c x y) z k + tmul c y (tmul c x z) k

/-- The invertible matrix `g` is an automorphism of the product with the table `c`. -/
def IsAut (c : Fin n → Matrix (Fin n) (Fin n) K) (g : (Matrix (Fin n) (Fin n) K)ˣ) : Prop :=
  ∀ v w, (g : Matrix (Fin n) (Fin n) K) *ᵥ tmul c v w =
    tmul c ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) ((g : Matrix (Fin n) (Fin n) K) *ᵥ w)

/-- There is an automorphism that fixes `h` and whose `m`-th power maps `X` to `z`. -/
def InOrbit (m : ℕ) (c : Fin n → Matrix (Fin n) (Fin n) K) (h X z : Fin n → K) : Prop :=
  ∃ g : (Matrix (Fin n) (Fin n) K)ˣ, IsAut c g ∧ (g : Matrix (Fin n) (Fin n) K) *ᵥ h = h ∧
    ((g ^ m : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *ᵥ X = z

/-- The statement on orbits, in coordinates, for all products on `Kⁿ`. -/
def OrbitStatement (K : Type*) [Field K] [LinearOrder K] (n m : ℕ) : Prop :=
  ∀ c : Fin n → Matrix (Fin n) (Fin n) K, IsLeibniz c → ∀ h X : Fin n → K, tmul c h X = X →
    (∀ z, tmul c h z = z → ∃ y, tmul c y h = 0 ∧ tmul c y X = z) →
      ∃ r, 0 < r ∧ ∀ z, tmul c h z = z → (∀ i, X i - r < z i ∧ z i < X i + r) → InOrbit m c h X z

end Defs

/-! ### The transfer -/

section Same

universe u₁ u₂

variable {K₁ : Type u₁} {K₂ : Type u₂} [Field K₁] [LinearOrder K₁] [IsStrictOrderedRing K₁]
  [IsRealClosed K₁] [Field K₂] [LinearOrder K₂] [IsStrictOrderedRing K₂] [IsRealClosed K₂]
  [Ring.CompatibleRing K₁] [Ring.CompatibleRing K₂] {n : ℕ}

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [IsRealClosed K₁] [LinearOrder K₂]
  [IsStrictOrderedRing K₂] [IsRealClosed K₂] in
theorem sameMap_tmul {X₁ X₂ : Type*} [PairSort Language.ring K₁ K₂ X₁ X₂]
    {c₁ : X₁ → Fin n → Matrix (Fin n) (Fin n) K₁}
    {c₂ : X₂ → Fin n → Matrix (Fin n) (Fin n) K₂} {v₁ w₁ : X₁ → Fin n → K₁}
    {v₂ w₂ : X₂ → Fin n → K₂} (hc : SameMap Language.ring K₁ K₂ c₁ c₂)
    (hv : SameMap Language.ring K₁ K₂ v₁ v₂) (hw : SameMap Language.ring K₁ K₂ w₁ w₂) :
    SameMap Language.ring K₁ K₂ (fun x => tmul (c₁ x) (v₁ x) (w₁ x))
      fun x => tmul (c₂ x) (v₂ x) (w₂ x) :=
  .pi fun k => .sum fun i => (hv.apply i).mul (((hc.apply i).mulVec hw).apply k)

section Maps

variable {X₁ X₂ : Type*} [PairSort Language.ring K₁ K₂ X₁ X₂]
  {c₁ : X₁ → Fin n → Matrix (Fin n) (Fin n) K₁} {c₂ : X₂ → Fin n → Matrix (Fin n) (Fin n) K₂}

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [IsRealClosed K₁] [LinearOrder K₂]
  [IsStrictOrderedRing K₂] [IsRealClosed K₂] in
theorem sameFormula_isLeibniz (hc : SameMap Language.ring K₁ K₂ c₁ c₂) :
    SameFormula Language.ring K₁ K₂ (fun x => IsLeibniz (c₁ x)) fun x => IsLeibniz (c₂ x) := by
  refine .forall (.forall (.forall (.forall_finite fun k => .eq ?_ (.add ?_ ?_))))
  · exact (sameMap_tmul (hc.comp SameMap.id.fst.fst.fst) SameMap.id.fst.fst.snd
      (sameMap_tmul (hc.comp SameMap.id.fst.fst.fst) SameMap.id.fst.snd SameMap.id.snd)).apply k
  · exact (sameMap_tmul (hc.comp SameMap.id.fst.fst.fst) (sameMap_tmul
      (hc.comp SameMap.id.fst.fst.fst) SameMap.id.fst.fst.snd SameMap.id.fst.snd)
        SameMap.id.snd).apply k
  · exact (sameMap_tmul (hc.comp SameMap.id.fst.fst.fst) SameMap.id.fst.snd (sameMap_tmul
      (hc.comp SameMap.id.fst.fst.fst) SameMap.id.fst.fst.snd SameMap.id.snd)).apply k

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [IsRealClosed K₁] [LinearOrder K₂]
  [IsStrictOrderedRing K₂] [IsRealClosed K₂] in
theorem sameFormula_isAut {g₁ : X₁ → (Matrix (Fin n) (Fin n) K₁)ˣ}
    {g₂ : X₂ → (Matrix (Fin n) (Fin n) K₂)ˣ} (hc : SameMap Language.ring K₁ K₂ c₁ c₂)
    (hg : SameMap Language.ring K₁ K₂ g₁ g₂) :
    SameFormula Language.ring K₁ K₂ (fun x => IsAut (c₁ x) (g₁ x))
      fun x => IsAut (c₂ x) (g₂ x) := by
  refine .forall (.forall (.eq (.mulVec (hg.comp SameMap.id.fst.fst).units_val ?_)
    (sameMap_tmul (hc.comp SameMap.id.fst.fst) (.mulVec (hg.comp SameMap.id.fst.fst).units_val ?_)
      (.mulVec (hg.comp SameMap.id.fst.fst).units_val ?_))))
  · exact sameMap_tmul (hc.comp SameMap.id.fst.fst) SameMap.id.fst.snd SameMap.id.snd
  · exact SameMap.id.fst.snd
  · exact SameMap.id.snd

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [IsRealClosed K₁] [LinearOrder K₂]
  [IsStrictOrderedRing K₂] [IsRealClosed K₂] in
theorem sameFormula_inOrbit (m : ℕ) {v₁ w₁ z₁ : X₁ → Fin n → K₁} {v₂ w₂ z₂ : X₂ → Fin n → K₂}
    (hc : SameMap Language.ring K₁ K₂ c₁ c₂) (hv : SameMap Language.ring K₁ K₂ v₁ v₂)
    (hw : SameMap Language.ring K₁ K₂ w₁ w₂) (hz : SameMap Language.ring K₁ K₂ z₁ z₂) :
    SameFormula Language.ring K₁ K₂ (fun x => InOrbit m (c₁ x) (v₁ x) (w₁ x) (z₁ x))
      fun x => InOrbit m (c₂ x) (v₂ x) (w₂ x) (z₂ x) := by
  refine .exists (.and (sameFormula_isAut (hc.comp SameMap.id.fst) SameMap.id.snd) (.and ?_ ?_))
  · exact .eq (.mulVec SameMap.id.snd.units_val (hv.comp SameMap.id.fst)) (hv.comp SameMap.id.fst)
  · exact .eq (.mulVec (SameMap.id.snd.group_pow m).units_val (hw.comp SameMap.id.fst))
      (hz.comp SameMap.id.fst)

end Maps

theorem sameFormula_orbitStatement (m : ℕ) : SameFormula Language.ring K₁ K₂
    (fun _ : Unit => OrbitStatement K₁ n m) fun _ : Unit => OrbitStatement K₂ n m := by
  refine .forall (.imp (sameFormula_isLeibniz SameMap.id.snd) (.forall (.forall (.imp ?_
    (.imp ?_ ?_)))))
  · exact .eq (sameMap_tmul SameMap.id.fst.fst.snd SameMap.id.fst.snd SameMap.id.snd)
      SameMap.id.snd
  · refine .forall (.imp ?_ (.exists (.and ?_ ?_)))
    · exact .eq (sameMap_tmul SameMap.id.fst.fst.fst.snd SameMap.id.fst.fst.snd SameMap.id.snd)
        SameMap.id.snd
    · exact .eq (sameMap_tmul SameMap.id.fst.fst.fst.fst.snd SameMap.id.snd
        SameMap.id.fst.fst.fst.snd) (.pi fun _ => .zero)
    · exact .eq (sameMap_tmul SameMap.id.fst.fst.fst.fst.snd SameMap.id.snd
        SameMap.id.fst.fst.snd) SameMap.id.fst.snd
  · refine .exists (.and (.lt .zero SameMap.id.snd) (.forall (.imp ?_ (.imp ?_ ?_))))
    · exact .eq (sameMap_tmul SameMap.id.fst.fst.fst.fst.snd SameMap.id.fst.fst.fst.snd
        SameMap.id.snd) SameMap.id.snd
    · refine .forall_finite fun i => .and ?_ ?_
      · exact .lt ((SameMap.id.fst.fst.snd.apply i).sub SameMap.id.fst.snd) (SameMap.id.snd.apply i)
      · exact .lt (SameMap.id.snd.apply i) ((SameMap.id.fst.fst.snd.apply i).add SameMap.id.fst.snd)
    · exact sameFormula_inOrbit m SameMap.id.fst.fst.fst.fst.snd SameMap.id.fst.fst.fst.snd
        SameMap.id.fst.fst.snd SameMap.id.snd

end Same

/-! ### The real numbers -/

section Real

open NormedSpace TauCeti Filter Topology

attribute [local instance] TauCeti.normedAlgebraRatOfReal

variable {n : ℕ}

/-- The product with the table `c`, as a continuous bilinear map. -/
private theorem exists_tmulL (c : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    ∃ β : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ, ∀ x y, β x y = tmul c x y := by
  let β₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ := LinearMap.mk₂ ℝ (tmul c)
    (fun x x' y => funext fun k => by
      simp only [tmul, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun t x y => funext fun k => by
      simp only [tmul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun x y y' => funext fun k => by
      simp only [tmul, Matrix.mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun t x y => funext fun k => by
      simp only [tmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
  exact ⟨LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : Module.End ℝ (Fin n → ℝ) ≃ₗ[ℝ] _).toLinearMap ∘ₗ β₀),
    fun _ _ => rfl⟩

/-- The statement on orbits holds for the real numbers. -/
private theorem orbitStatement_real {m : ℕ} (hm : 0 < m) : OrbitStatement ℝ n m := by
  intro c hc h X hX hsurj
  obtain ⟨β, hβ⟩ := exists_tmulL c
  have hleib : ∀ x y, β (β x y) = β x * β y - β y * β x := fun x y => by
    ext1 z
    have h₁ : β x (β y z) = β (β x y) z + β y (β x z) := by
      simp only [hβ]
      exact funext fun k => hc x y z k
    change β (β x y) z = β x (β y z) - β y (β x z)
    rw [h₁, add_sub_cancel_right]
  -- The exponentials of the derivations `β y` are automorphisms.
  have haut : ∀ y v w, exp (β y) (β v w) = β (exp (β y) v) (exp (β y) w) := fun y v w => by
    have h₁ := Lie.apply_exp_apply_eq_exp_mul_mul_exp_neg β (A := β y) (x := β y)
      (fun v => hleib y v) v
    rw [h₁, mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp (exp (-β y)),
      ← exp_add_of_commute (Commute.refl (β y)).neg_left, neg_add_cancel, exp_zero,
      one_apply_eq_self]
  -- The subspaces of all `y` with `y h = 0` and of all `z` with `h z = z`.
  let V₀ : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (β.flip h : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)
  have hV₀ : ∀ y, y ∈ V₀ ↔ β y h = 0 := fun y => Iff.rfl
  let W : Submodule ℝ (Fin n → ℝ) :=
    LinearMap.ker ((β h - 1 : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)
  have hW : ∀ z, z ∈ W ↔ β h z = z := fun z => sub_eq_zero
  have hXW : X ∈ W := (hW X).2 (by rw [hβ, hX])
  have hfix : ∀ y ∈ V₀, exp (β y) h = h := fun y hy =>
    ContinuousLinearMap.exp_apply_of_apply_eq_zero ((hV₀ y).1 hy)
  have hmem : ∀ y ∈ V₀, exp (β y) X ∈ W := fun y hy => by
    rw [hW]
    nth_rewrite 1 [← hfix y hy]
    rw [← haut, (hW X).1 hXW]
  -- The map `y ↦ exp (β y) X` from `V₀` to `W` is open at `0`.
  obtain ⟨π₀, hπ₀⟩ := W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)
  let π : (Fin n → ℝ) →L[ℝ] W := LinearMap.toContinuousLinearMap π₀
  have hπ : ∀ z (hz : z ∈ W), π z = ⟨z, hz⟩ := fun z hz => LinearMap.congr_fun hπ₀ ⟨z, hz⟩
  let Ψ : V₀ → W := fun y => π (exp (β y) X)
  let Ψ' : V₀ →L[ℝ] W := π ∘L (ContinuousLinearMap.apply ℝ (Fin n → ℝ) X) ∘L β ∘L V₀.subtypeL
  have hΨ' : HasStrictFDerivAt Ψ Ψ' 0 := by
    have h₁ : HasStrictFDerivAt (fun y : V₀ => β y) (β ∘L V₀.subtypeL) 0 :=
      (β ∘L V₀.subtypeL).hasStrictFDerivAt
    have h₂ : HasStrictFDerivAt (exp : ((Fin n → ℝ) →L[ℝ] Fin n → ℝ) → _)
        (1 : ((Fin n → ℝ) →L[ℝ] Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] Fin n → ℝ)
          (β ((0 : V₀) : Fin n → ℝ)) := by
      rw [ZeroMemClass.coe_zero, map_zero]
      exact hasStrictFDerivAt_exp_zero
    exact (π ∘L (ContinuousLinearMap.apply ℝ (Fin n → ℝ) X)).hasStrictFDerivAt.comp _
      (h₂.comp (0 : V₀) h₁)
  have hsurj' : Ψ'.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨z, hz⟩
    obtain ⟨y, hy, hy'⟩ := hsurj z (by rw [← hβ]; exact (hW z).1 hz)
    refine ⟨⟨y, (hV₀ y).2 (by rw [hβ, hy])⟩, ?_⟩
    change π (β y X) = _
    rw [hβ, hy', hπ z hz]
  have hΨ₀ : Ψ 0 = ⟨X, hXW⟩ := by
    change π (exp (β ((0 : V₀) : Fin n → ℝ)) X) = _
    rw [ZeroMemClass.coe_zero, map_zero, exp_zero, one_apply_eq_self, hπ X hXW]
  have hnhds : range Ψ ∈ 𝓝 (⟨X, hXW⟩ : W) := by
    rw [← hΨ₀, ← hΨ'.map_nhds_eq_of_surj hsurj']
    exact image_univ ▸ image_mem_map univ_mem
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨r, hr, fun z hz hzr => ?_⟩
  have hzW : z ∈ W := (hW z).2 (by rw [hβ, hz])
  obtain ⟨⟨y, hy⟩, hyz⟩ : (⟨z, hzW⟩ : W) ∈ range Ψ := by
    refine hr' (Metric.mem_ball.2 ?_)
    rw [Subtype.dist_eq, dist_eq_norm, pi_norm_lt_iff hr]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [(hzr i).1, (hzr i).2]
  have hyz' : exp (β y) X = z := by
    have h₁ : π (exp (β y) X) = ⟨z, hzW⟩ := hyz
    rw [hπ _ (hmem y hy)] at h₁
    exact congrArg Subtype.val h₁
  -- The automorphism is an `m`-th root of `exp (β y)`.
  let ρ : ((Fin n → ℝ) →L[ℝ] Fin n → ℝ) →* Matrix (Fin n) (Fin n) ℝ :=
    (LinearMap.toMatrixAlgEquiv' :
      ((Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) ≃ₐ[ℝ] _).toMulEquiv.toMonoidHom.comp
        ContinuousLinearMap.toLinearMapRingHom.toMonoidHom
  have hρ : ∀ A v, ρ A *ᵥ v = A v := fun A v => LinearMap.toMatrix'_mulVec _ v
  let y' := (m : ℝ)⁻¹ • y
  have hy' : y' ∈ V₀ := V₀.smul_mem _ hy
  have hm' : expUnit (β y') ^ m = expUnit (β y) := by
    rw [← expUnit_natCast_smul, ← map_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 hm.ne')]
  refine ⟨Units.map ρ (expUnit (β y')), fun v w => ?_, ?_, ?_⟩
  · simp only [Units.coe_map, hρ, expUnit_coe]
    rw [← hβ, ← hβ, haut]
  · simp only [Units.coe_map, hρ, expUnit_coe]
    exact hfix y' hy'
  · rw [← map_pow, hm']
    simp only [Units.coe_map, hρ, expUnit_coe]
    exact hyz'

end Real

/-! ### Real closed fields -/

section Field

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

/-- The statement on orbits holds for all real closed fields. -/
theorem orbitStatement (n : ℕ) {m : ℕ} (hm : 0 < m) : OrbitStatement F n m := by
  let := Ring.compatibleRingOfRing F
  let := Ring.compatibleRingOfRing ℝ
  exact ((sameFormula_orbitStatement (K₁ := F) (K₂ := ℝ) m).iff_of_elementarilyEquivalent
    (elementarilyEquivalent_ring_of_isRealClosed F ℝ)).2 (orbitStatement_real hm)

variable {𝔰 : Type*} [LieRing 𝔰] [LieAlgebra F 𝔰] {n : ℕ} (b : Module.Basis (Fin n) F 𝔰)

/-- The table of the Lie bracket for a basis. -/
noncomputable def table (i : Fin n) : Matrix (Fin n) (Fin n) F :=
  LinearMap.toMatrix b b (LieAlgebra.ad F 𝔰 (b i))

omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
/-- The bracket of `𝔰` in coordinates. -/
theorem tmul_table (x y : 𝔰) :
    tmul (table b) (b.equivFun x) (b.equivFun y) = b.equivFun ⁅x, y⁆ := by
  ext k
  have h : ∀ i, (table b i *ᵥ b.equivFun y) k = b.equivFun ⁅b i, y⁆ k := fun i =>
    congrFun (LinearMap.toMatrix_mulVec_repr b b (LieAlgebra.ad F 𝔰 (b i)) y) k
  simp only [tmul, h]
  nth_rewrite 2 [← b.sum_equivFun x]
  rw [sum_lie, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_lie, map_smul, Pi.smul_apply, smul_eq_mul]

/-- **Openness of orbits.** Let `[h, X] = X`, and suppose that every element `z` with `[h, z] = z`
is of the form `[y, X]` with an element `y` that commutes with `h`. Then every such `z` near `X` is
the image of `X` under the `m`-th power of an automorphism that fixes `h`. -/
theorem exists_box_subset_orbit {m : ℕ} (hm : 0 < m) {h X : 𝔰} (hX : ⁅h, X⁆ = X)
    (hsurj : ∀ z, ⁅h, z⁆ = z → ∃ y : 𝔰, ⁅h, y⁆ = 0 ∧ ⁅y, X⁆ = z) :
    ∃ r : F, 0 < r ∧ ∀ z, ⁅h, z⁆ = z →
      (∀ i, b.equivFun X i - r < b.equivFun z i ∧ b.equivFun z i < b.equivFun X i + r) →
        ∃ g : 𝔰 ≃ₗ⁅F⁆ 𝔰, g h = h ∧ (g ^ m) X = z := by
  have he : ∀ v, b.equivFun (b.equivFun.symm v) = v := b.equivFun.apply_symm_apply
  have hleib : IsLeibniz (table b) := by
    intro x y z k
    rw [← he x, ← he y, ← he z]
    simp only [tmul_table]
    rw [leibniz_lie, map_add, Pi.add_apply]
  have hsurj' : ∀ z, tmul (table b) (b.equivFun h) z = z →
      ∃ y, tmul (table b) y (b.equivFun h) = 0 ∧ tmul (table b) y (b.equivFun X) = z := by
    intro z hz
    rw [← he z, tmul_table] at hz
    obtain ⟨y, hy, hy'⟩ := hsurj _ (b.equivFun.injective hz)
    refine ⟨b.equivFun y, ?_, ?_⟩
    · rw [tmul_table, ← lie_skew, hy, neg_zero, map_zero]
    · rw [tmul_table, hy', he]
  obtain ⟨r, hr, h₁⟩ := orbitStatement n hm (table b) hleib (b.equivFun h) (b.equivFun X)
    (by rw [tmul_table, hX]) hsurj'
  refine ⟨r, hr, fun z hz hzr => ?_⟩
  obtain ⟨g, hg, hgh, hgX⟩ := h₁ (b.equivFun z) (by rw [tmul_table, hz]) hzr
  let G : 𝔰 ≃ₗ⁅F⁆ 𝔰 :=
    { toFun := fun x => b.equivFun.symm ((g : Matrix (Fin n) (Fin n) F) *ᵥ b.equivFun x)
      invFun := fun x => b.equivFun.symm
        (((g⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F) *ᵥ b.equivFun x)
      map_add' := fun x y => by rw [map_add, Matrix.mulVec_add, map_add]
      map_smul' := fun t x => by rw [map_smul, Matrix.mulVec_smul, map_smul, RingHom.id_apply]
      map_lie' := fun {x y} => by
        refine b.equivFun.injective ?_
        change b.equivFun (b.equivFun.symm _) = b.equivFun ⁅b.equivFun.symm _, b.equivFun.symm _⁆
        rw [he, ← tmul_table, ← tmul_table, he, he, hg]
      left_inv := fun x => by
        simp only [he, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec,
          LinearEquiv.symm_apply_apply]
      right_inv := fun x => by
        simp only [he, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec,
          LinearEquiv.symm_apply_apply] }
  have hG : ∀ x, b.equivFun (G x) = (g : Matrix (Fin n) (Fin n) F) *ᵥ b.equivFun x :=
    fun x => he _
  have hG' : ∀ (k : ℕ) x, b.equivFun ((G ^ k) x) =
      ((g ^ k : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F) *ᵥ b.equivFun x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, hG, ih, pow_succ', Units.val_mul, Matrix.mulVec_mulVec]
  exact ⟨G, b.equivFun.injective (by rw [hG, hgh]), b.equivFun.injective (by rw [hG', hgX])⟩

end Field

end P0109.Noncompact
