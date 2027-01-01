module

public import Formalized.P0109.General.Compact.Mild
public import Formalized.P0109.General.Criterion
import Mathlib.GroupTheory.QuotientGroup.Finite

/-!
# Subgroups of finite index of groups with a compact semisimple quotient

Let `φ : Q → Aut 𝔰` be a definable homomorphism whose image has finite index, where `𝔰` is a Lie
algebra with negative definite Killing form over a definable real closed field. We show:

* the kernel of `φ` is a proper subgroup of `Q` (`ker_ne_top`);
* if all abstract subgroups of finite index of finite extensions of the kernel are definable, then
  the same holds for `Q` (`finiteIndexDefinable_of_killBall`);
* in this case, if `Q` is definably connected, a subgroup of `Q` that contains the preimage of a
  ball of rational radius is equal to `Q` (`eq_top_of_killBall`);
* if moreover the kernel of `φ` is central, then the preimage of the kernel in a central extension
  of `Q` by a finite group is central (`mem_center_of_map_eq_one`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language P0109.Twist

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {F : Type w} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {𝔰 : Type w} [LieRing 𝔰] [LieAlgebra F 𝔰] [Module.Finite F 𝔰]
  {Q : Type w} [Group Q] {D : L.InterpGroup M Q} {φ : Q →* (𝔰 ≃ₗ⁅F⁆ 𝔰)}
  (hneg : ∀ x : 𝔰, x ≠ 0 → killingForm F 𝔰 x x < 0) (hfin : φ.range.FiniteIndex)

include hneg hfin in
/-- The homomorphism is not trivial. -/
theorem ker_ne_top [Nontrivial 𝔰] : φ.ker ≠ ⊤ := fun h => by
  obtain ⟨e, he₀, he⟩ := exists_pow_mem_of_finiteIndex φ.range hfin
  obtain ⟨r, hr, hroot⟩ := exists_killBall_root hneg
  obtain ⟨g, hg, hg1⟩ := exists_mem_killBall_ne_one hneg hr
  obtain ⟨a, rfl, -⟩ := hroot g hg e he₀
  obtain ⟨x, hx⟩ := he a
  exact hg1 (hx.symm.trans (MonoidHom.mem_ker.1 (h ▸ Subgroup.mem_top x)))

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] in
include hneg hfin in
/-- **Subgroups of finite index.** If all subgroups of finite index of finite extensions of the
kernel of `φ` are definable, then the same holds for `Q`. -/
theorem finiteIndexDefinable_of_killBall {hN : D.IsDefinable (φ.ker : Set Q)}
    (hU : FiniteIndexDefinable (D.subgroup φ.ker hN)) : FiniteIndexDefinable D := by
  obtain ⟨e, he₀, he⟩ := exists_pow_mem_of_finiteIndex φ.range hfin
  obtain ⟨r, hr, hroot⟩ := exists_killBall_root hneg
  refine finiteIndexDefinable_of_pow hU fun m hm => ?_
  obtain ⟨T, hT, hTφ, hcov⟩ := exists_finite_cover hneg hr (φ.range : Set (𝔰 ≃ₗ⁅F⁆ 𝔰))
  choose! s hs using fun t (ht : t ∈ T) => (hTφ ht : t ∈ φ.range)
  refine ⟨1, s '' T, hT.image s, fun g => ?_⟩
  obtain ⟨t, ht, htg⟩ := hcov (φ g) ⟨g, rfl⟩
  obtain ⟨a, ha, -⟩ := hroot _ htg (e * m) (Nat.mul_pos he₀ hm)
  obtain ⟨y, hy⟩ := he a
  refine ⟨s t, mem_image_of_mem s ht, fun _ => y, (s t * y ^ m)⁻¹ * g, MonoidHom.mem_ker.2 ?_, ?_⟩
  · rw [map_mul, map_inv, map_mul, map_pow, hs t ht, hy, ← pow_mul, ha, mul_inv_cancel_left,
      inv_mul_cancel]
  · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      mul_inv_cancel_left]

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] in
include hneg in
/-- A subgroup of a definably connected group that contains the preimage of a ball of rational
radius is the whole group. -/
theorem eq_top_of_killBall (hc : IsDefinablyConnected D) (hU : FiniteIndexDefinable D) {r : ℚ}
    (hr : 0 < r) {W : Subgroup Q} (hW : ∀ g, φ g ∈ killBall F 𝔰 (r : F) → g ∈ W) : W = ⊤ := by
  obtain ⟨ι, _, κ, hκ⟩ := exists_killBall_cells hneg hr
  have h₁ : Finite (Q ⧸ W) := by
    refine Finite.of_injective (β := ι) (fun q => κ (φ q.out)) fun q q' h => ?_
    rw [← q.out_eq', ← q'.out_eq']
    refine QuotientGroup.eq.2 (hW _ ?_)
    rw [map_mul, map_inv]
    exact hκ _ _ h
  have h₂ : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine hc W (hU Q D (MonoidHom.id Q) Function.surjective_id isDefinableHom_id ?_ W h₂) h₂
  rw [MonoidHom.ker_id]
  infer_instance

variable {Γ E : Type w} [CommGroup Γ] [Finite Γ] [Group E] {S : GroupExtension Γ E Q}
  (hS : S.inl.range ≤ Subgroup.center E)

include hS in
omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] in
/-- Let `Q` be definably connected, such that all subgroups of finite index are definable. Then the
elements of a central extension of `Q` by a finite group that lie over the centre of `Q` are
central. -/
theorem mem_center_of_rightHom_mem_center (hc : IsDefinablyConnected D)
    (hU : FiniteIndexDefinable D) {a : E} (ha : S.rightHom a ∈ Subgroup.center Q) :
    a ∈ Subgroup.center E := by
  -- The commutator with `a` is a homomorphism to `Γ`, and it depends only on the image in `Q`.
  have : Finite S.inl.range := Finite.of_surjective _ S.inl.rangeRestrict_surjective
  have hcent : ∀ x ∈ S.inl.range, ∀ f, f * x = x * f := fun x hx =>
    Subgroup.mem_center_iff.1 (hS hx)
  have hmem : ∀ f, a * f * a⁻¹ * f⁻¹ ∈ S.inl.range := fun f => by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
      ← Subgroup.mem_center_iff.1 ha, mul_inv_cancel_right, mul_inv_cancel]
  let θ : E →* S.inl.range :=
    { toFun := fun f => ⟨a * f * a⁻¹ * f⁻¹, hmem f⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun f g => Subtype.ext (by
        change a * (f * g) * a⁻¹ * (f * g)⁻¹ = a * f * a⁻¹ * f⁻¹ * (a * g * a⁻¹ * g⁻¹)
        rw [mul_assoc (a * f * a⁻¹), hcent _ (hmem g) f⁻¹]
        group) }
  have hker : S.rightHom.ker ≤ θ.ker := fun f hf => by
    rw [← S.range_inl_eq_ker_rightHom] at hf
    refine MonoidHom.mem_ker.2 (Subtype.ext ?_)
    change a * f * a⁻¹ * f⁻¹ = 1
    rw [hcent f hf, mul_inv_cancel_right, mul_inv_cancel]
  let θ' : Q →* S.inl.range := S.rightHom.liftOfSurjective S.rightHom_surjective ⟨θ, hker⟩
  have hθ' : ∀ f, θ' (S.rightHom f) = θ f :=
    S.rightHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv _) ⟨θ, hker⟩
  refine Subgroup.mem_center_iff.2 fun f => ?_
  have h₁ : θ f = 1 := by
    rw [← hθ', hU.eq_one hc θ']
    rfl
  have h₂ : a * f * a⁻¹ * f⁻¹ = 1 := congrArg Subtype.val h₁
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h₂
  exact h₂.symm

end P0109.General
