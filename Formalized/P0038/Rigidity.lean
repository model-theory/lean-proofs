module

public import Formalized.P0038.Rigid.Closed

/-!
# Locally indicable groups are `L²`-subgroup rigid

Let `G` be a locally indicable group and `D` a Hughes-free division ring of `ℚ[G]`. For a subgroup
`H` of `G` let `I_H` be the augmentation ideal of `ℚ[H]`, and let `H'` be the closure of `H`, that
is, the set of all `g` in `G` at which every derivation vanishes that vanishes on `H`. We show that
the torsion of the `ℚ[G]`-module `I_G / ℚ[G] I_H` with respect to `D` is `ℚ[G] I_{H'} / ℚ[G] I_H`
(`P0038.isTorsion_iff_mem_augIdeal`). Here the torsion of a module `N` is the kernel of the map from
`N` to `D ⊗ N`, with the tensor product over `ℚ[G]`. So every locally indicable group is
`L²`-subgroup rigid in the sense of Jaikin-Zapirain, and the condition holds for all subgroups `H`.

*Proof.* If `h` is in the closure of `H`, then the class of `h - 1` is a torsion element, because
`g ↦ 1 ⊗ (g - 1)` is a derivation that vanishes on `H`. Conversely, let `m = ∑ m_g g` be an element
of `I_G` whose class is a torsion element. The division ring `D` acts on the space `ℚ⟦G⟧` of the
formal series for a suitable order of `G` (`P0038.exists_action`). So every derivation
`w : G → ℚ⟦G⟧` that vanishes on `H` gives a homomorphism from `I_G / ℚ[G] I_H` to a vector space
over `D`, and we have `∑ m_g w(g) = 0`. There are so many derivations `w` that the sum of the
coefficients of `m` over every coset of `H'` is `0` (`P0038.sum_coset_eq_zero`).
-/

@[expose] public section

universe u

open HahnSeries

namespace P0038

variable {G : Type u} [Group G] {D : Type u} [DivisionRing D] {γ : MonoidAlgebra ℚ G →+* D}

/-- The elements of `ℚ[G] I_{H'}`, where `H'` is the closure of `H`, are torsion elements modulo
`ℚ[G] I_H`. -/
theorem isTorsion_of_mem_augIdeal (hγ : IsHughesFree γ) (H : Subgroup G)
    (m : augIdeal (⊤ : Subgroup G))
    (hm : (m : MonoidAlgebra ℚ G) ∈ augIdeal (hughesClosureSubgroup (H : Set G))) :
    IsTorsion γ (((augIdeal H).submoduleOf (augIdeal ⊤)).mkQ m) := by
  obtain ⟨W, _, _, τ, hτ⟩ := exists_torsionMap γ
    (augIdeal (⊤ : Subgroup G) ⧸ (augIdeal H).submoduleOf (augIdeal ⊤))
  rw [hτ]
  let p : augIdeal (⊤ : Subgroup G) →ₗ[MonoidAlgebra ℚ G]
    augIdeal (⊤ : Subgroup G) ⧸ (augIdeal H).submoduleOf (augIdeal ⊤) :=
      ((augIdeal H).submoduleOf (augIdeal ⊤)).mkQ
  let q : G → W := fun g => τ (p ⟨_, of_sub_one_mem_augIdeal (Subgroup.mem_top g)⟩)
  have hq : IsDerivation γ q := fun g h => by
    have h₁ : (⟨_, of_sub_one_mem_augIdeal (Subgroup.mem_top (g * h))⟩ :
        augIdeal (⊤ : Subgroup G)) = ⟨_, of_sub_one_mem_augIdeal (Subgroup.mem_top g)⟩ +
          MonoidAlgebra.of ℚ G g • ⟨_, of_sub_one_mem_augIdeal (Subgroup.mem_top h)⟩ :=
      Subtype.ext (by
      change MonoidAlgebra.of ℚ G (g * h) - 1 = (MonoidAlgebra.of ℚ G g - 1) +
        MonoidAlgebra.of ℚ G g * (MonoidAlgebra.of ℚ G h - 1)
      rw [map_mul]
      noncomm_ring)
    change τ (p _) = _
    rw [h₁, map_add, map_smul, map_add, map_smulₛₗ]
    rfl
  have hqH : ∀ h ∈ (H : Set G), q h = 0 := fun h hh => by
    have h₁ : p ⟨_, of_sub_one_mem_augIdeal (Subgroup.mem_top h)⟩ = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (of_sub_one_mem_augIdeal hh)
    change τ (p _) = 0
    rw [h₁, map_zero]
  have hle : augIdeal (hughesClosureSubgroup (H : Set G)) ≤ augIdeal ⊤ := augIdeal_mono le_top
  have h₂ : ∀ r (hr : r ∈ augIdeal (hughesClosureSubgroup (H : Set G))),
      τ (p ⟨r, hle hr⟩) = 0 := fun r hr => by
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨x, hx, rfl⟩ := hr
      exact hx D γ hγ W q hq hqH
    | zero => exact (congrArg τ (map_zero p)).trans (map_zero τ)
    | add x y hx hy hx' hy' =>
      have h₃ : (⟨x + y, hle (add_mem hx hy)⟩ : augIdeal (⊤ : Subgroup G)) =
          ⟨x, hle hx⟩ + ⟨y, hle hy⟩ := rfl
      rw [h₃, map_add, map_add, hx', hy', add_zero]
    | smul a x hx hx' =>
      have h₃ : (⟨a • x, hle (Submodule.smul_mem _ a hx)⟩ : augIdeal (⊤ : Subgroup G)) =
          a • ⟨x, hle hx⟩ := rfl
      rw [h₃, map_smul, map_smulₛₗ, hx', smul_zero]
  exact h₂ m hm

/-- If `m` is a torsion element modulo `ℚ[G] I_H`, then `∑ m_g w(g) = 0` for every derivation `w`
with values in the formal series that vanishes on `H`. -/
theorem sum_smul_eq_zero_of_isTorsion [LinearOrder G] [MulLeftMono G] (hγ : IsHughesFree γ)
    {ρ : D →+* Module.End ℚ ℚ⟦G⟧} (hρ : ∀ g, ρ (groupHom γ g) = translate g) {H : Subgroup G}
    {m : augIdeal (⊤ : Subgroup G)}
    (hm : IsTorsion γ (((augIdeal H).submoduleOf (augIdeal ⊤)).mkQ m)) {w : G → ℚ⟦G⟧}
    (hw : ∀ g h, w (g * h) = w g + translate g (w h)) (hwH : ∀ h ∈ H, w h = 0) :
    ∑ g ∈ (m : MonoidAlgebra ℚ G).coeff.support, (m : MonoidAlgebra ℚ G).coeff g • w g = 0 := by
  have := hγ.isHughesEmb.charZero
  let _ : Module D ℚ⟦G⟧ := Module.compHom ℚ⟦G⟧ ρ
  have hsmul : ∀ (d : D) (s : ℚ⟦G⟧), d • s = ρ d s := fun _ _ => rfl
  have hw' : IsDerivation γ w := fun g h => by rw [hw, hsmul, hρ]
  obtain ⟨f, hf⟩ := exists_linearMap_of_derivation hw' hwH
  have h₁ := hm.map_eq_zero f
  rw [hf, sumMap_apply] at h₁
  refine (Finset.sum_congr rfl fun g _ => ?_).trans h₁
  have h₂ : ρ (((m : MonoidAlgebra ℚ G).coeff g : ℚ) : D) =
      algebraMap ℚ (Module.End ℚ ℚ⟦G⟧) ((m : MonoidAlgebra ℚ G).coeff g) :=
    RingHom.congr_fun (RingHom.ext_rat (ρ.comp (Rat.castHom D)) (algebraMap ℚ _)) _
  rw [hsmul, h₂]
  rfl

/-- **Locally indicable groups are `L²`-subgroup rigid.** Let `G` be a locally indicable group, `D`
a Hughes-free division ring of `ℚ[G]` and `H` a subgroup of `G`. Let `H'` be the closure of `H`. An
element of `I_G / ℚ[G] I_H` is a torsion element with respect to `D` if and only if it is in
`ℚ[G] I_{H'} / ℚ[G] I_H`. -/
theorem isTorsion_iff_mem_augIdeal (hG : LocallyIndicable G) (hγ : IsHughesFree γ)
    (H : Subgroup G) : ∃ H' : Subgroup G, (H' : Set G) = hughesClosure (H : Set G) ∧
      ∀ m : augIdeal (⊤ : Subgroup G),
        IsTorsion γ (((augIdeal H).submoduleOf (augIdeal ⊤)).mkQ m) ↔
          (m : MonoidAlgebra ℚ G) ∈ augIdeal H' := by
  classical
  refine ⟨hughesClosureSubgroup (H : Set G), rfl, fun m =>
    ⟨fun hm => ?_, isTorsion_of_mem_augIdeal hγ H m⟩⟩
  obtain ⟨_, _, hact⟩ := exists_action hG
  obtain ⟨ρ, hρ⟩ := hact hγ
  refine mem_augIdeal_of_cosets fun g₀ hg₀ => ?_
  refine sum_coset_eq_zero hρ (H := hughesClosureSubgroup (H : Set G)) (fun g _ g' _ hgg => ?_) ?_
    (fun w hw hwH => sum_smul_eq_zero_of_isTorsion hγ hρ hm hw fun h hh =>
      hwH h (subset_hughesClosure _ hh)) hg₀
  · -- derivations that separate the cosets
    have h₁ : ¬ g⁻¹ * g' ∈ hughesClosure (H : Set G) := hgg
    rw [mem_hughesClosure_iff_of_isHughesFree hG hγ] at h₁
    push Not at h₁
    obtain ⟨δ, hδ, hδH, hne⟩ := h₁
    have h₂ : δ g' = δ g + groupHom γ g * δ (g⁻¹ * g') := by
      rw [← smul_eq_mul, ← hδ, mul_inv_cancel_left]
    have h₃ : δ g - δ g' ≠ 0 := by
      rw [h₂, sub_add_cancel_left, neg_ne_zero]
      exact mul_ne_zero (groupHom_ne_zero γ g) hne
    refine ⟨fun x => δ x * (δ g - δ g')⁻¹, fun x y => ?_, fun h hh => ?_, ?_⟩
    · change δ (x * y) * _ = δ x * _ + groupHom γ x * (δ y * _)
      rw [hδ, add_mul, smul_eq_mul, mul_assoc]
    · change δ h * _ = 0
      rw [hh D γ hγ D δ hδ hδH, zero_mul]
    · change δ g * _ - δ g' * _ = 1
      rw [← sub_mul, mul_inv_cancel₀ h₃]
  · have h₁ := augHom_of_mem_augIdeal m.2
    rw [← MonoidAlgebra.sum_coeff_single (m : MonoidAlgebra ℚ G), Finsupp.sum, map_sum] at h₁
    simpa only [augHom_single] using h₁

/-- Let `H` be a closed subgroup of a locally indicable group `G`. Then the `ℚ[G]`-module
`I_G / ℚ[G] I_H` is torsion-free: it embeds into a vector space over `D`. -/
theorem eq_zero_of_isTorsion (hG : LocallyIndicable G) (hγ : IsHughesFree γ) {H : Subgroup G}
    (hH : hughesClosure (H : Set G) = H)
    {n : augIdeal (⊤ : Subgroup G) ⧸ (augIdeal H).submoduleOf (augIdeal ⊤)}
    (hn : IsTorsion γ n) : n = 0 := by
  obtain ⟨H', hH', h⟩ := isTorsion_iff_mem_augIdeal hG hγ H
  obtain rfl : H' = H := SetLike.coe_injective (hH'.trans hH)
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ n
  exact (Submodule.Quotient.mk_eq_zero _).2 ((h m).1 hn)

end P0038
