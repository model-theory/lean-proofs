module

public import Formalized.P0038.Rigid.Action
public import Formalized.P0038.Rigid.Torsion

/-!
# The augmentation modules of closed subgroups

Let `G` be a left-ordered group such that the action of `G` on the space `ℚ⟦G⟧` of the formal series
extends to an action of the Hughes-free division ring `D`. Let `H` be a closed subgroup of `G`. The
theorem `P0038.sum_coset_eq_zero` contains the proof that the augmentation module of the `G`-set
`G / H` is torsion-free.

*Proof.* Let `m = ∑ c_g g` be a finite sum with `∑ c_g = 0` such that `∑ c_g w(g) = 0` for every
derivation `w : G → ℚ⟦G⟧` that vanishes on `H`. There are finitely many derivations `δ_i : G → D`
that vanish on `H` and separate the cosets of the elements `g` of the support of `m`. Let
`z_i(g) = δ_i(g) e`, where `e` is the function with the value `1` at `1` and `0` elsewhere. We put
`Γ(k)_i = z_i(k)(k)`, and for a function `φ` we consider `w(g)(k) = φ(Γ(k)) - φ(Γ(g⁻¹ k))`. This is
a derivation (`P0038.exists_twisted_derivation`). The values `Γ(g⁻¹)` are different for different
cosets. So with a suitable `φ` we can single out one coset, and the value of `∑ c_g w(g) = 0` at `1`
is up to the sign the sum of the coefficients `c_g` over this coset.
-/

@[expose] public section

universe u v

open HahnSeries

namespace P0038

variable {G : Type u} [Group G]

section Series

variable [LinearOrder G] [MulLeftMono G]

/-- Let `z_i : G → ℚ⟦G⟧`, for `i` in a finite set, be derivations. We put `Γ(k)_i = z_i(k)(k)`. For
every function `φ` the formula `w(g)(k) = φ(Γ(k)) - φ(Γ(g⁻¹ k))` defines a derivation
`w : G → ℚ⟦G⟧`, and `w` vanishes at all elements at which all `z_i` vanish. -/
theorem exists_twisted_derivation {ι : Type*} [Finite ι] {z : ι → G → ℚ⟦G⟧}
    (hz : ∀ i g h, z i (g * h) = z i g + translate g (z i h)) (φ : (ι → ℚ) → ℚ) :
    ∃ w : G → ℚ⟦G⟧, (∀ g h, w (g * h) = w g + translate g (w h)) ∧
      (∀ h, (∀ i, z i h = 0) → w h = 0) ∧
      ∀ g k, (w g).coeff k = φ (fun i => (z i k).coeff k) -
        φ fun i => (z i (g⁻¹ * k)).coeff (g⁻¹ * k) := by
  have hz' : ∀ i g k, (z i k).coeff k = (z i g).coeff k + (z i (g⁻¹ * k)).coeff (g⁻¹ * k) :=
    fun i g k => by
      have h₁ := congrArg (fun s : ℚ⟦G⟧ => s.coeff k) (hz i g (g⁻¹ * k))
      rw [mul_inv_cancel_left] at h₁
      exact h₁
  have h₀ : ∀ g k, (∀ i, (z i g).coeff k = 0) → (fun i => (z i k).coeff k) =
      fun i => (z i (g⁻¹ * k)).coeff (g⁻¹ * k) := fun g k h =>
    funext fun i => by rw [hz' i g k, h i, zero_add]
  have hpwo : ∀ g, (Function.support fun k => φ (fun i => (z i k).coeff k) -
      φ fun i => (z i (g⁻¹ * k)).coeff (g⁻¹ * k)).IsPWO := fun g => by
    have := Fintype.ofFinite ι
    refine ((Finset.univ : Finset ι).isPWO_bUnion (f := fun i => (z i g).support).2
      fun i _ => (z i g).isPWO_support).mono fun k hk => ?_
    by_contra h₁
    refine hk ?_
    have h₂ : ∀ i, (z i g).coeff k = 0 := fun i => by
      by_contra h₃
      exact h₁ (Set.mem_biUnion (Finset.mem_univ i) h₃)
    change _ - _ = (0 : ℚ)
    rw [h₀ g k h₂, sub_self]
  refine ⟨fun g => ⟨_, hpwo g⟩, fun g h => ?_, fun h hh => ?_, fun g k => rfl⟩
  · ext k
    change φ _ - φ _ = φ _ - φ _ + (φ _ - φ _)
    have h₁ : (g * h)⁻¹ * k = h⁻¹ * (g⁻¹ * k) := by rw [mul_inv_rev, mul_assoc]
    rw [h₁]
    ring
  · ext k
    change φ _ - φ _ = 0
    rw [h₀ h k fun i => by rw [hh i]; rfl, sub_self]

variable {D : Type v} [DivisionRing D] {γ : MonoidAlgebra ℚ G →+* D}

/-- The main step. Let `F` be a finite subset of `G` and `c g`, for `g ∈ F`, rational numbers with
the sum `0`. Suppose that `∑ c_g w(g) = 0` for every derivation `w : G → ℚ⟦G⟧` that vanishes on
`H`. If the elements of `F` in different cosets of `H` can be separated by derivations `G → D` that
vanish on `H`, then the sum of the numbers `c g` for the elements `g` of a coset of `H` is `0`. -/
theorem sum_coset_eq_zero {ρ : D →+* Module.End ℚ ℚ⟦G⟧}
    (hρ : ∀ g, ρ (groupHom γ g) = translate g) {H : Subgroup G} [DecidablePred (· ∈ H)]
    {F : Finset G} {c : G → ℚ}
    (hsep : ∀ g ∈ F, ∀ g' ∈ F, g⁻¹ * g' ∉ H → ∃ δ : G → D, IsDerivation γ δ ∧
      (∀ h ∈ H, δ h = 0) ∧ δ g - δ g' = 1)
    (hsum : ∑ g ∈ F, c g = 0)
    (hw : ∀ w : G → ℚ⟦G⟧, (∀ g h, w (g * h) = w g + translate g (w h)) → (∀ h ∈ H, w h = 0) →
      ∑ g ∈ F, c g • w g = 0) {g₀ : G} (hg₀ : g₀ ∈ F) :
    ∑ g ∈ F with g₀⁻¹ * g ∈ H, c g = 0 := by
  classical
  have h₁ : ∀ p : F × F, ∃ δ : G → D, IsDerivation γ δ ∧ (∀ h ∈ H, δ h = 0) ∧
      ((p.1 : G)⁻¹ * p.2 ∉ H → δ p.1 - δ p.2 = 1) := fun p => by
    by_cases hp : (p.1 : G)⁻¹ * p.2 ∈ H
    · exact ⟨0, fun g h => by simp, fun _ _ => rfl, fun h => absurd hp h⟩
    · obtain ⟨δ, h₁, h₂, h₃⟩ := hsep p.1 p.1.2 p.2 p.2.2 hp
      exact ⟨δ, h₁, h₂, fun _ => h₃⟩
  choose δ hδ hδH hδ₁ using h₁
  let e : ℚ⟦G⟧ := single 1 1
  let z : F × F → G → ℚ⟦G⟧ := fun p g => ρ (δ p g) e
  have hz : ∀ p g h, z p (g * h) = z p g + translate g (z p h) := fun p g h => by
    change ρ (δ p (g * h)) e = ρ (δ p g) e + translate g (ρ (δ p h) e)
    rw [hδ p g h, map_add, smul_eq_mul, map_mul, hρ]
    rfl
  have hzH : ∀ p, ∀ h ∈ H, z p h = 0 := fun p h hh => by
    change ρ (δ p h) e = 0
    rw [hδH p h hh, map_zero]
    rfl
  -- the values that distinguish the cosets
  let Γ : G → F × F → ℚ := fun k p => (z p k).coeff k
  have hΓ : ∀ g p, (z p g).coeff 1 = Γ 1 p - Γ g⁻¹ p := fun g p => by
    have h₂ := congrArg (fun s : ℚ⟦G⟧ => s.coeff 1) (hz p g g⁻¹)
    rw [mul_inv_cancel] at h₂
    have h₃ : (translate g (z p g⁻¹)).coeff 1 = Γ g⁻¹ p := by
      change (z p g⁻¹).coeff (g⁻¹ * 1) = _
      rw [mul_one]
    change Γ 1 p = (z p g).coeff 1 + (translate g (z p g⁻¹)).coeff 1 at h₂
    rw [h₂, h₃, add_sub_cancel_right]
  have hcos : ∀ g ∈ F, Γ g⁻¹ = Γ g₀⁻¹ ↔ g₀⁻¹ * g ∈ H := fun g hg => by
    constructor
    · intro h₂
      by_contra h₃
      have h₄ := hδ₁ (⟨g₀, hg₀⟩, ⟨g, hg⟩) h₃
      have h₅ : (z (⟨g₀, hg₀⟩, ⟨g, hg⟩) g₀).coeff 1 - (z (⟨g₀, hg₀⟩, ⟨g, hg⟩) g).coeff 1 = 1 := by
        rw [← coeff_sub]
        change (ρ _ e - ρ _ e).coeff 1 = 1
        rw [← LinearMap.sub_apply, ← map_sub, h₄, map_one]
        exact coeff_single_same 1 1
      rw [hΓ, hΓ, h₂, sub_self] at h₅
      exact zero_ne_one h₅
    · intro h₂
      funext p
      have h₃ := hz p g₀ (g₀⁻¹ * g)
      rw [mul_inv_cancel_left, hzH p _ h₂, map_zero, add_zero] at h₃
      have h₄ := hΓ g p
      rw [h₃, hΓ g₀ p] at h₄
      linarith
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := exists_twisted_derivation hz
    fun v => if v = Γ g₀⁻¹ then 1 else 0
  have h₂ := hw w hw₁ fun h hh => hw₂ h fun p => hzH p h hh
  have h₃ : ∑ g ∈ F, c g * ((if Γ 1 = Γ g₀⁻¹ then 1 else 0) -
      if g₀⁻¹ * g ∈ H then (1 : ℚ) else 0) = 0 := by
    have h₄ := congrArg (fun s : ℚ⟦G⟧ => s.coeff 1) h₂
    simp only [coeff_sum, coeff_smul] at h₄
    refine (Finset.sum_congr rfl fun g hg => ?_).trans h₄
    rw [smul_eq_mul, hw₃, mul_one]
    congr 2
    exact if_congr (hcos g hg).symm rfl rfl
  simp only [mul_sub, mul_ite, mul_one, mul_zero] at h₃
  have h₅ : ∑ g ∈ F, (if Γ 1 = Γ g₀⁻¹ then c g else 0) = 0 := by
    split
    · exact hsum
    · exact Finset.sum_const_zero
  rwa [Finset.sum_sub_distrib, h₅, zero_sub, neg_eq_zero, ← Finset.sum_filter] at h₃

end Series

end P0038
