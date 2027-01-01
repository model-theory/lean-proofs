module

public import Formalized.Common.Hyperimaginary
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# The group of the automorphisms of a structure

This file gives the set `M ≃[L] M` of the automorphisms of an `L`-structure `M` the structure of a
group, and defines its actions on `M` and on the hyperimaginaries of `M`. The instances are
available after `open scoped FirstOrder.Language.AutGroup`.

* `FirstOrder.Language.fixGroup X`: the subgroup of the automorphisms that fix all
  hyperimaginaries in the set `X`.
* `FirstOrder.Language.mem_bdd_iff`: a hyperimaginary belongs to `bdd X` if and only if its orbit
  under `fixGroup X` is small.
* `FirstOrder.Language.small_orbit_of_small`: a criterion for small orbits.
* `FirstOrder.Language.mem_bdd_of_small`: a hyperimaginary that is fixed by the automorphisms over
  `X` and a small subset of `bdd X` belongs to `bdd X`.
-/

@[expose] public section

universe u v w l

open MulAction

/-- Let `H` be a group of transformations, and let `y` be a small family of elements with small
orbits under `H`. If an element `z` has a small orbit under a group `K` that contains all elements
of `H` that fix the family, then the orbit of `z` under `H` is small. -/
theorem FirstOrder.Language.small_orbit_of_small {G α β I : Type*} [Group G] [MulAction G α]
    [MulAction G β] {H K : Subgroup G} [Small.{l} I] {y : I → β}
    (hy : ∀ i, Small.{l} (orbit H (y i))) (hK : ∀ σ ∈ H, (∀ i, σ • y i = y i) → σ ∈ K) {z : α}
    (hz : Small.{l} (orbit K z)) : Small.{l} (orbit H z) := by
  let f : H → ∀ i, orbit H (y i) := fun σ i => ⟨σ • y i, mem_orbit _ _⟩
  have h₁ : ∀ v : Set.range f, ∃ σ : H, f σ = v := fun v => v.2
  choose s hs using h₁
  have h₂ : Small.{l} (Set.range f) := inferInstance
  have h₃ : orbit H z ⊆ Set.range fun p : Set.range f × orbit K z => s p.1 • (p.2 : α) := by
    rintro _ ⟨σ, rfl⟩
    have h₄ : (s ⟨f σ, σ, rfl⟩ : G)⁻¹ * (σ : G) ∈ H := H.mul_mem (H.inv_mem (s _).2) σ.2
    have h₅ : (s ⟨f σ, σ, rfl⟩ : G)⁻¹ * (σ : G) ∈ K := hK _ h₄ fun i => by
      have h₆ := congrArg Subtype.val (congrFun (hs ⟨f σ, σ, rfl⟩) i)
      rw [mul_smul, inv_smul_eq_iff]
      exact h₆.symm
    refine ⟨(⟨f σ, σ, rfl⟩, ⟨_, ⟨⟨_, h₅⟩, rfl⟩⟩), ?_⟩
    change (s _ : G) • ((s ⟨f σ, σ, rfl⟩ : G)⁻¹ * σ) • z = (σ : G) • z
    rw [mul_smul, smul_inv_smul]
  exact small_subset h₃

namespace FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

namespace AutGroup

/-- The automorphisms of a structure form a group. The product of `σ` and `τ` is `σ ∘ τ`. -/
scoped instance instGroup : Group (M ≃[L] M) where
  mul σ τ := σ.comp τ
  one := Equiv.refl L M
  inv σ := σ.symm
  mul_assoc σ τ ρ := rfl
  one_mul σ := rfl
  mul_one σ := rfl
  inv_mul_cancel σ := Equiv.ext fun x => σ.symm_apply_apply x

/-- The automorphisms act on the elements of the structure. -/
scoped instance instMulAction : MulAction (M ≃[L] M) M where
  smul σ x := σ x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The automorphisms act on the hyperimaginaries. -/
scoped instance instMulActionHyperimaginary :
    MulAction (M ≃[L] M) (Hyperimaginary.{u, v, w, l} L M) where
  smul σ e := e.map σ
  one_smul e := e.map_refl
  mul_smul σ τ e := (e.map_map τ σ).symm

end AutGroup

open scoped AutGroup

theorem aut_smul_def (σ : M ≃[L] M) (x : M) : σ • x = σ x := rfl

theorem aut_mul_apply (σ τ : M ≃[L] M) (x : M) : (σ * τ) x = σ (τ x) := rfl

theorem aut_one_apply (x : M) : (1 : M ≃[L] M) x = x := rfl

theorem aut_inv_apply_self (σ : M ≃[L] M) (x : M) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x

theorem aut_apply_inv_self (σ : M ≃[L] M) (x : M) : σ (σ⁻¹ x) = x := σ.apply_symm_apply x

theorem hyper_smul_def (σ : M ≃[L] M) (e : Hyperimaginary.{u, v, w, l} L M) : σ • e = e.map σ :=
  rfl

/-- The group of the automorphisms that fix all hyperimaginaries in `X`. -/
def fixGroup (X : Set (Hyperimaginary.{u, v, w, l} L M)) : Subgroup (M ≃[L] M) where
  carrier := {σ | FixesAll σ X}
  mul_mem' hσ hτ := hσ.comp hτ
  one_mem' := fixesAll_refl X
  inv_mem' hσ := hσ.symm

variable {X Y : Set (Hyperimaginary.{u, v, w, l} L M)} {σ : M ≃[L] M}

theorem mem_fixGroup : σ ∈ fixGroup X ↔ FixesAll σ X := Iff.rfl

theorem mem_fixGroup_iff : σ ∈ fixGroup X ↔ ∀ e ∈ X, σ • e = e := Iff.rfl

theorem fixGroup_anti (h : X ⊆ Y) : fixGroup Y ≤ fixGroup X := fun _ hσ => hσ.mono h

theorem fixGroup_union : fixGroup (X ∪ Y) = fixGroup X ⊓ fixGroup Y :=
  Subgroup.ext fun _ => fixesAll_union

theorem mem_bdd_iff {e : Hyperimaginary.{u, v, w, l} L M} :
    e ∈ bdd X ↔ Small.{l} (MulAction.orbit (fixGroup X) e) := by
  have : MulAction.orbit (fixGroup X) e = {e' | ∃ σ : M ≃[L] M, FixesAll σ X ∧ e.map σ = e'} := by
    ext e'
    exact ⟨fun ⟨σ, hσ⟩ => ⟨σ.1, σ.2, hσ⟩, fun ⟨σ, hσ, h⟩ => ⟨⟨σ, hσ⟩, h⟩⟩
  rw [this]
  rfl

theorem bdd_mono (h : X ⊆ Y) : bdd X ⊆ bdd Y := fun e he => by
  rw [mem_bdd_iff] at he ⊢
  refine small_subset (t := orbit (fixGroup Y) e) (s := orbit (fixGroup X) e) ?_
  rintro _ ⟨σ, rfl⟩
  exact ⟨⟨σ, fixGroup_anti h σ.2⟩, rfl⟩

/-- Let every element of the small set `Y` belong to `bdd X`. If an automorphism that fixes `X` and
`Y` also fixes the hyperimaginary `e`, then `e ∈ bdd X`. -/
theorem mem_bdd_of_small [Small.{l} Y] (hY : Y ⊆ bdd X) {e : Hyperimaginary.{u, v, w, l} L M}
    (h : ∀ σ ∈ fixGroup X, σ ∈ fixGroup Y → σ • e = e) : e ∈ bdd X := by
  rw [mem_bdd_iff]
  refine small_orbit_of_small (K := stabilizer (M ≃[L] M) e) (y := fun e' : Y => e'.1)
    (fun i => mem_bdd_iff.1 (hY i.2)) (fun σ hσ hσ' => h σ hσ fun e' he' => hσ' ⟨e', he'⟩) ?_
  have : orbit (stabilizer (M ≃[L] M) e) e ⊆ {e} := by
    rintro _ ⟨σ, rfl⟩
    exact σ.2
  exact small_subset this

end FirstOrder.Language
