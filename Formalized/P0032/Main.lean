module

public import Formalized.P0032.LocalIndex
public import Formalized.P0032.Germs
public import Mathlib.Algebra.Ring.Aut

/-!
# P0032: subgroups of small index of the automorphism group

Let `M` be a countable recursively saturated model of Peano arithmetic, and let `H` be a subgroup of
the group `aut M` of index less than the continuum. This file proves that `H` contains the
stabilizer of an element (`P0032.exists_forall_apply_eq_mem`). The final theorem in
`Formalized.P0032` says the same about the group `RingAut M`.

In the files of this folder, "the paper" is *The small index property for recursively saturated
models of Peano arithmetic*, and the theorem is Theorem 1.2 there. The proof follows Section 6.3 of
the paper. We write `G_a` for the stabilizer of an element `a`, and `T` for the group of all
automorphisms that fix all elements up to some nonstandard element. By Proposition 3.6 the group
`H` contains `T ∩ G_a` for some `a`. The group `G_a` acts on the cosets of `H ∩ G_a` in `G_a`, and
`T ∩ G_a` acts trivially. By Theorem 1.4 the group `G_a` acts trivially, too, and so it is
contained in `H`.

The group `aut M` consists of the permutations of `M` that preserve `+` and `·`. So it is the group
`RingAut M` in another form (`P0032.ringAutEquiv`). In a model of Peano arithmetic the order is
definable from the addition, and so these permutations also preserve the order (`P0032.ringAut_lt`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinal

namespace P0032

variable {M : Type} [ORingStructure M]

/-- The automorphisms for `+` and `·` as elements of the group `aut M`. -/
def ringAutEquiv : RingAut M ≃* aut M where
  toFun g := ⟨g.toEquiv, g.map_add, g.map_mul⟩
  invFun g := ⟨g.1, g.2.2, g.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The automorphisms for `+` and `·` preserve the order. -/
theorem ringAut_lt (g : RingAut M) (x y : M) : g x < g y ↔ x < y :=
  aut_lt (ringAutEquiv g).2 x y

variable [Countable M]

/-- **Theorem 1.2 of the paper**, for the group `aut M`: a subgroup of index less than the continuum
contains the stabilizer of an element. -/
theorem exists_forall_apply_eq_mem (hM : RecursivelySaturated ℒₒᵣ M) (H : Subgroup (aut M))
    (hH : #(aut M ⧸ H) < 𝔠) :
    ∃ a : M, ∀ g : aut M, (g : Equiv.Perm M) a = a → g ∈ H := by
  obtain ⟨a, ha⟩ := exists_forall_germTrivial_mem hM H hH
  -- the group `G_a` acts on the cosets of `H ∩ G_a`
  let ι : stab ({a} : Set M) →* aut M := Subgroup.inclusion (stab_le_aut _)
  have hι (g : stab ({a} : Set M)) : (g : Equiv.Perm M) a = a := apply_of_mem_stab g.2 rfl
  have key := smul_eq_of_germTrivial hM a (X := stab ({a} : Set M) ⧸ H.comap ι)
    ((mk_quotient_comap_le ι H).trans_lt hH) fun t ht x ↦ by
      induction x using QuotientGroup.induction_on with
      | H g =>
        refine QuotientGroup.eq.mpr (Subgroup.mem_comap.mpr ?_)
        have h₁ : GermTrivial ((g⁻¹ * t * g : stab ({a} : Set M)) : Equiv.Perm M) := by
          have := ht.conj (h := (g : Equiv.Perm M)⁻¹) (inv_mem g.2.1)
          rwa [inv_inv] at this
        have h₂ : ι (g⁻¹ * t * g) ∈ H := ha _ h₁ (hι (g⁻¹ * t * g))
        have h₃ : (t * g)⁻¹ * g = (g⁻¹ * t * g)⁻¹ := by group
        change ι ((t * g)⁻¹ * g) ∈ H
        rw [h₃, map_inv]
        exact H.inv_mem h₂
  refine ⟨a, fun g hg ↦ ?_⟩
  have hg' : (g : Equiv.Perm M) ∈ stab ({a} : Set M) :=
    mem_stab_iff.mpr ⟨g.2, fun i hi ↦ by rw [Set.mem_singleton_iff.mp hi, hg]⟩
  have h₁ := QuotientGroup.eq.mp (key ⟨g, hg'⟩ ((1 : stab ({a} : Set M)) : _ ⧸ H.comap ι))
  have h₂ : (⟨g, hg'⟩ : stab ({a} : Set M))⁻¹ ∈ H.comap ι := by simpa using h₁
  exact (inv_mem_iff (H := H)).mp h₂

end P0032
