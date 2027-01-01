module

public import Formalized.P0031.Arithmetic
public import Formalized.P0031.Order

/-!
# P0031: isomorphisms between the automorphism groups

Let `M` and `N` be countable recursively saturated models of Peano arithmetic, and let `α` be an
isomorphism between the abstract groups `aut M` and `aut N`. This file proves that there is exactly
one isomorphism `r` from `M` to `N` with `r (g x) = α g (r x)` for all `g` and `x`
(`P0031.existsUnique_ringEquiv`). The final theorem in `Formalized.P0031` says the same about the
groups `RingAut M` and `RingAut N`.

In the files of this folder, "the paper" is *Countable recursively saturated models of Peano
arithmetic are determined by their automorphism groups*, and the theorem is Theorem 1.2 there. The
proof has three parts, as in the paper.

1. *The topology* (`Formalized.P0031.Order`). By the small index property, which is proved in the
   files for problem P0032, the isomorphism `α` is a homeomorphism.
2. *The order* (`Formalized.P0031.Cuts`, `Formalized.P0031.Kaye`, `Formalized.P0031.OrderIso`,
   `Formalized.P0031.Order`). Kaye's theorem on closed normal subgroups gives a bijection
   `Φ : M → N` that preserves the order and satisfies `Φ (g x) = α g (Φ x)`.
3. *The arithmetic* (`Formalized.P0031.Counting`, `Formalized.P0031.Ramsey`,
   `Formalized.P0031.Indifferent`, `Formalized.P0031.Images`, `Formalized.P0031.Arithmetic`). The
   map `Φ` need not respect the addition. But it maps every coded set whose elements all have the
   same type to such a set, and the numbers of their elements give the isomorphism.

The group `aut M` consists of the permutations of `M` that preserve `+` and `·`. So it is the group
`RingAut M` in another form (`P0032.ringAutEquiv`). In models of Peano arithmetic the bijections
that preserve `+` and `·` also preserve `0`, `1`, the order and all formulas
(`P0031.ringEquiv_eval` in `Formalized.P0031.Sanity`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0031

variable {M N : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M]
  [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable N]

/-- **Theorem 1.2 of the paper**, for the groups `aut M` and `aut N` of permutations. For every
isomorphism `α` between these abstract groups there is exactly one isomorphism `r` between the
models such that `r (g x) = α g (r x)` for all `g` and `x`. -/
theorem existsUnique_ringEquiv (hM : RecursivelySaturated ℒₒᵣ M)
    (hN : RecursivelySaturated ℒₒᵣ N) (α : aut M ≃* aut N) :
    ∃! r : M ≃+* N, ∀ (g : aut M) (x : M),
      r ((g : Equiv.Perm M) x) = (α g : Equiv.Perm N) (r x) := by
  obtain ⟨Φ, hΦ⟩ := exists_isCompatible hM hN (isHomeo hM α)
  obtain ⟨r, -, hr⟩ := hΦ.exists_ringEquiv hM hN
  refine ⟨r, hr, fun s hs ↦ ?_⟩
  -- the automorphism `r⁻¹ s` commutes with all automorphisms
  have h₁ : ((P0032.ringAutEquiv (s.trans r.symm) : aut M) : Equiv.Perm M) = 1 := by
    refine eq_one_of_forall_commute hM (P0032.ringAutEquiv (s.trans r.symm)).2 0 fun k hk ↦ ?_
    ext x
    apply r.injective
    change r (r.symm (s (k x))) = r (k (r.symm (s x)))
    have h₂ := hs ⟨k, hk.1⟩ x
    have h₃ := hr ⟨k, hk.1⟩ (r.symm (s x))
    simp only [RingEquiv.apply_symm_apply] at h₂ h₃ ⊢
    rw [h₂, h₃]
  ext x
  have h₂ : r.symm (s x) = x := congrArg (fun f : Equiv.Perm M ↦ f x) h₁
  rw [← h₂, RingEquiv.apply_symm_apply, h₂]

end P0031
