module

public import Formalized.Common.Monster.Imaginary
import Formalized.Common.Hyperimaginary.Forking
import Formalized.Common.Hyperimaginary.Simple

/-!
# Codes of definable sets

Every definable set `X` of tuples has a code: an imaginary element `e` such that two automorphisms
map `e` to the same element if and only if they map `X` to the same set
(`FirstOrder.Language.Imaginary.exists_code`). In particular, `e` is fixed by exactly those
automorphisms that map `X` to `X`. The code is the class of the parameters `b` of a formula
`φ(x; b)` that defines `X`, modulo the equivalence relation `φ(M; b) = φ(M; b')`.
-/

@[expose] public section

universe u v w u₁

open Set

namespace FirstOrder.Language.Imaginary

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {ι : Type u₁}

/-- **Codes of definable sets.** For every definable set `X` of tuples there is an imaginary element
`e` such that two automorphisms map `e` to the same element if and only if they map `X` to the same
set. -/
theorem exists_code {X : Set (ι → M)} (hX : (univ : Set M).Definable L X) :
    ∃ e : Imaginary L M, ∀ σ τ : M ≃[L] M,
      e.map σ = e.map τ ↔ ∀ x, σ.symm ∘ x ∈ X ↔ τ.symm ∘ x ∈ X := by
  obtain ⟨n, m, f, b, φ, -, -, rfl⟩ := hX.exists_fin
  have hS : (∅ : Set M).Definable L {w : Fin m ⊕ Fin m → M | ∀ x : ι → M,
      φ.Realize (Sum.elim (x ∘ f) (w ∘ Sum.inl)) ↔
        φ.Realize (Sum.elim (x ∘ f) (w ∘ Sum.inr))} := by
    have h (g : Fin m → Fin m ⊕ Fin m) : (∅ : Set M).Definable L {w : (Fin m ⊕ Fin m) ⊕ ι → M |
        φ.Realize (Sum.elim ((w ∘ Sum.inr) ∘ f) ((w ∘ Sum.inl) ∘ g))} := by
      refine empty_definable_iff.2
        ⟨φ.relabel (Sum.elim (fun i => .inr (f i)) fun j => .inl (g j)), ?_⟩
      ext w
      rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel, Sum.comp_elim]
      rfl
    have h₁ := ((((h Sum.inl).inter (h Sum.inr)).union
      ((h Sum.inl).compl.inter (h Sum.inr).compl)).compl.exists_tuple).compl
    convert h₁ using 1
    ext w
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, mem_inter_iff, not_exists, not_not,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    refine forall_congr' fun x => ?_
    tauto
  let S : ImaginarySort L M :=
    { arity := m
      rel :=
        { r := fun b b' => ∀ x : ι → M, φ.Realize (Sum.elim (x ∘ f) b) ↔
            φ.Realize (Sum.elim (x ∘ f) b')
          iseqv := ⟨fun _ _ => Iff.rfl, fun h x => (h x).symm, fun h h' x => (h x).trans (h' x)⟩ }
      definable := hS }
  refine ⟨Imaginary.of S b, fun σ τ => ?_⟩
  rw [map_of, map_of, of_eq_of]
  refine forall_congr' fun x => ?_
  have h (σ : M ≃[L] M) : φ.Realize (Sum.elim (x ∘ f) (σ ∘ b)) ↔
      φ.Realize (Sum.elim ((σ.symm ∘ x) ∘ f) b) := by
    rw [Function.comp_assoc, σ.realize_sumElim_symm]
  rw [h, h]
  rfl

end FirstOrder.Language.Imaginary
