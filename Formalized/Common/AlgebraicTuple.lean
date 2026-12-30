module

public import Formalized.Vendor.PaperLib.ModelTheory.DefinableClosure
public import Mathlib.ModelTheory.Definability

/-!
# Algebraic tuples

* `FirstOrder.Language.exists_finite_definable_of_mem_acl`: a finite tuple of elements that are
  algebraic over a set `C` lies in a finite set that is definable over `C`.
-/

@[expose] public section

universe u v w u₁

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} [Finite α] {M : Type w} [L.Structure M] {C : Set M}
  {a : α → M}

/-- A finite tuple of elements that are algebraic over `C` lies in a finite set that is definable
over `C`. -/
theorem exists_finite_definable_of_mem_acl (ha : ∀ i, a i ∈ L.acl M C) :
    ∃ D : Set (α → M), C.Definable L D ∧ D.Finite ∧ a ∈ D := by
  choose D hD hfin haD using fun i => mem_acl_iff.1 (ha i)
  refine ⟨{x | ∀ i, x i ∈ D i}, ?_, Set.Finite.pi' hfin, haD⟩
  have h : {x : α → M | ∀ i, x i ∈ D i} =
      ⋂ i, (fun x : α → M => x ∘ fun _ : Fin 1 => i) ⁻¹' {y | y 0 ∈ D i} := by
    ext
    simp
  rw [h]
  exact definable_iInter_of_finite fun i => (hD i).preimage_comp _

end FirstOrder.Language
