module

public import Formalized.Common.DefinableOver
public import Mathlib.ModelTheory.ElementaryMaps
import Formalized.Common.ElementaryTransfer
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Tactic.FinCases

/-!
# Elementary extensions of fields

Let `F` be a field with additional structure in which addition and multiplication are definable
without parameters. Let `N` be an elementary extension of `F`. Then `N` is a field as well: the
formulas that define the operations of `F` define operations on `N`, and these operations satisfy
the axioms of a field (`FirstOrder.Language.ElementaryEmbedding.exists_field`).

For ordered fields see `Formalized.Common.OrderedFieldExtension`.
-/

@[expose] public section

open Set

universe u v w w'

namespace FirstOrder.Language

/-- Let `j : F → N` be an elementary embedding, where `F` is a field in which addition and
multiplication are definable without parameters. Then `N` is a field with the same property, and `j`
is a homomorphism of fields. -/
theorem ElementaryEmbedding.exists_field {L : Language.{u, v}} {F : Type w} [Field F]
    [L.Structure F] [DefinableField L F] {N : Type w'} [L.Structure N] (j : F ↪ₑ[L] N) :
    ∃ _ : Field N, DefinableField L N ∧ (∀ x y, j (x + y) = j x + j y) ∧
      ∀ x y, j (x * y) = j x * j y := by
  classical
  -- the operations of `F` are the restrictions of definable operations on `N`
  obtain ⟨add, hadd, hadd'⟩ := j.exists_definableOver_comp_eq (A := ∅) (α := Fin 2)
    (f := fun v => v 0 + v 1) (by fun_prop)
  obtain ⟨mul, hmul, hmul'⟩ := j.exists_definableOver_comp_eq (A := ∅) (α := Fin 2)
    (f := fun v => v 0 * v 1) (by fun_prop)
  obtain ⟨neg, hneg, hneg'⟩ := j.exists_definableOver_comp_eq (A := ∅) (α := Fin 1)
    (f := fun v => -v 0) (by fun_prop)
  obtain ⟨inv, hinv, hinv'⟩ := j.exists_definableOver_comp_eq (A := ∅) (α := Fin 1)
    (f := fun v => (v 0)⁻¹) (by fun_prop)
  have h₂ (a b : F) : ![j a, j b] = j ∘ ![a, b] := by ext i; fin_cases i <;> rfl
  have h₁ (a : F) : ![j a] = j ∘ ![a] := by ext i; fin_cases i; rfl
  replace hadd' (a b : F) : add ![j a, j b] = j (a + b) := by rw [h₂, hadd']; rfl
  replace hmul' (a b : F) : mul ![j a, j b] = j (a * b) := by rw [h₂, hmul']; rfl
  replace hneg' (a : F) : neg ![j a] = j (-a) := by rw [h₁, hneg']; rfl
  replace hinv' (a : F) : inv ![j a] = j a⁻¹ := by rw [h₁, hinv']; rfl
  have sub : j '' ∅ ⊆ Set.range j := image_subset_range j ∅
  have hadd₁ := hadd.mono sub
  have hmul₁ := hmul.mono sub
  have hneg₁ := hneg.mono sub
  have hinv₁ := hinv.mono sub
  have h0 : j 0 ∈ L.dcl N (Set.range j) := (L.dcl N).le_closure _ (mem_range_self 0)
  have h1 : j 1 ∈ L.dcl N (Set.range j) := (L.dcl N).le_closure _ (mem_range_self 1)
  let : Add N := ⟨fun x y => add ![x, y]⟩
  let : Mul N := ⟨fun x y => mul ![x, y]⟩
  let : Neg N := ⟨fun x => neg ![x]⟩
  let : Inv N := ⟨fun x => inv ![x]⟩
  let : Zero N := ⟨j 0⟩
  let : One N := ⟨j 1⟩
  -- the axioms of a field are true in `N` because they are true in `F`
  let : Field N := Field.ofMinimalAxioms N
    (fun x y z => j.forall_of_forall_comp (α := Fin 3) (P := fun v =>
      add ![add ![v 0, v 1], v 2] = add ![v 0, add ![v 1, v 2] ]) (by fun_prop)
      (fun v => by simp only [Function.comp_apply, hadd', add_assoc]) ![x, y, z])
    (fun x => j.forall_of_forall (P := fun x => add ![j 0, x] = x)
      (by fun_prop (disch := assumption)) (fun a => by rw [hadd', zero_add]) x)
    (fun x => j.forall_of_forall (P := fun x => add ![neg ![x], x] = j 0)
      (by fun_prop (disch := assumption)) (fun a => by rw [hneg', hadd', neg_add_cancel]) x)
    (fun x y z => j.forall_of_forall_comp (α := Fin 3) (P := fun v =>
      mul ![mul ![v 0, v 1], v 2] = mul ![v 0, mul ![v 1, v 2] ]) (by fun_prop)
      (fun v => by simp only [Function.comp_apply, hmul', mul_assoc]) ![x, y, z])
    (fun x y => j.forall_of_forall_comp (α := Fin 2) (P := fun v =>
      mul ![v 0, v 1] = mul ![v 1, v 0]) (by fun_prop)
      (fun v => by simp only [Function.comp_apply, hmul', mul_comm]) ![x, y])
    (fun x => j.forall_of_forall (P := fun x => mul ![j 1, x] = x)
      (by fun_prop (disch := assumption)) (fun a => by rw [hmul', one_mul]) x)
    (fun x => j.forall_of_forall (P := fun x => x ≠ j 0 → mul ![x, inv ![x] ] = j 1)
      (by fun_prop (disch := assumption)) (fun a ha => by
        rw [hinv', hmul', mul_inv_cancel₀ fun h => ha (by rw [h])]) x)
    (by rw [show (0 : N)⁻¹ = inv ![j 0] from rfl, hinv', inv_zero]; rfl)
    (fun x y z => j.forall_of_forall_comp (α := Fin 3) (P := fun v =>
      mul ![v 0, add ![v 1, v 2] ] = add ![mul ![v 0, v 1], mul ![v 0, v 2] ]) (by fun_prop)
      (fun v => by simp only [Function.comp_apply, hadd', hmul', mul_add]) ![x, y, z])
    ⟨j 0, j 1, fun h => zero_ne_one (j.injective h)⟩
  refine ⟨inferInstance, ⟨?_, ?_⟩, fun a b => (hadd' a b).symm, fun a b => (hmul' a b).symm⟩
  · rw [image_empty] at hadd
    refine definableOver_iff_definableFun.1 ((congrArg (L.DefinableOver ∅) ?_).mp hadd)
    ext v
    exact congrArg add (by ext i; fin_cases i <;> rfl)
  · rw [image_empty] at hmul
    refine definableOver_iff_definableFun.1 ((congrArg (L.DefinableOver ∅) ?_).mp hmul)
    ext v
    exact congrArg mul (by ext i; fin_cases i <;> rfl)

end FirstOrder.Language
