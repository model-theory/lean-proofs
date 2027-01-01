module

public import Formalized.Common.DefinableOver
public import Mathlib.ModelTheory.ElementaryMaps
import Formalized.Common.ElementaryTransfer
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Tactic.FinCases

/-!
# Elementary extensions of ordered fields

Let `R` be an ordered field with additional structure in which addition and multiplication are
definable without parameters. Let `K` be an elementary extension of `R`. Then `K` is an ordered
field as well: the formulas that define the operations of `R` define operations on `K`, and these
operations have the same first-order properties (`ElementaryEmbedding.exists_orderedField`).
-/

@[expose] public section

open Set

universe u v w w'

namespace FirstOrder.Language

/-- Let `j : R → K` be an elementary embedding, where `R` is an ordered field in which addition and
multiplication are definable without parameters. Then `K` is an ordered field with the same
properties, and `j` is a homomorphism of fields. -/
theorem ElementaryEmbedding.exists_orderedField {L : Language.{u, v}} [L.IsOrdered] {R : Type w}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [L.Structure R] [L.OrderedStructure R]
    [DefinableField L R] {K : Type w'} [L.Structure K] (j : R ↪ₑ[L] K) :
    ∃ (_ : Field K) (_ : LinearOrder K), IsStrictOrderedRing K ∧ L.OrderedStructure K ∧
      DefinableField L K ∧ (∀ x y, j (x + y) = j x + j y) ∧ ∀ x y, j (x * y) = j x * j y := by
  classical
  -- the operations of `R` are the restrictions of definable operations on `K`
  obtain ⟨add, hadd, hadd'⟩ := j.exists_definableOver_comp_eq (A := ∅) (α := Fin 2)
    (f := fun v => v 0 + v 1) (by fun_prop)
  obtain ⟨mul, hmul, hmul'⟩ := j.exists_definableOver_comp_eq (A := ∅) (α := Fin 2)
    (f := fun v => v 0 * v 1) (by fun_prop)
  obtain ⟨neg, hneg, hneg'⟩ := j.exists_definableOver_comp_eq (A := ∅) (α := Fin 1)
    (f := fun v => -v 0) (by fun_prop)
  obtain ⟨inv, hinv, hinv'⟩ := j.exists_definableOver_comp_eq (A := ∅) (α := Fin 1)
    (f := fun v => (v 0)⁻¹) (by fun_prop)
  have h₂ (a b : R) : ![j a, j b] = j ∘ ![a, b] := by ext i; fin_cases i <;> rfl
  have h₁ (a : R) : ![j a] = j ∘ ![a] := by ext i; fin_cases i; rfl
  replace hadd' (a b : R) : add ![j a, j b] = j (a + b) := by rw [h₂, hadd']; rfl
  replace hmul' (a b : R) : mul ![j a, j b] = j (a * b) := by rw [h₂, hmul']; rfl
  replace hneg' (a : R) : neg ![j a] = j (-a) := by rw [h₁, hneg']; rfl
  replace hinv' (a : R) : inv ![j a] = j a⁻¹ := by rw [h₁, hinv']; rfl
  have sub : j '' ∅ ⊆ Set.range j := image_subset_range j ∅
  have hadd₁ := hadd.mono sub
  have hmul₁ := hmul.mono sub
  have hneg₁ := hneg.mono sub
  have hinv₁ := hinv.mono sub
  have h0 : j 0 ∈ L.dcl K (Set.range j) := (L.dcl K).le_closure _ (mem_range_self 0)
  have h1 : j 1 ∈ L.dcl K (Set.range j) := (L.dcl K).le_closure _ (mem_range_self 1)
  let : Add K := ⟨fun x y => add ![x, y]⟩
  let : Mul K := ⟨fun x y => mul ![x, y]⟩
  let : Neg K := ⟨fun x => neg ![x]⟩
  let : Inv K := ⟨fun x => inv ![x]⟩
  let : Zero K := ⟨j 0⟩
  let : One K := ⟨j 1⟩
  -- the laws of an ordered field are true in `K` because they are true in `R`
  let : Field K := Field.ofMinimalAxioms K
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
    (by rw [show (0 : K)⁻¹ = inv ![j 0] from rfl, hinv', inv_zero]; rfl)
    (fun x y z => j.forall_of_forall_comp (α := Fin 3) (P := fun v =>
      mul ![v 0, add ![v 1, v 2] ] = add ![mul ![v 0, v 1], mul ![v 0, v 2] ]) (by fun_prop)
      (fun v => by simp only [Function.comp_apply, hadd', hmul', mul_add]) ![x, y, z])
    ⟨j 0, j 1, fun h => zero_ne_one (j.injective h)⟩
  have : K ⊨ L.linearOrderTheory := (j.theory_model_iff _).1 inferInstance
  let : LinearOrder K := L.linearOrderOfModels K
  have : L.OrderedStructure K := inferInstanceAs (@OrderedStructure L K _ (L.leOfStructure K) _)
  have hle (a b : R) : j a ≤ j b ↔ a ≤ b := by
    have h := j.map_rel (leSymb : L.Relations 2) ![a, b]
    rw [← h₂, relMap_leSymb, relMap_leSymb] at h
    exact h
  have hlt (a b : R) : j a < j b ↔ a < b := by rw [← not_le, ← not_le, hle]
  have hle' (x y : K) (h : x ≤ y) (z : K) : x + z ≤ y + z := by
    refine j.forall_of_forall_comp (α := Fin 3) (P := fun v =>
      v 0 ≤ v 1 → add ![v 0, v 2] ≤ add ![v 1, v 2]) (by fun_prop) (fun v => ?_) ![x, y, z] h
    simp only [Function.comp_apply, hadd', hle]
    exact fun h => add_le_add_left h _
  have : IsOrderedAddMonoid K := { add_le_add_left := hle' }
  have : ZeroLEOneClass K := ⟨(hle 0 1).2 zero_le_one⟩
  have hmap (a b : R) : j (a + b) = j a + j b := (hadd' a b).symm
  have hmap' (a b : R) : j (a * b) = j a * j b := (hmul' a b).symm
  refine ⟨inferInstance, inferInstance, .of_mul_pos fun x y => ?_, inferInstance, ⟨?_, ?_⟩,
    hmap, hmap'⟩
  · refine j.forall_of_forall_comp (α := Fin 2) (P := fun v =>
      j 0 < v 0 → j 0 < v 1 → j 0 < mul ![v 0, v 1])
      (by fun_prop (disch := assumption)) (fun v => ?_) ![x, y]
    simp only [Function.comp_apply, hmul', hlt]
    exact mul_pos
  · rw [image_empty] at hadd
    refine definableOver_iff_definableFun.1 ((congrArg (L.DefinableOver ∅) ?_).mp hadd)
    ext v
    exact congrArg add (by ext i; fin_cases i <;> rfl)
  · rw [image_empty] at hmul
    refine definableOver_iff_definableFun.1 ((congrArg (L.DefinableOver ∅) ?_).mp hmul)
    ext v
    exact congrArg mul (by ext i; fin_cases i <;> rfl)

end FirstOrder.Language
