/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Order.WithBot
public import TauCeti.ModelTheory.Definability.Basic
import Formalized.Common.OMinimalSupport
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Definable sets: lemmas of TauCeti that are newer than the version used here

Copied from TauCeti (<https://github.com/TauCetiProject/TauCeti>, Apache-2.0), commit `cbc82c39`,
file `TauCeti/ModelTheory/Definability/Basic.lean`. This project uses the version `v4.37.0` of
TauCeti, which does not have these lemmas yet. Nothing else was changed. The file can be deleted
when the project moves to a newer version.
-/

public section

namespace Set

open FirstOrder Language

variable {M : Type*} {L : FirstOrder.Language} [L.Structure M] {A : Set M} {α : Type*}

variable (L A α) in
/-- The subsets of `α → M` definable with parameters in `A` form an algebra of sets. -/
theorem isSetAlgebra_setOf_definable :
    MeasureTheory.IsSetAlgebra {s : Set (α → M) | A.Definable L s} where
  empty_mem := definable_empty
  compl_mem _ hs := hs.compl
  union_mem _ _ hs ht := hs.union ht

/-- A function `f : Mⁿ → M` is definable exactly when its graph, read as a subset of `Mⁿ⁺¹` with the
value as coordinate `0`, is definable. -/
theorem definableFun_iff_definable_setOf_eq_tail {n : ℕ} {f : (Fin n → M) → M} :
    A.DefinableFun L f ↔ A.Definable L {z : Fin (n + 1) → M | z 0 = f (Fin.tail z)} := by
  -- The two graphs differ by the identification `Fin (n + 1) ≃ Option (Fin n)`.
  rw [DefinableFun]
  constructor <;> intro h
  · convert h.preimage_comp (finSuccEquiv n).symm using 1
    ext z
    simp [Function.tupleGraph, Fin.tail_def, Function.comp_def, eq_comm]
  · convert h.preimage_comp (finSuccEquiv n) using 1
    ext z
    simp [Function.tupleGraph, Fin.tail_def, Function.comp_def, eq_comm]

section Order

variable [LT M] {f g : (α → M) → M}

/-- If `<` is definable, then so is the set where one definable function is smaller than another. -/
theorem DefinableFun.ofPred_lt (hf : A.DefinableFun L f) (hg : A.DefinableFun L g)
    (hlt : A.Definable L {x : Fin 2 → M | x 0 < x 1}) : A.Definable L {v | f v < g v} :=
  hlt.preimage_map (F := fun v ↦ ![f v, g v]) (Fin.forall_fin_two.2 ⟨hf, hg⟩)

/-- If `<` is definable with parameters, then so is the preimage under a definable function of every
finite union of points and open intervals, with endpoints that may be infinite. -/
theorem DefinableFun.definable_setOf_mem_or_exists_lt_lt (hf : (univ : Set M).DefinableFun L f)
    (hlt : (univ : Set M).Definable L {x : Fin 2 → M | x 0 < x 1})
    (F : Finset M) (J : Finset (WithBot M × WithTop M)) :
    (univ : Set M).Definable L
      {v | f v ∈ F ∨ ∃ p ∈ J, p.1 < (f v : WithBot M) ∧ (f v : WithTop M) < p.2} := by
  have hconst (a : M) : (univ : Set M).DefinableFun L fun _ : α → M ↦ a :=
    definableFun_const L α (mem_univ a)
  exact (isSetAlgebra_setOf_definable L univ α).setOf_mem_or_exists_lt_lt_mem
    (fun a ↦ hf.ofPred_eq_const (mem_univ a)) (fun a ↦ (hconst a).ofPred_lt hf hlt)
    (fun a ↦ hf.ofPred_lt (hconst a) hlt) F J

end Order

end Set
