/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE of this directory
(Formalized/Vendor/TauCeti).
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Saturation.Basic
import TauCeti.ModelTheory.Satisfiability

/-!
# Saturation from realization of partial types

Copied from TauCeti (<https://github.com/TauCetiProject/TauCeti>, Apache-2.0), commit `97a439ed`,
files `TauCeti/ModelTheory/Saturation/{Basic,FiniteTypes}.lean`. This project uses the version
`v4.37.0` of TauCeti, which does not have these four lemmas yet. Nothing else was changed. The file
can be deleted when the project moves to a newer version.
-/

public section

namespace FirstOrder.Language

universe w

/-- Complete types are maximal: a complete type contained in another is equal to it. -/
theorem Theory.CompleteType.eq_of_subset.{u, v, w₁} {L : Language.{u, v}} {T : L.Theory}
    {α : Type w₁} {p q : T.CompleteType α} (h : (p : Set L[[α]].Sentence) ⊆ q) : p = q := by
  refine SetLike.ext fun σ => ⟨fun hσ => h hσ, fun hσ => ?_⟩
  by_contra hn
  exact (q.not_mem_iff σ).1 (h ((p.not_mem_iff σ).2 hn)) hσ

/-- A sentence over the parameters `a` and the variables `α` belongs to the type of a tuple `x`
exactly when the corresponding `L`-formula in the parameters and the variables holds at `a`
and `x`. -/
theorem Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv {L : Language}
    {M : Type*} [L.Structure M] [Nonempty M] {ι α : Type*} (a : ι → M)
    (σ : L[[ι]][[α]].Sentence) (x : α → M) :
    letI : (constantsOn ι).Structure M := constantsOn.structure a
    σ ∈ (L[[ι]].completeTheory M).typeOf x ↔
      Formula.Realize (BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ))
        (Sum.elim a x) := by
  let : (constantsOn ι).Structure M := constantsOn.structure a
  -- The chosen expansion interprets the constant `i` as `a i`.
  have ha : (fun i => (L.con i : M)) = a := rfl
  rw [Theory.CompleteType.mem_typeOf]
  simpa only [Formula.Realize, ha] using
    (BoundedFormula.realize_constantsVarsEquiv (φ := Formula.equivSentence.symm σ) (v := x)
      (xs := default)).symm

end FirstOrder.Language

open scoped Cardinal

namespace FirstOrder.Language.IsSaturated

universe w

variable {L : Language} {κ : Cardinal.{w}} {M : Type*} [L.Structure M]

/-- A `κ`-saturated structure realizes every finitely satisfiable set of formulas in one variable
with fewer than `κ` parameters. -/
theorem exists_realize (h : L.IsSaturated κ M) {ι : Type w} (a : ι → M)
    (hι : Cardinal.mk ι < κ) (Φ : Set (L.Formula (ι ⊕ Unit)))
    (hΦ : ∀ s : Finset (L.Formula (ι ⊕ Unit)), ↑s ⊆ Φ →
      ∃ x : M, ∀ φ ∈ s, φ.Realize (Sum.elim a fun _ => x)) :
    ∃ y : M, ∀ φ ∈ Φ, φ.Realize (Sum.elim a fun _ => y) := by
  classical
  let : (constantsOn ι).Structure M := constantsOn.structure a
  obtain ⟨x₀, -⟩ := hΦ ∅ (by simp)
  let : Nonempty M := ⟨x₀⟩
  let T := L[[ι]].completeTheory M
  let E : L[[ι]][[Unit]].Sentence ≃ L.Formula (ι ⊕ Unit) :=
    Formula.equivSentence.symm.trans BoundedFormula.constantsVarsEquiv
  -- By compactness the sentences corresponding to `Φ` lie in a complete type, which is realized.
  obtain ⟨N, z, hz⟩ := Theory.exists_modelType_forall_realize_of_finset (T := T)
    (Formula.equivSentence.symm '' (E.symm '' Φ)) fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨t', ht', rfl⟩ := Finset.subset_set_image_iff.1 ht
      obtain ⟨x, hx⟩ := hΦ t' ht'
      refine ⟨Theory.ModelType.of T M, fun _ => x, fun ψ hψ => ?_⟩
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hψ
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hσ
      have hM : Formula.Realize (M := M) (Formula.equivSentence.symm (E.symm φ)) fun _ => x :=
        Theory.CompleteType.mem_typeOf.1
          ((Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv a _ _).2
            (by simpa [E] using hx φ hφ))
      -- The carrier of `Theory.ModelType.of T M` is `M` by definition, with the same structure.
      exact hM
  obtain ⟨_, v, hv⟩ := h.realize a hι (T.typeOf z)
  refine ⟨v (), fun φ hφ => ?_⟩
  have hmem : E.symm φ ∈ T.typeOf v :=
    hv ▸ Theory.CompleteType.mem_typeOf.2 (hz _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩)
  simpa [E] using
    (Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv a (E.symm φ) v).1 hmem

/-- **Saturation from realization of partial types.** A nonempty structure is `κ`-saturated if
every set of formulas in one variable with fewer than `κ` parameters that is finitely satisfiable
in it is realized in it. -/
theorem of_forall_exists_realize [Nonempty M]
    (h : ∀ {ι : Type w} (a : ι → M), Cardinal.mk ι < κ → ∀ Φ : Set (L.Formula (ι ⊕ Unit)),
      (∀ s : Finset (L.Formula (ι ⊕ Unit)), ↑s ⊆ Φ →
        ∃ x : M, ∀ φ ∈ s, φ.Realize (Sum.elim a fun _ => x)) →
      ∃ y : M, ∀ φ ∈ Φ, φ.Realize (Sum.elim a fun _ => y)) :
    L.IsSaturated κ M := by
  classical
  refine ⟨fun {ι} a hι p => ⟨inferInstance, ?_⟩⟩
  let : (constantsOn ι).Structure M := constantsOn.structure a
  let E : L[[ι]][[Unit]].Sentence ≃ L.Formula (ι ⊕ Unit) :=
    Formula.equivSentence.symm.trans BoundedFormula.constantsVarsEquiv
  -- The formulas of the type are finitely satisfiable, so they are realized; a complete type
  -- contained in the type of an element is that type.
  obtain ⟨y, hy⟩ := h a hι (E '' (p : Set L[[ι]][[Unit]].Sentence)) fun s hs => by
    obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
    obtain ⟨x, hx⟩ := p.exists_forall_mem_typeOf t ht
    refine ⟨x (), fun φ hφ => ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hφ
    exact (Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv a σ x).1 (hx σ hσ)
  exact ⟨fun _ => y, (Theory.CompleteType.eq_of_subset fun σ hσ =>
    (Theory.CompleteType.mem_typeOf_iff_realize_constantsVarsEquiv a σ _).2
      (hy _ ⟨σ, hσ, rfl⟩)).symm⟩

end FirstOrder.Language.IsSaturated
