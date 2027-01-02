module

public import Formalized.Common.DefinableOver
public import Formalized.Common.Interpretation
public import Formalized.Common.Trichotomy.Defs
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Formalized.P0010.Examples
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# An interpretable ring as a structure for the language of rings

Let `F` be a ring that is interpretable in a structure `U`, in the sense of
`Trichotomy.InterpRing`: the equality, the addition and the multiplication of `F` are definable
relations between the tuples that represent the elements of `F`. Then every relation that is
defined by a formula of the language of rings is definable. So `F`, as a structure for the language
of rings, is interpreted in `U` (`Trichotomy.InterpRing.toInducedReduct`).

If `M` is interpreted in `U` and `N` is interpreted in `M`, then `N` is interpreted in `U`
(`Trichotomy.InducedReduct.trans`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language FirstOrder.Ring

universe u v u' v' u'' v'' w w' w''

namespace Trichotomy

/-! ### Interpretable rings -/

namespace InterpRing

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {F : Type w'} [Ring F]

/-- A set that is definable with parameters is defined by a formula with the tuple of all elements
as the tuple of parameters. -/
theorem uniformlyDefinableOver_id {α : Type} [Finite α] {S : Set (α → U)}
    (hS : L.IsDefinableSetOver (univ : Set U) S) :
    L.UniformlyDefinableOver (fun _ : Unit => (id : U → U)) fun _ x => x ∈ S := by
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 (isDefinableSetOver_iff_definable.1 hS)
  refine ⟨φ.relabel (Sum.elim (fun a => .inr a.1) .inl), fun _ v => ?_⟩
  rw [Formula.realize_relabel]
  refine iff_of_eq (congrArg _ (funext ?_))
  rintro (a | i) <;> rfl

/-- The functions of the language of rings have definable graphs. -/
theorem isDefinableSetOver_funMap (D : InterpRing L U F) [CompatibleRing F] {n : ℕ}
    (f : Language.ring.Functions n) : L.IsDefinableSetOver (univ : Set U)
      {x : (Fin n × Fin D.n) ⊕ Fin D.n → U |
        ((∀ j, (fun k => x (.inl (j, k))) ∈ D.carrier) ∧ x ∘ Sum.inr ∈ D.carrier) ∧
          Structure.funMap f (fun j => D.proj fun k => x (.inl (j, k))) =
            D.proj (x ∘ Sum.inr)} := by
  have hE : L.DefinableOver (univ : Set U) fun p : (Fin D.n → U) × (Fin D.n → U) =>
      (p.1 ∈ D.carrier ∧ p.2 ∈ D.carrier) ∧ D.proj p.1 = D.proj p.2 :=
    DefinableOver.comp (isDefinableSetOver_iff_definable.2 D.definable_eq)
      (g := fun p : (Fin D.n → U) × (Fin D.n → U) => Sum.elim p.1 p.2) (by fun_prop)
  have hA : L.DefinableOver (univ : Set U) fun p : ((Fin D.n → U) × (Fin D.n → U)) ×
      (Fin D.n → U) => (p.1.1 ∈ D.carrier ∧ p.1.2 ∈ D.carrier ∧ p.2 ∈ D.carrier) ∧
        D.proj p.1.1 + D.proj p.1.2 = D.proj p.2 :=
    DefinableOver.comp (isDefinableSetOver_iff_definable.2 D.definable_add)
      (g := fun p : ((Fin D.n → U) × (Fin D.n → U)) × (Fin D.n → U) =>
        Sum.elim (Sum.elim p.1.1 p.1.2) p.2) (by fun_prop)
  have hM : L.DefinableOver (univ : Set U) fun p : ((Fin D.n → U) × (Fin D.n → U)) ×
      (Fin D.n → U) => (p.1.1 ∈ D.carrier ∧ p.1.2 ∈ D.carrier ∧ p.2 ∈ D.carrier) ∧
        D.proj p.1.1 * D.proj p.1.2 = D.proj p.2 :=
    DefinableOver.comp (isDefinableSetOver_iff_definable.2 D.definable_mul)
      (g := fun p : ((Fin D.n → U) × (Fin D.n → U)) × (Fin D.n → U) =>
        Sum.elim (Sum.elim p.1.1 p.1.2) p.2) (by fun_prop)
  have hconst (z : Fin D.n → U) {X : Type _} [PlotSpace L U X] :
      L.DefinableOver (univ : Set U) fun _ : X => z :=
    .const_tuple fun i => (L.dcl U).le_closure _ (mem_univ (z i))
  cases f with
  | add =>
    refine (congrArg (L.DefinableOver (univ : Set U)) (funext fun x => propext ?_)).mp
      (hA.comp (g := fun x : (Fin 2 × Fin D.n) ⊕ Fin D.n → U =>
        ((fun k => x (.inl (0, k)), fun k => x (.inl (1, k))), x ∘ Sum.inr)) (by fun_prop))
    change _ ↔ ((∀ j : Fin 2, (fun k => x (.inl (j, k))) ∈ D.carrier) ∧
      x ∘ Sum.inr ∈ D.carrier) ∧ Structure.funMap addFunc (fun j : Fin 2 =>
        D.proj fun k => x (.inl (j, k))) = D.proj (x ∘ Sum.inr)
    rw [Fin.forall_fin_two, CompatibleRing.funMap_add]
    exact and_congr and_assoc.symm Iff.rfl
  | mul =>
    refine (congrArg (L.DefinableOver (univ : Set U)) (funext fun x => propext ?_)).mp
      (hM.comp (g := fun x : (Fin 2 × Fin D.n) ⊕ Fin D.n → U =>
        ((fun k => x (.inl (0, k)), fun k => x (.inl (1, k))), x ∘ Sum.inr)) (by fun_prop))
    change _ ↔ ((∀ j : Fin 2, (fun k => x (.inl (j, k))) ∈ D.carrier) ∧
      x ∘ Sum.inr ∈ D.carrier) ∧ Structure.funMap mulFunc (fun j : Fin 2 =>
        D.proj fun k => x (.inl (j, k))) = D.proj (x ∘ Sum.inr)
    rw [Fin.forall_fin_two, CompatibleRing.funMap_mul]
    exact and_congr and_assoc.symm Iff.rfl
  | neg =>
    obtain ⟨z, hz, hz'⟩ := D.surjOn (mem_univ 0)
    refine (congrArg (L.DefinableOver (univ : Set U)) (funext fun x => propext ?_)).mp
      (hA.comp (g := fun x : (Fin 1 × Fin D.n) ⊕ Fin D.n → U =>
        ((fun k => x (.inl (0, k)), x ∘ Sum.inr), z)) (.prodMk (by fun_prop) (hconst z)))
    change _ ↔ ((∀ j : Fin 1, (fun k => x (.inl (j, k))) ∈ D.carrier) ∧
      x ∘ Sum.inr ∈ D.carrier) ∧ Structure.funMap negFunc (fun j : Fin 1 =>
        D.proj fun k => x (.inl (j, k))) = D.proj (x ∘ Sum.inr)
    rw [Fin.forall_fin_one, CompatibleRing.funMap_neg, neg_eq_iff_add_eq_zero, ← hz']
    exact and_congr ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hz⟩⟩ Iff.rfl
  | zero =>
    obtain ⟨z, hz, hz'⟩ := D.surjOn (mem_univ 0)
    refine (congrArg (L.DefinableOver (univ : Set U)) (funext fun x => propext ?_)).mp
      (hE.comp (g := fun x : (Fin 0 × Fin D.n) ⊕ Fin D.n → U => (z, x ∘ Sum.inr))
        (.prodMk (hconst z) (by fun_prop)))
    change _ ↔ ((∀ j : Fin 0, (fun k => x (.inl (j, k))) ∈ D.carrier) ∧
      x ∘ Sum.inr ∈ D.carrier) ∧ Structure.funMap zeroFunc (fun j : Fin 0 =>
        D.proj fun k => x (.inl (j, k))) = D.proj (x ∘ Sum.inr)
    rw [CompatibleRing.funMap_zero, ← hz']
    exact and_congr ⟨fun h => ⟨fun j => j.elim0, h.2⟩, fun h => ⟨hz, h.2⟩⟩ Iff.rfl
  | one =>
    obtain ⟨z, hz, hz'⟩ := D.surjOn (mem_univ 1)
    refine (congrArg (L.DefinableOver (univ : Set U)) (funext fun x => propext ?_)).mp
      (hE.comp (g := fun x : (Fin 0 × Fin D.n) ⊕ Fin D.n → U => (z, x ∘ Sum.inr))
        (.prodMk (hconst z) (by fun_prop)))
    change _ ↔ ((∀ j : Fin 0, (fun k => x (.inl (j, k))) ∈ D.carrier) ∧
      x ∘ Sum.inr ∈ D.carrier) ∧ Structure.funMap oneFunc (fun j : Fin 0 =>
        D.proj fun k => x (.inl (j, k))) = D.proj (x ∘ Sum.inr)
    rw [CompatibleRing.funMap_one, ← hz']
    exact and_congr ⟨fun h => ⟨fun j => j.elim0, h.2⟩, fun h => ⟨hz, h.2⟩⟩ Iff.rfl

/-- The interpretation of the ring `F`, as a structure for the language of rings. -/
def interpretation (D : InterpRing L U F) [CompatibleRing F] :
    UniformInterpretation L Language.ring (fun _ : Unit => (id : U → U)) (fun _ => F)
      (Fin D.n) where
  domain _ := D.carrier
  proj _ := D.proj
  surjOn _ := D.surjOn
  definable_domain := uniformlyDefinableOver_id (isDefinableSetOver_iff_definable.2
    D.definable_carrier)
  definable_eq := uniformlyDefinableOver_id (isDefinableSetOver_iff_definable.2 D.definable_eq)
  definable_fun f := uniformlyDefinableOver_id (D.isDefinableSetOver_funMap f)
  definable_rel r := r.elim

/-- **An interpretable ring as a structure.** The ring `F`, as a structure for the language of
rings, is interpreted in `U`. -/
def toInducedReduct (D : InterpRing L U F) [CompatibleRing F] :
    InducedReduct L U Language.ring F :=
  .ofInterpretation D.interpretation

end InterpRing

/-! ### The composition of two interpretations -/

/-- **Composition.** If `M` is interpreted in `U` and `N` is interpreted in `M`, then `N` is
interpreted in `U`. An element of `N` is represented by the tuple that consists of the
representatives in `U` of the members of a tuple in `M` that represents it. -/
def InducedReduct.trans {L : Language.{u, v}} {U : Type w} [L.Structure U]
    {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M] {L'' : Language.{u'', v''}}
    {N : Type w''} [L''.Structure N] (I : InducedReduct L U L' M) (J : InducedReduct L' M L'' N) :
    InducedReduct L U L'' N where
  n := J.n * I.n
  carrier := {z | (∀ i, (fun j => z (finProdFinEquiv (i, j))) ∈ I.carrier) ∧
    (fun i => I.proj fun j => z (finProdFinEquiv (i, j))) ∈ J.carrier}
  proj z := J.proj fun i => I.proj fun j => z (finProdFinEquiv (i, j))
  surjOn y _ := by
    obtain ⟨x, hx, rfl⟩ := J.surjOn (mem_univ y)
    choose r hr hr' using fun i => I.surjOn (mem_univ (x i))
    have h (i : Fin J.n) : (fun j => r (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
        (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = r i := by
      simp
    refine ⟨fun l => r (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2,
      ⟨fun i => ?_, ?_⟩, ?_⟩
    · rw [h]
      exact hr i
    · simpa only [h, hr'] using hx
    · simp only [h, hr']
  definable k S hS := by
    have h₁ := (J.definable k S hS).preimage_comp (finProdFinEquiv (m := k) (n := J.n))
    have h₂ := (I.definable (k * J.n) _ h₁).preimage_comp
      fun p : Fin (k * J.n) × Fin I.n => ((finProdFinEquiv.symm p.1).1,
        finProdFinEquiv ((finProdFinEquiv.symm p.1).2, p.2))
    refine (congrArg (Definable (univ : Set U) L) (ext fun z => ?_)).mp h₂
    simp only [mem_preimage, mem_ofPred_eq, Function.comp_apply, Equiv.symm_apply_apply]
    constructor
    · rintro ⟨h₃, h₄, h₅⟩
      refine ⟨fun i => ⟨fun j => ?_, h₄ i⟩, h₅⟩
      simpa using h₃ (finProdFinEquiv (i, j))
    · rintro ⟨h₃, h₅⟩
      exact ⟨fun p => (h₃ _).1 _, fun i => (h₃ i).2, h₅⟩

end Trichotomy
