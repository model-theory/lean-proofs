module

public import Formalized.P0054

/-!
# Morley products of generically stable types are generically stable

The theorem of `P0054.Challenge` with its proof. This file has three parts: the definition of
monster models, word for word as in `P0054.Challenge`; a proof that such a structure is a monster
model in the sense of the library; and the theorem, which is proved in `Formalized.P0054`. The other
definitions of `P0054.Challenge` are those of the library, in `Formalized.Common.SameType`,
`Formalized.Common.Forking`, `Formalized.Common.InvariantTypes` and `Formalized.P0054.Defs`. The
comparison of the two files checks that they are the same.
-/

@[expose] public section

open Cardinal

universe u v w

namespace P0054

open FirstOrder FirstOrder.Language

/-! ### The definition of `P0054.Challenge` -/

/-- The structure `U` is a **monster model** for the cardinal `κ`: it is `κ`-saturated and strongly
`κ`-homogeneous. -/
structure IsMonster (L : Language.{u, v}) (κ : Cardinal.{w}) (U : Type w) [L.Structure U] :
    Prop where
  /-- Let `S` be a set of formulas in a single variable with parameters from a set `A` that has
  fewer than `κ` elements. If any finitely many formulas in `S` have a common solution, then all of
  them have a common solution. -/
  saturated (A : Set U) (S : Set (L.Formula (Fin 1 ⊕ A))) : #A < κ →
    (∀ s : Finset (L.Formula (Fin 1 ⊕ A)), (s : Set (L.Formula (Fin 1 ⊕ A))) ⊆ S →
      ∃ a : Fin 1 → U, ∀ φ ∈ s, φ.Realize (Sum.elim a fun c => (c : U))) →
    ∃ a : Fin 1 → U, ∀ φ ∈ S, φ.Realize (Sum.elim a fun c => (c : U))
  /-- If two tuples with fewer than `κ` entries have the same type, then some automorphism maps the
  first one to the second one. -/
  homogeneous {ι : Type w} (a b : ι → U) : #ι < κ → L.SameType a b →
    ∃ σ : U ≃[L] U, ∀ i, σ (a i) = b i

/-! ### Monster models are the same as in the library

The library defines saturated structures by complete types in a language with new constants for the
parameters. Here every such type is translated into a set of formulas with parameters. -/

/-- A monster model in the sense of `P0054.Challenge` is a monster model in the sense of the
library. -/
theorem IsMonster.toLibrary {L : Language.{u, v}} {U : Type w} [L.Structure U] [Nonempty U]
    {κ : Cardinal.{w}} (h : IsMonster L κ U) : L.IsMonster κ U := by
  classical
  refine ⟨⟨fun {ι} a ha => ?_⟩, fun a b hι hab => h.homogeneous a b hι hab⟩
  let : (constantsOn ι).Structure U := constantsOn.structure a
  intro p
  -- the sentences of `p` as formulas with the variables `ι` for the parameters
  let c (σ : L[[ι]][[Unit]].Sentence) : L.Formula (ι ⊕ Unit) :=
    BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ)
  have hc (σ : L[[ι]][[Unit]].Sentence) (x : Unit → U) : (c σ).Realize (Sum.elim a x) ↔
      σ ∈ (L[[ι]].completeTheory U).typeOf x :=
    BoundedFormula.realize_constantsVarsEquiv.trans Theory.CompleteType.mem_typeOf.symm
  -- the same formulas with parameters from the range of `a`
  let g : ι ⊕ Unit → Fin 1 ⊕ Set.range a := Sum.elim (fun i => .inr ⟨a i, i, rfl⟩) fun _ => .inl 0
  have hg (σ : L[[ι]][[Unit]].Sentence) (x : Fin 1 → U) :
      ((c σ).relabel g).Realize (Sum.elim x fun c => (c : U)) ↔
        σ ∈ (L[[ι]].completeTheory U).typeOf (fun _ : Unit => x 0) := by
    rw [Formula.realize_relabel, ← hc]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    rcases i with i | i <;> rfl
  obtain ⟨x, hx⟩ := h.saturated (Set.range a) ((fun σ => (c σ).relabel g) '' {σ | σ ∈ p})
    (mk_range_le.trans_lt ha) fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨x, hx⟩ := p.exists_forall_mem_typeOf t ht
      refine ⟨fun _ => x (), fun ψ hψ => ?_⟩
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hψ
      exact (hg σ _).2 (hx σ hσ)
  have hx (σ : L[[ι]][[Unit]].Sentence) (hσ : σ ∈ p) :
      σ ∈ (L[[ι]].completeTheory U).typeOf (fun _ : Unit => x 0) :=
    (hg σ x).1 (hx _ ⟨σ, hσ, rfl⟩)
  refine ⟨inferInstance, fun _ => x 0, SetLike.ext fun σ => ⟨fun hσ => ?_, hx σ⟩⟩
  by_contra hn
  exact (Theory.CompleteType.not_mem_iff _ σ).1 (hx _ ((p.not_mem_iff σ).2 hn)) hσ

/-! ### The theorem -/

theorem morleyProduct_isGenericallyStable {L : Language.{u, v}} {U : Type w} [L.Structure U]
    [Nonempty U] {κ : Cardinal.{w}} {M : Set U} {α β : Type} [Finite α] [Finite β]
    {p : L.GlobalType U α} {q : L.GlobalType U β} (hU : IsMonster L κ U) (hκ : ℵ₀ < κ)
    (hM : #M < κ) (hp : p.IsGenericallyStable M) (hq : q.IsGenericallyStable M) :
    (∃! r : L.GlobalType U (α ⊕ β), r.IsMorleyProduct M p q) ∧
      ∀ r : L.GlobalType U (α ⊕ β), r.IsMorleyProduct M p q → r.IsGenericallyStable M :=
  answer hU.toLibrary hκ hM hp hq

end P0054
