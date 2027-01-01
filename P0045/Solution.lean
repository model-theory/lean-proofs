module

public import Formalized.P0045

/-!
# Invariant types with the same Morley sequences need not be compatible in NTP₂ theories

The theorems of `P0045.Challenge` with their proofs. This file has three parts: the two definitions
of `P0045.Challenge` that are written for that file, word for word; a proof that monster models are
the same there and in the library; and the theorems, which are proved in `Formalized.P0045`. The
other definitions of `P0045.Challenge` are those of the library, in `Formalized.Common.SameType`,
`Formalized.Common.Forking`, `Formalized.Common.InvariantTypes`,
`Formalized.Common.FinitelySatisfiableTypes` and `Formalized.P0045.Criterion`. The comparison of the
two files checks that they are the same.
-/

@[expose] public section

open Cardinal

universe u v w u₁

namespace P0045

open FirstOrder FirstOrder.Language
open scoped HahnSeries

variable {L : Language.{u, v}} {U : Type w} [L.Structure U]

/-! ### The definitions of `P0045.Challenge` -/

/-- The structure `U` is a **monster model** for the cardinal `κ`: it is `κ`-saturated and strongly
`κ`-homogeneous. (P. Simon, *A guide to NIP theories*, Section 1.1.) -/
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

/-- The theory of the field `K` in the language of rings: the set of all sentences that are true in
`K`. The symbols `+`, `·`, `-`, `0`, `1` have their usual meaning (`compatibleRingOfRing`). -/
noncomputable def fieldTheory (K : Type u) [Field K] : Language.ring.Theory :=
  letI := Ring.compatibleRingOfRing K
  Language.ring.completeTheory K

/-! ### Monster models are the same as in the library

The library defines saturated structures by complete types in a language with new constants for the
parameters. Here every such type is translated into a set of formulas with parameters. -/

variable {κ : Cardinal.{w}}

/-- A monster model in the sense of `P0045.Challenge` is a monster model in the sense of the
library. -/
theorem IsMonster.toLibrary [Nonempty U] (h : IsMonster L κ U) : L.IsMonster κ U := by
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

/-- A monster model in the sense of the library is a monster model in the sense of
`P0045.Challenge`. -/
theorem IsMonster.ofLibrary (hκ : ℵ₀ ≤ κ) (h : L.IsMonster κ U) : IsMonster L κ U := by
  classical
  refine ⟨fun A S hA hS => ?_, fun a b hι hab => h.exists_equiv a b hι hab⟩
  obtain ⟨x, hx⟩ := h.isSaturated.exists_realize_of_small hκ (lift_lt.2 hA)
    (lift_mk_lt_of_finite (ι := Fin 1) hκ) (fun c : A => (c : U))
    ((fun φ => φ.relabel Sum.swap) '' S) fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨x, hx⟩ := hS t ht
      refine ⟨x, fun ψ hψ => ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hψ
      rw [Formula.realize_relabel, Sum.elim_swap]
      exact hx φ hφ
  refine ⟨x, fun φ hφ => ?_⟩
  have := hx _ ⟨φ, hφ, rfl⟩
  rwa [Formula.realize_relabel, Sum.elim_swap] at this

/-! ### The theorems -/

theorem exists_not_compatible :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNTP2 ∧
      ∀ κ : Cardinal.{0}, ℵ₀ < κ → (∃ U : T.ModelType.{0, 0, 0}, IsMonster L κ U) ∧
        ∀ U : T.ModelType.{0, 0, 0}, IsMonster L κ U →
          ∃ (M : L.ElementarySubstructure U) (p q : L.GlobalType U (Fin 1)), Countable M ∧
            p.IsInvariant (M : Set U) ∧ q.IsInvariant (M : Set U) ∧
            SameMorleySequences (M : Set U) p q ∧ ¬ p.Compatible κ (M : Set U) q := by
  obtain ⟨L, T, hL, hT, hT', h⟩ := question_2_6
  refine ⟨L, T, hL, hT, hT', fun κ hκ => ?_⟩
  obtain ⟨⟨U, hU⟩, h⟩ := h κ hκ
  refine ⟨⟨U, .ofLibrary hκ.le hU⟩, fun U hU => ?_⟩
  obtain ⟨M, p, q, hM, hp, hq, hp', hq', hpq, hc⟩ := h U hU.toLibrary
  exact ⟨M, p, q, hM, hp, hq, ⟨hp', hq', hpq⟩, hc⟩

theorem exists_forks_for_all_conjugates :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNTP2 ∧
      ∀ (κ : Cardinal.{0}) (U : T.ModelType.{0, 0, 0}), ℵ₀ < κ → IsMonster L κ U →
        ∃ (M : L.ElementarySubstructure U) (p q : L.GlobalType U (Fin 1)), Countable M ∧
          p.IsInvariant (M : Set U) ∧ q.IsInvariant (M : Set U) ∧
          SameMorleySequences (M : Set U) p q ∧
          ∃ B C : Set U, (M : Set U) ⊆ B ∧ (M : Set U) ⊆ C ∧ B.Countable ∧ C.Countable ∧
            ¬ L.TypeForks (fun b : B => (b : U)) C (M : Set U) ∧
            ∀ f : B → U, L.SameTypeOver (M : Set U) (fun b : B => (b : U)) f →
              ∀ a, p.Realizes (Set.range f) a → q.Realizes C a →
                L.TypeForks a (Set.range f ∪ C) (M : Set U) := by
  obtain ⟨L, T, hL, hT, hT', h⟩ := main
  refine ⟨L, T, hL, hT, hT', fun κ U hκ hU => ?_⟩
  obtain ⟨M, p, q, hM, hp, hq, hp', hq', hpq, h⟩ := h κ U hκ hU.toLibrary.isSaturated
  exact ⟨M, p, q, hM, hp, hq, ⟨hp', hq', hpq⟩, h⟩

/-- A theorem on saturated models gives the same theorem on monster models, with the existence of
monster models and the last sentence of the main theorem. -/
theorem exists_monster_and_forall {L : Language.{0, 0}} {T : L.Theory} (hT : T.IsSatisfiable)
    (h : ∀ (κ : Cardinal.{0}) (U : T.ModelType.{0, 0, 0}), ℵ₀ < κ → L.IsSaturated κ U →
      ∃ (M : L.ElementarySubstructure U) (p q : L.GlobalType U (Fin 1)), Countable M ∧
        IsCounterexample M p q) {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) :
    (∃ U : T.ModelType.{0, 0, 0}, IsMonster L κ U) ∧
      ∀ U : T.ModelType.{0, 0, 0}, IsMonster L κ U →
        ∃ (M : L.ElementarySubstructure U) (p q : L.GlobalType U (Fin 1)), Countable M ∧
          IsCounterexample M p q ∧ ¬ p.Compatible κ (M : Set U) q := by
  obtain ⟨U, hU⟩ := hT.exists_isMonster κ
  refine ⟨⟨U, .ofLibrary hκ.le hU⟩, fun U hU => ?_⟩
  obtain ⟨M, p, q, hM, hpq⟩ := h κ U hκ hU.toLibrary.isSaturated
  exact ⟨M, p, q, hM, hpq, hpq.not_compatible hκ⟩

theorem exists_counterexample_ultrametric :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNTP2 ∧
      ∀ κ : Cardinal.{0}, ℵ₀ < κ → (∃ U : T.ModelType.{0, 0, 0}, IsMonster L κ U) ∧
        ∀ U : T.ModelType.{0, 0, 0}, IsMonster L κ U →
          ∃ (M : L.ElementarySubstructure U) (p q : L.GlobalType U (Fin 1)), Countable M ∧
            IsCounterexample M p q ∧ ¬ p.Compatible κ (M : Set U) q := by
  obtain ⟨hL, hT, hT', h⟩ := main_ultrametric
  exact ⟨lang, T, hL, hT, hT', fun κ hκ => exists_monster_and_forall hT.1 h hκ⟩

theorem exists_counterexample_hahnSeries (F : Type u) [Field F] [Finite F] :
    (fieldTheory F⟦ℚ⟧).IsComplete ∧ (fieldTheory F⟦ℚ⟧).IsNTP2 ∧
      ∀ κ : Cardinal.{0}, ℵ₀ < κ →
        (∃ U : (fieldTheory F⟦ℚ⟧).ModelType.{0, 0, 0}, IsMonster Language.ring κ U) ∧
        ∀ U : (fieldTheory F⟦ℚ⟧).ModelType.{0, 0, 0}, IsMonster Language.ring κ U →
          ∃ (M : Language.ring.ElementarySubstructure U)
            (p q : Language.ring.GlobalType U (Fin 1)), Countable M ∧
            IsCounterexample M p q ∧ ¬ p.Compatible κ (M : Set U) q := by
  let := Ring.compatibleRingOfRing F⟦ℚ⟧
  obtain ⟨hT, hT', h⟩ := main_hahnField F
  exact ⟨hT, hT', fun κ hκ => exists_monster_and_forall hT.1 h hκ⟩

end P0045
