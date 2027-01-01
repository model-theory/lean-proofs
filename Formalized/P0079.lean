module

public import Formalized.P0079.Iteration
public import Formalized.P0079.PresentationFamily

/-!
# P0079: an unstable theory whose generic automorphisms are axiomatizable

Let `T` be a complete and model complete theory in a language `L`, and let `T_σ` be the theory of
all models of `T` with a distinguished automorphism `σ`. Its language is `L` with a new function
symbol `σ`. The question is:

If `T_σ` has a model companion, must `T` be stable? There is a second form of the question: if `T`
has the finite cover property, does `T_σ` always fail to have a model companion?

Kikyo and Pillay conjectured that the answer is yes (H. Kikyo and A. Pillay, *The definable
multiplicity property and generic automorphisms*, Ann. Pure Appl. Logic 106 (2000), 263–273; see M.
Hils, *Generic automorphisms and green fields*, J. Lond. Math. Soc. 85 (2012), 223–244, Section
2.1). H. Kikyo and S. Shelah, *The strict order property and generic automorphisms*, J. Symb. Log.
67 (2002), 214–216, attribute the form with the finite cover property to Pillay. By known theorems
the two forms are equivalent: unstable theories have the finite cover property (S. Shelah, Ann.
Math. Logic 3 (1971), 271–362), and `T_σ` has no model companion if `T` is stable and has the finite
cover property (Kudaibergenov). These theorems are not used here, because both forms are refuted
separately.

The answer is no. A. B. Palabıyık has also proved this, in *An unstable theory with an axiomatizable
generic automorphism*,
https://github.com/aliberhanpalabiyik/Axiomatizability-of-generic-automorphisms, 2026, for the
theory of two infinite vector spaces over the field `k` with two elements with a nondegenerate
bilinear pairing. The counterexample in this file was found independently and is similar. It is the
theory `T` of all infinite symplectic spaces over `k`, that is, of all infinite vector spaces over
`k` with a nondegenerate alternating bilinear form `B`. This theory is complete and has quantifier
elimination, and the formula `B x y = 1` has the independence property and the finite cover
property. In particular, `T` is not stable. The models of `T_σ` are the infinite symplectic spaces
with a linear isometry `σ`, and `T_σ` has a model companion.

One can go on: for every `ℓ` the theory `Sₗ` of all infinite symplectic spaces with `ℓ` commuting
automorphisms has a model companion `Tₗ`. Here `T₀` is `T` itself, `T₁` is the model companion of
`T_σ`, and `Tₗ₊₁` is also the model companion of the theory `(Tₗ)_σ`. The theories `Tₗ` are
complete, not stable, and simple; `T₀` is supersimple, and the others are not. So the conjecture is
false even for supersimple theories `T`, and also for simple theories that are not supersimple, and
the two steps "add an automorphism" and "pass to the model companion" can be repeated for ever. More
generally, for every group `Γ` the theory of all infinite symplectic spaces with an action of `Γ` by
automorphisms has a model companion, and this theory is complete, simple and not stable.

## The notions in Lean

* Languages, theories, models and formulas are those of Mathlib. A language has one sort, and it
  has function symbols and relation symbols. `T.IsComplete` means that `T` is satisfiable and that
  every sentence or its negation follows from `T`.
* `L.withAut` is the language `L` with a new symbol for a function of one variable, and `T.withAut`
  is the theory `T_σ`. By `FirstOrder.Language.Theory.model_withAut_iff`, its models are exactly the
  models of `T` in which the new symbol is interpreted by an automorphism. There is no other
  condition on the automorphism.
* `P0079.iterTheory ℓ` is the theory `Sₗ`, defined by recursion: `S₀ = T` and `Sₗ₊₁ = (Sₗ)_σ`. This
  is the theory of `ℓ` commuting automorphisms, because an automorphism of a model of `Sₗ` is an
  automorphism of the symplectic space that commutes with the `ℓ` given ones.
* There is a direct form, too: `L.withAuts I` is the language `L` with a new symbol `σᵢ` for a
  function of one variable for every `i : I`, and `T.withCommAuts I` is the theory of all models of
  `T` in which these symbols are interpreted by automorphisms that commute with each other
  (`FirstOrder.Language.Theory.model_withCommAuts_iff`). `T.withAction Γ` is the theory of all
  models of `T` with an action of the group `Γ` by automorphisms
  (`FirstOrder.Language.Theory.model_withAction_iff`).
* `T.IsModelComplete` means that every embedding between models of `T` is elementary.
* `S.IsModelCompanion T` means that `S` is model complete, that every model of `T` embeds into a
  model of `S`, and that every model of `S` embeds into a model of `T`. All theories with this
  property have the same models (`FirstOrder.Language.Theory.IsModelCompanion.model_iff`).
* `T.IsStable` means that no formula `φ(x; y)`, where `x` and `y` are finite tuples of variables,
  has the order property in `T`: there are no tuples `aᵢ` and `bⱼ` for `i, j ∈ ℕ` in a model of `T`
  such that `φ(aᵢ; bⱼ)` holds if and only if `i < j`.
* `T.IsNIP` and `T.IsNFCP` mean that no formula has the independence property, or the finite cover
  property, in `T`. The definitions are in `Formalized.Common.IndependenceProperty` and
  `Formalized.Common.DividingLines`.
* `T.IsSimple` means that no formula has the tree property in `T`. `T.IsSupersimple` means that `T`
  is simple and that, for every finite tuple `a` and every set `B` in a model of `T`, there is a
  finite subset `A` of `B` such that the type of `a` over `B` does not fork over `A`. The
  definitions are in `Formalized.Common.Forking` and `Formalized.Common.Supersimple`.

The models in these definitions are taken from the universe of the language, here `Type`. By the
Löwenheim–Skolem theorem, this is no restriction. For example, every embedding between models of a
model complete theory is elementary, whatever the universes of the models are
(`FirstOrder.Language.Theory.IsModelComplete.realize_embedding`).

The counterexample `T` is `P0079.sympTheory`. Its language has a constant `0`, a function symbol `+`
and a relation symbol for the set of all pairs `(x, y)` with `B x y = 1`.

## Main results

* `P0079.exists_unstable_theory_with_model_companion`: the counterexample.
* `P0079.not_kikyo_pillay_conjecture`: the conjecture is false.
* `P0079.not_kikyo_pillay_conjecture_fcp`: the form with the finite cover property is false.
* `P0079.exists_iterated_model_companions`: the theories `Tₗ` and their properties.
* `P0079.not_kikyo_pillay_conjecture_supersimple`, `P0079.not_kikyo_pillay_conjecture_simple`: the
  conjecture is false for supersimple theories, and for simple theories that are not supersimple.
* `P0079.exists_companion_of_commuting_automorphisms`: the direct form of the theorem for `ℓ`
  commuting automorphisms. `P0079.exists_companion_withCommAuts` and
  `P0079.exists_companion_withAction` are the statements for any set of commuting automorphisms, and
  for the actions of an arbitrary group.
* `P0079.model_sympTheory_iff`: the models of `T`.
* `P0079.hasQuantifierElimination_sympTheory`: `T` has quantifier elimination.
* `P0079.Presentation.model_companion_iff`: the models of the model companions. They are the
  infinite symplectic spaces with an action of the group by isometries that satisfy two axiom
  schemes. Scheme (D): a finite system of linear equations with coefficients in the group algebra
  has a solution unless it is refuted by a solution of the adjoint homogeneous system. Scheme (O):
  if a finite system of homogeneous linear equations and of conditions on the values of the form at
  homogeneous linear expressions has a solution in some space, then it has a solution that is
  orthogonal to any given finite set.

## The proof

Everything is proved for the theory of all infinite nondegenerate spaces over `k` with an action of
an arbitrary group `G` by isometries. For `T_σ` the group is the group of integers, and for `Sₗ` it
is the group `ℤˡ`. The proof is divided into the following files.

* `Formalized.P0079.Theory`: the theory `T`.
* `Formalized.P0079.Action`: spaces with an alternating form and an action of `G`, and the two
  schemes.
* `Formalized.P0079.ActionSolve`: a finite system of equations and conditions with parameters in a
  space with (D) and (O) that has a solution in a larger space has a solution in the space.
* `Formalized.P0079.ActionExtension`: every space embeds into an infinite nondegenerate space with
  (D) and (O).
* `Formalized.P0079.Presentation`: the languages and theories. `P0079.Presentation G L` consists of
  the names of the symbols of the language `L` and a theory whose models are the spaces with an
  action of `G`.
* `Formalized.P0079.PresentationCompanion`: the model companion for the group `G`.
* `Formalized.P0079.ActionCopies`, `Formalized.P0079.PresentationSimple`: it is simple.
* `Formalized.P0079.PresentationSupersimple`: it is supersimple if `G` is trivial.
* `Formalized.P0079.PresentationNotSupersimple`: it is not supersimple if there is a homomorphism
  from `G` onto the group of integers.
* `Formalized.P0079.PresentationStep`: the passage from `G` to `G × ℤ`, that is, from `T` to `T_σ`.
* `Formalized.P0079.Iteration`: the theories `Tₗ`.
* `Formalized.P0079.PresentationFamily`: groups with generators and relations, for the direct forms.

The main theorems are those of the paper *Unstable theories whose generic automorphisms are
axiomatizable*, which also treats the actions of an arbitrary group. Let `T_G` be the theory of all
infinite symplectic spaces over `k` with an action of the group `G` by automorphisms. The proof
follows the paper, with these differences.

* Scheme (O) is stated here for finitely many conditions `B (ℓ(u)) (r(u)) = γ` at linear
  expressions. The paper prescribes the Gram matrix of `u`. The two forms are equivalent. In the
  main step the paper uses (O) once, for the difference of two Gram matrices. Here it is used twice,
  once for each of them.
* The paper shows that the models of the model companion are exactly the existentially closed models
  of `T_G`, and it uses unions of chains to get such models and to prove model completeness. Here
  existentially closed models and chains are not used. The extension that satisfies (D) and (O) is
  written down in one step, as in Section 6.3 of the paper: it is the sum of `V × V*`, where `V*` is
  the dual space of `V`, and a space that does not depend on `V`. Model completeness follows from
  Robinson's test.
* The sentences for the two schemes are not written down as formulas. The axioms of the model
  companion are those of `T_G` and all sentences that express an instance of (D) or (O) in the
  models of `T_G`, and `P0079.Presentation.exists_sentence_instanceD` and
  `P0079.Presentation.exists_sentence_instanceO` show that there is such a sentence for every
  instance.
* Both proofs that the model companion is simple use the same lemma on common solutions (Lemma 7.2
  of the paper, `P0079.FormAction.exists_common_solution`). The paper then excludes the tree
  property with the cosets of finitely many subspaces. Here this is done with tuples of the same
  type.
* To see that `T` is supersimple, the paper shows that types do not divide over suitable finite
  sets, and it quotes that dividing and forking are the same in simple theories. Here an amalgam of
  two models shows directly that these types do not fork.
* If `G` can be mapped onto the group of integers, then the model companion is not supersimple. The
  paper shows this with a decreasing sequence of definable subspaces in a saturated model. Here it
  is shown with an explicit space, whose elements are sequences of power series.

These statements of the paper are not formalized: `T` is countably categorical and has SU-rank `1`
(Propositions 2.3 and 7.4); if `G` is abelian and finitely generated, then the model companion of
`T_G` is decidable (Proposition 6.6); `T_σ` does not have the amalgamation property, not even after
constants have been added to the language (Proposition 8.1); and the model companion of `T_G` is
supersimple if and only if `G` is finite with cyclic Sylow 2-subgroups (Proposition 9.1), of which
only the two cases above are proved here.
-/

@[expose] public section

namespace P0079

open FirstOrder Language

/-- The language of the counterexample has only three symbols. -/
instance : Finite sympLanguage.Symbols := by
  have h₁ : Finite (Σ n, sympLanguage.Functions n) :=
    Finite.of_surjective (fun b : Bool => if b then ⟨0, .zero⟩ else ⟨2, .add⟩) (by
      rintro ⟨_, _ | _⟩
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩])
  have h₂ : Finite (Σ n, sympLanguage.Relations n) :=
    Finite.of_surjective (fun _ : Unit => ⟨2, .one⟩) (by
      rintro ⟨_, _ | _⟩
      exact ⟨(), rfl⟩)
  exact inferInstanceAs
    (Finite ((Σ n, sympLanguage.Functions n) ⊕ Σ n, sympLanguage.Relations n))

/-- **The counterexample.** There is a complete theory `T` in a finite language such that the theory
`T_σ` of all models of `T` with a distinguished automorphism has a model companion, although `T` is
not stable. Moreover, `T` has quantifier elimination, and so it is model complete, all its models
are infinite, and it has the independence property and the finite cover property. -/
theorem exists_unstable_theory_with_model_companion :
    ∃ (L : Language.{0, 0}) (T : L.Theory), Finite L.Symbols ∧ T.IsComplete ∧
      Theory.HasQuantifierElimination.{0} T ∧ T.IsModelComplete ∧
      (∀ (M : Type) [L.Structure M], M ⊨ T → Infinite M) ∧
      ¬ T.IsStable ∧ ¬ T.IsNIP ∧ ¬ T.IsNFCP ∧
      ∃ S : L.withAut.Theory, S.IsModelCompanion T.withAut :=
  ⟨sympLanguage, sympTheory, inferInstance, isComplete_sympTheory,
    hasQuantifierElimination_sympTheory, isModelComplete_sympTheory,
    fun _ _ hM => (model_sympTheory_iff.1 hM).choose_spec.choose_spec.choose_spec.2.2.2,
    not_isStable_sympTheory, not_isNIP_sympTheory, not_isNFCP_sympTheory, iterCompanion 1,
    isModelCompanion_iterCompanion 1⟩

/-- **The conjecture of Kikyo and Pillay is false**: it is not true that every complete and model
complete theory `T` for which `T_σ` has a model companion is stable. -/
theorem not_kikyo_pillay_conjecture :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsModelComplete →
      (∃ S : L.withAut.Theory, S.IsModelCompanion T.withAut) → T.IsStable := by
  intro h
  obtain ⟨L, T, -, hT, -, hT', -, hs, -, -, hS⟩ := exists_unstable_theory_with_model_companion
  exact hs (h L T hT hT' hS)

/-- **The conjecture in the form with the finite cover property is false**: it is not true that for
every complete and model complete theory `T` with the finite cover property the theory `T_σ` has no
model companion. -/
theorem not_kikyo_pillay_conjecture_fcp :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsModelComplete → ¬ T.IsNFCP →
      ¬ ∃ S : L.withAut.Theory, S.IsModelCompanion T.withAut := by
  intro h
  obtain ⟨L, T, -, hT, -, hT', -, -, -, hf, hS⟩ := exists_unstable_theory_with_model_companion
  exact h L T hT hT' hf hS

/-- **Adding automorphisms again and again.** Let `T₀` be the theory of all infinite symplectic
spaces over the field with two elements. There are theories `T₁, T₂, …` such that, for every `ℓ`,
the theory `Tₗ₊₁` is a model companion of the theory `(Tₗ)_σ` of all models of `Tₗ` with a
distinguished automorphism. Moreover, `Tₗ` is a model companion of the theory `Sₗ` of all infinite
symplectic spaces with `ℓ` commuting automorphisms, it is complete, model complete, not stable and
simple, and it is supersimple if and only if `ℓ = 0`. -/
theorem exists_iterated_model_companions :
    ∃ T : ∀ ℓ, (iterLanguage ℓ).Theory, T 0 = sympTheory ∧ ∀ ℓ,
      (T (ℓ + 1)).IsModelCompanion (T ℓ).withAut ∧ (T ℓ).IsModelCompanion (iterTheory ℓ) ∧
      (T ℓ).IsComplete ∧ (T ℓ).IsModelComplete ∧ ¬ (T ℓ).IsStable ∧ (T ℓ).IsSimple ∧
      ((T ℓ).IsSupersimple ↔ ℓ = 0) :=
  ⟨iterCompanion, rfl, fun ℓ => ⟨isModelCompanion_iterCompanion_succ ℓ,
    isModelCompanion_iterCompanion ℓ, isComplete_iterCompanion ℓ, isModelComplete_iterCompanion ℓ,
    not_isStable_iterCompanion ℓ, isSimple_iterCompanion ℓ, isSupersimple_iterCompanion_iff⟩⟩

/-- **The conjecture of Kikyo and Pillay is false for supersimple theories.** -/
theorem not_kikyo_pillay_conjecture_supersimple :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsModelComplete →
      T.IsSupersimple → (∃ S : L.withAut.Theory, S.IsModelCompanion T.withAut) → T.IsStable :=
  fun h => not_isStable_iterCompanion 0 <|
    h _ _ (isComplete_iterCompanion 0) (isModelComplete_iterCompanion 0)
      (isSupersimple_iterCompanion_iff.2 rfl) ⟨_, isModelCompanion_iterCompanion_succ 0⟩

/-- **The conjecture of Kikyo and Pillay is false for simple theories that are not supersimple.** -/
theorem not_kikyo_pillay_conjecture_simple :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsModelComplete →
      T.IsSimple → ¬ T.IsSupersimple →
        (∃ S : L.withAut.Theory, S.IsModelCompanion T.withAut) → T.IsStable :=
  fun h => not_isStable_iterCompanion 1 <|
    h _ _ (isComplete_iterCompanion 1) (isModelComplete_iterCompanion 1) (isSimple_iterCompanion 1)
      (fun h' => one_ne_zero (isSupersimple_iterCompanion_iff.1 h'))
      ⟨_, isModelCompanion_iterCompanion_succ 1⟩

/-- **Commuting automorphisms.** For every `ℓ`, the theory of all infinite symplectic spaces over
the field with two elements with `ℓ` commuting automorphisms, in the language with `ℓ` function
symbols for them, has a model companion. It is complete, simple and not stable, and it is
supersimple if and only if `ℓ = 0`. -/
theorem exists_companion_of_commuting_automorphisms (ℓ : ℕ) :
    ∃ S : (sympLanguage.withAuts (Fin ℓ)).Theory,
      S.IsModelCompanion (sympTheory.withCommAuts (Fin ℓ)) ∧ S.IsComplete ∧ S.IsSimple ∧
        ¬ S.IsStable ∧ (S.IsSupersimple ↔ ℓ = 0) := by
  obtain ⟨S, h₁, h₂, h₃, h₄, h₅⟩ := exists_companion_withCommAuts (Fin ℓ)
  refine ⟨S, h₁, h₂, h₃, h₄, h₅.trans ⟨fun h => ?_, fun h => h ▸ inferInstance⟩⟩
  by_contra hℓ
  exact h.false ⟨0, Nat.pos_of_ne_zero hℓ⟩

end P0079
