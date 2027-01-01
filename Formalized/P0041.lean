module

public import Formalized.P0041.OneBased
public import Formalized.Common.Forking
public import Mathlib.SetTheory.Cardinal.Continuum
import Formalized.Common.Rounded.Circle
import Formalized.Common.Rounded.Simple
import Mathlib.Analysis.Real.Cardinality

/-!
# P0041: a simple 1-based theory that does not eliminate hyperimaginaries

A hyperimaginary is the class `a_E` of a tuple `a` modulo an equivalence relation `E` that is
type-definable without parameters. It is eliminable if it is interdefinable with a sequence of
imaginaries. A simple theory is 1-based if any two small sets `A` and `B` of hyperimaginaries are
independent over `bdd(A) ∩ bdd(B)`. Here `bdd(A)` consists of all hyperimaginaries that have only a
small number of conjugates over `A`. The questions are:

1. Does every simple theory eliminate hyperimaginaries?
2. Does every simple 1-based theory eliminate hyperimaginaries?

Both are stated in D. Palacín and F. O. Wagner, *Elimination of hyperimaginaries and stable
independence in simple CM-trivial theories*, Notre Dame J. Form. Log. 54 (2013), 541–551, Section 1.
The first one is already in E. Casanovas and F. O. Wagner, *The free roots of the complete graph*,
Proc. Amer. Math. Soc. 132 (2004), 1543–1548, on page 1544.

The answer to both questions is no. A. Chernikov has also proved this, in *A simple theory without
elimination of hyperimaginaries*, preprint, 2026, arXiv:2612.21280v1. The counterexample in this
file is that of the paper *A simple 1-based theory that does not eliminate hyperimaginaries*, which
was found independently and is similar.

Every element of a model has a *position* on the circle `ℝ/ℤ`. The positions are not part of the
language. For every `k`, the language only has relations that give the difference of the positions
of two elements with an error of at most `1 / 2 ^ (k + 5)`. Therefore the relation `E` of having the
same position is type-definable. But a single formula cannot distinguish equal positions from
positions that are very close to each other. The language also has unary functions, and a slightly
larger error is allowed between an element `x` and its values under these functions. The theory `T`
is the model completion of the class of all these structures. In Lean it is `Rounded.circle.theory`.

If the circle is replaced by the line, then the theory is still simple, and forking and
thorn-forking are different in it. This answers another question, on which there is a file of its
own: `Formalized.P0041.Thorn`.

## The notions in Lean

* Languages, theories, models and formulas are those of Mathlib. `T.IsComplete` means that `T` is
  satisfiable and that every sentence or its negation follows from `T`. `T.IsSimple` means that no
  formula `φ(x; y)`, where `x` and `y` are finite tuples of variables, has the tree property in a
  model of `T` (`Formalized.Common.Forking`).
* `L.IsMonster κ 𝕄` means that the structure `𝕄` is `κ`-saturated and strongly `κ`-homogeneous. The
  monster models in this file have the universe `Type 1`. The cardinal `κ` is `univ.{0, 1}`, which
  is the number of cardinals in the universe `Type`; it is inaccessible. "Small" means "in bijection
  with a type in `Type`", which is the same as "with fewer than `κ` elements"
  (`Cardinal.small_iff_mk_lt_univ`). Every theory with infinite models has such a monster model
  (`FirstOrder.Language.Theory.exists_isMonster_univ`).
* `Hyperimaginary L 𝕄` is the type of all classes of tuples of small length modulo equivalence
  relations that are type-definable without parameters. `e.IsImaginary` means that the tuple is
  finite and that the relation is definable by one formula. `e.IsEliminable` means that there is a
  small sequence of imaginaries such that the same automorphisms of `𝕄` fix `e` and all members of
  the sequence. `T.EliminatesHyperimaginaries` means that all hyperimaginaries in the monster models
  of `T` are eliminable.
* `Independent A S B` means that the type of `A` over `S ∪ B` does not fork over `S`, for sets of
  hyperimaginaries. `T.IsOneBased` means that `Independent A (bdd A ∩ bdd B) B` holds for all small
  sets `A` and `B` of hyperimaginaries in the monster models of `T`.

The last definitions are in `Formalized.Common.Hyperimaginary`. They are expressed by means of
automorphisms. If `A` is a small set of elements, then they give the textbook definition of forking,
also for `S = bdd A ∩ bdd B`. This is proved in `Formalized.Common.Hyperimaginary.Forking`, see
`FirstOrder.Language.IsMonster.independent_iff_not_forksOver_of_subset_bdd`. For sets `A` of
hyperimaginaries see the explanation in `Formalized.Common.Hyperimaginary`.

## Main results

* `P0041.exists_isSimple_isOneBased_not_isEliminable`: the counterexample. The theory is complete
  and has quantifier elimination, its language is countable, and it is simple and 1-based. The
  relation `E` is a relation between single elements, it has as many classes as there are real
  numbers, and none of the classes is eliminable.
* `P0041.not_forall_isSimple_eliminatesHyperimaginaries`: the answer to the first question.
* `P0041.not_forall_isOneBased_eliminatesHyperimaginaries`: the answer to the second question.

## The proof

The structures with rounded positions are studied in `Formalized.Common.Rounded`, where the
positions may lie on a circle or on a line. `Formalized.Common.Rounded.Theory` contains quantifier
elimination and completeness, and `Formalized.Common.Rounded.Simple` contains the proof that the
theory is simple. The general construction of model completions, in
`Formalized.Common.ModelCompanion`, is taken in part from the project compact-lascar by A.
Chernikov; see the references there. The other parts of the proof are in the following files.

* `Formalized.Common.Hyperimaginary.TypeDefinable`, `Formalized.Common.Hyperimaginary.Orbits`:
  compactness and conjugates in monster models.
* `Formalized.P0041.Basic`: free extensions, the only construction of automorphisms that is needed
  for the next two files.
* `Formalized.P0041.NotEliminable`: the classes of `E` are not eliminable.
* `Formalized.P0041.Free`: supports of hyperimaginaries.
* `Formalized.Common.Coherence`, `Formalized.P0041.Constant`: indiscernible sequences and gluing.
* `Formalized.P0041.OneBased`: the theory is 1-based.

There are the following differences to the paper.

* The paper determines which types divide. It follows that dividing has local character, and that
  the theory is simple. Here it is proved directly that no formula has the tree property.
* The paper uses the general theory of nonforking for hyperimaginaries in simple theories in order
  to show that the theory is 1-based. Here this is derived from the definition of forking. For small
  sets `A` and `B` of hyperimaginaries there are small sets `S` and `Q` of elements that are closed
  under the functions, such that `S ⊆ bdd(A)` and `Q ⊆ bdd(B)`, and such that `A` and `B` are fixed
  by the automorphisms that preserve the positions and fix `S`, or `Q`, respectively. It turns out
  that `bdd(A) ∩ bdd(B)` is interdefinable with `S ∩ Q` together with the position of one element.
  Now let `B' ⊇ B` be a larger small set, with a support `Q' ⊇ Q`. First `S` is moved over `B` such
  that it meets `Q'` only in `S ∩ Q`. An indiscernible sequence of copies of `B'` is given by a
  coherent sequence of automorphisms. Therefore the structures on `S` and on the copies of `Q'` can
  be glued together.
* The paper derives from quantifier elimination that the classes of `E` are not eliminable. Here the
  argument is that an imaginary that is fixed by all automorphisms that preserve the positions has
  only finitely many conjugates, and that a divisible group like the circle has no proper subgroup
  of finite index. The preprint of Chernikov also uses that the circle is divisible.
-/

@[expose] public section

namespace P0041

open Cardinal FirstOrder Language

/-- The circle is a divisible group. -/
private theorem exists_nsmul_eq (n : ℕ) (hn : n ≠ 0) (s : UnitAddCircle) :
    ∃ t : UnitAddCircle, n • t = s := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective s
  refine ⟨((a / n : ℝ) : UnitAddCircle), ?_⟩
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ a (Nat.cast_ne_zero.2 hn)]

/-- The circle has as many elements as there are real numbers. -/
private theorem mk_unitAddCircle : #UnitAddCircle = 𝔠 := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  exact (mk_congr (AddCircle.equivIco 1 0)).trans (mk_Ico_real (by simp))

/-- In a monster model all elements of the group of positions occur as positions. So the relation
"`x` and `y` have the same position" has as many classes as there are positions. -/
theorem mk_quotient_posSort {P : Type} [NormedAddCommGroup P] [ProperSpace P] {G : ℕ → Type}
    [∀ k, AddCommGroup (G k)] {R : Rounded.Rounding P G} {𝕄 : Type 1} [R.lang.Structure 𝕄]
    [Nonempty 𝕄] [𝕄 ⊨ R.theory] {F : R.Frame 𝕄} (hF : IsBig F) :
    #(Quotient (posSort hF).rel) = lift.{1} #P := by
  have hsurj : Function.Surjective fun x : Unit → 𝕄 => F.pos (x ()) := fun s => by
    obtain ⟨a⟩ := ‹Nonempty 𝕄›
    obtain ⟨σ, hσ⟩ := exists_translation hF (s - F.pos a)
    exact ⟨fun _ => σ a, (hσ a).trans (add_sub_cancel _ _)⟩
  have h := lift_mk_eq'.2 ⟨Setoid.quotientKerEquivOfSurjective _ hsurj⟩
  rwa [lift_uzero] at h

/-- **The counterexample.** There is a complete theory `T` in a countable language that has
quantifier elimination and that is simple and 1-based. It has infinite monster models. In every
monster model there is an equivalence relation `E` on single elements, type-definable without
parameters, that has as many classes as there are real numbers, and for each element `a` the
hyperimaginary `a_E` is not eliminable. -/
theorem exists_isSimple_isOneBased_not_isEliminable :
    ∃ (L : Language.{0, 0}) (T : L.Theory), Countable L.Symbols ∧ T.IsComplete ∧
      Theory.HasQuantifierElimination.{0} T ∧ T.IsSimple ∧ T.IsOneBased ∧
      (∃ 𝕄 : Theory.ModelType.{0, 0, 1} T, Infinite 𝕄 ∧ L.IsMonster univ.{0, 1} 𝕄) ∧
      ∀ 𝕄 : Theory.ModelType.{0, 0, 1} T, L.IsMonster univ.{0, 1} 𝕄 →
        ∃ E : HyperSort.{0, 0, 1, 0} L 𝕄, Nonempty (Unique E.Index) ∧ #(Quotient E.rel) = 𝔠 ∧
          ∀ a : E.Index → 𝕄, ¬(Hyperimaginary.of E a).IsEliminable := by
  have h (𝕄 : Theory.ModelType.{0, 0, 1} Rounded.circle.theory)
      (h𝕄 : Rounded.circle.lang.IsMonster univ.{0, 1} 𝕄) :
      ∃ F : Rounded.circle.Frame 𝕄, IsBig F := by
    obtain ⟨F, hF⟩ := Rounded.circle.isRounded_of_model 𝕄
    exact ⟨F, trivial, hF, h𝕄⟩
  refine ⟨Rounded.circle.lang, Rounded.circle.theory, inferInstance,
    Rounded.circle.isComplete_theory, Rounded.circle.hasQuantifierElimination_theory,
    Rounded.circle.isSimple_theory, fun 𝕄 h𝕄 => ?_, ?_, fun 𝕄 h𝕄 => ?_⟩
  · obtain ⟨F, hF⟩ := h 𝕄 h𝕄
    exact isOneBased hF
  · obtain ⟨M, _, hM, _⟩ := Rounded.circle.exists_infinite_model
    have : Infinite (Theory.ModelType.of Rounded.circle.theory M) := hM
    exact Theory.exists_isMonster_univ (.of Rounded.circle.theory M)
  · obtain ⟨F, hF⟩ := h 𝕄 h𝕄
    exact ⟨posSort hF, ⟨inferInstanceAs (Unique Unit)⟩,
      (mk_quotient_posSort hF).trans (by rw [mk_unitAddCircle, lift_continuum]),
      fun a => not_isEliminable_posClass hF exists_nsmul_eq (a ())⟩

/-- **The answer to the first question is no**: not every simple theory eliminates
hyperimaginaries. -/
theorem not_forall_isSimple_eliminatesHyperimaginaries :
    ¬∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsSimple →
      T.EliminatesHyperimaginaries := fun h => by
  obtain ⟨L, T, -, hT, -, hs, -, ⟨𝕄, -, h𝕄⟩, he⟩ := exists_isSimple_isOneBased_not_isEliminable
  obtain ⟨E, -, -, hE⟩ := he 𝕄 h𝕄
  exact hE (fun _ => Classical.arbitrary 𝕄) (h L T hT hs 𝕄 h𝕄 _)

/-- **The answer to the second question is no**: not every simple 1-based theory eliminates
hyperimaginaries. -/
theorem not_forall_isOneBased_eliminatesHyperimaginaries :
    ¬∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsSimple → T.IsOneBased →
      T.EliminatesHyperimaginaries := fun h => by
  obtain ⟨L, T, -, hT, -, hs, hb, ⟨𝕄, -, h𝕄⟩, he⟩ := exists_isSimple_isOneBased_not_isEliminable
  obtain ⟨E, -, -, hE⟩ := he 𝕄 h𝕄
  exact hE (fun _ => Classical.arbitrary 𝕄) (h L T hT hs hb 𝕄 h𝕄 _)

end P0041
