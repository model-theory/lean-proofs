module

public import Formalized.Common.Monster
public import Formalized.P0045.HahnField
public import Formalized.P0045.Ultrametric

/-!
# P0045: invariant types with the same Morley sequences need not be compatible in NTP₂ theories

Let `T` be an NTP₂ theory, let `M` be a model of `T`, and let `p(x)` and `q(x)` be global
`M`-invariant types. They are *compatible* over `M` if the following holds for all small sets `B`
and `C` that contain `M`. Whenever `B'` has the same type as `B` over `M` and is independent from
`C` over `M`, some realization of `p|_{B'} ∪ q|_C` is independent from `B' ∪ C` over `M`. Here
independence is non-forking.

Suppose that the Morley sequences of `p` and of `q` have the same type over `M`. Must `p` and `q` be
compatible over `M`? This is Question 2.6 of P. Simon, *On amalgamation in NTP₂ theories and
generically simple generics*, Notre Dame J. Formal Logic 61 (2020), arXiv:1708.00182. The notion of
compatibility is Definition 2.5 there. Simon remarks that the answer is yes for simple theories and
for NIP theories.

In general the answer is no. The paper on P0045, *Invariant types with the same Morley sequences
need not be compatible in NTP₂ theories*, has two counterexamples, and both are proved here.

* **The theory of the generic coloured ultrametric spaces.** Such a space has a linear order of
  heights and a set of points. For every height `t` the points are divided into balls of height `t`,
  and every ball is red or not red. Remove one point `z` from a countable model and call the rest
  `M`. Both types `p` and `q` say that `x` is a height directly above all heights of `M`. By `p`,
  the ball of height `x` around `z` is red, and by `q` it is not. Morley sequences consist of
  heights only and do not notice the point `z`. But a point `y` that is close to `z` can be
  independent from `z` over `M`, and it sees the same balls as `z`.
* **The theory, in the language of rings, of the field `F⟦ℚ⟧` of generalized power series** with
  rational exponents and coefficients in a finite field `F`. Here all elements are points, and a
  nonzero element `x` stands for the height `-v(x)`. With `q = |F|`, the ball of this height around
  `y` is red if `y x` is not of the form `w ^ q - w`. Both types are limits of the sequence
  `t ^ (-1), t ^ (-2), …`, along two different ultrafilters.

## The notions in Lean

Languages, theories, structures and formulas are those of Mathlib. The other notions are defined in
`Formalized.Common.Forking`, `Formalized.Common.Monster`, `Formalized.Common.InvariantTypes` and
`Formalized.Common.FinitelySatisfiableTypes`.

* `T.IsComplete`: the theory `T` is satisfiable, and every sentence or its negation follows from
  `T`.
* `T.IsNTP2`: no formula `φ(x; y)`, where `x` and `y` are finite tuples of variables, has the tree
  property of the second kind in a model of `T`. This property says that there are a number `k` and
  an array of tuples `bᵢⱼ` such that no tuple satisfies `k` of the formulas `φ(x; bᵢⱼ)` in one row
  `i`, but for every choice of one formula in each row, any finitely many of them are satisfied by a
  common tuple. By compactness this is the usual definition.
* `L.IsSaturated κ U`, `L.IsMonster κ U`: the structure `U` is `κ`-saturated, and it is also
  strongly `κ`-homogeneous. *Small* sets are those with fewer than `κ` elements.
* `L.GlobalType U (Fin 1)`: the complete types over `U` in one variable.
* `p.IsInvariant A`: if two tuples `b` and `c` have the same type over `A`, then `p` contains
  `φ(x; b)` if and only if it contains `φ(x; c)`. In a monster model and for a small set `A` this
  means that `p` is fixed by all automorphisms over `A`.
* `p.IsFinitelySatisfiableIn A`: any finitely many formulas in `p` have a common solution in `A`.
* `p.Realizes A a`: the tuple `a` realizes the restriction `p|_A`.
* `p.IsMorleySequence A a`: for every `i` the element `a i` realizes the restriction of `p` to `A`
  and all `a j` with `j < i`. In a `κ`-saturated structure, where `κ` is uncountable, every type in
  finitely many variables has Morley sequences over every small set
  (`FirstOrder.Language.GlobalType.exists_isMorleySequence`).
* `L.SameTypeOver A a b`: the tuples `a` and `b` have the same type over `A`. The tuples may be
  infinite. A sequence of tuples is considered as one tuple with `Function.uncurry`.
* `L.TypeForks a C A`: the type of the tuple `a` over `C` forks over `A`. So if `C` contains `A`,
  the negation says that `a` is independent from `C` over `A`.
* `p.Compatible κ A q`: the types `p` and `q` are compatible over `A`. A set `B'` with the same type
  as `B` over `A` is given by a map `f` on `B` with range `B'`.
* `P0045.IsCounterexample M p q`: the types `p` and `q` have the properties (i), (ii) and (iii) of
  Theorem 1.3 of the paper.

Simon's definition is stated over an arbitrary extension base, for example over a model. There `B'`
is the image of `B` under an automorphism that fixes all Lascar strong types over the base. If the
base is a model `M`, these are all automorphisms over `M`. It is required that `B'` is independent
from `C`, or that `C` is independent from `B'`, and that the amalgam exists for one such
automorphism, or equivalently for all of them. The equivalence is a theorem in the same paper. A
counterexample in the sense of `P0045.IsCounterexample` contradicts all these versions of the
definition. It gives sets `B` and `C` such that `B` is independent from `C`, and such that the
amalgam does not exist for any `B'` with the same type as `B` over `M`, whatever its position with
respect to `C` is.

## Main results

* `P0045.main_ultrametric` and `P0045.main_hahnField`: Theorem 1.3 of the paper for the two
  theories.
* `P0045.question_2_6`: the negative answer to the question, stated for monster models and with
  `p.Compatible κ M q`.
* `P0045.main` and `P0045.exists_not_amalgam`: the first example in other words.
* `P0045.T`, `P0045.isComplete_T`, `P0045.isNTP2_T`: the theory of the first example. By
  `P0045.isSpace_of_model` and `P0045.isGeneric_of_model`, its models are generic coloured
  ultrametric spaces. For the second example see `P0045.exists_set_isCounterexample` and
  `HahnField.isNTP2_hahnSeries`.

## The proof

The proof follows the paper. Both examples are consequences of a criterion, which is proved in
`Formalized.P0045.Criterion`. There are these differences.

* The criterion has another form. The paper considers definable colourings of the balls of an
  ultrametric space whose heights are linearly ordered. Here it is stated for two formulas, and
  only the properties that the proof needs are assumed.
* The paper uses, for the first example, a language with two sorts for heights and points, a
  function `δ` for the height at which two points separate, and constants for a point and for a
  greatest height, which is the value `δ(u, u)`. Here the language has only one sort and three
  relation symbols. There is no greatest height, and `δ(u, v)` is definable for different points `u`
  and `v` (`P0045.Space.IsSep`).
* The paper obtains the generic space as a Fraïssé limit, and it uses quantifier elimination. Here
  the generic space is written down explicitly (`Formalized.P0045.Model`), and it is shown directly
  that finite partial isomorphisms between generic spaces can be extended to further elements, and
  that they preserve all formulas if they preserve the colours (`P0045.Space.PIso.forth`,
  `P0045.Space.PIso.realize_boundedFormula_iff`).
* The proof that the theory of the first example is NTP₂ is the count of the paper, for tuples `x`
  instead of a single variable and for arbitrary formulas (`Formalized.P0045.NTP2`).
* The types `p` and `q` of the first example are limits of heights of `M` along an ultrafilter. The
  paper extends partial types that are finitely satisfiable in `M` to such global types.
* For the second example the paper finds a sequence of powers of `t` with the theorem of Ramsey and
  uses a definition of the valuation ring in the language of rings. Here this is replaced by a count
  of ultrafilters and by a simple formula; see `Formalized.P0045.HahnField`. That the theory is NTP₂
  is cited in the paper, and proved here in `Formalized.Common.HahnField.NTP2`.
* The paper says that the partial type `p|_{B'} ∪ q|_C` forks over `M`. Here this is expressed as
  follows: for every realization `a` of this partial type, the type of `a` over `B' ∪ C` forks over
  `M`. The two statements are equivalent by compactness.
-/

@[expose] public section

open Cardinal FirstOrder Language

namespace P0045

/-- **The example.** Let `U` be a `κ`-saturated model of the theory `T`, where `κ` is uncountable.
Then there are a countable elementary substructure `M` of `U` and two global `M`-invariant types `p`
and `q` whose Morley sequences over `M` all have the same type over `M`. Moreover, there are
countable sets `B` and `C` that contain `M` such that `B` is independent from `C` over `M`, but for
no conjugate `B'` of `B` over `M` the restrictions of `p` to `B'` and of `q` to `C` have a common
realization that is independent from `B' ∪ C` over `M`. The conjugate `B'` is given by its
enumeration `f`. -/
theorem exists_not_amalgam {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) (U : Type) [lang.Structure U]
    [Nonempty U] [U ⊨ T] (hUκ : lang.IsSaturated κ U) :
    ∃ (M : lang.ElementarySubstructure U) (p q : lang.GlobalType U (Fin 1)), Countable M ∧
      p.IsInvariant (M : Set U) ∧ q.IsInvariant (M : Set U) ∧
      (∃ a, p.IsMorleySequence (M : Set U) a) ∧ (∃ b, q.IsMorleySequence (M : Set U) b) ∧
      (∀ a b, p.IsMorleySequence (M : Set U) a → q.IsMorleySequence (M : Set U) b →
        lang.SameTypeOver (M : Set U) (Function.uncurry a) (Function.uncurry b)) ∧
      ∃ B C : Set U, (M : Set U) ⊆ B ∧ (M : Set U) ⊆ C ∧ B.Countable ∧ C.Countable ∧
        ¬ lang.TypeForks (fun b : B => (b : U)) C (M : Set U) ∧
        ∀ f : B → U, lang.SameTypeOver (M : Set U) (fun b : B => (b : U)) f →
          ∀ a, p.Realizes (Set.range f) a → q.Realizes C a →
            lang.TypeForks a (Set.range f ∪ C) (M : Set U) := by
  obtain ⟨M, p, q, hM, h⟩ := exists_isCounterexample hκ U hUκ
  obtain ⟨B, C, h₁, h₂, h₃, h₄, h₅, -, h₆⟩ := h.exists_sets
  obtain ⟨ha, hb, hab⟩ := h.sameMorleySequences
  exact ⟨M, p, q, hM, h.isInvariant.1, h.isInvariant.2, ha, hb, hab, B, C, h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- **Main theorem.** There is a complete NTP₂ theory `T` in a countable language with the following
property. Let `U` be a `κ`-saturated model of `T`, where `κ` is an uncountable cardinal. Then there
are a countable elementary substructure `M` of `U` and two global `M`-invariant types `p` and `q` in
one variable whose Morley sequences over `M` all have the same type over `M`. Moreover, there are
countable sets `B` and `C` that contain `M` such that `B` is independent from `C` over `M`, but for
no conjugate `B'` of `B` over `M` the restrictions of `p` to `B'` and of `q` to `C` have a common
realization that is independent from `B' ∪ C` over `M`. Here `B'` is the range of a map `f` on `B`
that preserves the type over `M`. -/
theorem main : ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNTP2 ∧
    ∀ (κ : Cardinal.{0}) (U : T.ModelType.{0, 0, 0}), ℵ₀ < κ → L.IsSaturated κ U →
      ∃ (M : L.ElementarySubstructure U) (p q : L.GlobalType U (Fin 1)), Countable M ∧
        p.IsInvariant (M : Set U) ∧ q.IsInvariant (M : Set U) ∧
        (∃ a, p.IsMorleySequence (M : Set U) a) ∧ (∃ b, q.IsMorleySequence (M : Set U) b) ∧
        (∀ a b, p.IsMorleySequence (M : Set U) a → q.IsMorleySequence (M : Set U) b →
          L.SameTypeOver (M : Set U) (Function.uncurry a) (Function.uncurry b)) ∧
        ∃ B C : Set U, (M : Set U) ⊆ B ∧ (M : Set U) ⊆ C ∧ B.Countable ∧ C.Countable ∧
          ¬ L.TypeForks (fun b : B => (b : U)) C (M : Set U) ∧
          ∀ f : B → U, L.SameTypeOver (M : Set U) (fun b : B => (b : U)) f →
            ∀ a, p.Realizes (Set.range f) a → q.Realizes C a →
              L.TypeForks a (Set.range f ∪ C) (M : Set U) :=
  ⟨lang, T, card_lang_le, isComplete_T, isNTP2_T, fun _ U hκ hU => exists_not_amalgam hκ U hU⟩

/-- **Question 2.6 of Simon's paper has a negative answer**, even for types in one variable. There
is a complete NTP₂ theory `T` in a countable language with the following property. For every
uncountable cardinal `κ` the theory `T` has a `κ`-monster model, and every `κ`-monster model `U` of
`T` has a countable elementary substructure `M` and two global `M`-invariant types `p` and `q` such
that all Morley sequences of `p` and of `q` over `M` have the same type over `M`, but `p` and `q`
are not compatible over `M`. -/
theorem question_2_6 : ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧
    T.IsNTP2 ∧ ∀ κ : Cardinal.{0}, ℵ₀ < κ → (∃ U : T.ModelType.{0, 0, 0}, L.IsMonster κ U) ∧
      ∀ U : T.ModelType.{0, 0, 0}, L.IsMonster κ U →
        ∃ (M : L.ElementarySubstructure U) (p q : L.GlobalType U (Fin 1)), Countable M ∧
          p.IsInvariant (M : Set U) ∧ q.IsInvariant (M : Set U) ∧
          (∃ a, p.IsMorleySequence (M : Set U) a) ∧ (∃ b, q.IsMorleySequence (M : Set U) b) ∧
          (∀ a b, p.IsMorleySequence (M : Set U) a → q.IsMorleySequence (M : Set U) b →
            L.SameTypeOver (M : Set U) (Function.uncurry a) (Function.uncurry b)) ∧
          ¬ p.Compatible κ (M : Set U) q := by
  obtain ⟨L, T, hL, hT, hT', hmain⟩ := main
  refine ⟨L, T, hL, hT, hT', fun κ hκ => ⟨hT.1.exists_isMonster κ, fun U hU => ?_⟩⟩
  obtain ⟨M, p, q, hM, hp, hq, hp', hq', hpq, B, C, hMB, hMC, hB, hC, hBC, hno⟩ :=
    hmain κ U hκ hU.isSaturated
  refine ⟨M, p, q, hM, hp, hq, hp', hq', hpq, fun h => ?_⟩
  obtain ⟨a, ha, ha', hfork⟩ := h B C hMB hMC (hB.le_aleph0.trans_lt hκ)
    (hC.le_aleph0.trans_lt hκ) _ (.refl _ _) hBC
  exact hfork (hno _ (.refl _ _) a ha ha')

end P0045
