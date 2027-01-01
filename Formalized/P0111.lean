module

public import Formalized.P0111.Graph
public import Formalized.Common.Hyperimaginary.Ample
public import Formalized.Common.Hyperimaginary.CanonicalBaseOver
import Formalized.P0111.Big
import Formalized.P0111.BasesExample
import Formalized.Common.Indiscernible
import Formalized.Common.SimpleNSOP1
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# P0111: a countably categorical simple theory that is not low

Let `T` be a complete theory. A formula `φ(x; y)` without parameters is *low* if there is a number
`k` such that the following holds for every infinite indiscernible sequence `b 0, b 1, …` in a model
of `T`: if the set of the formulas `φ(x; b i)` is inconsistent, then it is `k`-inconsistent, that
is, any `k` of the formulas are inconsistent. The theory is *low* if all its formulas are low.
E. Casanovas and F. O. Wagner asked (*Local supersimplicity and related concepts*, J. Symb. Log. 67
(2002), 744–758, Question 2; see also D. Palacín, *On ω-categorical simple theories*, Arch. Math.
Logic 51 (2012), 709–717, Section 1):

*Is every countably categorical simple theory low?*

The answer is no (`P0111.not_forall_isLow`). There is a countable graph whose theory is countably
categorical and simple, but in which the formula "`x` and `y` are adjacent" is not low: for
arbitrarily large `k` there is an indiscernible sequence of vertices such that any `k` of them have
a common neighbour, but no `k + 1` of them do (`P0111.main`).

G. Day and S. Mutchnik write that it is not known whether all countably categorical NSOP₁ theories
are low, and whether all countably categorical NTP₂ theories are low (*On the notion of a patterning
property in model theory*, arXiv:2606.18533 (2026), footnote 19). Simple theories have both
properties, and so the answer is no in both cases (`P0111.not_forall_isLow_of_isNSOP1`,
`P0111.not_forall_isLow_of_isNTP2`).

The graph also answers a question on canonical bases. Let `a` be a tuple and let `B` be a set in a
monster model of a simple theory. Palacín and Wagner (*Elimination of hyperimaginaries and stable
independence in simple CM-trivial theories*, Notre Dame J. Form. Log. 54 (2013), 541–551, Section 3;
Palacín, *On ω-categorical simple theories*, end of Section 4) consider the following property: for
every `b ∈ B` there is a quasi-finitary hyperimaginary `b' ∈ bdd B` with `b ∈ bdd b'` such that
`Cb(a/b') ⊆ bdd (Cb(a/B))`. CM-trivial theories have this property. The theory of the graph does not
have it. On the other hand, this theory is not `3`-ample, and it eliminates all hyperimaginaries
(`P0111.main_all`).

## The notions in Lean

* The graph is a `SimpleGraph` on the natural numbers, and the language is `Language.graph` of
  Mathlib, with one binary relation symbol. Its theory is `Language.graph.completeTheory ℕ`, the set
  of all sentences that are true in the graph.
* A formula `φ(x; y)`, whose variables are divided into the tuples `x` and `y`, is a formula with
  the variables `α ⊕ β`. The formula `φ(x; b)` is given by `φ` and the tuple `b`.
* `Cardinal.aleph0.Categorical T`: any two countably infinite models of `T` are isomorphic.
* `Theory.IsSimple`: no formula has the tree property. The definition is in
  `Formalized.Common.Forking`.
* `IsIndiscernibleSeq ∅ b`: any two tuples `b i₁, …, b iₙ` with increasing indices satisfy the same
  formulas without parameters.
* `Theory.IsLowFormula` and `Theory.IsLow`: a formula is low, and all formulas are low. The
  definitions are in `Formalized.P0111.Low`. An infinite set of formulas over a model is consistent
  if one tuple in an elementary extension satisfies all of them. It is `k`-inconsistent if no tuple
  of the model satisfies `k` of them.

The models in these definitions lie in the universe `Type`, as the language does. By the
Löwenheim–Skolem theorem this is no restriction.

* The results on hyperimaginaries are about the monster models `𝕄` of the theory in `Type 1`: they
  are saturated and strongly homogeneous for the cardinal `univ.{0, 1}`, which is the number of the
  sets in `Type`. A set is small if it is in bijection with a set in `Type`. The definitions are in
  `Formalized.Common.Hyperimaginary`: `Hyperimaginary`, `bdd`, `Independent`,
  `EliminatesHyperimaginaries`.
* `Theory.IsAmple`: `n`-ample theories, in `Formalized.Common.Hyperimaginary.Ample`.
* `IsCanonicalBaseOver C a B`: the set `C` is the canonical base `Cb(a/B)`. `IsQuasiFinitary b'`:
  the hyperimaginary `b'` is bounded over a finite set of elements. Both are in
  `Formalized.Common.Hyperimaginary.CanonicalBaseOver`.

## Main results

* `P0111.main_all`: one graph with all properties. These are Theorem 1.2, Corollary 1.3 and Theorem
  1.4 of the paper on P0111, *A countably categorical simple theory that is not low*. The theorem
  also says that the canonical bases in Corollary 1.3 exist.
* `P0111.main`: Theorem 1.2 alone.
* `P0111.question`: a complete theory of graphs that is countably categorical and simple, but in
  which the formula "`x` and `y` are adjacent" is not low.
* `P0111.not_forall_isLow`: the negative answer in the form of the question.

## The construction

The graph consists of the points of a larger structure, which also contains *lines* of infinitely
many levels `1, 2, …`. The *predimension* of a finite set of points and lines counts a weight `a`
for every point and `b i` for every line of level `i`, a price `-c i` for every point on a line of
level `i`, a price `-θ 1` for every edge, and a discount `ε i` for every line of level `i` through
both endpoints of an edge. All prices `c i` together are equal to `a`, and all discounts `ε i`
together are equal to `θ 1`. The large structure is the generic structure for a class of finite
structures that is given by two conditions: not too many points lie on many lines
(`P0111.Str.Sparse`), and every closed subset with `t` points has a predimension of at least `f t`,
for a slowly growing unbounded function `f`.

Let `l₁, …, lₘ` be lines, one of each level up to `m`. For a point on all of these lines only the
small weight `c (m + 1) + c (m + 2) + ⋯` is left, but an edge between two such points costs only
`ε (m + 1) + ε (m + 2) + ⋯`, which is smaller by a factor that tends to infinity with `m`. So a new
point on these lines can be adjacent to any `k` points on them, where `k` is large if `m` is large,
but it cannot be adjacent to arbitrarily many.

If `C` is an infinite set of lines that contains one line of each level through two points, then an
edge between these points costs nothing over `C`. The two points can be adjacent and nevertheless
independent over `C`, although they are dependent over the finite subsets of `C`. So the proof that
the theory is simple has to deal with infinite sets.

## The proof

* `Numbers`, `Defs`: the numbers, the structures, the predimension, closed sets, strong sets.
* `Basic`, `Support`, `Closing`, `Submodular`, `Gap`: the predimension is submodular on closed sets,
  and its values are not too close to each other.
* `Strong`, `IsoOn`, `Supported`, `Span`, `Glue`: hulls, and the gluing of two structures over a
  common strong subset, which can be infinite.
* `Generic`, `Model`: the generic structure is homogeneous, and its automorphism group has finitely
  many orbits on the `n`-tuples of points for every `n`.
* `Neighbours`: the sequences of points with common neighbours.
* `Row`, `Independent`, `Copies`: no relation between tuples of points that is invariant under
  automorphisms has the tree property.
* `Low`, `Graph`: low theories, and the graph of the points.
* `Path`, `Flags`, `FlagMap`, `PathCost`, `Lines`: the graph determines the lines. Every
  automorphism of the graph of the points extends to an automorphism of the structure of points and
  lines.
* `Supports`, `Geometry`, `Big`: the points and lines of a monster model of the theory of the graph.
* `Closure`, `Tight`, `Dimension`, `MinBase`: closures of infinite sets, independent sets, the
  relative dimension, and the least base of an element over a strong set.
* `Action`, `Gluing`, `Bounded`, `FreeSequence`: the automorphisms of the monster model, gluing over
  infinite sets by compactness, and sequences of free copies.
* `Dividing`, `Interbounded`, `Nonforking`: nonforking independence of hyperimaginaries is
  independence of sets of points and lines (`P0111.Geometry.independent_iff_ind`).
* `Ample`: the theory of the graph is not `3`-ample, and it eliminates hyperimaginaries.
* `FiniteOrbits`, `CanonicalBase`, `BasesExample`: canonical bases exist, and the example for the
  question on canonical bases.

The construction follows the paper, with the same numbers `N i` and `θ i` and the same function `f`.
All countable generic structures are isomorphic, by a back-and-forth argument as in
`P0111.Rich.exists_aut`; this is not formalized. So the graph in the proof is, up to isomorphism,
the graph `Γ` of the paper. The proof that the predimension is submodular follows the paper, too.
The proof differs from the paper in the following points.

* *Simplicity.* The main idea is the one of the paper (Theorem 7.8, Step 1): over an infinite set,
  one set is glued to all members of a sequence of conjugate sets at the same time. The idea also
  occurs in the formalization *Compact Hausdorff groups as Lascar groups of simple theories* of A.
  Chernikov (2026) and in the paper on P0041 (Lemma 4.2), for simple theories of another kind. The
  paper on P0111 works in a monster model. It shows that the types of independent sets do not divide
  and that every finite tuple is independent from every set over a countable subset, and it uses
  that a theory is simple if dividing has this local character. Here it is proved directly that no
  formula has the tree property. The proof takes place in the countable generic structure, and it
  uses no theorem on dividing. Suppose that a formula `φ(x; y)` has the tree property. Since there
  are only finitely many orbits on tuples, one finds a tuple `x`, an infinite sequence
  `e 0, e 1, …`, a limit `y` of this sequence with `φ(x; y)`, and `k` conjugates of `y` over the
  hull `D` of the sequence for which the formulas have no common solution (`P0111.Rich.exists_row`).
  The dimension of `x` over `e 0, …, e m` decreases with `m`, but it is not negative. So the
  decrease is arbitrarily small for suitable large `m`. As in Lemma 7.6 of the paper it follows that
  `x` and `y` are independent over `D`: the only relations between their hulls over `D` are edges
  that cost nothing over `D` (`P0111.Row.fullySupported`, `P0111.Row.strongIn_union`). Therefore one
  can glue the whole structure with one new copy of `x` over `D` in such a way that the copy is
  related to each of the `k` conjugates as `x` is related to `y`. This gives a common solution
  (`P0111.Row.false`).
* *Strong sets.* In the paper a finite closed set `A` is strong if every larger finite closed set
  has a larger predimension, and infinite strong sets are defined with hulls of finite sets. Here
  one definition is used for finite and infinite sets: `A` is strong if `δ (X ∩ A) < δ X` for all
  finite closed sets `X` that are not contained in `A`. For finite sets it is equivalent to the
  definition in the paper (`P0111.Str.Good.strongIn_of_forall_lt`).
* *Generating closed sets.* A closed set is obtained by adding elements one at a time. The paper
  estimates the total change of the predimension at the end. Here every step lowers a potential,
  `P0111.Str.pot`.
* *The theory.* The paper gives axioms for the class of rich structures. Here only one rich
  structure is used, on the set of the natural numbers, and the theory is the complete theory of its
  graph.
* *The gap.* In Lemma 3.8 of the paper the lower bound for positive differences between values of
  the predimension is `θ m / 4`. Here it is only stated with `θ m / 8` (`P0111.Str.gap`), which is
  what is needed for the function `f`.
* *Common neighbours.* The paper computes the largest number of points that have a common neighbour.
  Here it is enough that any `k` points have one and that, for some larger `n`, no `n` points do.
  The exact number exists because the sequence is indiscernible.

* *Points and lines over a monster model.* In Section 7 the paper works in a monster model of the
  theory of the structure with points and lines, and it transfers the results to the graph by
  Theorem 8.1. Here the monster model is always one of the theory of the graph. Its lines are the
  definable sets that correspond to the sets of the points on the lines of the countable structure
  (`P0111.geometry`).
* *Hyperimaginaries.* Lemma 7.9 of the paper says that every hyperimaginary is interbounded with a
  set of points and lines. Its proof uses the calculus of independence for hyperimaginaries. Here
  one works directly with the definition of dividing and with one gluing
  (`P0111.Geometry.fix_bddElems_le`). For the elimination of hyperimaginaries the paper cites a
  theorem of Kim and results of Palacín and Wagner. Here the imaginaries are written down: they
  describe how the automorphisms that fix the hyperimaginary permute finite sets of points and lines
  (`P0111.Geometry.eliminatesHyperimaginaries`).
* *Canonical bases.* The paper uses that canonical bases in simple theories exist, and it repeats an
  argument of Palacín, which starts from a formula that is not low. Here the existence is proved for
  the theory of the graph (`P0111.Geometry.exists_isCanonicalBaseOver`). The example is the one of
  the paper, except that `b` is adjacent to `a` only, and not to the points of the set that
  determines the lines. That it has the required property is seen directly: a canonical base over a
  quasi-finitary hyperimaginary is interbounded with a finite set of points and lines, and a finite
  set of lines does not fully support an edge.

The following results of the paper are not formalized: Theorem 7.8 for the theory of the structure
with points and lines (the description of nonforking independence is proved for the graph); the
infinite dividing chain (Proposition 7.2); and the proof that the theory of the graph does not have
stable forking (Proposition 8.7).
-/

@[expose] public section

namespace P0111

open Finset FirstOrder FirstOrder.Language

/-- The formula "`x` and `y` are adjacent". -/
def edge : Language.graph.Formula (Fin 1 ⊕ Fin 1) := adj.formula₂ (.var (.inl 0)) (.var (.inr 0))

open Hyperimaginary in
/-- **Theorem.** There is a graph on the natural numbers with the following properties. Let `T` be
its complete theory in the language of graphs.

1. The theory `T` is countably categorical and simple. For arbitrarily large `k` there is an
  indiscernible sequence of pairwise different vertices such that any `k` of them have a common
  neighbour, but no `k + 1` of them do.
2. Every monster model of `T` contains elements `a` and `b` and a countable set `B` with `b ∈ B`
  such that no quasi-finitary hyperimaginary `b' ∈ bdd B` with `b ∈ bdd b'` satisfies
  `Cb(a/b') ⊆ bdd (Cb(a/B))`. The canonical bases `Cb(a/B)` exist for all elements `a` and all
  small sets `B` of hyperimaginaries.
3. The theory `T` is not `3`-ample, and it eliminates hyperimaginaries. -/
theorem main_all : ∃ G : SimpleGraph ℕ, letI := G.structure
    (Cardinal.aleph0.{0}.Categorical (Language.graph.completeTheory ℕ) ∧
      (Language.graph.completeTheory ℕ).IsSimple ∧
      ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ y : ℕ → ℕ, Function.Injective y ∧
        Language.graph.IsIndiscernibleSeq ∅ (fun j (_ : Fin 1) => y j) ∧
        (∀ s : Finset ℕ, #s = k → ∃ x, ∀ j ∈ s, G.Adj x (y j)) ∧
        ∀ s : Finset ℕ, #s = k + 1 → ¬ ∃ x, ∀ j ∈ s, G.Adj x (y j)) ∧
    ((∃ 𝕄 : (Language.graph.completeTheory ℕ).ModelType.{0, 0, 1},
        Language.graph.IsMonster Cardinal.univ.{0, 1} 𝕄) ∧
      ∀ 𝕄 : (Language.graph.completeTheory ℕ).ModelType.{0, 0, 1},
        Language.graph.IsMonster Cardinal.univ.{0, 1} 𝕄 →
          (∃ (a b : 𝕄) (B : Set 𝕄), B.Countable ∧ b ∈ B ∧
            ∀ b' : Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄, IsQuasiFinitary b' →
              b' ∈ bdd (ofElem '' B) → ofElem b ∈ bdd {b'} →
                ∀ C C', IsCanonicalBaseOver C (fun _ : Fin 1 => a) {b'} →
                  IsCanonicalBaseOver C' (fun _ : Fin 1 => a) (ofElem '' B) → ¬ C ⊆ bdd C') ∧
          ∀ (a : 𝕄) (B : Set (Hyperimaginary.{0, 0, 1, 0} Language.graph 𝕄)), Small.{0} B →
            ∃ C, IsCanonicalBaseOver C (fun _ : Fin 1 => a) B) ∧
    ¬ (Language.graph.completeTheory ℕ).IsAmple 3 ∧
      (Language.graph.completeTheory ℕ).EliminatesHyperimaginaries := by
  obtain ⟨S, hS⟩ := exists_rich
  have := hS.infinite_pt
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := S.Pt) (β := ℕ)
  let G : SimpleGraph ℕ := S.graph.comap e.symm
  let _ := G.structure
  have hG : ∀ x y, G.Adj x y ↔ S.graph.Adj (e.symm x) (e.symm y) := fun _ _ => Iff.rfl
  -- the bijection is an isomorphism of structures
  let E : S.Pt ≃[Language.graph] ℕ :=
    { toEquiv := e
      map_fun' := fun f => f.elim
      map_rel' := by
        rintro _ ⟨⟩ x
        change S.graph.Adj (e.symm (e (x 0))) (e.symm (e (x 1))) ↔ S.graph.Adj (x 0) (x 1)
        rw [e.symm_apply_apply, e.symm_apply_apply] }
  have hE : ∀ x, E x = e x := fun _ => rfl
  have hT : Language.graph.completeTheory S.Pt = Language.graph.completeTheory ℕ :=
    E.toElementaryEmbedding.elementarilyEquivalent
  -- the points and lines of a monster model
  have hgeo : ∀ 𝕄 : (Language.graph.completeTheory ℕ).ModelType.{0, 0, 1},
      Language.graph.IsMonster Cardinal.univ.{0, 1} 𝕄 → Nonempty (Geometry 𝕄 (Elem S 𝕄)) :=
    fun 𝕄 h𝕄 => by
      have : 𝕄 ⊨ Language.graph.completeTheory S.Pt := by
        rw [hT]
        exact 𝕄.is_model
      exact ⟨geometry hS h𝕄⟩
  refine ⟨G, ⟨hT ▸ hS.categorical, hT ▸ hS.isSimple, fun k₀ => ?_⟩, ⟨?_, fun 𝕄 h𝕄 => ?_⟩, ?_,
    fun 𝕄 h𝕄 => ?_⟩
  · obtain ⟨k, hk, y, hy, hi, h₁, h₂⟩ := hS.exists_indiscernible k₀
    refine ⟨k, hk, fun j => e (y j), e.injective.comp hy, ?_, fun s hs => ?_, fun s hs => ?_⟩
    · rw [isIndiscernibleSeq_empty_iff] at hi ⊢
      exact fun n f g hf hg => ((E.sameType _).symm.trans (hi n f g hf hg)).trans (E.sameType _)
    · obtain ⟨x, hx⟩ := h₁ s hs
      exact ⟨e x, fun j hj => by simpa [hG] using hx j hj⟩
    · rintro ⟨x, hx⟩
      exact h₂ s hs ⟨e.symm x, fun j hj => by simpa [hG] using hx j hj⟩
  · have hM : Infinite (Theory.ModelType.of (Language.graph.completeTheory ℕ) ℕ) :=
      inferInstanceAs (Infinite ℕ)
    obtain ⟨𝕄, -, h𝕄⟩ := Theory.exists_isMonster_univ
      (Theory.ModelType.of (Language.graph.completeTheory ℕ) ℕ)
    exact ⟨𝕄, h𝕄⟩
  · obtain ⟨g⟩ := hgeo 𝕄 h𝕄
    exact ⟨Geometry.exists_not_subset_bdd (Elem S 𝕄), fun a B hB =>
      Geometry.exists_isCanonicalBaseOver (Elem S 𝕄) a B⟩
  · rintro ⟨𝕄, h𝕄, h⟩
    obtain ⟨g⟩ := hgeo 𝕄 h𝕄
    exact Geometry.not_isAmple (Elem S 𝕄) h
  · obtain ⟨g⟩ := hgeo 𝕄 h𝕄
    exact Geometry.eliminatesHyperimaginaries (Elem S 𝕄)

/-- **Theorem.** There is a graph on the natural numbers whose complete theory in the language of
graphs is countably categorical and simple, and which has the following property. For arbitrarily
large `k` there is an indiscernible sequence of pairwise different vertices such that any `k` of
them have a common neighbour, but no `k + 1` of them do. -/
theorem main : ∃ G : SimpleGraph ℕ, letI := G.structure
    Cardinal.aleph0.{0}.Categorical (Language.graph.completeTheory ℕ) ∧
      (Language.graph.completeTheory ℕ).IsSimple ∧
      ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ y : ℕ → ℕ, Function.Injective y ∧
        Language.graph.IsIndiscernibleSeq ∅ (fun j (_ : Fin 1) => y j) ∧
        (∀ s : Finset ℕ, #s = k → ∃ x, ∀ j ∈ s, G.Adj x (y j)) ∧
        ∀ s : Finset ℕ, #s = k + 1 → ¬ ∃ x, ∀ j ∈ s, G.Adj x (y j) := by
  obtain ⟨G, h, -⟩ := main_all
  exact ⟨G, h⟩

/-- **Theorem.** There is a complete theory in the language of graphs that has infinite models and
is countably categorical and simple, but in which the formula "`x` and `y` are adjacent" is not low.
So the theory is not low. -/
theorem question : ∃ T : Language.graph.Theory, T.IsComplete ∧
    (∃ M : T.ModelType.{0, 0, 0}, Infinite M) ∧
    Cardinal.aleph0.{0}.Categorical T ∧ T.IsSimple ∧ ¬ T.IsLowFormula edge ∧ ¬ T.IsLow := by
  obtain ⟨G, h₁, h₂, h₃⟩ := main
  let _ := G.structure
  have hlow : ¬ (Language.graph.completeTheory ℕ).IsLowFormula edge := by
    rintro ⟨k₀, hk₀⟩
    obtain ⟨k, hk, y, -, hi, h, h'⟩ := h₃ k₀
    have hr : ∀ (x : Fin 1 → ℕ) j,
        edge.Realize (Sum.elim x ((fun j (_ : Fin 1) => y j) j)) ↔ G.Adj (x 0) (y j) :=
      fun x j => Iff.rfl
    refine hk₀ ℕ (fun j (_ : Fin 1) => y j) hi ?_ (range k₀) (card_range k₀) ?_
    · refine Formula.IsInconsistentAlong.not_isConsistentAlong (n := k + 1) fun s hs => ?_
      rintro ⟨x, hx⟩
      exact h' s hs ⟨x 0, fun j hj => (hr x j).1 (hx j hj)⟩
    · obtain ⟨x, hx⟩ := h (range k) (card_range k)
      exact ⟨fun _ => x, fun j hj => (hr _ j).2 (hx j (range_mono hk hj))⟩
  exact ⟨_, completeTheory.isComplete _ ℕ, ⟨⟨ℕ⟩, inferInstanceAs (Infinite ℕ)⟩, h₁, h₂, hlow,
    fun h => hlow (h 1 1 edge)⟩

/-- The language of graphs is countable. -/
theorem card_graph_le : Language.graph.card ≤ Cardinal.aleph0 := by
  have : Countable (Σ n, Language.graph.Functions n) := Finite.to_countable
  exact Cardinal.mk_le_aleph0 (α := Language.graph.Symbols)

/-- **The answer to the question of Casanovas and Wagner.** It is not true that all complete,
countably categorical, simple theories in a countable language are low. -/
theorem not_forall_isLow : ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ Cardinal.aleph0 →
    T.IsComplete → Cardinal.aleph0.{0}.Categorical T → T.IsSimple → T.IsLow := by
  intro h
  obtain ⟨T, h₁, -, h₂, h₃, -, h₄⟩ := question
  exact h₄ (h _ T card_graph_le h₁ h₂ h₃)

/-- It is not true that all complete, countably categorical NSOP₁ theories in a countable language
are low. -/
theorem not_forall_isLow_of_isNSOP1 : ¬ ∀ (L : Language.{0, 0}) (T : L.Theory),
    L.card ≤ Cardinal.aleph0 → T.IsComplete → Cardinal.aleph0.{0}.Categorical T → T.IsNSOP1 →
      T.IsLow :=
  fun h => not_forall_isLow fun L T h₁ h₂ h₃ h₄ => h L T h₁ h₂ h₃ h₄.isNSOP1

/-- It is not true that all complete, countably categorical NTP₂ theories in a countable language
are low. -/
theorem not_forall_isLow_of_isNTP2 : ¬ ∀ (L : Language.{0, 0}) (T : L.Theory),
    L.card ≤ Cardinal.aleph0 → T.IsComplete → Cardinal.aleph0.{0}.Categorical T → T.IsNTP2 →
      T.IsLow :=
  fun h => not_forall_isLow fun L T h₁ h₂ h₃ h₄ => h L T h₁ h₂ h₃ h₄.isNTP2

end P0111
