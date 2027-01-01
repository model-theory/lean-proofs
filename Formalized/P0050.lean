module

public import Formalized.P0050.Count
public import Formalized.P0050.Family
public import Formalized.P0050.Transfer

/-!
# P0050: a dp-minimal theory without a linear bound on the number of types

Let `p(x)` be a partial type in a complete theory `T`, where `x` is a tuple of variables. For a
formula `φ(x; y)` and a finite set `B` of tuples, let `S_φ(B) ∩ [p]` be the set of all types over
`B` in the formula `φ` that are consistent with `p`. The formula `φ` has *VC-density at most `n`
with respect to `p`* if there is a constant `C` such that `|S_φ(B) ∩ [p]| ≤ C * |B| ^ n` for all
finite nonempty sets `B`. V. Guingona and C. D. Hill (*On Vapnik–Chervonenkis density over
indiscernible sequences*, Math. Log. Q. 60 (2014), 59–65, arXiv:1108.2554, Open Question 1.3) asked
whether the following two conditions are equivalent for every `n`:

1. The dp-rank of `p` is at most `n`.
2. Every formula `φ(x; y)` has VC-density at most `n` with respect to `p`.

In particular, is a complete theory dp-minimal if and only if every formula `φ(x; y)` has VC-density
at most the length of the tuple `x`?

The answer to both questions is no. Condition 2 implies condition 1, but condition 1 does not imply
condition 2, not even for `n = 1` and the partial type `x = x` in a single variable `x`. There is a
complete and dp-minimal theory of graphs in which the formula `E(x; y)` does not have VC-density at
most one.

This is the question as it is stated in the paper of Guingona and Hill, with the exponent `n` and an
arbitrary constant `C`. Nothing is proved here about the weaker form of condition 2 in which for
every `ε > 0` there is a constant `C` for the exponent `n + ε`. With this form the two conditions
are equivalent for every `n`, by a theorem of A. Chernikov (*Bounding VC density by dp-rank*, 2026,
a proof in Lean, https://github.com/archernikov/vc-density-dp-rank).

## The notions in Lean

Languages, theories, models and formulas are those of Mathlib. `T.IsComplete` means that `T` is
satisfiable and that every sentence or its negation follows from `T`. A formula `φ(x; y)`, where `x`
and `y` are tuples of `l` and `m` variables, is an element of `L.Formula (Fin l ⊕ Fin m)`. The
language of graphs, `Language.graph`, has one binary relation symbol, and `P0050.edge` is the
formula `E(x; y)`. The following definitions are in `Formalized.Common.DpRank` and
`Formalized.Common.VCMinimal`.

* A partial type `p(x)` is a set `p : Set (L.Formula (Fin l))` of formulas without parameters.
  Parameters can be added to the language as new constants, so the question for partial types with
  parameters is the same, because it is about all complete theories. In the counterexample there are
  no parameters: `p` is the empty set, which stands for the partial type `x = x`.
* `T.HasVCDensityLEOn p φ n`: the formula `φ` has VC-density at most `n` with respect to `p`. The
  set `S_φ(B) ∩ [p]` is `φ.typesOver p B`, and a type over `B` is given by the set of all `b` in `B`
  for which `φ(x; b)` belongs to it. The constant is a natural number. For the partial type `x = x`
  the condition is `T.HasVCDensityLE φ n` (`FirstOrder.Language.Theory.hasVCDensityLEOn_empty`).
  Guingona and Hill do not say that `B` is nonempty, but this is needed: there is one type over the
  empty set if `p` is consistent, while `|∅| ^ n = 0` for `n ≥ 1`.
* `T.DpRankLE p n`: the partial type `p` has dp-rank at most `n`. This means that there are no
  formulas `φ₀(x; y₀), …, φₙ(x; yₙ)` and tuples `b i j`, for `i ≤ n` and `j < ω`, such that for
  every function `η` some realization `a` of `p` satisfies `φᵢ(x; b i j)` exactly for `j = η i`.
  Such formulas and tuples are called an *ICT-pattern* of depth `n + 1`. Guingona and Hill define
  the dp-rank with indiscernible sequences. This is equivalent, as they remark after their
  Definition 2.1. A proof is in `Formalized.P0050.Source`.
* `T.IsDpMinimal`: the same condition for the partial type `x = x` in a single variable and `n = 1`
  (`FirstOrder.Language.Theory.isDpMinimal_iff_dpRankLE`).
* `T.HasLowVCDensity`: every formula `φ(x; y)` has VC-density at most the length of `x`.

These conditions are usually stated for a monster model of `T`. In Lean they are required in all
models in the universe of the language, here `Type`. For a complete theory this is the same, by
compactness and the Löwenheim–Skolem theorem. The file `Formalized.P0050.Source`, which is not
imported here, contains the definitions of Guingona and Hill as they stand in their paper, in a
monster model. It proves that they agree with the definitions used here, and it states the answer in
the terms of their paper (`P0050.Source.open_question_1_3`).

The conditions are not trivial. For example, the theory of the product order on `ℕ × ℕ` is not
dp-minimal (`FirstOrder.Language.Theory.exists_not_isDpMinimal`).

## Main results

* `P0050.exists_dpMinimal_theory`: the example, a complete and dp-minimal theory of graphs in which
  the formula `E(x; y)` does not have VC-density at most one.
* `P0050.question_1_3`: the two conditions are not equivalent for every `n`.
* `P0050.question_1_3_dpMinimal`: the answer to the question about dp-minimal theories.
* `FirstOrder.Language.Theory.dpRankLE_of_hasVCDensityLEOn`, in `Formalized.Common.DpRank`:
  condition 2 implies condition 1. This is Proposition 1.4 of the paper of Guingona and Hill.
* `P0050.Source.open_question_1_3`, in `Formalized.P0050.Source`: the answer for the definitions of
  Guingona and Hill in a monster model.

## The proof

The example is the complete theory of a graph `M`. This graph is a disjoint union of finite graphs
`Γ_d`, one for every natural number `d`. In `Γ_d` every vertex has `d` neighbours, and there is no
cycle of length at most `d`. The proof is divided into the following files.

* `Formalized.P0050.Family`: the graphs `Γ_d` are written down explicitly. The vertices of `Γ_d` lie
  in `d + 1` sheets of the same size. Let `B` be the set of all vertices in three of these sheets.
  If `d ≥ 4`, then different vertices of `Γ_d` have different sets of neighbours in `B`. So there
  are at least `(d + 1) / 3 * |B|` types over `B` in the formula `E(x; y)`, and there is no linear
  bound.
* `Formalized.P0050.Potential`: small sets of vertices of high index `d` induce forests. A finite
  set of vertices is called strong if adding a few vertices does not make the difference between the
  number of vertices and the number of edges smaller. Every finite set `B` lies in a strong set that
  is not much larger, apart from the vertices of small index.
* `Formalized.P0050.Game`: a finite Ehrenfeucht–Fraïssé game shows which tuples of vertices satisfy
  the same formulas of quantifier rank at most `k`.
* `Formalized.P0050.Count`: for a strong set `A` and a vertex `x`, the truth of the formulas of
  quantifier rank at most `k` with parameters in `A` depends only on the following information:
  whether `x` is reached from an element `y` of `A` by a path of at most `2 ^ k` new vertices, and
  if so, the vertex `y` and the length of the path. So if `A` consists of all vertices of small
  index and of `a` other vertices, then the vertices of high index have at most `C * (a + 1)` types
  over `A`. Now consider a large pattern of two formulas that contradicts dp-minimality. We choose
  `n` rows in which no vertex of small index occurs, and `n` columns. Their parameters lie in such a
  set `A` where `a` is at most a constant times `n`, but the `n ^ 2` elements of the pattern in
  these rows and columns have different types over `A`. Hence `n` is bounded, and so is the size of
  the patterns in `M`.
* `Formalized.P0050.Transfer`: a bound for the size of the patterns in `M` gives a bound in all
  models of the theory of `M`, because one sentence says that there is a pattern of a given size.

The combinatorial idea is known. The graphs whose maximum degree is at most their girth form a
nowhere dense class with unbounded average degree (M. Pilipczuk and S. Siebertz, *Measuring
sparsity*, Chapter 1 of the lecture notes for the course Sparsity, University of Warsaw, version of
24 October 2017, Lemma 9). If every edge of these graphs is subdivided once, then the number of
types in the formula `E(x; y)` is not bounded by a constant times the number of parameters
(J. Dreier, N. Mählmann, R. McCarty, M. Pilipczuk and S. Toruńczyk, *Neighborhood complexity and
radius-1 merge-width in monadically dependent graph classes*, preprint, 2026, arXiv:2607.10941,
footnote 1). An example can also be obtained from Theorem 5(2) of M. Pilipczuk, S. Siebertz and
S. Toruńczyk, *On the number of types in sparse graphs*, LICS '18, 799–808, arXiv:1705.09336.

The proof differs from that in the paper on P0050, *A dp-minimal theory without a linear bound on
the number of types*, in the following points.

* The paper takes regular graphs without short cycles from the literature (H. Sachs; P. Erdős and
  H. Sachs) and subdivides all edges once. Here the graphs are given explicitly, and no edge is
  subdivided. So the example is a different theory.
* In the paper, dp-minimality follows from two theorems of the literature: superflat graphs are
  stable, also with additional unary predicates (K.-P. Podewski and M. Ziegler; H. Adler and
  I. Adler), and a theory is dp-minimal if all its expansions by unary predicates are NIP
  (S. Braunfeld and M. C. Laskowski). These theorems are not used here. The proof by counting types
  that is described above replaces them.
* The paper proves more. Its theory is monadically stable, and there are at most
  `(7 + ln |B|) * |B|` types over a finite nonempty set `B` in the formula `E(x; y)`. The question
  does not ask for this, and no upper bound is proved here for the example of this file. The paper
  also shows that the two conditions are not equivalent for any fixed `n ≥ 1`. Here only `n = 1` is
  formalized, which is enough to refute the equivalence for all `n`. For `n = 0` the conditions are
  equivalent (`P0050.Source.dpRankLE_zero_iff`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0050

/-- **The example.** There is a complete theory `T` of graphs that is dp-minimal, but in which the
formula `E(x; y)` in the single variables `x` and `y` does not have VC-density at most one: there is
no constant `K` such that for all finite nonempty sets `B` of elements of models of `T` there are at
most `K * |B|` types over `B` in this formula. -/
theorem exists_dpMinimal_theory :
    ∃ T : Language.graph.Theory, Theory.simpleGraph ⊆ T ∧ T.IsComplete ∧ T.IsDpMinimal ∧
      ¬ T.HasVCDensityLE edge 1 := by
  obtain ⟨M, G, idx, h, hB⟩ := exists_family
  let _ : Language.graph.Structure M := G.structure
  have : Nonempty M := (h.exists_idx 0).nonempty
  have hG : ∀ xs : Fin 2 → M, Structure.RelMap adj xs ↔ G.Adj (xs 0) (xs 1) := fun _ => Iff.rfl
  exact ⟨Language.graph.completeTheory M,
    fun φ hφ => mem_completeTheory.2 (Theory.realize_sentence_of_mem Theory.simpleGraph hφ),
    completeTheory.isComplete _ M,
    isDpMinimal_completeTheory fun _ _ φ ψ => h.exists_not_hasGrid hG φ ψ,
    not_hasVCDensityLE_edge hG hB⟩

/-- **The answer to Open Question 1.3 of Guingona and Hill.** It is not true that for all complete
theories `T`, all partial types `p(x)` and all `n` the following conditions are equivalent: the
dp-rank of `p` is at most `n`; every formula `φ(x; y)` has VC-density at most `n` with respect to
`p`. In the counterexample `n = 1`, and `p` is the partial type `x = x` in a single variable. -/
theorem question_1_3 :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete →
      ∀ (l : ℕ) (p : Set (L.Formula (Fin l))) (n : ℕ),
        T.DpRankLE p n ↔ ∀ (m : ℕ) (φ : L.Formula (Fin l ⊕ Fin m)), T.HasVCDensityLEOn p φ n := by
  intro H
  obtain ⟨T, -, hT, hdp, hE⟩ := exists_dpMinimal_theory
  exact hE (Theory.hasVCDensityLEOn_empty.1
    ((H _ T hT 1 ∅ 1).1 (Theory.isDpMinimal_iff_dpRankLE.1 hdp) 1 edge))

/-- **The special case of dp-minimal theories.** It is not true that a complete theory is dp-minimal
if and only if every formula `φ(x; y)` has VC-density at most the length of the tuple `x`. -/
theorem question_1_3_dpMinimal :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete →
      (T.IsDpMinimal ↔ T.HasLowVCDensity) := by
  intro H
  obtain ⟨T, -, hT, hdp, hE⟩ := exists_dpMinimal_theory
  exact hE ((H _ T hT).1 hdp 1 1 edge)

end P0050
