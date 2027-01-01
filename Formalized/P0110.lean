module

public import Formalized.Common.StableForking
public import Formalized.P0110.HalfGraph

/-!
# P0110: a countably categorical supersimple theory without stable forking

Let `T` be a complete simple theory. It has *stable forking* if the following holds for every finite
tuple `a` and all sets `C ⊆ B` in a model of `T`: if the type of `a` over `B` forks over `C`, then
it contains a formula `φ(x, b)` that forks over `C` and for which `φ(x, y)`, a formula without
parameters, is stable. The stable forking conjecture says that all simple theories have stable
forking. J. Freitag and S. Mutchnik refuted it in *A counterexample to the stable forking
conjecture*, arXiv:2609.00436 (2026). Among other things, they asked there in Question 4.7:

1. Do supersimple theories of finite SU-rank have stable forking?
2. Do countably categorical simple theories have stable forking?

The answer to both questions is no, and one theory is enough for this (`P0110.main`): there is a
complete theory in a finite relational language that is countably categorical and supersimple of
finite SU-rank, and that does not have stable forking. Stable forking even fails for the type of a
single element `a` over a single element `b`, over the empty set (`P0110.exists_theory`).

## The notions in Lean

The textbooks work in a monster model. Here tuples and sets of parameters lie in an arbitrary model,
and new tuples may be taken from an elementary extension. The definitions are in the files
`Formalized.Common.Forking`, `Formalized.Common.Supersimple` and
`Formalized.Vendor.PaperLib.ModelTheory.Stability`.

* A formula `φ(x; y)` whose variables are divided into the tuples `x` and `y` is a formula with the
  variables `α ⊕ β`. The formula `φ(x; b)` is given by `φ` and the tuple `b`.
* `Formula.Divides`: the formula `φ(x; b)` divides over `C` if for some `k` there is an infinite
  sequence of tuples `cᵢ` with the type of `b` over `C` such that no tuple satisfies `k` of the
  formulas `φ(x; cᵢ)`.
* `Formula.Forks`: the formula `φ(x; b)` forks over `C` if it implies a disjunction of finitely many
  formulas each of which divides over `C`.
* `TypeForks`: the type of `a` over `B` forks over `C` if it contains a formula that forks over `C`.
  By compactness this is the usual definition.
* `Theory.IsSimple`: no formula has the tree property.
* `Theory.IsSupersimple`: the theory is simple, and for every finite tuple `a` and every set `B`
  there is a finite subset of `B` over which the type of `a` over `B` does not fork.
* `SURankGE`: the type of `a` over `C` has SU-rank at least `n`. This is defined by recursion: the
  rank is at least `n + 1` if the type has a forking extension of rank at least `n`.
  `Theory.HasFiniteSURank`: for every finite tuple `a` and every set `C` there is a number `n` such
  that the SU-rank of the type of `a` over `C` is not at least `n`.
* `Theory.IsStableFormula`: the formula `φ(x; y)` is stable, that is, it does not have the order
  property: there are no tuples `aᵢ` and `bⱼ` in a model of the theory, for `i, j < ω`, such that
  `φ(aᵢ; bⱼ)` is true if and only if `i < j`.
* `Theory.HasStableForking`: the theory has stable forking, as above. Every stable theory has it
  (`P0110.hasStableForking_of_isStable`).
* `Cardinal.aleph0.Categorical T`: any two countably infinite models of `T` are isomorphic.

The models in these definitions lie in the same universe as the language, which is `Type` here. For
the failure of stable forking, one model is enough.

## Main results

* `P0110.main`: the answer to both questions.
* `P0110.exists_theory`: the more precise statement. There are elements `a` and `b` of a model such
  that the type of `a` over `b` forks over the empty set, but every formula `φ(x; y)` for which
  `φ(x; b, …, b)` belongs to this type and forks over the empty set has the order property.
* `P0110.question_4_7`: the negative answers in the form of the two questions.
* `P0110.Rich.not_suRankGE`: the SU-rank of an `m`-tuple over any set is at most `200 * m`. This
  bound is part of `P0110.exists_theory`, too.

## The proof

The proof follows the paper on P0110, *A countably categorical supersimple theory without stable
forking*. The theorem `P0110.exists_theory` contains parts (i) and (ii) of the main theorem of the
paper (Theorem 1.2) and the bound for the SU-rank from its theorem on simplicity (Theorem 6.5). A
model consists of points of two kinds and of lines, and two points of different kinds can be
adjacent. The predimension of a finite set is

  `101 * (points) + 200 * (lines) - 100 * (incidences) - (edges) + (triangles)`,

where a triangle consists of two adjacent points and a line through both of them. The model is the
generic structure for a class of finite structures that is given by this function. Forking lowers
the rank that belongs to the predimension. Points `p 0, p 1, …` and `q 0, q 1, …` can be placed on a
line in such a way that `p i` is adjacent to `q j` if and only if `i < j`. Then the type of `p i`
over `q j` forks over the empty set if and only if `i < j`. So every formula that witnesses this for
one pair `i < j` has the order property.

* `Defs`, `Basic`, `Closing`, `Submodular`, `Sparse`: the predimension, and its submodularity on
  closed sets.
* `Strong`, `IsoOn`, `Free`, `Faces`: strong subsets, and the amalgams of two and of three
  structures.
* `Generic`, `Language`, `Model`: the generic structure and its automorphisms; its complete theory
  is countably categorical.
* `Independence`: the independence theorem.
* `Simple`, with `Formalized.Common.CountablyCategorical.Reflection`: the theory is supersimple of
  finite SU-rank, and forking lowers the rank.
* `HalfGraph`: the half graph on a line.

The proof differs from the paper in the following points.

* The paper assumes that at most one line passes through two distinct points that are not adjacent.
  This is not needed, and it is omitted. So the theory is not literally that of the paper.
* The paper describes the least closed set that contains a given set and counts its elements and
  incidences. Here a closed set with the necessary properties is constructed by adding one element
  at a time.
* In the paper the theory is axiomatized: its models are exactly the rich structures, which can be
  uncountable. Here rich structures are defined only on the set of the natural numbers
  (`P0110.Rich`), and the theory is the complete theory of such a structure, the generic structure.
  It is countably categorical because the automorphism group of the generic structure has finitely
  many orbits on `n`-tuples for every `n`.
* The paper proves simplicity with the theorem of Kim and Pillay, which characterizes nonforking by
  the properties of an independence relation on a monster model. Here it is proved directly that no
  formula has the tree property (`P0110.Rich.isSimple`) and that forking lowers the rank
  (`P0110.Rich.rkOver_lt_of_forks`). Both follow from the independence theorem for finite sets. The
  argument takes place in the generic structure itself and in its elementary extensions. It uses
  neither a monster model nor indiscernible sequences.
* The type of `p i` over `q j` forks for `i < j`, because the formula that says that two points are
  adjacent divides. This is shown with an explicit sequence of points of the second kind. The paper
  proves that a type forks if and only if the rank drops. Here only one direction is proved, because
  the other one is not needed.
* The paper places an infinite half graph on a line of the monster model. Here the generic structure
  contains half graphs of every finite size (`P0110.Rich.exists_halfGraph`), and the order property
  follows by compactness.

The following results of the paper on its theory are not formalized.

* The SU-rank is equal to the dimension that belongs to the predimension (Theorem 6.7). So the
  elements `a` and `b` have SU-rank `101` (Remark 7.3).
* The theory has weak elimination of imaginaries. No infinite group is interpretable in its models,
  and no infinite group is type-definable in `T^eq`. This is part (iii) of the main theorem, and
  Section 8 contains the proof.
* The theory is not CM-trivial (Corollary 9.1). Dependent dividing and stable Kim-forking fail over
  each of its models (Theorem 9.4).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Cardinal

universe u v

namespace P0110

/-- For comparison: every stable theory has stable forking. -/
theorem hasStableForking_of_isStable {L : Language.{u, v}} {T : L.Theory} (h : T.IsStable) :
    T.HasStableForking := fun _ _ _ _ m _ _ _ _ ⟨n, φ, b, hb, ha, hφ⟩ =>
  ⟨n, φ, b, h m n φ, hb, ha, hφ⟩

/-- **Theorem.** There is a complete theory `T` in a finite relational language that has infinite
models, is countably categorical and supersimple of finite SU-rank, and has the following property.
There are elements `a` and `b` of a model of `T` such that the type of `a` over `b` forks over the
empty set, but every formula `φ(x; y)` without parameters for which `φ(x; b, …, b)` belongs to this
type and forks over the empty set has the order property.

There is even a common bound for the SU-ranks of all `m`-tuples: the rank of the type of an
`m`-tuple over any set is at most `200 * m`. -/
theorem exists_theory : ∃ (L : Language.{0, 0}) (T : L.Theory),
    L.IsRelational ∧ Finite (Σ n, L.Relations n) ∧ T.IsComplete ∧
    (∃ M : Theory.ModelType.{0, 0, 0} T, Infinite M) ∧ Cardinal.aleph0.{0}.Categorical T ∧
    T.IsSupersimple ∧ T.HasFiniteSURank ∧
    (∀ (M : Type) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M) (C : Set M),
      ¬ L.SURankGE (200 * m + 1) a C) ∧
    ∃ (M : Type) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T) (a b : M),
      L.TypeForks (fun _ : Fin 1 => a) {b} ∅ ∧
      ∀ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)),
        φ.Realize (Sum.elim (fun _ => a) fun _ => b) → φ.Forks (fun _ => b) ∅ →
          T.HasOrderProperty φ := by
  obtain ⟨S, hS⟩ := exists_rich
  have : Nonempty S.Carrier := ⟨(0 : ℕ)⟩
  -- the points `p 0` and `q 1` of a half graph
  obtain ⟨a, b, hb, hab, -⟩ := hS.exists_halfGraph 2
  obtain ⟨hR, hs⟩ := hab 0 (by norm_num) 1 (by norm_num) (by norm_num)
  obtain ⟨hk, hs₁⟩ := hb 1 (by norm_num)
  refine ⟨Lang, Lang.completeTheory S.Carrier, inferInstance, inferInstance,
    completeTheory.isComplete Lang S.Carrier,
    ⟨.of _ S.Carrier, inferInstanceAs (Infinite S.Carrier)⟩, hS.categorical, hS.isSupersimple,
    hS.hasFiniteSURank, fun M _ _ _ m a C => hS.not_suRankGE a C, S.Carrier, inferInstance,
    inferInstance, inferInstance, a 0, b 1, ?_,
    fun n φ h₁ h₂ => hS.hasOrderProperty hR hs hs₁ h₁ h₂⟩
  exact ⟨1, adjFormula, fun _ => b 1, fun _ => rfl, realize_adjFormula.2 hR,
    (hS.divides_adjFormula hk hs₁).forks⟩

/-- **Theorem.** There is a complete theory in a finite relational language that has infinite
models, is countably categorical, simple, and even supersimple of finite SU-rank, and that does not
have stable forking. -/
theorem main : ∃ (L : Language.{0, 0}) (T : L.Theory),
    L.IsRelational ∧ Finite (Σ n, L.Relations n) ∧ T.IsComplete ∧
    (∃ M : Theory.ModelType.{0, 0, 0} T, Infinite M) ∧ Cardinal.aleph0.{0}.Categorical T ∧
    T.IsSimple ∧ T.IsSupersimple ∧ T.HasFiniteSURank ∧ ¬ T.HasStableForking := by
  obtain ⟨L, T, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -, M, _, _, _, a, b, hf, h⟩ := exists_theory
  refine ⟨L, T, h₁, h₂, h₃, h₄, h₅, h₆.isSimple, h₆, h₇, fun hT => ?_⟩
  -- a finite tuple from the set `{b}` is `b, …, b`
  obtain ⟨n, φ, c, hφ, hc, ha, hφc⟩ := hT M 1 (fun _ => a) {b} ∅ (Set.empty_subset _) hf
  obtain rfl : c = fun _ => b := funext hc
  exact hφ (h n φ ha hφc)

/-- **Two parts of Question 4.7 of Freitag and Mutchnik.** It is not true that all complete
supersimple theories of finite SU-rank have stable forking, and it is not true that all complete,
countably categorical, simple theories in a countable language have stable forking.

Two further parts of the question are not treated here. One is about forking over the empty set
between tuples of SU-rank three, and the other one asks for a counterexample that does not interpret
a group. -/
theorem question_4_7 :
    (¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsSupersimple → T.HasFiniteSURank →
      T.HasStableForking) ∧
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ → T.IsComplete →
      Cardinal.aleph0.{0}.Categorical T → T.IsSimple → T.HasStableForking := by
  obtain ⟨L, T, h₁, h₂, h₃, -, h₅, h₆, h₇, h₈, h₉⟩ := main
  refine ⟨fun h => h₉ (h L T h₃ h₇ h₈), fun h => h₉ (h L T ?_ h₃ h₅ h₆)⟩
  have (n : ℕ) : IsEmpty (L.Functions n) := h₁ n
  have : Countable L.Symbols :=
    inferInstanceAs (Countable ((Σ n, L.Functions n) ⊕ Σ n, L.Relations n))
  exact mk_le_aleph0 (α := L.Symbols)

end P0110
