module

public import Formalized.P0009.Defs
import Formalized.P0009.Converse
import Formalized.P0009.Forward
import Formalized.P0009.Trees

/-!
# P0009: NSOP₃ theories are NSOP₂

M. Džamonja and S. Shelah, *On ◁\*-maximality*, Ann. Pure Appl. Logic 125 (2004), 119–158
(arXiv:math/0009087), define the properties SOP₂ and SOP₁, show in Claim 2.3 that SOP₃ implies SOP₂
and that SOP₂ implies SOP₁, and ask in Question 2.4 whether these implications can be reversed. The
first half of the question is also the first question of Problem 1.5 in S. Mutchnik, *On NSOP₂
theories*, J. Eur. Math. Soc. 28 (2026), 3475–3498:

*Is every complete NSOP₃ theory NSOP₂? In other words, does every complete theory with SOP₂ have
SOP₃?*

The two properties may belong to different formulas. The answer is yes. This is a theorem of
A. Chernikov, *SOP₂ = SOP₃*, 2026, arXiv:2608.13291 (https://arxiv.org/abs/2608.13291), Theorem 1.1.

## The notions in Lean

The textbooks define these properties in a monster model. Here the tuples may lie in any model of
the theory. For complete theories this is the same by compactness. All tuples are finite.

* A formula `φ(x; y)`, whose variables are divided into the tuples `x` and `y`, is a formula with
  the variables `α ⊕ β`. It is true for the tuples `a` and `b` if `φ.Realize (Sum.elim a b)` holds.
* `T.IsComplete`: the theory `T` is satisfiable, and every sentence or its negation follows from it.
* `T.IsNSOP2`: no formula `φ(x; y)` has SOP₂ in a model of `T`. The property *SOP₂* means that there
  are tuples `bₛ` for all finite sequences `s` of zeros and ones such that for every `s` some tuple
  satisfies the formulas `φ(x; bₜ)` for all initial segments `t` of `s`, but no tuple satisfies both
  `φ(x; bₛ)` and `φ(x; bₜ)` if none of the sequences `s` and `t` is an initial segment of the other.
  (The source uses sequences of arbitrary natural numbers. This gives the same property; see
  `Formalized.P0009.Trees`.)
* `T.HasStrongOrderProperty 3`: some formula `φ(x; y)`, where `x` and `y` have the same length, has
  SOP₃ in a model of `T`. The property *SOP₃* means that there are tuples `b₀, b₁, …` such that
  `φ(bᵢ; bⱼ)` is true for all `i < j`, but there are no tuples `a₀, a₁, a₂` such that `φ(a₀; a₁)`,
  `φ(a₁; a₂)` and `φ(a₂; a₀)` are true. A theory is NSOP₃ if it does not have this property.

The definition of `IsNSOP2` is in `Formalized.P0009.Defs`, and that of `HasStrongOrderProperty` is
in `Formalized.P0091.StrictOrder`.

## Main results

* `P0009.answer`: every complete NSOP₃ theory is NSOP₂.
* `P0009.isNSOP2_iff`: a complete theory is NSOP₂ if and only if it is NSOP₃.

The proofs do not use that the theory is complete.

## The proof

The proof that SOP₂ implies SOP₃ has the same two cases and the same formulas for SOP₃ as the
source, but it does not use indiscernible trees. The source starts with a tree of indiscernibles
that also has leaves (I. Kaplan, N. Ramsey and P. Simon, *Generic stability independence and
treeless theories*, Forum Math. Sigma 12 (2024), Lemma 3.8), whose existence depends on a theorem of
Ramsey type for trees. Here an induction with the pigeonhole principle and Ramsey's theorem for
sequences give the finite configurations that are needed.

* `Triangles`: a criterion for SOP₃ (Lemma 2.3 of the source).
* `Mirror`: long chains of nodes in the binary tree such that for every node of the chain the later
  nodes have a copy that looks the same over the earlier nodes, but is not comparable with the later
  nodes.
* `Blocks`: the sequences of nodes for the second case, by Ramsey's theorem. They take the place of
  Lemma 3.1 of the source.
* `Forward`: the two cases.
* `Trees`: SOP₂ with trees of sequences of natural numbers is the same property.
* `Converse`: SOP₃ implies SOP₂. If `R(z; z')` has SOP₃, then the formula `R(y₀; x) ∧ R(x; y₁)`,
  which says that `x` lies between `y₀` and `y₁`, has SOP₂.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language

namespace P0009

variable {L : Language.{u, v}} {T : L.Theory}

/-- **Theorem.** A complete theory is NSOP₂ if and only if it is NSOP₃. In other words, some formula
`φ(x; y)` has the property SOP₂ in a model of `T` if and only if some formula `ψ(z; z')` has the
property SOP₃ in a model of `T`. The two formulas may be different. -/
theorem isNSOP2_iff (_ : T.IsComplete) : T.IsNSOP2 ↔ ¬ T.HasStrongOrderProperty 3 := by
  refine ⟨fun h h' => ?_, fun h m n φ hφ => h hφ.hasStrongOrderProperty_three⟩
  obtain ⟨m, n, φ, hφ⟩ := h'.exists_hasSOPTwo
  exact h m n φ hφ

/-- **Theorem.** Every complete NSOP₃ theory is NSOP₂. -/
theorem answer (hT : T.IsComplete) (h : ¬ T.HasStrongOrderProperty 3) : T.IsNSOP2 :=
  (isNSOP2_iff hT).2 h

end P0009
