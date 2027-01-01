module

public import Formalized.P0066.AnExp
public import Formalized.P0066.Complements
public import Formalized.P0066.Formulas
public import Formalized.P0066.Generic
public import Formalized.P0066.Subgroups

/-!
# P0066: a two-dimensional definable group that is not the product of two definable subgroups

Let `G` be an abelian torsion-free group of dimension two that is definable in an o-minimal
structure. Are there definable subgroups `H` and `A` of dimension one such that `G` is their direct
product? Conversano conjectured that this is so (A. Conversano, *Nilpotent groups, o-minimal Euler
characteristic, and linear algebraic groups*, J. Algebra 587 (2021), 295–309, Conjecture 4.1). In
that paper it is assumed that the o-minimal structure expands a real closed field. According to
M. J. Edmundo (*Solvable groups definable in o-minimal structures*, J. Pure Appl. Algebra 185
(2003), 103–145), the question was asked by Y. Peterzil and C. Steinhorn (*Definable compactness and
definable subgroups of o-minimal groups*, J. Lond. Math. Soc. 59 (1999), 769–786).

The answer is no, even if the structure expands the field of real numbers. There is a continuous
function `F` of two variables such that the expansion `(ℝ, ≤, +, ·, exp, F)` of the real exponential
field is o-minimal, such that `ℝ ^ 2` with the operation
`(x, s) * (y, t) = (x + y, s + t + F (x, y))` is an abelian torsion-free group, and such that
`{0} × ℝ` is the only definable subgroup of dimension one of this group.

## The notions in Lean

* A *structure* is a structure in the sense of Mathlib, for a first-order language `L`, and
  *definable* means definable with parameters. All structures here have the universe `ℝ`. The
  assumptions `L.IsOrdered` and `L.OrderedStructure ℝ` say that `L` has a symbol for the order and
  that it is interpreted by the usual order of `ℝ`. That the structure expands the field of real
  numbers means that, in addition, the graphs of `+` and `·` are definable without parameters.
* `L.IsOMinimal ℝ` is the definition of the library PaperLib: every definable subset of `ℝ` is a
  finite union of points and intervals.
* `L.InterpGroup ℝ Γ` (see `Formalized.Common.DefinableGroup`) consists of a definable set `carrier`
  of tuples of real numbers and a map `proj` of `carrier` onto the group `Γ` such that equality and
  multiplication are definable. If `proj` is injective on `carrier`
  (`InterpGroup.IsDefinableGroup`), then `Γ` is a copy of a definable group with the underlying set
  `carrier`. For a subset `S` of `Γ`, `InterpGroup.IsDefinable S` says that the set of all tuples in
  `carrier` that are mapped into `S` is definable.
* `oDim S` is the dimension of the set `S ⊆ ℝ ^ n`: the largest number `d` such that some projection
  of `S` to `d` coordinates has nonempty interior.
* `IsCompl H A` for subgroups `H` and `A` says that their intersection is trivial and that they
  generate the whole group. In an abelian group this means that the group is the direct product of
  `H` and `A`.

The file `Formalized.P0066.Source`, which is not imported here, states the conjecture with the
definitions of a textbook, in particular with the dimension by cells. It proves that these
definitions agree with those used here, and that the conjecture is false.

## Main results

* `P0066.exists_not_split`: the answer to the question.
* `P0066.exists_counterexample`: the counterexample. There is a bounded sequence `a` of real numbers
  such that the structure `(ℝ, ≤, +, ·, exp, F a)` is o-minimal and `{0} × ℝ` is the only definable
  subgroup of dimension one of the group `Gr a`, which is `ℝ ^ 2` with the operation above for the
  function `F = F a`. Moreover, the definable cocycle `F a` is not the coboundary of a definable
  function: there is no definable `b` with `F a (x, y) = b (x + y) - b x - b y` for all `x` and `y`.
* `P0066.shear`, `P0066.shear_injective` and `P0066.definable_shear`: for all `c`, the maps
  `(x, s) ↦ (x, s + c x)` are automorphisms of the group `Gr a`. So this group has an infinite
  definable family of definable automorphisms, although it is not such a direct product; compare
  Proposition 4.2 in the preprint arXiv:1904.09738v2 of the paper of Conversano.
* `P0066.Source.conjecture_4_1_false`, in `Formalized.P0066.Source`: the conjecture, stated with the
  definitions of the textbook, is false.

## The proof

The proof is divided into the following files.

* `Formalized.P0066.Defs`: for a bounded sequence `a` of real numbers, the function `B a`, the
  function `F a (x, y) = B a (x + y) - B a x - B a y`, the number `T a = B a 1` and the structure
  `(ℝ, ≤, +, ·, exp, F a)`.
* `Formalized.P0066.Cocycle`: `B a x` and `F a (x, y)` depend linearly on the coefficients `a`, and
  the functions `B a` and `F a` are definable in the structure `ℝ_an,exp`, the expansion of the real
  field by the exponential function and all restricted analytic functions.
* `Formalized.P0066.AnExp`: the structure `ℝ_an,exp` is o-minimal. This is a theorem of L. van den
  Dries, A. Macintyre and D. Marker (*The elementary theory of restricted analytic fields with
  exponentiation*, Ann. of Math. 140 (1994), 183–205), which is proved in PaperLib. So the
  structure `(ℝ, ≤, +, ·, exp, F a)` is o-minimal as well.
* `Formalized.P0066.Subgroups`: a definable subgroup of `Gr a` of dimension one other than
  `{0} × ℝ` is the graph of a function `B a x + c x`. Since the derivative of `B a` at `0` is `0`,
  the number `T a` can be computed from the function `B a x + c x` without knowing `c`: subtract the
  derivative at `0` from the value at `1`. It follows that the set `{T a}` is definable without
  parameters in the structure `(ℝ, ≤, +, ·, exp, F a)`.
* `Formalized.P0066.Family`, `Formalized.P0066.Dist`, `Formalized.P0066.LimMin` and
  `Formalized.P0066.Weight`: families `h a` of definable functions have *weight* `k` if, for every
  `m`, the gradient of `h a w` in the first `m` coefficients of `a` is, at almost every point, a
  limit of linear combinations of the gradients of `k` values of `F a`. We show how the weight
  changes if we pass to limits, to minima and to the distances to intersections and projections of
  closed sets.
* `Formalized.P0066.DimensionDrop` and `Formalized.P0066.Formulas`: for every formula there is a
  number `k` such that the distance to the set that the formula defines has the weight `k`. It is
  important that `k` does not depend on `m`.
* `Formalized.P0066.Interpolation`: for every `k` there is an `m` such that the gradient of `T a` in
  the first `m` coefficients is not a limit of linear combinations of the gradients of `k` values of
  `F a`.
* `Formalized.P0066.Generic`: hence every formula defines the set `{T a}` only for a set of
  sequences `a` of measure zero. Since there are only countably many formulas, there is a sequence
  `a` for which no formula defines `{T a}`.
* `Formalized.P0066.Complements`: the automorphisms, and the statement on coboundaries.
* `Formalized.P0066.Analytic`: the points at which the functions `F a` are analytic. This is not
  used in the proof, and the file is not imported here.

This follows the paper *Torsion-free abelian groups definable in o-minimal structures need not
split*, with these differences.

* The main example of the paper is polynomially bounded, and the group there is an extension of the
  multiplicative group of the positive real numbers by the additive group. The example here has the
  exponential function, like the one in Section 7 of the paper. Instead of `ℝ_an,exp` the paper
  uses the expansion of the real field by convergent generalized power series, in Section 7
  together with the exponential function. The o-minimality of these structures is due to L. van den
  Dries and P. Speissegger. So the functions `B a` are different.
* Here `F a` is continuous, and it is analytic outside of the lines `x = 0`, `y = 0` and
  `x + y = 0` (`P0066.analyticAt_F`). But if the numbers `a j` are nonnegative and not all zero,
  then `F a` is not analytic at the point `(0, 1)` (`P0066.not_analyticAt_F`). Remark 7.4 of the
  paper explains how to choose `F` analytic.
* As in the paper, the coefficients are chosen at random. Here there is one sequence of
  coefficients, and its first `m` terms vary. In the paper the coefficients are divided into
  blocks, and one block varies.
* The proof of the statement in `Formalized.P0066.Interpolation` is different, because the
  functions are different.
* The paper proves more, and this is not formalized: the polynomially bounded example, and the
  results of the last section on the shape and on the automorphisms of the groups that are not such
  direct products.
-/

@[expose] public section

namespace P0066

open Set FirstOrder Language

/-- There is a bounded sequence `a` such that no formula without parameters defines the set `{T a}`
in the structure `(ℝ, ≤, +, ·, exp, F a)`. -/
theorem exists_forall_sat_ne_T :
    ∃ a : Seq, Bdd a ∧ ∀ φ : Lc.BoundedFormula Empty 1, Sat a φ ≠ {w | w 0 = T a} :=
  exists_forall_sat_ne isDefinableFun_exp_anExp isDefinableFun_tsum_anExp
    (exists_wt_dst_sat isDefinableFun_exp_anExp isDefinableFun_tsum_anExp)

/-- **The counterexample.** There is a bounded sequence `a` with the following properties.

1. The function `F a` is continuous, and the structure `(ℝ, ≤, +, ·, exp, F a)` is o-minimal.
2. A subgroup of the group `Gr a` is definable and of dimension one if and only if it is the
   subgroup `{0} × ℝ`.
3. There is no definable function `b` such that `F a (x, y) = b (x + y) - b x - b y` for all `x`
   and `y`. -/
theorem exists_counterexample :
    ∃ a : Seq, Bdd a ∧ Continuous (fun p : ℝ × ℝ ↦ F a p.1 p.2) ∧ letI := str a
      Lc.IsOMinimal ℝ ∧
      (∀ H : Subgroup (Gr a), ((interp a).IsDefinable (H : Set (Gr a)) ∧
        oDim {x | x ∈ (interp a).carrier ∧ (interp a).proj x ∈ H} = 1) ↔ H = Gr.vert a) ∧
      ∀ b : ℝ → ℝ, (univ : Set ℝ).Definable Lc {w : Fin 2 → ℝ | w 1 = b (w 0)} →
        ¬ ∀ x y, F a x y = b (x + y) - b x - b y := by
  obtain ⟨a, ha, h⟩ := exists_forall_sat_ne_T
  refine ⟨a, ha, continuous_F ha,
    isOMinimal_str isDefinableFun_exp_anExp isDefinableFun_tsum_anExp ha,
    fun H ↦ ⟨fun hH ↦ ?_, ?_⟩, fun b hb ↦ ?_⟩
  · exact eq_vert_of_oDim_eq_one isDefinableFun_exp_anExp isDefinableFun_tsum_anExp ha h hH.1 hH.2
  · rintro rfl
    exact ⟨isDefinable_vert a, oDim_vert a⟩
  · exact not_coboundary isDefinableFun_exp_anExp isDefinableFun_tsum_anExp ha h hb

/-- **The answer to the question is no.** There is an o-minimal expansion of the field of real
numbers, and in this structure a definable group of dimension two that is abelian and torsion-free
and that is not the direct product of two definable subgroups of dimension one.

The first two conditions say that the addition and the multiplication of real numbers are definable
without parameters. So the structure expands the field of real numbers. -/
theorem exists_not_split :
    ∃ (L : Language.{0, 0}) (_ : L.IsOrdered) (_ : L.Structure ℝ) (_ : L.OrderedStructure ℝ)
      (_ : L.IsOMinimal ℝ) (Γ : Type) (_ : CommGroup Γ) (D : L.InterpGroup ℝ Γ),
      (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 + v 1 = v 2} ∧
      (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | v 0 * v 1 = v 2} ∧
      D.IsDefinableGroup ∧ oDim D.carrier = 2 ∧
      (∀ g : Γ, ∀ k : ℕ, k ≠ 0 → g ^ k = 1 → g = 1) ∧
      ¬ ∃ H A : Subgroup Γ, D.IsDefinable H ∧ D.IsDefinable A ∧
          oDim {x | x ∈ D.carrier ∧ D.proj x ∈ H} = 1 ∧
          oDim {x | x ∈ D.carrier ∧ D.proj x ∈ A} = 1 ∧ IsCompl H A := by
  obtain ⟨a, -, -, homin, h, -⟩ := exists_counterexample
  let := str a
  refine ⟨Lc, inferInstance, str a, orderedStructure_str a, homin, Gr a, inferInstance, interp a,
    dfn_rel .add, dfn_rel .mul, isDefinableGroup_interp a, oDim_interp a, Gr.eq_one_of_pow, ?_⟩
  rintro ⟨H, A, hH, hA, hH1, hA1, hHA⟩
  obtain rfl := (h H).1 ⟨hH, hH1⟩
  obtain rfl := (h A).1 ⟨hA, hA1⟩
  exact Gr.vert_ne_bot (by simpa using hHA.inf_eq_bot)

end P0066
