module

public import Formalized.P0038.Extensions
public import Mathlib.GroupTheory.Subgroup.Simple
import Formalized.P0038.Existence
import Formalized.P0038.OneClass

/-!
# P0038: non-classical groups exist

An infinite group `G` is *non-classical* if it is not abelian and there is a pregeometry `cl` on `G`
whose dimension is the cardinality of `G` such that, for every finite set `A` and all `x` and `y`
outside of `cl A`, some automorphism of the group `G` preserves `cl`, fixes `A` pointwise and maps
`x` to `y`. A vector space of infinite dimension over the field of rational numbers, with the linear
span as the closure, has all these properties except that it is abelian. T. Hyttinen, O. Lessmann
and S. Shelah asked whether non-classical groups exist (*Interpreting groups and fields in some
nonelementary classes*, J. Math. Log. 5 (2005), 1–47, Question 1.12).

**The answer is yes: for every infinite cardinal `κ` there is a non-classical group of cardinality
`κ`** (`P0038.exists_homogeneous_group`, `P0038.exists_isNonclassical`). The question goes on: can
such groups occur in stable homogeneous models or in excellent classes? This second part is open,
and this file says nothing about it.

One countable non-classical group answers two questions of first-order model theory, too:

* *Are quasi-minimal groups abelian?* H. Maesono wondered (*On quasi-minimal ω-stable groups*, RIMS
  Kôkyûroku 1555 (2007), 70–72), and T. Gogacz and K. Krupiński conjectured this (*On regular groups
  and fields*, J. Symb. Log. 79 (2014), 826–844, Conjecture 1). They need not be abelian
  (`P0038.not_forall_isQuasiMinimal_comm`).
* *Are regular groups abelian?* This is a question of A. Pillay and P. Tanović (*Generic stability,
  regularity, and quasiminimality*, in: Models, logics, and higher-dimensional categories, CRM Proc.
  Lecture Notes 53 (2011), 189–211, Section 3). They need not be abelian
  (`P0038.not_forall_isRegularGroup_comm`).

## Main results

The theorems in this file have no hypotheses, except that a cardinal is infinite or uncountable.

* `P0038.exists_homogeneous_group` (Theorem 1.2 of the paper): for every infinite cardinal `κ` there
  are a group `G` of cardinality `κ` that is not abelian and a pregeometry `cl` of dimension `κ` on
  `G`, such that for every finite set `A` and all `x` and `y` outside of `cl A` some automorphism of
  `G` fixes `A` pointwise and maps `x` to `y`. Moreover, all automorphisms of `G` preserve `cl`, the
  closure of the empty set is `{1}`, any two elements other than `1` are conjugate, and `G` is
  simple, torsion-free and divisible.
* `P0038.exists_isNonclassical`: for every infinite cardinal `κ` there is a non-classical group of
  cardinality `κ`.
* `P0038.exists_countable_isNonclassical` (Theorem 1.3 for a group that exists by Theorem 1.2):
  there is a countable non-classical group `G` with an elementary extension of cardinality `ℵ₁` that
  is a quasi-minimal group, such that all elementary extensions of `G` that are sufficiently
  saturated are regular groups. The generic type of these regular groups is unique, definable over
  the empty set and generically stable. None of these groups is abelian.
* `P0038.exists_isQuasiMinimal`, `P0038.not_forall_isQuasiMinimal_comm`,
  `P0038.exists_isRegularGroup`, `P0038.not_forall_isRegularGroup_comm`: the answers to the two
  questions of first-order model theory.
* `P0038.exists_isNonclassical_isRegularGroup`: some regular groups are non-classical.

The file `Formalized.P0038.Extensions` has the theorems for an arbitrary group with a homogeneous
pregeometry, for example Theorem 1.3 for every countable non-classical group
(`P0038.extensions_of_isNonclassical`). It begins with a list of these theorems and of the lemmas of
Section 2 of the paper.

## The notions in Lean

* `ClosureOperator (Set G)` is Mathlib's notion of a closure operator on the subsets of `G`, and
  `cl.IsPregeometry` says that it has finite character and satisfies the exchange axiom. A basis is
  a set `B` with `cl.IsBasisOver ∅ univ B`: it is independent, and its closure is the whole group.
  Any two bases have the same cardinality (`P0038.mk_eq_mk_of_isBasisOver`), and this is the
  dimension.
* `P0038.IsNonclassical G` is the definition of a non-classical group.
  `P0038.IsHomogeneousPregeometry G cl` is the weaker hypothesis of Section 2 of the paper: the
  dimension is infinite, and the automorphisms in the condition of homogeneity need not preserve
  `cl`.
* The language of groups is `FirstOrder.Language.group`, and every group is a structure for this
  language by `TauCeti.Group.structureOfGroup`. `G ↪ₑ[Language.group] M` is the type of the
  elementary embeddings, so an elementary extension of `G` is a group `M` with such an embedding.
* `P0038.IsQuasiMinimal M`: the group `M` is uncountable, and every subset that is definable with
  parameters is countable or has a countable complement.
* `Language.group.IsMonster κ C`: the group `C` is `κ`-saturated and strongly `κ`-homogeneous. This
  is the meaning of "sufficiently saturated", for an uncountable cardinal `κ`.
* Global types are defined in `Formalized.Common.InvariantTypes`, and the notions for the regular
  group (`P0038.IsStronglyRegular`, `P0038.IsGenericallyStable`, `P0038.IsRegularGroup`) in
  `Formalized.P0038.GenericType`. In the literature a strongly regular type may be invariant over a
  small set `A` that is not empty. This is `P0038.IsStronglyRegularOver κ A p` in
  `Formalized.P0038.Unique`. The uniqueness of the generic type is proved for this wider notion.

## The proof

*The closure.* Let `G` be a group, `D` a division ring of characteristic zero, and `γ` a
homomorphism from `G` to the multiplicative group of `D` whose image generates `D` as a division
ring (`P0038.Pair`). A *derivation* is a map `c : G → D` with `c (x * y) = c x + γ x * c y`. In the
files it is called a cocycle. An element is in the closure of `A` if every derivation that vanishes
on `A` vanishes at this element. This is a form of linear dependence, and so it is a pregeometry
(`Formalized.P0038.Group.Closure`).

*One step.* Let `A` be a finite subset of `G` with the closure `F`, and let `x` and `y` be outside
of `F`. If the pair is *good*, then there is an isomorphism from the subgroup generated by `F` and
`x` to the subgroup generated by `F` and `y` that is the identity on `F` and maps `x` to `y`, and it
extends to the generated division subrings (`Formalized.P0038.Group.Type`). We take two copies of
`G` and form their amalgamated product along this isomorphism. It has to be the group of a good pair
again, and the closure must not change on the old group. For this purpose the division ring of the
new group is constructed from two copies of `D` over a common division subring. It plays the role of
the universal field of fractions of their coproduct (`Formalized.P0038.Field.CoproductField`,
`Formalized.P0038.Amalgam.Step`). To see that the new pair is good, one has to carry along all
division rings that arise from `D` when bimodules with an action of `G` are added, one after
another. They play the role of the universal fields of fractions of tensor rings
(`Formalized.P0038.Field.TensorField`, `Formalized.P0038.Frame.Defs`,
`Formalized.P0038.Frame.StepDefs`). All these division rings are characterized by properties of
additive maps, and their existence comes from a theorem on Sylvester rank functions
(`Formalized.P0038.Field.Exists`), whose proof is copied from another project
(`Formalized/Vendor/ClareLabMath`).

*The countable group.* The group is the union of a sequence of good pairs. It begins with an
infinite cyclic group. Every step extends countably many partial isomorphisms and adds an element
that is independent of the old group. In this way the partial isomorphisms grow to automorphisms of
the union, and the dimension becomes infinite (`Formalized.P0038.Group.Main`). For `a ≠ 1` and `b`
outside of the closure of `a`, the element `b * a * b⁻¹` is outside of this closure, too. So the
center is trivial, and by homogeneity any two elements other than `1` are conjugate
(`Formalized.P0038.Group.Further`). The other properties of the group follow by elementary group
theory (`Formalized.P0038.OneClass`).

*All infinite cardinalities.* The countable group has elementary extensions of all infinite
cardinalities `κ` that contain an independent set with `κ` elements, for the closure operator of the
generic type, and that have enough automorphisms (`Formalized.P0038.Cardinalities`). This closure
operator is defined by formulas of the language of groups, and so all automorphisms preserve it
(`Formalized.P0038.Invariant`).

*The quasi-minimal group and the regular groups* are treated in `Formalized.P0038.Extensions`.

## Differences from the paper

* **The proof of the existence is another one.** The paper works with locally indicable groups. It
  takes their Hughes-free division rings from the literature, glues many copies of a group along a
  tree in every step, and controls the new groups with the help of homology and Betti numbers. Here
  the division ring is constructed together with the group, as described above. Local indicability,
  homology and Betti numbers are not used. It is not claimed that the countable group is the group
  `G(ω)` of the paper, or that it is locally indicable.
* The paper proves the theorem with groups `G(S)`, for infinite sets `S`, and with the closure
  operator that comes from derivations. Here it is proved with one countable group. The groups in
  `P0038.exists_homogeneous_group` are elementary extensions of this group, as in Remark 2.7 of the
  paper, and `cl` is the closure operator of the generic type.
* The results of the paper on its own groups `G(S)` and on group algebras are in other files:
  Theorem 1.4 (`G(S)` is an elementary submodel of `G(T)` for all infinite sets `S ⊆ T`) in
  `Formalized.P0038.GroupsOnSets`, Proposition 4.8 (for an uncountable set `T`, the closures of the
  elements other than `1` of `G(T)` have the cardinality of `T`, and `G(T)` is not quasi-minimal) in
  `Formalized.P0038.Plus.Large`, and Theorem 1.5 (locally indicable groups are `L²`-subgroup rigid)
  in `Formalized.P0038.Rigidity`. Of Theorem 4.5 the files prove that `G(S)` has the cardinality of
  `S` (`P0038.mk_gGroup`), that it is not abelian (`P0038.exists_mul_ne_gGroup`), that it is
  homogeneous (`P0038.GGroup.exists_mulEquiv`) and that all automorphisms preserve the closure
  (`P0038.image_hughesClosure`). Not in Lean are the other properties of the groups `G(S)` in
  Theorem 4.5, above all that they are locally indicable, the theory of good groups on which they
  depend (Theorem 4.1 and Sections 6 to 9), and Remark 4.9 (the tree property of the second kind).
* The `ν`-saturated non-classical groups in Remark 2.7 of the paper are obtained only for successor
  cardinals `ν`, not for every regular uncountable `ν`. The example in Remark 2.6 is not in Lean.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Set
open scoped Cardinal

namespace P0038

attribute [local instance] TauCeti.Group.structureOfGroup

/-! ### Non-classical groups -/

/-- **Theorem 1.2 of the paper: non-classical groups exist in all infinite cardinalities.** Let `κ`
be an infinite cardinal. There are a group `G` of cardinality `κ` that is not abelian and a
pregeometry `cl` on `G` with a basis of cardinality `κ` that have the following properties.

1. For every finite set `A` and all `x` and `y` outside of `cl A` some automorphism of `G` fixes `A`
   pointwise and maps `x` to `y`.
2. Every automorphism of `G` preserves `cl`.
3. The closure of the empty set is `{1}`, and any two elements of `G` other than `1` are conjugate.
   Moreover, `G` is simple, torsion-free and divisible. -/
theorem exists_homogeneous_group {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ (G : Type u) (_ : Group G) (cl : ClosureOperator (Set G)),
      #G = κ ∧ (∃ a b : G, a * b ≠ b * a) ∧ cl.IsPregeometry ∧
      (∃ B : Set G, cl.IsBasisOver ∅ univ B ∧ #B = κ) ∧
      -- 1.
      (∀ A : Set G, A.Finite → ∀ x y : G, x ∉ cl A → y ∉ cl A →
        ∃ σ : G ≃* G, (∀ a ∈ A, σ a = a) ∧ σ x = y) ∧
      -- 2.
      (∀ (σ : G ≃* G) (A : Set G), σ '' cl A = cl (σ '' A)) ∧
      -- 3.
      cl ∅ = {1} ∧ (∀ a b : G, a ≠ 1 → b ≠ 1 → IsConj a b) ∧ IsSimpleGroup G ∧
      (∀ a : G, a ≠ 1 → ∀ n : ℕ, n ≠ 0 → a ^ n ≠ 1) ∧
      ∀ (a : G) (n : ℕ), n ≠ 0 → ∃ b : G, b ^ n = a := by
  obtain ⟨G₀, _, cl₀, hG₀, h₀, hcomm₀, hconj₀⟩ := exists_countable_group.{u}
  obtain ⟨G, _, cl, ⟨f⟩, hG, h, hB, hcl, hempty, hconj⟩ :=
    h₀.exists_extension hcomm₀ hconj₀ hκ ((Cardinal.mk_le_aleph0_iff.2 hG₀).trans hκ)
  have hcomm := exists_mul_ne_mul f hcomm₀
  have : Nontrivial G := Cardinal.one_lt_iff_nontrivial.1
    (hG ▸ Cardinal.one_lt_aleph0.trans_le hκ)
  exact ⟨G, inferInstance, cl, hG, hcomm, h.isPregeometry, hB, h.exists_mulEquiv, hcl, hempty,
    hconj, isSimpleGroup_of_isConj hconj, fun _ ha _ hn => pow_ne_one_of_isConj hconj hcomm ha hn,
    fun a _ hn => exists_pow_eq_of_isConj hconj hcomm a hn⟩

/-- **The answer to the question of Hyttinen, Lessmann and Shelah.** For every infinite cardinal `κ`
there is a non-classical group of cardinality `κ`. -/
theorem exists_isNonclassical {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ∃ (G : Type u) (_ : Group G), IsNonclassical G ∧ #G = κ := by
  obtain ⟨G, _, cl, rfl, hcomm, hpre, hB, hhom, hcl, -⟩ := exists_homogeneous_group hκ
  refine ⟨G, inferInstance, ⟨Cardinal.infinite_iff.2 hκ, hcomm, cl, hpre, hB, ?_⟩, rfl⟩
  intro A hA x y hx hy
  obtain ⟨σ, hσ⟩ := hhom A hA x y hx hy
  exact ⟨σ, hcl σ, hσ⟩

/-- **One countable group for three questions** (Theorems 1.2 and 1.3 of the paper). There is a
countable non-classical group `G` with the following properties.

1. `G` has an elementary extension of cardinality `ℵ₁` that is a quasi-minimal group and is not
   abelian.
2. For every uncountable cardinal `κ` there is an elementary extension of `G` that is `κ`-saturated
   and strongly `κ`-homogeneous.
3. Let `C` be such an extension. Then `C` is a regular group and is not abelian. It has exactly one
   global type `p` such that `(p(x), x = x)` is strongly regular, and `p` is definable over the
   empty set and generically stable. -/
theorem exists_countable_isNonclassical :
    ∃ (G : Type u) (_ : Group G), Countable G ∧ IsNonclassical G ∧
      -- 1.
      (∃ (M : Type u) (_ : Group M), Nonempty (G ↪ₑ[Language.group] M) ∧ #M = ℵ₁ ∧
        IsQuasiMinimal M ∧ ∃ a b : M, a * b ≠ b * a) ∧
      -- 2.
      (∀ κ : Cardinal.{u}, ℵ₀ < κ → ∃ (C : Type u) (_ : Group C),
        Nonempty (G ↪ₑ[Language.group] C) ∧ Language.group.IsMonster κ C) ∧
      -- 3.
      ∀ (C : Type u) [Group C] (_ : G ↪ₑ[Language.group] C) (κ : Cardinal.{u}), ℵ₀ < κ →
        Language.group.IsMonster κ C → IsRegularGroup κ C ∧ (∃ a b : C, a * b ≠ b * a) ∧
          ∃ p : Language.group.GlobalType C Unit,
            IsStronglyRegular κ p ∧ (∀ q, IsStronglyRegular κ q → q = p) ∧
              IsDefinableOverEmpty p ∧ IsGenericallyStable p := by
  obtain ⟨G, _, hG, hcard⟩ := exists_isNonclassical.{u} le_rfl
  have : Countable G := Cardinal.mk_le_aleph0_iff.1 hcard.le
  obtain ⟨hM, hC⟩ := extensions_of_isNonclassical hG
  obtain ⟨cl, h, -⟩ := hG.exists_isHomogeneousPregeometry
  refine ⟨G, inferInstance, inferInstance, hG, hM, fun κ hκ => ?_, hC⟩
  obtain ⟨C, _, hf, hC⟩ := exists_regular_extension h hκ
  exact ⟨C, inferInstance, hf, hC.2.1⟩

/-! ### Quasi-minimal groups -/

/-- **There is a quasi-minimal group that is not abelian.** It has the cardinality `ℵ₁`. -/
theorem exists_isQuasiMinimal :
    ∃ (M : Type u) (_ : Group M), IsQuasiMinimal M ∧ #M = ℵ₁ ∧ ∃ a b : M, a * b ≠ b * a := by
  obtain ⟨_, _, -, -, ⟨M, _, -, hcard, hM, hcomm⟩, -⟩ := exists_countable_isNonclassical.{u}
  exact ⟨M, inferInstance, hM, hcard, hcomm⟩

/-- **Quasi-minimal groups need not be abelian.** This refutes Conjecture 1 of T. Gogacz and
K. Krupiński, *On regular groups and fields*, J. Symb. Log. 79 (2014), 826–844. -/
theorem not_forall_isQuasiMinimal_comm :
    ¬ ∀ (M : Type u) [Group M], IsQuasiMinimal M → ∀ a b : M, a * b = b * a :=
  not_forall_isQuasiMinimal_comm_of_exists_isNonclassical
    ((exists_isNonclassical le_rfl).imp fun _ => Exists.imp fun _ => And.left)

/-! ### Regular groups -/

/-- **For every uncountable cardinal `κ` there is a regular group with respect to `κ` that is not
abelian.** This is a group that is `κ`-saturated and strongly `κ`-homogeneous and that has a
strongly regular type. -/
theorem exists_isRegularGroup {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    ∃ (C : Type u) (_ : Group C), IsRegularGroup κ C ∧ ∃ a b : C, a * b ≠ b * a := by
  obtain ⟨_, _, -, -, -, hex, hC⟩ := exists_countable_isNonclassical.{u}
  obtain ⟨C, _, ⟨f⟩, hκC⟩ := hex κ hκ
  obtain ⟨h, hcomm, -⟩ := hC C f κ hκ hκC
  exact ⟨C, inferInstance, h, hcomm⟩

/-- **Regular groups need not be abelian.** This answers the question in Section 3 of A. Pillay and
P. Tanović, *Generic stability, regularity, and quasiminimality*, in: Models, logics, and
higher-dimensional categories, CRM Proc. Lecture Notes 53 (2011), 189–211. -/
theorem not_forall_isRegularGroup_comm {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    ¬ ∀ (C : Type u) [Group C], IsRegularGroup κ C → ∀ a b : C, a * b = b * a :=
  not_forall_isRegularGroup_comm_of_exists_isNonclassical
    ((exists_isNonclassical le_rfl).imp fun _ => Exists.imp fun _ => And.left) hκ

/-- **Some regular groups are non-classical.** For every cardinal `μ` there is a non-classical group
that is a regular group with respect to some cardinal `ν ≥ μ`. -/
theorem exists_isNonclassical_isRegularGroup (μ : Cardinal.{u}) :
    ∃ (N : Type u) (_ : Group N) (ν : Cardinal.{u}), IsNonclassical N ∧ μ ≤ ν ∧
      IsRegularGroup ν N := by
  obtain ⟨_, _, hG, -⟩ := exists_isNonclassical.{u} le_rfl
  obtain ⟨_, h, -⟩ := hG.exists_isHomogeneousPregeometry
  obtain ⟨N, _, ν, -, hN⟩ := h.exists_isNonclassical_isRegularGroup hG.2.1 μ
  exact ⟨N, inferInstance, ν, hN⟩

end P0038
