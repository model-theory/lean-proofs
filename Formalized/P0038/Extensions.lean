module

public import Formalized.P0038.Cardinalities
public import Formalized.P0038.Centralizers

/-!
# P0038: from a non-classical group to a quasi-minimal group and to a regular group

This file has the main theorems of Section 2 of the paper on P0038. They start from a group `G` with
a homogeneous pregeometry, for example a non-classical group, and lead to a quasi-minimal group and
to regular groups. That there is such a group `G` that is not abelian is Theorem 1.2 of the paper.
It is proved in `Formalized.P0038`, and there the theorems of this file are applied to it.

* `P0038.exists_quasiMinimal_extension` (Theorem 1.3 (a) of the paper): if `G` is countable and not
  abelian, and all its automorphisms preserve `cl`, then `G` has an elementary extension of
  cardinality `ℵ₁` that is a quasi-minimal group and is not abelian. The theorem
  `P0038.IsNonclassical.exists_isQuasiMinimal` in `Formalized.P0038.QuasiMinimal` says the same for
  every countable non-classical group.
* `P0038.regular_extension` (Theorem 1.3 (b) and Proposition 2.5): let `C` be an elementary
  extension of `G` that is `κ`-saturated and strongly `κ`-homogeneous for an uncountable cardinal
  `κ`. Then `C` is a regular group. Its generic type consists of the formulas `φ(x)` with parameters
  such that every element of `C` is a product of two elements that satisfy `φ`. It is strongly
  regular, definable over the empty set and generically stable, and it is the only type that is
  strongly regular over some small set.
* `P0038.exists_regular_extension`: such an extension `C` exists for every `κ`.
* `P0038.extensions_of_isNonclassical` (Theorem 1.3): both parts together, for every countable
  non-classical group.
* `P0038.IsNonclassical.exists_isNonclassical` (Remark 2.7, in `Formalized.P0038.Cardinalities`):
  if `G` is a non-classical group, then for every infinite cardinal `κ` there is a non-classical
  group of cardinality `κ` that is elementarily equivalent to `G`. It is an elementary extension of
  `G` if `κ` is at least the cardinality of `G`. If `κ ^ lam ≤ κ` for an infinite cardinal `lam`,
  then it can be chosen `lam⁺`-saturated and strongly `lam⁺`-homogeneous
  (`P0038.IsHomogeneousPregeometry.exists_isNonclassical_isMonster`). The paper says this for every
  regular uncountable cardinal `ν` with `κ ^ (<ν) = κ`, and here only the case `ν = lam⁺` is proved.
  So some of the regular groups in Theorem 1.3 (b) are themselves non-classical
  (`P0038.IsHomogeneousPregeometry.exists_isNonclassical_isRegularGroup`).
* `P0038.not_forall_isQuasiMinimal_comm_of_exists_isNonclassical` and
  `P0038.not_forall_isRegularGroup_comm_of_exists_isNonclassical`: one non-classical group, of any
  cardinality, is enough to see that quasi-minimal groups and regular groups need not be abelian.
* `P0038.not_isSaturated_of_isQuasiMinimal` (in `Formalized.P0038.Centralizers`): no elementary
  extension of a group that is not abelian is both quasi-minimal and `ℵ₁`-saturated. So the group in
  Theorem 1.3 (a) is not `ℵ₁`-saturated, and the groups in Theorem 1.3 (b) are not quasi-minimal.
* `P0038.IsNonclassical.not_isNSOP` (in `Formalized.P0038.Centralizers`): the theory of a
  non-classical group has the strict order property. This is known.

Lemma 2.1 of the paper is in `Formalized.P0038.Defs`: closed sets are subgroups, a definable set is
small or large, and it is large if and only if every element is a product of two of its elements.
Lemma 2.2 is `P0038.exists_isClosedCopy_range_eq`, and Lemma 2.3 is `P0038.exists_chain`. The file
`Formalized.P0038.Example` shows that the vector spaces of infinite dimension over the field of
rational numbers have a pregeometry with the properties in these theorems. They are abelian.

## The proof

*The quasi-minimal group.* The paper constructs a chain of copies of `G` of length `ω₁` in which
every copy is a proper closed subset of all later ones. Here the whole chain lies in one large
elementary extension `C` of `G`, and the copies are the images of elementary embeddings of `G` in
`C`. The successor steps and the limit steps are two applications of one back-and-forth lemma
(`Formalized.P0038.BackForth`, `Formalized.P0038.Copies`). The union of the chain is an elementary
submodel of `C`. By homogeneity, a definable set over a member of the chain contains all or none of
the elements of the union outside of this member (`Formalized.P0038.Chain`). The group structure is
not used for this: the theorem `P0038.exists_extension` holds for structures in every language.

For Theorem 1.3 (a) it is enough that the automorphisms in the condition of homogeneity can be
chosen in such a way that they preserve `cl`, as in the definition of a non-classical group and in
the paper. This is `P0038.IsNonclassical.exists_isQuasiMinimal`. The hypothesis of
`P0038.exists_quasiMinimal_extension` is that all automorphisms preserve `cl`.

*The regular group.* The proof is that of the paper. A set `X` that is definable in `G` with
parameters `b` contains the complement of the closure of `b`, or it is contained in this closure,
and the first case holds if and only if `X * X = G`. So the property of being large is expressed by
a formula in `b` (`P0038.prodFormula`), and statements on large sets in `G` are true in `C`, too
(`Formalized.P0038.LargeSets`). The saturation of `C` is used only for the uniqueness of the type.
The uniqueness is proved in another way than in the paper, for every group that is saturated
(`Formalized.P0038.Unique`).

*All infinite cardinalities.* The elements that do not realize the restriction of the generic type
to a set `A` are the closure of `A` for a pregeometry on `C` that all automorphisms of `C` preserve
(`Formalized.P0038.GenericClosure`). If `C` is large and strongly homogeneous, then it has
elementary submodels of cardinality `κ` with an independent set of cardinality `κ` that are closed
under enough automorphisms of `C` (`Formalized.P0038.HomogeneousSubmodel`). If `G` is not abelian,
then they are non-classical groups.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Set
open scoped Cardinal Pointwise

namespace P0038

attribute [local instance] TauCeti.Group.structureOfGroup

/-- **Theorem 1.3 (a) of the paper: a quasi-minimal group that is not abelian.** Let `G` be a
countable group that is not abelian, and let `cl` be a pregeometry of infinite dimension on `G` with
the following properties: for every finite set `A` and all `x` and `y` outside of `cl A`, some
automorphism of `G` fixes `A` pointwise and maps `x` to `y`, and every automorphism of `G` preserves
`cl`. Then `G` has an elementary extension of cardinality `ℵ₁` that is a quasi-minimal group and is
not abelian.

That there are such `G` and `cl` is Theorem 1.2 of the paper (`P0038.exists_homogeneous_group`). -/
theorem exists_quasiMinimal_extension {G : Type u} [Group G] [Countable G]
    {cl : ClosureOperator (Set G)} (h : IsHomogeneousPregeometry G cl)
    (hcl : ∀ (σ : G ≃* G) (A : Set G), σ '' cl A = cl (σ '' A))
    (hG : ∃ a b : G, a * b ≠ b * a) :
    ∃ (M : Type u) (_ : Group M), Nonempty (G ↪ₑ[Language.group] M) ∧ #M = ℵ₁ ∧
      IsQuasiMinimal M ∧ ∃ a b : M, a * b ≠ b * a := by
  obtain ⟨M, _, ⟨f⟩, hM, hMq⟩ := h.exists_isQuasiMinimal hcl
  exact ⟨M, inferInstance, ⟨f⟩, hM, hMq, exists_mul_ne_mul f hG⟩

/-- **Theorem 1.3 (b) and Proposition 2.5 of the paper: a regular group.** Let `G` be a group with a
pregeometry `cl` of infinite dimension such that for every finite set `A` and all `x` and `y`
outside of `cl A` some automorphism of `G` fixes `A` pointwise and maps `x` to `y`. Let `C` be an
elementary extension of `G` that is `κ`-saturated and strongly `κ`-homogeneous for an uncountable
cardinal `κ`. Then `C` is a regular group. More precisely, there is a global type `p` such that

* a formula `φ(x, b)` belongs to `p` if and only if every element of `C` is a product of two
  elements that satisfy `φ(x, b)`,
* the pair `(p(x), x = x)` is strongly regular,
* `p` is definable over the empty set,
* `p` is generically stable, and
* `p` is the only global type that is strongly regular over some set with fewer than `κ` elements.

That there is such a group `G` that is not abelian is Theorem 1.2 of the paper
(`P0038.exists_homogeneous_group`). If `G` is not abelian, then `C` is not abelian
(`P0038.exists_mul_ne_mul`). -/
theorem regular_extension {G : Type u} [Group G] {cl : ClosureOperator (Set G)}
    (h : IsHomogeneousPregeometry G cl) {C : Type w} [Group C] (f : G ↪ₑ[Language.group] C)
    {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) (hC : Language.group.IsMonster κ C) :
    IsRegularGroup κ C ∧ ∃ p : Language.group.GlobalType C Unit,
      (∀ (n : ℕ) (φ : Language.group.Formula (Unit ⊕ Fin n)) (b : Fin n → C),
        p.Contains φ b ↔ ∀ g : C, ∃ s t : C, φ.Realize (Sum.elim (fun _ => s) b) ∧
          φ.Realize (Sum.elim (fun _ => t) b) ∧ s * t = g) ∧
      IsStronglyRegular κ p ∧ IsDefinableOverEmpty p ∧ IsGenericallyStable p ∧
      ∀ (A : Set C) (q : Language.group.GlobalType C Unit), #A < κ →
        IsStronglyRegularOver κ A q → q = p := by
  refine ⟨isRegularGroup h f hκ hC, genericType h f, fun n φ b => ?_,
    isStronglyRegular_genericType h f κ, isDefinableOverEmpty_genericType h f,
    isGenericallyStable_genericType h f,
    fun A q hA hq => eq_genericType h f hκ.le hC.isSaturated hA hq⟩
  rw [contains_genericType_iff, eq_univ_iff_forall]
  refine forall_congr' fun g => mem_mul.trans ?_
  exact ⟨fun ⟨s, hs, t, ht, hst⟩ => ⟨s, t, hs, ht, hst⟩,
    fun ⟨s, t, hs, ht, hst⟩ => ⟨s, hs, t, ht, hst⟩⟩

/-- **Regular elementary extensions exist.** Let `G` be a group with a pregeometry `cl` as in
`P0038.regular_extension`. Then for every uncountable cardinal `κ` there is an elementary extension
of `G` that is a regular group with respect to `κ`. -/
theorem exists_regular_extension {G : Type u} [Group G] {cl : ClosureOperator (Set G)}
    (h : IsHomogeneousPregeometry G cl) {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    ∃ (C : Type u) (_ : Group C), Nonempty (G ↪ₑ[Language.group] C) ∧ IsRegularGroup κ C := by
  obtain ⟨C, S, ⟨f⟩, hC⟩ := exists_isMonster.{0, 0, u, u} (L := Language.group) G κ
  obtain ⟨g, rfl⟩ := exists_structureOfGroup_eq S
    ((f.theory_model_iff _).1 (TauCeti.Group.model_group G))
  exact ⟨C, g, ⟨f⟩, isRegularGroup h f hκ hC⟩

/-- **The two elementary extensions of a countable non-classical group.** Let `G` be a countable
non-classical group.

1. There is an elementary extension of `G` of cardinality `ℵ₁` that is a quasi-minimal group and is
   not abelian.
2. Let `C` be an elementary extension of `G` that is `κ`-saturated and strongly `κ`-homogeneous for
   an uncountable cardinal `κ`. Then `C` is a regular group and is not abelian. It has exactly one
   global type `p` such that `(p(x), x = x)` is strongly regular, and `p` is definable over the
   empty set and generically stable.

This is Theorem 1.3 of the paper. That countable non-classical groups exist is Theorem 1.2 of the
paper (`P0038.exists_isNonclassical`). The second part does not need that `G` is countable. -/
theorem extensions_of_isNonclassical {G : Type u} [Group G] [Countable G]
    (hG : IsNonclassical G) :
    -- 1.
    (∃ (M : Type u) (_ : Group M), Nonempty (G ↪ₑ[Language.group] M) ∧ #M = ℵ₁ ∧
      IsQuasiMinimal M ∧ ∃ a b : M, a * b ≠ b * a) ∧
    -- 2.
    ∀ (C : Type w) [Group C] (_ : G ↪ₑ[Language.group] C) (κ : Cardinal.{w}), ℵ₀ < κ →
      Language.group.IsMonster κ C → IsRegularGroup κ C ∧ (∃ a b : C, a * b ≠ b * a) ∧
        ∃ p : Language.group.GlobalType C Unit,
          IsStronglyRegular κ p ∧ (∀ q, IsStronglyRegular κ q → q = p) ∧
            IsDefinableOverEmpty p ∧ IsGenericallyStable p := by
  refine ⟨hG.exists_isQuasiMinimal, fun C _ f κ hκ hC => ?_⟩
  obtain ⟨cl, hcl, -⟩ := hG.exists_isHomogeneousPregeometry
  obtain ⟨h₁, p, -, hp, hp₁, hp₂, hq⟩ := regular_extension hcl f hκ hC
  refine ⟨h₁, exists_mul_ne_mul f hG.2.1, p, hp, fun q h₂ => ?_, hp₁, hp₂⟩
  exact hq ∅ q (by simpa using Cardinal.aleph0_pos.trans hκ) (isStronglyRegularOver_empty_iff.2 h₂)

/-- **Quasi-minimal groups need not be abelian, if there is a non-classical group.** The
non-classical group may have any cardinality. The conclusion is the negation of Conjecture 1 of
T. Gogacz and K. Krupiński. The theorem without the hypothesis is
`P0038.not_forall_isQuasiMinimal_comm`. -/
theorem not_forall_isQuasiMinimal_comm_of_exists_isNonclassical
    (h : ∃ (G : Type u) (_ : Group G), IsNonclassical G) :
    ¬ ∀ (M : Type u) [Group M], IsQuasiMinimal M → ∀ a b : M, a * b = b * a := by
  obtain ⟨G, _, hG⟩ := h
  obtain ⟨cl, hcl, -⟩ := hG.exists_isHomogeneousPregeometry
  obtain ⟨M, _, -, -, hM, a, b, hab⟩ :=
    hcl.exists_elementarilyEquivalent_isQuasiMinimal hG.2.1
  exact fun hcomm => hab (hcomm M hM a b)

/-- **Regular groups need not be abelian, if there is a non-classical group.** The conclusion
answers a question of A. Pillay and P. Tanović. The theorem without the hypothesis is
`P0038.not_forall_isRegularGroup_comm`. -/
theorem not_forall_isRegularGroup_comm_of_exists_isNonclassical
    (h : ∃ (G : Type u) (_ : Group G), IsNonclassical G) {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    ¬ ∀ (C : Type u) [Group C], IsRegularGroup κ C → ∀ a b : C, a * b = b * a := by
  obtain ⟨G, _, hG⟩ := h
  obtain ⟨cl, hcl, -⟩ := hG.exists_isHomogeneousPregeometry
  obtain ⟨C, _, ⟨f⟩, hC⟩ := exists_regular_extension hcl hκ
  obtain ⟨a, b, hab⟩ := exists_mul_ne_mul f hG.2.1
  exact fun hcomm => hab (hcomm C hC a b)

end P0038
