module

public import Formalized.Common.IndependenceSentence
public import Formalized.Common.Monster
public import Formalized.Common.OAG.Definable
import Formalized.Common.IndiscerniblePairs
import Formalized.Common.OAG.Pairs
import Formalized.Vendor.TauCeti.ModelTheory.Algebra.OrderedGroup.Theory
import Mathlib.GroupTheory.DivisibleHull
import Mathlib.Tactic

/-!
# Every ordered abelian group is NIP

The complete theory of every ordered abelian group, in the language `{+, -, 0, ≤}`, does not have
the independence property (`OAG.isNIP_completeTheory`). This is a theorem of Y. Gurevich and P. H.
Schmitt, *The theory of ordered abelian groups does not have the independence property*, Trans.
Amer. Math. Soc. 284 (1984), 171–182. They translate statements on ordered abelian groups into
statements on coloured chains. The proof here is another one. It extends automorphisms, and needs
neither this translation nor any elimination of quantifiers.

Suppose that a formula `φ(x; y)` has the independence property in an ordered abelian group. Then it
also has it in a monster model `N` of the theory. Let `D` be the divisible hull of `N`. There are an
indiscernible sequence of pairs of tuples in `N` and a tuple `b` such that the sequence of the pairs
is indiscernible over `b`, but `φ(b; y)` is true for the first and false for the second member of
every pair (`FirstOrder.Language.Formula.exists_isIndiscernibleSeq_pairs`). But some automorphism of
`N` fixes `b` and maps the first member of a pair to the second
(`OAG.IsPairSequence.exists_swap`). It is constructed as an automorphism of the ordered vector space
`D` over `ℚ`; the entries of `b` are treated one after the other. This is a contradiction.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Cardinal TauCeti

namespace OAG

universe u

attribute [local instance] addStructure

/-- An isomorphism of ordered groups is an isomorphism of structures for the language of ordered
groups. -/
def equivOfOrderAddMonoidIso {N N' : Type*} [AddCommGroup N] [LinearOrder N] [AddCommGroup N']
    [LinearOrder N'] (e : N ≃+o N') : N ≃[orderedGroup] N' where
  toEquiv := e.toEquiv
  map_fun' := by
    intro n f x
    rcases f with f | f
    · cases f
      · rw [funMap_zero, funMap_zero]
        exact map_zero e
      · rw [funMap_neg, funMap_neg]
        exact map_neg e _
      · rw [funMap_add, funMap_add]
        exact map_add e _ _
    · exact isEmptyElim f
  map_rel' := by
    intro n r x
    rcases r with r | r
    · exact isEmptyElim r
    · cases r
      refine (relMap_leSymb _).trans (Iff.trans ?_ (relMap_leSymb x).symm)
      exact map_le_map_iff e

/-- A formula does not have the independence property in an ordered abelian group that is an
`ℵ₁`-monster model. -/
theorem not_forall_hasIndependencePropertyAt {N : Type u} [AddCommGroup N] [LinearOrder N]
    [IsOrderedAddMonoid N] (hN : orderedGroup.IsMonster ℵ₁ N) {m n : ℕ}
    (φ : orderedGroup.Formula (Fin m ⊕ Fin n)) : ¬ ∀ k, φ.HasIndependencePropertyAt N k := by
  intro hφ
  -- the group as a subgroup of its divisible hull
  let G : AddSubgroup (DivisibleHull N) := (DivisibleHull.coeAddMonoidHom N).range
  let e : N ≃+o G :=
    { AddMonoidHom.ofInjective (f := DivisibleHull.coeAddMonoidHom N)
        DivisibleHull.coe_injective with
      map_le_map_iff' := by
        intro a b
        exact (DivisibleHull.mk_le_mk (s := 1) (s' := 1)).trans (by simp) }
  have hG : IsMonster G := by
    refine ⟨fun v => ?_, hN.of_equiv (equivOfOrderAddMonoidIso e)⟩
    induction v using DivisibleHull.ind with
    | mk a s =>
      refine ⟨s, s.ne_zero, a, ?_⟩
      rw [DivisibleHull.nsmul_mk]
      exact DivisibleHull.mk_eq_mk.2 ⟨1, by simp⟩
  have hφG (k : ℕ) : φ.HasIndependencePropertyAt G k :=
    (ElementarilyEquivalent.hasIndependencePropertyAt_iff
      (equivOfOrderAddMonoidIso e).toElementaryEmbedding.elementarilyEquivalent φ k).1 (hφ k)
  obtain ⟨c, b, hc, hcb, h⟩ := Formula.exists_isIndiscernibleSeq_pairs hG.isMonster.isSaturated
    aleph0_lt_aleph_one hφG
  exact (h 0).2 (((⟨hc, hcb⟩ : IsPairSequence c b).realize_iff hG φ).1 (h 0).1)

/-- **Every ordered abelian group is NIP** (Gurevich and Schmitt), in terms of the group itself: for
every formula `φ` there is a number `k` such that `φ` does not have the independence property for
`k` tuples in the ordered abelian group `Γ`. -/
theorem exists_not_hasIndependencePropertyAt (Γ : Type u) [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] {m n : ℕ} (φ : orderedGroup.Formula (Fin m ⊕ Fin n)) :
    ∃ k, ¬ φ.HasIndependencePropertyAt Γ k := by
  by_contra! hφ
  obtain ⟨M, _, ⟨f⟩, hM⟩ := exists_isMonster.{0, 0, u, u} (L := orderedGroup) Γ ℵ₁
  have hφM (k : ℕ) : φ.HasIndependencePropertyAt M k :=
    (f.elementarilyEquivalent.hasIndependencePropertyAt_iff φ k).1 (hφ k)
  -- the group structure and the order of the monster model
  have hΓ : Γ ⊨ Theory.orderedAbelianGroup :=
    OrderedGroup.model_orderedAbelianGroup (Multiplicative Γ)
  have : M ⊨ Theory.orderedAbelianGroup := f.elementarilyEquivalent.theory_model_iff.1 hΓ
  let := OrderedGroup.commGroupOfModel M
  let := OrderedGroup.linearOrderOfModel M
  have := OrderedGroup.isOrderedMonoid_of_orderedAbelianGroup M
  have h := OrderedGroup.orderedGroupStructure_of_orderedAbelianGroup M
  rw [← h] at hM
  refine not_forall_hasIndependencePropertyAt (N := Additive M) hM φ fun k => ?_
  have := hφM k
  rw [← h] at this
  exact this

/-- **Every ordered abelian group is NIP** (Gurevich and Schmitt): the complete theory of an ordered
abelian group in the language `{+, -, 0, ≤}` does not have the independence property. -/
theorem isNIP_completeTheory (Γ : Type u) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] :
    (orderedGroup.completeTheory Γ).IsNIP :=
  Theory.isNIP_completeTheory fun _ _ φ => exists_not_hasIndependencePropertyAt Γ φ

end OAG
