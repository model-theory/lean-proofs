module

public import Formalized.Common.ContinuousLogic.Saturated

/-!
# Automorphisms and monster models in continuous logic

* `ContinuousLogic.IsAutomorphism L g`: the permutation `g` is an automorphism of a structure.
* `ContinuousLogic.IsStronglyHomogeneous L κ N`: two finite tuples with the same type over a set of
  fewer than `κ` parameters are conjugate by an automorphism that fixes the parameters.
* `ContinuousLogic.IsMonster L κ N`: the structure `N` is `κ`-saturated and strongly
  `κ`-homogeneous. Then a subset of `N` is called *small* if it has fewer than `κ` elements.

Although our structures need not have a metric, two different elements of a monster model never
satisfy the same formulas with parameters, if `κ > 0`
(`ContinuousLogic.IsStronglyHomogeneous.eq_of_sameType`).
-/

@[expose] public section

open FirstOrder Set Cardinal

universe u v w w'

namespace ContinuousLogic

variable {L : Language.{u, v}} {N : Type w} [Structure L N]

variable (L) in
/-- A permutation of a structure that is compatible with the function symbols and the relation
symbols. If the metric of a metric structure is one of its relations, then such a permutation is an
isometry. -/
structure IsAutomorphism (g : Equiv.Perm N) : Prop where
  map_fun : ∀ {n : ℕ} (f : L.Functions n) (a : Fin n → N),
    g (Structure.funMap f a) = Structure.funMap f (g ∘ a)
  map_rel : ∀ {n : ℕ} (R : L.Relations n) (a : Fin n → N),
    Structure.relMap R (g ∘ a) = Structure.relMap R a

theorem IsAutomorphism.termRealize {g : Equiv.Perm N} (hg : IsAutomorphism L g) {α : Type w'}
    (t : L.Term α) (a : α → N) :
    ContinuousLogic.termRealize (g ∘ a) t = g (ContinuousLogic.termRealize a t) := by
  induction t with
  | var i => rfl
  | func f t ih =>
    rw [ContinuousLogic.termRealize, ContinuousLogic.termRealize, hg.map_fun]
    exact congrArg _ (funext ih)

/-- Automorphisms preserve the values of all formulas. -/
theorem IsAutomorphism.realize {g : Equiv.Perm N} (hg : IsAutomorphism L g) {α : Type w'}
    (φ : Formula L α) (a : α → N) : φ.realize (g ∘ a) = φ.realize a := by
  induction φ with
  | rel R t =>
    simp only [Formula.realize, hg.termRealize]
    exact hg.map_rel R _
  | conn u φ ih => simp only [Formula.realize_conn, ih]
  | @sup α β _ φ ih =>
    rw [Formula.realize_sup, Formula.realize_sup]
    refine ((Equiv.arrowCongr (Equiv.refl β) g).iSup_comp
      (g := fun b => φ.realize (Sum.elim (g ∘ a) b))).symm.trans (iSup_congr fun b => ?_)
    rw [← ih (Sum.elim a b), Sum.comp_elim]
    rfl

variable (L) in
/-- Finite tuples with the same type over a set of fewer than `κ` parameters are conjugate over this
set. -/
def IsStronglyHomogeneous (κ : Cardinal.{w}) (N : Type w) [Structure L N] : Prop :=
  ∀ A : Set N, #A < κ → ∀ (n : ℕ) (b b' : Fin n → N), SameType L A b b' →
    ∃ g : Equiv.Perm N, IsAutomorphism L g ∧ (∀ a ∈ A, g a = a) ∧ g ∘ b = b'

/-- In a strongly homogeneous structure the elements `c` and `d` are equal if the pairs `(c, c)` and
`(c, d)` have the same type. -/
theorem IsStronglyHomogeneous.eq_of_sameType {κ : Cardinal.{w}} (hN : IsStronglyHomogeneous L κ N)
    (hκ : 0 < κ) {c d : N} (h : SameType L ∅ ![c, c] ![c, d]) : c = d := by
  obtain ⟨g, -, -, hg⟩ := hN ∅ (by rwa [mk_eq_zero]) 2 _ _ h
  exact (congrFun hg 0).symm.trans (congrFun hg 1)

variable (L) in
/-- A monster model is a `κ`-saturated and strongly `κ`-homogeneous structure. Its *small* subsets
are those with fewer than `κ` elements. -/
structure IsMonster (κ : Cardinal.{w}) (N : Type w) [Structure L N] : Prop where
  isSaturated : IsSaturated L κ N
  isStronglyHomogeneous : IsStronglyHomogeneous L κ N

end ContinuousLogic
