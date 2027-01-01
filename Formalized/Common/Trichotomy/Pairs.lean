module

public import Formalized.Common.DefinableOver
public import Formalized.Common.PregeometryRank
import Formalized.Common.Trichotomy.StronglyMinimal

/-!
# Definable sets of pairs in a strongly minimal structure

Let `M` be a strongly minimal structure. Definable sets of elements of `M × M` are treated in the
same way as definable sets of tuples of length two.

* The components of the elements of a finite set of pairs that is definable over `A` are algebraic
  over `A` (`Trichotomy.subset_acl_of_finite`). An infinite definable set of pairs has an element
  that is not algebraic over a given small set (`Trichotomy.exists_not_subset_acl_pair`).
* If a set of pairs depends definably on a parameter, then the condition that it is infinite is a
  definable condition on the parameter (`Trichotomy.definableOver_infinite_pair`).
* A pair that has rank at most one over `A` belongs to a set that is definable over `A` and has only
  pairs of rank at most one (`Trichotomy.exists_definable_rk_le_one`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w

namespace Trichotomy

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {A : Set M} {k : ℕ}

/-- The set of the components of a pair. -/
theorem range_vecCons_pair (x y : M) : range ![x, y] = {x, y} := by
  simp [Matrix.range_cons, Set.pair_comm]

/-- A set of pairs is finite if and only if the set of the corresponding tuples of length two is. -/
theorem finite_vecCons_pair_iff {S : Set (M × M)} :
    {v : Fin 2 → M | (v 0, v 1) ∈ S}.Finite ↔ S.Finite :=
  ((finTwoArrowEquiv M).bijOn fun _ => Iff.rfl).finite_iff_finite

/-- An element of a finite set that is definable over `A` is algebraic over `A`. -/
theorem mem_acl_of_finite {S : Set M} (hS : L.IsDefinableSetOver A S) (h : S.Finite) {x : M}
    (hx : x ∈ S) : x ∈ L.acl M A :=
  ⟨S, isDefinableSetOver_iff_definable₁.1 hS, h, hx⟩

/-- The elements of a finite set of tuples that is definable over `A` are algebraic over `A`. -/
theorem range_subset_acl {S : Set (Fin k → M)} (hS : L.IsDefinableSetOver A S) (hf : S.Finite)
    {s : Fin k → M} (hs : s ∈ S) : range s ⊆ L.acl M A := by
  by_contra h
  exact infinite_of_not_subset_acl hS hs h hf

/-- The components of a pair in a finite set of pairs that is definable over `A` are algebraic
over `A`. -/
theorem subset_acl_of_finite {S : Set (M × M)} (hS : L.IsDefinableSetOver A S) (h : S.Finite)
    {s : M × M} (hs : s ∈ S) : {s.1, s.2} ⊆ L.acl M A := by
  by_contra h₁
  have hS' : L.IsDefinableSetOver A {v : Fin 2 → M | (v 0, v 1) ∈ S} := by
    change L.DefinableOver A fun v : Fin 2 → M => (v 0, v 1) ∈ S
    fun_prop (disch := assumption)
  exact infinite_of_not_subset_acl hS' (s := ![s.1, s.2]) hs (by rwa [range_vecCons_pair])
    (finite_vecCons_pair_iff.2 h)

variable (hM : L.IsStronglyMinimal M)

include hM

/-- An infinite definable set of pairs has a point that is not algebraic over a given small set. -/
theorem exists_not_subset_acl_pair (hA : ∀ F : Set M, F.Finite → L.acl M (A ∪ F) ≠ Set.univ)
    {S : Set (M × M)} (hS : L.IsDefinableSetOver (Set.univ : Set M) S) (h : S.Infinite) :
    ∃ s ∈ S, ¬ {s.1, s.2} ⊆ L.acl M A := by
  have hS' : L.IsDefinableSetOver (Set.univ : Set M) {v : Fin 2 → M | (v 0, v 1) ∈ S} := by
    change L.DefinableOver (Set.univ : Set M) fun v : Fin 2 → M => (v 0, v 1) ∈ S
    fun_prop (disch := assumption)
  obtain ⟨s, hs, hs'⟩ := hM.exists_not_subset_acl hA hS' (finite_vecCons_pair_iff.not.2 h)
  exact ⟨(s 0, s 1), hs, fun h₁ => hs' (range_subset_iff.2 (Fin.forall_fin_two.2
    ⟨h₁ (.inl rfl), h₁ (.inr rfl)⟩))⟩

/-- The condition that a set of pairs is infinite is definable. -/
theorem definableOver_infinite_pair {X : Type*} [PlotSpace L M X] {S : X → Set (M × M)}
    (hS : L.DefinableOver A S) : L.DefinableOver A fun x => (S x).Infinite := by
  have h₁ : L.DefinableOver A fun x => {v : Fin 2 → M | (v 0, v 1) ∈ S x} := by fun_prop
  exact (congrArg (L.DefinableOver A) (funext fun x => propext finite_vecCons_pair_iff.not)).mp
    (hM.definableOver_infinite h₁)

/-- If the pair `a` has rank at most one over `A`, then it belongs to a set of pairs of rank at most
one that is definable over `A`. -/
theorem exists_definable_rk_le_one {a : M × M} (h : (L.acl M).rk A {a.1, a.2} ≤ 1) :
    ∃ Y : Set (M × M), L.IsDefinableSetOver A Y ∧ a ∈ Y ∧
      ∀ b ∈ Y, (L.acl M).rk A {b.1, b.2} ≤ 1 := by
  have hc := hM.isPregeometry_acl
  -- a set with finite fibres that contains `(x, y)`, for `y` algebraic over `A` and `x`
  have key : ∀ x y : M, y ∈ L.acl M (A ∪ {x}) → ∃ S : Set (M × M), L.IsDefinableSetOver A S ∧
      (x, y) ∈ S ∧ ∀ b ∈ S, b.2 ∈ L.acl M (A ∪ {b.1}) := by
    intro x y hy
    obtain ⟨S, N, hS, hxy, hN⟩ := exists_definable_of_mem_acl (A := A) (x := ![x]) (y := y)
      (by simpa using hy)
    refine ⟨{b | (![b.1], b.2) ∈ S}, ?_, hxy, fun b hb => ?_⟩
    · change L.DefinableOver A fun b : M × M => (![b.1], b.2) ∈ S
      fun_prop (disch := assumption)
    · refine mem_acl_of_finite (S := {y' | (![b.1], y') ∈ S}) ?_
        (finite_of_encard_le_coe (hN _)) hb
      have hS := hS.mono (subset_union_left (t := {b.1}))
      have hb : b.1 ∈ L.dcl M (A ∪ {b.1}) := (L.dcl M).le_closure _ (.inr rfl)
      change L.DefinableOver _ fun y' : M => (![b.1], y') ∈ S
      fun_prop (disch := assumption)
  by_cases h₁ : a.1 ∈ L.acl M A
  · obtain ⟨S, hS, haS, h₂⟩ := key a.2 a.1 ((L.acl M).monotone subset_union_left h₁)
    refine ⟨{b | (b.2, b.1) ∈ S}, ?_, haS, fun b hb => ?_⟩
    · change L.DefinableOver A fun b : M × M => (b.2, b.1) ∈ S
      fun_prop (disch := assumption)
    · rw [pair_comm]
      exact hc.rk_pair_le_one (h₂ _ hb)
  · have h₂ : a.2 ∈ L.acl M (A ∪ {a.1}) := by
      by_contra h₂
      rw [hc.rk_pair_eq_two h₁ h₂] at h
      omega
    obtain ⟨S, hS, haS, h₃⟩ := key a.1 a.2 h₂
    exact ⟨S, hS, haS, fun b hb => hc.rk_pair_le_one (h₃ _ hb)⟩

end Trichotomy
