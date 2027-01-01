module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import PaperLib.ModelTheory.Stability.Pregeometry

/-!
# The rank of a finite set over a set in a pregeometry

Let `c` be a pregeometry on a type `α` (`ClosureOperator.IsPregeometry`), for example the algebraic
closure in a strongly minimal structure or the definable closure in an o-minimal structure. For a
finite set `S` and an arbitrary set `A` let `c.rk A S` be the largest number of elements of a subset
of `S` that is independent over `A`. This is the number of elements of every basis of `S` over `A`.

The most important rule is additivity (`IsPregeometry.rk_union`):

    c.rk A (S ∪ T) = c.rk A S + c.rk (A ∪ S) T.

All values are natural numbers, so that computations with ranks can be finished by `omega`. For
infinite sets `S` the number `c.rk A S` has no meaning. The last part of the file is about the ranks
of pairs of elements.
-/

@[expose] public section

open Set

namespace ClosureOperator

variable {α : Type*} (c : ClosureOperator (Set α))

/-- What is in the closure of a subset of the closure of `A` is in the closure of `A`. -/
theorem mem_closure_trans {c : ClosureOperator (Set α)} {A B : Set α} {x : α} (h : B ⊆ c A)
    (hx : x ∈ c B) : x ∈ c A :=
  c.le_closure_iff.1 h hx

/-- The rank of the finite set `S` over `A`: the largest number of elements of a finite subset of
`S` that is independent over `A`. -/
noncomputable def rk (A S : Set α) : ℕ :=
  sSup {n | ∃ I ⊆ S, I.Finite ∧ c.IsIndependentOver A I ∧ I.ncard = n}

/-- The rank of a pair is at most two. -/
theorem rk_pair_le_two (A : Set α) (x y : α) : c.rk A {x, y} ≤ 2 := by
  refine csSup_le' ?_
  rintro n ⟨I, hI, -, -, rfl⟩
  exact (ncard_le_ncard hI (toFinite _)).trans ((ncard_insert_le _ _).trans (by simp))

variable {c} (hc : c.IsPregeometry) {A B I S T : Set α} {x y : α}

/-- The rank is at most the number of elements. -/
theorem rk_le_ncard (hS : S.Finite) : c.rk A S ≤ S.ncard := by
  refine csSup_le' ?_
  rintro n ⟨I, hIS, -, -, rfl⟩
  exact ncard_le_ncard hIS hS

include hc

/-- The rank of `S` over `A` is the number of elements of every finite basis of `S` over `A`. -/
theorem IsPregeometry.rk_eq_ncard (hI : I.Finite) (h : c.IsBasisOver A S I) :
    c.rk A S = I.ncard := by
  refine IsGreatest.csSup_eq ⟨⟨I, h.subset, hI, h.isIndependentOver, rfl⟩, ?_⟩
  rintro n ⟨J, hJS, hJ, hJi, rfl⟩
  exact hc.hasSteinitzExchange.ncard_le_ncard_of_isIndependentOver_of_subset_closure hJ hI hJi
    (hJS.trans h.subset_closure)

/-- Additivity of the rank. -/
theorem IsPregeometry.rk_union (hS : S.Finite) (hT : T.Finite) :
    c.rk A (S ∪ T) = c.rk A S + c.rk (A ∪ S) T := by
  obtain ⟨I, hI⟩ := hc.exists_isBasisOver A S
  obtain ⟨J, hJ⟩ := hc.exists_isBasisOver (A ∪ S) T
  have hIf : I.Finite := hS.subset hI.subset
  have hJf : J.Finite := hT.subset hJ.subset
  have hd : Disjoint I J := by
    refine disjoint_left.2 fun x hx hx' => ?_
    exact (disjoint_left.1 hJ.isIndependentOver.disjoint_closure_base hx')
      ((c.le_closure (A ∪ S)) (.inr (hI.subset hx)))
  -- the union of the two bases is a basis of the union
  have h : c.IsBasisOver A (S ∪ T) (I ∪ J) := by
    refine ⟨union_subset_union hI.subset hJ.subset, hc.isIndependentOver_union
      hI.isIndependentOver (hJ.isIndependentOver.antitone_base
        (union_subset_union_right A hI.subset)), ?_⟩
    have h₁ : S ⊆ c (A ∪ (I ∪ J)) := hI.subset_closure.trans
      (c.monotone (union_subset_union_right A subset_union_left))
    refine union_subset h₁ (hJ.subset_closure.trans (c.closure_min ?_ (c.isClosed_closure _)))
    refine union_subset (union_subset ?_ h₁) ?_
    · exact subset_union_left.trans (c.le_closure _)
    · exact (subset_union_right.trans subset_union_right).trans (c.le_closure _)
  rw [hc.rk_eq_ncard (hIf.union hJf) h, hc.rk_eq_ncard hIf hI, hc.rk_eq_ncard hJf hJ,
    ncard_union_eq hd hIf hJf]

/-- The rank of `S` over `A` is zero if and only if `S` is contained in the closure of `A`. -/
theorem IsPregeometry.rk_eq_zero_iff (hS : S.Finite) : c.rk A S = 0 ↔ S ⊆ c A := by
  obtain ⟨I, hI⟩ := hc.exists_isBasisOver A S
  have hIf : I.Finite := hS.subset hI.subset
  rw [hc.rk_eq_ncard hIf hI, ncard_eq_zero hIf]
  constructor
  · rintro rfl
    simpa using hI.subset_closure
  · intro h
    refine eq_empty_of_forall_notMem fun x hx => ?_
    exact disjoint_left.1 hI.isIndependentOver.disjoint_closure_base hx (h (hI.subset hx))

/-- An element outside of the closure of `A` has rank one over `A`. -/
theorem IsPregeometry.rk_singleton_of_notMem (hx : x ∉ c A) : c.rk A {x} = 1 := by
  rw [hc.rk_eq_ncard (finite_singleton x) ⟨subset_rfl, isIndependentOver_singleton_iff.2 hx,
    subset_union_right.trans (c.le_closure _)⟩, ncard_singleton]

/-- If `S` is contained in the closure of `A ∪ T`, then the rank of `S` over `A` is at most the rank
of `T` over `A`. -/
theorem IsPregeometry.rk_mono (hT : T.Finite) (h : S ⊆ c (A ∪ T)) : c.rk A S ≤ c.rk A T := by
  obtain ⟨J, hJ⟩ := hc.exists_isBasisOver A T
  have hJf : J.Finite := hT.subset hJ.subset
  rw [hc.rk_eq_ncard hJf hJ]
  refine csSup_le' ?_
  rintro n ⟨I, hIS, hI, hIi, rfl⟩
  exact hc.hasSteinitzExchange.ncard_le_ncard_of_isIndependentOver_of_subset_closure hI hJf hIi
    (hIS.trans (h.trans hJ.closure_eq.ge))

/-- The rank does not increase if the closure of the base set becomes larger. -/
theorem IsPregeometry.rk_anti (hS : S.Finite) (h : A ⊆ c B) : c.rk B S ≤ c.rk A S := by
  obtain ⟨I, hI⟩ := hc.exists_isBasisOver B S
  have hIf : I.Finite := hS.subset hI.subset
  rw [hc.rk_eq_ncard hIf hI]
  refine le_csSup ⟨S.ncard, ?_⟩ ⟨I, hI.subset, hIf, ?_, rfl⟩
  · rintro n ⟨J, hJS, -, -, rfl⟩
    exact ncard_le_ncard hJS hS
  · exact (isIndependentOver_closure_left_iff.2 hI.isIndependentOver).antitone_base h

/-- A finite set is independent over `A` if and only if its rank over `A` is its number of
elements. -/
theorem IsPregeometry.isIndependentOver_iff_rk (hS : S.Finite) :
    c.IsIndependentOver A S ↔ c.rk A S = S.ncard := by
  constructor
  · intro h
    exact hc.rk_eq_ncard hS ⟨subset_rfl, h, subset_union_right.trans (c.le_closure _)⟩
  · intro h
    obtain ⟨I, hI⟩ := hc.exists_isBasisOver A S
    rw [hc.rk_eq_ncard (hS.subset hI.subset) hI] at h
    rw [← eq_of_subset_of_ncard_le hI.subset h.ge hS]
    exact hI.isIndependentOver

/-- The rank of a union, computed in two ways. -/
theorem IsPregeometry.rk_add_rk_comm (hS : S.Finite) (hT : T.Finite) :
    c.rk A S + c.rk (A ∪ S) T = c.rk A T + c.rk (A ∪ T) S := by
  rw [← hc.rk_union hS hT, ← hc.rk_union hT hS, union_comm]

/-- A finite set that is not contained in the closure of `A` has positive rank over `A`. -/
theorem IsPregeometry.one_le_rk (hS : S.Finite) (h : ¬ S ⊆ c A) : 1 ≤ c.rk A S :=
  Nat.one_le_iff_ne_zero.2 fun h₀ => h ((hc.rk_eq_zero_iff hS).1 h₀)

/-! ### Ranks of pairs -/

/-- If `y` is in the closure of `A` and `x`, then the pair `x`, `y` has rank at most one. -/
theorem IsPregeometry.rk_pair_le_one (hy : y ∈ c (A ∪ {x})) : c.rk A {x, y} ≤ 1 := by
  refine (hc.rk_mono (T := {x}) (finite_singleton _) ?_).trans
    ((rk_le_ncard (finite_singleton _)).trans (ncard_singleton _).le)
  rintro z (rfl | rfl)
  · exact c.le_closure _ (.inr rfl)
  · exact hy

/-- The rank of a pair of independent elements is two. -/
theorem IsPregeometry.rk_pair_eq_two (hx : x ∉ c A) (hy : y ∉ c (A ∪ {x})) :
    c.rk A {x, y} = 2 := by
  have h := hc.rk_union (A := A) (finite_singleton x) (finite_singleton y)
  rwa [singleton_union, hc.rk_singleton_of_notMem hx, hc.rk_singleton_of_notMem hy] at h

/-- If `x` is not in the closure of `A` and `y` is in the closure of `A` and `x`, then the pair `x`,
`y` has rank one. -/
theorem IsPregeometry.rk_pair_eq_one (hx : x ∉ c A) (hy : y ∈ c (A ∪ {x})) :
    c.rk A {x, y} = 1 := by
  have h := hc.rk_union (A := A) (finite_singleton x) (finite_singleton y)
  rwa [singleton_union, hc.rk_singleton_of_notMem hx,
    (hc.rk_eq_zero_iff (finite_singleton y)).2 (singleton_subset_iff.2 hy)] at h

end ClosureOperator
