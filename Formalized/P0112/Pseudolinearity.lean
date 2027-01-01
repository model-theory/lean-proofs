module

public import Formalized.Common.Hyperimaginary.CanonicalBase
import Formalized.P0112.Curves

/-!
# Kim's pseudolinearity conjecture

Let `T` be a simple theory. We work in a monster model of `T`. Let `D` be the set of realizations of
a Lascar strong type over `∅` of SU-rank `1`. If `a, b ∈ D` and the type of the pair `(a, b)` over a
set `B` has SU-rank `1`, then we think of `(a, b)` as a generic point of a curve in the plane `D²`
that is defined over `B`. The canonical base of the strong type of `(a, b)` over `B` takes the place
of the coefficients of the curve, and its SU-rank is the dimension of the family of all conjugates
of the curve. B. Kim (*The group configuration theorem and its applications*, RIMS Kôkyûroku 1555
(2007), 61–69, Definition 3.2) calls `D` *`k`-linear* if the SU-ranks of all these canonical bases
are at most `k`. Kim conjectures (3.4):

*If `D` is `k`-linear for some `k < ω`, then `D` is `1`-linear.*

This is true (`P0112.pseudolinearity_conjecture`). A more general statement
(`P0112.suRank_canonicalBase_eq_one`) is about one type of pairs `(a, b)` over a set `A`, where `a`
and `b` are independent over `A` and have SU-rank `1` over `A`: if the ranks of the canonical bases
of all curves on this type have a finite upper bound, then all of them are equal to `1`.

## The notions in Lean

* `L.IsMonster Cardinal.univ.{l, l + 1} 𝕄` means that the structure `𝕄 : Type (l + 1)` is saturated
  and strongly homogeneous for all *small* sets, that is, for all sets that are in bijection with a
  type in `Type l`. The language is small, too. Every theory with an infinite model has such a model
  (`FirstOrder.Language.Theory.exists_isMonster_univ`).
* A hyperimaginary is the class of a small tuple modulo an equivalence relation that is
  type-definable without parameters (`FirstOrder.Language.Hyperimaginary`). The elements of a set
  `A ⊆ 𝕄`, regarded as hyperimaginaries, form the set `ofSet L A`.
* `suRank E A` is the SU-rank of the type of the set `E` of hyperimaginaries over the set `A` of
  hyperimaginaries. It is an element of `ℕ∞`, and all infinite ranks have the value `∞`. It is
  defined with the independence of sets of hyperimaginaries (`FirstOrder.Language.Independent`).
* `L.SameLascarType B a a'` means that `a` and `a'` have the same Lascar strong type over `B`: they
  are connected by a finite chain of tuples such that any two neighbours have the same type over an
  elementary substructure that contains `B`.
* `IsCanonicalBase e a B` means that the hyperimaginary `e` is a canonical base of the strong type
  of `a` over `B`: an automorphism fixes `e` if and only if it maps this strong type to a parallel
  one. Canonical bases exist (`FirstOrder.Language.exists_isCanonicalBase`), and the rank does not
  depend on the choice of `e` (`FirstOrder.Language.IsCanonicalBase.suRank_eq`).

Here `a` and `b` are finite or infinite small tuples of elements of `𝕄`, and `A` and `B` are sets of
elements. Tuples of imaginary elements are not a new case, because we can replace `T` by `T^eq`. The
sets `A` and `B` could also consist of hyperimaginaries, but every such set can be replaced by a
model that contains representatives of its members and is independent from `(a, b)` over this set.
The case that `a` and `b` themselves are hyperimaginaries is not considered here.
-/

@[expose] public section

universe u v l u₁ u₂

open FirstOrder FirstOrder.Language FirstOrder.Language.Hyperimaginary Set

namespace P0112

variable (L : Language.{u, v}) {𝕄 : Type (l + 1)} [L.Structure 𝕄] {γ : Type u₁} {δ : Type u₂}

/-- A **curve** on the type of the pair `(a, b)` over the set `A`: a realization `u` of this type
and a small set `B ⊇ A` such that the type of `u` over `B` has SU-rank `1`. -/
structure IsCurve (A : Set 𝕄) (a : γ → 𝕄) (b : δ → 𝕄) (u : γ ⊕ δ → 𝕄) (B : Set 𝕄) : Prop where
  small : Small.{l} B
  subset : A ⊆ B
  sameTypeOver : L.SameTypeOver A (Sum.elim a b) u
  suRank_eq_one : suRank (ofSet L (range u)) (ofSet L B) = 1

/-- The set `D` of tuples is **`k`-linear**: let `a` and `b` belong to `D`, and let `B` be a small
set such that the type of the pair `(a, b)` over `B` has SU-rank `1`. Then the canonical base of the
strong type of `(a, b)` over `B` has SU-rank at most `k` over the empty set. -/
def IsLinear (D : Set (γ → 𝕄)) (k : ℕ) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ B : Set 𝕄, Small.{l} B →
    suRank (ofSet L (range (Sum.elim a b))) (ofSet L B) = 1 →
      ∀ e : Hyperimaginary.{u, v, l + 1, l} L 𝕄, IsCanonicalBase e (Sum.elim a b) B →
        suRank {e} ∅ ≤ k

variable {L} {T : L.Theory} [Nonempty 𝕄] [𝕄 ⊨ T] [Small.{l} L.Symbols] [Small.{l} γ] [Small.{l} δ]

/-- **Theorem 1.5 of the paper.** Let `T` be simple. In a monster model of `T`, let `a` and `b` be
independent over the small set `A`, and let their types over `A` have SU-rank `1`. Consider all
curves `(u, B)` on the type of `(a, b)` over `A`, and the canonical bases of the strong types of `u`
over `B`. If their SU-ranks over `A` have a finite upper bound, then all of them are equal
to `1`. -/
theorem suRank_canonicalBase_eq_one (hT : T.IsSimple)
    (h𝕄 : L.IsMonster Cardinal.univ.{l, l + 1} 𝕄) {A : Set 𝕄} [Small.{l} A] {a : γ → 𝕄}
    {b : δ → 𝕄}
    (hab : Independent (ofSet L (range a)) (ofSet L A) (ofSet L (range b)))
    (ha : suRank (ofSet L (range a)) (ofSet L A) = 1)
    (hb : suRank (ofSet L (range b)) (ofSet L A) = 1)
    (h : ∃ k : ℕ, ∀ (u : γ ⊕ δ → 𝕄) (B : Set 𝕄) (e : Hyperimaginary.{u, v, l + 1, l} L 𝕄),
      IsCurve L A a b u B → IsCanonicalBase e u B → suRank {e} (ofSet L A) ≤ k)
    {u : γ ⊕ δ → 𝕄} {B : Set 𝕄} {e : Hyperimaginary.{u, v, l + 1, l} L 𝕄}
    (hu : IsCurve L A a b u B) (he : IsCanonicalBase e u B) :
    suRank {e} (ofSet L A) = 1 := by
  have := h𝕄.bigMonster
  have := hT.isSimpleIn (𝕄 := 𝕄)
  have hγ : SmallerThan Cardinal.univ.{l, l + 1} γ := smallerThan_univ_iff.2 inferInstance
  have hδ : SmallerThan Cardinal.univ.{l, l + 1} δ := smallerThan_univ_iff.2 inferInstance
  have hA : SmallerThan Cardinal.univ.{l, l + 1} A := smallerThan_univ_iff.2 inferInstance
  have hB : SmallerThan Cardinal.univ.{l, l + 1} B := smallerThan_univ_iff.2 hu.small
  obtain ⟨k, hk⟩ := h
  -- an automorphism over `A` moves `(a, b)` to `u`
  obtain ⟨σ, hσ, hσu⟩ := conjOver_iff_sameTypeOver.2 hu.sameTypeOver
  rw [Sum.comp_elim] at hσu
  subst hσu
  rw [← suRank_ofSet_image_eq_one_iff hσ, ← range_comp] at ha hb
  refine IsCanonicalBase.suRank_eq_one (k := k) ?_ ha hb (fun B' e' _ hAB' h₁ h₂ => ?_) he
    hu.subset hu.suRank_eq_one
  · rw [range_comp, range_comp]
    exact (independent_ofSet_iff.1 hab).image_of_fixes forkSmall_isInvariant hσ
  · exact hk _ B' e' ⟨smallerThan_univ_iff.1 inferInstance, hAB', hu.sameTypeOver, h₁⟩ h₂

/-- **Kim's pseudolinearity conjecture.** Let `T` be simple, and let `D` be the set of realizations
of a Lascar strong type over `∅` of SU-rank `1` in a monster model of `T`. If `D` is `k`-linear for
some `k`, then `D` is `1`-linear. -/
theorem pseudolinearity_conjecture (hT : T.IsSimple)
    (h𝕄 : L.IsMonster Cardinal.univ.{l, l + 1} 𝕄) {d : γ → 𝕄}
    (hd : suRank (ofSet L (range d)) ∅ = 1) {k : ℕ}
    (h : IsLinear L {a | L.SameLascarType ∅ d a} k) :
    IsLinear L {a | L.SameLascarType ∅ d a} 1 := by
  have := h𝕄.bigMonster
  have := hT.isSimpleIn (𝕄 := 𝕄)
  have hγ : SmallerThan Cardinal.univ.{l, l + 1} γ := smallerThan_univ_iff.2 inferInstance
  have h₀ : ofSet L (∅ : Set 𝕄) = ∅ := image_empty _
  have hrank {c : γ → 𝕄} (hc : L.SameLascarType ∅ d c) :
      suRank (ofSet L (range c)) (ofSet L ∅) = 1 := by
    obtain ⟨σ, hσ, rfl⟩ := conjOver_iff_sameTypeOver.2 hc.sameTypeOver
    rwa [range_comp, suRank_ofSet_image_eq_one_iff hσ, h₀]
  intro a ha b hb B hB hr e he
  have hB' : SmallerThan Cardinal.univ.{l, l + 1} B := smallerThan_univ_iff.2 hB
  rw [← h₀]
  by_cases hab : L.ForkIndep ∅ (range a) (range b)
  · refine (IsCanonicalBase.suRank_eq_one (k := k) hab (hrank ha) (hrank hb)
      (fun B' e' hB' _ h₁ h₂ => ?_) he (empty_subset _) hr).le.trans (by simp)
    rw [h₀]
    exact h a ha b hb B' (smallerThan_univ_iff.1 hB') h₁ e' h₂
  · -- in this case the pair is independent from `B`, and the rank is `0`
    have h₁ : L.ForkIndep ∅ (range (Sum.elim a b)) B := by
      have h₂ := (suRank_ofSet_eq_one_iff.1 hr).1
      rw [Set.Sum.elim_range] at h₂ ⊢
      exact forkIndep_union_of_not_forkIndep hab (suRank_ofSet_eq_one_iff.1 (hrank ha)).2
        (suRank_ofSet_eq_one_iff.1 (hrank hb)).2 (empty_subset _) h₂
    exact suRank_le_natCast_iff.2 fun h' =>
      he.not_suRankGE_one (empty_subset _) h₁ (h'.of_le one_le_two)

end P0112
