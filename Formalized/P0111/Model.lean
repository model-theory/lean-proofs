module

public import Formalized.P0111.Generic
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Ideal

/-!
# P0111: homogeneity, and finitely many orbits

Let `S` be a rich structure on the natural numbers.

* `P0111.Rich.exists_aut`: every isomorphism between finite strong subsets of `S` extends to an
  automorphism of `S`. The proof is a back-and-forth argument.
* `P0111.Rich.exists_finite_invariant`: for a finite set `β` there are only finitely many orbits of
  automorphisms on the maps from `β` to the points of `S`. Indeed, the hull of a finite set of
  points has a bounded number of elements with bounded levels, and it determines the orbit. The
  same is true for the elements of level at most `n`
  (`P0111.Rich.exists_finite_invariant_of_le`), but not for all elements, because there are
  infinitely many levels.
* `P0111.Rich.exists_infinite_conj`: infinitely many of infinitely many given finite tuples of
  points are conjugate over a given finite set.
-/

@[expose] public section

universe u

namespace P0111

open Finset Str

variable {S : Str ℕ}

/-! ### Homogeneity -/

/-- An isomorphism between finite strong subsets of `S`. The values of the map `h` outside the set
`A` have no meaning. -/
structure PartialAut (S : Str ℕ) where
  /-- The domain. -/
  A : Finset ℕ
  /-- The map. -/
  h : ℕ → ℕ
  /-- The domain is strong. -/
  strong : S.StrongIn Set.univ (A : Set ℕ)
  /-- The map is an isomorphism onto its image. -/
  iso : IsoOn S S h A
  /-- The image is strong. -/
  strong_image : S.StrongIn Set.univ (h '' A)

namespace PartialAut

/-- The order by extension. -/
instance : Preorder (PartialAut S) where
  le p q := p.A ⊆ q.A ∧ ∀ x ∈ p.A, q.h x = p.h x
  le_refl _ := ⟨subset_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, fun x hx => (h₂.2 x (h₁.1 hx)).trans (h₁.2 x hx)⟩

/-- Forth: the domain can be enlarged. -/
theorem exists_mem (hS : Rich S) (p : PartialAut S) (x : ℕ) : ∃ q, p ≤ q ∧ x ∈ q.A := by
  have hX := Set.subset_univ ((insert x p.A : Finset ℕ) : Set ℕ)
  have h₁ := hS.good.subset_hull hX
  have h₂ := hS.good.strongIn_hull hX
  have h₃ := (subset_insert x p.A).trans h₁
  obtain ⟨h, k₁, k₂, k₃⟩ := hS.extend' (hS.good.mono h₂.closed)
    (p.strong.mono h₂.closed (coe_subset.2 h₃)) p.iso p.strong_image
  exact ⟨⟨_, h, h₂, k₁, k₃⟩, ⟨h₃, k₂⟩, h₁ (mem_insert_self x p.A)⟩

/-- The inverse. -/
theorem exists_symm (p : PartialAut S) :
    ∃ q : PartialAut S, q.A = p.A.image p.h ∧ q.A.image q.h = p.A ∧ ∀ x ∈ p.A, q.h (p.h x) = x := by
  obtain ⟨g, h₁, h₂⟩ := p.iso.exists_inverse
  have h₃ : (p.A.image p.h).image g = p.A := by
    rw [image_image]
    exact (image_congr fun x hx => h₂ x hx).trans image_id
  exact ⟨⟨p.A.image p.h, g, by simpa using p.strong_image, by simpa using h₁, by
    rw [← coe_image, h₃]; exact p.strong⟩, rfl, h₃, h₂⟩

/-- Back: the image can be enlarged. -/
theorem exists_mem_image (hS : Rich S) (p : PartialAut S) (y : ℕ) :
    ∃ q, p ≤ q ∧ y ∈ q.A.image q.h := by
  obtain ⟨p', h₁, h₂, h₃⟩ := p.exists_symm
  obtain ⟨q', ⟨h₄, h₅⟩, hy⟩ := p'.exists_mem hS y
  obtain ⟨q, h₆, h₇, h₈⟩ := q'.exists_symm
  have key : ∀ x ∈ p.A, p.h x ∈ q'.A ∧ q'.h (p.h x) = x := fun x hx => by
    have : p.h x ∈ p'.A := h₁ ▸ mem_image_of_mem p.h hx
    exact ⟨h₄ this, (h₅ _ this).trans (h₃ x hx)⟩
  refine ⟨q, ⟨fun x hx => ?_, fun x hx => ?_⟩, h₇ ▸ hy⟩
  · rw [h₆, ← (key x hx).2]
    exact mem_image_of_mem q'.h (key x hx).1
  · nth_rw 1 [← (key x hx).2]
    exact h₈ _ (key x hx).1

end PartialAut

/-- **Homogeneity.** Every isomorphism between finite strong subsets of a rich structure extends to
an automorphism. -/
theorem Rich.exists_aut (hS : Rich S) {A : Finset ℕ} {h : ℕ → ℕ}
    (hA : S.StrongIn Set.univ (A : Set ℕ)) (hh : IsoOn S S h A)
    (hA' : S.StrongIn Set.univ (h '' A)) : ∃ σ ∈ S.autFix ∅, ∀ x ∈ A, σ x = h x := by
  -- a sequence of partial automorphisms in which all numbers occur in the domain and in the image
  let 𝒟 : ℕ ⊕ ℕ → Order.Cofinal (PartialAut S) := Sum.elim
    (fun x => ⟨{q | x ∈ q.A}, fun p => (p.exists_mem hS x).imp fun _ h => h.symm⟩)
    (fun y => ⟨{q | y ∈ q.A.image q.h}, fun p => (p.exists_mem_image hS y).imp fun _ h => h.symm⟩)
  let q : ℕ → PartialAut S := Order.sequenceOfCofinals ⟨A, h, hA, hh, hA'⟩ 𝒟
  have hq : Monotone q := Order.sequenceOfCofinals.monotone _ _
  have hq𝒟 : ∀ i, q (Encodable.encode i + 1) ∈ 𝒟 i := Order.sequenceOfCofinals.encode_mem _ _
  have hdom : ∀ x, ∃ m, x ∈ (q m).A := fun x => ⟨_, hq𝒟 (.inl x)⟩
  have him : ∀ y, ∃ m, y ∈ (q m).A.image (q m).h := fun y => ⟨_, hq𝒟 (.inr y)⟩
  choose m hm using hdom
  -- the limit
  set f : ℕ → ℕ := fun x => (q (m x)).h x with hf
  have key : ∀ i, ∀ x ∈ (q i).A, f x = (q i).h x := by
    intro i x hx
    rcases le_total (m x) i with hi | hi
    exacts [((hq hi).2 x (hm x)).symm, (hq hi).2 x hx]
  have hpair : ∀ x y, ∃ i, x ∈ (q i).A ∧ y ∈ (q i).A := fun x y =>
    ⟨max (m x) (m y), (hq (le_max_left _ _)).1 (hm x), (hq (le_max_right _ _)).1 (hm y)⟩
  have hinj : Function.Injective f := by
    intro x y e
    obtain ⟨i, hx, hy⟩ := hpair x y
    rw [key i x hx, key i y hy] at e
    exact (q i).iso.injOn hx hy e
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨i, hi⟩ := him y
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
    exact ⟨x, key i x hx⟩
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  refine ⟨Equiv.ofBijective f hbij, ⟨fun x => ?_, fun x y => ?_, fun x y => ?_,
    fun x hx => hx.elim⟩, fun x hx => ?_⟩ <;> simp only [Equiv.ofBijective_apply]
  · rw [key _ x (hm x)]
    exact (q (m x)).iso.lev x (hm x)
  · obtain ⟨i, hx, hy⟩ := hpair x y
    rw [key i x hx, key i y hy]
    exact (q i).iso.inc x hx y hy
  · obtain ⟨i, hx, hy⟩ := hpair x y
    rw [key i x hx, key i y hy]
    exact (q i).iso.adj x hx y hy
  · exact key 0 x hx

/-! ### Finitely many orbits -/

/-- Up to automorphisms there are only finitely many maps from a finite set `β` to the elements of
level at most `n` of a rich structure: there is a map `r` into a finite type such that `r s = r t`
implies that `s` and `t` are conjugate. -/
theorem Rich.exists_finite_invariant_of_le (hS : Rich S) (β : Type u) [Finite β] (n : ℕ) :
    ∃ (T : Type u) (_ : Finite T) (r : (β → ℕ) → T), ∀ s t : β → ℕ, (∀ i, S.lev (s i) ≤ n) →
      (∀ i, S.lev (t i) ≤ n) → r s = r t → ∃ σ ∈ S.autFix ∅, ∀ i, σ (s i) = t i := by
  classical
  have := Fintype.ofFinite β
  -- the hulls have at most `K` elements, and their levels are at most `K`
  obtain ⟨K, hK⟩ := exists_bound.{0} (max n (Fintype.card β))
  set C : (β → ℕ) → Finset ℕ := fun s => S.hull Set.univ (univ.image s) with hC
  have hCs : ∀ s, S.StrongIn Set.univ (C s : Set ℕ) := fun s =>
    hS.good.strongIn_hull (Set.subset_univ _)
  have hsC : ∀ s i, s i ∈ C s := fun s i =>
    hS.good.subset_hull (Set.subset_univ _) (mem_image_of_mem s (mem_univ i))
  have hCK : ∀ s : β → ℕ, (∀ i, S.lev (s i) ≤ n) → #(C s) ≤ K ∧ ∀ x ∈ C s, S.lev x ≤ K := by
    refine fun s hs => hK S Set.univ _ hS.good (Set.subset_univ _)
      (card_image_le.trans (le_max_right _ _)) fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact (hs i).trans (le_max_left _ _)
  -- they are copied into the set `Fin (K + 1)`
  have key : ∀ s, ∃ (e : ℕ → Fin (K + 1)) (d : Fin (K + 1) → ℕ),
      #(C s) ≤ K → ∀ x ∈ C s, d (e x) = x := by
    intro s
    by_cases h : #(C s) ≤ K
    · obtain ⟨e, he⟩ : ∃ e : ℕ → Fin (K + 1), Set.InjOn e (C s) := by
        refine ⟨fun x => if h' : x ∈ C s then ((C s).equivFin ⟨x, h'⟩).castLE (h.trans K.le_succ)
          else 0, fun x hx y hy h => ?_⟩
        simpa [mem_coe.1 hx, mem_coe.1 hy] using h
      exact ⟨e, Function.invFunOn e (C s), fun _ x hx => he.leftInvOn_invFunOn hx⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun h' => (h h').elim⟩
  choose e d hde using key
  -- the record of a tuple
  refine ⟨Finset (Fin (K + 1)) × (Fin (K + 1) → Fin (K + 1)) ×
      (Fin (K + 1) → Fin (K + 1) → Prop) × (Fin (K + 1) → Fin (K + 1) → Prop) × (β → Fin (K + 1)),
    inferInstance, fun s => ((C s).image (e s),
      fun u => ⟨min (S.lev (d s u)) K, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      fun u v => S.I (d s u) (d s v), fun u v => S.R (d s u) (d s v), e s ∘ s),
    fun s t hs ht h => ?_⟩
  simp only [Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have hs' := hde s (hCK s hs).1
  have ht' := hde t (hCK t ht).1
  -- the isomorphism between the hulls
  have hmem : ∀ x ∈ C s, d t (e s x) ∈ C t ∧ e t (d t (e s x)) = e s x := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_image.1 (h₁ ▸ mem_image_of_mem (e s) hx)
    rw [← hxy, ht' y hy]
    exact ⟨hy, rfl⟩
  have him : (C s).image (d t ∘ e s) = C t := by
    rw [← image_image, h₁, image_image]
    exact (image_congr fun x hx => ht' x hx).trans image_id
  have hiso : IsoOn S S (d t ∘ e s) (C s) := by
    refine ⟨fun x hx y hy hxy => ?_, fun x hx => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · have h₆ := congrArg (e t) hxy
      rw [Function.comp_apply, Function.comp_apply, (hmem x hx).2, (hmem y hy).2] at h₆
      rw [← hs' x hx, h₆, hs' y hy]
    · have h₆ := congrArg Fin.val (congrFun h₂ (e s x))
      simp only [hs' x hx] at h₆
      rwa [min_eq_left ((hCK s hs).2 x hx), min_eq_left ((hCK t ht).2 _ (hmem x hx).1),
        eq_comm] at h₆
    · have h₆ := congrFun (congrFun h₃ (e s x)) (e s y)
      rw [hs' x hx, hs' y hy] at h₆
      exact Iff.of_eq h₆.symm
    · have h₆ := congrFun (congrFun h₄ (e s x)) (e s y)
      rw [hs' x hx, hs' y hy] at h₆
      exact Iff.of_eq h₆.symm
  obtain ⟨σ, hσ, hσ'⟩ := hS.exists_aut (hCs s) hiso (by rw [← coe_image, him]; exact hCs t)
  refine ⟨σ, hσ, fun i => ?_⟩
  rw [hσ' _ (hsC s i), Function.comp_apply, show e s (s i) = e t (t i) from congrFun h₅ i]
  exact ht' _ (hsC t i)

/-- Up to automorphisms there are only finitely many maps from a finite set `β` to the points of a
rich structure. -/
theorem Rich.exists_finite_invariant (hS : Rich S) (β : Type u) [Finite β] :
    ∃ (T : Type u) (_ : Finite T) (r : (β → ℕ) → T), ∀ s t : β → ℕ, (∀ i, S.lev (s i) = 0) →
      (∀ i, S.lev (t i) = 0) → r s = r t → ∃ σ ∈ S.autFix ∅, ∀ i, σ (s i) = t i := by
  obtain ⟨T, hT, r, hr⟩ := hS.exists_finite_invariant_of_le β 0
  exact ⟨T, hT, r, fun s t hs ht => hr s t (fun i => (hs i).le) fun i => (ht i).le⟩

/-- Among infinitely many maps from a finite set to the points of a rich structure there are
infinitely many that are pairwise conjugate over a given finite set `E`. -/
theorem Rich.exists_infinite_conj (hS : Rich S) (E : Finset ℕ) {ι β : Type*} [Finite β]
    {I : Set ι} (hI : I.Infinite) (t : ι → β → ℕ) (ht : ∀ i j, S.lev (t i j) = 0) :
    ∃ J ⊆ I, J.Infinite ∧ ∀ i ∈ J, ∀ j ∈ J, ∃ σ ∈ S.autFix (E : Set ℕ), ∀ x, σ (t i x) = t j x := by
  obtain ⟨T, hT, r, hr⟩ := hS.exists_finite_invariant_of_le (E ⊕ β) (E.sup S.lev)
  have hlev : ∀ i x, S.lev (Sum.elim (fun e : E => (e : ℕ)) (t i) x) ≤ E.sup S.lev := by
    rintro i (⟨e, he⟩ | x)
    exacts [le_sup (f := S.lev) he, (ht i x).le.trans (Nat.zero_le _)]
  set c : ι → T := fun i => r (Sum.elim (fun e => (e : ℕ)) (t i)) with hc
  obtain ⟨a, ha⟩ : ∃ a, (I ∩ c ⁻¹' {a}).Infinite := by
    by_contra h
    push Not at h
    exact hI (Set.Finite.of_finite_fibers c (Set.toFinite _) fun a _ => h a)
  refine ⟨_, Set.inter_subset_left, ha, fun i hi j hj => ?_⟩
  obtain ⟨σ, hσ, h⟩ := hr _ _ (hlev i) (hlev j) (hi.2.trans hj.2.symm)
  exact ⟨σ, mem_autFix_iff.2 ⟨hσ, fun x hx => h (.inl ⟨x, hx⟩)⟩, fun x => h (.inr x)⟩

end P0111
