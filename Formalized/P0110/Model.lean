module

public import Formalized.P0110.Generic
public import Formalized.P0110.Language
public import Formalized.Vendor.PaperLib.ModelTheory.RyllNardzewski
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Ideal

/-!
# P0110: homogeneity and categoricity

Let `S` be a rich structure on the natural numbers.

* `P0110.Rich.exists_aut`: every isomorphism between finite strong subsets of `S` extends to an
  automorphism of `S`. The proof is a back-and-forth argument.
* `P0110.Rich.exists_finite_invariant`: for a finite set `β` there are only finitely many orbits of
  automorphisms on the maps from `β` to `S`. Indeed, the closure of a finite set has a bounded
  number of elements, and it determines the orbit.
* `P0110.Rich.exists_infinite_conj`: infinitely many of infinitely many given finite tuples are
  conjugate over a given finite set.
* `P0110.Rich.categorical`: the complete theory of `S` is countably categorical.
-/

@[expose] public section

universe u

namespace P0110

open Finset PLS FirstOrder

variable {S : PLS ℕ}

/-! ### Homogeneity -/

/-- An isomorphism between finite strong subsets of `S`. The values of the map `h` outside the set
`A` have no meaning. -/
structure PartialAut (S : PLS ℕ) where
  /-- The domain. -/
  A : Finset ℕ
  /-- The map. -/
  h : ℕ → ℕ
  /-- The domain is strong. -/
  strong : S.StrongIn Set.univ A
  /-- The map is an isomorphism onto its image. -/
  iso : IsoOn S S h A
  /-- The image is strong. -/
  strong_image : S.StrongIn Set.univ (A.image h)

namespace PartialAut

/-- The order by extension. -/
instance : Preorder (PartialAut S) where
  le p q := p.A ⊆ q.A ∧ ∀ x ∈ p.A, q.h x = p.h x
  le_refl _ := ⟨subset_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, fun x hx => (h₂.2 x (h₁.1 hx)).trans (h₁.2 x hx)⟩

/-- Forth: the domain can be enlarged. -/
theorem exists_mem (hS : Rich S) (p : PartialAut S) (x : ℕ) : ∃ q, p ≤ q ∧ x ∈ q.A := by
  have hX := Set.subset_univ ((insert x p.A : Finset ℕ) : Set ℕ)
  have h₁ := hS.good.subset_cl hX
  have h₂ := hS.good.strongIn_cl hX
  have h₃ := (subset_insert x p.A).trans h₁
  obtain ⟨h, k₁, k₂, k₃⟩ := hS.extend' (hS.good.inK_cl hX) ((hS.good.strongIn_iff h₂ h₃).2 p.strong)
    p.iso p.strong_image
  exact ⟨⟨_, h, h₂, k₁, k₃⟩, ⟨h₃, k₂⟩, h₁ (mem_insert_self x p.A)⟩

/-- The inverse. -/
theorem exists_symm (p : PartialAut S) :
    ∃ q : PartialAut S, q.A = p.A.image p.h ∧ q.A.image q.h = p.A ∧ ∀ x ∈ p.A, q.h (p.h x) = x := by
  obtain ⟨g, h₁, h₂⟩ := p.iso.exists_inverse
  have h₃ : (p.A.image p.h).image g = p.A := by
    rw [image_image]
    exact (image_congr fun x hx => h₂ x hx).trans image_id
  exact ⟨⟨p.A.image p.h, g, p.strong_image, by simpa using h₁, h₃.symm ▸ p.strong⟩, rfl, h₃, h₂⟩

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
theorem Rich.exists_aut (hS : Rich S) {A : Finset ℕ} {h : ℕ → ℕ} (hA : S.StrongIn Set.univ A)
    (hh : IsoOn S S h A) (hA' : S.StrongIn Set.univ (A.image h)) :
    ∃ σ ∈ S.autFix ∅, ∀ x ∈ A, σ x = h x := by
  -- a sequence of partial automorphisms in which all numbers occur in the domain and in the image
  let 𝒟 : ℕ ⊕ ℕ → Order.Cofinal (PartialAut S) := Sum.elim
    (fun x => ⟨{q | x ∈ q.A}, fun p => (p.exists_mem hS x).imp fun _ h => h.symm⟩)
    (fun y => ⟨{q | y ∈ q.A.image q.h}, fun p => (p.exists_mem_image hS y).imp fun _ h => h.symm⟩)
  let q : ℕ → PartialAut S := Order.sequenceOfCofinals ⟨A, h, hA, hh, hA'⟩ 𝒟
  have hq : Monotone q := Order.sequenceOfCofinals.monotone _ _
  have hq𝒟 : ∀ i, q (Encodable.encode i + 1) ∈ 𝒟 i := Order.sequenceOfCofinals.encode_mem _ _
  have hdom : ∀ x, ∃ m, x ∈ (q m).A := fun x => ⟨_, hq𝒟 (.inl x)⟩
  have him : ∀ y, ∃ m, y ∈ (q m).A.image (q m).h := fun y => ⟨_, hq𝒟 (.inr y)⟩
  choose N hN using hdom
  -- the limit
  set f : ℕ → ℕ := fun x => (q (N x)).h x with hf
  have key : ∀ m, ∀ x ∈ (q m).A, f x = (q m).h x := by
    intro m x hx
    rcases le_total (N x) m with hm | hm
    exacts [((hq hm).2 x (hN x)).symm, (hq hm).2 x hx]
  have hpair : ∀ x y, ∃ m, x ∈ (q m).A ∧ y ∈ (q m).A := fun x y =>
    ⟨max (N x) (N y), (hq (le_max_left _ _)).1 (hN x), (hq (le_max_right _ _)).1 (hN y)⟩
  have hinj : Function.Injective f := by
    intro x y e
    obtain ⟨m, hx, hy⟩ := hpair x y
    rw [key m x hx, key m y hy] at e
    exact (q m).iso.injOn hx hy e
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨m, hm⟩ := him y
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hm
    exact ⟨x, key m x hx⟩
  have hbij : Function.Bijective f := ⟨hinj, hsurj⟩
  refine ⟨Equiv.ofBijective f hbij, ⟨fun x => ?_, fun x y => ?_, fun x y => ?_,
    fun x hx => hx.elim⟩, fun x hx => ?_⟩ <;> simp only [Equiv.ofBijective_apply]
  · rw [key _ x (hN x)]
    exact (q (N x)).iso.kind x (hN x)
  · obtain ⟨m, hx, hy⟩ := hpair x y
    rw [key m x hx, key m y hy]
    exact (q m).iso.inc x hx y hy
  · obtain ⟨m, hx, hy⟩ := hpair x y
    rw [key m x hx, key m y hy]
    exact (q m).iso.adj x hx y hy
  · exact key 0 x hx

/-! ### Finitely many orbits -/

/-- Up to automorphisms there are only finitely many maps from a finite set `β` to a rich structure:
there is a map `r` into a finite type such that `r a = r b` implies that `a` and `b` are conjugate.
-/
theorem Rich.exists_finite_invariant (hS : Rich S) (β : Type u) [Finite β] :
    ∃ (T : Type u) (_ : Finite T) (r : (β → ℕ) → T),
      ∀ a b, r a = r b → ∃ σ ∈ S.autFix ∅, ∀ x, σ (a x) = b x := by
  classical
  have := Fintype.ofFinite β
  -- the closures have less than `K` elements
  set K := 3 ^ (200 * Fintype.card β) with hK
  have hK0 : 0 < K := by positivity
  set C : (β → ℕ) → Finset ℕ := fun a => S.cl Set.univ (univ.image a) with hC
  have hCs : ∀ a, S.StrongIn Set.univ (C a) := fun a => hS.good.strongIn_cl (Set.subset_univ _)
  have haC : ∀ a x, a x ∈ C a := fun a x =>
    hS.good.subset_cl (Set.subset_univ _) (mem_image_of_mem a (mem_univ x))
  have hcard : ∀ a, #(C a) ≤ K := fun a =>
    (hS.good.card_cl_lt (Set.subset_univ _)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ card_image_le))
  -- the closures are copied into the set `Fin K`
  have key : ∀ a, ∃ (e : ℕ → Fin K) (T : PLS (Fin K)), IsoOn S T e (C a) := by
    intro a
    obtain ⟨e, he⟩ : ∃ e : ℕ → Fin K, Set.InjOn e (C a) := by
      refine ⟨fun x => if h : x ∈ C a then ((C a).equivFin ⟨x, h⟩).castLE (hcard a) else ⟨0, hK0⟩,
        fun x hx y hy h => ?_⟩
      simpa [mem_coe.1 hx, mem_coe.1 hy] using h
    exact ⟨e, exists_isoOn S he⟩
  choose e T hT using key
  refine ⟨PLS (Fin K) × Finset (Fin K) × (β → Fin K), inferInstance,
    fun a => (T a, (C a).image (e a), e a ∘ a), fun a b h => ?_⟩
  simp only [Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨g, hg, hg'⟩ := (hT b).exists_inverse
  have h₂' : e a '' C a = e b '' C b := by rw [← coe_image, ← coe_image, h₂]
  have hiso : IsoOn S S (g ∘ e a) (C a) := by
    refine IsoOn.comp (U' := e b '' C b) hg (h₁ ▸ hT a) fun x hx => ?_
    rw [← h₂']
    exact Set.mem_image_of_mem _ hx
  have him : (C a).image (g ∘ e a) = C b := by
    rw [← image_image, h₂, image_image]
    exact (image_congr fun x hx => hg' x hx).trans image_id
  obtain ⟨σ, hσ, hσ'⟩ := hS.exists_aut (hCs a) hiso (him ▸ hCs b)
  refine ⟨σ, hσ, fun x => ?_⟩
  rw [hσ' _ (haC a x), Function.comp_apply, show e a (a x) = e b (b x) from congrFun h₃ x]
  exact hg' _ (haC b x)

/-- Among infinitely many maps from a finite set to a rich structure there are infinitely many that
are pairwise conjugate over a given finite set `E`. -/
theorem Rich.exists_infinite_conj (hS : Rich S) (E : Finset ℕ) {ι β : Type*} [Finite β]
    {I : Set ι} (hI : I.Infinite) (b : ι → β → ℕ) :
    ∃ J ⊆ I, J.Infinite ∧ ∀ i ∈ J, ∀ j ∈ J, ∃ σ ∈ S.autFix E, ∀ x, σ (b i x) = b j x := by
  obtain ⟨T, hT, r, hr⟩ := hS.exists_finite_invariant (E ⊕ β)
  set c : ι → T := fun i => r (Sum.elim (fun e => (e : ℕ)) (b i)) with hc
  obtain ⟨t, ht⟩ : ∃ t, (I ∩ c ⁻¹' {t}).Infinite := by
    by_contra h
    push Not at h
    exact hI (Set.Finite.of_finite_fibers c (Set.toFinite _) fun t _ => h t)
  refine ⟨_, Set.inter_subset_left, ht, fun i hi j hj => ?_⟩
  obtain ⟨σ, hσ, h⟩ := hr _ _ (hi.2.trans hj.2.symm)
  exact ⟨σ, mem_autFix_iff.2 ⟨hσ, fun x hx => h (.inl ⟨x, hx⟩)⟩, fun x => h (.inr x)⟩

/-! ### Categoricity -/

instance : Countable S.Carrier := inferInstanceAs (Countable ℕ)

instance : Infinite S.Carrier := inferInstanceAs (Infinite ℕ)

/-- The automorphism group of a rich structure has finitely many orbits on tuples. -/
theorem Rich.hasFinitelyManyOrbits (hS : Rich S) :
    PaperLib.ModelTheory.HasFinitelyManyOrbits Lang S.Carrier := by
  intro n
  obtain ⟨T, hT, r, hr⟩ := hS.exists_finite_invariant (Fin n)
  refine Finite.of_injective (fun q : Quotient _ => r q.out) fun q q' h => ?_
  obtain ⟨σ, hσ, h'⟩ := hr _ _ h
  rw [← q.out_eq, ← q'.out_eq]
  exact Quotient.sound ⟨equivOfMem hσ, funext h'⟩

/-- The complete theory of a rich structure is countably categorical. -/
theorem Rich.categorical (hS : Rich S) :
    Cardinal.aleph0.{0}.Categorical (Lang.completeTheory S.Carrier) :=
  hS.hasFinitelyManyOrbits.categorical

end P0110
