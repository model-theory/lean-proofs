module

public import Formalized.Common.SameType
public import Formalized.P0038.BackForth
public import Formalized.P0038.Defs

/-!
# P0038: closed copies of a structure with a homogeneous pregeometry

Let `G` be a countable structure in a language `L`, with a pregeometry `cl` of infinite dimension.
Suppose that `G` is homogeneous (`P0038.IsHomogeneous`): for every finite set `A` and all `x` and
`y` outside of the closure of `A`, some automorphism of `G` that preserves `cl` fixes `A` pointwise
and maps `x` to `y`. This file contains the two steps of the construction of a long chain of copies
of `G` in which every copy is closed in all later ones (Lemmas 2.2 and 2.3 of the paper).

A *closed copy* (`P0038.IsClosedCopy`) is a map `h : G → G` with a closed image that agrees on every
finite set with an automorphism of `G` that preserves `cl`. All copies of `G` lie in one structure
`C`: they are the images of the elementary embeddings `e : G → C`. The copy that belongs to `e` is
closed in the copy that belongs to `e'` (`P0038.IsClosedIn`) if `e = e' ∘ h` for a closed copy `h`.

* `P0038.exists_isClosedCopy_range_eq`: every closed subset of `G` of infinite dimension is the
  image of a closed copy that fixes a given finite subset pointwise. The proof is a back-and-forth
  argument.
* `P0038.exists_isClosedCopy`: there is a closed copy that is not the whole structure.
* `P0038.exists_isProperClosedIn`: if two families in `C` that are indexed by `G` and have the same
  type are conjugate under an automorphism of `C`, then every copy of `G` in `C` is a proper closed
  subset of another one.
* `P0038.exists_forall_isClosedIn`: let `s` be a countable set of copies of `G` in `C` such that for
  any two of them one is closed in the other one. Then the union is a copy of `G` in which all
  members of `s` are closed. The proof is again a back-and-forth argument.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language Set

namespace P0038

variable {L : Language.{u, v}} {G : Type w} [L.Structure G]

/-! ### Automorphisms that preserve the closure -/

/-- The automorphisms of the structure `G` that preserve the closure operator `cl`. -/
def closureAut (L : Language.{u, v}) {G : Type w} [L.Structure G] (cl : ClosureOperator (Set G)) :
    Set (G ≃[L] G) :=
  {σ | ∀ B : Set G, σ '' cl B = cl (σ '' B)}

/-- The structure `G` is **homogeneous** for the closure operator `cl`: for every finite set `A` and
all `x` and `y` outside of the closure of `A`, some automorphism of `G` preserves `cl`, fixes `A`
pointwise and maps `x` to `y`. -/
def IsHomogeneous (L : Language.{u, v}) {G : Type w} [L.Structure G]
    (cl : ClosureOperator (Set G)) : Prop :=
  ∀ A : Set G, A.Finite → ∀ x y : G, x ∉ cl A → y ∉ cl A →
    ∃ σ ∈ closureAut L cl, (∀ a ∈ A, σ a = a) ∧ σ x = y

variable {cl : ClosureOperator (Set G)} {σ τ : G ≃[L] G}

theorem refl_mem_closureAut : Language.Equiv.refl L G ∈ closureAut L cl := by
  intro B
  have : (Language.Equiv.refl L G : G → G) = id := funext fun _ => rfl
  rw [this, image_id, image_id]

theorem comp_mem_closureAut (hσ : σ ∈ closureAut L cl) (hτ : τ ∈ closureAut L cl) :
    σ.comp τ ∈ closureAut L cl := by
  intro B
  have : (σ.comp τ : G → G) = σ ∘ τ := funext fun _ => rfl
  rw [this, image_comp, hτ, hσ, image_comp]

theorem symm_mem_closureAut (hσ : σ ∈ closureAut L cl) : σ.symm ∈ closureAut L cl := by
  intro B
  have h (A : Set G) : σ '' (σ.symm '' A) = A := by
    rw [← image_comp, show (σ ∘ σ.symm : G → G) = id from funext σ.apply_symm_apply, image_id]
  exact σ.injective.image_injective (by rw [h, hσ, h])

theorem apply_mem_closure_iff (hσ : σ ∈ closureAut L cl) {B : Set G} {x : G} :
    σ x ∈ cl (σ '' B) ↔ x ∈ cl B := by
  rw [← hσ B, σ.injective.mem_set_image]

/-! ### Closed copies -/

/-- The map `h : G → G` is a **closed copy** of `G`: its image is closed, and on every finite set it
agrees with an automorphism of `G` that preserves the closure operator. -/
structure IsClosedCopy (L : Language.{u, v}) {G : Type w} [L.Structure G]
    (cl : ClosureOperator (Set G)) (h : G → G) : Prop where
  /-- The image is closed. -/
  isClosed : cl.IsClosed (range h)
  /-- The map is given by automorphisms on finite sets. -/
  exists_equiv : ∀ S : Set G, S.Finite → ∃ σ ∈ closureAut L cl, ∀ s ∈ S, h s = σ s

namespace IsClosedCopy

variable {h h' : G → G}

theorem id : IsClosedCopy L cl (id : G → G) where
  isClosed := by
    rw [range_id]
    exact cl.isClosed_iff.2 (univ_subset_iff.1 (cl.le_closure univ))
  exists_equiv _ _ := ⟨Language.Equiv.refl L G, refl_mem_closureAut, fun _ _ => rfl⟩

theorem injective (hh : IsClosedCopy L cl h) : Function.Injective h := by
  intro x y hxy
  obtain ⟨σ, -, hσ⟩ := hh.exists_equiv {x, y} (toFinite _)
  rw [hσ x (by simp), hσ y (by simp)] at hxy
  exact σ.injective hxy

/-- A closed copy preserves the closure of finite sets. -/
theorem apply_mem_closure_iff (hh : IsClosedCopy L cl h) {A : Set G} (hA : A.Finite) {x : G} :
    h x ∈ cl (h '' A) ↔ x ∈ cl A := by
  obtain ⟨σ, hσ, hσh⟩ := hh.exists_equiv (insert x A) (hA.insert x)
  rw [hσh x (mem_insert x A), image_congr fun a ha => hσh a (mem_insert_of_mem x ha)]
  exact P0038.apply_mem_closure_iff hσ

/-- Closed copies can be composed. -/
theorem comp (hcl : cl.IsFinitary) (hh : IsClosedCopy L cl h) (hh' : IsClosedCopy L cl h') :
    IsClosedCopy L cl (h ∘ h') where
  isClosed := by
    refine cl.isClosed_iff_closure_le.2 fun a ha => ?_
    obtain ⟨A, hAh, hA, haA⟩ := hcl _ ha
    obtain ⟨B, hB, rfl⟩ : ∃ B : Set G, B.Finite ∧ h '' (h' '' B) = A := by
      refine ⟨h ∘ h' ⁻¹' A, hA.preimage (hh.injective.comp hh'.injective).injOn, ?_⟩
      rw [← image_comp]
      exact image_preimage_eq_of_subset hAh
    obtain ⟨a', rfl⟩ : a ∈ range h :=
      hh.isClosed.closure_le_iff.2 (image_subset_range h _) haA
    obtain ⟨b, rfl⟩ : a' ∈ range h' := hh'.isClosed.closure_le_iff.2 (image_subset_range h' _)
      ((hh.apply_mem_closure_iff (hB.image h')).1 haA)
    exact ⟨b, rfl⟩
  exists_equiv S hS := by
    obtain ⟨τ, hτ, hτh⟩ := hh'.exists_equiv S hS
    obtain ⟨σ, hσ, hσh⟩ := hh.exists_equiv (h' '' S) (hS.image h')
    refine ⟨σ.comp τ, comp_mem_closureAut hσ hτ, fun s hs => ?_⟩
    rw [Function.comp_apply, hσh _ (mem_image_of_mem h' hs), hτh s hs, Language.Equiv.comp_apply]

/-- A closed copy preserves the types of all families. -/
theorem sameType (hh : IsClosedCopy L cl h) : L.SameType h (_root_.id : G → G) := by
  refine SameType.of_finset fun s => ?_
  obtain ⟨σ, -, hσ⟩ := hh.exists_equiv s s.finite_toSet
  have : (fun i : s => h i) = σ ∘ fun i : s => (i : G) := funext fun i => hσ i i.2
  rw [this]
  exact (σ.sameType fun i : s => (i : G)).symm

end IsClosedCopy

/-- **Closed sets of infinite dimension are copies** (Lemma 2.2 of the paper). Let `cl` be a
pregeometry on the countable structure `G`, and let `G` be homogeneous. Let `N` be a closed subset
of `G` that contains an infinite independent set, and let `F` be a finite subset of `N`. Then `N` is
the image of a closed copy `h : G → G` that fixes `F` pointwise.

So `h` is an isomorphism from `G` onto the substructure `N` that respects the pregeometries
(`P0038.IsClosedCopy.sameType` and `P0038.IsClosedCopy.apply_mem_closure_iff`). -/
theorem exists_isClosedCopy_range_eq [Countable G] (hcl : cl.IsPregeometry)
    (hhom : IsHomogeneous L cl) {N : Set G} (hN : cl.IsClosed N)
    (hinf : ∃ I ⊆ N, I.Infinite ∧ cl.IsIndependentOver ∅ I) {F : Set G} (hF : F.Finite)
    (hFN : F ⊆ N) : ∃ h : G → G, IsClosedCopy L cl h ∧ range h = N ∧ ∀ a ∈ F, h a = a := by
  obtain ⟨I, hIN, hI, hind⟩ := hinf
  obtain ⟨h, hhN, hh⟩ := exists_map_of_back_forth (N := N) N.to_countable
    (Φ := {f | ∃ σ ∈ closureAut L cl, (∀ a ∈ F, σ a = a) ∧ (σ : G → G) = f})
    ⟨_, _, refl_mem_closureAut, fun _ _ => rfl, rfl⟩
    (by
      rintro _ ⟨σ, hσ, hσF, rfl⟩ S hS x
      have hA : (σ '' S ∪ F).Finite := (S.finite_toSet.image σ).union hF
      have hAN : σ '' S ∪ F ⊆ N := by
        refine union_subset ?_ hFN
        rintro _ ⟨s, hs, rfl⟩
        exact hS s hs
      by_cases hx : σ x ∈ cl (σ '' S ∪ F)
      · exact ⟨σ, ⟨σ, hσ, hσF, rfl⟩, fun _ _ => rfl, hN.closure_le_iff.2 hAN hx⟩
      · obtain ⟨c, hc, hcA⟩ := exists_mem_notMem hcl hI hind hA
        obtain ⟨τ, hτ, hτA, hτx⟩ := hhom _ hA _ _ hx hcA
        refine ⟨τ.comp σ, ⟨_, comp_mem_closureAut hτ hσ, fun a ha => ?_, rfl⟩, fun s hs => ?_, ?_⟩
        · rw [Language.Equiv.comp_apply, hσF a ha, hτA a (.inr ha)]
        · exact hτA _ (.inl (mem_image_of_mem σ hs))
        · exact mem_of_eq_of_mem hτx (hIN hc))
    (by
      rintro _ ⟨σ, hσ, hσF, rfl⟩ S hS y hy
      exact ⟨σ, ⟨σ, hσ, hσF, rfl⟩, fun _ _ => rfl, σ.symm y, σ.apply_symm_apply y⟩)
  refine ⟨h, ⟨hhN ▸ hN, fun S hS => ?_⟩, hhN, fun a ha => ?_⟩
  · obtain ⟨_, ⟨σ, hσ, -, rfl⟩, hσh⟩ := hh hS.toFinset
    exact ⟨σ, hσ, fun s hs => hσh s (hS.mem_toFinset.2 hs)⟩
  · obtain ⟨_, ⟨σ, -, hσF, rfl⟩, hσh⟩ := hh {a}
    rw [hσh a (Finset.mem_singleton_self a), hσF a ha]

/-- **There is a proper closed copy.** Let `cl` be a pregeometry of infinite dimension on the
countable structure `G`, and let `G` be homogeneous. Then there is a closed copy `h : G → G` that is
not surjective. Its image is the closure of all members of an infinite independent set except
one. -/
theorem exists_isClosedCopy [Countable G] (hcl : cl.IsPregeometry)
    (hinf : ∃ I : Set G, I.Infinite ∧ cl.IsIndependentOver ∅ I) (hhom : IsHomogeneous L cl) :
    ∃ h : G → G, IsClosedCopy L cl h ∧ range h ≠ univ := by
  obtain ⟨I, hI, hind⟩ := hinf
  obtain ⟨b, hb⟩ := hI.nonempty
  have hbN : b ∉ cl (I \ {b}) := by simpa using hind.notMem_closure hb
  obtain ⟨h, hh, hhN, -⟩ := exists_isClosedCopy_range_eq hcl hhom
    (cl.isClosed_closure (I \ {b})) ⟨I \ {b}, cl.le_closure _, hI.sdiff (finite_singleton b),
      hind.mono sdiff_subset⟩ finite_empty (empty_subset _)
  exact ⟨h, hh, fun hr => hbN (hhN ▸ hr ▸ mem_univ b)⟩

/-! ### Copies in one structure -/

variable {C : Type w'} [L.Structure C]

/-- Let `e` and `e'` be elementary embeddings of `G` in the structure `C`. The copy `e(G)` is
**closed in** the copy `e'(G)`: we have `e = e' ∘ h` for a closed copy `h`. -/
def IsClosedIn (cl : ClosureOperator (Set G)) (e e' : G ↪ₑ[L] C) : Prop :=
  ∃ h : G → G, IsClosedCopy L cl h ∧ ∀ g, e g = e' (h g)

/-- Let `e` and `e'` be elementary embeddings of `G` in the structure `C`. The copy `e(G)` is a
**proper closed** subset of the copy `e'(G)`. -/
def IsProperClosedIn (cl : ClosureOperator (Set G)) (e e' : G ↪ₑ[L] C) : Prop :=
  ∃ h : G → G, IsClosedCopy L cl h ∧ range h ≠ univ ∧ ∀ g, e g = e' (h g)

variable {e e' e'' : G ↪ₑ[L] C}

theorem IsProperClosedIn.isClosedIn (h : IsProperClosedIn cl e e') : IsClosedIn cl e e' :=
  let ⟨h, hh, _, he⟩ := h
  ⟨h, hh, he⟩

theorem IsClosedIn.refl (e : G ↪ₑ[L] C) : IsClosedIn cl e e := ⟨id, .id, fun _ => rfl⟩

theorem IsClosedIn.range_subset (h : IsClosedIn cl e e') : range e ⊆ range e' := by
  obtain ⟨h, -, he⟩ := h
  rintro _ ⟨g, rfl⟩
  exact ⟨h g, (he g).symm⟩

/-- A proper closed copy is not the whole copy. -/
theorem IsProperClosedIn.exists_notMem (h : IsProperClosedIn cl e e') :
    ∃ x ∈ range e', x ∉ range e := by
  obtain ⟨h, -, hne, he⟩ := h
  obtain ⟨g, hg⟩ := (ne_univ_iff_exists_notMem _).1 hne
  refine ⟨e' g, mem_range_self g, ?_⟩
  rintro ⟨g', hg'⟩
  exact hg ⟨g', e'.injective ((he g').symm.trans hg')⟩

theorem IsClosedIn.trans_isProperClosedIn (hcl : cl.IsFinitary) (h : IsClosedIn cl e e')
    (h' : IsProperClosedIn cl e' e'') : IsProperClosedIn cl e e'' := by
  obtain ⟨h₁, hh₁, he₁⟩ := h
  obtain ⟨h₂, hh₂, hne, he₂⟩ := h'
  refine ⟨h₂ ∘ h₁, hh₂.comp hcl hh₁, fun hr => hne (univ_subset_iff.1 ?_), fun g => ?_⟩
  · exact hr.symm.subset.trans (range_comp_subset_range h₁ h₂)
  · rw [he₁, he₂, Function.comp_apply]

/-- **Successor step.** Suppose that two families in `C` that are indexed by `G` and have the same
type are conjugate under an automorphism of `C`. If there is a proper closed copy of `G`, then every
copy of `G` in `C` is a proper closed subset of another copy. -/
theorem exists_isProperClosedIn (hcopy : ∃ h : G → G, IsClosedCopy L cl h ∧ range h ≠ univ)
    (hC : ∀ a b : G → C, L.SameType a b → ∃ ρ : C ≃[L] C, ∀ g, ρ (a g) = b g) (e : G ↪ₑ[L] C) :
    ∃ e' : G ↪ₑ[L] C, IsProperClosedIn cl e e' := by
  obtain ⟨h, hh, hne⟩ := hcopy
  obtain ⟨ρ, hρ⟩ := hC (e ∘ h) e
    (((e.sameType h).symm.trans hh.sameType).trans (e.sameType _root_.id))
  exact ⟨ρ.toElementaryEmbedding.comp e, h, hh, hne, fun g => (hρ g).symm⟩

/-- **Limit step** (see Lemma 2.3 of the paper). Let `s` be a nonempty countable set of copies of
`G` in `C` such that for any two of them one is closed in the other one. Then there is a copy of `G`
in `C` in which all members of `s` are closed. In the proof it is the union of the members of
`s`. -/
theorem exists_forall_isClosedIn [Countable G] (hcl : cl.IsFinitary) {s : Set (G ↪ₑ[L] C)}
    (hs : s.Countable) (hne : s.Nonempty)
    (hchain : ∀ e ∈ s, ∀ e' ∈ s, e = e' ∨ IsProperClosedIn cl e e' ∨ IsProperClosedIn cl e' e) :
    ∃ e' : G ↪ₑ[L] C, ∀ e ∈ s, IsClosedIn cl e e' := by
  -- two members of `s` are closed in a third one
  have hdir {e e' : G ↪ₑ[L] C} (he : e ∈ s) (he' : e' ∈ s) :
      ∃ e'' ∈ s, IsClosedIn cl e e'' ∧ IsClosedIn cl e' e'' := by
    rcases hchain e he e' he' with rfl | h | h
    · exact ⟨e, he, .refl e, .refl e⟩
    · exact ⟨e', he', h.isClosedIn, .refl e'⟩
    · exact ⟨e, he, .refl e, h.isClosedIn⟩
  -- in a finite map `e ∘ σ` we can replace `e` by a larger copy
  have hup {e e' : G ↪ₑ[L] C} (h : IsClosedIn cl e e') {σ : G ≃[L] G} (hσ : σ ∈ closureAut L cl)
      {S : Set G} (hS : S.Finite) :
      ∃ τ ∈ closureAut L cl, ∀ g ∈ S, e (σ g) = e' (τ g) := by
    obtain ⟨h, hh, he⟩ := h
    obtain ⟨τ, hτ, hτh⟩ := hh.exists_equiv (σ '' S) (hS.image σ)
    refine ⟨τ.comp σ, comp_mem_closureAut hτ hσ, fun g hg => ?_⟩
    rw [he, hτh _ (mem_image_of_mem σ hg), Language.Equiv.comp_apply]
  let N : Set C := ⋃ e ∈ s, range e
  have hN : N.Countable := hs.biUnion fun e _ => countable_range e
  obtain ⟨f, hfN, hf⟩ := exists_map_of_back_forth (N := N) hN
    (Φ := {f | ∃ e ∈ s, ∃ σ ∈ closureAut L cl, e ∘ σ = f})
    (hne.elim fun e he => ⟨_, e, he, _, refl_mem_closureAut, rfl⟩)
    (by
      rintro _ ⟨e, he, σ, hσ, rfl⟩ S - x
      exact ⟨_, ⟨e, he, σ, hσ, rfl⟩, fun _ _ => rfl, mem_biUnion he (mem_range_self (σ x))⟩)
    (by
      rintro _ ⟨e, he, σ, hσ, rfl⟩ S - y hy
      obtain ⟨e', he', g, rfl⟩ := mem_iUnion₂.1 hy
      obtain ⟨e'', he'', h, h, -, hh⟩ := hdir he he'
      obtain ⟨τ, hτ, hτS⟩ := hup ‹_› hσ S.finite_toSet
      refine ⟨_, ⟨e'', he'', τ, hτ, rfl⟩, fun s hs => (hτS s hs).symm, τ.symm (h g), ?_⟩
      rw [Function.comp_apply, τ.apply_symm_apply, hh])
  -- on finite sets, the limit `f` is given by an arbitrarily large member of `s`
  have hf' {e : G ↪ₑ[L] C} (he : e ∈ s) {S : Set G} (hS : S.Finite) :
      ∃ e' ∈ s, IsClosedIn cl e e' ∧ ∃ σ ∈ closureAut L cl, ∀ g ∈ S, f g = e' (σ g) := by
    obtain ⟨_, ⟨e₁, he₁, σ, hσ, rfl⟩, h₁⟩ := hf hS.toFinset
    obtain ⟨e₂, he₂, h, h'⟩ := hdir he he₁
    obtain ⟨τ, hτ, hτS⟩ := hup h' hσ hS
    exact ⟨e₂, he₂, h, τ, hτ, fun g hg => (h₁ g (hS.mem_toFinset.2 hg)).trans (hτS g hg)⟩
  have hfφ ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → G) : φ.Realize (f ∘ x) ↔ φ.Realize x := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨e', -, -, σ, -, hσ⟩ := hf' he (finite_range x)
    have : f ∘ x = e' ∘ (σ ∘ x) := funext fun i => hσ _ (mem_range_self i)
    rw [this, e'.map_formula, StrongHomClass.realize_formula]
  let e₀ : G ↪ₑ[L] C := ⟨f, hfφ⟩
  have he₀ : (e₀ : G → C) = f := rfl
  refine ⟨e₀, fun e he => ?_⟩
  -- the map `h` with `e = e₀ ∘ h`
  have hex (g : G) : ∃ g', f g' = e g :=
    hfN.symm.subset (mem_biUnion he (mem_range_self g))
  choose h hh using hex
  refine ⟨h, ⟨cl.isClosed_iff_closure_le.2 fun a ha => ?_, fun S hS => ?_⟩, fun g => (hh g).symm⟩
  · obtain ⟨A, hAh, hA, haA⟩ := hcl _ ha
    obtain ⟨e', -, ⟨k, hk, hke⟩, σ, hσ, hσf⟩ := hf' he (hA.insert a)
    have hAk : σ '' A ⊆ range k := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨g, rfl⟩ := hAh ht
      refine ⟨g, e'.injective ?_⟩
      rw [← hke, ← hh, hσf _ (mem_insert_of_mem a ht)]
    obtain ⟨g, hg⟩ := hk.isClosed.closure_le_iff.2 hAk ((apply_mem_closure_iff hσ).2 haA)
    refine ⟨g, e₀.injective ?_⟩
    rw [he₀, hh, hke, hg, hσf _ (mem_insert a A)]
  · obtain ⟨e', -, ⟨k, hk, hke⟩, σ, hσ, hσf⟩ := hf' he (hS.image h)
    obtain ⟨τ, hτ, hτk⟩ := hk.exists_equiv S hS
    refine ⟨σ.symm.comp τ, comp_mem_closureAut (symm_mem_closureAut hσ) hτ, fun g hg => ?_⟩
    have : σ (h g) = τ g := e'.injective <| by
      rw [← hσf _ (mem_image_of_mem h hg), hh, hke, hτk g hg]
    rw [Language.Equiv.comp_apply, ← this, σ.symm_apply_apply]

end P0038
