module

public import Formalized.Common.Monster.Types
public import Formalized.Common.Rounded.Diagram

/-!
# Monster models of the theory of rounded structures

Let `R` be a rounding (see `Formalized.Common.Rounded.Basic`), and let `𝕄` be a saturated or a
monster model of `R.theory`, with a frame `F`. The type of a family of elements is determined by its
diagram (`Formalized.Common.Rounded.Diagram`). This file draws the conclusions about embeddings of
small frames into `𝕄` and about automorphisms of `𝕄`.

* `Rounded.Rounding.Frame.Alike`: two families in two frames enumerate isomorphic closed parts, that
  is, parts that are closed under the functions. Such families are compared without words of
  functions;
* `Rounded.Rounding.Frame.Alike.sameType`: then they have the same type;
* `Rounded.Rounding.Frame.Alike.exists_equiv`: so an isomorphism between small closed subsets of a
  monster model extends to an automorphism;
* `Rounded.Rounding.Frame.exists_embeds`: a small frame embeds into a saturated model over a closed
  part that is embedded already; `Rounded.Rounding.Frame.exists_embeds_of_sameDiagram` is the same
  for a part that need not be closed;
* `Rounded.Rounding.Frame.Fits.exists_shift`: if there is only one component, then every
  automorphism translates the positions.

A typical application starts with a small closed set `S` in the monster model. New points are added
to the frame on `S` by gluing (`Formalized.Common.Rounded.Glue`), the result is embedded into the
monster model over `S` by `exists_embeds`, and two copies of one closed set in the image are mapped
to each other by `Alike.exists_equiv`. The hypotheses of these theorems follow from `Embeds.alike`:
two embeddings of one frame are alike.

As in `Formalized.Common.Monster.Saturated`, a set or a family is small if it has fewer than `κ`
members, and the index types may lie in any universe.
-/

@[expose] public noncomputable section

universe w w' u₁

namespace Rounded

open Cardinal FirstOrder Language

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G}

namespace Rounding.Frame

/-! ### Families that enumerate isomorphic closed parts -/

section Alike

variable {ι : Type*} {M M' : Type*}

/-- The families `a` and `b` enumerate closed parts of two frames, and `a i ↦ b i` is an isomorphism
between these parts. The positions are not mentioned, because the colours determine the differences
of the positions inside a component (`Rounded.Rounding.Frame.pos_sub_eq`). -/
structure Alike (F : R.Frame M) (F' : R.Frame M') (a : ι → M) (b : ι → M') : Prop where
  /-- The two parts are closed under the functions, and the map `a i ↦ b i` respects them. -/
  mv : ∀ n i, ∃ j, F.mv n (a i) = a j ∧ F'.mv n (b i) = b j
  /-- The map `a i ↦ b i` is well defined and injective. -/
  eq_iff : ∀ i j, a i = a j ↔ b i = b j
  /-- It respects the components. -/
  comp_iff : ∀ i j, F.comp (a i) (a j) ↔ F'.comp (b i) (b j)
  /-- It respects the colours. -/
  col_eq : ∀ k i j, F.comp (a i) (a j) → F'.col k (b i) (b j) = F.col k (a i) (a j)

/-- Two embeddings of one frame are alike. -/
theorem Embeds.alike {X : Type*} {E : R.Frame X} {F : R.Frame M} {F' : R.Frame M'} {i : X → M}
    {j : X → M'} (hi : E.Embeds F i) (hj : E.Embeds F' j) : F.Alike F' i j where
  mv n x := ⟨E.mv n x, (hi.mv n x).symm, (hj.mv n x).symm⟩
  eq_iff _ _ := hi.injective.eq_iff.trans hj.injective.eq_iff.symm
  comp_iff x y := (hi.comp x y).trans (hj.comp x y).symm
  col_eq k x y h :=
    have h' := (hi.comp x y).1 h
    (hj.col k x y h').trans (hi.col k x y h').symm

/-- Families that are alike have the same diagram, because corresponding words lead to corresponding
members of the families. -/
theorem Alike.sameDiagram {F : R.Frame M} {F' : R.Frame M'} {a : ι → M} {b : ι → M'}
    (h : F.Alike F' a b) : F.SameDiagram F' a b := by
  have key (p : List ℕ × ι) : ∃ j, F.at a p = a j ∧ F'.at b p = b j := by
    obtain ⟨u, i⟩ := p
    induction u generalizing i with
    | nil => exact ⟨i, rfl, rfl⟩
    | cons n u ih =>
      obtain ⟨j, hj, hj'⟩ := h.mv n i
      obtain ⟨l, hl, hl'⟩ := ih j
      exact ⟨l, (congrArg (run F.mv u) hj).trans hl, (congrArg (run F'.mv u) hj').trans hl'⟩
  choose j hj hj' using key
  refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_⟩ <;> rw [hj, hj, hj', hj']
  exacts [h.eq_iff _ _, h.comp_iff _ _, fun hpq k => h.col_eq k _ _ hpq]

/-- Families that are alike look the same. -/
theorem Alike.sameView {F : R.Frame M} {F' : R.Frame M'} {a : ι → M} {b : ι → M'}
    (h : F.Alike F' a b) (Θ : Finset (List ℕ × ι)) (K : ℕ) (H : ℝ) :
    F.SameView F' Θ K H a b :=
  h.sameDiagram.sameView Θ K H

end Alike

/-! ### Models of the theory -/

section Models

variable [ProperSpace P] {ι : Type u₁} {M : Type w} {M' : Type w'} [R.lang.Structure M]
  [R.lang.Structure M'] [Nonempty M] [Nonempty M'] [M ⊨ R.theory] [M' ⊨ R.theory] {F : R.Frame M}
  {F' : R.Frame M'}

/-- Families in two models that are alike have the same type. -/
theorem Alike.sameType (hF : F.Fits) (hF' : F'.Fits) {a : ι → M} {b : ι → M'}
    (h : F.Alike F' a b) : R.lang.SameType a b :=
  h.sameDiagram.sameType hF hF'

/-- **Extension.** Let `E` be a frame on a small set `Z`, and let the small family `f` in `Z` have
the same diagram as the family `a` in a saturated model. Then there is an embedding of `E` into the
model that maps `f i` to `a i`. -/
theorem exists_embeds_of_sameDiagram {κ : Cardinal.{w}} (h : R.lang.IsSaturated κ M) (hκ : ℵ₀ ≤ κ)
    (hF : F.Fits) {Z : Type w'} (E : R.Frame Z) (hZ : lift.{w} #Z < lift.{w'} κ)
    (hι : lift.{w} #ι < lift.{u₁} κ) {f : ι → Z} {a : ι → M} (hfa : E.SameDiagram F f a) :
    ∃ j : Z → M, E.Embeds F j ∧ ∀ i, j (f i) = a i := by
  rcases isEmpty_or_nonempty Z with hZ₀ | hZ₀
  · exact ⟨isEmptyElim, ⟨fun x => isEmptyElim x, fun _ x => isEmptyElim x, fun x => isEmptyElim x,
      fun _ x => isEmptyElim x⟩, fun i => isEmptyElim (f i)⟩
  -- the structure that belongs to `E` embeds into a model `N`
  let _ := E.toStructure
  have hE : E.Fits := E.fits_toStructure
  obtain ⟨N, _, _, _, ⟨c⟩⟩ := IsRounded.exists_model ⟨E, hE⟩
  obtain ⟨F', hF'⟩ := R.isRounded_of_model N
  have hca : F'.SameDiagram F (c ∘ f) a :=
    ((embeds_of_embedding hE hF' c).sameDiagram f).symm.trans hfa
  -- there is a family `d` in `M` such that `a, d` has the same type as `c ∘ f, c`
  obtain ⟨d, hd⟩ := h.exists_sameType_sumElim hκ hι hZ (hca.sameType hF' hF) c
  obtain ⟨g, rfl⟩ := exists_embedding_eq_of_isQF_realize (z := d) fun ψ hψ hid =>
    (hd.comp Sum.inr ψ).1 ((hψ.realize_formula_embedding c).2 hid)
  exact ⟨g, embeds_of_embedding hE hF g, fun i =>
    ((hd.eq_iff (i := .inl i) (j := .inr (f i))).1 rfl).symm⟩

/-- **Extension** for a closed part. Let `E` be a frame on a small set `Z`, and let a closed part of
`Z` be embedded into a saturated model. This part is enumerated by the small family `f`, and `f i`
is mapped to `a i`. Then the embedding extends to `Z`. If `f` and `a` are embeddings of one frame,
then the hypothesis `hfa` is `Rounded.Rounding.Frame.Embeds.alike`. -/
theorem exists_embeds {κ : Cardinal.{w}} (h : R.lang.IsSaturated κ M) (hκ : ℵ₀ ≤ κ) (hF : F.Fits)
    {Z : Type w'} (E : R.Frame Z) (hZ : lift.{w} #Z < lift.{w'} κ)
    (hι : lift.{w} #ι < lift.{u₁} κ) {f : ι → Z} {a : ι → M} (hfa : E.Alike F f a) :
    ∃ j : Z → M, E.Embeds F j ∧ ∀ i, j (f i) = a i :=
  exists_embeds_of_sameDiagram h hκ hF E hZ hι hfa.sameDiagram

/-- **Homogeneity.** Small families in a monster model that are alike are conjugate under an
automorphism. -/
theorem Alike.exists_equiv {κ : Cardinal.{w}} (h : R.lang.IsMonster κ M) (hF : F.Fits)
    (hι : lift.{w} #ι < lift.{u₁} κ) {a b : ι → M} (hab : F.Alike F a b) :
    ∃ σ : M ≃[R.lang] M, ∀ i, σ (a i) = b i :=
  h.exists_equiv_of_sameType hι (hab.sameType hF hF)

end Models

section Automorphisms

variable {M : Type w} [R.lang.Structure M] {F : R.Frame M}

/-- An automorphism is an embedding of the frame into itself. -/
theorem Fits.embeds_equiv (hF : F.Fits) (σ : M ≃[R.lang] M) : F.Embeds F σ :=
  embeds_of_embedding hF hF σ.toEmbedding

/-- If there is only one component, then every automorphism translates the positions. -/
theorem Fits.exists_shift (hF : F.Fits) (hc : R.conn) (σ : M ≃[R.lang] M) :
    ∃ s : P, ∀ x, F.pos (σ x) = F.pos x + s := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x => isEmptyElim x⟩
  · exact ⟨F.pos (σ x₀) - F.pos x₀, fun x => sub_eq_iff_eq_add'.1 <|
      sub_eq_sub_iff_sub_eq_sub.1 ((hF.embeds_equiv σ).pos_sub (F.comp_of_conn hc x₀ x))⟩

end Automorphisms

end Rounding.Frame

end Rounded
