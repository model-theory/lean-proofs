module

public import Formalized.Common.Rounded.Ultraproduct
public import Formalized.Common.UniversalClass

/-!
# Rounded structures

Let `R` be a rounding: a group of positions with colours for every precision (see
`Formalized.Common.Rounded.Basic`). This file defines the first-order language that belongs to `R`
and the class of the structures whose symbols are given by a frame.

* `Rounded.Rounding.lang`: the language `R.lang` has a unary function symbol for every index `n` and
  a binary relation symbol for every colour of every precision `k`.
* `Rounded.Rounding.Frame.Fits`: the structure on a set `M` is the one that belongs to a frame `F`
  on `M`. The function symbols stand for the functions of `F`, and the relation symbol for the
  colour `g` of precision `k` holds for `(x, y)` if `x` and `y` are in one component and have the
  colour `g`. `Rounded.Rounding.Frame.toStructure` is the structure that belongs to `F`.
* `Rounded.Rounding.IsRounded`: a *rounded structure* is a structure that belongs to some frame. The
  positions are not part of the structure, but the differences of the positions inside a component
  are determined by it (`Rounded.Rounding.Frame.Embeds.pos_sub`).
* `Rounded.Rounding.Frame.Embeds.toEmbedding`, `Rounded.Rounding.Frame.embeds_of_embedding`: the
  embeddings of rounded structures are the embeddings of their frames.
* `Rounded.Rounding.isRounded_product`: ultraproducts of rounded structures are rounded, if closed
  balls in the group of positions are compact.
* `Rounded.Rounding.isUniversalClass_isRounded`, `Rounded.Rounding.model_universalTheory_iff`: so
  the rounded structures are a universal class. Its universal theory does not depend on the universe
  from which the structures are taken.
-/

@[expose] public noncomputable section

universe w

namespace Rounded

open FirstOrder Language Structure Filter

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]

/-! ### The language -/

/-- The relation symbols: a binary symbol for every colour of every precision `k`. -/
inductive ColourRel (G : ℕ → Type) : ℕ → Type
  | colour (k : ℕ) (g : G k) : ColourRel G 2

/-- The language that belongs to a rounding. It has a unary function symbol for every index, and a
binary relation symbol for every colour of every precision. -/
def Rounding.lang (_ : Rounding P G) : Language.{0, 0} := ⟨MoveFunc, ColourRel G⟩

/-- The function symbol of index `n`. -/
abbrev Rounding.moveSymb (R : Rounding P G) (n : ℕ) : R.lang.Functions 1 := MoveFunc.move n

/-- The relation symbol for the colour `g` of precision `k`. -/
abbrev Rounding.colourSymb (R : Rounding P G) (k : ℕ) (g : G k) : R.lang.Relations 2 :=
  ColourRel.colour k g

instance (R : Rounding P G) [∀ k, Countable (G k)] : Countable R.lang.Symbols := by
  have h₁ : Countable (Σ l, MoveFunc l) :=
    Function.Surjective.countable (f := fun n : ℕ => (⟨1, .move n⟩ : Σ l, MoveFunc l))
      (by rintro ⟨_, ⟨n⟩⟩; exact ⟨n, rfl⟩)
  have h₂ : Countable (Σ l, ColourRel G l) :=
    Function.Surjective.countable
      (f := fun c : Σ k, G k => (⟨2, .colour c.1 c.2⟩ : Σ l, ColourRel G l))
      (by rintro ⟨_, ⟨k, g⟩⟩; exact ⟨⟨k, g⟩, rfl⟩)
  exact inferInstanceAs (Countable ((Σ l, MoveFunc l) ⊕ Σ l, ColourRel G l))

/-- The language has no constant symbols. -/
instance (R : Rounding P G) : IsEmpty R.lang.Constants :=
  ⟨fun c => nomatch (c : MoveFunc 0)⟩

/-- The language has no relation symbols of arity `0`. -/
instance (R : Rounding P G) : IsEmpty (R.lang.Relations 0) :=
  ⟨fun c => nomatch (c : ColourRel G 0)⟩

variable {R : Rounding P G} {A M M' : Type*}

/-! ### Frames and structures -/

namespace Rounding.Frame

/-- The structure on `M` is the one that belongs to the frame `F`. -/
structure Fits [R.lang.Structure M] (F : R.Frame M) : Prop where
  funMap_move : ∀ n (x : Fin 1 → M), funMap (R.moveSymb n) x = F.mv n (x 0)
  relMap_colour : ∀ k g (x : Fin 2 → M),
    RelMap (R.colourSymb k g) x ↔ F.comp (x 0) (x 1) ∧ F.col k (x 0) (x 1) = g

/-- The structure that belongs to a frame. -/
@[instance_reducible]
def toStructure (F : R.Frame M) : R.lang.Structure M where
  funMap := fun f => match f with
    | .move n => fun x => F.mv n (x 0)
  RelMap := fun r => match r with
    | .colour k g => fun x => F.comp (x 0) (x 1) ∧ F.col k (x 0) (x 1) = g

theorem fits_toStructure (F : R.Frame M) : letI := F.toStructure; F.Fits :=
  letI := F.toStructure
  ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩

section Fits

variable [R.lang.Structure M] [R.lang.Structure M'] {E : R.Frame M} {E' : R.Frame M'}

theorem Fits.realize_move (hE : E.Fits) {α : Type*} (n : ℕ) (t : R.lang.Term α) (v : α → M) :
    ((R.moveSymb n).apply₁ t).realize v = E.mv n (t.realize v) :=
  Term.realize_functions_apply₁.trans (hE.funMap_move n _)

theorem Fits.realize_colour (hE : E.Fits) {α : Type*} {k : ℕ} {g : G k} (t₁ t₂ : R.lang.Term α)
    (v : α → M) : ((R.colourSymb k g).formula₂ t₁ t₂).Realize v ↔
      E.comp (t₁.realize v) (t₂.realize v) ∧ E.col k (t₁.realize v) (t₂.realize v) = g :=
  Formula.realize_rel₂.trans (hE.relMap_colour k g _)

/-- An embedding of frames is an embedding of the structures that belong to them. -/
def Embeds.toEmbedding {i : M → M'} (h : E.Embeds E' i) (hE : E.Fits) (hE' : E'.Fits) :
    M ↪[R.lang] M' where
  toFun := i
  inj' := h.injective
  map_fun' := fun f => match f with
    | .move n => fun x => (congrArg i (hE.funMap_move n x)).trans
        ((h.mv n _).trans (hE'.funMap_move n (i ∘ x)).symm)
  map_rel' := fun r => match r with
    | .colour k g => fun x => (hE'.relMap_colour k g (i ∘ x)).trans <| .trans
        ⟨fun ⟨h₁, h₂⟩ => have h₃ := (h.comp _ _).1 h₁; ⟨h₃, (h.col k _ _ h₃).symm.trans h₂⟩,
          fun ⟨h₁, h₂⟩ => ⟨(h.comp _ _).2 h₁, (h.col k _ _ h₁).trans h₂⟩⟩
        (hE.relMap_colour k g x).symm

@[simp]
theorem Embeds.coe_toEmbedding {i : M → M'} (h : E.Embeds E' i) (hE : E.Fits) (hE' : E'.Fits) :
    ⇑(h.toEmbedding hE hE') = i := rfl

/-- An embedding of the structures that belong to two frames is an embedding of the frames. -/
theorem embeds_of_embedding (hE : E.Fits) (hE' : E'.Fits) (f : M ↪[R.lang] M') :
    E.Embeds E' f := by
  have key : ∀ k g x y, E'.comp (f x) (f y) ∧ E'.col k (f x) (f y) = g ↔
      E.comp x y ∧ E.col k x y = g := fun k g x y =>
    (hE'.relMap_colour k g (f ∘ ![x, y])).symm.trans
      ((f.map_rel (R.colourSymb k g) ![x, y]).trans (hE.relMap_colour k g ![x, y]))
  refine ⟨f.injective, fun n x => ?_, fun x y => ⟨fun h => ((key 0 _ x y).1 ⟨h, rfl⟩).1,
    fun h => ((key 0 _ x y).2 ⟨h, rfl⟩).1⟩, fun k x y h => ((key k _ x y).2 ⟨h, rfl⟩).2⟩
  exact (congrArg f (hE.funMap_move n fun _ => x)).symm.trans
    ((f.map_fun (R.moveSymb n) fun _ => x).trans (hE'.funMap_move n _))

end Fits

section Restrict

variable [R.lang.Structure A] [R.lang.Structure M]

/-- The restriction of a frame along an embedding of structures. The positions of the restriction
are the restrictions of the positions. -/
def restrict (F : R.Frame M) (hF : F.Fits) (f : A ↪[R.lang] M) : R.Frame A :=
  F.comap f f.injective (fun n a => funMap (R.moveSymb n) fun _ => a) fun n _ =>
    (f.map_fun (R.moveSymb n) _).trans (hF.funMap_move n _)

theorem Fits.restrict {F : R.Frame M} (hF : F.Fits) (f : A ↪[R.lang] M) :
    (F.restrict hF f).Fits where
  funMap_move n x := congrArg (funMap (R.moveSymb n)) (funext fun i => congrArg x (Fin.eq_zero i))
  relMap_colour k g x :=
    (f.map_rel (R.colourSymb k g) x).symm.trans (hF.relMap_colour k g (f ∘ x))

theorem Fits.restrict_embeds {F : R.Frame M} (hF : F.Fits) (f : A ↪[R.lang] M) :
    (F.restrict hF f).Embeds F f :=
  F.comap_embeds _ _ _ _

end Restrict

end Rounding.Frame

/-! ### The class of rounded structures -/

/-- A structure is *rounded* if it belongs to a frame. -/
def Rounding.IsRounded (R : Rounding P G) (M : Type*) [R.lang.Structure M] : Prop :=
  ∃ F : R.Frame M, F.Fits

theorem Rounding.Frame.isRounded_toStructure (F : R.Frame M) :
    letI := F.toStructure
    R.IsRounded M :=
  letI := F.toStructure
  ⟨F, F.fits_toStructure⟩

/-- There is a rounded structure on every set: without arrows, with one component, and with all
colours equal to `0`. -/
theorem Rounding.exists_isRounded (R : Rounding P G) (M : Type*) :
    ∃ _ : R.lang.Structure M, R.IsRounded M :=
  ⟨_, (R.trivialFrame M).isRounded_toStructure⟩

/-- Structures that embed into a rounded structure are rounded. -/
theorem Rounding.IsRounded.of_embedding [R.lang.Structure A] [R.lang.Structure M]
    (f : A ↪[R.lang] M) (h : R.IsRounded M) : R.IsRounded A :=
  let ⟨F, hF⟩ := h
  ⟨F.restrict hF f, hF.restrict f⟩

/-- An ultraproduct of rounded structures is rounded. -/
theorem Rounding.isRounded_product [ProperSpace P] (R : Rounding P G) {ι : Type*}
    (U : Ultrafilter ι) {M : ι → Type*} [∀ i, R.lang.Structure (M i)]
    (h : ∀ i, R.IsRounded (M i)) : R.IsRounded ((U : Filter ι).Product M) := by
  choose F hF using h
  -- every element of the ultraproduct is the class of the family `e q`
  let e : (U : Filter ι).Product M → ∀ i, M i := Quotient.out
  have he : ∀ q, ((e q : ∀ i, M i) : (U : Filter ι).Product M) = q := Quotient.out_eq
  have hx : ∀ {n : ℕ} (x : Fin n → (U : Filter ι).Product M),
      (fun j => ((e (x j) : ∀ i, M i) : (U : Filter ι).Product M)) = x := fun x =>
    funext fun j => he (x j)
  have he' : ∀ (q : (U : Filter ι).Product M) (y : ∀ i, M i),
      q = (y : (U : Filter ι).Product M) → ∀ᶠ i in U, e q i = y i := fun q y h =>
    Quotient.exact ((he q).trans h)
  obtain ⟨E, hE, hE'⟩ := R.exists_frame_ultraproduct U F e
    (fun q q' h => by rw [← he q, ← he q']; exact Quotient.sound h)
    (fun n q => funMap (R.moveSymb n) fun _ => q) fun n q => by
      refine (he' _ (fun i => funMap (R.moveSymb n) fun _ => e q i) ?_).mono fun i hi =>
        hi.trans ((hF i).funMap_move n _)
      rw [← Ultraproduct.funMap_cast, hx]
      rfl
  refine ⟨E, fun n x => ?_, fun k g x => ?_⟩
  · rw [hE]
    exact congrArg (funMap (R.moveSymb n)) (funext fun i => congrArg x (Fin.eq_zero i))
  · rw [hE']
    refine Iff.trans ?_ (eventually_congr (.of_forall fun i =>
      (hF i).relMap_colour k g fun j => e (x j) i))
    conv_lhs => rw [← hx x]
    exact relMap_quotient_mk' _ _ _

/-- **The rounded structures are a universal class.** -/
theorem Rounding.isUniversalClass_isRounded [ProperSpace P] (R : Rounding P G) :
    IsUniversalClass fun (M : Type w) [R.lang.Structure M] => R.IsRounded M :=
  isUniversalClass_of_ultraproduct (fun _ _ _ _ _ f h => h.of_embedding f)
    fun _ U _ _ _ h => R.isRounded_product U h

/-- A nonempty structure, in any universe, is a model of the universal theory of the rounded
structures if and only if it is rounded. The theory is defined by the rounded structures in
`Type`. -/
theorem Rounding.model_universalTheory_iff [ProperSpace P] (R : Rounding P G) {M : Type w}
    [R.lang.Structure M] [Nonempty M] :
    M ⊨ universalTheory (fun (N : Type) [R.lang.Structure N] => R.IsRounded N) ↔
      R.IsRounded M := by
  refine ⟨fun hM => ?_, fun hM => ?_⟩
  · obtain ⟨_, U, _, _, _, hN, ⟨f⟩⟩ := exists_embedding_ultraproduct hM
    exact (R.isRounded_product U hN).of_embedding f
  · exact model_universalTheory_of_forall_elementaryEmbedding fun _ _ _ f =>
      hM.of_embedding f.toEmbedding

end Rounded
