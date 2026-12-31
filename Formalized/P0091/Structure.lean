module

public import Formalized.Common.UniversalClass
public import Formalized.P0091.Ultraproduct

/-!
# Structures with a hidden random order

This file defines the first-order language of the construction and the class of the structures whose
symbols are given by a frame.

* `P0091.lang`: a countable language. It has a unary function symbol for every index `n`, and for
  every precision `k`, every length `l + 2` and every label `c` of precision `k` it has a relation
  symbol of arity `l + 2`.
* `P0091.Labelling.Fits`: the structure on a set `M` is the one that belongs to a labelling. The
  relation symbol for the label `c` of precision `k` holds for a tuple if its label of precision `k`
  is `c`. `P0091.Labelling.toStructure` is the structure that belongs to a labelling.
* `P0091.IsRounded`: a structure is *rounded* if it belongs to a frame. The random order is not part
  of the structure, but the probabilities `ord.p a` are determined by it
  (`P0091.Frame.p_eq_of_lab_eq`).
* `P0091.Labelling.Embeds.toEmbedding`, `P0091.Labelling.embeds_of_embedding`: the embeddings of the
  structures are the embeddings of the labellings.
* `P0091.IsRounded.of_embedding`, `P0091.isRounded_product`, `P0091.model_universalTheory_iff`: the
  class of the rounded structures is closed under substructures and ultraproducts, and so its
  nonempty members are the models of a universal theory. This theory does not depend on the universe
  from which the structures are taken.
-/

@[expose] public noncomputable section

universe w

namespace P0091

open FirstOrder Language Structure Filter Rounded

/-! ### The language -/

/-- The relation symbols: a symbol of arity `l + 2` for every label `c` of every precision `k`. -/
inductive LabelRel : ℕ → Type
  | label (k l : ℕ) (c : Label k) : LabelRel (l + 2)

/-- The language of the construction. It has a unary function symbol for every index `n`, and a
relation symbol of arity `l + 2` for every label of every precision, for all `l`. -/
def lang : Language.{0, 0} := ⟨MoveFunc, LabelRel⟩

/-- The function symbol of index `n`. -/
abbrev moveSymb (n : ℕ) : lang.Functions 1 := MoveFunc.move n

/-- The relation symbol for the label `c` of precision `k` of tuples of length `l + 2`. -/
abbrev labelSymb {k : ℕ} (l : ℕ) (c : Label k) : lang.Relations (l + 2) := LabelRel.label k l c

instance : Countable lang.Symbols := by
  have h₁ : Countable (Σ l, MoveFunc l) :=
    Function.Surjective.countable (f := fun n : ℕ => (⟨1, .move n⟩ : Σ l, MoveFunc l))
      (by rintro ⟨_, ⟨n⟩⟩; exact ⟨n, rfl⟩)
  have h₂ : Countable (Σ l, LabelRel l) :=
    Function.Surjective.countable
      (f := fun c : Σ q : ℕ × ℕ, Label q.1 => (⟨c.1.2 + 2, .label _ _ c.2⟩ : Σ l, LabelRel l))
      (by rintro ⟨_, ⟨k, l, c⟩⟩; exact ⟨⟨(k, l), c⟩, rfl⟩)
  exact inferInstanceAs (Countable ((Σ l, MoveFunc l) ⊕ Σ l, LabelRel l))

/-- The language is countable. -/
theorem card_lang_le : lang.card ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0

/-- The language has no constant symbols. -/
instance : IsEmpty lang.Constants := ⟨fun c => nomatch (c : MoveFunc 0)⟩

/-- The language has no relation symbols of arity `0`. -/
instance : IsEmpty (lang.Relations 0) := ⟨fun c => nomatch (c : LabelRel 0)⟩

variable {A M M' : Type*}

/-! ### Labellings and structures -/

namespace Labelling

/-- The structure on `M` is the one that belongs to the labelling `B`. -/
structure Fits [lang.Structure M] (B : Labelling M) : Prop where
  funMap_move : ∀ n (x : Fin 1 → M), funMap (moveSymb n) x = B.mv n (x 0)
  relMap_label : ∀ {k : ℕ} (l : ℕ) (c : Label k) (x : Fin (l + 2) → M),
    RelMap (labelSymb l c) x ↔ B.lab k x = c

/-- The structure that belongs to a labelling. -/
@[instance_reducible]
def toStructure (B : Labelling M) : lang.Structure M where
  funMap := fun f => match f with
    | .move n => fun x => B.mv n (x 0)
  RelMap := fun r => match r with
    | .label k _ c => fun x => B.lab k x = c

theorem fits_toStructure (B : Labelling M) : letI := B.toStructure; B.Fits :=
  letI := B.toStructure
  ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩

/-- A structure is determined by the labelling to which it belongs. -/
theorem Fits.eq_toStructure [h : lang.Structure M] {B : Labelling M} (hB : B.Fits) :
    h = B.toStructure := by
  refine Structure.ext (funext fun l => funext fun f => ?_) (funext fun l => funext fun r => ?_)
  · match f with
    | .move n => exact funext (hB.funMap_move n)
  · match r with
    | .label k l c => exact funext fun x => propext (hB.relMap_label l c x)

section Fits

variable [lang.Structure M] [lang.Structure M'] {B : Labelling M} {B' : Labelling M'}

theorem Fits.realize_move (hB : B.Fits) {α : Type*} (n : ℕ) (t : lang.Term α) (v : α → M) :
    ((moveSymb n).apply₁ t).realize v = B.mv n (t.realize v) :=
  Term.realize_functions_apply₁.trans (hB.funMap_move n _)

theorem Fits.realize_label (hB : B.Fits) {α : Type*} {k l : ℕ} {c : Label k}
    (ts : Fin (l + 2) → lang.Term α) (v : α → M) :
    ((labelSymb l c).formula ts).Realize v ↔ B.lab k (fun i => (ts i).realize v) = c :=
  Formula.realize_rel.trans (hB.relMap_label l c _)

/-- An embedding of labellings is an embedding of the structures that belong to them. -/
def Embeds.toEmbedding {i : M → M'} (h : B.Embeds B' i) (hB : B.Fits) (hB' : B'.Fits) :
    M ↪[lang] M' where
  toFun := i
  inj' := h.injective
  map_fun' := fun f => match f with
    | .move n => fun x => (congrArg i (hB.funMap_move n x)).trans
        ((h.mv n _).trans (hB'.funMap_move n (i ∘ x)).symm)
  map_rel' := fun r => match r with
    | .label k l c => fun x => (hB'.relMap_label l c (i ∘ x)).trans <|
        (by rw [h.lab] : _ ↔ _).trans (hB.relMap_label l c x).symm

@[simp]
theorem Embeds.coe_toEmbedding {i : M → M'} (h : B.Embeds B' i) (hB : B.Fits) (hB' : B'.Fits) :
    ⇑(h.toEmbedding hB hB') = i := rfl

/-- An embedding of the structures that belong to two labellings is an embedding of the
labellings. -/
theorem embeds_of_embedding (hB : B.Fits) (hB' : B'.Fits) (f : M ↪[lang] M') :
    B.Embeds B' f := by
  refine ⟨f.injective, fun n x => ?_, fun k l a => ?_⟩
  · exact (congrArg f (hB.funMap_move n fun _ => x)).symm.trans
      ((f.map_fun (moveSymb n) fun _ => x).trans (hB'.funMap_move n _))
  · exact (hB'.relMap_label l _ (f ∘ a)).1 ((f.map_rel (labelSymb l (B.lab k a)) a).2
      ((hB.relMap_label l _ a).2 rfl))

end Fits

end Labelling

/-! ### The class of rounded structures -/

/-- A structure is *rounded* if it belongs to a frame. -/
def IsRounded (M : Type*) [lang.Structure M] : Prop :=
  ∃ F : Frame M, F.toLabelling.Fits

/-- The structure that belongs to a frame is rounded. -/
theorem Frame.isRounded_toStructure (F : Frame M) :
    letI := F.toLabelling.toStructure
    IsRounded M :=
  letI := F.toLabelling.toStructure
  ⟨F, F.toLabelling.fits_toStructure⟩

/-- There is a rounded structure on every set. -/
theorem exists_isRounded (M : Type*) : ∃ _ : lang.Structure M, IsRounded M :=
  ⟨_, (Frame.nonempty M).some.isRounded_toStructure⟩

/-- Structures that embed into a rounded structure are rounded. -/
theorem IsRounded.of_embedding [lang.Structure A] [lang.Structure M] (f : A ↪[lang] M)
    (h : IsRounded M) : IsRounded A := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F.comap f f.injective (fun n a => funMap (moveSymb n) fun _ => a) fun n _ =>
    (f.map_fun (moveSymb n) _).trans (hF.funMap_move n _), fun n x => ?_, fun l c x => ?_⟩
  · exact congrArg (funMap (moveSymb n)) (funext fun i => congrArg x (Fin.eq_zero i))
  · exact (f.map_rel (labelSymb l c) x).symm.trans (hF.relMap_label l c (f ∘ x))

/-- An ultraproduct of rounded structures is rounded. -/
theorem isRounded_product {ι : Type*} (U : Ultrafilter ι) {M : ι → Type*}
    [∀ i, lang.Structure (M i)] (h : ∀ i, IsRounded (M i)) :
    IsRounded ((U : Filter ι).Product M) := by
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
  obtain ⟨E, hE, hE'⟩ := exists_frame_ultraproduct U F e
    (fun q q' h => by rw [← he q, ← he q']; exact Quotient.sound h)
    (fun n q => funMap (moveSymb n) fun _ => q) fun n q => by
      refine (he' _ (fun i => funMap (moveSymb n) fun _ => e q i) ?_).mono fun i hi =>
        hi.trans ((hF i).funMap_move n _)
      rw [← Ultraproduct.funMap_cast, hx]
      rfl
  refine ⟨E, fun n x => ?_, fun l c x => ?_⟩
  · rw [hE]
    exact congrArg (funMap (moveSymb n)) (funext fun i => congrArg x (Fin.eq_zero i))
  · rw [hE']
    refine Iff.trans ?_ (eventually_congr (.of_forall fun i =>
      (hF i).relMap_label l c fun j => e (x j) i))
    conv_lhs => rw [← hx x]
    exact relMap_quotient_mk' _ _ _

/-- **The rounded structures are the models of a universal theory.** A nonempty structure, in any
universe, is a model of the universal theory of the rounded structures if and only if it is rounded.
The theory is defined by the rounded structures in `Type`. -/
theorem model_universalTheory_iff {M : Type w} [lang.Structure M] [Nonempty M] :
    M ⊨ universalTheory (fun (N : Type) [lang.Structure N] => IsRounded N) ↔ IsRounded M := by
  refine ⟨fun hM => ?_, fun hM => ?_⟩
  · obtain ⟨_, U, _, _, _, hN, ⟨f⟩⟩ := exists_embedding_ultraproduct hM
    exact (isRounded_product U hN).of_embedding f
  · exact model_universalTheory_of_forall_elementaryEmbedding fun _ _ _ f =>
      hM.of_embedding f.toEmbedding

end P0091
