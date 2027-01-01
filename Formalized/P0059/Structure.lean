module

public import Formalized.Common.ModelCompanion
public import Formalized.Common.Rounded.Line
public import Formalized.Common.Rounded.Structure
public import Formalized.P0059.Family

/-!
# The structures that belong to families of frames

Let `R` be a rounding (see `Formalized.Common.Rounded.Basic`). In a family of frames every element
`p` of a set `M` has its own frame on `M`, the chart of `p` (`Formalized.P0059.Family`). This file
turns such a family into a structure for a first-order language.

* `P0059.lang`: the language. It has a unary function symbol for every index `n`, and for every
  colour `g` of every precision `k` a ternary relation symbol. It says that `x` and `y` are in one
  component of the chart of `p` and have the colour `g` there. The language contains neither the
  components nor the positions.
* `P0059.Family.Fits`, `P0059.Family.toStructure`: the structure that belongs to a family.
* `P0059.Family.Embeds.toEmbedding`, `P0059.Family.embeds_of_embedding`: the embeddings of families
  are the embeddings of the structures that belong to them.
* `P0059.IsFamily`, `P0059.isUniversalClass_isFamily`: the structures that belong to families of
  frames are a universal class.
* `P0059.baseTheory`, `P0059.model_baseTheory_iff`: the universal theory of these structures. Its
  nonempty models are again the structures that belong to families.
* `P0059.theory`: the model completion of this class, for positions on the line. It is the example
  in the answer to P0059.
-/

@[expose] public noncomputable section

universe w

namespace P0059

open FirstOrder Language Structure Filter Rounded

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G} {A M M' : Type*}

/-! ### The language -/

/-- The relation symbols: a ternary symbol for every colour of every precision `k`. -/
inductive ColourRel (G : ℕ → Type) : ℕ → Type
  | colour (k : ℕ) (g : G k) : ColourRel G 3

/-- The language: a unary function symbol for every index, and a ternary relation symbol for every
colour of every precision. -/
def lang (_ : Rounding P G) : Language.{0, 0} := ⟨MoveFunc, ColourRel G⟩

/-- The function symbol of index `n`. -/
abbrev moveSymb (R : Rounding P G) (n : ℕ) : (lang R).Functions 1 := MoveFunc.move n

/-- The relation symbol for the colour `g` of precision `k`. Its first argument is the element whose
chart is used. -/
abbrev colourSymb (R : Rounding P G) (k : ℕ) (g : G k) : (lang R).Relations 3 :=
  ColourRel.colour k g

/-- If there are only countably many colours, then the language is countable. -/
instance (R : Rounding P G) [∀ k, Countable (G k)] : Countable (lang R).Symbols := by
  have h₁ : Countable (Σ l, MoveFunc l) :=
    Function.Surjective.countable (f := fun n : ℕ => (⟨1, .move n⟩ : Σ l, MoveFunc l))
      (by rintro ⟨_, ⟨n⟩⟩; exact ⟨n, rfl⟩)
  have h₂ : Countable (Σ l, ColourRel G l) :=
    Function.Surjective.countable
      (f := fun c : Σ k, G k => (⟨3, .colour c.1 c.2⟩ : Σ l, ColourRel G l))
      (by rintro ⟨_, ⟨k, g⟩⟩; exact ⟨⟨k, g⟩, rfl⟩)
  exact inferInstanceAs (Countable ((Σ l, MoveFunc l) ⊕ Σ l, ColourRel G l))

/-- The language has no constant symbols. -/
instance (R : Rounding P G) : IsEmpty (lang R).Constants :=
  ⟨fun c => nomatch (c : MoveFunc 0)⟩

/-- The language has no relation symbols of arity `0`. -/
instance (R : Rounding P G) : IsEmpty ((lang R).Relations 0) :=
  ⟨fun c => nomatch (c : ColourRel G 0)⟩

namespace Family

/-- The structure on `M` is the one that belongs to the family `F`. -/
structure Fits [(lang R).Structure M] (F : Family R M) : Prop where
  funMap_move : ∀ n (x : Fin 1 → M), funMap (moveSymb R n) x = F.mv n (x 0)
  relMap_colour : ∀ k g (x : Fin 3 → M), RelMap (colourSymb R k g) x ↔
    (F.chart (x 0)).comp (x 1) (x 2) ∧ (F.chart (x 0)).col k (x 1) (x 2) = g

/-- The structure that belongs to a family of frames. -/
@[instance_reducible]
def toStructure (F : Family R M) : (lang R).Structure M where
  funMap := fun f => match f with
    | .move n => fun x => F.mv n (x 0)
  RelMap := fun r => match r with
    | .colour k g => fun x =>
      (F.chart (x 0)).comp (x 1) (x 2) ∧ (F.chart (x 0)).col k (x 1) (x 2) = g

theorem fits_toStructure (F : Family R M) : letI := F.toStructure; F.Fits :=
  letI := F.toStructure
  ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩

section Fits

variable [(lang R).Structure M] [(lang R).Structure M'] {F : Family R M} {F' : Family R M'}

theorem Fits.realize_move (hF : F.Fits) {α : Type*} (n : ℕ) (t : (lang R).Term α) (v : α → M) :
    ((moveSymb R n).apply₁ t).realize v = F.mv n (t.realize v) :=
  Term.realize_functions_apply₁.trans (hF.funMap_move n _)

/-- The formula which says that `t₁` and `t₂` have the colour `g` of precision `k` with respect to
the chart of `t₀`. -/
def colourFormula {α : Type*} (k : ℕ) (g : G k) (t₀ t₁ t₂ : (lang R).Term α) :
    (lang R).Formula α :=
  (colourSymb R k g).formula ![t₀, t₁, t₂]

theorem isAtomic_colourFormula {α : Type*} (k : ℕ) (g : G k) (t₀ t₁ t₂ : (lang R).Term α) :
    (colourFormula k g t₀ t₁ t₂).IsAtomic :=
  .rel _ _

theorem Fits.realize_colour (hF : F.Fits) {α : Type*} {k : ℕ} {g : G k}
    (t₀ t₁ t₂ : (lang R).Term α) (v : α → M) : (colourFormula k g t₀ t₁ t₂).Realize v ↔
      (F.chart (t₀.realize v)).comp (t₁.realize v) (t₂.realize v) ∧
        (F.chart (t₀.realize v)).col k (t₁.realize v) (t₂.realize v) = g :=
  Formula.realize_rel.trans (hF.relMap_colour k g _)

/-- An embedding of families is an embedding of the structures that belong to them. -/
def Embeds.toEmbedding {i : M → M'} (h : F.Embeds F' i) (hF : F.Fits) (hF' : F'.Fits) :
    M ↪[lang R] M' where
  toFun := i
  inj' := h.injective
  map_fun' := fun f => match f with
    | .move n => fun x => (congrArg i (hF.funMap_move n x)).trans
        ((h.mv n _).trans (hF'.funMap_move n (i ∘ x)).symm)
  map_rel' := fun r => match r with
    | .colour k g => fun x => (hF'.relMap_colour k g (i ∘ x)).trans <| .trans
        ⟨fun ⟨h₁, h₂⟩ => have h₃ := ((h.chart _).comp _ _).1 h₁
            ⟨h₃, ((h.chart _).col k _ _ h₃).symm.trans h₂⟩,
          fun ⟨h₁, h₂⟩ => ⟨((h.chart _).comp _ _).2 h₁, ((h.chart _).col k _ _ h₁).trans h₂⟩⟩
        (hF.relMap_colour k g x).symm

@[simp]
theorem Embeds.coe_toEmbedding {i : M → M'} (h : F.Embeds F' i) (hF : F.Fits) (hF' : F'.Fits) :
    ⇑(h.toEmbedding hF hF') = i := rfl

/-- An embedding of the structures that belong to two families is an embedding of the families. -/
theorem embeds_of_embedding (hF : F.Fits) (hF' : F'.Fits) (f : M ↪[lang R] M') :
    F.Embeds F' f := by
  refine .of_chart fun p => ?_
  have key : ∀ k g x y, (F'.chart (f p)).comp (f x) (f y) ∧ (F'.chart (f p)).col k (f x) (f y) = g ↔
      (F.chart p).comp x y ∧ (F.chart p).col k x y = g := fun k g x y =>
    (hF'.relMap_colour k g (f ∘ ![p, x, y])).symm.trans
      ((f.map_rel (colourSymb R k g) ![p, x, y]).trans (hF.relMap_colour k g ![p, x, y]))
  refine ⟨f.injective, fun n x => ?_, fun x y => ⟨fun h => ((key 0 _ x y).1 ⟨h, rfl⟩).1,
    fun h => ((key 0 _ x y).2 ⟨h, rfl⟩).1⟩, fun k x y h => ((key k _ x y).2 ⟨h, rfl⟩).2⟩
  rw [F.chart_mv, F'.chart_mv]
  exact (congrArg f (hF.funMap_move n fun _ => x)).symm.trans
    ((f.map_fun (moveSymb R n) fun _ => x).trans (hF'.funMap_move n _))

/-- An automorphism of the structure is an embedding of the family. -/
theorem Fits.embeds_equiv (hF : F.Fits) (σ : M ≃[lang R] M) : F.Embeds F σ :=
  embeds_of_embedding hF hF σ.toEmbedding

end Fits

end Family

/-! ### The class of the structures that belong to families -/

/-- The structure on `M` belongs to a family of frames. -/
def IsFamily (R : Rounding P G) (M : Type*) [(lang R).Structure M] : Prop :=
  ∃ F : Family R M, F.Fits

theorem Family.isFamily_toStructure (F : Family R M) :
    letI := F.toStructure
    IsFamily R M :=
  letI := F.toStructure
  ⟨F, F.fits_toStructure⟩

/-- There is such a structure on every set. -/
theorem exists_isFamily (R : Rounding P G) (M : Type*) :
    ∃ _ : (lang R).Structure M, IsFamily R M :=
  ⟨_, (Family.trivial R M).isFamily_toStructure⟩

/-- A structure that embeds into a structure of a family belongs to a family, too. -/
theorem IsFamily.of_embedding [(lang R).Structure A] [(lang R).Structure M]
    (f : A ↪[lang R] M) (h : IsFamily R M) : IsFamily R A := by
  obtain ⟨F, hF⟩ := h
  refine ⟨F.comap f f.injective (fun n a => funMap (moveSymb R n) fun _ => a) fun n _ =>
    (f.map_fun (moveSymb R n) _).trans (hF.funMap_move n _), fun n x => ?_, fun k g x => ?_⟩
  · exact congrArg (funMap (moveSymb R n)) (funext fun i => congrArg x (Fin.eq_zero i))
  · exact (f.map_rel (colourSymb R k g) x).symm.trans (hF.relMap_colour k g (f ∘ x))

/-- An ultraproduct of structures that belong to families belongs to a family. The chart of an
element is the ultraproduct of the charts of its coordinates. -/
theorem isFamily_product [ProperSpace P] (R : Rounding P G) {ι : Type*} (U : Ultrafilter ι)
    {M : ι → Type*} [∀ i, (lang R).Structure (M i)] (h : ∀ i, IsFamily R (M i)) :
    IsFamily R ((U : Filter ι).Product M) := by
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
  choose E hE hE' using fun p => R.exists_frame_ultraproduct U (fun i => (F i).chart (e p i)) e
    (fun q q' h => by rw [← he q, ← he q']; exact Quotient.sound h)
    (fun n q => funMap (moveSymb R n) fun _ => q) fun n q => by
      refine (he' _ (fun i => funMap (moveSymb R n) fun _ => e q i) ?_).mono fun i hi =>
        hi.trans (((hF i).funMap_move n _).trans (by rw [(F i).chart_mv]))
      rw [← Ultraproduct.funMap_cast, hx]
      rfl
  refine ⟨⟨_, E, hE⟩, fun n x => ?_, fun k g x => ?_⟩
  · exact congrArg (funMap (moveSymb R n)) (funext fun i => congrArg x (Fin.eq_zero i))
  · rw [hE']
    refine Iff.trans ?_ (eventually_congr (.of_forall fun i =>
      (hF i).relMap_colour k g fun j => e (x j) i))
    conv_lhs => rw [← hx x]
    exact relMap_quotient_mk' _ _ _

/-- **The structures that belong to families of frames are a universal class.** -/
theorem isUniversalClass_isFamily [ProperSpace P] (R : Rounding P G) :
    IsUniversalClass fun (M : Type w) [(lang R).Structure M] => IsFamily R M :=
  isUniversalClass_of_ultraproduct (fun _ _ _ _ _ f h => h.of_embedding f)
    fun _ U _ _ _ h => isFamily_product R U h

/-! ### The theories -/

/-- The universal theory of the families: the set of all universal sentences that are true in all
nonempty structures that belong to a family of frames. -/
def baseTheory (R : Rounding P G) : (lang R).Theory :=
  universalTheory fun (M : Type) [(lang R).Structure M] => IsFamily R M

instance (R : Rounding P G) : (baseTheory R).IsUniversal := universalTheory.isUniversal _

/-- The nonempty models of `baseTheory R`, in any universe, are the nonempty structures that belong
to a family of frames. -/
theorem model_baseTheory_iff [ProperSpace P] (R : Rounding P G) {M : Type w} [(lang R).Structure M]
    [Nonempty M] : M ⊨ baseTheory R ↔ IsFamily R M := by
  refine ⟨fun hM => ?_, fun hM => ?_⟩
  · obtain ⟨_, U, _, _, _, hN, ⟨f⟩⟩ := exists_embedding_ultraproduct hM
    exact (isFamily_product R U hN).of_embedding f
  · exact model_universalTheory_of_forall_elementaryEmbedding fun _ _ _ f =>
      hM.of_embedding f.toEmbedding

/-- **The theory.** It is the model completion of the class of all structures that belong to a
family of frames with positions on the line. -/
def theory : (lang line).Theory := (baseTheory line).ecAxioms

end P0059
