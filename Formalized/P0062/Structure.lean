module

public import Formalized.Common.PartialEmbedding

/-!
# Graphs with an orientation for every point

Let `up : M → M` be a function. It gives a graph on the set `M`: its edges are the pairs
`{v, up v}` with `up v ≠ v`. We consider such a graph together with an orientation for every element
`p` of `M`, such that in each orientation at most two edges leave a vertex. The ends of the edges
that leave `v` in the orientation of `p` are `out false p v` and `out true p v`. If there are fewer
than two such edges, then the other values do not matter. It is allowed that an edge leaves both of
its ends.

* `P0062.Orientations`: a graph with an orientation for every point.
* `P0062.lang`: the language, with a symbol for `up` and two symbols for `out`.
* `P0062.Orientations.Fits`, `P0062.Orientations.toStructure`: the structure for this language that
  belongs to a graph with orientations.
* `P0062.Orientations.PartialOn`: partial embeddings on a set.
* `P0062.IsOriented`, `P0062.isUniversalClass_isOriented`: the structures that belong to graphs with
  orientations are a universal class.
-/

@[expose] public noncomputable section

open FirstOrder Language Structure Set

namespace P0062

/-- **A graph with an orientation for every point.** The edges of the graph on `M` are the pairs
`{v, up v}` with `up v ≠ v`. In the orientation that belongs to the element `p` of `M`, the edges
that leave a vertex `v` lead to `out false p v` and to `out true p v`. So there are at most two of
them. Every edge has to leave at least one of its ends. -/
structure Orientations (M : Type*) where
  /-- Every vertex `v` with `up v ≠ v` has an edge to the vertex `up v`. -/
  up : M → M
  /-- The ends of the edges that leave a vertex in the orientation of an element. -/
  out : Bool → M → M → M
  /-- In the orientation of `p`, every edge `{v, up v}` leaves `v` or `up v`. -/
  oriented : ∀ p v, up v = v ∨ (∃ i, out i p v = up v) ∨ ∃ i, out i p (up v) = v

/-! ### The language -/

/-- The function symbols: a unary symbol for `up` and two binary symbols for `out`. -/
inductive Func : ℕ → Type
  | up : Func 1
  | out (i : Bool) : Func 2

/-- The language with a unary function symbol `up` and two binary function symbols `out`. -/
def lang : Language.{0, 0} := ⟨Func, fun _ => Empty⟩

/-- The symbol for `up`. -/
abbrev upSymb : lang.Functions 1 := Func.up

/-- The symbols for `out`. -/
abbrev outSymb (i : Bool) : lang.Functions 2 := Func.out i

instance : Finite (Σ n, lang.Functions n) :=
  Finite.of_surjective (fun i : Option Bool => i.elim ⟨1, upSymb⟩ fun i => ⟨2, outSymb i⟩) <| by
    rintro ⟨_, _ | i⟩
    exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]

instance (n : ℕ) : IsEmpty (lang.Relations n) := inferInstanceAs (IsEmpty Empty)

instance : Finite (Σ n, lang.Relations n) := inferInstance

instance : IsEmpty lang.Constants := ⟨fun c => nomatch (c : Func 0)⟩

namespace Orientations

variable {M N P : Type*} {E : Orientations N} {F : Orientations M} {G : Orientations P}

/-- The structure on `M` is the one that belongs to the graph with orientations `F`. -/
structure Fits [lang.Structure M] (F : Orientations M) : Prop where
  funMap_up : ∀ x : Fin 1 → M, funMap upSymb x = F.up (x 0)
  funMap_out : ∀ i (x : Fin 2 → M), funMap (outSymb i) x = F.out i (x 0) (x 1)

/-- The structure that belongs to a graph with orientations. -/
@[instance_reducible]
def toStructure (F : Orientations M) : lang.Structure M where
  funMap := fun f => match f with
    | .up => fun x => F.up (x 0)
    | .out i => fun x => F.out i (x 0) (x 1)
  RelMap := fun r => r.elim

theorem fits_toStructure (F : Orientations M) : letI := F.toStructure; F.Fits :=
  letI := F.toStructure
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Fits.toStructure_eq [s : lang.Structure M] (hF : F.Fits) : F.toStructure = s := by
  refine Structure.ext ?_ (funext fun n => funext fun r => isEmptyElim r)
  funext n f x
  match n, f, x with
  | _, .up, x => exact (hF.funMap_up x).symm
  | _, .out i, x => exact (hF.funMap_out i x).symm

/-! ### Partial embeddings -/

variable (E F) in
/-- The map `h` is a partial embedding on the set `S`: it is injective on `S`, and it respects `up`
and `out` if the arguments and the value belong to `S`. -/
structure PartialOn (h : N → M) (S : Set N) : Prop where
  injOn : InjOn h S
  up : ∀ v ∈ S, E.up v ∈ S → h (E.up v) = F.up (h v)
  out : ∀ i, ∀ p ∈ S, ∀ v ∈ S, E.out i p v ∈ S → h (E.out i p v) = F.out i (h p) (h v)

theorem Fits.isPartialEmbeddingOn_iff [lang.Structure N] [lang.Structure M] (hE : E.Fits)
    (hF : F.Fits) {h : N → M} {S : Set N} :
    lang.IsPartialEmbeddingOn h S ↔ E.PartialOn F h S := by
  refine ⟨fun H => ⟨H.injOn, fun v hv hv' => ?_, fun i p hp v hv hv' => ?_⟩,
    fun H => ⟨H.injOn, fun {n} f x hx hf => ?_, fun {n} r => isEmptyElim r⟩⟩
  · have := H.map_fun upSymb ![v] (by simpa using hv)
    simpa [hE.funMap_up, hF.funMap_up, hv'] using this
  · have := H.map_fun (outSymb i) ![p, v] (by simp [Fin.forall_fin_two, hp, hv])
    simpa [hE.funMap_out, hF.funMap_out, hv'] using this
  · match n, f, x with
    | _, .up, x =>
      rw [hE.funMap_up] at hf ⊢
      exact (H.up _ (hx 0) hf).trans (hF.funMap_up (h ∘ x)).symm
    | _, .out i, x =>
      rw [hE.funMap_out] at hf ⊢
      exact (H.out i _ (hx 0) _ (hx 1) hf).trans (hF.funMap_out i (h ∘ x)).symm

theorem PartialOn.comp {f : N → M} {g : M → P} (hg : F.PartialOn G g univ)
    (hf : E.PartialOn F f univ) : E.PartialOn G (g ∘ f) univ where
  injOn := (injOn_univ.1 hg.injOn).comp (injOn_univ.1 hf.injOn) |>.injOn
  up v hv hv' := (congrArg g (hf.up v hv hv')).trans (hg.up _ trivial trivial)
  out i p hp v hv h := (congrArg g (hf.out i p hp v hv h)).trans
    (hg.out i _ trivial _ trivial trivial)

/-- A partial embedding on the whole set is an embedding of structures. -/
def PartialOn.toEmbedding [lang.Structure N] [lang.Structure M] {f : N → M}
    (h : E.PartialOn F f univ) (hE : E.Fits) (hF : F.Fits) : N ↪[lang] M where
  toFun := f
  inj' := injOn_univ.1 h.injOn
  map_fun' f x := ((hE.isPartialEmbeddingOn_iff hF).2 h).map_fun f x (fun _ => mem_univ _)
    (mem_univ _)
  map_rel' r := isEmptyElim r

@[simp]
theorem PartialOn.coe_toEmbedding [lang.Structure N] [lang.Structure M] {f : N → M}
    (h : E.PartialOn F f univ) (hE : E.Fits) (hF : F.Fits) : ⇑(h.toEmbedding hE hF) = f := rfl

theorem Fits.partialOn_embedding [lang.Structure N] [lang.Structure M] (hE : E.Fits)
    (hF : F.Fits) (f : N ↪[lang] M) : E.PartialOn F f univ :=
  (hE.isPartialEmbeddingOn_iff hF).1
    ⟨f.injective.injOn, fun F x _ _ => f.map_fun F x, fun r => isEmptyElim r⟩

end Orientations

/-! ### The class of the structures that belong to graphs with orientations -/

/-- The structure on `M` belongs to a graph with orientations. -/
def IsOriented (M : Type*) [lang.Structure M] : Prop := ∃ F : Orientations M, F.Fits

theorem Orientations.isOriented_toStructure {M : Type*} (F : Orientations M) :
    letI := F.toStructure
    IsOriented M :=
  letI := F.toStructure
  ⟨F, F.fits_toStructure⟩

theorem isOriented_iff {M : Type*} [lang.Structure M] : IsOriented M ↔ ∀ p v : M,
    funMap upSymb ![v] = v ∨ (∃ i, funMap (outSymb i) ![p, v] = funMap upSymb ![v]) ∨
      ∃ i, funMap (outSymb i) ![p, funMap upSymb ![v] ] = v := by
  refine ⟨?_, fun h => ⟨⟨fun v => funMap upSymb ![v], fun i p v => funMap (outSymb i) ![p, v], h⟩,
    fun x => ?_, fun i x => ?_⟩⟩
  · rintro ⟨F, hF⟩ p v
    simpa [hF.funMap_up, hF.funMap_out] using F.oriented p v
  · exact congrArg _ (funext fun i => by simp [Fin.fin_one_eq_zero i])
  · exact congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- **The structures that belong to graphs with orientations are a universal class.** -/
theorem isUniversalClass_isOriented :
    IsUniversalClass fun (M : Type) [lang.Structure M] => IsOriented M := by
  -- the axiom, for `p` and `v` in this order
  let p : lang.Term (Fin 2) := .var 0
  let v : lang.Term (Fin 2) := .var 1
  let φ : lang.Formula (Fin 2) := (upSymb.apply₁ v).equal v ⊔
    ((Formula.iSup fun i => ((outSymb i).apply₂ p v).equal (upSymb.apply₁ v)) ⊔
      Formula.iSup fun i => ((outSymb i).apply₂ p (upSymb.apply₁ v)).equal v)
  have hφ : φ.IsQF := (BoundedFormula.IsAtomic.equal _ _).isQF.sup <|
    (BoundedFormula.IsQF.iSup fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF).sup <|
      BoundedFormula.IsQF.iSup fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF
  refine isUniversalClass_iff_exists.2 ⟨{φ.allClosure}, ⟨fun _ h => h ▸ hφ.isUniversal_allClosure⟩,
    fun M _ _ => ?_⟩
  rw [Theory.model_singleton_iff, Formula.realize_allClosure, isOriented_iff]
  simp [φ, p, v, Formula.realize_sup, Formula.realize_iSup, Formula.realize_equal,
    Fin.forall_fin_succ_pi]

end P0062
