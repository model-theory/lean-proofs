module

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Order
public import Mathlib.Tactic.FunProp
public import TauCeti.ModelTheory.Definability.Basic

/-!
# A calculus of definable maps

Let `M` be an `L`-structure. In this file, *definable* means definable with parameters from `M`.
Proofs that a certain set is definable are often long, although the reason is always the same: the
condition that describes the set can be written down with quantifiers over elements of `M`, Boolean
operations, and sets that are already known to be definable. Here is a calculus in which such facts
are proved by the tactic `fun_prop`.

To this end, we consider types `X` for which it makes sense to say that a point of `X` depends
definably on a tuple `v` from `M` (`FirstOrder.Language.DefinableSpace`). A map
`(ι → M) → X` with this property is called a *plot*. Examples are

* `M` itself: the plots are the definable functions;
* `Prop`: the plots are the definable sets of tuples;
* products and powers, with the plots that are definable in each coordinate;
* `Set X`: the plots are the definable families of subsets of `X`.

A map `f : X → Y` is called definable (`FirstOrder.Language.DefinableMap`) if it sends plots to
plots. A map from a power of `M` to `Prop` is definable if and only if it defines a definable set
(`FirstOrder.Language.definableMap_iff_definable`), and a definable map from `X` to `Set Y` is the
same as a definable family of subsets of `Y` that is indexed by `X`
(`FirstOrder.Language.DefinableMap.set_iff`). Definable maps are closed under composition, Boolean
operations, and quantification over elements and finite tuples of `M`.

For example, let `E : M → Set M` be a definable family of subsets of an ordered structure, that is,
let `hE : L.DefinableMap M E`. Then `fun_prop` proves

    L.DefinableMap M fun t => {x | ∀ a b, a < x → x < b → ∃ y ∈ E t, a < y ∧ y < b}

This says that the closures of the sets `E t` form a definable family.
-/

@[expose] public section

open Set

namespace FirstOrder.Language

/-- A type `X` for which it makes sense to say that a point of `X` depends definably on a finite
tuple of elements of the structure `M`. The maps `(ι → M) → X` with this property are called
plots. -/
class DefinableSpace (L : Language) (M : Type*) [L.Structure M] (X : Type*) where
  /-- The maps `(ι → M) → X` that count as definable. -/
  IsPlot : ∀ {ι : Type} [Finite ι], ((ι → M) → X) → Prop
  /-- Definable functions can be substituted for the variables of a plot. -/
  isPlot_comp : ∀ {ι κ : Type} [Finite ι] [Finite κ] {p : (ι → M) → X} {g : (κ → M) → ι → M},
    IsPlot p → (univ : Set M).DefinableMap L g → IsPlot fun v => p (g v)

variable {L : Language} {M : Type*} [L.Structure M]

open DefinableSpace

/-! ### Examples of definable spaces -/

/-- The plots of `Prop` are the definable sets. -/
instance : DefinableSpace L M Prop where
  IsPlot p := (univ : Set M).Definable L {v | p v}
  isPlot_comp hp hg := hp.preimage_map hg

/-- The plots of `M` are the definable functions. -/
instance : DefinableSpace L M M where
  IsPlot p := (univ : Set M).DefinableFun L p
  isPlot_comp hp hg := hp.comp hg

variable {X Y Z : Type*} [DefinableSpace L M X] [DefinableSpace L M Y] [DefinableSpace L M Z]

/-- A map to a product is a plot if both of its coordinates are. -/
instance : DefinableSpace L M (X × Y) where
  IsPlot p := IsPlot (L := L) (M := M) (fun v => (p v).1) ∧
    IsPlot (L := L) (M := M) (fun v => (p v).2)
  isPlot_comp hp hg := ⟨isPlot_comp hp.1 hg, isPlot_comp hp.2 hg⟩

/-- A map to a power is a plot if all of its coordinates are. -/
instance {I : Type*} : DefinableSpace L M (I → X) where
  IsPlot p := ∀ i, IsPlot (L := L) (M := M) (fun v => p v i)
  isPlot_comp hp hg i := isPlot_comp (hp i) hg

/-- The plots of `Set X` are the definable families of subsets of `X`: if `v` and a point `q` of `X`
depend definably on a tuple `w`, then the condition `q ∈ p v` is a definable condition on `w`. -/
instance : DefinableSpace L M (Set X) where
  IsPlot {ι} _ p := ∀ (κ : Type) [Finite κ] (g : (κ → M) → ι → M) (q : (κ → M) → X),
    (univ : Set M).DefinableMap L g → IsPlot (L := L) (M := M) q →
      (univ : Set M).Definable L {w | q w ∈ p (g w)}
  isPlot_comp hp hg κ _ _ q hg' hq := hp κ _ q (fun i => (hg i).comp hg') hq

/-! ### Definable maps -/

variable (L M) in
/-- A map between definable spaces is definable if it sends plots to plots. -/
@[fun_prop]
def DefinableMap (f : X → Y) : Prop :=
  ∀ (ι : Type) [Finite ι] (p : (ι → M) → X),
    IsPlot (L := L) (M := M) p → IsPlot (L := L) (M := M) fun v => f (p v)

variable (L M) in
/-- A subset of a definable space is definable if membership in it is a definable condition. -/
def IsDefinableSet (S : Set X) : Prop := L.DefinableMap M fun x => x ∈ S

namespace DefinableMap

@[fun_prop]
theorem id : L.DefinableMap M (fun x : X => x) := fun _ _ _ hp => hp

@[fun_prop]
theorem comp {f : Y → Z} {g : X → Y} (hf : L.DefinableMap M f) (hg : L.DefinableMap M g) :
    L.DefinableMap M fun x => f (g x) := fun ι _ p hp => hf ι _ (hg ι p hp)

/-- Parameters from `M` are allowed. -/
@[fun_prop]
theorem const (a : M) : L.DefinableMap M (fun _ : X => a) :=
  fun ι _ _ _ => L.definableFun_const ι (mem_univ a)

@[fun_prop]
theorem fst : L.DefinableMap M (fun x : X × Y => x.1) := fun _ _ _ hp => hp.1

@[fun_prop]
theorem snd : L.DefinableMap M (fun x : X × Y => x.2) := fun _ _ _ hp => hp.2

@[fun_prop]
theorem prodMk {f : X → Y} {g : X → Z} (hf : L.DefinableMap M f) (hg : L.DefinableMap M g) :
    L.DefinableMap M fun x => (f x, g x) := fun ι _ p hp => ⟨hf ι p hp, hg ι p hp⟩

@[fun_prop]
theorem pi {I : Type*} {f : X → I → Y} (hf : ∀ i, L.DefinableMap M fun x => f x i) :
    L.DefinableMap M f := fun ι _ p hp i => hf i ι p hp

@[fun_prop]
theorem apply {I : Type*} (i : I) : L.DefinableMap M (fun f : I → X => f i) :=
  fun _ _ _ hp => hp i

/-- Tuples of parameters from `M` are allowed. -/
@[fun_prop]
theorem const_tuple {I : Type*} (a : I → M) : L.DefinableMap M (fun _ : X => a) :=
  pi fun i => const (a i)

@[fun_prop]
theorem vecCons {n : ℕ} {f : X → Y} {g : X → Fin n → Y} (hf : L.DefinableMap M f)
    (hg : L.DefinableMap M g) : L.DefinableMap M fun x => Matrix.vecCons (f x) (g x) :=
  pi (Fin.cases (by simpa) fun i => by simpa using (apply i).comp hg)

@[fun_prop]
theorem finSnoc {n : ℕ} {f : X → Fin n → Y} {g : X → Y} (hf : L.DefinableMap M f)
    (hg : L.DefinableMap M g) :
    L.DefinableMap M fun x => (Fin.snoc (f x) (g x) : Fin (n + 1) → Y) :=
  pi (Fin.lastCases (by simpa) fun i => by simpa using (apply i).comp hf)

@[fun_prop]
theorem finInit {n : ℕ} {f : X → Fin (n + 1) → Y} (hf : L.DefinableMap M f) :
    L.DefinableMap M fun x => (Fin.init (f x) : Fin n → Y) :=
  pi fun i => (apply i.castSucc).comp hf

/-! ### Definable conditions -/

@[fun_prop]
theorem const_prop (P : Prop) : L.DefinableMap M (fun _ : X => P) := fun ι _ _ _ => by
  by_cases hP : P
  · simp [IsPlot, hP]
  · simp [IsPlot, hP]

@[fun_prop]
theorem and {P Q : X → Prop} (hP : L.DefinableMap M P) (hQ : L.DefinableMap M Q) :
    L.DefinableMap M fun x => P x ∧ Q x := fun ι _ p hp => (hP ι p hp).inter (hQ ι p hp)

@[fun_prop]
theorem or {P Q : X → Prop} (hP : L.DefinableMap M P) (hQ : L.DefinableMap M Q) :
    L.DefinableMap M fun x => P x ∨ Q x := fun ι _ p hp => (hP ι p hp).union (hQ ι p hp)

@[fun_prop]
theorem not {P : X → Prop} (hP : L.DefinableMap M P) : L.DefinableMap M fun x => ¬ P x :=
  fun ι _ p hp => (hP ι p hp).compl

@[fun_prop]
theorem imp {P Q : X → Prop} (hP : L.DefinableMap M P) (hQ : L.DefinableMap M Q) :
    L.DefinableMap M fun x => P x → Q x := fun ι _ p hp => (hP ι p hp).ofPred_imp (hQ ι p hp)

@[fun_prop]
theorem iff {P Q : X → Prop} (hP : L.DefinableMap M P) (hQ : L.DefinableMap M Q) :
    L.DefinableMap M fun x => P x ↔ Q x := fun ι _ p hp => (hP ι p hp).ofPred_iff (hQ ι p hp)

@[fun_prop]
theorem eq {f g : X → M} (hf : L.DefinableMap M f) (hg : L.DefinableMap M g) :
    L.DefinableMap M fun x => f x = g x := fun ι _ p hp => (hf ι p hp).ofPred_eq (hg ι p hp)

@[fun_prop]
theorem forall_finite {I : Type*} [Finite I] {P : X → I → Prop}
    (hP : ∀ i, L.DefinableMap M fun x => P x i) : L.DefinableMap M fun x => ∀ i, P x i :=
  fun ι _ p hp => by
    have := definable_iInter_of_finite fun i => hP i ι p hp
    rwa [← ofPred_forall] at this

@[fun_prop]
theorem exists_finite {I : Type*} [Finite I] {P : X → I → Prop}
    (hP : ∀ i, L.DefinableMap M fun x => P x i) : L.DefinableMap M fun x => ∃ i, P x i :=
  fun ι _ p hp => by
    have := definable_iUnion_of_finite fun i => hP i ι p hp
    rwa [← ofPred_exists] at this

/-- Quantification over a finite tuple of elements of `M`. -/
@[fun_prop]
theorem exists_tuple {α : Type} [Finite α] {P : X → (α → M) → Prop}
    (hP : L.DefinableMap M fun x : X × (α → M) => P x.1 x.2) :
    L.DefinableMap M fun x => ∃ y, P x y := fun ι _ p hp => by
  have := (hP (ι ⊕ α) (fun w => (p (w ∘ Sum.inl), w ∘ Sum.inr))
    ⟨isPlot_comp hp fun _ => DefinableFun.proj L, fun _ => DefinableFun.proj L⟩).exists_of_finite
  simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr] at this
  exact this

/-- Quantification over a finite tuple of elements of `M`. -/
@[fun_prop]
theorem forall_tuple {α : Type} [Finite α] {P : X → (α → M) → Prop}
    (hP : L.DefinableMap M fun x : X × (α → M) => P x.1 x.2) :
    L.DefinableMap M fun x => ∀ y, P x y := by
  simpa using (exists_tuple (P := fun x y => ¬ P x y) hP.not).not

/-- Quantification over the elements of `M`. -/
@[fun_prop]
theorem exists_elem {P : X → M → Prop} (hP : L.DefinableMap M fun x : X × M => P x.1 x.2) :
    L.DefinableMap M fun x => ∃ y, P x y := fun ι _ p hp =>
  Definable.ofPred_exists (hP (ι ⊕ Unit) (fun w => (p (w ∘ Sum.inl), w (Sum.inr ())))
    ⟨isPlot_comp hp fun _ => DefinableFun.proj L, DefinableFun.proj L⟩)

/-- Quantification over the elements of `M`. -/
@[fun_prop]
theorem forall_elem {P : X → M → Prop} (hP : L.DefinableMap M fun x : X × M => P x.1 x.2) :
    L.DefinableMap M fun x => ∀ y, P x y := by
  simpa using (exists_elem (P := fun x y => ¬ P x y) hP.not).not

/-! ### Definable families of sets -/

/-- A definable map to `Set Y` is a definable family of subsets of `Y`. -/
theorem set_iff {E : X → Set Y} :
    L.DefinableMap M E ↔ L.DefinableMap M fun p : X × Y => p.2 ∈ E p.1 := by
  constructor
  · intro h ι _ p hp
    exact h ι _ hp.1 ι (fun v => v) _ (fun i => DefinableFun.proj L) hp.2
  · intro h ι _ p hp κ _ g q hg hq
    exact h κ (fun v => (p (g v), q v)) ⟨isPlot_comp hp hg, hq⟩

@[fun_prop]
theorem mem {E : X → Set Y} {f : X → Y} (hE : L.DefinableMap M E) (hf : L.DefinableMap M f) :
    L.DefinableMap M fun x => f x ∈ E x := (set_iff.1 hE).comp (id.prodMk hf)

@[fun_prop]
theorem ofPred {P : X → Y → Prop} (hP : L.DefinableMap M fun p : X × Y => P p.1 p.2) :
    L.DefinableMap M fun x => {y | P x y} := set_iff.2 hP

/-- A definable set, regarded as a constant family. If a set `S` occurs in the goal and
`hS : L.IsDefinableSet M S` is among the hypotheses, use `fun_prop (disch := assumption)`. -/
@[fun_prop]
theorem const_set {S : Set Y} (hS : L.IsDefinableSet M S) :
    L.DefinableMap M fun _ : X => S := set_iff.2 (DefinableMap.comp hS snd)

@[fun_prop]
theorem iUnion {E : X → M → Set Y} (hE : L.DefinableMap M fun p : X × M => E p.1 p.2) :
    L.DefinableMap M fun x => ⋃ t, E x t := by
  have : (fun x => ⋃ t, E x t) = fun x => {y | ∃ t, y ∈ E x t} := by
    ext x y
    simp
  rw [this]
  fun_prop

/-- Let `P x` be a definable condition and `E x` a definable family of sets. The sets that are equal
to `E x` if `P x` holds, and empty otherwise, form a definable family. With this lemma, `fun_prop`
can deal with unions of the form `⋃ d ∈ J, R d`. -/
@[fun_prop]
theorem iUnion_prop {P : X → Prop} {E : X → Set Y} (hP : L.DefinableMap M P)
    (hE : L.DefinableMap M E) : L.DefinableMap M fun x => ⋃ _ : P x, E x := by
  have : (fun x => ⋃ _ : P x, E x) = fun x => {y | P x ∧ y ∈ E x} := by
    ext x y
    simp
  rw [this]
  fun_prop

/-- A map to `M` is definable if its graph is definable. -/
theorem of_graph {f : X → M} (hf : L.DefinableMap M fun p : X × M => f p.1 = p.2) :
    L.DefinableMap M f := fun ι _ p hp =>
  hf (Option ι) (fun w => (p (w ∘ some), w none))
    ⟨isPlot_comp hp fun _ => DefinableFun.proj L, DefinableFun.proj L⟩

/-! ### Definable orders -/

variable [L.IsOrdered]

@[fun_prop]
theorem le [Preorder M] [L.OrderedStructure M] {f g : X → M} (hf : L.DefinableMap M f)
    (hg : L.DefinableMap M g) : L.DefinableMap M fun x => f x ≤ g x := by
  have h : L.DefinableMap M fun x : Bool → M => x false ≤ x true := fun ι _ p hp => by
    refine Definable.preimage_map (S := {x : Bool → M | x false ≤ x true}) hp ?_
    refine (empty_definable_iff.2 ⟨Term.le (α := Bool) (n := 0) (.var (.inl false))
      (.var (.inl true)), ?_⟩).mono (empty_subset _)
    ext x
    simp [Formula.Realize]
  exact h.comp (g := fun x b => bif b then g x else f x) (pi (Bool.rec hf hg))

@[fun_prop]
theorem lt [LinearOrder M] [L.OrderedStructure M] {f g : X → M} (hf : L.DefinableMap M f)
    (hg : L.DefinableMap M g) : L.DefinableMap M fun x => f x < g x := by
  simpa using (hg.le hf).not

end DefinableMap

/-! ### Comparison with the usual definition -/

/-- A condition on tuples is definable if and only if it defines a definable set. -/
theorem definableMap_iff_definable {α : Type} [Finite α] {P : (α → M) → Prop} :
    L.DefinableMap M P ↔ (univ : Set M).Definable L {v | P v} :=
  ⟨fun h => h α (fun v => v) fun _ => DefinableFun.proj L, fun h _ _ _ hp => h.preimage_map hp⟩

/-- A condition on elements of `M` is definable if and only if it defines a definable set. -/
theorem definableMap_iff_definable₁ {P : M → Prop} :
    L.DefinableMap M P ↔ (univ : Set M).Definable₁ L {x | P x} :=
  ⟨fun h => definableMap_iff_definable.1 (h.comp (DefinableMap.apply (0 : Fin 1))),
    fun h => (definableMap_iff_definable.2 h).comp (g := fun x _ => x) (by fun_prop)⟩

theorem isDefinableSet_iff_definable {α : Type} [Finite α] {S : Set (α → M)} :
    L.IsDefinableSet M S ↔ (univ : Set M).Definable L S := definableMap_iff_definable

theorem isDefinableSet_iff_definable₁ {S : Set M} :
    L.IsDefinableSet M S ↔ (univ : Set M).Definable₁ L S := definableMap_iff_definable₁

end FirstOrder.Language
