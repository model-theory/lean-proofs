module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Order
public import Mathlib.Tactic.FunProp
public import PaperLib.ModelTheory.Stability.DefinableClosure
import TauCeti.ModelTheory.Definability.Basic

/-!
# A calculus of maps that are definable over a given set of parameters

Let `M` be an `L`-structure and `A` a subset of `M`. This file is a version of the calculus in
`Formalized.Common.DefinableMap` in which the set of parameters is part of the statements. It proves
that sets and maps are definable *over `A`*, that is, with parameters from `A`, and the proofs are
found by the tactic `fun_prop`.

We consider types `X` for which it makes sense to say that a point of `X` depends on a finite tuple
`v` from `M` in a way that is definable over `A`, for every set `A` of parameters
(`FirstOrder.Language.PlotSpace`). A map `(ι → M) → X` with this property is called a *plot* over
`A`. Examples are

* `M` itself: the plots are the functions that are definable over `A`;
* `Prop`: the plots are the sets of tuples that are definable over `A`;
* products and powers, with the plots that are definable in each coordinate;
* `Set X`: the plots are the definable families of subsets of `X`.

A map `f : X → Y` is called definable over `A` (`FirstOrder.Language.DefinableOver`) if it sends
plots over `B` to plots over `B`, for every set `B` that contains `A`. A subset `S` of `X` is
definable over `A` (`FirstOrder.Language.IsDefinableSetOver`) if the condition `x ∈ S` is. For
subsets of powers of `M` and for functions between them, these are the usual notions
(`FirstOrder.Language.isDefinableSetOver_iff_definable`,
`FirstOrder.Language.definableOver_iff_definableMap`).

The maps that are definable over `A` are closed under composition, Boolean operations, and
quantification over elements and finite tuples of `M`. If `M` is an ordered structure, then `≤` and
`<` are definable, and if `M` is an expansion of a field (`FirstOrder.Language.DefinableField`),
then the field operations, finite sums, and matrix products are definable as well. All these facts
are rules for `fun_prop`.

## How to use it

Suppose that `K` is an ordered field with additional structure, that the function
`F : (Fin d → K) × (Fin d → K) → Fin d → K` is definable over `D`, and that the coordinates of the
point `p` belong to the definable closure of `D`. The hypotheses are
`hF : L.DefinableOver D F` and `hp : ∀ i, p i ∈ L.dcl K D`. Then

    fun_prop (disch := assumption)

proves

    L.DefinableOver D fun w : Fin d → K => ∃ η : K, 0 < η ∧ ∀ ε : K, 0 < ε → ε < η →
      ∃ τ : Fin d → K, F (p + ε • w, τ) = p

* All hypotheses must have the same set of parameters as the goal. A map that is definable over a
  smaller set is brought into this form by `DefinableOver.mono`.
* A parameter `a : M` is allowed if there is a hypothesis `a ∈ L.dcl M A`. For a tuple `a` the
  hypothesis is `∀ i, a i ∈ L.dcl M A`. More generally, the set `A` may be replaced by every set `B`
  such that all elements of `A` are definable over `B` (`DefinableOver.mono_dcl`).
* A fixed set `S` is allowed if there is a hypothesis `L.IsDefinableSetOver A S`. This condition
  itself is not a goal for `fun_prop`; unfold it first.
* To vary the parameters in the definition of a set, write the set as a member of a family that is
  definable without parameters (`IsDefinableSetOver.exists_family`).
-/

@[expose] public section

open Set

universe u v w

namespace FirstOrder.Language

/-- A type `X` for which it makes sense to say that a point of `X` depends on a finite tuple of
elements of `M` in a way that is definable over `A`, for every set `A` of parameters. The maps
`(ι → M) → X` with this property are called plots over `A`. -/
class PlotSpace (L : Language) (M : Type*) [L.Structure M] (X : Type*) where
  /-- The maps `(ι → M) → X` that count as definable over `A`. -/
  IsPlot : Set M → ∀ {ι : Type} [Finite ι], ((ι → M) → X) → Prop
  /-- Parameters may be replaced by parameters from which they are definable. -/
  mono_dcl : ∀ {A B : Set M} {ι : Type} [Finite ι] {p : (ι → M) → X},
    A ⊆ L.dcl M B → IsPlot A p → IsPlot B p
  /-- Functions that are definable over `A` can be substituted for the variables of a plot. -/
  isPlot_comp : ∀ {A : Set M} {ι κ : Type} [Finite ι] [Finite κ] {p : (ι → M) → X}
    {g : (κ → M) → ι → M}, IsPlot A p → A.DefinableMap L g → IsPlot A fun v => p (g v)

variable {L : Language} {M : Type*} [L.Structure M]

open PlotSpace

/-- A plot over `A` is a plot over every larger set. -/
theorem PlotSpace.mono {X : Type*} [PlotSpace L M X] {A B : Set M} {ι : Type} [Finite ι]
    {p : (ι → M) → X} (h : A ⊆ B) (hp : IsPlot (L := L) A p) : IsPlot (L := L) B p :=
  mono_dcl (h.trans ((L.dcl M).le_closure B)) hp

/-- A set that is definable over `A` is definable over every set `B` such that all elements of `A`
are definable over `B`. -/
theorem _root_.Set.Definable.of_subset_dcl {A B : Set M} {α : Type*} {S : Set (α → M)}
    (hS : A.Definable L S) (h : A ⊆ L.dcl M B) : B.Definable L S := by
  obtain ⟨A₀, hA₀, hS₀⟩ := definable_iff_finitely_definable.1 hS
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 hS₀
  -- quantify over the tuple of the parameters, which is the only tuple in a set definable over `B`
  have h₁ : B.Definable L {w : α ⊕ (A₀ : Set M) → M | ∀ b, w (.inr b) ∈ ({b.1} : Set M)} := by
    have h₂ : ∀ b : (A₀ : Set M),
        B.Definable L {w : α ⊕ (A₀ : Set M) → M | w (.inr b) ∈ ({b.1} : Set M)} := fun b => by
      have h₃ : B.Definable₁ L ({b.1} : Set M) := h (hA₀ b.2)
      simpa [Set.Definable₁] using
        h₃.preimage_comp fun _ : Fin 1 => (Sum.inr b : α ⊕ (A₀ : Set M))
    refine (congrArg (B.Definable L) ?_).mp (definable_iInter_of_finite h₂)
    ext w; simp
  have h₄ : B.Definable L {w : α ⊕ (A₀ : Set M) → M |
      φ.Realize (Sum.elim (w ∘ Sum.inr) (w ∘ Sum.inl))} := by
    refine (empty_definable_iff.2 ⟨φ.relabel Sum.swap, Set.ext fun w => ?_⟩).mono (empty_subset B)
    simp only [mem_ofPred_eq, Formula.realize_relabel]
    exact iff_of_eq (congrArg φ.Realize (funext fun x => by cases x <;> rfl))
  refine (congrArg (B.Definable L) ?_).mp (h₁.inter h₄).exists_of_finite
  ext v
  simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_inr, mem_singleton_iff, Sum.elim_comp_inr,
    Sum.elim_comp_inl]
  constructor
  · rintro ⟨u, hu, h⟩
    rwa [show u = Subtype.val from funext hu] at h
  · exact fun h => ⟨Subtype.val, fun _ => rfl, h⟩

/-- A function that is definable over `A` is definable over every larger set. -/
theorem _root_.Set.DefinableFun.mono' {A B : Set M} {α : Type*} {f : (α → M) → M}
    (hf : A.DefinableFun L f) (h : A ⊆ B) : B.DefinableFun L f := Set.Definable.mono hf h

/-! ### Examples of spaces with plots -/

/-- The plots of `Prop` over `A` are the sets that are definable over `A`. -/
instance : PlotSpace L M Prop where
  IsPlot A _ _ p := A.Definable L {v | p v}
  mono_dcl h hp := hp.of_subset_dcl h
  isPlot_comp hp hg := hp.preimage_map hg

/-- The plots of `M` over `A` are the functions that are definable over `A`. -/
instance : PlotSpace L M M where
  IsPlot A _ _ p := A.DefinableFun L p
  mono_dcl h hp := Set.Definable.of_subset_dcl hp h
  isPlot_comp hp hg := hp.comp hg

variable {X Y Z : Type*} [PlotSpace L M X] [PlotSpace L M Y] [PlotSpace L M Z]

/-- A map to a product is a plot if both of its coordinates are. -/
instance : PlotSpace L M (X × Y) where
  IsPlot A _ _ p := IsPlot (L := L) (M := M) A (fun v => (p v).1) ∧
    IsPlot (L := L) (M := M) A (fun v => (p v).2)
  mono_dcl h hp := ⟨mono_dcl h hp.1, mono_dcl h hp.2⟩
  isPlot_comp hp hg := ⟨isPlot_comp hp.1 hg, isPlot_comp hp.2 hg⟩

/-- A map to a power is a plot if all of its coordinates are. -/
instance {I : Type*} : PlotSpace L M (I → X) where
  IsPlot A _ _ p := ∀ i, IsPlot (L := L) (M := M) A (fun v => p v i)
  mono_dcl h hp i := mono_dcl h (hp i)
  isPlot_comp hp hg i := isPlot_comp (hp i) hg

/-- The plots of `Set X` over `A` are the families of subsets of `X` that are definable over `A`: if
`v` and a point `q` of `X` depend on a tuple `w` in a way that is definable over a set `B` that
contains `A`, then the condition `q ∈ p v` on `w` is definable over `B`. -/
instance : PlotSpace L M (Set X) where
  IsPlot A ι _ p := ∀ (B : Set M), A ⊆ B → ∀ (κ : Type) [Finite κ] (g : (κ → M) → ι → M)
    (q : (κ → M) → X), B.DefinableMap L g → IsPlot (L := L) (M := M) B q →
      B.Definable L {w | q w ∈ p (g w)}
  mono_dcl {A B ι _ p} h hp C hC κ _ g q hg hq := by
    have h₁ := hp (C ∪ A) subset_union_right κ g q (fun i => (hg i).mono' subset_union_left)
      (PlotSpace.mono subset_union_left hq)
    exact h₁.of_subset_dcl (union_subset ((L.dcl M).le_closure C)
      (h.trans ((L.dcl M).monotone hC)))
  isPlot_comp hp hg B hB κ _ _ q hg' hq :=
    hp B hB κ _ q (fun i => ((hg i).mono' hB).comp hg') hq

/-! ### Definable maps -/

variable (L) in
/-- A map is definable over the set `A` of parameters if it sends plots over `B` to plots over `B`,
for every set `B` that contains `A`. -/
@[fun_prop]
def DefinableOver (A : Set M) (f : X → Y) : Prop :=
  ∀ (B : Set M), A ⊆ B → ∀ (ι : Type) [Finite ι] (p : (ι → M) → X),
    IsPlot (L := L) (M := M) B p → IsPlot (L := L) (M := M) B fun v => f (p v)

variable (L) in
/-- A subset of `X` is definable over `A` if membership in it is a condition that is definable
over `A`. -/
def IsDefinableSetOver (A : Set M) (S : Set X) : Prop := L.DefinableOver A fun x => x ∈ S

variable {A B : Set M}

/-- A set that is definable over `A` is definable over every larger set. -/
theorem IsDefinableSetOver.mono {S : Set X} (hS : L.IsDefinableSetOver A S) (h : A ⊆ B) :
    L.IsDefinableSetOver B S := fun C hC => hS C (h.trans hC)

namespace DefinableOver

/-- A map that is definable over `A` is definable over every larger set. -/
theorem mono {f : X → Y} (hf : L.DefinableOver A f) (h : A ⊆ B) : L.DefinableOver B f :=
  fun C hC => hf C (h.trans hC)

/-- A map that is definable over `A` is definable over every set `B` such that all elements of `A`
are definable over `B`. -/
theorem mono_dcl {f : X → Y} (hf : L.DefinableOver A f) (h : A ⊆ L.dcl M B) :
    L.DefinableOver B f := fun C hC ι _ p hp =>
  PlotSpace.mono_dcl (union_subset ((L.dcl M).le_closure C) (h.trans ((L.dcl M).monotone hC)))
    (hf (C ∪ A) subset_union_right ι p (PlotSpace.mono subset_union_left hp))

@[fun_prop]
theorem id : L.DefinableOver A (fun x : X => x) := fun _ _ _ _ _ hp => hp

@[fun_prop]
theorem comp {f : Y → Z} {g : X → Y} (hf : L.DefinableOver A f) (hg : L.DefinableOver A g) :
    L.DefinableOver A fun x => f (g x) := fun B hB ι _ p hp => hf B hB ι _ (hg B hB ι p hp)

/-- Parameters from the definable closure of `A` are allowed. -/
@[fun_prop]
theorem const {a : M} (ha : a ∈ L.dcl M A) : L.DefinableOver A (fun _ : X => a) :=
  fun B hB ι _ _ _ => by
    have h : B.Definable₁ L ({a} : Set M) := Set.Definable.mono ha hB
    have : B.Definable L ((fun w : Option ι → M => fun _ : Fin 1 => w none) ⁻¹'
        {x : Fin 1 → M | x 0 ∈ ({a} : Set M)}) := h.preimage_comp fun _ => none
    refine (congrArg (B.Definable L) ?_).mp this
    ext w
    simp [Function.tupleGraph, eq_comm]

@[fun_prop]
theorem fst : L.DefinableOver A (fun x : X × Y => x.1) := fun _ _ _ _ _ hp => hp.1

@[fun_prop]
theorem snd : L.DefinableOver A (fun x : X × Y => x.2) := fun _ _ _ _ _ hp => hp.2

@[fun_prop]
theorem prodMk {f : X → Y} {g : X → Z} (hf : L.DefinableOver A f) (hg : L.DefinableOver A g) :
    L.DefinableOver A fun x => (f x, g x) :=
  fun B hB ι _ p hp => ⟨hf B hB ι p hp, hg B hB ι p hp⟩

@[fun_prop]
theorem pi {I : Type*} {f : X → I → Y} (hf : ∀ i, L.DefinableOver A fun x => f x i) :
    L.DefinableOver A f := fun B hB ι _ p hp i => hf i B hB ι p hp

@[fun_prop]
theorem apply {I : Type*} (i : I) : L.DefinableOver A (fun f : I → X => f i) :=
  fun _ _ _ _ _ hp => hp i

@[fun_prop]
theorem sumElim {I J : Type*} {f : X → I → Y} {g : X → J → Y} (hf : L.DefinableOver A f)
    (hg : L.DefinableOver A g) : L.DefinableOver A fun x => Sum.elim (f x) (g x) :=
  pi (Sum.rec (fun i => (apply i).comp hf) fun j => (apply j).comp hg)

/-- Tuples of parameters from the definable closure of `A` are allowed. -/
@[fun_prop]
theorem const_tuple {I : Type*} {a : I → M} (ha : ∀ i, a i ∈ L.dcl M A) :
    L.DefinableOver A (fun _ : X => a) := pi fun i => const (ha i)

@[fun_prop]
theorem vecEmpty : L.DefinableOver A (fun _ : X => (![] : Fin 0 → Y)) := pi fun i => i.elim0

@[fun_prop]
theorem vecCons {n : ℕ} {f : X → Y} {g : X → Fin n → Y} (hf : L.DefinableOver A f)
    (hg : L.DefinableOver A g) : L.DefinableOver A fun x => Matrix.vecCons (f x) (g x) :=
  pi (Fin.cases (by simpa) fun i => by simpa using (apply i).comp hg)

/-! ### Definable conditions -/

@[fun_prop]
theorem const_prop (P : Prop) : L.DefinableOver A (fun _ : X => P) := fun B _ ι _ _ _ => by
  by_cases hP : P
  · simp [IsPlot, hP]
  · simp [IsPlot, hP]

@[fun_prop]
theorem and {P Q : X → Prop} (hP : L.DefinableOver A P) (hQ : L.DefinableOver A Q) :
    L.DefinableOver A fun x => P x ∧ Q x :=
  fun B hB ι _ p hp => (hP B hB ι p hp).inter (hQ B hB ι p hp)

@[fun_prop]
theorem or {P Q : X → Prop} (hP : L.DefinableOver A P) (hQ : L.DefinableOver A Q) :
    L.DefinableOver A fun x => P x ∨ Q x :=
  fun B hB ι _ p hp => (hP B hB ι p hp).union (hQ B hB ι p hp)

@[fun_prop]
theorem not {P : X → Prop} (hP : L.DefinableOver A P) : L.DefinableOver A fun x => ¬ P x :=
  fun B hB ι _ p hp => (hP B hB ι p hp).compl

@[fun_prop]
theorem imp {P Q : X → Prop} (hP : L.DefinableOver A P) (hQ : L.DefinableOver A Q) :
    L.DefinableOver A fun x => P x → Q x :=
  fun B hB ι _ p hp => (hP B hB ι p hp).ofPred_imp (hQ B hB ι p hp)

@[fun_prop]
theorem iff {P Q : X → Prop} (hP : L.DefinableOver A P) (hQ : L.DefinableOver A Q) :
    L.DefinableOver A fun x => P x ↔ Q x := by
  simpa only [iff_iff_implies_and_implies] using (hP.imp hQ).and (hQ.imp hP)

@[fun_prop]
theorem eq {f g : X → M} (hf : L.DefinableOver A f) (hg : L.DefinableOver A g) :
    L.DefinableOver A fun x => f x = g x :=
  fun B hB ι _ p hp => (hf B hB ι p hp).ofPred_eq (hg B hB ι p hp)

@[fun_prop]
theorem forall_finite {I : Type*} [Finite I] {P : X → I → Prop}
    (hP : ∀ i, L.DefinableOver A fun x => P x i) : L.DefinableOver A fun x => ∀ i, P x i :=
  fun B hB ι _ p hp => by
    have := definable_iInter_of_finite fun i => hP i B hB ι p hp
    rwa [← ofPred_forall] at this

@[fun_prop]
theorem exists_finite {I : Type*} [Finite I] {P : X → I → Prop}
    (hP : ∀ i, L.DefinableOver A fun x => P x i) : L.DefinableOver A fun x => ∃ i, P x i := by
  simpa using (forall_finite fun i => (hP i).not).not

/-- Equality of finite tuples. -/
@[fun_prop]
theorem eq_tuple {I : Type*} [Finite I] {f g : X → I → M} (hf : L.DefinableOver A f)
    (hg : L.DefinableOver A g) : L.DefinableOver A fun x => f x = g x := by
  simp only [funext_iff]
  exact forall_finite fun i => ((apply i).comp hf).eq ((apply i).comp hg)

/-- Quantification over finite tuples. -/
@[fun_prop]
theorem exists_tuple {α : Type} [Finite α] {P : X → (α → M) → Prop}
    (hP : L.DefinableOver A fun x : X × (α → M) => P x.1 x.2) :
    L.DefinableOver A fun x => ∃ y, P x y := fun B hB ι _ p hp => by
  have := (hP B hB (ι ⊕ α) (fun w => (p (w ∘ Sum.inl), w ∘ Sum.inr))
    ⟨isPlot_comp hp fun _ => DefinableFun.proj L, fun _ => DefinableFun.proj L⟩).exists_of_finite
  simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr] at this
  exact this

@[fun_prop]
theorem forall_tuple {α : Type} [Finite α] {P : X → (α → M) → Prop}
    (hP : L.DefinableOver A fun x : X × (α → M) => P x.1 x.2) :
    L.DefinableOver A fun x => ∀ y, P x y := by
  simpa using (exists_tuple (P := fun x y => ¬ P x y) hP.not).not

/-- Quantification over elements. -/
@[fun_prop]
theorem exists_elem {P : X → M → Prop} (hP : L.DefinableOver A fun x : X × M => P x.1 x.2) :
    L.DefinableOver A fun x => ∃ y, P x y := fun B hB ι _ p hp =>
  Definable.ofPred_exists (hP B hB (ι ⊕ Unit) (fun w => (p (w ∘ Sum.inl), w (Sum.inr ())))
    ⟨isPlot_comp hp fun _ => DefinableFun.proj L, DefinableFun.proj L⟩)

@[fun_prop]
theorem forall_elem {P : X → M → Prop} (hP : L.DefinableOver A fun x : X × M => P x.1 x.2) :
    L.DefinableOver A fun x => ∀ y, P x y := by
  simpa using (exists_elem (P := fun x y => ¬ P x y) hP.not).not

omit [PlotSpace L M Y] [PlotSpace L M Z] in
/-- Quantification over a product. -/
@[fun_prop]
theorem exists_prod {P : X → Y × Z → Prop}
    (hP : L.DefinableOver A fun x => ∃ y z, P x (y, z)) :
    L.DefinableOver A fun x => ∃ y, P x y := by
  simpa [Prod.exists] using hP

omit [PlotSpace L M Y] [PlotSpace L M Z] in
@[fun_prop]
theorem forall_prod {P : X → Y × Z → Prop}
    (hP : L.DefinableOver A fun x => ∀ y z, P x (y, z)) :
    L.DefinableOver A fun x => ∀ y, P x y := by
  simpa [Prod.forall] using hP

/-! ### Definable families of sets -/

/-- A definable map to `Set Y` is a definable family of subsets of `Y`. -/
theorem set_iff {E : X → Set Y} :
    L.DefinableOver A E ↔ L.DefinableOver A fun p : X × Y => p.2 ∈ E p.1 := by
  constructor
  · intro h B hB ι _ p hp
    exact h B hB ι _ hp.1 B subset_rfl ι (fun v => v) _ (fun i => DefinableFun.proj L) hp.2
  · intro h B hB ι _ p hp C hC κ _ g q hg hq
    exact h C (hB.trans hC) κ (fun v => (p (g v), q v)) ⟨isPlot_comp (PlotSpace.mono hC hp) hg, hq⟩

@[fun_prop]
theorem mem {E : X → Set Y} {f : X → Y} (hE : L.DefinableOver A E) (hf : L.DefinableOver A f) :
    L.DefinableOver A fun x => f x ∈ E x := (set_iff.1 hE).comp (id.prodMk hf)

@[fun_prop]
theorem ofPred {P : X → Y → Prop} (hP : L.DefinableOver A fun p : X × Y => P p.1 p.2) :
    L.DefinableOver A fun x => {y | P x y} := set_iff.2 hP

/-- A set that is definable over `A`, regarded as a constant family. If a set `S` occurs in the goal
and `hS : L.IsDefinableSetOver A S` is among the hypotheses, use
`fun_prop (disch := assumption)`. -/
@[fun_prop]
theorem const_set {S : Set Y} (hS : L.IsDefinableSetOver A S) :
    L.DefinableOver A fun _ : X => S := set_iff.2 (DefinableOver.comp hS snd)

/-- A set that is definable over `A` is definable over every set `B` such that all elements of `A`
are definable over `B`. -/
theorem _root_.FirstOrder.Language.IsDefinableSetOver.mono_dcl {S : Set X}
    (hS : L.IsDefinableSetOver A S) (h : A ⊆ L.dcl M B) : L.IsDefinableSetOver B S :=
  DefinableOver.mono_dcl hS h

/-- The members of a definable family that belong to parameters from `A` are definable over `A`. -/
theorem isDefinableSetOver {E : X → Set Y} (hE : L.DefinableOver A E) {x : X}
    (hx : L.DefinableOver A fun _ : Y => x) : L.IsDefinableSetOver A (E x) :=
  (set_iff.1 hE).comp (hx.prodMk id)

/-- A map to `M` is definable over `A` if its graph is. -/
theorem of_graph {f : X → M} (hf : L.DefinableOver A fun p : X × M => f p.1 = p.2) :
    L.DefinableOver A f := fun B hB ι _ p hp =>
  hf B hB (Option ι) (fun w => (p (w ∘ some), w none))
    ⟨isPlot_comp hp fun _ => DefinableFun.proj L, DefinableFun.proj L⟩

/-! ### Definable orders -/

section Order

variable [L.IsOrdered]

@[fun_prop]
theorem le [Preorder M] [L.OrderedStructure M] {f g : X → M} (hf : L.DefinableOver A f)
    (hg : L.DefinableOver A g) : L.DefinableOver A fun x => f x ≤ g x := by
  have h : L.DefinableOver A fun x : Bool → M => x false ≤ x true := fun B _ ι _ p hp => by
    refine Definable.preimage_map (S := {x : Bool → M | x false ≤ x true}) hp ?_
    refine (empty_definable_iff.2 ⟨Term.le (α := Bool) (n := 0) (.var (.inl false))
      (.var (.inl true)), ?_⟩).mono (empty_subset _)
    ext x
    simp [Formula.Realize]
  exact h.comp (g := fun x b => bif b then g x else f x) (pi (Bool.rec hf hg))

@[fun_prop]
theorem lt [LinearOrder M] [L.OrderedStructure M] {f g : X → M} (hf : L.DefinableOver A f)
    (hg : L.DefinableOver A g) : L.DefinableOver A fun x => f x < g x := by
  simpa using (hg.le hf).not

end Order

open Classical in
@[fun_prop]
theorem ite {P : X → Prop} {f g : X → M} (hP : L.DefinableOver A P) (hf : L.DefinableOver A f)
    (hg : L.DefinableOver A g) : L.DefinableOver A fun x => if P x then f x else g x :=
  of_graph <| (congrArg (L.DefinableOver A) (funext fun p : X × M => propext <| by
    by_cases h : P p.1 <;> simp [h])).mp
    (((hP.comp fst).and ((hf.comp fst).eq snd)).or
      ((hP.comp fst).not.and ((hg.comp fst).eq snd)) :
      L.DefinableOver A fun p : X × M => (P p.1 ∧ f p.1 = p.2) ∨ (¬ P p.1 ∧ g p.1 = p.2))

end DefinableOver

/-! ### Comparison with the usual definitions -/

/-- A condition on tuples is definable over `A` if and only if it defines a set that is definable
over `A` in the usual sense. -/
theorem definableOver_iff_definable {α : Type} [Finite α] {P : (α → M) → Prop} :
    L.DefinableOver A P ↔ A.Definable L {v | P v} :=
  ⟨fun h => h A subset_rfl α (fun v => v) fun _ => DefinableFun.proj L,
    fun h _ hB _ _ _ hp => (h.mono hB).preimage_map hp⟩

/-- A condition on elements of `M` is definable over `A` if and only if it defines a set that is
definable over `A` in the usual sense. -/
theorem definableOver_iff_definable₁ {P : M → Prop} :
    L.DefinableOver A P ↔ A.Definable₁ L {x | P x} :=
  ⟨fun h => definableOver_iff_definable.1 (h.comp (DefinableOver.apply (0 : Fin 1))),
    fun h => (definableOver_iff_definable.2 h).comp (g := fun x _ => x) (by fun_prop)⟩

/-- An element belongs to the definable closure of `A` if the constant function with this value is
definable over `A`. The converse is `DefinableOver.const`. -/
theorem DefinableOver.mem_dcl {c : M} (h : L.DefinableOver A fun _ : M => c) : c ∈ L.dcl M A :=
  definableOver_iff_definable₁.1 (DefinableOver.id.eq h)

/-- For subsets of finite powers of `M`, the notion `IsDefinableSetOver` is the usual one. -/
theorem isDefinableSetOver_iff_definable {α : Type} [Finite α] {S : Set (α → M)} :
    L.IsDefinableSetOver A S ↔ A.Definable L S := definableOver_iff_definable

/-- For subsets of `M`, the notion `IsDefinableSetOver` is the usual one. -/
theorem isDefinableSetOver_iff_definable₁ {S : Set M} :
    L.IsDefinableSetOver A S ↔ A.Definable₁ L S := definableOver_iff_definable₁

/-- For subsets of `M × M`, the notion `IsDefinableSetOver` is the usual one. -/
theorem isDefinableSetOver_iff_definable₂ {S : Set (M × M)} :
    L.IsDefinableSetOver A S ↔ A.Definable₂ L S :=
  ⟨fun h => definableOver_iff_definable.1 (h.comp (g := fun v : Fin 2 → M => (v 0, v 1))
      (by fun_prop)),
    fun h => (definableOver_iff_definable.2 h).comp (g := fun p : M × M => ![p.1, p.2])
      (by fun_prop)⟩

/-- A finite set is definable over `A` if the equality with each of its elements is. -/
theorem IsDefinableSetOver.of_finite {S : Set X} (hS : S.Finite)
    (h : ∀ s ∈ S, L.DefinableOver A fun x => x = s) : L.IsDefinableSetOver A S := by
  have _ := hS.to_subtype
  refine (congrArg (L.DefinableOver A) (funext fun x => propext ?_)).mp
    (DefinableOver.exists_finite fun s : S => h s s.2)
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- Every set of tuples that is definable over `A` is a member of a family that is definable without
parameters, where the parameter of the family is a finite tuple of elements of `A`. -/
theorem IsDefinableSetOver.exists_family {α : Type} [Finite α] {S : Set (α → M)}
    (hS : L.IsDefinableSetOver A S) :
    ∃ (s : ℕ) (c : Fin s → M) (F : (Fin s → M) → Set (α → M)),
      (∀ i, c i ∈ A) ∧ L.DefinableOver (∅ : Set M) F ∧ F c = S := by
  obtain ⟨A₀, hA₀, h⟩ := definable_iff_finitely_definable.1 (isDefinableSetOver_iff_definable.1 hS)
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 h
  let e := A₀.equivFin
  refine ⟨A₀.card, fun i => e.symm i,
    fun c => {x | (φ.relabel (Sum.map e id)).Realize (Sum.elim c x)},
    fun i => hA₀ (e.symm i).2, ?_, ?_⟩
  · refine DefinableOver.ofPred ?_
    have h₁ : L.DefinableOver (∅ : Set M) fun z : Fin A₀.card ⊕ α → M =>
        (φ.relabel (Sum.map e id)).Realize z :=
      definableOver_iff_definable.2 (empty_definable_iff.2 ⟨_, rfl⟩)
    exact h₁.comp (g := fun p : (Fin A₀.card → M) × (α → M) => Sum.elim p.1 p.2) (by fun_prop)
  · ext x
    simp only [mem_ofPred_eq, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    ext (a | i) <;> simp

/-- For functions of several variables, the notion `DefinableOver` is the usual one. -/
theorem definableOver_iff_definableFun {α : Type} [Finite α] {f : (α → M) → M} :
    L.DefinableOver A f ↔ A.DefinableFun L f :=
  ⟨fun h => h A subset_rfl α (fun v => v) fun _ => DefinableFun.proj L,
    fun h _ hB _ _ _ hp => (h.mono' hB).comp hp⟩

/-- For maps between finite powers of `M`, the notion `DefinableOver` is the usual one. -/
theorem definableOver_iff_definableMap {α β : Type} [Finite α] {f : (α → M) → β → M} :
    L.DefinableOver A f ↔ A.DefinableMap L f :=
  ⟨fun h i => definableOver_iff_definableFun.1 ((DefinableOver.apply i).comp h),
    fun h => DefinableOver.pi fun i => definableOver_iff_definableFun.2 (h i)⟩

/-- For functions of one variable, the notion `DefinableOver` is the usual one. -/
theorem definableOver_iff_definableFun₁ {f : M → M} :
    L.DefinableOver A f ↔ A.DefinableFun L fun v : Fin 1 → M => f (v 0) :=
  ⟨fun h => definableOver_iff_definableFun.1 (h.comp (DefinableOver.apply (0 : Fin 1))),
    fun h => (definableOver_iff_definableFun.2 h).comp (g := fun x _ => x) (by fun_prop)⟩

/-- A function of one variable is definable over `A` if and only if its graph is. -/
theorem definableOver_iff_definable₂_graph {f : M → M} :
    L.DefinableOver A f ↔ A.Definable₂ L f.graph :=
  ⟨fun h => isDefinableSetOver_iff_definable₂.1 (by
      change L.DefinableOver A fun p : M × M => f p.1 = p.2
      fun_prop),
    fun h => .of_graph (isDefinableSetOver_iff_definable₂.2 h)⟩

/-! ### Fields -/

/-- The structure `K` is an expansion of a field: the graphs of `+` and `·` are definable without
parameters. -/
class DefinableField (L : Language) (K : Type*) [Field K] [L.Structure K] : Prop where
  /-- Addition is definable without parameters. -/
  add : (∅ : Set K).DefinableFun L fun v : Fin 2 → K => v 0 + v 1
  /-- Multiplication is definable without parameters. -/
  mul : (∅ : Set K).DefinableFun L fun v : Fin 2 → K => v 0 * v 1

namespace DefinableOver

variable {K : Type*} [Field K] [L.Structure K] [DefinableField L K] [PlotSpace L K X] {A : Set K}

@[fun_prop]
theorem add {f g : X → K} (hf : L.DefinableOver A f) (hg : L.DefinableOver A g) :
    L.DefinableOver A fun x => f x + g x := by
  have h : L.DefinableOver A fun x : Fin 2 → K => x 0 + x 1 := fun B _ ι _ p hp =>
    ((DefinableField.add (L := L) (K := K)).mono' (empty_subset B)).comp hp
  exact h.comp (g := fun x => ![f x, g x]) (pi (Fin.forall_fin_two.2 ⟨hf, hg⟩))

@[fun_prop]
theorem mul {f g : X → K} (hf : L.DefinableOver A f) (hg : L.DefinableOver A g) :
    L.DefinableOver A fun x => f x * g x := by
  have h : L.DefinableOver A fun x : Fin 2 → K => x 0 * x 1 := fun B _ ι _ p hp =>
    ((DefinableField.mul (L := L) (K := K)).mono' (empty_subset B)).comp hp
  exact h.comp (g := fun x => ![f x, g x]) (pi (Fin.forall_fin_two.2 ⟨hf, hg⟩))

@[fun_prop]
theorem zero : L.DefinableOver A fun _ : X => (0 : K) := by
  refine of_graph ?_
  have : (fun p : X × K => (0 : K) = p.2) = fun p => p.2 + p.2 = p.2 := by
    ext p; simp [eq_comm]
  rw [this]; fun_prop

@[fun_prop]
theorem sub {f g : X → K} (hf : L.DefinableOver A f) (hg : L.DefinableOver A g) :
    L.DefinableOver A fun x => f x - g x := by
  refine of_graph ?_
  have : (fun p : X × K => f p.1 - g p.1 = p.2) = fun p => p.2 + g p.1 = f p.1 := by
    ext p; rw [sub_eq_iff_eq_add, eq_comm]
  rw [this]; fun_prop

@[fun_prop]
theorem abs [LinearOrder K] [IsStrictOrderedRing K] [L.IsOrdered] [L.OrderedStructure K]
    {f : X → K} (hf : L.DefinableOver A f) : L.DefinableOver A fun x => |f x| := by
  refine of_graph ?_
  have : (fun p : X × K => |f p.1| = p.2) =
      fun p => 0 ≤ p.2 ∧ (f p.1 = p.2 ∨ f p.1 = 0 - p.2) := by
    ext p
    constructor
    · intro h
      refine ⟨h ▸ abs_nonneg _, ?_⟩
      rcases abs_choice (f p.1) with h' | h'
      · exact .inl (h'.symm.trans h)
      · exact .inr (by rw [← h, h']; simp)
    · rintro ⟨h, h' | h'⟩
      · rw [h', abs_of_nonneg h]
      · rw [h', zero_sub, abs_neg, abs_of_nonneg h]
  rw [this]; fun_prop

@[fun_prop]
theorem add_tuple {I : Type*} {f g : X → I → K} (hf : L.DefinableOver A f)
    (hg : L.DefinableOver A g) : L.DefinableOver A fun x => f x + g x :=
  pi fun i => ((apply i).comp hf).add ((apply i).comp hg)

@[fun_prop]
theorem sub_tuple {I : Type*} {f g : X → I → K} (hf : L.DefinableOver A f)
    (hg : L.DefinableOver A g) : L.DefinableOver A fun x => f x - g x :=
  pi fun i => ((apply i).comp hf).sub ((apply i).comp hg)

@[fun_prop]
theorem smul_tuple {I : Type*} {f : X → K} {g : X → I → K} (hf : L.DefinableOver A f)
    (hg : L.DefinableOver A g) : L.DefinableOver A fun x => f x • g x :=
  pi fun i => hf.mul ((apply i).comp hg)

@[fun_prop]
theorem sum {I : Type*} [Fintype I] {f : I → X → K} (hf : ∀ i, L.DefinableOver A (f i)) :
    L.DefinableOver A fun x => ∑ i, f i x := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (hf i).add ih

@[fun_prop]
theorem one : L.DefinableOver A fun _ : X => (1 : K) :=
  of_graph <| (congrArg (L.DefinableOver A) (funext fun p : X × K => propext <| by
    constructor
    · rintro ⟨h₁, h₂⟩
      exact (mul_right_cancel₀ h₂ (h₁.trans (one_mul p.2).symm)).symm
    · rintro h
      simp [← h])).mp
    (((snd.mul snd).eq snd).and (snd.eq zero).not :
      L.DefinableOver A fun p : X × K => p.2 * p.2 = p.2 ∧ ¬ p.2 = 0)

@[fun_prop]
theorem neg {f : X → K} (hf : L.DefinableOver A f) : L.DefinableOver A fun x => -f x := by
  simpa using zero.sub hf

@[fun_prop]
theorem inv {f : X → K} (hf : L.DefinableOver A f) : L.DefinableOver A fun x => (f x)⁻¹ :=
  of_graph <| (congrArg (L.DefinableOver A) (funext fun p : X × K => propext <| by
    constructor
    · rintro (⟨h₁, h₂⟩ | h)
      · simp [h₁, h₂]
      · exact inv_eq_of_mul_eq_one_right h
    · intro h
      by_cases h₀ : f p.1 = 0
      · exact .inl ⟨h₀, by simp [← h, h₀]⟩
      · exact .inr (by rw [← h, mul_inv_cancel₀ h₀]))).mp
    (((hf.comp fst).eq zero).and (snd.eq zero) |>.or (((hf.comp fst).mul snd).eq one) :
      L.DefinableOver A fun p : X × K => (f p.1 = 0 ∧ p.2 = 0) ∨ f p.1 * p.2 = 1)

@[fun_prop]
theorem div {f g : X → K} (hf : L.DefinableOver A f) (hg : L.DefinableOver A g) :
    L.DefinableOver A fun x => f x / g x := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

/-- The product of a matrix and a vector. The matrix is given by the family of its entries. -/
@[fun_prop]
theorem mulVec {I J : Type*} [Fintype J] {F : X → I → J → K} {g : X → J → K}
    (hF : L.DefinableOver A F) (hg : L.DefinableOver A g) :
    L.DefinableOver A fun x => (Matrix.of (F x)).mulVec (g x) := by
  refine pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact sum fun j => ((apply j).comp ((apply i).comp hF)).mul ((apply j).comp hg)

end DefinableOver

end FirstOrder.Language
