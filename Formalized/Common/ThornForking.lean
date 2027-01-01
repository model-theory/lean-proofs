module

public import Formalized.Common.Forking
public import Formalized.Common.Hyperimaginary
public import Formalized.Vendor.PaperLib.ModelTheory.DefinableClosure
import Formalized.Common.DefinableGroupFamily
import Formalized.Common.Hyperimaginary.Forking
import Formalized.Common.Hyperimaginary.Orbits
import Formalized.Common.Hyperimaginary.Small
import Formalized.Common.Monster.Closure
import Formalized.Common.Monster.Size
import Formalized.Common.NSOP1.ForkingCalculus
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Lattice

/-!
# Thorn-forking

Thorn-forking is a variant of forking, which is due to A. Onshuus, *Properties and consequences of
thorn-independence*, J. Symb. Log. 71 (2006), 1–21. The definitions are those of Definition 2.1 in
version 2 of the preprint arXiv:math/0205004.

* A formula `ψ(x, d)` *strongly divides* over a set `A` if the type of `d` over `A` is not algebraic
  and if, for some number `k`, the set of the formulas `ψ(x, d')`, where `d'` runs through the
  realizations of the type of `d` over `A`, is `k`-inconsistent.
* It *thorn-divides* over `A` if it strongly divides over `A ∪ e` for some tuple `e`.
* A formula, or a type, *thorn-forks* over `A` if it implies a disjunction of finitely many formulas
  each of which thorn-divides over `A`.

All this refers to `T^eq`. So the parameters `d` and `e` and the members of `A` may be imaginary.

## Why this is `T^eq`

As in the literature we work in a monster model `𝕄`. It lies in `Type (l + 1)`, and small sets are
those that are in bijection with a type in `Type l`; see `Formalized.Common.Hyperimaginary`. The
structure `𝕄^eq` is not introduced. Instead of this we use the following facts.

* The elements of `𝕄^eq` are the *imaginaries*, that is, the classes of finite tuples modulo
  equivalence relations that are definable without parameters. In Lean an imaginary is a
  `Hyperimaginary` with the property `Hyperimaginary.IsImaginary`. The elements of `𝕄` are
  imaginaries, too (`Hyperimaginary.ofElem`).
* A finite tuple of imaginaries is the same as one imaginary, namely the class of a longer tuple
  modulo the product of the equivalence relations. So one imaginary parameter `d` is enough.
* If the variables `x` stand for elements of `𝕄`, then a formula `ψ(x, z)` of `T^eq` with a variable
  `z` for the classes of an equivalence relation is given by a formula `ψ(x; y)` of the language of
  `𝕄`, where `y` is a tuple of variables for the representatives: `ψ(x, d)` says that `ψ(x; b)` is
  true for some representative `b` of `d`. This is `FirstOrder.Language.ImaginaryFormula`.
* The automorphisms of `𝕄` act on the imaginaries. The realizations of the type of an imaginary `d`
  over a small set `A` of imaginaries are the images of `d` under the automorphisms that fix all
  members of `A`, and `d` is algebraic over `A` if and only if there are only finitely many of them.
  These images are the `FirstOrder.Language.Hyperimaginary.conjugates` of `d` over `A`.

We only consider types of tuples of elements of `𝕄`. Everything else may be imaginary.

## Main definitions

* `FirstOrder.Language.ImaginaryFormula.StronglyDivides`,
  `FirstOrder.Language.ImaginaryFormula.ThornDivides`: strong dividing and thorn-dividing of a
  formula `ψ(x, d)` over a set of imaginaries.
* `FirstOrder.Language.ThornForksOver`: the type of a tuple `a` over a set `B` of imaginaries
  thorn-forks over a set `C` of imaginaries.
* `FirstOrder.Language.TypeThornForks`: the same for sets `B` and `C` of elements of `𝕄`. This is
  the counterpart of `FirstOrder.Language.TypeForks`.

## Main results

* `FirstOrder.Language.ImaginaryFormula.thornDivides_iff`,
  `FirstOrder.Language.ImaginaryFormula.thornDivides_iff_exists_small`: in the definition of
  thorn-dividing it makes no difference if the additional parameters are elements of `𝕄`, or if
  infinitely many of them are allowed.
* `FirstOrder.Language.typeThornForks_iff_exists_formula`: a type thorn-forks if and only if it
  contains a formula that thorn-forks. This is the definition of Onshuus for types.
* `FirstOrder.Language.TypeThornForks.mono`: monotonicity.
* `FirstOrder.Language.TypeThornForks.typeForks`: a type that thorn-forks also forks.
* `FirstOrder.Language.typeThornForks_of_mem`: an example of thorn-forking. If a member of `a` lies
  in `B` and is not algebraic over `C`, then the type of `a` over `B` thorn-forks over `C`. So there
  is thorn-forking in every theory with infinite models
  (`FirstOrder.Language.exists_typeThornForks`).

The definition agrees with the one of H. Adler, by algebraic closures in `T^eq`
(`Formalized.Common.ThornIndependence`), and in stable theories thorn-forking is the same as forking
(`Formalized.Common.ThornForkingStable`, which also contains two examples).
-/

@[expose] public section

universe u v l u₁ u₂

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type (l + 1)} [L.Structure 𝕄] {α : Type u₁} {β : Type u₂}

/-! ### Conjugates of imaginaries -/

/-- The **conjugates** of the imaginary `d` over the set `A` of imaginaries: the images of `d` under
the automorphisms that fix all members of `A`. In a monster model, if `A` is small, these are the
realizations of the type of `d` over `A`. -/
def Hyperimaginary.conjugates (d : Hyperimaginary.{u, v, l + 1, l} L 𝕄)
    (A : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄) :=
  {d' | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A ∧ d.map σ = d'}

/-! ### Formulas with an imaginary parameter -/

variable (L 𝕄 α) in
/-- A formula `ψ(x, d)` with an imaginary parameter `d`. The variables `x`, indexed by `α`, stand
for elements of `𝕄`. -/
structure ImaginaryFormula where
  /-- The parameter `d`. -/
  param : Hyperimaginary.{u, v, l + 1, l} L 𝕄
  /-- The parameter is an imaginary: the class of a finite tuple modulo an equivalence relation that
  is definable without parameters. -/
  isImaginary : param.IsImaginary
  /-- A formula `ψ(x; y)` of `L`, where `y` stands for the representatives of `d`. -/
  formula : L.Formula (α ⊕ param.sort.Index)

namespace ImaginaryFormula

/-- The tuple `a` satisfies the formula `ψ(x, d)`: some representative `b` of the imaginary `d`
satisfies `ψ(a; b)`. -/
def Holds (ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α) (a : α → 𝕄) : Prop :=
  ∃ b, Hyperimaginary.of ψ.param.sort b = ψ.param ∧ ψ.formula.Realize (Sum.elim a b)

/-- The conjugate `ψ(x, σ d)` of the formula `ψ(x, d)` under the automorphism `σ`. -/
def map (σ : 𝕄 ≃[L] 𝕄) (ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α) :
    ImaginaryFormula.{u, v, l, u₁} L 𝕄 α where
  param := ψ.param.map σ
  isImaginary := ψ.isImaginary
  formula := ψ.formula

/-- The formula `ψ(x, d)` **strongly divides** over the set `A` of imaginaries:
* `d` is not algebraic over `A`, that is, `d` has infinitely many conjugates over `A`;
* for some number `k`, any `k` of the formulas `ψ(x, d')` with different conjugates `d'` of `d` over
  `A` are inconsistent together. -/
def StronglyDivides (ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α)
    (A : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) : Prop :=
  (ψ.param.conjugates A).Infinite ∧
    ∃ k : ℕ, ∀ σ : Fin k → 𝕄 ≃[L] 𝕄, (∀ i, FixesAll (σ i) A) →
      (Function.Injective fun i => ψ.param.map (σ i)) →
        ¬∃ a : α → 𝕄, ∀ i, (ψ.map (σ i)).Holds a

/-- The formula `ψ(x, d)` **thorn-divides** over the set `A` of imaginaries: it strongly divides
over `A ∪ E` for some finite set `E` of imaginaries. -/
def ThornDivides (ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α)
    (A : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) : Prop :=
  ∃ E : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄), E.Finite ∧ (∀ e ∈ E, e.IsImaginary) ∧
    ψ.StronglyDivides (A ∪ E)

end ImaginaryFormula

/-! ### Thorn-forking -/

/-- The type of the tuple `a` over the set `B` of imaginaries **thorn-forks** over the set `C` of
imaginaries: it implies a disjunction of finitely many formulas `ψ(x, d)`, with arbitrary imaginary
parameters `d`, each of which thorn-divides over `C`. In a monster model, if `B` and `a` are small,
the realizations of the type of `a` over `B` are the images of `a` under the automorphisms that fix
all members of `B`. -/
def ThornForksOver (a : α → 𝕄) (B C : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) : Prop :=
  ∃ Ψ : Set (ImaginaryFormula.{u, v, l, u₁} L 𝕄 α), Ψ.Finite ∧ (∀ ψ ∈ Ψ, ψ.ThornDivides C) ∧
    ∀ σ : 𝕄 ≃[L] 𝕄, FixesAll σ B → ∃ ψ ∈ Ψ, ψ.Holds (σ ∘ a)

variable (L) in
/-- The type of the tuple `a` over the set `B` **thorn-forks** over the set `C`, where `B` and `C`
are sets of elements of `𝕄`. The formulas that show this may have imaginary parameters. This is
meant for a monster model `𝕄` and for small `a`, `B` and `C`. -/
def TypeThornForks (a : α → 𝕄) (B C : Set 𝕄) : Prop :=
  ThornForksOver (L := L) a (Hyperimaginary.ofElem '' B) (Hyperimaginary.ofElem '' C)

/-- The formula `φ(x; b)`, with parameters `b` in `𝕄`, **thorn-forks** over the set `C`: it implies
a disjunction of finitely many formulas `ψ(x, d)`, with arbitrary imaginary parameters `d`, each of
which thorn-divides over `C`. -/
def Formula.ThornForks (φ : L.Formula (α ⊕ β)) (b : β → 𝕄) (C : Set 𝕄) : Prop :=
  ∃ Ψ : Set (ImaginaryFormula.{u, v, l, u₁} L 𝕄 α), Ψ.Finite ∧
    (∀ ψ ∈ Ψ, ψ.ThornDivides (Hyperimaginary.ofElem '' C)) ∧
      ∀ a : α → 𝕄, φ.Realize (Sum.elim a b) → ∃ ψ ∈ Ψ, ψ.Holds a

/-- An automorphism fixes the elements of `D` as imaginaries if and only if it fixes them as
elements. -/
theorem fixesAll_image_ofElem_iff {σ : 𝕄 ≃[L] 𝕄} {D : Set 𝕄} :
    FixesAll σ (Hyperimaginary.ofElem '' D : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)) ↔
      ∀ x ∈ D, σ x = x := by
  simp only [FixesAll, Set.forall_mem_image, Hyperimaginary.map_ofElem, Hyperimaginary.ofElem_inj]

/-! ### The formula in terms of representatives -/

namespace ImaginaryFormula

/-- Truth of `ψ(x, d)`, expressed by the representative `ψ.param.rep` of the parameter. -/
theorem holds_iff (ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α) (a : α → 𝕄) : ψ.Holds a ↔
    ∃ b, ψ.param.sort.rel b ψ.param.rep ∧ ψ.formula.Realize (Sum.elim a b) :=
  exists_congr fun b => and_congr_left' <|
    (iff_of_eq (congrArg (Hyperimaginary.of ψ.param.sort b = ·) ψ.param.of_rep.symm)).trans
      Hyperimaginary.of_eq_of

/-- Truth of the conjugate `ψ(x, σ d)`, expressed by the representative `ψ.param.rep` of `d`. -/
theorem holds_map_iff (ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α) (σ : 𝕄 ≃[L] 𝕄) (a : α → 𝕄) :
    (ψ.map σ).Holds a ↔ ∃ b : ψ.param.sort.Index → 𝕄, ψ.param.sort.rel b (σ ∘ ψ.param.rep) ∧
      ψ.formula.Realize (Sum.elim a b) :=
  exists_congr fun b => and_congr_left' <|
    (iff_of_eq (congrArg (Hyperimaginary.of ψ.param.sort b = ·)
      (Hyperimaginary.map_eq_of σ ψ.param))).trans Hyperimaginary.of_eq_of

/-- The conjugate `ψ(x, σ d)` depends only on `σ d`. -/
theorem holds_map_congr (ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α) {σ τ : 𝕄 ≃[L] 𝕄}
    (h : ψ.param.map σ = ψ.param.map τ) (a : α → 𝕄) :
    (ψ.map σ).Holds a ↔ (ψ.map τ).Holds a := by
  rw [Hyperimaginary.map_eq_of, Hyperimaginary.map_eq_of, Hyperimaginary.of_eq_of] at h
  rw [holds_map_iff, holds_map_iff]
  exact exists_congr fun b => and_congr_left'
    ⟨fun hb => ψ.param.sort.rel.trans hb h,
      fun hb => ψ.param.sort.rel.trans hb (ψ.param.sort.rel.symm h)⟩

/-- The formula `ψ(x, d)` with the imaginary parameter `d` is equivalent to a formula `χ(x; b)` of
`L`, where `b` is a representative of `d`. The same formula can be used for the conjugates. -/
theorem exists_formula (ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α) :
    ∃ χ : L.Formula (α ⊕ ψ.param.sort.Index),
      (∀ a : α → 𝕄, ψ.Holds a ↔ χ.Realize (Sum.elim a ψ.param.rep)) ∧
        ∀ (σ : 𝕄 ≃[L] 𝕄) (a : α → 𝕄),
          (ψ.map σ).Holds a ↔ χ.Realize (Sum.elim a (σ ∘ ψ.param.rep)) := by
  have := ψ.isImaginary.1
  obtain ⟨ε, hε⟩ := Set.empty_definable_iff.1 ψ.isImaginary.2
  let χ : L.Formula (α ⊕ ψ.param.sort.Index) := Formula.iExs ψ.param.sort.Index
    (ε.relabel (Sum.elim Sum.inr fun j => Sum.inl (Sum.inr j)) ⊓
      ψ.formula.relabel (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr) :
        L.Formula ((α ⊕ ψ.param.sort.Index) ⊕ ψ.param.sort.Index))
  have hχ (a : α → 𝕄) (c : ψ.param.sort.Index → 𝕄) : χ.Realize (Sum.elim a c) ↔
      ∃ b, ψ.param.sort.rel b c ∧ ψ.formula.Realize (Sum.elim a b) := by
    simp only [χ, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
      Sum.comp_elim]
    exact exists_congr fun b => and_congr_left' (Set.ext_iff.1 hε (Sum.elim b c)).symm
  exact ⟨χ, fun a => (ψ.holds_iff a).trans (hχ a _).symm,
    fun σ a => (ψ.holds_map_iff σ a).trans (hχ a _).symm⟩

end ImaginaryFormula

/-- The class of a finite tuple `c` modulo a definable equivalence relation is definable over the
members of `c`. -/
theorem Hyperimaginary.IsImaginary.definable_rel_right {d : Hyperimaginary.{u, v, l + 1, l} L 𝕄}
    (hd : d.IsImaginary) (c : d.sort.Index → 𝕄) :
    (Set.range c).Definable L {x | d.sort.rel x c} := by
  obtain ⟨ε, hε⟩ := Set.empty_definable_iff.1 hd.2
  refine Set.definable_iff_exists_formula_sum.2
    ⟨ε.relabel (Sum.elim Sum.inr fun i => Sum.inl ⟨c i, i, rfl⟩), ?_⟩
  ext x
  refine (Set.ext_iff.1 hε (Sum.elim x c)).trans ?_
  simp only [Set.mem_ofPred_eq, Formula.realize_relabel, Sum.comp_elim]
  rfl

/-! ### The additional parameters -/

/-- An imaginary with infinitely many conjugates over the small set `A` has a conjugate over `A`
that does not lie in a given small set. -/
theorem IsMonster.exists_map_notMem (h : L.IsMonster univ.{l, l + 1} 𝕄)
    {A : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)} [Small.{l} A]
    {d : Hyperimaginary.{u, v, l + 1, l} L 𝕄} (hd : d.IsImaginary)
    (hinf : (d.conjugates A).Infinite) (Y : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄))
    [Small.{l} Y] : ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A ∧ d.map σ ∉ Y := by
  classical
  let W : Set 𝕄 := (⋃ e : A, Set.range e.1.rep) ∪ Set.range d.rep
  have hW : ∀ e ∈ A, Set.range e.rep ⊆ W := fun e he =>
    (Set.subset_iUnion (fun e : A => Set.range e.1.rep) ⟨e, he⟩).trans Set.subset_union_left
  -- representatives of the elements of `Y` that lie in the sort of `d`
  let Y' : Set Y := {y | ∃ b, Hyperimaginary.of d.sort b = y.1}
  choose b hb using fun y : Y' => y.2
  let V : Set 𝕄 := ⋃ y : Y', Set.range (b y)
  let r : d.sort.Index → W := fun i => ⟨d.rep i, .inr ⟨i, rfl⟩⟩
  let X : Option Y' → Set (W → 𝕄) := fun o =>
    o.elim {x | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A ∧ ∀ w : W, σ w = x w}
      fun y => ((· ∘ r) ⁻¹' {x | d.sort.rel x (b y)})ᶜ
  obtain ⟨x, hx⟩ : (⋂ o, X o).Nonempty := by
    refine h.isSaturated.iInter_nonempty_of_typeDefinable aleph0_lt_univ.le (A := ↑(W ∪ V))
      (mk_lt_univ _) (lift_mk_lt_lift_univ _) ?_ fun s => ?_
    · rintro (_ | y)
      · exact (h.typeDefinable_setOf_conjugate hW).mono Set.subset_union_left
      · have hy : Set.range (b y) ⊆ W ∪ V :=
          (Set.subset_iUnion (fun y => Set.range (b y)) y).trans Set.subset_union_right
        exact (((hd.definable_rel_right (b y)).mono hy).preimage_comp r).compl.typeDefinable
    · obtain ⟨_, ⟨σ, hσ, rfl⟩, hs⟩ := hinf.exists_notMem_finite
        (s.eraseNone.finite_toSet.image fun y => y.1.1)
      refine ⟨σ ∘ (↑), Set.mem_iInter₂.2 ?_⟩
      rintro (_ | y) hy
      · exact ⟨σ, hσ, fun _ => rfl⟩
      · intro hy'
        refine hs ⟨y, Finset.mem_coe.2 (Finset.mem_eraseNone.2 hy), ?_⟩
        rw [Hyperimaginary.map_eq_of]
        exact (hb y).symm.trans (Hyperimaginary.of_eq_of.2 (d.sort.rel.symm hy'))
  rw [Set.mem_iInter] at hx
  obtain ⟨σ, hσ, hσx⟩ := hx none
  refine ⟨σ, hσ, fun hY => ?_⟩
  let y : Y' := ⟨⟨_, hY⟩, σ ∘ d.rep, (Hyperimaginary.map_eq_of σ d).symm⟩
  refine hx (some y) ?_
  rw [Set.mem_preimage, show x ∘ r = σ ∘ d.rep from funext fun i => (hσx (r i)).symm]
  exact Hyperimaginary.of_eq_of.1 ((Hyperimaginary.map_eq_of σ d).symm.trans (hb y).symm)

/-- **Imaginary parameters may be replaced by representatives.** Suppose that the imaginary `d` has
infinitely many conjugates over `A ∪ E`. Then the members of `E` have representatives such that `d`
still has infinitely many conjugates over `A` and the members of these representatives. They are the
images of the given representatives under an automorphism `τ` over `A ∪ E`. -/
theorem IsMonster.exists_infinite_conjugates (h : L.IsMonster univ.{l, l + 1} 𝕄)
    [Small.{l} L.Symbols] {A E : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)} [Small.{l} A]
    [Small.{l} E] {d : Hyperimaginary.{u, v, l + 1, l} L 𝕄} (hd : d.IsImaginary)
    (hinf : (d.conjugates (A ∪ E)).Infinite) : ∃ τ : 𝕄 ≃[L] 𝕄, FixesAll τ (A ∪ E) ∧
      (d.conjugates (A ∪ Hyperimaginary.ofElem ''
        (τ '' ⋃ e : E, Set.range e.1.rep))).Infinite := by
  -- move `d` over `A ∪ E` out of the set of the imaginaries that are bounded over `A` and the given
  -- representatives
  let D : Set 𝕄 := ⋃ e : E, Set.range e.1.rep
  have := small_setOf_mem_bdd h (A ∪ Hyperimaginary.ofElem '' D) d.sort
  obtain ⟨τ, hτ, hτd⟩ := h.exists_map_notMem hd hinf
    {e ∈ bdd (A ∪ Hyperimaginary.ofElem '' D) | e.sort = d.sort}
  refine ⟨τ.symm, hτ.symm, fun hfin => hτd ⟨?_, rfl⟩⟩
  -- otherwise `d.map τ` has only finitely many conjugates over `A` and `D`
  generalize hO : d.conjugates (A ∪ Hyperimaginary.ofElem '' (τ.symm '' D)) = O at hfin
  have := (hfin.image (Hyperimaginary.map τ)).to_subtype
  refine small_subset.{l} (s := Hyperimaginary.map τ '' O) ?_
  rw [← hO]
  rintro _ ⟨σ, hσ, rfl⟩
  refine ⟨_, ⟨(τ.symm.comp σ).comp τ, ?_, rfl⟩, ?_⟩
  · rw [fixesAll_union] at hτ hσ ⊢
    refine ⟨(hτ.1.symm.comp hσ.1).comp hτ.1, ?_⟩
    rw [fixesAll_image_ofElem_iff] at hσ ⊢
    rintro _ ⟨x, hx, rfl⟩
    rw [Equiv.comp_apply, Equiv.comp_apply, τ.apply_symm_apply, hσ.2 x hx]
  · rw [Hyperimaginary.map_map, Hyperimaginary.map_map]
    refine Hyperimaginary.map_congr fun i => ?_
    rw [Equiv.comp_apply, Equiv.comp_apply, Equiv.comp_apply, Equiv.comp_apply,
      τ.apply_symm_apply]

namespace ImaginaryFormula

variable {ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α}
  {A A' E : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)}

/-- A formula that strongly divides over `A` strongly divides over every larger set over which its
parameter is not algebraic. -/
theorem StronglyDivides.of_infinite (hψ : ψ.StronglyDivides A)
    (hA : ∀ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A' → FixesAll σ A)
    (hinf : (ψ.param.conjugates A').Infinite) : ψ.StronglyDivides A' :=
  let ⟨k, hk⟩ := hψ.2
  ⟨hinf, k, fun σ hσ hinj => hk σ (fun i => hA _ (hσ i)) hinj⟩

/-- Strong dividing over `A` depends only on the automorphisms that fix `A`. -/
theorem StronglyDivides.congr (hψ : ψ.StronglyDivides A)
    (hA : ∀ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A ↔ FixesAll σ A') : ψ.StronglyDivides A' :=
  hψ.of_infinite (fun σ => (hA σ).2) (by simpa only [Hyperimaginary.conjugates, hA] using hψ.1)

/-- **Finitely many parameters suffice.** If a formula strongly divides over `A ∪ D`, where `A` is a
small set of imaginaries and `D` is a small set of elements, then it strongly divides over `A ∪ D₀`
for some finite subset `D₀` of `D`. -/
theorem StronglyDivides.exists_finite (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} A]
    {D : Set 𝕄} [Small.{l} D] (hψ : ψ.StronglyDivides (A ∪ Hyperimaginary.ofElem '' D)) :
    ∃ D₀ ⊆ D, D₀.Finite ∧ ψ.StronglyDivides (A ∪ Hyperimaginary.ofElem '' D₀) := by
  classical
  obtain ⟨hinf, k, hk⟩ := hψ
  by_contra! hno
  -- for every finite set `D₀ ⊆ D` there are automorphisms over `A ∪ D₀` that contradict `hk`
  have hD₀ (D₀ : Set 𝕄) (hD : D₀ ⊆ D) (hfin : D₀.Finite) : ∃ σ : Fin k → 𝕄 ≃[L] 𝕄,
      (∀ i, FixesAll (σ i) A ∧ ∀ x ∈ D₀, σ i x = x) ∧
        (Function.Injective fun i => ψ.param.map (σ i)) ∧
          ∃ a : α → 𝕄, ∀ i, (ψ.map (σ i)).Holds a := by
    by_contra! hno'
    refine hno D₀ hD hfin ⟨hinf.mono ?_, k, fun σ hσ hinj ⟨a, ha⟩ => ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      exact ⟨σ, hσ.mono (Set.union_subset_union_right A (Set.image_mono hD)), rfl⟩
    · obtain ⟨i, hi⟩ := hno' σ (fun i => by
        rw [← fixesAll_image_ofElem_iff, ← fixesAll_union]
        exact hσ i) hinj a
      exact hi (ha i)
  obtain ⟨χ, -, hχ⟩ := ψ.exists_formula
  let W : Set 𝕄 := ((⋃ e : A, Set.range e.1.rep) ∪ D) ∪ Set.range ψ.param.rep
  have hW : ∀ e ∈ A, Set.range e.rep ⊆ W := fun e he =>
    ((Set.subset_iUnion (fun e : A => Set.range e.1.rep) ⟨e, he⟩).trans
      Set.subset_union_left).trans Set.subset_union_left
  let r : ψ.param.sort.Index → W := fun i => ⟨ψ.param.rep i, .inr ⟨i, rfl⟩⟩
  -- the condition that `k` copies of `W` give different conjugates and a common solution
  let Z : Set (Fin k × W → 𝕄) :=
    (⋂ p : {p : Fin k × Fin k // p.1 ≠ p.2}, (· ∘ Sum.elim (fun m => (p.1.1, r m))
      fun m => (p.1.2, r m)) ⁻¹' {x | ψ.param.sort.rel (x ∘ Sum.inl) (x ∘ Sum.inr)}ᶜ) ∩
    {y | ∃ a : α → 𝕄, Sum.elim y a ∈ ⋂ i, (· ∘ Sum.elim Sum.inr fun m => Sum.inl (i, r m)) ⁻¹'
      {v : α ⊕ ψ.param.sort.Index → 𝕄 | χ.Realize v}}
  have hZ : (∅ : Set 𝕄).Definable L Z :=
    (Set.definable_iInter_of_finite fun p => ψ.isImaginary.2.compl.preimage_comp _).inter
      (Set.definable_iInter_of_finite fun i =>
        (Set.empty_definable_iff.2 ⟨χ, rfl⟩).preimage_comp _).exists_tuple
  have hZmem (y : Fin k × W → 𝕄) : y ∈ Z ↔ (∀ i j, i ≠ j →
      ¬ψ.param.sort.rel (fun m => y (i, r m)) fun m => y (j, r m)) ∧
        ∃ a : α → 𝕄, ∀ i, χ.Realize (Sum.elim a fun m => y (i, r m)) := by
    simp only [Z, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, Prod.forall, Set.mem_preimage,
      Set.mem_ofPred_eq, Set.mem_compl_iff, Sum.comp_elim]
    rfl
  let X : Option D → Set (Fin k × W → 𝕄) := fun o =>
    o.elim ((⋂ i, (· ∘ Prod.mk i) ⁻¹' {x | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A ∧ ∀ w : W, σ w = x w}) ∩ Z)
      fun c => ⋂ i, {y | y (i, ⟨c, .inl (.inr c.2)⟩) = c}
  obtain ⟨y, hy⟩ : (⋂ o, X o).Nonempty := by
    refine h.isSaturated.iInter_nonempty_of_typeDefinable aleph0_lt_univ.le (A := W)
      (mk_lt_univ _) (lift_mk_lt_lift_univ _) ?_ fun s => ?_
    · rintro (_ | c)
      · exact (Set.TypeDefinable.iInter fun i =>
          (h.typeDefinable_setOf_conjugate hW).preimage_comp _).inter
            (hZ.mono (Set.empty_subset W)).typeDefinable
      · refine Set.TypeDefinable.iInter fun i => Set.Definable.typeDefinable ?_
        exact (Set.Definable.singleton_of_mem L
          (.inl (.inr c.2) : (c : 𝕄) ∈ W)).preimage_comp fun _ : Fin 1 => (i, _)
    · obtain ⟨σ, hσ, hinj, a, ha⟩ := hD₀ ((↑) '' (s.eraseNone : Set D))
        (by rintro _ ⟨c, -, rfl⟩; exact c.2) (s.eraseNone.finite_toSet.image _)
      refine ⟨fun z => σ z.1 z.2, Set.mem_iInter₂.2 ?_⟩
      rintro (_ | c) hc
      · refine ⟨Set.mem_iInter.2 fun i => ⟨σ i, (hσ i).1, fun _ => rfl⟩, (hZmem _).2
          ⟨fun i j hij hrel => hij (hinj ?_), a, fun i => (hχ _ _).1 (ha i)⟩⟩
        change ψ.param.map (σ i) = ψ.param.map (σ j)
        rw [Hyperimaginary.map_eq_of, Hyperimaginary.map_eq_of, Hyperimaginary.of_eq_of]
        exact hrel
      · exact Set.mem_iInter.2 fun i => (hσ i).2 c ⟨c, Finset.mem_eraseNone.2 hc, rfl⟩
  rw [Set.mem_iInter] at hy
  obtain ⟨hy₁, hy₂⟩ := hy none
  rw [Set.mem_iInter] at hy₁
  choose σ hσ hσy using hy₁
  obtain ⟨hne, a, ha⟩ := (hZmem y).1 hy₂
  have hrep (i : Fin k) : σ i ∘ ψ.param.rep = fun m => y (i, r m) := funext fun m => hσy i (r m)
  refine hk σ (fun i => fixesAll_union.2 ⟨hσ i, fixesAll_image_ofElem_iff.2 fun c hc => ?_⟩)
    (fun i j hij => by_contra fun hne' => hne i j hne' ?_) ⟨a, fun i => (hχ _ _).2 ?_⟩
  · exact (hσy i ⟨c, .inl (.inr hc)⟩).trans (Set.mem_iInter.1 (hy (some ⟨c, hc⟩)) i)
  · have hij : ψ.param.map (σ i) = ψ.param.map (σ j) := hij
    rwa [Hyperimaginary.map_eq_of, Hyperimaginary.map_eq_of, Hyperimaginary.of_eq_of, hrep,
      hrep] at hij
  · rw [hrep]
    exact ha i

/-- **The additional parameters may be taken to be finitely many elements.** If a formula strongly
divides over `A ∪ E`, where `A` and `E` are small sets of hyperimaginaries, then it strongly divides
over `A ∪ D` for some finite set `D` of elements of `𝕄`. -/
theorem StronglyDivides.exists_finite_real (h : L.IsMonster univ.{l, l + 1} 𝕄)
    [Small.{l} L.Symbols] [Small.{l} A] [Small.{l} E] (hψ : ψ.StronglyDivides (A ∪ E)) :
    ∃ D : Set 𝕄, D.Finite ∧ ψ.StronglyDivides (A ∪ Hyperimaginary.ofElem '' D) := by
  obtain ⟨τ, hτ, hinf⟩ := h.exists_infinite_conjugates ψ.isImaginary hψ.1
  have key (σ : 𝕄 ≃[L] 𝕄) (hσ : FixesAll σ (A ∪ Hyperimaginary.ofElem ''
      (τ '' ⋃ e : E, Set.range e.1.rep))) : FixesAll σ (A ∪ E) := by
    rw [fixesAll_union, fixesAll_image_ofElem_iff] at hσ
    refine fixesAll_union.2 ⟨hσ.1, fun e he => ?_⟩
    -- the image under `τ` of the representative of `e` is a representative of `e`
    have he' : e.map τ = e := hτ e (.inr he)
    conv_lhs => rw [← he', Hyperimaginary.map_map]
    refine Eq.trans (Hyperimaginary.map_congr fun i => ?_) he'
    exact hσ.2 _ ⟨_, Set.mem_iUnion.2 ⟨⟨e, he⟩, i, rfl⟩, rfl⟩
  obtain ⟨D, -, hD⟩ := (hψ.of_infinite key hinf).exists_finite h
  exact ⟨D, hD⟩

/-- **The additional parameters may be taken to be real.** A formula thorn-divides over the small
set `A` of imaginaries if and only if it strongly divides over `A ∪ D` for some finite set `D` of
elements of `𝕄`. -/
theorem thornDivides_iff (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} L.Symbols] [Small.{l} A] :
    ψ.ThornDivides A ↔
      ∃ D : Set 𝕄, D.Finite ∧ ψ.StronglyDivides (A ∪ Hyperimaginary.ofElem '' D) := by
  refine ⟨fun ⟨E, hE, _, hψ⟩ => ?_, fun ⟨D, hD, hψ⟩ => ⟨_, hD.image _, ?_, hψ⟩⟩
  · have := hE.to_subtype
    exact hψ.exists_finite_real h
  · rintro _ ⟨x, -, rfl⟩
    exact Hyperimaginary.isImaginary_ofElem x

/-- **Infinitely many additional parameters do not give more.** A formula thorn-divides over the
small set `A` of imaginaries if and only if it strongly divides over `A ∪ E` for some small set `E`
of imaginaries. -/
theorem thornDivides_iff_exists_small (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} L.Symbols]
    [Small.{l} A] : ψ.ThornDivides A ↔ ∃ E : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄),
      Small.{l} E ∧ (∀ e ∈ E, e.IsImaginary) ∧ ψ.StronglyDivides (A ∪ E) := by
  refine ⟨fun ⟨E, hE, hE', hψ⟩ => ?_, fun ⟨E, _, _, hψ⟩ =>
    (thornDivides_iff h).2 (hψ.exists_finite_real h)⟩
  have := hE.to_subtype
  exact ⟨E, inferInstance, hE', hψ⟩

/-- A formula that thorn-divides over a small set `A'` thorn-divides over every subset `A`
of `A'`. -/
theorem ThornDivides.mono (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} L.Symbols] [Small.{l} A']
    (hψ : ψ.ThornDivides A') (hA : A ⊆ A') : ψ.ThornDivides A := by
  obtain ⟨E, hE, _, hψ⟩ := hψ
  have := hE.to_subtype
  have : Small.{l} A := small_subset hA
  refine (thornDivides_iff h).2 (StronglyDivides.exists_finite_real h (E := A' ∪ E) ?_)
  rwa [← Set.union_assoc, Set.union_eq_self_of_subset_left hA]

end ImaginaryFormula

/-! ### First properties of thorn-forking -/

/-- **Monotonicity.** If the type of `a` over `B` thorn-forks over the small set `C`, then the type
of `a` over every set `B' ⊇ B` thorn-forks over every set `C' ⊆ C`. -/
theorem TypeThornForks.mono (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} L.Symbols] {a : α → 𝕄}
    {B B' C C' : Set 𝕄} [Small.{l} C] (ha : L.TypeThornForks a B C) (hB : B ⊆ B') (hC : C' ⊆ C) :
    L.TypeThornForks a B' C' :=
  let ⟨Ψ, hΨ, hdiv, hcov⟩ := ha
  ⟨Ψ, hΨ, fun ψ hψ => (hdiv ψ hψ).mono h (Set.image_mono hC),
    fun σ hσ => hcov σ (hσ.mono (Set.image_mono hB))⟩

/-- **A type thorn-forks if and only if one of its formulas does.** So the definition of
thorn-forking for types agrees with the one of Onshuus. This follows from compactness. -/
theorem typeThornForks_iff_exists_formula (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} α]
    {a : α → 𝕄} {B C : Set 𝕄} [Small.{l} B] : L.TypeThornForks a B C ↔
      ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → 𝕄),
        (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ φ.ThornForks b C := by
  classical
  constructor
  swap
  · rintro ⟨n, φ, b, hb, hab, Ψ, hΨ, hdiv, hcov⟩
    refine ⟨Ψ, hΨ, hdiv, fun σ hσ => hcov _ ?_⟩
    rw [fixesAll_image_ofElem_iff] at hσ
    have hab' : σ ∘ Sum.elim a b = Sum.elim (σ ∘ a) b := by
      rw [Sum.comp_elim, show σ ∘ b = b from funext fun i => hσ _ (hb i)]
    exact hab' ▸ (σ.sameType _ φ).1 hab
  rintro ⟨Ψ, hΨ, hdiv, hcov⟩
  choose χ hχ _ using fun ψ : Ψ => ψ.1.exists_formula
  -- the formulas of the type and the negations of the formulas in `Ψ` are inconsistent
  let X : {Y : Set (α → 𝕄) // B.Definable L Y ∧ a ∈ Y} ⊕ Ψ → Set (α → 𝕄) :=
    Sum.elim Subtype.val fun ψ => {x | (χ ψ).Realize (Sum.elim x ψ.1.param.rep)}ᶜ
  have hempty : ¬(⋂ i, X i).Nonempty := by
    rintro ⟨x, hx⟩
    rw [Set.mem_iInter] at hx
    obtain ⟨σ, hσ, hσx⟩ := (h.sameTypeOver_iff aleph0_lt_univ.le (mk_lt_univ B)
      (lift_mk_lt_lift_univ α)).1 (sameTypeOver_iff_forall_definable.2 fun Y hY =>
        ⟨fun haY => hx (.inl ⟨Y, hY, haY⟩),
          fun hxY => by_contra fun haY => hx (.inl ⟨Yᶜ, hY.compl, haY⟩) hxY⟩)
    obtain ⟨ψ, hψ, hψx⟩ := hcov σ (fixesAll_image_ofElem_iff.2 hσ)
    rw [show σ ∘ a = x from funext hσx] at hψx
    exact hx (.inr ⟨ψ, hψ⟩) ((hχ ⟨ψ, hψ⟩ x).1 hψx)
  have := hΨ.to_subtype
  obtain ⟨s, hs⟩ : ∃ s : Finset _, ¬(⋂ i ∈ s, X i).Nonempty := by
    by_contra! hno
    refine hempty (h.isSaturated.iInter_nonempty_of_typeDefinable aleph0_lt_univ.le
      (A := ↑(B ∪ ⋃ ψ : Ψ, Set.range ψ.1.param.rep)) (mk_lt_univ _) (lift_mk_lt_lift_univ α) ?_ hno)
    rintro (Y | ψ)
    · exact (Y.2.1.mono Set.subset_union_left).typeDefinable
    · have hsub : Set.range ψ.1.param.rep ⊆ B ∪ ⋃ ψ : Ψ, Set.range ψ.1.param.rep :=
        (Set.subset_iUnion (fun ψ : Ψ => Set.range ψ.1.param.rep) ψ).trans Set.subset_union_right
      refine (Set.Definable.compl (Set.Definable.mono ?_ hsub)).typeDefinable
      refine Set.definable_iff_exists_formula_sum.2
        ⟨(χ ψ).relabel (Sum.elim Sum.inr fun i => Sum.inl ⟨ψ.1.param.rep i, i, rfl⟩), ?_⟩
      ext x
      simp only [Set.mem_ofPred_eq, Formula.realize_relabel, Sum.comp_elim]
      rfl
  -- so the conjunction of finitely many formulas of the type implies the disjunction
  obtain ⟨m, c, φ, hc, hφ⟩ := (Set.definable_biInter_finset (fun Y : {Y : Set (α → 𝕄) //
    B.Definable L Y ∧ a ∈ Y} => Y.2.1) s.toLeft).exists_formula_fin
  refine ⟨m, φ, c, hc, (hφ a).2 (Set.mem_iInter₂.2 fun Y _ => Y.2.2), Ψ, hΨ, hdiv,
    fun x hx => ?_⟩
  by_contra! hno
  refine hs ⟨x, Set.mem_iInter₂.2 ?_⟩
  rintro (Y | ψ) hi
  · exact Set.mem_iInter₂.1 ((hφ x).1 hx) Y (Finset.mem_toLeft.2 hi)
  · exact fun hx => hno ψ ψ.2 ((hχ ψ x).2 hx)

/-! ### Examples of thorn-forking -/

/-- **Thorn-forking by an equation.** Let `t(x)` be a term. If the element `t(a)` is fixed by the
automorphisms over `B` and has infinitely many conjugates over `C`, then the type of `a` over `B`
thorn-forks over `C`: it contains the formula `t(x) = t(a)`, which strongly divides over `C`. -/
theorem typeThornForks_of_term {a : α → 𝕄} {B C : Set 𝕄} (t : L.Term α)
    (hB : ∀ σ : 𝕄 ≃[L] 𝕄, (∀ b ∈ B, σ b = b) → σ (t.realize a) = t.realize a)
    (hC : {y | ∃ σ : 𝕄 ≃[L] 𝕄, (∀ c ∈ C, σ c = c) ∧ σ (t.realize a) = y}.Infinite) :
    L.TypeThornForks a B C := by
  -- the formula `t(x) = d`
  let ψ (d : 𝕄) : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α :=
    ⟨.ofElem d, Hyperimaginary.isImaginary_ofElem d,
      (t.relabel Sum.inl).equal (Term.var (Sum.inr PUnit.unit))⟩
  have hψ (d : 𝕄) (x : α → 𝕄) : (ψ d).Holds x ↔ t.realize x = d := by
    have h₁ (b : PUnit → 𝕄) : ((ψ d).formula).Realize (Sum.elim x b) ↔ t.realize x = b ⟨⟩ :=
      Formula.realize_equal.trans (iff_of_eq (congrArg (· = b ⟨⟩) Term.realize_relabel))
    constructor
    · rintro ⟨b, hb, hx⟩
      exact ((h₁ b).1 hx).trans (congrFun (Hyperimaginary.of_eq_of.1 hb) ⟨⟩)
    · exact fun hx => ⟨fun _ => d, rfl, (h₁ _).2 hx⟩
  refine ⟨{ψ (t.realize a)}, Set.finite_singleton _, ?_, fun σ hσ => ⟨_, rfl, (hψ _ _).2 ?_⟩⟩
  · rintro _ rfl
    refine ⟨∅, Set.finite_empty, by simp, ?_, 2, fun σ hσ hinj ⟨x, hx⟩ => ?_⟩
    · rw [Set.union_empty]
      refine (hC.image fun _ _ _ _ e => Hyperimaginary.ofElem_inj.1 e).mono ?_
      rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨σ, fixesAll_image_ofElem_iff.2 hσ, rfl⟩
    · have h₀ := (hψ (σ 0 (t.realize a)) x).1 (hx 0)
      have h₁ := (hψ (σ 1 (t.realize a)) x).1 (hx 1)
      exact zero_ne_one (hinj (congrArg Hyperimaginary.ofElem (h₀.symm.trans h₁)))
  · rw [HomClass.realize_term, hB σ (fixesAll_image_ofElem_iff.1 hσ)]

/-- **An example of thorn-forking.** If a member of the tuple `a` lies in `B` and is not algebraic
over the small set `C`, then the type of `a` over `B` thorn-forks over `C`. -/
theorem typeThornForks_of_mem (h : L.IsMonster univ.{l, l + 1} 𝕄) {a : α → 𝕄} {B C : Set 𝕄}
    [Small.{l} C] {i : α} (hB : a i ∈ B) (hC : a i ∉ L.acl 𝕄 C) : L.TypeThornForks a B C :=
  typeThornForks_of_term (.var i) (fun _ hσ => hσ _ hB)
    (mt (h.mem_acl_iff_finite_orbit aleph0_lt_univ.le (mk_lt_univ C)).2 hC)

/-- **There is thorn-forking in every theory with infinite models.** Let `𝕄` be an infinite monster
model, where the language is small. Then there is an element `a` such that the type of `a` over
`{a}` thorn-forks over the empty set. -/
theorem exists_typeThornForks (h : L.IsMonster univ.{l, l + 1} 𝕄) [Infinite 𝕄]
    [Small.{l} L.Symbols] : ∃ a : 𝕄, L.TypeThornForks (fun _ : Fin 1 => a) {a} ∅ := by
  obtain ⟨a, ha⟩ : ∃ a : 𝕄, a ∉ L.acl 𝕄 ∅ := by
    by_contra! hno
    refine (h.isSaturated.le_mk aleph0_lt_univ.le).not_gt ?_
    rw [← mk_univ, ← Set.eq_univ_of_forall hno]
    exact mk_acl_lt aleph0_lt_univ (lift_mk_lt_lift_univ L.Symbols) (mk_lt_univ _)
  exact ⟨a, typeThornForks_of_mem h (i := 0) rfl ha⟩

/-! ### Thorn-forking and forking -/

/-- A formula that strongly divides over a set `A` that contains the elements of `C` divides over
`C`. Here the formula with the imaginary parameter is written as a formula `χ(x; b)` with real
parameters. -/
theorem ImaginaryFormula.StronglyDivides.exists_divides {ψ : ImaginaryFormula.{u, v, l, u₁} L 𝕄 α}
    {A : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)} {C : Set 𝕄} (hψ : ψ.StronglyDivides A)
    (hC : Hyperimaginary.ofElem '' C ⊆ A) :
    ∃ (n : ℕ) (χ : L.Formula (α ⊕ Fin n)) (b : Fin n → 𝕄), χ.Divides b C ∧
      ∀ a : α → 𝕄, ψ.Holds a ↔ χ.Realize (Sum.elim a b) := by
  obtain ⟨hinf, k, hk⟩ := hψ
  obtain ⟨χ, hχ, hχ'⟩ := ψ.exists_formula
  have := ψ.isImaginary.1
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ψ.param.sort.Index
  have he (a : α → 𝕄) (c : ψ.param.sort.Index → 𝕄) :
      (χ.relabel (Sum.map id e)).Realize (Sum.elim a (c ∘ e.symm)) ↔ χ.Realize (Sum.elim a c) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc, e.symm_comp_self]
    rfl
  let c := hinf.natEmbedding
  choose σ hσ hσc using fun n => (c n).2
  refine ⟨n, χ.relabel (Sum.map id e), ψ.param.rep ∘ e.symm,
    Formula.divides_of_forall_sameTypeOver k (fun i => (σ i ∘ ψ.param.rep) ∘ e.symm)
      (fun i => ?_) ?_, fun a => (hχ a).trans (he a _).symm⟩
  · exact ((σ i).sameTypeOver (fixesAll_image_ofElem_iff.1 ((hσ i).mono hC)) _).symm
  · rintro s hs ⟨a, ha⟩
    let f : Fin k → ℕ := s.orderEmbOfFin hs
    refine hk (fun i => σ (f i)) (fun i => hσ _) (fun i j hij => ?_)
      ⟨a, fun i => (hχ' _ _).2 ((he _ _).1 (ha _ (s.orderEmbOfFin_mem hs i)))⟩
    exact (s.orderEmbOfFin hs).injective (c.injective (Subtype.ext ((hσc _).symm.trans
      (hij.trans (hσc _)))))

/-- **A type that thorn-forks also forks.** -/
theorem TypeThornForks.typeForks (h : L.IsMonster univ.{l, l + 1} 𝕄) [Small.{l} α] {a : α → 𝕄}
    {B C : Set 𝕄} [Small.{l} B] (ha : L.TypeThornForks a B C) : L.TypeForks a B C := by
  obtain ⟨m, φ, c, hc, hφ, Ψ, hΨ, hdiv, hcov⟩ := (typeThornForks_iff_exists_formula h).1 ha
  have hdiv' (ψ : Ψ) := let ⟨_, _, _, hE⟩ := hdiv ψ ψ.2; hE.exists_divides Set.subset_union_left
  choose n χ b hχ hχb using hdiv'
  have := hΨ.to_subtype
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin Ψ
  refine ⟨m, φ, c, hc, hφ, Formula.forks_of_forall_exists (fun i => χ (e.symm i))
    (fun i => b (e.symm i)) (fun i => hχ _) fun x hx => ?_⟩
  obtain ⟨ψ, hψ, hψx⟩ := hcov x hx
  exact ⟨e ⟨ψ, hψ⟩, by rw [e.symm_apply_apply]; exact (hχb ⟨ψ, hψ⟩ x).1 hψx⟩

end FirstOrder.Language
