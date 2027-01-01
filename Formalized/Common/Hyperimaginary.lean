module

public import Formalized.Common.Monster.Types
public import Mathlib.Logic.Small.Set

/-!
# Hyperimaginaries

Let `M` be a structure. A *hyperimaginary* is the class of a tuple of elements of `M` modulo an
equivalence relation that is type-definable without parameters. The tuple may be infinite. An
*imaginary* is the class of a finite tuple modulo a definable equivalence relation. We think of `M`
as a monster model. The automorphisms of `M` act on the hyperimaginaries, and all notions of this
file are defined by means of this action:

* `FirstOrder.Language.HyperSort`, `FirstOrder.Language.Hyperimaginary`,
  `FirstOrder.Language.Hyperimaginary.IsImaginary`: hyperimaginaries and imaginaries;
* `FirstOrder.Language.Hyperimaginary.IsEliminable`,
  `FirstOrder.Language.EliminatesHyperimaginaries`: a hyperimaginary is eliminable if it is
  interdefinable with a sequence of imaginaries, that is, if the same automorphisms fix them;
* `FirstOrder.Language.bdd`: the bounded closure of a set `A` of hyperimaginaries; it consists of
  the hyperimaginaries that have only a small number of conjugates over `A`;
* `FirstOrder.Language.IndiscernibleOver`, `FirstOrder.Language.NotDivides`,
  `FirstOrder.Language.Independent`: indiscernible sequences, dividing and independence (nonforking)
  for sets of hyperimaginaries;
* `FirstOrder.Language.IsOneBased`: any two small sets `A` and `B` of hyperimaginaries are
  independent over the intersection of their bounded closures;
* `FirstOrder.Language.Theory.EliminatesHyperimaginaries`,
  `FirstOrder.Language.Theory.IsOneBased`: the monster models of a theory have these properties.

**Small sets.** The tuples are indexed by types in a universe `Type l`, and "small" means "in
bijection with a type in `Type l`" (`Small.{l}`). The monster models lie in `Type (l + 1)`; they are
saturated and strongly homogeneous for the cardinal `Cardinal.univ.{l, l + 1}`, which is the number
of cardinals in the universe `Type l`. This is an inaccessible cardinal, so the usual convention
that all parameter sets are smaller than the monster model is `Small.{l}`. A set of the form `bdd A`
is not small, because there are hyperimaginaries of tuples of any length. But if `A` and the
language are small, then every subset of `bdd A`, for example `bdd A ∩ bdd B`, is interdefinable
with a small set. This is the theorem `FirstOrder.Language.exists_small_fixesAll_iff` in
`Formalized.Common.Hyperimaginary.Small`; for `bdd A` see also E. Casanovas, *Stable and simple
theories (Lecture notes)*, 2007, Proposition 15.14. So one can speak about types over such sets.

**Independence.** Let `A`, `B` and `S` be sets of hyperimaginaries, where `S` is small or
interdefinable with a small set. In a monster model two small families have the same type over `S`
if and only if some automorphism over `S` maps one to the other. The type of `A` over `S ∪ B` does
not divide over `S` if for each sequence `B = B₀, B₁, …` that is indiscernible over `S` there is
`A'` such that `A', Bₙ` has the same type over `S` as `A, B`, for all `n`. It does not fork over `S`
if it has, for each small set `B' ⊇ B`, an extension to a type over `S ∪ B'` that does not divide
over `S`.

If `A` is a small set of elements, then this is the textbook definition of nonforking, in every
theory: the type does not imply a disjunction of finitely many formulas each of which divides over
`S`. This is the theorem `FirstOrder.Language.IsMonster.independent_iff_not_forksOver` in
`Formalized.Common.Hyperimaginary.Forking`. If `A` is a set of hyperimaginaries, then definitions by
means of representatives of its members may differ from the definition used here in theories that
are not simple. In simple theories they agree with it, because there forking and dividing are the
same.
-/

@[expose] public section

universe u v w l u₁

open Cardinal

/-- Small families have fewer elements than the monster models. -/
theorem Cardinal.lift_mk_lt_lift_univ (ι : Type u₁) [Small.{l} ι] :
    lift.{l + 1} #ι < lift.{u₁} univ.{l, l + 1} := by
  rw [lift_univ, ← small_iff_lift_mk_lt_univ]
  infer_instance

/-- "Small" means "fewer than `κ` elements", where `κ` is the cardinal for which the monster models
are saturated and homogeneous. -/
theorem Cardinal.small_iff_mk_lt_univ {ι : Type (l + 1)} :
    Small.{l} ι ↔ #ι < univ.{l, l + 1} := by
  rw [small_iff_lift_mk_lt_univ, lift_id]

/-- Small sets have fewer elements than the monster models. -/
theorem Cardinal.mk_lt_univ (ι : Type (l + 1)) [Small.{l} ι] : #ι < univ.{l, l + 1} :=
  small_iff_mk_lt_univ.1 inferInstance

namespace FirstOrder.Language

section Definitions

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- A sort of hyperimaginaries: an index type for the tuples, and an equivalence relation on the
tuples that is type-definable without parameters. -/
structure HyperSort where
  /-- The tuples are indexed by this type. -/
  Index : Type l
  /-- The equivalence relation. -/
  rel : Setoid (Index → M)
  /-- The equivalence relation is type-definable without parameters. -/
  typeDefinable : (∅ : Set M).TypeDefinable L
    {x : Index ⊕ Index → M | rel (x ∘ Sum.inl) (x ∘ Sum.inr)}

/-- A **hyperimaginary** is the class of a tuple of elements of `M` modulo an equivalence relation
that is type-definable without parameters. -/
structure Hyperimaginary where
  /-- The equivalence relation. -/
  sort : HyperSort.{u, v, w, l} L M
  /-- The class. -/
  cls : Quotient sort.rel

end Definitions

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

theorem HyperSort.rel_comp_iff (S : HyperSort L M) (σ : M ≃[L] M) {x y : S.Index → M} :
    S.rel (σ ∘ x) (σ ∘ y) ↔ S.rel x y := by
  have := S.typeDefinable.equiv_comp_mem_iff σ (by simp) (Sum.elim x y)
  rwa [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Sum.comp_elim, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Sum.elim_comp_inl, Sum.elim_comp_inr] at this

namespace Hyperimaginary

/-- The class of the tuple `x`. -/
def of (S : HyperSort L M) (x : S.Index → M) : Hyperimaginary L M := ⟨S, Quotient.mk _ x⟩

theorem of_eq_of {S : HyperSort L M} {x y : S.Index → M} : of S x = of S y ↔ S.rel x y := by
  refine ⟨fun h => Quotient.exact (s := S.rel) ?_, fun h => ?_⟩
  · simpa [of] using h
  · exact congrArg (Hyperimaginary.mk S) (Quotient.sound (s := S.rel) h)

/-- A representative of the class. -/
noncomputable def rep (e : Hyperimaginary L M) : e.sort.Index → M := e.cls.out

theorem of_rep (e : Hyperimaginary L M) : of e.sort e.rep = e :=
  congrArg (Hyperimaginary.mk e.sort) (Quotient.out_eq e.cls)

/-- The image of a hyperimaginary under an automorphism. -/
def map (σ : M ≃[L] M) (e : Hyperimaginary L M) : Hyperimaginary L M :=
  ⟨e.sort, Quotient.map' (σ ∘ ·) (fun _ _ h => (e.sort.rel_comp_iff σ).2 h) e.cls⟩

@[simp]
theorem sort_map (σ : M ≃[L] M) (e : Hyperimaginary L M) : (e.map σ).sort = e.sort := rfl

theorem map_of (σ : M ≃[L] M) (S : HyperSort L M) (x : S.Index → M) :
    (of S x).map σ = of S (σ ∘ x) := rfl

theorem map_eq_of (σ : M ≃[L] M) (e : Hyperimaginary L M) :
    e.map σ = of e.sort (σ ∘ e.rep) := by
  conv_lhs => rw [← e.of_rep]
  rfl

/-- Two automorphisms that agree on a representative have the same effect. -/
theorem map_congr {σ τ : M ≃[L] M} {e : Hyperimaginary L M} (h : ∀ i, σ (e.rep i) = τ (e.rep i)) :
    e.map σ = e.map τ := by
  rw [map_eq_of, map_eq_of, show σ ∘ e.rep = τ ∘ e.rep from funext h]

theorem map_eq_self_iff {σ : M ≃[L] M} {e : Hyperimaginary L M} :
    e.map σ = e ↔ e.sort.rel (σ ∘ e.rep) e.rep := by
  rw [← of_eq_of, ← map_eq_of, of_rep]

@[simp]
theorem map_refl (e : Hyperimaginary L M) : e.map (Equiv.refl L M) = e := by
  rw [map_eq_of]
  exact e.of_rep

theorem map_map (σ τ : M ≃[L] M) (e : Hyperimaginary L M) :
    (e.map σ).map τ = e.map (τ.comp σ) := by
  rw [map_eq_of σ, map_eq_of (τ.comp σ), map_of]
  rfl

@[simp]
theorem map_symm_map (σ : M ≃[L] M) (e : Hyperimaginary L M) : (e.map σ).map σ.symm = e := by
  rw [map_map]
  conv_rhs => rw [← map_refl e]
  exact map_congr fun i => σ.symm_apply_apply _

@[simp]
theorem map_map_symm (σ : M ≃[L] M) (e : Hyperimaginary L M) : (e.map σ.symm).map σ = e := by
  rw [map_map]
  conv_rhs => rw [← map_refl e]
  exact map_congr fun i => σ.apply_symm_apply _

theorem map_injective (σ : M ≃[L] M) : Function.Injective (map σ) :=
  Function.LeftInverse.injective (g := map σ.symm) (map_symm_map σ)

theorem map_symm_eq_iff {σ : M ≃[L] M} {e e' : Hyperimaginary L M} :
    e.map σ.symm = e' ↔ e = e'.map σ :=
  ⟨fun h => by rw [← h, map_map_symm], fun h => by rw [h, map_symm_map]⟩

/-- An **imaginary** is the class of a finite tuple modulo an equivalence relation that is definable
without parameters. -/
def IsImaginary (e : Hyperimaginary L M) : Prop :=
  Finite e.sort.Index ∧ (∅ : Set M).Definable L
    {x : e.sort.Index ⊕ e.sort.Index → M | e.sort.rel (x ∘ Sum.inl) (x ∘ Sum.inr)}

/-! ### Elements as imaginaries -/

theorem definable_bot : (∅ : Set M).Definable L {x : PUnit.{l + 1} ⊕ PUnit.{l + 1} → M |
    (⊥ : Setoid (PUnit.{l + 1} → M)) (x ∘ Sum.inl) (x ∘ Sum.inr)} := by
  rw [Set.empty_definable_iff]
  refine ⟨(Term.var (Sum.inl PUnit.unit)).equal (Term.var (Sum.inr PUnit.unit)), ?_⟩
  ext x
  refine Iff.trans ?_ (Formula.realize_equal ..).symm
  exact ⟨fun h => congrFun h PUnit.unit, fun h => funext fun _ => h⟩

variable (L M) in
/-- The sort of the elements of `M`: tuples of length one modulo equality. -/
def elemSort : HyperSort.{u, v, w, l} L M where
  Index := PUnit
  rel := ⊥
  typeDefinable := definable_bot.typeDefinable

/-- An element of `M` as an imaginary. -/
def ofElem (x : M) : Hyperimaginary.{u, v, w, l} L M := of (elemSort L M) fun _ => x

theorem ofElem_inj {x y : M} : (ofElem x : Hyperimaginary.{u, v, w, l} L M) = ofElem y ↔ x = y :=
  of_eq_of.trans ⟨fun h => congrFun h PUnit.unit, fun h => h ▸ rfl⟩

@[simp]
theorem map_ofElem (σ : M ≃[L] M) (x : M) :
    (ofElem x : Hyperimaginary.{u, v, w, l} L M).map σ = ofElem (σ x) := rfl

/-- Elements are imaginaries. In particular there are imaginaries, if `M` is not empty. -/
theorem isImaginary_ofElem (x : M) : (ofElem x : Hyperimaginary.{u, v, w, l} L M).IsImaginary :=
  ⟨inferInstanceAs (Finite PUnit), definable_bot⟩

end Hyperimaginary

/-! ### Elimination of hyperimaginaries -/

/-- The hyperimaginary `e` is **eliminable** if it is interdefinable with a sequence `s` of
imaginaries: an automorphism fixes `e` if and only if it fixes all members of `s`. The index types
of the sequences lie in the same universe as those of the hyperimaginaries. -/
def Hyperimaginary.IsEliminable (e : Hyperimaginary.{u, v, w, l} L M) : Prop :=
  ∃ (I : Type l) (s : I → Hyperimaginary.{u, v, w, l} L M),
    (∀ i, (s i).IsImaginary) ∧ ∀ σ : M ≃[L] M, e.map σ = e ↔ ∀ i, (s i).map σ = s i

/-- Imaginaries are eliminable. -/
theorem Hyperimaginary.IsImaginary.isEliminable {e : Hyperimaginary.{u, v, w, l} L M}
    (he : e.IsImaginary) : e.IsEliminable :=
  ⟨PUnit, fun _ => e, fun _ => he, fun _ => ⟨fun h _ => h, fun h => h PUnit.unit⟩⟩

variable (L M) in
/-- `M` **eliminates hyperimaginaries** if all its hyperimaginaries are eliminable. -/
def EliminatesHyperimaginaries : Prop := ∀ e : Hyperimaginary.{u, v, w, l} L M, e.IsEliminable

/-! ### Automorphisms over a set of hyperimaginaries -/

/-- The automorphism `σ` fixes each member of the set `A` of hyperimaginaries. -/
def FixesAll (σ : M ≃[L] M) (A : Set (Hyperimaginary.{u, v, w, l} L M)) : Prop :=
  ∀ e ∈ A, e.map σ = e

section FixesAll

variable {A B : Set (Hyperimaginary.{u, v, w, l} L M)} {σ τ : M ≃[L] M}

variable (A) in
theorem fixesAll_refl : FixesAll (Equiv.refl L M) A := fun e _ => e.map_refl

theorem FixesAll.mono (h : FixesAll σ B) (hAB : A ⊆ B) : FixesAll σ A := fun e he => h e (hAB he)

theorem FixesAll.comp (hτ : FixesAll τ A) (hσ : FixesAll σ A) : FixesAll (τ.comp σ) A :=
  fun e he => by rw [← Hyperimaginary.map_map, hσ e he, hτ e he]

theorem FixesAll.symm (hσ : FixesAll σ A) : FixesAll σ.symm A := fun e he =>
  Hyperimaginary.map_symm_eq_iff.2 (hσ e he).symm

theorem fixesAll_union : FixesAll σ (A ∪ B) ↔ FixesAll σ A ∧ FixesAll σ B := Set.forall_mem_union

end FixesAll

/-! ### Bounded closure and independence -/

/-- The **bounded closure** of the set `A` of hyperimaginaries: all hyperimaginaries that have only
a small number of conjugates over `A`. -/
def bdd (A : Set (Hyperimaginary.{u, v, w, l} L M)) : Set (Hyperimaginary.{u, v, w, l} L M) :=
  {e | Small.{l} {e' | ∃ σ : M ≃[L] M, FixesAll σ A ∧ e.map σ = e'}}

theorem subset_bdd (A : Set (Hyperimaginary.{u, v, w, l} L M)) : A ⊆ bdd A := fun e he => by
  have : {e' | ∃ σ : M ≃[L] M, FixesAll σ A ∧ e.map σ = e'} ⊆ {e} := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact hσ e he
  exact small_subset this

/-- The sequence `b` of families of hyperimaginaries is **indiscernible** over `S`: any two finite
subsequences of the same length are conjugate under an automorphism over `S`. -/
def IndiscernibleOver (S : Set (Hyperimaginary.{u, v, w, l} L M)) {J : Type*}
    (b : ℕ → J → Hyperimaginary.{u, v, w, l} L M) : Prop :=
  ∀ (n : ℕ) (i j : Fin n ↪o ℕ),
    ∃ σ : M ≃[L] M, FixesAll σ S ∧ ∀ m x, (b (i m) x).map σ = b (j m) x

/-- The type of `A` over `S ∪ B` **does not divide** over `S`: for each sequence `b` that is
indiscernible over `S` and starts with `B` there is a set `A'` such that `A'` together with any
member of the sequence has the same type over `S` as `A` together with `B`. Here the automorphism
`τ n` maps `A` to `A'` and `B` to the `n`-th member of the sequence. -/
def NotDivides (A S B : Set (Hyperimaginary.{u, v, w, l} L M)) : Prop :=
  ∀ b : ℕ → B → Hyperimaginary.{u, v, w, l} L M, (∀ e, b 0 e = e) → IndiscernibleOver S b →
    ∃ τ : ℕ → M ≃[L] M, ∀ n, FixesAll (τ n) S ∧ (∀ e : B, e.1.map (τ n) = b n e) ∧
      ∀ e ∈ A, e.map (τ n) = e.map (τ 0)

/-- `A` and `B` are **independent** over `S`: the type of `A` over `S ∪ B` does not fork over `S`.
This means that for each small set `B' ⊇ B` there is a set with the same type over `S ∪ B` as `A`
whose type over `S ∪ B'` does not divide over `S`. -/
def Independent (A S B : Set (Hyperimaginary.{u, v, w, l} L M)) : Prop :=
  ∀ B' : Set (Hyperimaginary.{u, v, w, l} L M), Small.{l} B' → B ⊆ B' →
    ∃ σ : M ≃[L] M, FixesAll σ (S ∪ B) ∧ NotDivides (Hyperimaginary.map σ '' A) S B'

variable (L M) in
/-- `M` is **1-based**: any two small sets `A` and `B` of hyperimaginaries are independent over the
intersection of their bounded closures. -/
def IsOneBased : Prop :=
  ∀ A B : Set (Hyperimaginary.{u, v, w, l} L M), Small.{l} A → Small.{l} B →
    Independent A (bdd A ∩ bdd B) B

/-! ### Theories -/

/-- The theory `T` **eliminates hyperimaginaries** if this is true for its monster models. -/
def Theory.EliminatesHyperimaginaries (T : L.Theory) : Prop :=
  ∀ 𝕄 : Theory.ModelType.{u, v, max u v + 1} T,
    L.IsMonster univ.{max u v, max u v + 1} 𝕄 →
      FirstOrder.Language.EliminatesHyperimaginaries.{u, v, max u v + 1, max u v} L 𝕄

/-- The theory `T` is **1-based** if this is true for its monster models. This notion is used for
simple theories. -/
def Theory.IsOneBased (T : L.Theory) : Prop :=
  ∀ 𝕄 : Theory.ModelType.{u, v, max u v + 1} T,
    L.IsMonster univ.{max u v, max u v + 1} 𝕄 →
      FirstOrder.Language.IsOneBased.{u, v, max u v + 1, max u v} L 𝕄

/-- Every theory with an infinite model has an infinite monster model of the kind that is used in
the last two definitions. -/
theorem Theory.exists_isMonster_univ {T : L.Theory} (M : T.ModelType.{u, v, max u v}) [Infinite M] :
    ∃ 𝕄 : Theory.ModelType.{u, v, max u v + 1} T, Infinite 𝕄 ∧
      L.IsMonster univ.{max u v, max u v + 1} 𝕄 :=
  Theory.exists_infinite_isMonster.{u, v, max u v, max u v + 1} M _

end FirstOrder.Language
