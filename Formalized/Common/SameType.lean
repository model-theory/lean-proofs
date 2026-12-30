module

public import Mathlib.ModelTheory.ElementaryMaps

/-!
# Families with the same type

Two families `a : ι → M` and `b : ι → N` of elements of `L`-structures have the same type if they
satisfy the same formulas: `FirstOrder.Language.SameType`. The index type is arbitrary, and the two
structures may be different. In other words, `a i ↦ b i` is a partial elementary map.

* `FirstOrder.Language.SameType.comp`: the relation is kept when both families are reindexed.
* `FirstOrder.Language.SameType.of_finset`: it can be tested on finite subfamilies.
* `FirstOrder.Language.ElementaryEmbedding.sameType`: an elementary embedding, and in particular an
  isomorphism, preserves the type of a family.
* `FirstOrder.Language.SameType.exists_equiv`: if two families with the same type enumerate the
  structures `M` and `N`, then `a i ↦ b i` is an isomorphism.
-/

@[expose] public section

universe u v

namespace FirstOrder.Language

variable {L : Language.{u, v}} {ι ι' : Type*} {M N P : Type*} [L.Structure M] [L.Structure N]
  [L.Structure P]

variable (L) in
/-- Two families `a` and `b` of elements of `L`-structures, indexed by the same type, **have the
same type** if they satisfy the same formulas. -/
def SameType (a : ι → M) (b : ι → N) : Prop :=
  ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b

/-- An elementary embedding preserves the type of a family. -/
theorem ElementaryEmbedding.sameType (f : M ↪ₑ[L] N) (a : ι → M) : L.SameType a (f ∘ a) :=
  fun φ => (f.map_formula φ a).symm

/-- An isomorphism preserves the type of a family. -/
theorem Equiv.sameType (f : M ≃[L] N) (a : ι → M) : L.SameType a (f ∘ a) :=
  f.toElementaryEmbedding.sameType a

namespace SameType

variable {a : ι → M} {b : ι → N} {c : ι → P}

theorem refl (a : ι → M) : L.SameType a a := fun _ => Iff.rfl

theorem symm (h : L.SameType a b) : L.SameType b a := fun φ => (h φ).symm

theorem trans (h : L.SameType a b) (h' : L.SameType b c) : L.SameType a c :=
  fun φ => (h φ).trans (h' φ)

/-- Families with the same type still have the same type after both are reindexed. -/
theorem comp (h : L.SameType a b) (f : ι' → ι) : L.SameType (a ∘ f) (b ∘ f) := fun φ => by
  simpa only [Formula.realize_relabel] using h (φ.relabel f)

theorem eq_iff (h : L.SameType a b) {i j : ι} : a i = a j ↔ b i = b j := by
  simpa using h ((Term.var i).equal (Term.var j))

/-- It suffices that each formula satisfied by `a` is satisfied by `b`. -/
theorem of_forall_imp (h : ∀ φ : L.Formula ι, φ.Realize a → φ.Realize b) : L.SameType a b :=
  fun φ => ⟨h φ, fun hb => by_contra fun ha =>
    Formula.realize_not.1 (h φ.not (Formula.realize_not.2 ha)) hb⟩

/-- Two families have the same type if this is true for all finite subfamilies. -/
theorem of_finset (h : ∀ s : Finset ι, L.SameType (fun i : s => a i) fun i : s => b i) :
    L.SameType a b := by
  classical
  intro φ
  have h₁ := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
    (v := fun i : φ.freeVarFinset => a i) (xs := default) a fun _ => rfl
  have h₂ := BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
    (v := fun i : φ.freeVarFinset => b i) (xs := default) b fun _ => rfl
  exact h₁.symm.trans ((h _ (φ.restrictFreeVar id)).trans h₂)

/-- If `a` and `b` have the same type and a finite set of formulas with parameters `a` is satisfied
by some finite tuple, then the same formulas with parameters `b` are satisfied by some tuple. -/
theorem exists_forall_realize_sumElim (h : L.SameType a b) {α : Type*} [Finite α]
    (s : Finset (L.Formula (ι ⊕ α))) {x : α → M} (hx : ∀ φ ∈ s, φ.Realize (Sum.elim a x)) :
    ∃ y : α → N, ∀ φ ∈ s, φ.Realize (Sum.elim b y) := by
  have := (h ((Formula.iInf fun φ : s => (φ : L.Formula (ι ⊕ α))).iExs α)).1
    (by simpa using ⟨x, hx⟩)
  simpa using this

/-- If `a` and `b` have the same type and enumerate the structures `M` and `N`, then the map
`a i ↦ b i` is an isomorphism from `M` to `N`. -/
theorem exists_equiv (h : L.SameType a b) (ha : Function.Surjective a)
    (hb : Function.Surjective b) : ∃ e : M ≃[L] N, ∀ i, e (a i) = b i := by
  choose g hg using ha
  have key : ∀ i, b (g (a i)) = b i := fun i => h.eq_iff.1 (hg (a i))
  have h' : L.SameType (id : M → M) (b ∘ g) := by
    have := h.comp g
    rwa [show a ∘ g = id from funext hg] at this
  let f : M ↪ₑ[L] N := ⟨b ∘ g, fun n φ x => by simpa using (h'.comp x φ).symm⟩
  have hf : Function.Surjective f := fun y => (hb y).imp' a fun i hi => (key i).trans hi
  exact ⟨⟨Equiv.ofBijective f ⟨f.injective, hf⟩, f.map_fun, f.map_rel⟩, key⟩

end SameType

end FirstOrder.Language
