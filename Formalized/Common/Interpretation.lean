module

public import Formalized.Common.UniformlyDefinableOver
public import Mathlib.Order.SetNotation

/-!
# Interpretations

An *interpretation* of an `L'`-structure `N` in an `L`-structure `M` represents the elements of `N`
by tuples from `M`. The set of the representing tuples is definable in `M`, and so are the relations
between tuples that correspond to the equality and to the symbols of `L'` in `N`. Then every formula
of `L'` can be translated: the corresponding relation between representing tuples is definable
in `M`.

Here we consider a family of such interpretations at once, for structures `N i` and `M i` with
`i ∈ I`, that are given by the same formulas with parameters `c i` in `M i`. The case of a single
interpretation is the case where `I` has one element.

* `FirstOrder.Language.UniformInterpretation`: a uniform family of interpretations.
* `FirstOrder.Language.UniformInterpretation.exists_formula`: **the translation of formulas.** For
  every formula `ψ` of `L'` there is a formula `θ` of `L` that expresses `ψ` in all structures of
  the family.

See W. Hodges, *Model theory*, Cambridge University Press 1993, Section 5.3.
-/

@[expose] public section

universe u v u' v' w w'

open Set

namespace FirstOrder.Language

open Structure

/-- **A uniform family of interpretations** of the `L'`-structures `N i` in the `L`-structures
`M i`, with the parameters `c i`. The elements of `N i` are represented by the `κ`-tuples in the
set `domain i`, by means of the map `proj i`. The set `domain i`, the equality of `N i` and the
functions and relations of `N i` are definable in `M i`, by formulas with the parameters `c i` that
do not depend on `i`. -/
structure UniformInterpretation (L : Language.{u, v}) (L' : Language.{u', v'}) {I : Type*}
    {M : I → Type w} [∀ i, L.Structure (M i)] {π : Type*} (c : ∀ i, π → M i) (N : I → Type w')
    [∀ i, L'.Structure (N i)] (κ : Type*) where
  /-- The set of the tuples that represent the elements of `N i`. -/
  domain : ∀ i, Set (κ → M i)
  /-- The element that is represented by a tuple. The values outside of `domain i` do not matter. -/
  proj : ∀ i, (κ → M i) → N i
  /-- Every element is represented by a tuple. -/
  surjOn : ∀ i, SurjOn (proj i) (domain i) univ
  /-- The set of the representing tuples is definable. -/
  definable_domain : L.UniformlyDefinableOver c fun i (x : κ → M i) => x ∈ domain i
  /-- It is a definable relation that two tuples represent the same element. -/
  definable_eq : L.UniformlyDefinableOver c fun i (x : κ ⊕ κ → M i) =>
    (x ∘ Sum.inl ∈ domain i ∧ x ∘ Sum.inr ∈ domain i) ∧ proj i (x ∘ Sum.inl) = proj i (x ∘ Sum.inr)
  /-- The functions of `N i` have definable graphs. -/
  definable_fun : ∀ {n : ℕ} (f : L'.Functions n),
    L.UniformlyDefinableOver c fun i (x : (Fin n × κ) ⊕ κ → M i) =>
      ((∀ j, (fun k => x (Sum.inl (j, k))) ∈ domain i) ∧ x ∘ Sum.inr ∈ domain i) ∧
        funMap f (fun j => proj i fun k => x (Sum.inl (j, k))) = proj i (x ∘ Sum.inr)
  /-- The relations of `N i` are definable. -/
  definable_rel : ∀ {n : ℕ} (R : L'.Relations n),
    L.UniformlyDefinableOver c fun i (x : Fin n × κ → M i) =>
      (∀ j, (fun k => x (j, k)) ∈ domain i) ∧ RelMap R fun j => proj i fun k => x (j, k)

namespace UniformInterpretation

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {I : Type*} {M : I → Type w}
  [∀ i, L.Structure (M i)] {π : Type*} {c : ∀ i, π → M i} {N : I → Type w'}
  [∀ i, L'.Structure (N i)] {κ α β : Type*} (D : UniformInterpretation L L' c N κ)

/-- Every element is represented by a tuple. -/
theorem exists_proj_eq {i : I} (y : N i) : ∃ x ∈ D.domain i, D.proj i x = y :=
  D.surjOn i (mem_univ y)

variable [Finite κ]

/-- The relation between representing tuples that corresponds to the graph of a term of `L'` is
definable. -/
theorem exists_definable_term (t : L'.Term β) :
    ∃ P : ∀ i, ((β × κ) ⊕ κ → M i) → Prop, L.UniformlyDefinableOver c P ∧
      ∀ i (x : β → κ → M i) (y : κ → M i), (∀ b, x b ∈ D.domain i) → y ∈ D.domain i →
        (P i (Sum.elim (fun p => x p.1 p.2) y) ↔
          t.realize (fun b => D.proj i (x b)) = D.proj i y) := by
  induction t with
  | var b =>
    refine ⟨_, D.definable_eq.relabel (Sum.map (Prod.mk b) id), fun i x y hx hy => ?_⟩
    exact ⟨fun h => h.2, fun h => ⟨⟨hx b, hy⟩, h⟩⟩
  | @func n f ts ih =>
    choose P hP hP' using ih
    refine ⟨_, UniformlyDefinableOver.exists_tuple
      ((UniformlyDefinableOver.forall_finite fun j =>
        (D.definable_domain.relabel fun k => Sum.inr (j, k)).and
          ((hP j).relabel (Sum.elim (Sum.inl ∘ Sum.inl) fun k => Sum.inr (j, k)))).and
        ((D.definable_fun f).relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)))),
      fun i x y hx hy => ?_⟩
    have key (z : Fin n × κ → M i) (j : Fin n) :
        (Sum.elim (Sum.elim (fun p : β × κ => x p.1 p.2) y) z ∘
          Sum.elim (Sum.inl ∘ Sum.inl) fun k => Sum.inr (j, k)) =
            Sum.elim (fun p : β × κ => x p.1 p.2) fun k => z (j, k) := by
      funext p
      rcases p with p | k <;> rfl
    simp only [key]
    constructor
    · rintro ⟨z, hz, -, hf⟩
      refine Eq.trans (congrArg (funMap f) (funext fun j => ?_)) hf
      exact (hP' j i x _ hx (hz j).1).1 (hz j).2
    · intro h
      choose z hz hz' using fun j => D.exists_proj_eq ((ts j).realize fun b => D.proj i (x b))
      refine ⟨fun p => z p.1 p.2, fun j => ⟨hz j, ?_⟩, ⟨hz, hy⟩, ?_⟩
      · exact (hP' j i x _ hx (hz j)).2 (hz' j).symm
      · exact Eq.trans (congrArg (funMap f) (funext hz')) h

/-- The relation between representing tuples that corresponds to a formula of `L'` is definable.
This is the inductive form of `FirstOrder.Language.UniformInterpretation.exists_formula`. -/
theorem exists_definable_realize {n : ℕ} (ψ : L'.BoundedFormula α n) :
    ∃ P : ∀ i, ((α ⊕ Fin n) × κ → M i) → Prop, L.UniformlyDefinableOver c P ∧
      ∀ i (x : α ⊕ Fin n → κ → M i), (∀ a, x a ∈ D.domain i) →
        (P i (fun p => x p.1 p.2) ↔ ψ.Realize (fun a => D.proj i (x (Sum.inl a)))
          fun j => D.proj i (x (Sum.inr j))) := by
  have elim {n : ℕ} (i : I) (x : α ⊕ Fin n → κ → M i) :
      Sum.elim (fun a => D.proj i (x (Sum.inl a))) (fun j => D.proj i (x (Sum.inr j))) =
        fun b => D.proj i (x b) := by
    funext b
    rcases b with a | j <;> rfl
  induction ψ with
  | falsum => exact ⟨_, .const False, fun _ _ _ => Iff.rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨P₁, hP₁, h₁⟩ := D.exists_definable_term t₁
    obtain ⟨P₂, hP₂, h₂⟩ := D.exists_definable_term t₂
    refine ⟨_, ((D.definable_domain.relabel Sum.inr).and (hP₁.and hP₂)).exists_tuple,
      fun i x hx => ?_⟩
    change _ ↔ t₁.realize (Sum.elim _ _) = t₂.realize (Sum.elim _ _)
    rw [elim]
    constructor
    · rintro ⟨y, hy, hy₁, hy₂⟩
      exact ((h₁ i x y hx hy).1 hy₁).trans ((h₂ i x y hx hy).1 hy₂).symm
    · intro h
      obtain ⟨y, hy, hy'⟩ := D.exists_proj_eq (t₁.realize fun b => D.proj i (x b))
      exact ⟨y, hy, (h₁ i x y hx hy).2 hy'.symm, (h₂ i x y hx hy).2 (h.symm.trans hy'.symm)⟩
  | @rel n l R ts =>
    choose P hP hP' using fun j => D.exists_definable_term (ts j)
    refine ⟨_, UniformlyDefinableOver.exists_tuple
      ((UniformlyDefinableOver.forall_finite fun j =>
        (D.definable_domain.relabel fun k => Sum.inr (j, k)).and
          ((hP j).relabel (Sum.elim Sum.inl fun k => Sum.inr (j, k)))).and
        ((D.definable_rel R).relabel Sum.inr)), fun i x hx => ?_⟩
    change _ ↔ RelMap R fun j => (ts j).realize (Sum.elim _ _)
    have key (z : Fin l × κ → M i) (j : Fin l) :
        (Sum.elim (fun p : (α ⊕ Fin n) × κ => x p.1 p.2) z ∘
          Sum.elim Sum.inl fun k => Sum.inr (j, k)) =
            Sum.elim (fun p : (α ⊕ Fin n) × κ => x p.1 p.2) fun k => z (j, k) := by
      funext p
      rcases p with p | k <;> rfl
    simp only [elim, key]
    constructor
    · rintro ⟨z, hz, -, hR⟩
      refine cast (congrArg _ (funext fun j => ?_)) hR
      exact ((hP' j i x _ hx (hz j).1).1 (hz j).2).symm
    · intro h
      choose z hz hz' using fun j => D.exists_proj_eq ((ts j).realize fun b => D.proj i (x b))
      refine ⟨fun p => z p.1 p.2, fun j => ⟨hz j, ?_⟩, hz, ?_⟩
      · exact (hP' j i x _ hx (hz j)).2 (hz' j).symm
      · exact cast (congrArg _ (funext fun j => (hz' j).symm)) h
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    obtain ⟨P₁, hP₁, h₁⟩ := ih₁
    obtain ⟨P₂, hP₂, h₂⟩ := ih₂
    exact ⟨_, hP₁.imp hP₂, fun i x hx => imp_congr (h₁ i x hx) (h₂ i x hx)⟩
  | @all n ψ ih =>
    obtain ⟨P, hP, h⟩ := ih
    -- the new variable gets the last place
    let r : (α ⊕ Fin (n + 1)) × κ → ((α ⊕ Fin n) × κ) ⊕ κ := fun p =>
      Sum.elim (fun a => Sum.inl (Sum.inl a, p.2))
        (Fin.lastCases (Sum.inr p.2) fun j => Sum.inl (Sum.inr j, p.2)) p.1
    refine ⟨_, ((D.definable_domain.relabel Sum.inr).imp (hP.relabel r)).forall_tuple,
      fun i x hx => ?_⟩
    -- the tuples `x` together with a new tuple `y`
    let x' (y : κ → M i) : α ⊕ Fin (n + 1) → κ → M i :=
      Sum.elim (fun a => x (Sum.inl a)) (Fin.snoc (fun j => x (Sum.inr j)) y)
    have hr (y : κ → M i) : Sum.elim (fun p : (α ⊕ Fin n) × κ => x p.1 p.2) y ∘ r =
        fun p => x' y p.1 p.2 := by
      funext ⟨a, k⟩
      rcases a with a | j
      · rfl
      · refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [r, x']
    have hx' {y : κ → M i} (hy : y ∈ D.domain i) (a) : x' y a ∈ D.domain i := by
      rcases a with a | j
      · exact hx _
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simpa [x'] using hy
        · simpa [x'] using hx _
    have hs (y : κ → M i) : (fun j => D.proj i (x' y (Sum.inr j))) =
        (Fin.snoc (fun j => D.proj i (x (Sum.inr j))) (D.proj i y) : Fin (n + 1) → N i) := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [x']
    rw [BoundedFormula.realize_all]
    constructor
    · intro H a
      obtain ⟨y, hy, rfl⟩ := D.exists_proj_eq a
      have := H y hy
      rw [hr, h i (x' y) (hx' hy), hs] at this
      exact this
    · intro H y hy
      rw [hr, h i (x' y) (hx' hy), hs]
      exact H _

/-- **The translation of formulas.** For every formula `ψ` of `L'` there is a formula `θ` of `L`
with the following property, for all structures of the family. If the tuples `x a` represent
elements of `N i`, then `θ` is true for these tuples and the parameters `c i` if and only if `ψ` is
true for the elements that they represent. -/
theorem exists_formula (ψ : L'.Formula α) : ∃ θ : L.Formula ((α × κ) ⊕ π),
    ∀ i (x : α → κ → M i), (∀ a, x a ∈ D.domain i) →
      (θ.Realize (Sum.elim (fun p => x p.1 p.2) (c i)) ↔ ψ.Realize fun a => D.proj i (x a)) := by
  obtain ⟨P, hP, h⟩ := D.exists_definable_realize ψ
  obtain ⟨θ, hθ⟩ := hP.relabel (Prod.map (Sum.elim id Fin.elim0) id : (α ⊕ Fin 0) × κ → α × κ)
  refine ⟨θ, fun i x hx => (hθ i _).trans ?_⟩
  have := h i (fun a => x (Sum.elim id Fin.elim0 a)) fun a => hx _
  refine this.trans (iff_of_eq (congrArg _ (Subsingleton.elim _ _)))

end UniformInterpretation

end FirstOrder.Language
