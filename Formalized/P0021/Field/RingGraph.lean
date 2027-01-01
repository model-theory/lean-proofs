module

public import Formalized.Common.DefinableOver
public import Formalized.Common.Trichotomy.Defs

/-!
# Isomorphisms as relations

Let `G` be the graph of a map from a subset of `X` onto the ring `K`. The equality, the addition and
the multiplication of `K` give relations `E`, `A` and `P` on `X` (`P0021.IsRingGraph`). If `X` is a
power of a structure `M` and these three relations are definable in `M`, then `K` is interpretable
in `M` (`P0021.IsRingGraph.interpRing`), and every interpretation has this form
(`Trichotomy.InterpRing.isRingGraph`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v u' v' w w'

namespace P0021

/-! ### Tuples of points -/

section Curry

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {X : Type*} [PlotSpace L K X]
  {A : Set K} {α β : Type} [Finite α] [Finite β]

/-- Quantification over the finite tuples of points of a power of the structure. -/
@[fun_prop]
theorem definableOver_exists_points {P : X → (α → β → K) → Prop}
    (hP : L.DefinableOver A fun x : X × (α → β → K) => P x.1 x.2) :
    L.DefinableOver A fun x => ∃ y, P x y := by
  have h : L.DefinableOver A fun x => ∃ y : α × β → K, P x fun a b => y (a, b) :=
    .exists_tuple (hP.comp (g := fun x : X × (α × β → K) => (x.1, fun a b => x.2 (a, b)))
      (by fun_prop))
  refine (congrArg _ (funext fun x => propext ?_)).mp h
  exact ⟨fun ⟨y, hy⟩ => ⟨_, hy⟩, fun ⟨y, hy⟩ => ⟨fun p => y p.1 p.2, hy⟩⟩

/-- Quantification over the finite tuples of points of a power of the structure. -/
@[fun_prop]
theorem definableOver_forall_points {P : X → (α → β → K) → Prop}
    (hP : L.DefinableOver A fun x : X × (α → β → K) => P x.1 x.2) :
    L.DefinableOver A fun x => ∀ y, P x y := by
  have h : L.DefinableOver A fun x => ∀ y : α × β → K, P x fun a b => y (a, b) :=
    .forall_tuple (hP.comp (g := fun x : X × (α × β → K) => (x.1, fun a b => x.2 (a, b)))
      (by fun_prop))
  refine (congrArg _ (funext fun x => propext ?_)).mp h
  exact ⟨fun h y => h fun p => y p.1 p.2, fun h y => h _⟩

end Curry

/-! ### Isomorphisms as relations -/

/-- The relation `G` is the graph of a map from a subset of `X` onto `K`, and the relations `E`, `A`
and `P` on `X` correspond to the equality, the addition and the multiplication of `K`. -/
structure IsRingGraph {X K : Type*} [Add K] [Mul K] (E : X → X → Prop) (A P : X → X → X → Prop)
    (G : X → K → Prop) : Prop where
  unique : ∀ x t t', G x t → G x t' → t = t'
  surj : ∀ t, ∃ x, G x t
  eq_iff : ∀ x y, E x y ↔ ∃ t, G x t ∧ G y t
  add_iff : ∀ x y z, A x y z ↔ ∃ t t', (G x t ∧ G y t') ∧ G z (t + t')
  mul_iff : ∀ x y z, P x y z ↔ ∃ t t', (G x t ∧ G y t') ∧ G z (t * t')

/-- Let `f` be a map from a subset of `X₀` onto `X`. The preimages of the relations have the same
property. -/
theorem IsRingGraph.preimage {X₀ X K : Type*} [Add K] [Mul K] {E : X → X → Prop}
    {A P : X → X → X → Prop} {G : X → K → Prop} (h : IsRingGraph E A P G) {f : X₀ → X}
    {dom : X₀ → Prop} (hf : ∀ x, ∃ x₀, dom x₀ ∧ f x₀ = x) :
    IsRingGraph (fun x y => (dom x ∧ dom y) ∧ E (f x) (f y))
      (fun x y z => ((dom x ∧ dom y) ∧ dom z) ∧ A (f x) (f y) (f z))
      (fun x y z => ((dom x ∧ dom y) ∧ dom z) ∧ P (f x) (f y) (f z))
      fun x t => dom x ∧ G (f x) t := by
  refine ⟨fun x t t' h₁ h₂ => h.unique _ _ _ h₁.2 h₂.2, fun t => ?_, fun x y => ?_, fun x y z => ?_,
    fun x y z => ?_⟩
  · obtain ⟨x, hx⟩ := h.surj t
    obtain ⟨x, h₁, rfl⟩ := hf x
    exact ⟨x, h₁, hx⟩
  · rw [h.eq_iff]
    grind
  · rw [h.add_iff]
    grind
  · rw [h.mul_iff]
    grind

section Interp

variable {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M] {K : Type w} [Ring K]

/-- The relations of an interpreted ring. -/
theorem _root_.Trichotomy.InterpRing.isRingGraph (D : Trichotomy.InterpRing L' M K) : IsRingGraph
    (fun x y => Sum.elim x y ∈ {z : Fin D.n ⊕ Fin D.n → M |
      (z ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inr ∈ D.carrier) ∧
        D.proj (z ∘ Sum.inl) = D.proj (z ∘ Sum.inr)})
    (fun x y z => Sum.elim (Sum.elim x y) z ∈ {z : (Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → M |
      (z ∘ Sum.inl ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ D.carrier ∧
        z ∘ Sum.inr ∈ D.carrier) ∧
      D.proj (z ∘ Sum.inl ∘ Sum.inl) + D.proj (z ∘ Sum.inl ∘ Sum.inr) = D.proj (z ∘ Sum.inr)})
    (fun x y z => Sum.elim (Sum.elim x y) z ∈ {z : (Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → M |
      (z ∘ Sum.inl ∘ Sum.inl ∈ D.carrier ∧ z ∘ Sum.inl ∘ Sum.inr ∈ D.carrier ∧
        z ∘ Sum.inr ∈ D.carrier) ∧
      D.proj (z ∘ Sum.inl ∘ Sum.inl) * D.proj (z ∘ Sum.inl ∘ Sum.inr) = D.proj (z ∘ Sum.inr)})
    fun x t => x ∈ D.carrier ∧ D.proj x = t := by
  refine ⟨fun x t t' h h' => h.2.symm.trans h'.2, fun t => D.surjOn (mem_univ t), fun x y => ?_,
    fun x y z => ?_, fun x y z => ?_⟩
  · simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr]
    grind
  · simp only [mem_ofPred_eq, ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr]
    grind
  · simp only [mem_ofPred_eq, ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr]
    grind

theorem IsRingGraph.exists_proj {X : Type*} {E : X → X → Prop} {A P : X → X → X → Prop}
    {G : X → K → Prop} (h : IsRingGraph E A P G) :
    ∃ proj : X → K, ∀ x t, G x t ↔ E x x ∧ proj x = t := by
  classical
  refine ⟨fun x => if h : ∃ t, G x t then h.choose else 0, fun x t => ?_⟩
  have h₁ : E x x ↔ ∃ t, G x t := (h.eq_iff x x).trans (by simp only [and_self])
  rw [h₁]
  constructor
  · intro hx
    have h₂ : ∃ t, G x t := ⟨t, hx⟩
    refine ⟨h₂, ?_⟩
    simp only [h₂, dite_true]
    exact h.unique x _ _ h₂.choose_spec hx
  · rintro ⟨h₂, rfl⟩
    simp only [h₂, dite_true]
    exact h₂.choose_spec

/-- The interpretation of the ring `K` in `M` that is given by definable relations with the
properties above. -/
noncomputable def IsRingGraph.interpRing {N : ℕ} {E : (Fin N → M) → (Fin N → M) → Prop}
    {A P : (Fin N → M) → (Fin N → M) → (Fin N → M) → Prop} {G : (Fin N → M) → K → Prop}
    (h : IsRingGraph E A P G)
    (hE : L'.DefinableOver (univ : Set M) fun p : (Fin N → M) × (Fin N → M) => E p.1 p.2)
    (hA : L'.DefinableOver (univ : Set M)
      fun p : ((Fin N → M) × (Fin N → M)) × (Fin N → M) => A p.1.1 p.1.2 p.2)
    (hP : L'.DefinableOver (univ : Set M)
      fun p : ((Fin N → M) × (Fin N → M)) × (Fin N → M) => P p.1.1 p.1.2 p.2) :
    Trichotomy.InterpRing L' M K where
  n := N
  carrier := {x | E x x}
  proj := h.exists_proj.choose
  surjOn t _ := (h.surj t).imp fun x hx => (h.exists_proj.choose_spec x t).1 hx
  definable_carrier := definableOver_iff_definable.1 (hE.comp (g := fun x => (x, x)) (by fun_prop))
  definable_eq := by
    refine (congrArg _ (Set.ext fun z => ?_)).mp (definableOver_iff_definable.1 (hE.comp
      (g := fun z : Fin N ⊕ Fin N → M => (z ∘ Sum.inl, z ∘ Sum.inr)) (by fun_prop)))
    have hG := h.exists_proj.choose_spec
    refine (h.eq_iff _ _).trans ?_
    simp only [hG, mem_ofPred_eq]
    grind
  definable_add := by
    refine (congrArg _ (Set.ext fun z => ?_)).mp (definableOver_iff_definable.1 (hA.comp
      (g := fun z : (Fin N ⊕ Fin N) ⊕ Fin N → M =>
        ((z ∘ Sum.inl ∘ Sum.inl, z ∘ Sum.inl ∘ Sum.inr), z ∘ Sum.inr)) (by fun_prop)))
    have hG := h.exists_proj.choose_spec
    refine (h.add_iff _ _ _).trans ?_
    simp only [hG, mem_ofPred_eq]
    grind
  definable_mul := by
    refine (congrArg _ (Set.ext fun z => ?_)).mp (definableOver_iff_definable.1 (hP.comp
      (g := fun z : (Fin N ⊕ Fin N) ⊕ Fin N → M =>
        ((z ∘ Sum.inl ∘ Sum.inl, z ∘ Sum.inl ∘ Sum.inr), z ∘ Sum.inr)) (by fun_prop)))
    have hG := h.exists_proj.choose_spec
    refine (h.mul_iff _ _ _).trans ?_
    simp only [hG, mem_ofPred_eq]
    grind

theorem IsRingGraph.interpRing_iff {N : ℕ} {E : (Fin N → M) → (Fin N → M) → Prop}
    {A P : (Fin N → M) → (Fin N → M) → (Fin N → M) → Prop} {G : (Fin N → M) → K → Prop}
    (h : IsRingGraph E A P G)
    (hE : L'.DefinableOver (univ : Set M) fun p : (Fin N → M) × (Fin N → M) => E p.1 p.2)
    (hA : L'.DefinableOver (univ : Set M)
      fun p : ((Fin N → M) × (Fin N → M)) × (Fin N → M) => A p.1.1 p.1.2 p.2)
    (hP : L'.DefinableOver (univ : Set M)
      fun p : ((Fin N → M) × (Fin N → M)) × (Fin N → M) => P p.1.1 p.1.2 p.2) (x : Fin N → M)
    (t : K) : G x t ↔
      x ∈ (h.interpRing hE hA hP).carrier ∧ (h.interpRing hE hA hP).proj x = t :=
  h.exists_proj.choose_spec x t

end Interp

end P0021
