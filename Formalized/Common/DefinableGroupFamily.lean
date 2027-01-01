module

public import Formalized.Common.DefinableGroup

/-!
# Groups that are defined by the same formulas

A group that is definable in a structure `M`, or in `M^eq`, is given by finitely many formulas and a
tuple of parameters. If we keep the formulas and vary the parameters and the structure, we get a
*uniformly definable family of groups*. The formulas are collected in a structure
`FirstOrder.Language.GroupFormulas`:
* the formula `χ(x; z)` defines the set of the tuples that represent the elements of the group;
* the formula `ε(x, y; z)` says that two of these tuples represent the same element;
* the formula `μ(x, y, w; z)` says that `w` represents the product of the elements that are
  represented by `x` and `y`.

If every element is represented by a single tuple, that is, for a group that is definable in `M`,
one can take the formula `x = y` for `ε`.

* `FirstOrder.Language.GroupFormulas.Defines`: the formulas with given parameters define a group.
* `FirstOrder.Language.GroupFormulas.Defines.interpGroup` and
  `FirstOrder.Language.InterpGroup.exists_defines`: this is the same notion as
  `FirstOrder.Language.InterpGroup`. The formulas with parameters give a group that is definable
  in `M^eq`, and every such group is given by formulas with finitely many parameters.
* `FirstOrder.Language.InterpGroup.ofDefinable`: a definable set of tuples from `M` with a group
  operation that has a definable graph is a special case.
* `Set.Definable.exists_formula_fin`: a definable set is defined by a formula with a finite tuple of
  parameters.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language Set

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- A set that is definable with parameters from `A` is defined by a formula `φ(x; z)` and a finite
tuple `c` of elements of `A`. -/
theorem Set.Definable.exists_formula_fin {α : Type*} {A : Set M} {S : Set (α → M)}
    (hS : A.Definable L S) : ∃ (k : ℕ) (c : Fin k → M) (φ : L.Formula (α ⊕ Fin k)),
      (∀ i, c i ∈ A) ∧ ∀ x, φ.Realize (Sum.elim x c) ↔ x ∈ S := by
  obtain ⟨A₀, hA₀, hS⟩ := definable_iff_finitely_definable.1 hS
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 hS
  let e : A₀ ≃ Fin A₀.card := A₀.equivFin
  refine ⟨A₀.card, fun i => e.symm i, φ.relabel (Sum.elim (fun a => Sum.inr (e a)) Sum.inl),
    fun i => hA₀ (e.symm i).2, fun x => ?_⟩
  rw [Formula.realize_relabel]
  refine iff_of_eq (congrArg _ (funext fun y => ?_))
  rcases y with y | y <;> simp

/-- A formula `φ(x; z)` with a tuple `c` of parameters defines a definable set. -/
theorem FirstOrder.Language.Formula.definable_realize_sumElim {α π : Type*}
    (φ : L.Formula (α ⊕ π)) (c : π → M) :
    (univ : Set M).Definable L {x : α → M | φ.Realize (Sum.elim x c)} := by
  refine definable_iff_exists_formula_sum.2
    ⟨φ.relabel (Sum.elim Sum.inr fun i => Sum.inl ⟨c i, mem_univ _⟩), ext fun x => ?_⟩
  rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel]
  refine iff_of_eq (congrArg _ (funext fun y => ?_))
  rcases y with y | y <;> rfl

namespace FirstOrder.Language

/-- **Formulas for a group.** The variables are tuples indexed by `κ`, and the parameters are tuples
indexed by `π`. -/
structure GroupFormulas (L : Language.{u, v}) (κ π : Type*) where
  /-- The formula `χ(x; z)`: the tuple `x` represents an element of the group. -/
  carrier : L.Formula (κ ⊕ π)
  /-- The formula `ε(x, y; z)`: the tuples `x` and `y` represent the same element. -/
  eq : L.Formula ((κ ⊕ κ) ⊕ π)
  /-- The formula `μ(x, y, w; z)`: the product of the elements represented by `x` and `y` is
  represented by `w`. -/
  mul : L.Formula (((κ ⊕ κ) ⊕ κ) ⊕ π)

namespace GroupFormulas

variable {κ π : Type*} {Γ : Type w'} [Group Γ]

/-- The formulas `F` with the parameters `c` **define the group** `Γ` in the structure `M`. The map
`proj` assigns to a tuple the element of `Γ` that it represents. Its values at tuples that do not
satisfy the formula `F.carrier` do not matter. -/
structure Defines (F : L.GroupFormulas κ π) (c : π → M) (proj : (κ → M) → Γ) : Prop where
  /-- Every element of the group is represented by a tuple. -/
  exists_proj_eq : ∀ g : Γ, ∃ x, F.carrier.Realize (Sum.elim x c) ∧ proj x = g
  /-- The formula `F.eq` expresses the equality of elements. -/
  realize_eq_iff : ∀ x y, F.carrier.Realize (Sum.elim x c) → F.carrier.Realize (Sum.elim y c) →
    (F.eq.Realize (Sum.elim (Sum.elim x y) c) ↔ proj x = proj y)
  /-- The formula `F.mul` expresses the multiplication. -/
  realize_mul_iff : ∀ x y w, F.carrier.Realize (Sum.elim x c) →
    F.carrier.Realize (Sum.elim y c) → F.carrier.Realize (Sum.elim w c) →
      (F.mul.Realize (Sum.elim (Sum.elim (Sum.elim x y) w) c) ↔ proj x * proj y = proj w)

/-- Formulas with parameters that define a group give a group that is definable in `M^eq`. -/
def Defines.interpGroup {n : ℕ} {F : L.GroupFormulas (Fin n) π} {c : π → M}
    {proj : (Fin n → M) → Γ} (h : F.Defines c proj) : L.InterpGroup M Γ where
  n := n
  carrier := {x | F.carrier.Realize (Sum.elim x c)}
  proj := proj
  surjOn g _ := h.exists_proj_eq g
  definable_carrier := F.carrier.definable_realize_sumElim c
  definable_eq := by
    have hC := F.carrier.definable_realize_sumElim c
    convert ((hC.preimage_comp (Sum.inl : Fin n → Fin n ⊕ Fin n)).inter
      (hC.preimage_comp Sum.inr)).inter (F.eq.definable_realize_sumElim c) using 1
    ext z
    refine and_congr_right fun hz => ((h.realize_eq_iff _ _ hz.1 hz.2).symm.trans ?_)
    rw [Sum.elim_comp_inl_inr]
    rfl
  definable_mul := by
    have hC := F.carrier.definable_realize_sumElim c
    convert ((hC.preimage_comp (Sum.inl ∘ Sum.inl : Fin n → (Fin n ⊕ Fin n) ⊕ Fin n)).inter
      ((hC.preimage_comp (Sum.inl ∘ Sum.inr)).inter (hC.preimage_comp Sum.inr))).inter
        (F.mul.definable_realize_sumElim c) using 1
    ext z
    refine and_congr_right fun hz => ((h.realize_mul_iff _ _ _ hz.1 hz.2.1 hz.2.2).symm.trans ?_)
    rw [← Function.comp_assoc, ← Function.comp_assoc, Sum.elim_comp_inl_inr, Sum.elim_comp_inl_inr]
    rfl

end GroupFormulas

/-- Every group that is definable in `M` or in `M^eq` is defined by formulas with finitely many
parameters. -/
theorem InterpGroup.exists_defines {Γ : Type w'} [Group Γ] (D : L.InterpGroup M Γ) :
    ∃ (k : ℕ) (c : Fin k → M) (F : L.GroupFormulas (Fin D.n) (Fin k)),
      F.Defines c D.proj ∧ ∀ x, F.carrier.Realize (Sum.elim x c) ↔ x ∈ D.carrier := by
  obtain ⟨k₁, c₁, φ₁, -, h₁⟩ := D.definable_carrier.exists_formula_fin
  obtain ⟨k₂, c₂, φ₂, -, h₂⟩ := D.definable_eq.exists_formula_fin
  obtain ⟨k₃, c₃, φ₃, -, h₃⟩ := D.definable_mul.exists_formula_fin
  -- one tuple for the parameters of the three formulas
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin k₁ ⊕ (Fin k₂ ⊕ Fin k₃))
  let c : Fin k → M := Sum.elim c₁ (Sum.elim c₂ c₃) ∘ e.symm
  have key {α π : Type} (φ : L.Formula (α ⊕ π)) (ι : π → Fin k₁ ⊕ (Fin k₂ ⊕ Fin k₃)) (x : α → M) :
      (φ.relabel (Sum.map id (e ∘ ι))).Realize (Sum.elim x c) ↔
        φ.Realize (Sum.elim x (Sum.elim c₁ (Sum.elim c₂ c₃) ∘ ι)) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, show c ∘ e ∘ ι =
      Sum.elim c₁ (Sum.elim c₂ c₃) ∘ ι from funext fun i => congrArg _ (e.symm_apply_apply (ι i))]
  let F : L.GroupFormulas (Fin D.n) (Fin k) :=
    { carrier := φ₁.relabel (Sum.map id (e ∘ Sum.inl))
      eq := φ₂.relabel (Sum.map id (e ∘ Sum.inr ∘ Sum.inl))
      mul := φ₃.relabel (Sum.map id (e ∘ Sum.inr ∘ Sum.inr)) }
  have hC (x) : F.carrier.Realize (Sum.elim x c) ↔ x ∈ D.carrier := (key _ _ x).trans (h₁ x)
  refine ⟨k, c, F, ⟨fun g => ?_, fun x y hx hy => ?_, fun x y w hx hy hw => ?_⟩, hC⟩
  · obtain ⟨x, hx, hx'⟩ := D.surjOn (mem_univ g)
    exact ⟨x, (hC x).2 hx, hx'⟩
  · refine ((key _ _ _).trans (h₂ _)).trans ⟨fun h => h.2, fun h => ⟨⟨?_, ?_⟩, h⟩⟩
    exacts [(hC x).1 hx, (hC y).1 hy]
  · refine ((key _ _ _).trans (h₃ _)).trans ⟨fun h => h.2, fun h => ⟨⟨?_, ?_, ?_⟩, h⟩⟩
    exacts [(hC x).1 hx, (hC y).1 hy, (hC w).1 hw]

/-! ### Definable sets with a definable multiplication -/

section OfDefinable

variable {n : ℕ} {G : Set (Fin n → M)} [Group G]

open Classical in
/-- **A definable group in the literal sense**: a definable set `G` of `n`-tuples from `M` with a
group operation whose graph is definable. Every tuple represents itself. -/
noncomputable def InterpGroup.ofDefinable (hG : (univ : Set M).Definable L G)
    (hmul : (univ : Set M).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → M | ∃ x y : G,
      z ∘ Sum.inl ∘ Sum.inl = x ∧ z ∘ Sum.inl ∘ Sum.inr = y ∧ z ∘ Sum.inr = (x * y : G)}) :
    L.InterpGroup M G where
  n := n
  carrier := G
  proj x := if hx : x ∈ G then ⟨x, hx⟩ else 1
  surjOn x _ := ⟨x, x.2, by simp⟩
  definable_carrier := hG
  definable_eq := by
    have h (i : Fin n) :
        (univ : Set M).Definable L {z : Fin n ⊕ Fin n → M | z (.inl i) = z (.inr i)} :=
      (empty_definable_iff.2
        ⟨(Term.var (Sum.inl i)).equal (Term.var (Sum.inr i)), by ext; simp⟩).mono (empty_subset _)
    convert ((hG.preimage_comp Sum.inl).inter (hG.preimage_comp Sum.inr)).inter
      (definable_iInter_of_finite h) using 1
    ext z
    refine and_congr_right fun ⟨hx, hy⟩ => ?_
    rw [dite_eq_left hx, dite_eq_left hy, Subtype.mk.injEq, funext_iff, mem_iInter]
    rfl
  definable_mul := by
    convert hmul using 1
    ext z
    constructor
    · rintro ⟨⟨hx, hy, hw⟩, h⟩
      rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left hw] at h
      exact ⟨⟨_, hx⟩, ⟨_, hy⟩, rfl, rfl, congrArg Subtype.val h.symm⟩
    · rintro ⟨x, y, hx, hy, hw⟩
      refine ⟨⟨hx ▸ x.2, hy ▸ y.2, hw ▸ (x * y).2⟩, ?_⟩
      simp [hx, hy, hw]

theorem InterpGroup.ofDefinable_proj (hG : (univ : Set M).Definable L G)
    (hmul : (univ : Set M).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → M | ∃ x y : G,
      z ∘ Sum.inl ∘ Sum.inl = x ∧ z ∘ Sum.inl ∘ Sum.inr = y ∧ z ∘ Sum.inr = (x * y : G)})
    (x : G) : (InterpGroup.ofDefinable hG hmul).proj (x : Fin n → M) = x := by
  simp [ofDefinable]

end OfDefinable

end FirstOrder.Language
