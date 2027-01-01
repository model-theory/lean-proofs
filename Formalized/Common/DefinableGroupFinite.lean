module

public import Formalized.Common.DefinableGroup
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.ModelTheory.Skolem

/-!
# Finite definable groups

As a test of the definitions in `Formalized.Common.DefinableGroup`: a finite group that is definable
in a structure `U`, or in `U^eq`, is a dfg group and an fsg group. The type that consists of the
definable sets that contain the element `1` has the required properties. The small structure `M₀` is
chosen such that it contains a representative of each element of the group and the parameters that
are used in the definition of the group.

* `FirstOrder.Language.exists_elementarySubstructure_lt`: a set with fewer than `κ` elements is
  contained in an elementary substructure with fewer than `κ` elements, if `κ` is uncountable and
  larger than the language.
* `FirstOrder.Language.InterpGroup.isDfg_of_finite`,
  `FirstOrder.Language.InterpGroup.isFsg_of_finite`.
-/

@[expose] public section

universe u v w w'

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {κ : Cardinal.{w}}

/-- A set with fewer than `κ` elements is contained in an elementary substructure with fewer than
`κ` elements, if `κ` is uncountable and larger than the language. -/
theorem exists_elementarySubstructure_lt (hκ : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ)
    {A : Set U} (hA : #A < κ) : ∃ M₀ : L.ElementarySubstructure U, #M₀ < κ ∧ A ⊆ M₀ := by
  by_cases hU : #U < κ
  · exact ⟨⊤, mk_univ.trans_lt hU, subset_univ A⟩
  obtain ⟨ν, hν⟩ := mem_range_lift_of_le hL.le
  have hνκ : ν < κ := lift_lt.1 (hν ▸ hL)
  obtain ⟨M₀, hAM, hM⟩ := exists_elementarySubstructure_card_eq L A (max (max ℵ₀ #A) ν)
    ((le_max_left _ _).trans (le_max_left _ _))
    (lift_le.2 ((le_max_right _ _).trans (le_max_left _ _)))
    (hν ▸ lift_le.2 (le_max_right _ _))
    (lift_le.2 ((max_lt (max_lt hκ hA) hνκ).le.trans (not_lt.1 hU)))
  exact ⟨M₀, (lift_injective hM).trans_lt (max_lt (max_lt hκ hA) hνκ), hAM⟩

namespace InterpGroup

variable {Γ : Type w'} [Group Γ] [Finite Γ] (D : L.InterpGroup U Γ)

/-- A finite definable group is a dfg group. -/
theorem isDfg_of_finite (hκ : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ) : D.IsDfg κ := by
  choose x hx hx' using fun g => D.surjOn (mem_univ g)
  obtain ⟨A, -, hA⟩ := definable_iff_finitely_definable.1 D.definable_eq
  have hfin : ((A : Set U) ∪ ⋃ g, range (x g)).Finite :=
    A.finite_toSet.union (finite_iUnion fun g => finite_range _)
  obtain ⟨M₀, hM₀, hsub⟩ := exists_elementarySubstructure_lt (L := L) hκ hL
    (hfin.mk_lt_aleph0.trans hκ)
  replace hA := hA.mono (subset_union_left.trans hsub)
  refine ⟨.ofUltrafilter D (pure 1), M₀, hM₀, fun g m φ => ?_⟩
  have hxM (i : Fin D.n) : x g i ∈ (M₀ : Set U) :=
    hsub (Or.inr (mem_iUnion.2 ⟨g, mem_range_self i⟩))
  -- the set of all pairs `(b, y)` such that `y` represents `g` and satisfies `φ(y, b)`
  have hF : (M₀ : Set U).DefinableMap L fun z : Fin m ⊕ Fin D.n → U =>
      (Sum.elim (x g) (z ∘ Sum.inr) : Fin D.n ⊕ Fin D.n → U) := by
    rintro (i | i)
    · exact L.definableFun_const _ (hxM i)
    · exact DefinableFun.proj L
  have hφ : (M₀ : Set U).Definable L {z : Fin m ⊕ Fin D.n → U |
      φ.Realize (Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl))} := by
    refine (empty_definable_iff.2 ⟨φ.relabel Sum.swap, ?_⟩).mono (empty_subset _)
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    rcases i with i | i <;> rfl
  convert Definable.exists_of_finite ((hA.preimage_map hF).inter hφ) using 1
  ext b
  have hdef : D.IsDefinable ((g * ·) ⁻¹' (D.proj ''
      {x | x ∈ D.carrier ∧ φ.Realize (Sum.elim x b)})) := by
    refine (D.isDefinable_image (S := {x | φ.Realize (Sum.elim x b)}) ?_).preimage_mul_left g
    refine definable_iff_exists_formula_sum.2
      ⟨φ.relabel (Sum.elim Sum.inr fun i => Sum.inl ⟨b i, mem_univ _⟩), ?_⟩
    ext z
    rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    rcases i with i | i <;> rfl
  constructor
  · rintro ⟨h, -⟩
    obtain ⟨y, ⟨hy, hyφ⟩, h⟩ := Ultrafilter.mem_pure.1 h
    exact ⟨y, ⟨⟨hx g, hy⟩, (hx' g).trans ((mul_one g).symm.trans h.symm)⟩, hyφ⟩
  · rintro ⟨y, ⟨⟨-, hy⟩, h⟩, hyφ⟩
    have h' : D.proj (x g) = D.proj y := h
    exact ⟨Ultrafilter.mem_pure.2 ⟨y, ⟨hy, hyφ⟩, (h'.symm.trans (hx' g)).trans (mul_one g).symm⟩,
      hdef⟩

/-- A finite definable group is an fsg group. -/
theorem isFsg_of_finite (hκ : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ) : D.IsFsg κ := by
  choose x hx hx' using fun g => D.surjOn (mem_univ g)
  obtain ⟨M₀, hM₀, hsub⟩ := exists_elementarySubstructure_lt (L := L) hκ hL
    ((finite_iUnion fun g => finite_range (x g)).mk_lt_aleph0.trans hκ)
  refine ⟨.ofUltrafilter D (pure 1), M₀, hM₀, fun g S _ hS => ⟨x g, hx g, fun i => ?_, ?_⟩⟩
  · exact hsub (mem_iUnion.2 ⟨g, mem_range_self i⟩)
  · have : g * 1 ∈ S := Ultrafilter.mem_pure.1 hS.1
    rwa [hx', ← mul_one g]

end InterpGroup

end FirstOrder.Language
