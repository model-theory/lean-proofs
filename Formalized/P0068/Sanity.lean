module

public import Formalized.P0068
public import Mathlib.Data.ZMod.Basic

/-!
# P0068: finite groups

Every finite group is isomorphic to a definable group, in every o-minimal structure
(`P0068.exists_definableGroup_mulEquiv`). So the theorem `P0068.answer` contains the known fact that
every finite perfect group is the normal closure of one element.

The assumption that the group is perfect cannot be omitted: in every o-minimal structure there is a
definable group with four elements in which every element lies in a proper definable normal subgroup
(`P0068.exists_definableGroup_without_normal_generator`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w

namespace P0068

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]

omit [LinearOrder M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M] in
/-- Finite sets of tuples are definable with parameters. -/
theorem definable_of_finite {α : Type} [Finite α] {S : Set (α → M)} (hS : S.Finite) :
    (univ : Set M).Definable L S :=
  isDefinableSetOver_iff_definable.1
    (.of_finite hS fun s _ => .eq_sort .id (.const_sort s))

omit [DenselyOrdered M] [NoMinOrder M] [L.IsOrdered] [L.OrderedStructure M] [L.IsOMinimal M] in
/-- Every finite group is isomorphic to a definable group. -/
theorem exists_definableGroup_mulEquiv (L : Language.{u, v}) (M : Type w) [LinearOrder M]
    [NoMaxOrder M] [Nonempty M] [L.Structure M] (H : Type*) [Group H] [Finite H] :
    ∃ (G : Set (Fin 1 → M)) (_ : Group G), DefinableGroup L G ∧ G.Finite ∧ Nonempty (G ≃* H) := by
  have : Infinite M := NoMaxOrder.infinite
  have : Infinite (Fin 1 → M) := Function.infinite_of_right
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin H
  let f : H ↪ (Fin 1 → M) :=
    e.toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding (Fin 1 → M)))
  let e' : range f ≃ H := (Equiv.ofInjective f f.injective).symm
  have hfin : (range f).Finite := finite_range f
  have := hfin.to_subtype
  refine ⟨range f, e'.group, ⟨definable_of_finite hfin, definable_of_finite ?_⟩, hfin, ⟨?_⟩⟩
  · let := e'.group
    refine (finite_range fun p : range f × range f =>
      (Sum.elim (Sum.elim (p.1 : Fin 1 → M) p.2) (p.1 * p.2 : range f) :
        (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → M)).subset ?_
    rintro z ⟨x, y, rfl⟩
    exact ⟨(x, y), rfl⟩
  · let := e'.group
    exact e'.mulEquiv

/-- **The assumption that `G` is perfect is needed.** In every o-minimal structure there is a
definable group in which every element lies in a proper definable normal subgroup. -/
theorem exists_definableGroup_without_normal_generator (L : Language.{u, v}) (M : Type w)
    [LinearOrder M] [NoMaxOrder M] [Nonempty M] [L.Structure M] :
    ∃ (G : Set (Fin 1 → M)) (_ : Group G), DefinableGroup L G ∧
      ∀ x : G, ∃ N : Subgroup G, N.Normal ∧ DefinableSubgroup L N ∧ x ∈ N ∧ N ≠ ⊤ := by
  obtain ⟨G, _, hG, hfin, ⟨e⟩⟩ :=
    exists_definableGroup_mulEquiv L M (Multiplicative (ZMod 2 × ZMod 2))
  have := hfin.to_subtype
  have hcomm (x y : G) : x * y = y * x := e.injective (by rw [map_mul, map_mul, mul_comm])
  have hsq (x : G) : x ^ 2 = 1 := e.injective (by
    rw [map_pow, map_one]
    generalize e x = y
    revert y
    decide)
  refine ⟨G, inferInstance, hG, fun x => ⟨Subgroup.zpowers x, ?_, ?_, Subgroup.mem_zpowers x, ?_⟩⟩
  · exact ⟨fun n hn g => by rwa [hcomm g n, mul_inv_cancel_right]⟩
  · exact definable_of_finite (toFinite _)
  · intro h
    have h₁ : Nat.card G = orderOf x := by
      rw [← Nat.card_zpowers, h, Subgroup.card_top]
    have h₂ : orderOf x ≤ 2 := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one (hsq x))
    have h₃ : Nat.card G = 4 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
      rfl
    omega

end P0068
