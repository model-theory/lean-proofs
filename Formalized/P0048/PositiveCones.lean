module

public import Formalized.Common.Burden
public import Formalized.P0048.Defs
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import TauCeti.Algebra.Order.Ring.Ordering.Space
import Formalized.P0048.Burden

/-!
# P0048: the burden and the number of orders

An order of a field is determined by the set of the elements `x ≥ 0`, its *positive cone*. Here the
orders of a field `K` are described as subsets of `K` in this way (`P0048.orders`), without other
notions. The sets in `P0048.orders K` are exactly the sets of the elements `x ≥ 0` for the linear
orders that make `K` an ordered field (`P0048.mem_orders_iff`).

With this description the theorem of S. Montenegro on the burden (*Pseudo real closed fields, pseudo
p-adically closed fields and NTP₂*, Ann. Pure Appl. Logic 168 (2017), arXiv:1411.7654, Theorem 4.22)
has the following form (`P0048.isBurden_ncard_orders`). Let `K` be a bounded pseudo real closed
field that has at least one order. Then it has only finitely many orders, and the burden of its
theory in one variable is the number of its orders. The characteristic of `K` is zero, because `K`
has an order.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti

universe u

namespace P0048

/-- The *orders* of the field `K`. An order is given by the set `P` of the elements `x ≥ 0`. These
sets `P` are closed under addition and multiplication, they contain `x` or `-x` for every `x`, and
they contain both only for `x = 0`. -/
def orders (K : Type u) [Field K] : Set (Set K) :=
  {P | (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P ∧ x * y ∈ P) ∧
    ∀ x, (x ∈ P ∨ -x ∈ P) ∧ (x ∈ P → -x ∈ P → x = 0)}

variable {K : Type u} [Field K]

/-- The set of the elements `x ≥ 0` for an order of `K` belongs to `P0048.orders K`. -/
theorem cone_mem_orders (P : OrderingSpace K) : (P.cone : Set K) ∈ orders K :=
  ⟨fun _ hx _ hy => ⟨P.cone.add_mem hx hy, P.cone.mul_mem hx hy⟩,
    fun x => ⟨P.mem_or_neg_mem x, P.eq_zero_of_mem_of_neg_mem⟩⟩

/-- Every set in `P0048.orders K` is the set of the elements `x ≥ 0` for an order of `K`. -/
theorem exists_cone_eq {P : Set K} (hP : P ∈ orders K) :
    ∃ Q : OrderingSpace K, (Q.cone : Set K) = P := by
  obtain ⟨h₁, h₂⟩ := hP
  have h0 : (0 : K) ∈ P := by simpa using (h₂ 0).1
  have h1 : (1 : K) ∈ P := by
    rcases (h₂ 1).1 with h | h
    · exact h
    · simpa using (h₁ _ h _ h).2
  let C : Subsemiring K :=
    { carrier := P
      mul_mem' := fun hx hy => (h₁ _ hx _ hy).2
      one_mem' := h1
      add_mem' := fun hx hy => (h₁ _ hx _ hy).1
      zero_mem' := h0 }
  have hC (x : K) : x ∈ C.support ↔ x = 0 := by
    rw [Subsemiring.mem_support]
    refine ⟨fun h => (h₂ x).2 h.1 h.2, ?_⟩
    rintro rfl
    exact ⟨h0, by rwa [neg_zero]⟩
  refine ⟨⟨C, Subsemiring.isSpanning_def.2 fun x => (h₂ x).1, fun h => ?_, fun {x y} h => ?_⟩, rfl⟩
  · have h3 : (1 : K) ∈ C.support := h ▸ trivial
    exact one_ne_zero ((hC 1).1 h3)
  · rw [hC] at h
    rw [hC, hC]
    exact mul_eq_zero.1 h

/-- The sets in `P0048.orders K` are the sets of the elements `x ≥ 0` for the linear orders that
make `K` an ordered field. -/
theorem mem_orders_iff {P : Set K} :
    P ∈ orders K ↔ ∃ (_ : LinearOrder K) (_ : IsStrictOrderedRing K), P = {x | 0 ≤ x} := by
  constructor
  · intro hP
    obtain ⟨Q, rfl⟩ := exists_cone_eq hP
    exact ⟨Q.linearOrder, Q.isStrictOrderedRing_linearOrder,
      Set.ext fun x => Q.linearOrder_nonneg_iff.symm⟩
  · rintro ⟨_, _, rfl⟩
    refine ⟨fun x hx y hy => ⟨add_nonneg hx hy, mul_nonneg hx hy⟩, fun x => ⟨?_, fun h h' => ?_⟩⟩
    · exact (le_total 0 x).imp id neg_nonneg.2
    · exact le_antisymm (neg_nonneg.1 h') h

/-- The sets in `P0048.orders K` correspond to the orders of `K` in the sense of the library. -/
theorem exists_equiv_orders (K : Type u) [Field K] : Nonempty (OrderingSpace K ≃ orders K) := by
  refine ⟨Equiv.ofBijective (fun P => ⟨P.cone, cone_mem_orders P⟩) ⟨fun P Q h => ?_, fun P => ?_⟩⟩
  · exact OrderingSpace.ext (SetLike.coe_injective (congrArg Subtype.val h))
  · obtain ⟨Q, hQ⟩ := exists_cone_eq P.2
    exact ⟨Q, Subtype.ext hQ⟩

/-- **Theorem** (S. Montenegro, Theorem 4.22). Let `K` be a bounded pseudo real closed field that
has at least one order. Then `K` has only finitely many orders, and the burden of its theory in one
variable is the number of its orders. -/
theorem isBurden_ncard_orders [CompatibleRing K] (hK : IsPRC K) (hb : IsBounded K)
    (h : (orders K).Nonempty) : (orders K).Finite ∧
      (Language.ring.completeTheory K).IsBurden (Fin 1) ((orders K).ncard : Cardinal.{0}) := by
  obtain ⟨e⟩ := exists_equiv_orders K
  have hne : Nonempty (OrderingSpace K) := ⟨e.symm ⟨_, h.some_mem⟩⟩
  have hchar : CharZero K := by
    let P : OrderingSpace K := Classical.arbitrary _
    let := P.linearOrder
    have := P.isStrictOrderedRing_linearOrder
    exact IsStrictOrderedRing.toCharZero
  obtain ⟨hfin, hburden⟩ := isBurden_of_isBounded hK hb
  refine ⟨Set.finite_coe_iff.1 (Finite.of_equiv _ e), ?_⟩
  rwa [← Nat.card_coe_set_eq, ← Nat.card_congr e]

end P0048
