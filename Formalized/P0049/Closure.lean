module

public import Mathlib.Data.W.Cardinal
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Sets that are closed under operations of infinite arity

Let `K` be an infinite set, and let `G` be an operation that assigns to every family `f : K → X` a
subset of `X` with at most `2 ^ |K|` elements. Then every subset of `X` with at most `2 ^ |K|`
elements is contained in a set `N` of this size that is closed under `G`: if all members of the
family `f` lie in `N`, then `G f` is a subset of `N`.

* `P0049.exists_closed_set`: the theorem.
-/

public section

universe w

open Cardinal Set

namespace P0049

/-- Every set with at most `2 ^ |K|` elements is contained in a set of this size that is closed
under a given operation on families that are indexed by `K`. The elements of the closure are the
values of well-founded trees: a leaf stands for an element of the given set, and every other node
has the branches `K` and a label that selects an element of the value of the operation. -/
theorem exists_closed_set {X K : Type w} [Infinite K] (N₀ : Set X) (hN₀ : #N₀ ≤ 2 ^ #K)
    (G : (K → X) → Set X) (hG : ∀ f, #(G f) ≤ 2 ^ #K) :
    ∃ N : Set X, N₀ ⊆ N ∧ #N ≤ 2 ^ #K ∧ ∀ f : K → X, range f ⊆ N → G f ⊆ N := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨N₀, Subset.rfl, hN₀, fun _ _ x _ => (hX.false x).elim⟩
  have hK : ℵ₀ ≤ #K := aleph0_le_mk K
  have h2 : ℵ₀ ≤ 2 ^ #K := hK.trans (cantor _).le
  -- the elements of `G f` are enumerated by the subsets of `K`
  have he (f : K → X) : ∃ e : Set K → X, G f ⊆ range e := by
    have h : #(G f) ≤ #(Set K) := by rw [mk_set]; exact hG f
    obtain ⟨g⟩ := h
    classical
    refine ⟨fun z => if h : ∃ x : G f, g x = z then (h.choose : X) else x₀, fun x hx => ?_⟩
    have h : ∃ x' : G f, g x' = g ⟨x, hx⟩ := ⟨_, rfl⟩
    refine ⟨g ⟨x, hx⟩, ?_⟩
    dsimp only
    rw [dite_eq_left h, g.injective h.choose_spec]
  choose e he using he
  let β : N₀ ⊕ Set K → Type w := Sum.elim (fun _ => PEmpty) fun _ => K
  let val : WType β → X := WType.elim X fun a => match a with
    | ⟨.inl x, _⟩ => x
    | ⟨.inr z, f⟩ => e f z
  refine ⟨range val, fun x hx => ⟨.mk (.inl ⟨x, hx⟩) PEmpty.elim, rfl⟩, mk_range_le.trans ?_,
    fun f hf x hx => ?_⟩
  · refine WType.cardinalMk_le_of_le ((sum_le_mk_mul_iSup _).trans
      (mul_le_of_le h2 ?_ (ciSup_le' ?_)))
    · rw [mk_sum, lift_id, lift_id, mk_set]
      exact add_le_of_le h2 hN₀ le_rfl
    · rintro (a | a)
      · simpa [β] using one_le_aleph0.trans h2
      · change (2 ^ #K) ^ #K ≤ 2 ^ #K
        rw [← power_mul, mul_eq_self hK]
  · choose t ht using fun k => hf (mem_range_self k)
    obtain ⟨z, rfl⟩ := he f hx
    refine ⟨.mk (.inr z) t, ?_⟩
    change e (fun k => val (t k)) z = e f z
    rw [funext ht]

end P0049
