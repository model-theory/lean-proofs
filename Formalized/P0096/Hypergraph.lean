module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Countable
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.Finset

/-!
# P0096: a countable random `n`-partite hypergraph

The set of vertices of every part is `ℕ`, and an edge is an `n`-tuple of natural numbers.

## Main statement

* `P0096.exists_hypergraph`: there is a set of `n`-tuples of natural numbers with the extension
  property: for every part `l` and for finite sets `S` and `S'` of tuples that differ outside of the
  `l`-th entry there is a vertex `i` in the part `l` such that all tuples in `S` become edges if the
  `l`-th entry is replaced by `i`, and no tuple in `S'` does.
-/

@[expose] public section

namespace P0096

/-- A countable random `n`-partite hypergraph. -/
theorem exists_hypergraph (n : ℕ) : ∃ E : Set (Fin n → ℕ), ∀ (l : Fin n)
    (S S' : Finset (Fin n → ℕ)) (X : Finset ℕ), (∀ e ∈ S, ∀ e' ∈ S', ∃ r, r ≠ l ∧ e r ≠ e' r) →
      ∃ i, i ∉ X ∧ (∀ e ∈ S, Function.update e l i ∈ E) ∧ ∀ e ∈ S', Function.update e l i ∉ E := by
  classical
  obtain ⟨c, hc⟩ := exists_surjective_nat (Finset (Fin n → ℕ))
  let code : ℕ → Finset (Fin n → ℕ) := fun m ↦ c m.unpair.1
  refine ⟨{e | ∃ l, (∀ r, r ≠ l → e r < e l) ∧ Function.update e l 0 ∈ code (e l)},
    fun l S S' X hSS ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hc (S.image fun e ↦ Function.update e l 0)
  let b : ℕ := (X.sup id + (S ∪ S').sup fun e ↦ Finset.univ.sup e) + 1
  let i := Nat.pair i₀ b
  have hib : b ≤ i := Nat.right_le_pair _ _
  have hicode : code i = S.image fun e ↦ Function.update e l 0 := by
    simp only [code, i, Nat.unpair_pair]
    exact hi₀
  have hlt : ∀ e ∈ S ∪ S', ∀ r, e r < i := by
    intro e he r
    have h1 : e r ≤ (S ∪ S').sup fun e ↦ Finset.univ.sup e :=
      (Finset.le_sup (Finset.mem_univ r)).trans
        (Finset.le_sup (f := fun e ↦ Finset.univ.sup e) he)
    omega
  refine ⟨i, fun hi ↦ ?_, fun e he ↦ ⟨l, fun r hr ↦ ?_, ?_⟩, ?_⟩
  · have h1 : i ≤ X.sup id := Finset.le_sup (f := id) hi
    omega
  · rw [Function.update_self, Function.update_of_ne hr]
    exact hlt e (Finset.mem_union_left _ he) r
  · rw [Function.update_self, Function.update_idem, hicode]
    exact Finset.mem_image_of_mem _ he
  · rintro e he ⟨l', h1, h2⟩
    have hl : l' = l := by
      by_contra hl
      have h3 := h1 l (Ne.symm hl)
      rw [Function.update_self, Function.update_of_ne hl] at h3
      exact absurd (hlt e (Finset.mem_union_right _ he) l') (not_lt.2 h3.le)
    subst hl
    rw [Function.update_self, Function.update_idem, hicode] at h2
    obtain ⟨e₁, he₁, h3⟩ := Finset.mem_image.1 h2
    obtain ⟨r, hr, h4⟩ := hSS e₁ he₁ e he
    refine h4 ?_
    have h5 := congrFun h3 r
    rwa [Function.update_of_ne hr, Function.update_of_ne hr] at h5

end P0096
