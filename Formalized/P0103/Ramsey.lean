module

public import Formalized.P0103.Defs
import TauCeti.Combinatorics.Ramsey.Simultaneous

/-!
# Finite sequences that are indiscernible for finitely many formulas

By the theorem of Ramsey, every sufficiently long finite sequence of tuples has a subsequence of a
given length that is `Δ(C)`-indiscernible. The length that is needed depends only on `Δ` and on a
bound for the size of `C`, but not on the structure.

* `FirstOrder.Language.exists_forall_exists_isIndiscernibleFor`: the theorem, for the entries of a
  tuple of a given length in the place of `C`.
* `FirstOrder.Language.exists_subset_range`: every finite set with at most `n` elements is contained
  in the set of the entries of a tuple of length `n`.
-/

@[expose] public section

universe u v w u₂

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {β : Type u₂}

/-- **Finite indiscernible subsequences.** For every finite set `Δ` of formulas and all numbers `N`
and `n` there is a number `R` with the following property. In every structure, for all elements
`z₀, …, z_{N-1}`, every sequence of `R` tuples has a subsequence of length `n` that is
indiscernible for `Δ` over these elements. -/
theorem exists_forall_exists_isIndiscernibleFor (Δ : Finset (SequenceFormula L β)) (N n : ℕ) :
    ∃ R : ℕ, ∀ (M : Type w) [L.Structure M] (z : Fin N → M) (b : Fin R → β → M),
      ∃ e : Fin n ↪o Fin R, IsIndiscernibleFor Δ (range z) fun i => b (e i) := by
  classical
  -- the colour of an increasing sequence of `j` indices: the truth values of all formulas in `Δ`
  -- with `j` tuples of variables, for all choices of parameters among `z₀, …, z_{N-1}`
  let κ (j : ℕ) : Type _ := ∀ θ : Δ, (Fin θ.1.2.1 → Fin N) → Prop
  obtain ⟨R, -, hR⟩ := Fin.exists_orderEmbedding_simultaneous_ramsey (Δ.sup Sigma.fst) n κ
  refine ⟨R, fun M _ z b => ?_⟩
  obtain ⟨e, he⟩ := hR fun j s θ σ => ∃ h : θ.1.1 = j, θ.1.2.2.Realize
    (Sum.elim (fun p => b (s (Fin.cast h p.1)) p.2) (z ∘ σ))
  refine ⟨e, fun θ hθ c hc f g hf hg => ?_⟩
  choose σ hσ using hc
  obtain rfl : z ∘ σ = c := funext hσ
  have := congr_fun (congr_fun (he θ.1 (Finset.le_sup (f := Sigma.fst) hθ)
    (OrderEmbedding.ofStrictMono f hf) (OrderEmbedding.ofStrictMono g hg)) ⟨θ, hθ⟩) σ
  simpa using this

/-- A finite set with at most `n` elements is contained in the range of a tuple of length `n`. -/
theorem exists_subset_range {M : Type*} [Nonempty M] (E : Finset M) {n : ℕ} (h : E.card ≤ n) :
    ∃ z : Fin n → M, (E : Set M) ⊆ range z := by
  classical
  refine ⟨fun i => if hi : (i : ℕ) < E.card then (E.equivFin.symm ⟨i, hi⟩).1 else
    Classical.arbitrary M, fun x hx => ?_⟩
  have hx' := (E.equivFin ⟨x, hx⟩).2
  exact ⟨⟨E.equivFin ⟨x, hx⟩, hx'.trans_le h⟩, by simp [hx']⟩

end FirstOrder.Language
