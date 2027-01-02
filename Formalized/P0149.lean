module

public import Formalized.P0149.LowerBound
public import Formalized.P0149.Original

/-!
# P0149. Localized packing with one subspace per translate

C. Terry and J. Wolf, *A localized packing lemma for sets of bounded VC₂-dimension*,
Conjecture 1.5, ask for the conclusion of Theorem 1.4 with one subspace for each
translate. G. Jagiella, *Single-subspace localized packing at VC₂ dimension one*,
Theorem 1.2, gives a negative answer for every `k ≥ 2`.

The proof here follows that construction. It uses the square of the logarithm
in the conjecture. We choose the additive gap in the output dimension before
choosing the error tolerance. This suffices to disprove the bound for any
constant inside the logarithm. The sharper asymptotic lower bound in the paper
is not asserted here.

* `Shatters A k` means that translates of `A` cut out all subsets of a grid of sums.
* `HasPacking` chooses a single list of representatives for all translates and
  one subspace per translate. Its set `covered` is a union of whole cosets by
  `mem_covered_add`. Every additive subgroup is a subspace by `exists_space`.
* `lower_bound` works for any finite bound on the length of the list once the
  error tolerance has been chosen. A quadratic fibre supplies the counterexample.
* `answer` also settles the case of a grid of side one. The argument works for
  every prime, including two.
* `coset_answer` gives the same conclusion in terms of an actual family of cosets.
-/

@[expose] public section

namespace P0149

/-- One subspace per translate is insufficient once two-by-two grids are allowed
in the test for shattering. -/
theorem not_packing (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 2 ≤ k) :
    ¬ PackingConjecture p k := by
  rintro ⟨C, hC, h⟩
  obtain ⟨ε, hε, he, hbad⟩ := lower_bound p hk hC
  obtain ⟨N, hN⟩ := h ε hε he
  obtain ⟨M, hM⟩ := hbad (C * ε ^ (-C))
  obtain ⟨A, ha, hb⟩ := hM (max M N) (le_max_left _ _)
  exact hb (hN _ (le_max_right _ _) A ha)

/-- The proposed packing bound holds exactly for side length one. -/
theorem answer (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    PackingConjecture p k ↔ k = 1 := by
  constructor
  · intro h
    by_contra hn
    exact not_packing p (by omega : 2 ≤ k) h
  · rintro rfl
    exact packingConjecture_one p

/-- The answer with a positive number of representatives, an additive subgroup
and a collection of its cosets for every translate. -/
theorem coset_answer (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    CosetConjecture p k ↔ k = 1 :=
  (packingConjecture_iff_cosetConjecture p k).symm.trans (answer p k hk)

end P0149
