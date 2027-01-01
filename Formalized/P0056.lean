module

public import Formalized.P0056.Definable
public import Formalized.P0056.Sharp

/-!
# P0056: Ramsey numbers and the Erdős–Hajnal property in NIP structures

Let `M` be a NIP structure, and let `φ(x₁, x₂; z)` be a formula in which `x₁` and `x₂` are tuples of
the same length `d`. The question is:

Is there a number `c` such that, for all sufficiently large `n` and all parameters `b`, every
sequence of at least `n ^ c` elements of `M ^ d` has a subsequence `a₁, …, aₙ` for which the truth
value of `φ(aᵢ, aⱼ; b)` is the same for all `i < j`?

A. Chernikov, S. Starchenko and M. E. M. Thomas conjectured that the answer is yes (*Ramsey growth
in some NIP structures*, J. Inst. Math. Jussieu 20 (2021), 1–29, arXiv:1609.05951v3,
Conjecture 6.11; in their notation, `R*_φ(n) ≤ n ^ c`). For symmetric formulas this says that the
graphs that are definable in `M` have the Erdős–Hajnal property: there is a number `δ > 0` such
that, for every `b`, every finite induced subgraph with `n` vertices of the graph that is defined by
`φ(x₁, x₂; b)` has a clique or an independent set with at least `n ^ δ` vertices.

The answer is yes, because of a theorem on finite graphs. The *VC-dimension* of a graph is the
largest size of a set `S` of vertices such that every subset of `S` is of the form `S ∩ N(v)` for a
vertex `v`, where `N(v)` is the set of its neighbours.

* T. Nguyen, A. Scott and P. Seymour, *Induced subgraph density. VI. Bounded VC-dimension*, Adv.
  Math. 482 (2025), 110601, arXiv:2312.15572, Theorem 1.2: for every `k` there is `δ > 0` such that
  every graph `G` of VC-dimension at most `k` has a clique or an independent set with at least
  `|G| ^ δ` vertices. This was a conjecture of J. Fox, J. Pach and A. Suk.
* S. Hanneke and A. Shaeiri, *Shattering, Stars, and Thresholds*, arXiv:2612.37345, Theorem 7: we
  can take `δ = c / max 1 k` with a number `c > 0` that does not depend on `k`.

The theorems are theirs. Here is a formal proof, which follows the one of Hanneke and Shaeiri.

## The notions in Lean

* `L` is an arbitrary first-order language, and `M` is a nonempty structure for `L` of any size.
* `(L.completeTheory M).IsNIP` says that the complete theory of `M` is NIP. This is the definition
  of a NIP structure in the paper of Chernikov, Starchenko and Thomas. It means that for every
  formula `φ(x; y)` there is a number `k` such that `M` does not contain `k` tuples `b₁, …, bₖ` for
  which all sets of indices are of the form `{i | φ(a; bᵢ)}` (`P0056.isNIP_completeTheory_iff`).
* The variables of `φ : L.Formula ((Fin d ⊕ Fin d) ⊕ Fin m)` are divided into the tuples `x₁`, `x₂`
  and `z` of lengths `d`, `d` and `m`, and `φ.Realize (Sum.elim (Sum.elim x y) b)` says that
  `φ(x, y; b)` is true.
* A sequence of length `N` is a function `a` on `Fin N = {0, …, N - 1}`, and a subsequence of length
  `n` is given by a strictly increasing function `s : Fin n ↪o Fin N`.
* `P0056.vcDim G` is the VC-dimension of a finite graph `G`. It is `Finset.vcDim` in Mathlib for the
  family of all sets `N(v)`. `G.cliqueNum` and `G.indepNum` are the largest sizes of a clique and of
  an independent set.

## Main results

* `P0056.answer`: **the answer to the question.** The bound holds for all `n`, not only for large
  `n`, and the formula need not be symmetric.
* `P0056.exists_rpow_card_le_card`: the second form, for graphs that are defined by `φ(x₁, x₂; b)`
  on finite sets of `d`-tuples on which this relation is symmetric.
* `P0056.exists_forall_rpow_le_max_cliqueNum_indepNum`: the theorem on graphs of VC-dimension at
  most `k`, with the exponent `c / max 1 k`. It is proved in `Formalized.P0056.Graph`.
* `P0056.le_div_of_forall_rpow_le`: the order `1 / k` is best possible. If an exponent `δ` is
  correct for all graphs of VC-dimension at most `k`, then `δ ≤ 12 / k`. This follows from Theorem
  1.6 of J. Fox, J. Pach and A. Suk, *Erdős–Hajnal conjecture for graphs with bounded VC-dimension*,
  Discrete Comput. Geom. 61 (2019), 809–829, arXiv:1710.03745, with a better constant for large `k`.
  It is proved in `Formalized.P0056.Sharp`.

## The proof

* `Formalized.P0056.Shattering`: weighted counts of the sets that are shattered by a family of sets.
  If the family is large compared with its weighted count, then it has a large subfamily whose
  members are close to each other.
* `Formalized.P0056.Graph`: the theorem on graphs. By induction we construct large sets `Y` of
  vertices that are made from single vertices by joining two disjoint sets with all or with no edges
  between them. The product of the clique number and the independence number of such a set is at
  least its number of elements.
* `Formalized.P0056.Definable`: from formulas to graphs. We join two indices `i < j` of a sequence
  if `φ(aᵢ, aⱼ; b)` is true. Since `M` is NIP, one number bounds the VC-dimensions of all these
  graphs.
* `Formalized.P0056.Sharp`: the bound for the exponent, with a random graph.

There are the following differences from the proof of Hanneke and Shaeiri.

* They build two families of sets, one in each half of the vertices, by a procedure that doubles the
  weights of some vertices in every step, and then choose a pair that fits together. Here only two
  sets `Y₁` and `Y₂` are built, one after the other, and then only `Y₁` is made smaller: most of its
  vertices are adjacent to all or to none of the vertices in `Y₂`. This is possible because the
  graph is symmetric.
* They prove a more general theorem on sets with few edges or few non-edges. For cliques and
  independent sets the numbers of elements satisfy the better inequality `|Y| ≤ ω(Y) α(Y)`, and then
  any growth of the sets `Y` is sufficient.
* The number of elements of a family is compared with the square of its weighted count, and not with
  the third power. The constants are different. No attempt was made to find a good number `c`.
-/

@[expose] public section

open Finset FirstOrder Language

universe u v w

namespace P0056

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M] {d m : ℕ}

/-- **The answer to the question.** Let `M` be a NIP structure, and let `φ(x₁, x₂; z)` be a formula
in which `x₁` and `x₂` are tuples of the same length `d`. There is a number `c` such that, for all
numbers `n` and all parameters `b`, every sequence `a 0, …, a (N - 1)` of elements of `M ^ d` of
length `N ≥ n ^ c` has a subsequence of length `n` for which the truth value of `φ(a i, a j; b)` is
the same for all pairs `i < j` of indices of the subsequence. -/
theorem answer (hM : (L.completeTheory M).IsNIP) (φ : L.Formula ((Fin d ⊕ Fin d) ⊕ Fin m)) :
    ∃ c : ℕ, ∀ (n : ℕ) (b : Fin m → M) (N : ℕ), n ^ c ≤ N → ∀ a : Fin N → Fin d → M,
      ∃ s : Fin n ↪o Fin N,
        (∀ i j, i < j → φ.Realize (Sum.elim (Sum.elim (a (s i)) (a (s j))) b)) ∨
          ∀ i j, i < j → ¬ φ.Realize (Sum.elim (Sum.elim (a (s i)) (a (s j))) b) := by
  obtain ⟨δ, hδ, h⟩ := exists_homogeneous hM φ
  refine ⟨⌈δ⁻¹⌉₊, fun n b N hN a => ?_⟩
  obtain ⟨S, hS, hhom⟩ := h b N a
  have hn : n ≤ #S := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (n : ℝ) ≤ N ^ δ :=
      calc (n : ℝ) = n ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (⌈δ⁻¹⌉₊ * δ) := Real.rpow_le_rpow_of_exponent_le h1 (by
            rw [← inv_mul_cancel₀ hδ.ne']
            exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hδ.le)
        _ = ((n ^ ⌈δ⁻¹⌉₊ : ℕ) : ℝ) ^ δ := by
            rw [Real.rpow_mul (by positivity), Real.rpow_natCast, Nat.cast_pow]
        _ ≤ (N : ℝ) ^ δ := by
            gcongr
    exact_mod_cast h2.trans hS
  refine ⟨S.orderEmbOfCardLe hn, hhom.imp (fun h i j hij => ?_) fun h i j hij => ?_⟩
  all_goals
    exact h _ (S.orderEmbOfCardLe_mem hn i) _ (S.orderEmbOfCardLe_mem hn j)
      ((S.orderEmbOfCardLe hn).lt_iff_lt.2 hij)

/-- **Graphs that are definable in NIP structures have the Erdős–Hajnal property.** Let `M` be a NIP
structure, and let `φ(x₁, x₂; z)` be a formula in which `x₁` and `x₂` are tuples of the same length
`d`. There is a number `δ > 0` with the following property. Let `b` be a parameter, and let `V` be a
finite subset of `M ^ d` such that the relation `φ(x₁, x₂; b)` is symmetric on `V`. Then the graph
with the set of vertices `V` in which two different elements `x` and `y` are adjacent if
`φ(x, y; b)` is true has a clique or an independent set `S` with at least `|V| ^ δ` elements. -/
theorem exists_rpow_card_le_card (hM : (L.completeTheory M).IsNIP)
    (φ : L.Formula ((Fin d ⊕ Fin d) ⊕ Fin m)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (b : Fin m → M) (V : Finset (Fin d → M)),
      (∀ x ∈ V, ∀ y ∈ V, φ.Realize (Sum.elim (Sum.elim x y) b) →
        φ.Realize (Sum.elim (Sum.elim y x) b)) →
      ∃ S ⊆ V, (#V : ℝ) ^ δ ≤ #S ∧
        ((∀ x ∈ S, ∀ y ∈ S, x ≠ y → φ.Realize (Sum.elim (Sum.elim x y) b)) ∨
          ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ φ.Realize (Sum.elim (Sum.elim x y) b)) := by
  classical
  obtain ⟨δ, hδ, h⟩ := exists_homogeneous hM φ
  refine ⟨δ, hδ, fun b V hV => ?_⟩
  let a (i : Fin #V) : Fin d → M := V.equivFin.symm i
  have ha (i : Fin #V) : a i ∈ V := (V.equivFin.symm i).2
  have hinj : Function.Injective a := Subtype.val_injective.comp V.equivFin.symm.injective
  obtain ⟨S, hS, hhom⟩ := h b #V a
  refine ⟨S.image a, image_subset_iff.2 fun i _ => ha i, by rwa [card_image_of_injective _ hinj],
    hhom.imp (fun h => ?_) fun h => ?_⟩
  · simp only [forall_mem_image]
    intro i hi j hj hij
    rcases lt_or_gt_of_ne (ne_of_apply_ne a hij) with hlt | hlt
    · exact h i hi j hj hlt
    · exact hV _ (ha j) _ (ha i) (h j hj i hi hlt)
  · simp only [forall_mem_image]
    intro i hi j hj hij h'
    rcases lt_or_gt_of_ne (ne_of_apply_ne a hij) with hlt | hlt
    · exact h i hi j hj hlt h'
    · exact h j hj i hi hlt (hV _ (ha i) _ (ha j) h')

end P0056
