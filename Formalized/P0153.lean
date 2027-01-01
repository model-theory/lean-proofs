module

public import Formalized.P0153.Elements
public import Formalized.P0153.Examples
public import TauCeti.ModelTheory.BackAndForth.Karp

/-!
# P0153: few types over finite sets in monadically dependent classes

A class `C` of structures is *monadically independent* if every finite graph can be obtained from
some member of the class in three steps: colour its elements with a fixed finite number of colours,
define the edges by a fixed first-order formula, and take an induced subgraph. Otherwise `C` is
*monadically dependent*. For a structure `M` and a set `A ⊆ M`, let `Types k q (M/A)` be the set of
all types over `A` of quantifier rank `q` that are realized by `k`-tuples in `M`. The question is:

Let `C` be a monadically dependent class of structures in a finite relational language. Is there,
for all `k` and `q` and every `ε > 0`, a constant `c` such that

  `|Types k q (M/A)| ≤ c * |A| ^ (k + ε)`

for all `M ∈ C` and all finite nonempty sets `A ⊆ M`?

J. Dreier, N. Mählmann and S. Toruńczyk (*First-order model checking on monadically dependent graph
classes*, arXiv:2611.08143v2) conjectured that the answer is yes (Conjecture 6.10). For classes of
graphs they proved a bound that is polynomial in `|A|` (Theorem 5.4).

The answer is yes. This is the theorem `P0153.answer`.

## The notions in Lean

* Languages, structures and formulas are those of Mathlib. The language `L` has no function symbols
  and no constants (`L.IsRelational`), and it has only finitely many relation symbols
  (`Finite (Σ n, L.Relations n)`). A class of structures is a set `C` of structures whose underlying
  types belong to a fixed universe. The structures may be finite or infinite.
* `P0153.MonadicallyIndependent C` says that there are a number `n` and a formula `θ(x, y)` in the
  language `L` with `n` additional unary predicates such that every finite graph `H` is an induced
  subgraph of the following graph, for some `M ∈ C` and some interpretation of the predicates by
  subsets of `M`: two different elements `a` and `b` of `M` are adjacent if `θ(a, b)` or `θ(b, a)`
  is true. The predicates are the colours; they may overlap. `P0153.MonadicallyDependent C` is the
  negation. This is the definition of Dreier, Mählmann and Toruńczyk for classes of graphs, and of
  J. Duron, N. Mählmann and S. Toruńczyk (*Almost linear neighborhood complexity in monadically
  dependent classes, via UDTFS*, arXiv:2612.26832v1, Definition 2.2) for classes of structures.
* `P0153.typeOver q A b` is the type of quantifier rank `q` of the tuple `b` over the finite set
  `A`: the set of all formulas with parameters from `A` and of quantifier rank at most `q` that are
  true for `b`. (The quantifier rank is `BoundedFormula.foRank` from TauCeti, the depth of nesting
  of the quantifiers.) So `Types k q (M/A)` is the range of the function `P0153.typeOver q A` on the
  `k`-tuples. The theorem says that this set is finite, and it gives the bound for the number
  `Set.ncard` of its elements.

These definitions are in the file `Formalized.P0153.Defs`. The file `Formalized.P0153.Examples`
checks them. The class of all finite graphs is monadically independent, the class of all sets
without further structure is monadically dependent, and `|Types k q (M/A)| ≥ |A| ^ k` is always
true.

## Main results

* `P0153.answer`: the answer to the question.
* `P0153.exists_representatives`: the same result in terms of the back-and-forth game. There are at
  most `c * n ^ (k + ε)` tuples such that every `k`-tuple is equivalent to one of them over the
  given `n` parameters.
* `P0153.exists_codes`: types of quantifier rank `q` over `A` can be coded by tuples of elements of
  `A` of bounded length.
* `P0153.Uniform.tame`: in a monadically dependent class every formula on tuples, with any finite
  number of colours, has bounded VC-dimension.
* `P0153.exists_decode`: a set from a family of VC-dimension `d` can be described on every finite
  nonempty set `Y₀` by a number of elements of `Y₀` and of bits that depends only on `d`.
* `P0153.exists_linked`: in a graph with `n` vertices and at least `n ^ (1 + η)` edges, where `n` is
  large, a part of the edges codes any given small graph by walks of bounded length.

## The proof

The proof has the same three steps as the paper *Monadically dependent classes have few types over
finite sets*.

1. *Codes* (`Formalized.P0153.Codes`). Every type of quantifier rank `r` over `A` has a nonempty set
   of codes. They are tuples of elements of `A` of bounded length, together with an index from a
   finite set. Different types have no code in common, and formulas with a colour for `A` say which
   tuples are codes of the type of `b`. This is proved by induction on `r`.
2. *Elements* (`Formalized.P0153.Elements`). We choose sets `U 1, …, U d ⊆ A` such that for a large
   part of the types of single elements exactly one code belongs to `U 1 × ⋯ × U d`. If there were
   too many types, then there would be a dense graph on a subset of `A` whose edges are pairs of
   entries of these codes, and formulas with colours would define all finite graphs in the
   structures of `C` (`Formalized.P0153.Sparse`).
3. *Tuples* (this file). The passage from single elements to `k`-tuples is by induction on `k`.

The paper uses three theorems from the literature. Here they are replaced by direct proofs, which
use neither theories nor compactness.

* Formulas on tuples have bounded VC-dimension in a monadically dependent class. This is a theorem
  of Baldwin and Shelah. In `Formalized.P0153.Nip` it is proved by induction on the number of
  variables.
* Types over finite sets are uniformly definable if the formula has bounded VC-dimension. This is a
  theorem of Eshel and Kaplan. Here it is a statement on families of sets, `P0153.exists_decode`,
  and it is proved in the files `VC`, `Approx`, `Teaching` and `Compression`. As in their paper, the
  proof combines the sample compression schemes of Moran and Yehudayoff with teaching sequences.
* Graphs with many edges contain subdivisions with short paths. More precisely, for every even
  number `ℓ ≥ 2` and every finite graph `F` there is a constant `c` such that every graph with `n`
  vertices and more than `c * n ^ (1 + 1 / ℓ)` edges contains the subdivision of `F` in which every
  edge is replaced by a path of `ℓ` edges. The paper takes this from O. Janzer, *The extremal number
  of longer subdivisions*, Bull. London Math. Soc. 53 (2021), 108–118, Theorem 1.6. An earlier
  theorem of this kind is due to T. Jiang. Here a weaker statement is proved and used, the theorem
  `P0153.exists_linked`: a large graph with at least `n ^ (1 + η)` edges has a set of edges from
  which `F` can be read off by means of walks whose length depends only on `η`. The proof is in the
  files `Growth` and `Linked`. As in the paper, the edges come from elements of the structures in
  `C`, and so colours can mark them.

There are three smaller differences. A code has an index from a finite set in addition to the tuple
of elements of `A`, and `A` may have only one element; in the paper a code is only a tuple, and `A`
has at least two elements. Types of quantifier rank `r` are compared by means of the back-and-forth
game of TauCeti, and formulas with parameters occur only at the end
(`P0153.typeOver_eq_of_sameType`). The sets `U j` are also chosen at random, but by means of random
colourings of `A` (`Formalized.P0153.Select`).

Two more results of the paper are proved in files that are not imported here. The number `ε` cannot
be omitted, not even for graphs (`P0153.exists_class_without_bound` in `Formalized.P0153.Sharp`). In
a complete monadically NIP theory without finite models, the VC-density of every formula is at most
the number of its parameter variables (`P0153.vc_eq` in `Formalized.P0153.Theories`).
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

namespace P0153

variable {L : Language.{u, v}} [L.IsRelational] {C : Set (CategoryTheory.Bundled.{w} L.Structure)}

/-! ### The back-and-forth game and types -/

/-- Two tuples that are equivalent at level `r` of the back-and-forth game satisfy the same formulas
of quantifier rank at most `r`. -/
theorem realize_iff_of_bfEquiv {M : Type w} [L.Structure M] {n r : ℕ} (φ : L.Formula (Fin n))
    (hφ : φ.foRank ≤ r) {a b : Fin n → M}
    (h : TauCeti.BFEquiv (L := L) (r : Ordinal.{0}) n a b) : φ.Realize a ↔ φ.Realize b := by
  rw [← Formula.realize_relabel_sumInr (v := Empty.elim),
    ← Formula.realize_relabel_sumInr (v := Empty.elim),
    ← BoundedFormula.realize_toInf (ι := PUnit.{1}),
    ← BoundedFormula.realize_toInf (ι := PUnit.{1})]
  exact h.realize_iff_of_qrank_le _ (by simpa using hφ) _ _

/-- Let `A` be a finite set with `n` elements. If two `k`-tuples have the same type of quantifier
rank `q` over the elements of `A` in the sense of the back-and-forth game (`P0153.SameType`), then
they have the same type of quantifier rank `q` over `A`. -/
theorem typeOver_eq_of_sameType {M : Type w} [L.Structure M] {k n q : ℕ} {A : Finset M}
    (e : A ≃ Fin n) {v₁ v₂ : Fin k → M}
    (h : SameType (L := L) q (fun i => (e.symm i : M)) v₁ v₂) :
    typeOver (L := L) q A v₁ = typeOver q A v₂ := by
  have key (v : Fin k → M) : (Sum.elim (↑) v : A ⊕ Fin k → M) =
      Fin.append (fun i => (e.symm i : M)) v ∘
        Sum.elim (fun x => Fin.castAdd k (e x)) (Fin.natAdd n) := by
    funext x
    rcases x with x | x <;> simp
  ext φ
  refine and_congr_right fun hφ => ?_
  rw [key v₁, key v₂, ← Formula.realize_relabel, ← Formula.realize_relabel]
  exact realize_iff_of_bfEquiv _ ((BoundedFormula.foRank_relabel _ _).trans_le hφ) h

/-! ### Tuples -/

/-- Let `C` be a monadically dependent class of structures in a finite relational language. For all
`k` and `q` and every `ε > 0` there is a constant `c` with the following property. For every
sequence of `n ≥ 1` parameters in a structure `M ∈ C` there is a set `B` of at most
`c * n ^ (k + ε)` tuples such that every `k`-tuple in `M` has the same type of quantifier rank `q`
over the parameters as some element of `B`. -/
theorem exists_representatives [Finite (Σ n, L.Relations n)] (hC : MonadicallyDependent C)
    (k : ℕ) : ∀ (q : ℕ) (ε : ℝ), 0 < ε → ∃ c : ℝ, 0 ≤ c ∧ ∀ M ∈ C, ∀ n : ℕ, 0 < n →
      ∀ a : Fin n → M, ∃ B : Finset (Fin k → M), (B.card : ℝ) ≤ c * (n : ℝ) ^ ((k : ℝ) + ε) ∧
        ∀ x, ∃ y ∈ B, SameType (L := L) q a x y := by
  classical
  induction k with
  | zero =>
    intro q ε hε
    refine ⟨1, zero_le_one, fun M _ n hn a => ⟨{Fin.elim0}, ?_, fun x => ?_⟩⟩
    · have : (1 : ℝ) ≤ (n : ℝ) ^ (((0 : ℕ) : ℝ) + ε) :=
        Real.one_le_rpow (by exact_mod_cast hn) (by push_cast; positivity)
      simpa using this
    · exact ⟨_, Finset.mem_singleton_self _, Subsingleton.elim x Fin.elim0 ▸ SameType.refl _ _ _⟩
  | succ k ih =>
    -- We choose representatives `e` of the first entries, for the quantifier rank `q + k`. For each
    -- of them we choose representatives of the other entries over the parameters `a` and `e`.
    intro q ε hε
    obtain ⟨c₁, hc₁, h₁⟩ := exists_representatives_one (L := L) hC (q + k) (half_pos hε)
    obtain ⟨c₂, hc₂, h₂⟩ := ih q (ε / 2) (half_pos hε)
    refine ⟨c₁ * (c₂ * 2 ^ ((k : ℝ) + ε / 2)), by positivity, fun M hM n hn a => ?_⟩
    obtain ⟨B₁, hB₁, hB₁'⟩ := h₁ M hM n hn a
    choose B₂ hB₂ hB₂' using fun e : M =>
      h₂ M hM (n + 1) n.succ_pos (Fin.snoc a e : Fin (n + 1) → M)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨B₁.biUnion fun e => (B₂ e).image fun y => (Fin.cons e y : Fin (k + 1) → M), ?_,
      fun x => ?_⟩
    · have h3 : ∀ e, ((B₂ e).card : ℝ) ≤
          c₂ * (2 ^ ((k : ℝ) + ε / 2) * n ^ ((k : ℝ) + ε / 2)) := by
        intro e
        refine (hB₂ e).trans ?_
        rw [← Real.mul_rpow zero_le_two (Nat.cast_nonneg n)]
        gcongr
        push_cast
        linarith
      calc ((B₁.biUnion fun e => (B₂ e).image fun y => (Fin.cons e y : Fin (k + 1) → M)).card : ℝ)
          ≤ ∑ e ∈ B₁, ((B₂ e).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun e _ => Finset.card_image_le)
        _ ≤ B₁.card * (c₂ * (2 ^ ((k : ℝ) + ε / 2) * n ^ ((k : ℝ) + ε / 2))) := by
            rw [← nsmul_eq_mul]
            exact Finset.sum_le_card_nsmul _ _ _ fun e _ => h3 e
        _ ≤ c₁ * n ^ (1 + ε / 2) * (c₂ * (2 ^ ((k : ℝ) + ε / 2) * n ^ ((k : ℝ) + ε / 2))) := by
            gcongr
        _ = c₁ * (c₂ * 2 ^ ((k : ℝ) + ε / 2)) * (n ^ (1 + ε / 2) * n ^ ((k : ℝ) + ε / 2)) := by
            ring
        _ = c₁ * (c₂ * 2 ^ ((k : ℝ) + ε / 2)) * n ^ (((k + 1 : ℕ) : ℝ) + ε) := by
            rw [← Real.rpow_add (by linarith)]
            congr 2
            push_cast
            ring
    · obtain ⟨e, he, hxe⟩ := hB₁' (x 0)
      have h4 : TauCeti.BFEquiv (L := L) ((q : Ordinal.{0}) + k) (n + 1)
          (Fin.snoc a (x 0) : Fin (n + 1) → M) (Fin.snoc a e) := by
        have := hxe
        rw [SameType, Fin.append_right_eq_snoc, Fin.append_right_eq_snoc, Nat.cast_add] at this
        exact this
      -- The other entries of `x` can be answered by `k` moves of the game.
      obtain ⟨y, hy⟩ := h4.exists_bfEquiv_append k (Fin.tail x)
      obtain ⟨z, hz, hyz⟩ := hB₂' e y
      refine ⟨Fin.cons e z, Finset.mem_biUnion.2 ⟨e, he, Finset.mem_image_of_mem _ hz⟩, ?_⟩
      have h5 := (hy.trans hyz).comp (Fin.cast (by omega) : Fin (n + (k + 1)) → Fin (n + 1 + k))
      rw [SameType, ← Fin.cons_self_tail x, Fin.append_right_cons, Fin.append_right_cons]
      exact h5

/-! ### The theorem -/

/-- **Theorem** (the conjecture of Dreier, Mählmann and Toruńczyk). Let `C` be a monadically
dependent class of structures in a finite relational language. For all `k` and `q` and every
`ε > 0` there is a constant `c` with the following property. For every structure `M ∈ C` and every
finite nonempty set `A ⊆ M`, the `k`-tuples in `M` have only finitely many types of quantifier rank
`q` over `A`, and the number of these types is at most `c * |A| ^ (k + ε)`. -/
theorem answer {L : Language.{u, v}} [L.IsRelational] [Finite (Σ n, L.Relations n)]
    {C : Set (CategoryTheory.Bundled.{w} L.Structure)} (hC : MonadicallyDependent C) (k q : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, ∀ M ∈ C, ∀ A : Finset M, A.Nonempty →
      (Set.range (typeOver (L := L) q A : (Fin k → M) → _)).Finite ∧
      ((Set.range (typeOver (L := L) q A : (Fin k → M) → _)).ncard : ℝ) ≤
        c * (A.card : ℝ) ^ ((k : ℝ) + ε) := by
  obtain ⟨c, -, h⟩ := exists_representatives (L := L) hC k q ε hε
  refine ⟨c, fun M hM A hA => ?_⟩
  obtain ⟨B, hB, hB'⟩ := h M hM A.card hA.card_pos fun i => (A.equivFin.symm i : M)
  have hsub : Set.range (typeOver (L := L) q A : (Fin k → M) → _) ⊆ typeOver q A '' B := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hxy⟩ := hB' x
    exact ⟨y, hy, (typeOver_eq_of_sameType A.equivFin hxy).symm⟩
  have hfin := B.finite_toSet.image (typeOver (L := L) (k := k) q A)
  refine ⟨hfin.subset hsub, le_trans ?_ hB⟩
  have := (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_image_le B.finite_toSet)
  rw [Set.ncard_coe_finset] at this
  exact_mod_cast this

end P0153
