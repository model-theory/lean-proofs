module

public import Formalized.P0047.IntersectionClosed
public import Formalized.P0047.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# P0047: a chain condition for subgroups that need not be normal, in NTP₂ theories

Let `G` be a group that is definable in a model of an NTP₂ theory, and let `Hᵢ`, for `i < ω`, be a
uniformly definable family of subgroups of `G`. This means that there is one formula `φ(x; y)` such
that every `Hᵢ` is defined by the formula `φ(x; aᵢ)` for some tuple `aᵢ`. The question is:

Is there an index `j` such that the intersection of all `Hᵢ` has finite index in the intersection of
all `Hᵢ` with `i ≠ j`?

A. Chernikov, I. Kaplan and P. Simon proved this for families of normal subgroups, and they used it
to show that an NTP₂ field has only finitely many Artin–Schreier extensions (*Groups and fields with
NTP₂*, Proc. Amer. Math. Soc. 143 (2015), 395–406, arXiv:1212.6213v2, Lemma 2.1 and Theorem 3.1).
They asked whether the assumption that the subgroups are normal can be omitted (Problem 2.2).

The answer is yes. Moreover, there is a bound that depends only on the theory and on the formulas:
for some number `n`, there are fewer than `n` indices `j` for which the index is infinite or at
least `n`.

## The notions in Lean

* `T.IsNTP2` means that the theory `T` is NTP₂: no formula `φ(x; y)`, where `x` and `y` are finite
  tuples of variables, has the tree property of the second kind in a model of `T`. The language is
  arbitrary, and `T` need not be complete.
* *Definable* always means definable with parameters.
* A group that is definable in the structure `𝕄` or in `𝕄^eq` is given by the structure
  `L.InterpGroup 𝕄 Γ`. It consists of a definable set `G.carrier` of tuples from `𝕄` and a map
  `G.proj` from this set onto the group `Γ` such that equality and multiplication in `Γ` are
  definable relations between the tuples that represent the elements. The groups that are definable
  in `𝕄` are the case where every element is represented by a single tuple. For these groups the
  answer is also stated literally: `G` is a definable set of `n`-tuples from `𝕄` with a group
  operation that has a definable graph.
* The uniformly definable family is given by a definable set `S` of pairs of tuples and by tuples
  `a i`. An element of the group that is represented by the tuple `x` belongs to `H i` if and only
  if `(x, a i) ∈ S`. Parameters from `𝕄^eq` do not give more families, because we can replace them
  by tuples that represent them.
* `⨅ i, H i` is the intersection of all `H i`, and `⨅ i ≠ j, H i` is the intersection of all `H i`
  with `i ≠ j`. Nothing is assumed about the definability of these intersections.
* `K.relIndex K'` is the index of `K ∩ K'` in `K'` if this index is finite, and it is `0` if the
  index is infinite. So `K.relIndex K' ≠ 0` says that the index is finite.

In the uniform statements, the groups live in different models but are defined by the same formulas.
Such a collection of formulas `F` has the type `L.GroupFormulas κ π`, and `F.Defines c proj` says
that the formulas `F` with the parameters `c` define a group, where `proj` maps a tuple to the
element that it represents. Every group that is definable in `𝕄` or in `𝕄^eq` is defined by such
formulas (`FirstOrder.Language.InterpGroup.exists_defines`).

## Main results

* `P0047.exists_relIndex_ne_zero`: **the answer to the question.**
* `P0047.exists_relIndex_ne_zero_of_definable`: the answer for a definable set of tuples with a
  definable group operation.
* `P0047.finite_setOf_relIndex_eq_zero`: for every set of indices, the index is finite for all but
  finitely many `j`.
* `P0047.exists_forall_encard_lt`: the uniform form, for all models of `T`, all parameters and all
  sets of indices. It is proved in `Formalized.P0047.Uniform`.
* `P0047.exists_forall_finset_forall_relIndex_lt`: a consequence for finite families, again with a
  number `n` that depends only on the theory and on the formulas. We can choose fewer than `n`
  members of a finite family such that their intersection `K` has the following property: for every
  member `H i` of the family, the index of `K ∩ H i` in `K` is less than `n`. So the intersection of
  all members has finite index in `K`. The bound for this index depends only on `n` and the size of
  the family.
* `P0047.exists_forall_finset_relIndex_le`: a variant with another bound for the index of the
  intersection of all members.
* `P0047.not_hasIndependenceProperty`: a consequence for a formula `φ(x; y)` such that all formulas
  `φ(x; a)` define subgroups of the group. If the intersection of any two of these subgroups is
  again one of them, then `φ` does not have the independence property. T. Clausen proved this for
  normal subgroups and asked whether normality is needed; see `Formalized.P0047.IntersectionClosed`.

## The proof

Let `K` be the intersection of all `Hₗ`, and let `Kᵢ` be the intersection of all `Hₗ` with `l ≠ i`.
If we multiply an element `g` of the group from the right by an element `b` of `Kᵢ`, then the left
cosets `g Hₗ` with `l ≠ i` do not change, because `b` belongs to `Hₗ`. The left coset `g Hᵢ` changes
if `b` does not belong to `Hᵢ`. It is not important here whether the subgroups are normal.

Now we construct a sequence `g₁, …, g_N` of elements of the group step by step. In each step we
multiply the last element from the right by elements of some of the groups `Kᵢ`. So for each of the
subgroups `Hᵢ` in question we can decide, independently of the others, at which steps its left coset
changes. If the index of `K` in `Kᵢ` is large, then we can also choose the factors in such a way
that no old coset comes back. Then the left cosets of `Hᵢ` divide the sequence into intervals. If
there are at least `2 ^ N` such indices `i`, then all divisions of the sequence into intervals occur
in this way.

This is impossible in an NTP₂ theory if `N` is large. This part of the proof does not mention
groups. It is about a formula `E(x, x'; v)` that defines an equivalence relation for every choice of
`v`. Suppose that, for arbitrarily long sequences, all divisions into intervals come from such
equivalence relations. By Ramsey's theorem and compactness there is an infinite indiscernible
sequence with this property. Now the assumption that the theory is NTP₂ allows us to pass from
intervals to more complicated partitions, and in the end to all partitions of finite parts of the
sequence. But then it is easy to find an array which shows that the formula `E(x; x', v)` has the
tree property of the second kind, a contradiction.

The number `N` depends only on the theory and on the formula `E` which says that two elements lie in
the same left coset. This gives the uniform form with `n = 2 ^ N`. The other results follow from the
uniform form.

The proof is divided into the following files.

* `Formalized.P0047.Words`: the part of the proof that does not mention groups, with the result
  `P0047.exists_forall_exists_isConvexWord_not_reads` on equivalence relations in NTP₂ theories.
* `Formalized.P0047.Uniform`: the construction of the sequence, and the uniform form.
* `Formalized.P0047.IntersectionClosed`: the consequence for families that are closed under
  intersections.
* `Formalized.Common.FiniteArrays`: a formula has the tree property of the second kind if there are
  finite arrays of all sizes.
* `Formalized.Common.Indiscernible`: indiscernible sequences exist, by Ramsey's theorem and
  compactness.
* `Formalized.Common.DefinableGroupFamily`: groups that are defined by the same formulas.

## Differences from the paper

The proof follows the paper on P0047, *The chain condition for uniformly definable subgroups in NTP₂
theories does not need normality*. There are these differences.

* The paper allows languages with several sorts. Here the language has one sort, and the groups that
  are definable in `𝕄^eq` are treated directly instead.
* In the part without groups, the paper needs a sequence with two properties: all convex words are
  read on all its finite parts, and a word that is read on one finite part is read on all finite
  parts of the same length. The paper obtains such a sequence from the finite version of Ramsey's
  theorem and compactness. Here the sequence is indiscernible, and this implies the second property.
* In the main step, the paper uses an infinite array for the tree property of the second kind, and
  its sequence is indexed by the rational numbers. Here the array is finite, and so a sequence that
  is indexed by the natural numbers is enough.
* The formula for the left cosets is defined in another way. The paper distinguishes whether the
  parameters define a group and a subgroup. Here the formula says that the two left cosets have the
  same elements, and this is an equivalence relation in all cases.
* The variant `P0047.exists_forall_finset_relIndex_le` for finite families is not in the paper.
* For families that are closed under intersections, the condition of Baldwin and Saxl is proved
  first, in a uniform form (`P0047.exists_forall_exists_iInf_le`).
* The definition of the independence property of a formula `φ(x; y)` is about finite sets of tuples
  that are divided in all possible ways. In the paper these tuples are in the place of `x`, and here
  they are in the place of `y`. It is well known that both definitions give the same notion.
* The examples of the paper are not formalized. Among other things, they show that a bound for the
  index of the intersection of all members of a finite family has to depend on the size of the
  family, that the statement on finite families is not true for infinite families, and that it is
  not enough to assume that the formula for the left cosets does not have the tree property of the
  second kind. The paper also mentions the special case of centralizers, and it describes the
  formulas for which its proof uses that the theory is NTP₂. This is not formalized either.
-/

@[expose] public section

universe u v w w' w''

open FirstOrder FirstOrder.Language Set

namespace P0047

variable {L : Language.{u, v}} {T : L.Theory}

/-! ### The answer to the question -/

/-- **All but finitely many indices.** Let `𝕄` be a model of an NTP₂ theory, and let `Γ` be a group
that is definable in `𝕄` or in `𝕄^eq`. Let `H i`, for `i ∈ I`, be a uniformly definable family of
subgroups of `Γ`: there are a definable set `S` and tuples `a i` such that an element that is
represented by the tuple `x` belongs to `H i` if and only if `(x, a i) ∈ S`. Then the intersection
of all `H i` has finite index in the intersection of all `H i` with `i ≠ j`, for all but finitely
many `j`. -/
theorem finite_setOf_relIndex_eq_zero (hT : T.IsNTP2) {𝕄 : Type w} [L.Structure 𝕄] [Nonempty 𝕄]
    [𝕄 ⊨ T] {Γ : Type w'} [Group Γ] (G : L.InterpGroup 𝕄 Γ) {m : ℕ}
    {S : Set (Fin G.n ⊕ Fin m → 𝕄)} (hS : (univ : Set 𝕄).Definable L S) {I : Type w''}
    (a : I → Fin m → 𝕄) (H : I → Subgroup Γ)
    (hH : ∀ i, ∀ x ∈ G.carrier, G.proj x ∈ H i ↔ Sum.elim x (a i) ∈ S) :
    {j | (⨅ i, H i).relIndex (⨅ i ≠ j, H i) = 0}.Finite := by
  obtain ⟨k, c, F, hF, hFG⟩ := G.exists_defines
  obtain ⟨k', c', φ, -, hφ⟩ := hS.exists_formula_fin
  obtain ⟨n, -, hn⟩ := exists_forall_encard_lt.{u, v, w, w', w''} hT F
    (φ.relabel (Equiv.sumAssoc (Fin G.n) (Fin m) (Fin k')))
  refine (Set.finite_of_encard_le_coe (hn 𝕄 c Γ G.proj hF I (fun i => Sum.elim (a i) c') H
    fun i x hx => ?_).le).subset fun j hj => .inl hj
  rw [hH i x ((hFG x).1 hx), ← hφ, Formula.realize_relabel]
  refine iff_of_eq (congrArg _ (funext fun y => ?_))
  rcases y with (y | y) | y <;> rfl

/-- **The answer to the question: the subgroups need not be normal.** Let `𝕄` be a model of an NTP₂
theory, and let `Γ` be a group that is definable in `𝕄` or in `𝕄^eq`. Let `H i`, for `i ∈ ℕ`, be a
uniformly definable family of subgroups of `Γ`: there are a definable set `S` and tuples `a i` such
that an element that is represented by the tuple `x` belongs to `H i` if and only if
`(x, a i) ∈ S`. Then there is an index `j` such that the intersection of all `H i` has finite index
in the intersection of all `H i` with `i ≠ j`. -/
theorem exists_relIndex_ne_zero (hT : T.IsNTP2) {𝕄 : Type w} [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T]
    {Γ : Type w'} [Group Γ] (G : L.InterpGroup 𝕄 Γ) {m : ℕ} {S : Set (Fin G.n ⊕ Fin m → 𝕄)}
    (hS : (univ : Set 𝕄).Definable L S) (a : ℕ → Fin m → 𝕄) (H : ℕ → Subgroup Γ)
    (hH : ∀ i, ∀ x ∈ G.carrier, G.proj x ∈ H i ↔ Sum.elim x (a i) ∈ S) :
    ∃ j, (⨅ i, H i).relIndex (⨅ i ≠ j, H i) ≠ 0 :=
  (finite_setOf_relIndex_eq_zero hT G hS a H hH).exists_notMem

/-- **The answer for definable groups in the literal sense.** Let `G` be a definable set of
`n`-tuples from a model `𝕄` of an NTP₂ theory, with a group operation that has a definable graph.
Let `S` be a definable set, and let `H i`, for `i ∈ ℕ`, be subgroups of `G` such that `H i` consists
of all `x ∈ G` with `(x, a i) ∈ S`. Then there is an index `j` such that the intersection of all
`H i` has finite index in the intersection of all `H i` with `i ≠ j`. -/
theorem exists_relIndex_ne_zero_of_definable (hT : T.IsNTP2) {𝕄 : Type w} [L.Structure 𝕄]
    [Nonempty 𝕄] [𝕄 ⊨ T] {n m : ℕ} {G : Set (Fin n → 𝕄)} [Group G]
    (hG : (univ : Set 𝕄).Definable L G)
    (hmul : (univ : Set 𝕄).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → 𝕄 | ∃ x y : G,
      z ∘ Sum.inl ∘ Sum.inl = x ∧ z ∘ Sum.inl ∘ Sum.inr = y ∧ z ∘ Sum.inr = (x * y : G)})
    {S : Set (Fin n ⊕ Fin m → 𝕄)} (hS : (univ : Set 𝕄).Definable L S) (a : ℕ → Fin m → 𝕄)
    (H : ℕ → Subgroup G) (hH : ∀ i (x : G), x ∈ H i ↔ Sum.elim (x : Fin n → 𝕄) (a i) ∈ S) :
    ∃ j, (⨅ i, H i).relIndex (⨅ i ≠ j, H i) ≠ 0 := by
  refine exists_relIndex_ne_zero hT (.ofDefinable hG hmul) hS a H fun i x hx => ?_
  have := InterpGroup.ofDefinable_proj hG hmul ⟨x, hx⟩
  rw [show (InterpGroup.ofDefinable hG hmul).proj x = ⟨x, hx⟩ from this]
  exact hH i ⟨x, hx⟩

/-! ### Finite families -/

/-- Let `s` be a finite set of indices with at least `n` elements. If fewer than `n` indices in `s`
are large for the family of the `H i` with `i ∈ s`, then some index in `s` is not large. -/
theorem exists_mem_relIndex_lt {Γ : Type*} [Group Γ] {I : Type*} [DecidableEq I]
    (H : I → Subgroup Γ) {n : ℕ} {s : Finset I}
    (h : {i | IsLarge (fun l : s => H l) n i}.encard < n) (hs : n ≤ s.card) :
    ∃ j ∈ s, (⨅ i ∈ s, H i).relIndex (⨅ i ∈ s.erase j, H i) ≠ 0 ∧
      (⨅ i ∈ s, H i).relIndex (⨅ i ∈ s.erase j, H i) < n := by
  obtain ⟨j, hj⟩ : ∃ j, ¬ IsLarge (fun l : s => H l) n j := by
    by_contra! H'
    refine h.not_ge ?_
    rw [show {i | IsLarge (fun l : s => H l) n i} = univ from eq_univ_of_forall H',
      Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_coe]
    exact_mod_cast hs
  have h₁ : ⨅ l : s, H l = ⨅ i ∈ s, H i := iInf_subtype'' _ _
  have h₂ : ⨅ (l : s) (_ : l ≠ j), H l = ⨅ i ∈ s.erase j, H i := by
    ext x
    simp only [Subgroup.mem_iInf, Finset.mem_erase, Subtype.forall, ne_eq, Subtype.ext_iff]
    exact ⟨fun h i hi => h i hi.2 hi.1, fun h i hi hij => h i ⟨hij, hi⟩⟩
  rw [IsLarge, h₁, h₂, not_or, not_le] at hj
  exact ⟨j, j.2, hj⟩

/-- The choice for the theorem on finite families, for an arbitrary group. For a finite set `t` of
indices let `K t` be the intersection of the `H i` with `i ∈ t`. Suppose that every finite set `s`
with at least `n` elements contains some `j` such that the index of `K s` in `K (s \ {j})` is finite
and less than `n`. Then every finite set `s` has a subset `t` with fewer than `n` elements such that
the index of `K t ∩ H i` in `K t` is finite and less than `n` for all `i ∈ s`.

For the proof we consider all `t ⊆ s` such that the index of `K s` in `K t` is finite. Among them we
choose `t` such that the number `n ^ |t| * [K t : K s]` is as small as possible, and among all sets
with this property we choose one with as many elements as possible. If `i ∈ t`, then the index of
`K t` in `K (t \ {i})` is infinite or at least `n`, because otherwise the number for `t \ {i}` would
be smaller. So by assumption `t` has fewer than `n` elements. If `i ∈ s` does not belong to `t`,
then the number for `t ∪ {i}` is larger, and so the index of `K t ∩ H i` in `K t` is less than
`n`. -/
theorem exists_subset_forall_relIndex_lt {Γ : Type*} [Group Γ] {I : Type*} [DecidableEq I]
    (H : I → Subgroup Γ) {n : ℕ} (h : ∀ s : Finset I, n ≤ s.card → ∃ j ∈ s,
      (⨅ i ∈ s, H i).relIndex (⨅ i ∈ s.erase j, H i) ≠ 0 ∧
        (⨅ i ∈ s, H i).relIndex (⨅ i ∈ s.erase j, H i) < n) (s : Finset I) :
    ∃ t ⊆ s, t.card < n ∧ ∀ i ∈ s,
      (H i).relIndex (⨅ j ∈ t, H j) ≠ 0 ∧ (H i).relIndex (⨅ j ∈ t, H j) < n := by
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨j, hj, -⟩ := h ∅ le_rfl
    exact Finset.notMem_empty j hj
  let K (t : Finset I) : Subgroup Γ := ⨅ i ∈ t, H i
  have hK {t t' : Finset I} (htt' : t ⊆ t') : K t' ≤ K t := biInf_mono fun i hi => htt' hi
  -- the number `f t`, and what happens to it if we omit an element
  let f (t : Finset I) : ℕ := n ^ t.card * (K s).relIndex (K t)
  have hf {t : Finset I} (hts : t ⊆ s) {i : I} (hi : i ∈ t) :
      n * f (t.erase i) = (K t).relIndex (K (t.erase i)) * f t := by
    simp only [f]
    rw [← Subgroup.relIndex_mul_relIndex (K s) (K t) (K (t.erase i)) (hK hts)
      (hK (Finset.erase_subset _ _)), ← Finset.card_erase_add_one hi]
    ring
  -- The index of `K s` in `K t` is finite if and only if `f t` is not `0`.
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (s.powerset.filter fun t => f t ≠ 0)
    (fun t => toLex (f t, s.card - t.card)) ⟨s, by simp [f, hn]⟩
  obtain ⟨hts, ht₀⟩ : t ⊆ s ∧ f t ≠ 0 := by simpa using ht
  have hmin {t' : Finset I} (h₁ : t' ⊆ s) (h₂ : f t' ≠ 0) :
      f t < f t' ∨ f t = f t' ∧ s.card - t.card ≤ s.card - t'.card :=
    Prod.Lex.toLex_le_toLex.1 (hmin t' (by simpa using ⟨h₁, h₂⟩))
  have htn : t.card < n := by
    by_contra! hc
    obtain ⟨j, hj, hj₀, hjn⟩ := h t hc
    have hle := hmin ((Finset.erase_subset _ _).trans hts)
      (right_ne_zero_of_mul (hf hts hj ▸ mul_ne_zero hj₀ ht₀))
    refine hjn.not_ge (Nat.le_of_mul_le_mul_right ?_ (Nat.pos_of_ne_zero ht₀))
    exact (Nat.mul_le_mul_left n (hle.elim le_of_lt fun h => h.1.le)).trans_eq (hf hts hj)
  refine ⟨t, hts, htn, fun i hi => ?_⟩
  by_cases hit : i ∈ t
  · rw [Subgroup.relIndex_eq_one.2 (iInf₂_le (f := fun j (_ : j ∈ t) => H j) i hit)]
    have := Finset.card_pos.2 ⟨i, hit⟩
    omega
  · have hins : insert i t ⊆ s := Finset.insert_subset hi hts
    have hfi := hf hins (Finset.mem_insert_self i t)
    rw [Finset.erase_insert hit, show K (insert i t) = H i ⊓ K t from Finset.iInf_insert _ _ _,
      Subgroup.inf_relIndex_right] at hfi
    have hfi₀ := hfi ▸ mul_ne_zero hn ht₀
    refine ⟨left_ne_zero_of_mul hfi₀, not_le.1 fun hc => ?_⟩
    have hle : f (insert i t) ≤ f t := Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right _ hc).trans_eq hfi.symm) (Nat.pos_of_ne_zero hn)
    have := hmin hins (right_ne_zero_of_mul hfi₀)
    have := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hit] at *
    omega

/-- Let `t ⊆ s`, and let `K` be the intersection of the `H i` with `i ∈ t`. Suppose that the index
of `K ∩ H i` in `K` is finite and at most `n` for every `i ∈ s`. Then the intersection of the `H i`
with `i ∈ s` has finite index in `K`, and this index is at most `n ^ (N - k)`, where `N` and `k` are
the numbers of elements of `s` and `t`. -/
theorem relIndex_biInf_le_pow {Γ : Type*} [Group Γ] {I : Type*} [DecidableEq I]
    (H : I → Subgroup Γ) {n : ℕ} {s t : Finset I} (hts : t ⊆ s) (h : ∀ i ∈ s,
      (H i).relIndex (⨅ j ∈ t, H j) ≠ 0 ∧ (H i).relIndex (⨅ j ∈ t, H j) ≤ n) :
    (⨅ i ∈ s, H i).relIndex (⨅ j ∈ t, H j) ≠ 0 ∧
      (⨅ i ∈ s, H i).relIndex (⨅ j ∈ t, H j) ≤ n ^ (s.card - t.card) := by
  have hst (i : (s \ t : Finset I)) := h i (Finset.sdiff_subset i.2)
  have key : ⨅ i ∈ s, H i = (⨅ i : (s \ t : Finset I), H i) ⊓ ⨅ j ∈ t, H j := by
    rw [show ⨅ i : (s \ t : Finset I), H i = ⨅ i ∈ s \ t, H i from iInf_subtype'' _ _,
      ← Finset.iInf_union, Finset.sdiff_union_of_subset hts]
  rw [key, Subgroup.inf_relIndex_right]
  refine ⟨Subgroup.relIndex_iInf_ne_zero fun i => (hst i).1, (Subgroup.relIndex_iInf_le _).trans ?_⟩
  refine (Finset.prod_le_pow_card _ _ n fun i _ => (hst i).2).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_coe, Finset.card_sdiff_of_subset hts]

/-- **Finite families.** Let `T` be an NTP₂ theory, let `F` be formulas for a group, and let
`φ(x; y)` be a formula, all in finitely many variables. Then there is a number `n` with the
following property. Let `Γ` be a group that is defined by the formulas `F` with some parameters in a
model of `T`, and let `H i`, for `i ∈ I`, be subgroups of `Γ` that are defined by the formulas
`φ(x; a i)`. Then every finite set `s ⊆ I` has a subset `t` with fewer than `n` elements such that
the intersection `K` of the `H j` with `j ∈ t` has the following property: for every `i ∈ s`, the
index of `K ∩ H i` in `K` is finite and less than `n`. In particular, the intersection of the `H i`
with `i ∈ s` has finite index in `K`, and this index is at most `n ^ N`, where `N` is the number of
elements of `s`. -/
theorem exists_forall_finset_forall_relIndex_lt (hT : T.IsNTP2) {κ π β : Type*} [Finite κ]
    [Finite π] [Finite β] (F : L.GroupFormulas κ π) (φ : L.Formula (κ ⊕ β)) :
    ∃ n : ℕ, ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (c : π → M)
      (Γ : Type w') [Group Γ] (proj : (κ → M) → Γ), F.Defines c proj →
      ∀ (I : Type w'') (a : I → β → M) (H : I → Subgroup Γ),
        (∀ i x, F.carrier.Realize (Sum.elim x c) →
          (proj x ∈ H i ↔ φ.Realize (Sum.elim x (a i)))) →
        ∀ s : Finset I, ∃ t ⊆ s, t.card < n ∧
          (∀ i ∈ s, (H i).relIndex (⨅ j ∈ t, H j) ≠ 0 ∧ (H i).relIndex (⨅ j ∈ t, H j) < n) ∧
          (⨅ i ∈ s, H i).relIndex (⨅ j ∈ t, H j) ≠ 0 ∧
          (⨅ i ∈ s, H i).relIndex (⨅ j ∈ t, H j) ≤ n ^ s.card := by
  classical
  obtain ⟨n, hn, h⟩ := exists_forall_encard_lt.{u, v, w, w', w''} hT F φ
  refine ⟨n, fun M _ _ _ c Γ _ proj hF I a H hH s => ?_⟩
  obtain ⟨t, hts, htn, ht⟩ := exists_subset_forall_relIndex_lt H (fun s hs =>
    exists_mem_relIndex_lt H (h M c Γ proj hF s (fun i => a i) (fun i => H i)
      fun i x hx => hH i x hx) hs) s
  have := relIndex_biInf_le_pow H hts fun i hi => ⟨(ht i hi).1, (ht i hi).2.le⟩
  exact ⟨t, hts, htn, ht, this.1,
    this.2.trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))⟩

/-- **Finite families, a variant.** Let `T` be an NTP₂ theory, let `F` be formulas for a group, and
let `φ(x; y)` be a formula, all in finitely many variables. Then there is a number `n` with the
following property. Let `Γ` be a group that is defined by the formulas `F` with some parameters in a
model of `T`, and let `H i`, for `i ∈ I`, be subgroups of `Γ` that are defined by the formulas
`φ(x; a i)`. Then every finite set `s ⊆ I` has a subset `t` with at most `n` elements such that the
intersection of the `H i` with `i ∈ s` has finite index in the intersection of the `H i` with
`i ∈ t`. If `s` has `N` elements, then this index is at most `n ^ (N - n)`, where `N - n` stands for
`0` if `N < n`. -/
theorem exists_forall_finset_relIndex_le (hT : T.IsNTP2) {κ π β : Type*} [Finite κ]
    [Finite π] [Finite β] (F : L.GroupFormulas κ π) (φ : L.Formula (κ ⊕ β)) :
    ∃ n : ℕ, ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (c : π → M)
      (Γ : Type w') [Group Γ] (proj : (κ → M) → Γ), F.Defines c proj →
      ∀ (I : Type w'') (a : I → β → M) (H : I → Subgroup Γ),
        (∀ i x, F.carrier.Realize (Sum.elim x c) →
          (proj x ∈ H i ↔ φ.Realize (Sum.elim x (a i)))) →
        ∀ s : Finset I, ∃ t ⊆ s, t.card ≤ n ∧ (⨅ i ∈ s, H i).relIndex (⨅ i ∈ t, H i) ≠ 0 ∧
          (⨅ i ∈ s, H i).relIndex (⨅ i ∈ t, H i) ≤ n ^ (s.card - n) := by
  classical
  obtain ⟨n, h⟩ := exists_forall_finset_forall_relIndex_lt.{u, v, w, w', w''} hT F φ
  refine ⟨n, fun M _ _ _ c Γ _ proj hF I a H hH s => ?_⟩
  obtain ⟨t, hts, htn, ht, -⟩ := h M c Γ proj hF I a H hH s
  rcases le_total s.card n with hs | hs
  · exact ⟨s, subset_rfl, hs, by simp, by simp [Nat.sub_eq_zero_of_le hs]⟩
  · -- we enlarge `t` to a set with `n` elements
    obtain ⟨t', htt', ht's, rfl⟩ := Finset.exists_subsuperset_card_eq hts htn.le hs
    have hle : ⨅ j ∈ t', H j ≤ ⨅ j ∈ t, H j := biInf_mono fun j hj => htt' hj
    exact ⟨t', ht's, le_rfl, relIndex_biInf_le_pow H ht's fun i hi =>
      ⟨mt (Subgroup.relIndex_eq_zero_of_le_right hle) (ht i hi).1,
        (Subgroup.relIndex_le_of_le_right hle (ht i hi).1).trans (ht i hi).2.le⟩⟩

end P0047
