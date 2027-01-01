module

public import Formalized.Common.KimIndependence
public import Formalized.Common.Supersimple
public import Mathlib.Data.ENat.Lattice
import Formalized.Common.NSOP1.Transfer
import Formalized.P0112.Dichotomy

/-!
# P0112: a dichotomy for Morley sequences in supersimple theories

Let `T` be a simple theory and let `p` be a complete type over a subset `A` of a model of `T`. How
many terms of an indiscernible sequence of realizations of `p` do we have to look at in order to see
that it is not a Morley sequence? J. Baldwin, J. Freitag and S. Mutchnik (*Simple homogeneous
structures and indiscernible sequence invariants*, arXiv:2405.08211, 2024, Definition 2.1.6) define
`F_Mb(p)` as the least `n ≥ 1` such that, for every sequence `a₀, a₁, …` of realizations of `p` that
is indiscernible over `A` and is not a Morley sequence over `A`, the type of `aₙ` over `A` and
`a₀, …, aₙ₋₁` forks over `A`. If there is no such `n`, then `F_Mb(p) = ∞`. Question 4.14 asks:

*Let `T` be supersimple, and let `p` be a complete type. Is `F_Mb(p)` either `1` or `∞`?*

The answer is yes (`P0112.question_4_14`), also for types in infinitely many variables. The main
step of the proof works in all simple theories, and it also proves Kim's pseudolinearity conjecture
on the canonical bases of plane curves (`P0112.pseudolinearity_conjecture`). The statement of this
conjecture is explained in `Formalized.P0112.Pseudolinearity`.

In the source `F_Mb(p)` is defined only for types that are not algebraic. If `p` is algebraic, then
all indiscernible sequences of realizations of `p` over `A` are constant, and they are Morley
sequences. So the value here is `1`.

## The notions in Lean

* `T.IsSupersimple` means that `T` is simple, that is, no formula has the tree property, and that
  for every finite tuple `a` and every set `B` in a model of `T` there is a finite `A ⊆ B` such that
  the type of `a` over `B` does not fork over `A` (`FirstOrder.Language.Theory.IsSupersimple`). The
  theory `T` does not have to be complete.
* `p : P0112.CompleteType L A α` is a complete type over the subset `A` of a structure `M`, in the
  variables `α`. The set `α` can be infinite.
* `p.Realizes e a` means that the tuple `a` in an elementary extension `N` of `M` realizes `p`. Here
  `e : M ↪ₑ[L] N` is the inclusion.
* `L.IsIndiscernibleSeq A a` means that the sequence `a₀, a₁, …` of tuples is indiscernible over
  `A`. `L.IsMorleySequenceOver A a` means that it is indiscernible over `A` and that the type of
  each `aᵢ` over `A` and the earlier terms does not fork over `A`.
* `L.TypeForks a B A` means that the type of the tuple `a` over `B` forks over `A`.
* `p.IsBound n` means that `n` terms are enough for `p`: the type of `aₙ` over `A` and `a₀, …, aₙ₋₁`
  forks over `A` for all sequences as above, in all elementary extensions of `M`.
* `p.fMb` is the invariant `F_Mb(p)`, an element of `ℕ∞`. It is the least `n ≥ 1` such that `n`
  terms are enough, or `∞` (`P0112.CompleteType.fMb_eq_iff`).

The elementary extensions in the definition lie in one universe, which contains the language, the
structure `M` and the variables. By the Löwenheim–Skolem theorem this is no restriction.

## Main results

* `P0112.question_4_14`: if `T` is supersimple, then `p.fMb = 1` or `p.fMb = ⊤` for every complete
  type `p` over a subset of a model of `T`.
* `FirstOrder.Language.HasWitness.of_two_of_isRegularSet`: the main step (Theorem 1.6 of the paper,
  over a model). It holds in all simple theories. Let `b₁, …, bₙ` be independent over the model `C`,
  such that all types of the `bᵢ` over `C` are regular. If two terms are not enough to show that
  sequences of realizations of the type of `b₁ … bₙ` are not Morley sequences, then no finite number
  of terms is.
* `P0112.suRank_canonicalBase_eq_one`: Theorem 1.5 of the paper. Let `T` be simple, and let `a` and
  `b` be tuples of elements that are independent over a set `A` and have SU-rank `1` over `A`. We
  consider all realizations `u` of the type of `(a, b)` over `A` and all sets `B ⊇ A` such that `u`
  has SU-rank `1` over `B`. To each such pair belongs the canonical base of the strong type of `u`
  over `B`. If the SU-ranks of these canonical bases over `A` have a finite upper bound, then all of
  them are equal to `1`.
* `P0112.pseudolinearity_conjecture`: Kim's conjecture. Let `T` be simple, and let `D` be the set of
  realizations of a Lascar strong type over `∅` of tuples of elements that has SU-rank `1`. If `D`
  is `k`-linear for some `k`, then `D` is `1`-linear.

## The proof

The proof follows the paper on P0112, *A dichotomy for Morley sequences in supersimple theories and
Kim's pseudolinearity conjecture*. We work in a monster model. An `m`-witness for a type over `A` is
a sequence of realizations that is indiscernible over `A` and not a Morley sequence over `A`,
although its first `m` terms are independent over `A`. For `m ≥ 2` there is an `m`-witness for `p`
if and only if `F_Mb(p) ≥ m`. We have to show that a type with a `2`-witness has an `m`-witness for
every `m`.

1. A type and its nonforking extensions have the same witnesses, and so do two tuples that dominate
   each other. In a supersimple theory every finite tuple is, over a suitable model, domination
   equivalent to a tuple of independent realizations of regular types. So we can assume that the
   tuple has this form. If one coordinate can be left out without destroying the witness, we leave
   it out. Then all these regular types can be replaced by one of them.
2. Now let the terms of the sequence be tuples `(yᵢ, zᵢ)` of points, that is, of realizations of one
   regular type, and let `k ≥ 2` be the largest number such that the first `k` terms are
   independent. We regard them as points on the graph of a function `z = f(y)` in a family with `k`
   degrees of freedom: the values `t₁, …, tₖ` at fixed arguments can be chosen freely, and they
   determine the function.
3. We let the values `tᵢ` and the coordinates of `y` be functions of a new argument `x`. All these
   functions are copies of `f`, and they have a common argument by the independence theorem. Then
   `z` becomes a function of `x`. The graph point `(x, z)` has the same type as `(y, z)`.
4. The new function belongs to a family with at least `2k - 1` degrees of freedom. So its graph
   points give a `(2k - 1)`-witness for the same type, and `2k - 1 ≥ k + 1`.

For Theorem 1.5 let `u = (a, b)`, let `B ⊇ A` be a set such that `u` has SU-rank `1` over `B`, and
let `e` be the canonical base of the strong type of `u` over `B`. Types of SU-rank `1` are regular.

5. Let `u₀, u₁, …` be a Morley sequence over `B` in the strong type of `u`. It is not a Morley
   sequence over `A`. If `u₀` and `u₁` are not independent over `A`, then `u₁` is independent from
   `B` over `A` and `u₀`. So `e` is fixed by the automorphisms over every model that contains `A`
   and `u₀`, and it follows that the rank of `e` over `A` is at most `1`. Hence, if this rank is at
   least `2`, then the type of `u` over `A` has a `2`-witness.
6. The pair `u` consists of two independent realizations of regular types over `A`. So there is an
   `m`-witness for every `m`, as in steps 1 to 4. We continue it to an indiscernible sequence of
   length `ω + ω`, and we let `B'` be the union of `A` and the first half. The second half
   `v₀, v₁, …` is a Morley sequence over `B'`. Let `e'` be the canonical base of its strong type.
   For `i < m` the term `vᵢ` is independent over `A` from `v₀, …, vᵢ₋₁`, but not from `e'` and these
   terms together. So the rank of `e'` over `A` is at least `m`, and the ranks have no finite upper
   bound.

The files are

* `Formalized.P0112.Witness`: witnesses, and how they pass from one type to another;
* `Formalized.P0112.Span`: the points that depend on a set, and free families of points;
* `Formalized.P0112.GraphData`, `Formalized.P0112.Columns`, `Formalized.P0112.Array`: steps 2, 3 and
  4;
* `Formalized.P0112.RegularTypes`, `Formalized.P0112.Dichotomy`: step 1 and the end of the proof;
* `Formalized.P0112.Curves`, `Formalized.P0112.Pseudolinearity`: steps 5 and 6 and the conjecture;
* `Formalized.Common.Simple.*`: simple theories in a monster model. The library has the theory of
  Kim-independence in NSOP₁ theories. In simple theories Kim-independence is nonforking, by Kim's
  lemma, which is proved with a local rank. So we get symmetry, transitivity and the independence
  theorem for nonforking. There are also files on independent families, on Morley sequences, on
  regular types, on the decomposition of types in supersimple theories, and on parallel strong
  types, and a tactic `indep` for the calculus of nonforking;
* `Formalized.Common.Hyperimaginary.Simple`, `Formalized.Common.Hyperimaginary.Rank`,
  `Formalized.Common.Hyperimaginary.CanonicalBase`: hyperimaginaries in simple theories, their
  SU-rank, and the existence of canonical bases.

The proof differs from the paper in the following points.

* In the paper the function in step 3 belongs to a possibly different type of pairs. So the paper
  compares the values of `F_Mb` for many types ("linked types", Section 6.1) and takes a maximum.
  Here the witness is chosen such that it becomes a Morley sequence if any of the coordinates is
  left out. Then `z` is independent from `y` and `t₁, …, tₖ` together, and the independence theorem
  also gives `(x, z)` the type of `(y, z)`. So an `m`-witness for a type gives an `(m + 1)`-witness
  for the same type.
* The paper uses the ordinal-valued SU-rank for the decomposition into regular types. Here it is
  enough that there is no infinite sequence of forking extensions
  (`FirstOrder.Language.IsSupersimpleIn.wellFounded_forkExt`).
* Independence is a relation between sets, and the realizations of a type over `C` are the images of
  one realization under the automorphisms over `C`. So regularity becomes a property of a set
  (`FirstOrder.Language.IsRegularSet`), and it follows directly that regular types have weight one.
* For Theorem 1.5 the paper uses that `u` is independent from `B` over the canonical base `e`, that
  `e` is bounded over `B`, and the Lascar inequalities for hyperimaginaries. Here we show that
  parallel types fork over the same subsets of their domains
  (`FirstOrder.Language.Parallel.forkIndep`), and we replace `e` by a suitable representative
  (`FirstOrder.Language.Independent.exists_rep`). So most of the proof is about sets of elements.

Theorem 1.6 is formalized only over a model. In Theorem 1.5 and in Kim's conjecture the tuples `a`
and `b` consist of elements. The versions for hyperimaginaries `a` and `b` (Proposition 7.1 of the
paper) are not formalized. Theorem 1.7, on the types with `F_Mb(p) = 1`, is in
`Formalized.P0112.ValueOne`.
-/

@[expose] public section

universe u v w u₁

open FirstOrder FirstOrder.Language Set

namespace P0112

variable (L : Language.{u, v}) {M : Type w} [L.Structure M]

/-- A **complete type** over the subset `A` of the structure `M`, in the variables `α`. It is a set
of formulas `φ(x; c)` with parameters from `A`: the variables of `φ` are those in `α` and one more
variable for each element of `A`. The conditions say that the type is finitely satisfiable in `M`
and that it contains every formula or its negation. -/
structure CompleteType (A : Set M) (α : Type u₁) where
  /-- The formulas that belong to the type. -/
  formulas : Set (L.Formula (α ⊕ A))
  /-- Finitely many formulas of the type are satisfied by some tuple of `M`. -/
  exists_realize : ∀ s : Finset (L.Formula (α ⊕ A)), (s : Set (L.Formula (α ⊕ A))) ⊆ formulas →
    ∃ a : α → M, ∀ φ ∈ s, φ.Realize (Sum.elim a fun x : A => (x : M))
  /-- The type is complete. -/
  mem_or_not_mem : ∀ φ, φ ∈ formulas ∨ φ.not ∈ formulas

namespace CompleteType

variable {L} {A : Set M} {α : Type u₁} (p : CompleteType L A α)

/-- The tuple `a` of the elementary extension `N` of `M` realizes the type `p`. -/
def Realizes {N : Type*} [L.Structure N] (e : M ↪ₑ[L] N) (a : α → N) : Prop :=
  ∀ φ ∈ p.formulas, φ.Realize (Sum.elim a fun x : A => e x)

/-- `n` terms are enough for the type `p` over `A`: for every sequence `a₀, a₁, …` of realizations
of `p` in an elementary extension of `M` that is indiscernible over `A` and is not a Morley sequence
over `A`, the type of `aₙ` over `A` and `a₀, …, aₙ₋₁` forks over `A`. -/
def IsBound (n : ℕ) : Prop :=
  ∀ (N : Type (max u v w u₁)) [L.Structure N] (e : M ↪ₑ[L] N) (a : ℕ → α → N),
    (∀ i, p.Realizes e (a i)) → L.IsIndiscernibleSeq (e '' A) a →
      ¬ L.IsMorleySequenceOver (e '' A) a →
        L.TypeForks (a n) (e '' A ∪ {x | ∃ j < n, ∃ k, x = a j k}) (e '' A)

/-- The invariant **`F_Mb(p)`**: the least `n ≥ 1` such that `n` terms are enough for `p`, and `∞`
if there is no such `n`. -/
noncomputable def fMb : ℕ∞ :=
  ⨅ n ∈ {n : ℕ | 1 ≤ n ∧ p.IsBound n}, (n : ℕ∞)

variable {p}

/-- `F_Mb(p) = n` if and only if `n` is the least number `≥ 1` such that `n` terms are enough. -/
theorem fMb_eq_iff {n : ℕ} : p.fMb = n ↔ IsLeast {n : ℕ | 1 ≤ n ∧ p.IsBound n} n := by
  have key {m : ℕ} (h : IsLeast {n : ℕ | 1 ≤ n ∧ p.IsBound n} m) : p.fMb = m :=
    le_antisymm (iInf₂_le _ h.1) (le_iInf₂ fun _ hn => by exact_mod_cast h.2 hn)
  refine ⟨fun h => ?_, key⟩
  obtain hS | hS := {n : ℕ | 1 ≤ n ∧ p.IsBound n}.eq_empty_or_nonempty
  · simp [fMb, hS] at h
  · classical
    have hm : IsLeast _ (sInf _) := ⟨Nat.sInf_mem hS, fun _ hn => Nat.sInf_le hn⟩
    rwa [show n = sInf _ by exact_mod_cast h.symm.trans (key hm)]

/-- `F_Mb(p) = ∞` if and only if no finite number of terms is enough. -/
theorem fMb_eq_top_iff : p.fMb = ⊤ ↔ ∀ n ≥ 1, ¬ p.IsBound n := by
  simp [fMb]

/-- Tuples with the same type over `A` realize the same types over `A`. -/
theorem Realizes.of_sameTypeOver {N : Type*} [L.Structure N] {e : M ↪ₑ[L] N} {a b : α → N}
    (ha : p.Realizes e a) (h : L.SameTypeOver (e '' A) a b) : p.Realizes e b := fun φ hφ =>
  (h.realize_iff φ _ fun x => mem_image_of_mem e x.2).1 (ha φ hφ)

/-- An elementary embedding maps realizations of `p` to realizations of `p`. -/
theorem Realizes.comp {N N' : Type*} [L.Structure N] [L.Structure N'] {e : M ↪ₑ[L] N} {a : α → N}
    (ha : p.Realizes e a) (f : N ↪ₑ[L] N') : p.Realizes (f.comp e) (f ∘ a) := by
  intro φ hφ
  have := (f.map_formula φ _).2 (ha φ hφ)
  rwa [Sum.comp_elim] at this

/-- In a supersimple theory, if one term is not enough, then no finite number of terms is. -/
theorem not_isBound {T : L.Theory} (hT : T.IsSupersimple) [Nonempty M] [M ⊨ T]
    (h : ¬ p.IsBound 1) (n : ℕ) : ¬ p.IsBound n := by
  simp only [IsBound, not_forall] at h
  obtain ⟨N, _, e, a, ha, hind, hmor, hfork⟩ := h
  have : Nonempty N := Nonempty.map e inferInstance
  have : N ⊨ T := (e.theory_model_iff T).1 inferInstance
  -- we go to a monster model
  obtain ⟨𝕄, _, f, κ, _, _, _, _⟩ := exists_elementaryEmbedding_bigMonster.{u, v, w, u₁} (L := L) N
    (e '' A) α
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  have : 𝕄 ⊨ T := (f.theory_model_iff T).1 inferInstance
  have := hT.isSupersimpleIn (𝕄 := 𝕄)
  -- there the sequence is a `2`-witness
  have hw : L.HasWitness 2 (f '' (e '' A)) (f ∘ a 0) := by
    have hind' := (isIndiscernibleSeq_comp_iff f).2 hind
    refine ⟨fun i => f ∘ a i, hind', fun i => hind'.conjOver 0 i, fun i hi => ?_, fun hall => ?_⟩
    · rw [range_comp, ← image_entries_elementaryEmbedding, forkIndep_image_iff]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · have h₀ : HasExistenceIn L 𝕄 := inferInstance
        have := h₀.forkIndep_empty (f '' (e '' A)) (f '' range (a 0))
        rw [← image_empty f, forkIndep_image_iff] at this
        convert this
        simp
      · rw [forkIndep_range_iff]
        convert hfork using 4
        ext x
        simp [eq_comm]
    · refine hmor (isMorleySequenceOver_iff.2 ⟨hind, fun i => ?_⟩)
      have := hall i
      rwa [range_comp, ← image_entries_elementaryEmbedding, forkIndep_image_iff] at this
  -- so there is an `(n + 1)`-witness
  obtain ⟨c, hc₁, hc₂, hc₃, hc₄⟩ := hw.of_two (n + 1)
  intro hn
  have himage : (f.comp e) '' A = f '' (e '' A) := image_comp f e A
  refine (forkIndep_range_iff.1 (hc₃ n n.lt_succ_self)) ?_
  have := hn 𝕄 (f.comp e) c (fun i => ((ha 0).comp f).of_sameTypeOver ?_) (himage ▸ hc₁) ?_
  · rw [himage] at this
    convert this using 2
    ext x
    simp [mem_entries, eq_comm]
  · rw [himage]
    exact (hc₂ i).sameTypeOver
  · rw [himage, isMorleySequenceOver_iff]
    exact fun h => hc₄ h.2

end CompleteType

/-- **The answer to Question 4.14.** Let `T` be supersimple, and let `p` be a complete type over a
subset of a model of `T`, in finitely or infinitely many variables. Then `F_Mb(p)` is `1` or `∞`. -/
theorem question_4_14 {T : L.Theory} (hT : T.IsSupersimple) [Nonempty M] [M ⊨ T] {A : Set M}
    {α : Type u₁} (p : CompleteType L A α) : p.fMb = 1 ∨ p.fMb = ⊤ := by
  by_cases h : p.IsBound 1
  · refine .inl (le_antisymm (iInf₂_le_of_le 1 ⟨le_rfl, h⟩ (by simp)) ?_)
    exact le_iInf₂ fun n hn => by exact_mod_cast hn.1
  · exact .inr (iInf₂_eq_top.2 fun n hn => absurd hn.2 (CompleteType.not_isBound hT h n))

end P0112
