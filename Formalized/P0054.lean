module

public import Formalized.Common.Monster
public import Formalized.P0054.Defs
import Formalized.P0054.Pairs
import Formalized.P0054.Product

/-!
# Morley products of generically stable types are generically stable

Let `T` be a complete theory with the monster model `U`, and let `M` be a small elementary submodel
of `U`. A global type `p`, that is, a complete type over `U`, is *generically stable* over `M` if it
is invariant over `M` and every Morley sequence `a₀, a₁, …` of `p` over `M` converges to `p`: every
formula in `p` is true of all but finitely many of the `aᵢ`. G. Conant, K. Gannon and J. E. Hanson
ask in *Generic stability, randomizations, and NIP formulas*, J. Math. Log. (2025),
arXiv:2308.01801, Question 4.1: if the global types `p` and `q` are generically stable over `M`, is
their Morley product `p ⊗ q` generically stable over `M`, too?

The answer is yes, in every theory. This is a theorem of the same three authors, Theorem 5.4 of
*Generically stable Keisler measures*, 2026, <https://arxiv.org/abs/2608.24605> (version 2), which
they prove for discrete and for continuous logic. This file contains a proof for discrete, that is,
classical first-order logic: `P0054.answer`. The set `M` can be any small subset of `U`.

## The proof

The proof follows the source. It is organized in such a way that it does not use the definability of
generically stable types, and that it uses Morley sequences only as indiscernible sequences, not as
indiscernible sets. Let `p` be generically stable over `M`.

1. *A uniform bound* (`Formalized.P0054.Commute`). Let `ψ(x; w)` be a formula over `M`, and let `d`
   be a tuple such that `ψ(x; d)` does not belong to `p`. By compactness there are a formula `H(w)`
   over `M` that is true of `d` and a number `N` such that, if `H(w)` is true, no Morley sequence of
   `p` over `M` satisfies `ψ(x; w)` in all of its first `N` members.
2. *Formulas that are false of almost all pairs* (`Formalized.P0054.Pairs`). Let `b₀, b₁, …` be
   tuples whose types over `U` converge to a global type `q`, and let `a₀, a₁, …` be a Morley
   sequence of `p` over `M` and all `bᵢ`. Call a formula `D(x, y, z)` over `M` *`n`-inconsistent* if
   no `x`, `y`, `z` satisfy `D(x, y, z)` and `D(e₀, y, z), …, D(eₙ₋₁, y, z)`, where `e₀, e₁, …` is a
   Morley sequence of `p` over `M`. Then `D(aᵢ, bᵢ, c)` is true for only finitely many `i`, for
   every `c`. The proof is by induction on `n`. In the induction step let `D` be
   `(n + 1)`-inconsistent, and suppose that `D(aᵢ, bᵢ, c)` is true for all `i`.
   * Let `ψ(x; x₀, …, xₙ₋₁)` say that there are `y` and `z` with `D(x, y, z)` and all `D(xⱼ, y, z)`.
     Step 1 for `ψ` and `d = (a₀, …, aₙ₋₁)` gives `H` and `N`. Let `k = N + 1`.
   * The sequence of the `aᵢ` is indiscernible over the `bᵢ`. So for every `t < N` there is `cₜ`
     such that `D(a_{ki}, bᵢ, cₜ)` is true for all even `i`, and `D(a_{ki+t}, bᵢ, cₜ)` for all odd
     `i`.
   * Let `Ξ(y, z̄)`, where `z̄ = (z₀, …, z_{N-1})`, say that there are `x₀, …, xₙ₋₁` for which
     `H(x₀, …, xₙ₋₁)` and all `D(xⱼ, y, zₜ)` are true. Let `D'(x, y, z̄)` say that all `D(x, y, zₜ)`
     are true, but not `Ξ(y, z̄)`. Then `D'` is `n`-inconsistent. By the induction hypothesis,
     `Ξ(bᵢ, c̄)` is true for almost all even `i`. Since the types of the `bᵢ` converge, it is true
     for almost all `i`.
   * So there is an odd `i` such that `Ξ(bᵢ, c̄)` is true. The tuples `x₀, …, xₙ₋₁` that it gives
     satisfy `ψ(a_{ki+t}; x₀, …, xₙ₋₁)` for all `t < N`, by `y = bᵢ` and `z = cₜ`. This contradicts
     step 1 for the Morley sequence `a_{ki}, a_{ki+1}, …`.
3. *Pairs of sequences* (`Formalized.P0054.Pairs`; Lemma 5.2 of the source). In the situation of
   step 2 the types of the pairs `(aᵢ, bᵢ)` converge to `p ⊗ q`. For a formula `φ(x, y, c)` in this
   type, step 1 for `¬ φ` gives a formula `F(y, z)` such that `F(y, c)` belongs to `q` and such that
   `F(y, z) ∧ ¬ φ(x, y, z)` is `n`-inconsistent for some `n`. So step 2 applies.
4. *Morley sequences of the product* (`Formalized.P0054.Commute`). The type `p` commutes with every
   type that is invariant over `M`. So if the pairs `(aᵢ, bᵢ)` are a Morley sequence of `p ⊗ q` over
   `M`, then the `aᵢ` are a Morley sequence of `p` over `M` and all `bᵢ`. The `bᵢ` are a Morley
   sequence of `q` over `M`, and if `q` is generically stable over `M`, their types converge to `q`.
   So step 3 applies.

That the Morley product of two invariant types exists and is unique is proved in
`Formalized.P0054.Product`.
-/

public section

universe u v w

open Cardinal Filter

namespace FirstOrder.Language.GlobalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {κ : Cardinal.{w}} {α β : Type}
  [Finite α] [Finite β] {p : L.GlobalType U α} {q : L.GlobalType U β}
  {r : L.GlobalType U (α ⊕ β)} {A : Set U}

omit [Finite α] [Finite β] in
/-- The set `A` together with the first `i` members of a sequence. -/
private theorem mk_lt {γ : Type} [Finite γ] (hκ : ℵ₀ < κ) (hA : #A < κ) (s : ℕ → γ → U) (i : ℕ) :
    #(A ∪ {x | ∃ j < i, ∃ k, x = s j k} : Set U) < κ := by
  refine (mk_le_mk_of_subset (Set.union_subset_union_right _ ?_)).trans_lt
    (mk_union_range_lt hκ hA (Function.uncurry s))
  rintro _ ⟨j, -, k, rfl⟩
  exact ⟨(j, k), rfl⟩

/-- Let `p` be generically stable over `A`, let `q` be invariant over `A`, and let `s₀, s₁, …` be a
Morley sequence of `p ⊗ q` over `A`. Then the first parts of the `sᵢ` are a Morley sequence of `p`
over `A` and all second parts. -/
theorem IsMorleyProduct.isMorleySequence_fst (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ) (hA : #A < κ)
    (hp : p.IsGenericallyStable A) (hq : q.IsInvariant A) (hr : r.IsMorleyProduct A p q)
    {s : ℕ → α ⊕ β → U} (hs : r.IsMorleySequence A s) :
    p.IsMorleySequence (A ∪ Set.range (Function.uncurry fun i => s i ∘ Sum.inr))
      fun i => s i ∘ Sum.inl := by
  have h (i : ℕ) := hr.realizes hU hκ Set.subset_union_left (mk_lt hκ hA s i) (hs i)
  intro i
  -- the set `A` with the first parts before `i` and the second parts before `i + 1 + m`
  let C : ℕ → Set U := fun m => A ∪ ({x | ∃ j < i, ∃ k, x = s j (.inl k)} ∪
    {x | ∃ j < i + 1 + m, ∃ k, x = s j (.inr k)})
  have hCκ (m : ℕ) : #(C m) < κ := by
    refine (mk_le_mk_of_subset (Set.union_subset_union_right _ ?_)).trans_lt
      (mk_lt hκ hA s (i + 1 + m))
    rintro _ (⟨j, hj, k, rfl⟩ | ⟨j, hj, k, rfl⟩)
    · exact ⟨j, by omega, _, rfl⟩
    · exact ⟨j, hj, _, rfl⟩
  have key (m : ℕ) : p.Realizes (C m) (s i ∘ Sum.inl) := by
    induction m with
    | zero =>
      refine (h i).2.mono ?_
      rintro _ (hx | ⟨j, hj, k, rfl⟩ | ⟨j, hj, k, rfl⟩)
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr ⟨j, hj, _, rfl⟩)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact Or.inl (Or.inr ⟨j, hj, _, rfl⟩)
        · exact Or.inr ⟨k, rfl⟩
    | succ m ih =>
      have hAC : A ⊆ C m := Set.subset_union_left
      refine ((hp.mono hAC).realizes_of_invariant hU hκ (hCκ m) (P0054.isInvariant_mono hq hAC) ih
        (b := s (i + 1 + m) ∘ Sum.inr) ((h (i + 1 + m)).1.mono ?_)).mono ?_
      · rintro _ ((hx | ⟨j, hj, k, rfl⟩ | ⟨j, hj, k, rfl⟩) | ⟨k, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨j, by omega, _, rfl⟩
        · exact Or.inr ⟨j, hj, _, rfl⟩
        · exact Or.inr ⟨i, by omega, _, rfl⟩
      · rintro _ (hx | ⟨j, hj, k, rfl⟩ | ⟨j, hj, k, rfl⟩)
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr (Or.inl ⟨j, hj, k, rfl⟩))
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact Or.inl (Or.inr (Or.inr ⟨j, hj, k, rfl⟩))
          · exact Or.inr ⟨k, rfl⟩
  -- a formula has only finitely many parameters
  rw [realizes_iff_forall_fin]
  intro n φ c hc hφ
  have hm (l : Fin n) : ∃ m, ∀ m' ≥ m, c l ∈ C m' := by
    rcases hc l with (hx | ⟨⟨j, k⟩, hx⟩) | ⟨j, hj, k, hx⟩
    · exact ⟨0, fun _ _ => Or.inl hx⟩
    · exact ⟨j, fun m' hm' => Or.inr (Or.inr ⟨j, by omega, k, hx.symm⟩)⟩
    · exact ⟨0, fun _ _ => Or.inr (Or.inl ⟨j, hj, k, hx⟩)⟩
  choose m hm using hm
  exact ((key (Finset.univ.sup m)).realize_iff φ c fun l =>
    hm l _ (Finset.le_sup (Finset.mem_univ l))).1 hφ

/-- **Morley products of generically stable types are generically stable**, over any small set `A`
in a saturated structure. -/
theorem IsMorleyProduct.isGenericallyStable (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ) (hA : #A < κ)
    (hp : p.IsGenericallyStable A) (hq : q.IsGenericallyStable A) (hr : r.IsMorleyProduct A p q) :
    r.IsGenericallyStable A := by
  refine ⟨hr.isInvariant hU hκ hA hp.1 hq.1, fun s hs φ hφ => ?_⟩
  have hb : q.IsMorleySequence A fun i => s i ∘ Sum.inr := fun i =>
    (hr.realizes hU hκ Set.subset_union_left (mk_lt hκ hA s i) (hs i)).1.mono
      (Set.union_subset_union_right _ fun _ ⟨j, hj, k, hx⟩ => ⟨j, hj, _, hx⟩)
  have h := hr.eventually_realize hU hκ hA hp (hr.isMorleySequence_fst hU hκ hA hp hq.1 hs)
    (fun φ hφ => eventually_atTop.2 (hq.2 _ hb φ hφ)) hφ
  refine eventually_atTop.1 (h.mono fun i hi => ?_)
  rwa [Sum.elim_comp_inl_inr] at hi

end FirstOrder.Language.GlobalType

namespace P0054

open FirstOrder FirstOrder.Language

/-- **Morley products of generically stable types are generically stable** (G. Conant, K. Gannon and
J. E. Hanson, *Generically stable Keisler measures*, arXiv:2608.24605v2, Theorem 5.4). Let `U` be a
monster model for the uncountable cardinal `κ`, and let `M` be a small subset of `U`, for example a
small elementary submodel. Let `p` and `q` be global types in finitely many variables that are
generically stable over `M`. Then there is exactly one global type `p ⊗ q`, and it is generically
stable over `M`. -/
theorem answer {L : Language.{u, v}} {U : Type w} [L.Structure U] {κ : Cardinal.{w}} {M : Set U}
    {α β : Type} [Finite α] [Finite β] {p : L.GlobalType U α} {q : L.GlobalType U β}
    (hU : L.IsMonster κ U) (hκ : ℵ₀ < κ) (hM : #M < κ) (hp : p.IsGenericallyStable M)
    (hq : q.IsGenericallyStable M) :
    (∃! r : L.GlobalType U (α ⊕ β), r.IsMorleyProduct M p q) ∧
      ∀ r : L.GlobalType U (α ⊕ β), r.IsMorleyProduct M p q → r.IsGenericallyStable M :=
  ⟨hp.1.existsUnique_isMorleyProduct hU.isSaturated hκ hM hq.1, fun _ hr =>
    hr.isGenericallyStable hU.isSaturated hκ hM hp hq⟩

end P0054
