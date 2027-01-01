module

public import Formalized.P0031.Main
public import Formalized.P0031.Sanity

/-!
# P0031: countable recursively saturated models are determined by their automorphism groups

Are there countable recursively saturated models `M` and `N` of Peano arithmetic that are not
isomorphic, but whose automorphism groups are isomorphic as abstract groups? This is Question 7 of
J. H. Schmerl, *Automorphism groups of countable arithmetically saturated models of Peano
arithmetic*, J. Symb. Log. 80 (2015), 1411–1434, who mentions the same question for countable
arithmetically saturated models. It goes back to H. Kotlarski, *On elementary cuts in recursively
saturated models of Peano arithmetic*, Fund. Math. 120 (1984), 205–222, Problem 5.1, who asks
whether the group depends on the model. For arithmetically saturated models with the same theory the
answer was known: R. Kossak and J. H. Schmerl, *The automorphism group of an arithmetically
saturated model of Peano arithmetic*, J. London Math. Soc. (2) 52 (1995), 235–244.

There are no such models (`P0031.question_7`), because the group determines the model. More
precisely, every isomorphism between the abstract groups `Aut(M)` and `Aut(N)` is conjugation with a
unique isomorphism from `M` to `N` (`P0031.main`). Nothing is assumed about the theories of `M` and
`N`. So the groups of countable recursively saturated models of two different completions of Peano
arithmetic are never isomorphic.

## The notions in Lean

The language of arithmetic, Peano arithmetic and its models are taken from the library Foundation.
Recursive saturation is taken from the library AlphaCentauri.

* `ℒₒᵣ` is the language with the symbols `0`, `1`, `+`, `·`, `=` and `<`. A type `M` with these
  operations and a relation `<` (`ORingStructure M`) is a structure for this language, in which `=`
  means equality, and `M↓[ℒₒᵣ] ⊧* T` says that it is a model of the theory `T`.
* `𝗣𝗔` consists of the axioms of a discretely ordered commutative semiring and of the induction
  axioms for all formulas of the language, with parameters.
* `RecursivelySaturated ℒₒᵣ M`: let `p` be a set of formulas with finitely many parameters from `M`,
  such that the set of the Gödel numbers of these formulas is computable. If every finite subset of
  `p` is satisfied in `M`, then one tuple of elements of `M` satisfies all formulas in `p`. This
  definition allows formulas in any finite number of variables. For models of Peano arithmetic this
  is the same as recursive saturation for formulas in one variable, because finite tuples have codes
  (`P0028.recursivelySaturated_iff` in `Formalized.P0028.Sanity`).
* `M ≃+* N` is the type of all bijections from `M` to `N` that preserve `+` and `·`. They also
  preserve `0`, `1`, the order and all formulas (`P0031.ringEquiv_lt`, `P0031.ringEquiv_eval`). So
  they are the isomorphisms from `M` to `N`.
* `RingAut M` is the group of all these bijections from `M` to `M`, with composition. So it is the
  automorphism group of the model.
* `RingAut M ≃* RingAut N` is the type of all isomorphisms between these two groups as abstract
  groups: bijections that respect the multiplication. Nothing is assumed about a topology.
* `∃! r` means that there is exactly one `r`.

Arithmetically saturated models are recursively saturated by definition, so the theorems also cover
the second form of the question. There are countable recursively saturated models
(`P0032.exists_countable_recursivelySaturated`), and their automorphism groups are not trivial
(`P0031.exists_ringAut_apply_ne`). All models lie in `Type`. Every countable model is isomorphic to
one of these, so this is no restriction.

## Main results

The numbers are those of the paper on P0031, *Countable recursively saturated models of Peano
arithmetic are determined by their automorphism groups*.

* `P0031.main` (Theorem 1.2): for every isomorphism `α` from `Aut(M)` to `Aut(N)` there is exactly
  one isomorphism `r` from `M` to `N` such that `α(g) = r ∘ g ∘ r⁻¹` for all `g`.
* `P0031.question_7` (Question 1.1): the question itself.
* `P0031.exists_eq_conj` and `P0031.center_eq_bot` (Corollary 1.3): all automorphisms of the group
  `Aut(M)` are inner, and its centre is trivial.
* `P0031.nonempty_ringEquiv_iff`: two countable recursively saturated models are isomorphic if and
  only if their automorphism groups are isomorphic.
* `P0031.IsCompatible.exists_ringEquiv` (Theorem 9.2): let `Φ : M → N` be a bijection that preserves
  the order and satisfies `Φ (g x) = α(g) (Φ x)` for all `g` and `x`. Then there is an isomorphism
  from `M` to `N` with the same property. This theorem does not use the small index property.
* `P0031.exists_isExpCut_mem_iff` (Theorem 5.1): Kaye's theorem on the closed normal subgroups of
  the automorphism group, for the stabilizer of an element.
* `P0031.exists_isRamsey` (Fact 7.1): the finite Ramsey theorem inside a model of Peano arithmetic.
  The exponent may be nonstandard.

## The proof

Let `α` be an isomorphism between the abstract groups `Aut(M)` and `Aut(N)`.

* *The topology* (`Formalized.P0031.Order`). The automorphism groups have the small index property:
  every subgroup of index less than the continuum is open. This is the theorem for problem P0032
  (`Formalized.P0032`). So `α` is a homeomorphism for the topology of pointwise convergence
  (`P0031.isHomeo`).
* *The order* (`Formalized.P0031.Cuts`, `Formalized.P0031.Kaye`, `Formalized.P0031.OrderIso`,
  `Formalized.P0031.Order`). Let `K` be a closed normal subgroup of the stabilizer of an element
  `b`. By Kaye's theorem there is a cut `J`, closed under exponentiation, such that `K` consists of
  all automorphisms that fix `b` and all elements of `J`. In this way the topological group
  determines the nonstandard elements up to a standard distance, together with their order. We
  obtain a bijection `Φ : M → N` that preserves the order and satisfies `Φ (g x) = α(g) (Φ x)`
  (`P0031.exists_isCompatible`). In general `Φ` does not respect the addition.
* *Sequences that do not distinguish elements of the same type* (`Formalized.P0031.Ramsey`,
  `Formalized.P0031.Indifferent`). Let `c` be an element of a model. With Ramsey's theorem we find
  many increasing sequences `V` such that the type of a pair `(u, V)` with `u < c` depends only on
  the type of `u`.
* *Images* (`Formalized.P0031.Images`). Let `X` be a coded set whose elements all have the same
  type. We choose two such sequences with suitable coincidences and use them to show that the image
  of `X` under `Φ` is a coded set, too (`P0031.IsCompatible.exists_image`).
* *Counting* (`Formalized.P0031.Arithmetic`). If `X` has `k` elements in the sense of `M`, then the
  number `r(k)` of elements of its image in the sense of `N` depends only on `k`. Disjoint unions
  show that `r` respects the addition, and products show that it respects the multiplication. So `r`
  is an isomorphism, and it is compatible with `α`.
* *Uniqueness*. Only the identity commutes with all automorphisms of `M`
  (`P0031.eq_one_of_forall_commute`).

No theorem from the literature is used as a hypothesis.

## Differences from the paper

The proof follows the paper, with the following exceptions. They make the formal proof shorter, or a
lemma more general.

* *Coded sets.* Where the paper has a bounded set that is definable with parameters, the files have
  its code, which is an element of the model.
* *Constants.* The paper proves Kaye's theorem for models with finitely many constants. Here there
  is one constant `b`, and it is one more variable in all formulas. Theorem 9.2 is proved here for
  models without constants only.
* *Cuts.* The paper shows that `α` gives a bijection between the cuts of `M` and the cuts of `N`
  whose setwise stabilizers are open. Here we consider for each nonstandard element only the two
  cuts next to it (`P0031.exists_corresponds`).
* *Increasing sequences.* In the part on Ramsey's theorem the paper considers sets with `d` elements
  in the sense of `M`. Here these are increasing sequences of length `d` (`P0031.Pow`).
* *Coincidences.* For the elements `u₀ < u₁ < …` of a coded set, the paper finds two sequences `V`
  and `W` as above such that the entry of `V` at `uᵢ` is the entry of `W` at `uᵢ₊₁` (Corollary 7.7
  (ii)). Here this is proved for any two increasing sequences of the same length in the place of
  `uᵢ` and `uᵢ₊₁` (`P0031.exists_indifferent_eq`). Then the same lemma also shows that the number
  `r(k)` depends only on `k`.

The paper quotes the finite Ramsey theorem for nonstandard exponents. The files prove it.

The files do not contain Section 10 of the paper, on isomorphisms between open subgroups, on
saturated models of cardinality `ℵ₁` and on the lattice of elementary submodels. They do not contain
the example of a map `Φ` that does not respect the addition (Example 6.2), the remark on the
distance between `Φ x` and `r(x)` (Remark 9.3) and the remarks on bi-interpretations either.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0031

/-- **Theorem 1.2 of the paper.** Let `M` and `N` be countable recursively saturated models of Peano
arithmetic, and let `α` be an isomorphism between the abstract groups `Aut(M)` and `Aut(N)`. Then
there is exactly one isomorphism `r` from `M` to `N` such that `α(g) = r ∘ g ∘ r⁻¹` for all `g`. -/
theorem main {M N : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M]
    [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable N]
    (hM : RecursivelySaturated ℒₒᵣ M) (hN : RecursivelySaturated ℒₒᵣ N)
    (α : RingAut M ≃* RingAut N) :
    ∃! r : M ≃+* N, ∀ (g : RingAut M) (x : N), α g x = r (g (r.symm x)) := by
  let β : aut M ≃* aut N := (P0032.ringAutEquiv.symm.trans α).trans P0032.ringAutEquiv
  have key (r : M ≃+* N) : (∀ (g : RingAut M) (x : N), α g x = r (g (r.symm x))) ↔
      ∀ (g : aut M) (x : M), r ((g : Equiv.Perm M) x) = (β g : Equiv.Perm N) (r x) := by
    constructor
    · intro h g x
      have := h (P0032.ringAutEquiv.symm g) (r x)
      rw [RingEquiv.symm_apply_apply] at this
      exact this.symm
    · intro h g x
      have := h (P0032.ringAutEquiv g) (r.symm x)
      rw [RingEquiv.apply_symm_apply] at this
      exact this.symm
  simp only [key]
  exact existsUnique_ringEquiv hM hN β

/-- **Schmerl's Question 7** (Question 1.1 of the paper): are there countable recursively saturated
models `M` and `N` of Peano arithmetic that are not isomorphic, but whose automorphism groups are
isomorphic as abstract groups? The answer is no. Schmerl also mentions the question for countable
arithmetically saturated models; they are recursively saturated, and so the answer is the same. -/
theorem question_7 : ¬∃ (M N : Type) (_ : ORingStructure M) (_ : ORingStructure N),
    M↓[ℒₒᵣ] ⊧* 𝗣𝗔 ∧ N↓[ℒₒᵣ] ⊧* 𝗣𝗔 ∧ Countable M ∧ Countable N ∧
      RecursivelySaturated ℒₒᵣ M ∧ RecursivelySaturated ℒₒᵣ N ∧
        IsEmpty (M ≃+* N) ∧ Nonempty (RingAut M ≃* RingAut N) := by
  rintro ⟨M, N, _, _, _, _, _, _, hM, hN, h, ⟨α⟩⟩
  obtain ⟨r, -, -⟩ := main hM hN α
  exact h.elim r

/-- **Corollary 1.3 of the paper**, first part. Every automorphism of the group `Aut(M)` is
inner. -/
theorem exists_eq_conj {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M]
    (hM : RecursivelySaturated ℒₒᵣ M) (β : RingAut M ≃* RingAut M) :
    ∃ r : RingAut M, ∀ g, β g = r * g * r⁻¹ := by
  obtain ⟨r, hr, -⟩ := main hM hM β
  exact ⟨r, fun g ↦ RingEquiv.ext (hr g)⟩

/-- **Corollary 1.3 of the paper**, second part. The group `Aut(M)` has trivial centre. -/
theorem center_eq_bot {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M]
    (hM : RecursivelySaturated ℒₒᵣ M) : Subgroup.center (RingAut M) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun c hc ↦ ?_
  refine (main hM hM (MulEquiv.refl _)).unique (fun g x ↦ ?_) fun _ _ ↦ rfl
  -- conjugation with `c` is the identity
  have h₁ : c * g * c⁻¹ = g := by
    rw [← Subgroup.mem_center_iff.mp hc g, mul_inv_cancel_right]
  exact (congrArg (fun f : RingAut M ↦ f x) h₁).symm

/-- Two countable recursively saturated models of Peano arithmetic are isomorphic if and only if
their automorphism groups are isomorphic. -/
theorem nonempty_ringEquiv_iff {M N : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M]
    [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable N]
    (hM : RecursivelySaturated ℒₒᵣ M) (hN : RecursivelySaturated ℒₒᵣ N) :
    Nonempty (M ≃+* N) ↔ Nonempty (RingAut M ≃* RingAut N) := by
  constructor
  · rintro ⟨r⟩
    exact ⟨{ toFun := fun g ↦ (r.symm.trans g).trans r
             invFun := fun g ↦ (r.trans g).trans r.symm
             left_inv := fun g ↦ RingEquiv.ext fun x ↦ by simp
             right_inv := fun g ↦ RingEquiv.ext fun x ↦ by simp
             map_mul' := fun g h ↦ RingEquiv.ext fun x ↦ by simp }⟩
  · rintro ⟨α⟩
    obtain ⟨r, -, -⟩ := main hM hN α
    exact ⟨r⟩

end P0031
