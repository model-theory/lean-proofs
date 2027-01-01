module

public import Formalized.Common.VCMinimal
public import Formalized.P0052.Algebraic
public import Formalized.P0052.Sharp
public import Formalized.P0077.Defs
import Formalized.Common.VCMinimalBasic
import Formalized.Common.VCMinimalMonster
import Formalized.P0052.Covers
import Formalized.P0052.UniformBalls

/-!
# P0052: VC-density in VC-minimal theories

Let `T` be a VC-minimal theory, and let `φ(x; y)` be a formula. Is the VC-density of `φ` at most
`|y|`, the number of parameter variables? This is Open Question 1.3 of V. Guingona, *On VC-density
in VC-minimal theories*, Notre Dame J. Formal Logic 63 (2022), arXiv:1409.8060. V. Guingona and
M. C. Laskowski (*On VC-minimal theories and variants*, Arch. Math. Logic 52 (2013),
arXiv:1110.4274) attribute it to M. Aschenbrenner, A. Dolich, D. Haskell, D. Macpherson and
S. Starchenko. Guingona answered it for `|y| ≤ 2`.

The answer is yes: there is a constant `K` such that, in every model of `T`, every finite nonempty
set `A` of `x`-tuples has at most `K * |A| ^ |y|` subsets of the form `{a ∈ A | φ(a; b)}`.

## The notions in Lean

Languages, theories, models and formulas are those of Mathlib. The following notions are defined in
`Formalized.Common.VCMinimal`.

* `T.IsVCMinimal`: there is a family of formulas `φ(x; y)`, where `x` is a single variable, such
  that no two instances of formulas in this family are independent, and every subset of a model that
  is definable with parameters is a Boolean combination of instances of formulas in this family.
  Two subsets of a model are independent if they are neither disjoint nor nested, and their union is
  not the whole model. This is Adler's definition. Guingona requires that any two instances are
  disjoint or nested. This is a stronger condition, so the theorem holds for Guingona's definition,
  too.
* `T.HasVCDensityLE φ d`: there is a constant `K` such that in every model of `T`, for every finite
  nonempty set `B` of `y`-tuples, there are at most `K * |B| ^ d` types of `x`-tuples over `B` in
  the formula `φ(x; y)`.
* `T.HasLowVCDensity`: every formula `φ(x; y)` satisfies this condition for `d = |x|`.

In the last two definitions, which are those of Guingona and Laskowski, the tuples whose types are
counted are denoted by `x`. In the question they are the parameters `y`. The theorem
`P0052.question_1_3` is stated in the words of the question.

The theory `T` is assumed to be complete, as in both papers, which work in a monster model of a
complete theory.

## Main results

* `P0052.hasLowVCDensity_of_isVCMinimal`: every complete VC-minimal theory has low VC-density.
* `P0052.question_1_3`: the same in the words of the question.
* `P0052.hasLowVCDensity_of_isReduct`: this is also true for every complete theory that is the
  reduct of a VC-minimal theory, and in particular for every complete theory that becomes VC-minimal
  when constants are added to the language.
* `P0052.not_exists_ncard_typeOver_equalsSome_le`, `P0052.not_hasVCDensityLE_equalsSome`: the
  exponent is best possible. In an infinite structure, the number of types over `B` in the formula
  `x₁ = y ∨ … ∨ x_n = y` is not bounded by `C * |B| ^ s` for any constant `C` and any real number
  `s < n`. This is proved in `Formalized.P0052.Sharp`.

The proof is by induction on the number of parameters. It needs a more general statement, in which
not only one set but a bounded number of sets belongs to every value of the parameters. This is the
theorem on finite covers (Theorem 1.5 of the paper). `Formalized.P0052.Algebraic` states it for
definable conditions on tuples (`P0052.exists_encard_traces_le_of_isVCMinimal`) and, in a special
case, for imaginary elements (`P0052.exists_encard_traces_le_of_setoid`). The same file derives the
bound for families of sets whose indices are algebraic over a fixed tuple and `n` elements of the
model (Corollary 1.6, `P0052.exists_encard_traces_le_of_algebraic_class`).

## The proof

The proof follows the paper on this problem, *VC-minimal theories have low VC-density*. The first
files are about a directed family of sets, whose members are called balls, and they do not mention
formulas.

* `Formalized.P0052.Defs`, `Formalized.P0052.Splittings`, `Formalized.P0052.Components`,
  `Formalized.P0052.Balls`: balls, their splittings into smaller balls, components, and sums of
  balls modulo two (Section 2 of the paper).
* `Formalized.P0052.ReducedBound`: a bound for the number of balls in short representations.
* `Formalized.P0052.Energy`, `Formalized.P0052.Regions`, `Formalized.P0052.Choice`: the invariant
  choice (Section 3).
* `Formalized.P0052.LimitLists`, `Formalized.P0052.Boundary`: the balls at which a finite cover
  changes (Section 4).
* `Formalized.P0052.Reconstruct`, `Formalized.P0052.Eliminate`: the combinatorial part of the
  elimination of a variable (Section 5).

The other files are about definable sets in a monster model.

* `Formalized.P0052.Definable`, `Formalized.P0052.Lists`: preparations.
* `Formalized.P0052.UniformBalls`: the sets of a definable family are sums of boundedly many balls
  from one definable family.
* `Formalized.P0052.FiniteOrbit`, `Formalized.P0052.Control`: let a definable family of subsets of
  `I` depend on an element `u` and on other parameters. To every `i` in `I` belong boundedly many
  balls, which are algebraic over `i` and the other parameters, such that the following is true. If
  `S` is a small subset of `I`, then the traces of the family on `S` depend only on the position of
  `u` with respect to the balls that belong to the elements of `S`.
* `Formalized.P0052.Step`, `Formalized.P0052.Covers`: the elimination of one variable, and the
  induction on the number of variables.

The main differences from the paper are these.

* The components of balls are defined without graphs. Two balls are in the same component if they
  are contained in a ball `D` such that there are only finitely many balls between them and `D`, and
  all of these, except possibly the two given ones, are finite unions of smaller balls.
* Generic points of balls are ultrafilters, not elements of an elementary extension.
* The paper uses centres of bounded sets in a Hilbert space. Here they are replaced by finitely
  supported weights that nearly maximize a certain function.
* The number of balls in short representations is bounded explicitly, not by compactness.
* The induction works with tuples of elements of the model, and not with imaginary elements. This is
  no restriction, because, as in Theorem 1.5 of the paper, only the number of different sets has to
  be bounded, and not the number of tuples.
-/

@[expose] public section

open Set Cardinal FirstOrder

universe u v w u' v'

namespace P0052

variable {L : Language.{u, v}} {T : L.Theory}

/-- **Main theorem.** Every complete VC-minimal theory has low VC-density. This means that for every
formula `φ(x; y)` there is a constant `K` such that there are at most `K * |B| ^ |x|` types of
`x`-tuples over `B` in the formula `φ`, for every finite nonempty set `B` of `y`-tuples. -/
theorem hasLowVCDensity_of_isVCMinimal (hc : T.IsComplete) (hT : T.IsVCMinimal) :
    T.HasLowVCDensity := by
  -- Let `𝕄` be a monster model of `T`.
  let κ : Cardinal.{max u v} := Order.succ (max ℵ₀ L.card)
  obtain ⟨𝕄, h𝕄⟩ := Language.Theory.IsSatisfiable.exists_isMonster.{u, v, 0} hc.1 κ
  have hκ : ℵ₀ < κ := Order.lt_succ_of_le (le_max_left _ _)
  have hL : L.card < κ := Order.lt_succ_of_le (le_max_right _ _)
  refine (hc.hasLowVCDensity_iff 𝕄).2 fun m n φ => ?_
  simp only [Language.Formula.encard_typeSpace]
  rcases subsingleton_or_nontrivial 𝕄 with h𝕄' | h𝕄'
  · -- If `𝕄` has only one element, there is only one tuple.
    refine ⟨1, fun B hB => ?_⟩
    rw [Nat.cast_one, one_mul]
    norm_cast
    refine (ncard_le_one (toFinite _)).2 ?_ |>.trans (Nat.one_le_pow _ _ hB.card_pos)
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    rw [Subsingleton.elim a a']
  · obtain ⟨C, hC⟩ := exists_encard_traces_le h𝕄 hκ hL
      (hasUniformBalls hc hT h𝕄.isSaturated hκ hL) m (ε := Empty) (ζ := Empty)
      (E := fun _ _ _ => True) (χ := fun i _ a _ => φ.Realize (Sum.elim a i)) (p := 1)
      (by fun_prop) (by fun_prop) (fun a c => encard_le_one_iff.2 <| by
        rintro _ _ ⟨e, -, rfl⟩ ⟨e', -, rfl⟩
        rfl)
    refine ⟨C, fun B hB => ?_⟩
    rw [(Language.Formula.finite_range_typeOver φ B.finite_toSet).cast_ncard_eq]
    refine le_trans (encard_le_encard ?_) ((hC default B hB).trans (by push_cast; rfl))
    rintro _ ⟨a, rfl⟩
    exact ⟨a, default, trivial, rfl⟩

/-- **The answer to the question**, in the words of the question. Let `T` be a complete VC-minimal
theory, and let `φ(x; y)` be a formula. There is a constant `K` such that, in every model of `T`,
every finite nonempty set `A` of `x`-tuples has at most `K * |A| ^ |y|` subsets of the form
`{a ∈ A | φ(a; b)}`. -/
theorem question_1_3 (hc : T.IsComplete) (hT : T.IsVCMinimal) {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)) :
    ∃ K : ℕ, ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (A : Finset (Fin m → M)),
      A.Nonempty →
        {S : Set (Fin m → M) | ∃ b : Fin n → M, S = {a | a ∈ A ∧ φ.Realize (Sum.elim a b)}}.encard ≤
          K * A.card ^ n := by
  -- The roles of the two tuples are exchanged.
  obtain ⟨K, hK⟩ := hasLowVCDensity_of_isVCMinimal hc hT n m (φ.relabel Sum.swap)
  obtain ⟨N⟩ := hc.1
  refine ⟨K, fun M _ _ _ A hA => ?_⟩
  have h : {S : Set (Fin m → M) | ∃ b : Fin n → M, S = {a | a ∈ A ∧ φ.Realize (Sum.elim a b)}} =
      range (Language.Formula.typeOver (φ.relabel Sum.swap : L.Formula (Fin n ⊕ Fin m))
        (A : Set (Fin m → M))) := by
    ext S
    simp only [mem_ofPred_eq, mem_range, eq_comm (a := S)]
    refine exists_congr fun b => ?_
    simp [Language.Formula.typeOver, Set.ext_iff, Language.Formula.realize_relabel]
  -- In some model `N` of `T` there is a set with at most as many elements as `A` and at least as
  -- many types over it.
  obtain ⟨A', hcard, hne, hle⟩ :=
    (hc.models_elementarily_equivalent N M).exists_finset_ncard_le (φ.relabel Sum.swap) A
  rw [h, ← (Language.Formula.finite_range_typeOver _ A.finite_toSet).cast_ncard_eq]
  have := hle.trans ((hK N A' (hne hA)).trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hcard n)))
  exact_mod_cast this

/-- The result also holds for reducts: if a complete theory is the reduct of a VC-minimal theory,
then it has low VC-density. -/
theorem hasLowVCDensity_of_isReduct {L' : Language.{u', v'}} {ι : L →ᴸ L'} {T' : L'.Theory}
    (hc : T.IsComplete) (h : P0077.IsReduct T ι T') (hT' : T'.IsVCMinimal) :
    T.HasLowVCDensity := by
  obtain ⟨M⟩ := h.isSatisfiable hc.1
  let := ι.reduct M
  have : M ⊨ T := h.model M
  have hc' := Language.completeTheory.isComplete L' M
  have hT'' : (L'.completeTheory M).IsVCMinimal := by
    obtain ⟨Φ, hΦ⟩ := hT'
    refine ⟨Φ, fun N _ _ _ => ?_⟩
    have : N ⊨ T' := (Language.Theory.model_iff _).2 fun σ hσ =>
      Language.Theory.realize_sentence_of_mem (L'.completeTheory M)
        (Language.Theory.realize_sentence_of_mem T' hσ : M ⊨ σ)
    exact hΦ N
  refine (hc.hasLowVCDensity_iff M).2 fun m n φ => ?_
  obtain ⟨K, hK⟩ := (hc'.hasLowVCDensity_iff M).1 (hasLowVCDensity_of_isVCMinimal hc' hT'') m n
    (ι.onFormula φ)
  refine ⟨K, fun B hB => ?_⟩
  simpa [Language.Formula.typeSpace, Language.LHom.realize_onFormula] using hK B hB

end P0052
