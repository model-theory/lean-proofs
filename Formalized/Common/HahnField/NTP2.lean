module

public import Formalized.Common.Burden
public import Formalized.Common.HahnField.Defs
public import Mathlib.GroupTheory.Divisible
public import TauCeti.ModelTheory.Algebra.ValuedField.Theory
import Formalized.Common.FiniteStructure
import Formalized.Common.HahnField.ModelComplete
import Formalized.Common.InpPatternRows
import Formalized.Common.NTP2
import Formalized.Common.ValuedFieldBurden
import Formalized.Common.ValuedFieldEmbedding

/-!
# Fields of Hahn series over finite fields are NTP₂, for divisible groups of exponents

Let `F` be a finite field with `q` elements, and let `Γ` be a divisible ordered abelian group, for
example `ℚ`. Let `K = F⟦Γ⟧` be the field of Hahn series with exponents in `Γ` and coefficients in
`F`. We show that the theory of `K` is NTP₂, for the field `K` in the language of rings and for the
valued field `K` with its natural valuation. For `Γ = ℚ` this answers a question of S. Anscombe and
B. Boissonneau (*Elimination results for tame fields with finite residue fields*,
arXiv:2604.26129v1, Question 5.1).

## Main results

* `HahnField.isNTP2_hahnSeries`: the theory of the field `F⟦Γ⟧` is NTP₂.
* `HahnField.isNTP2_hahnSeriesTheory`: the same for the valued field `F⟦Γ⟧`.
* `HahnField.isBurden_hahnSeries` and `HahnField.isBurden_hahnSeriesTheory`: if `Γ` is not zero,
  then the burden of `K ^ n` is `n` for every `n`, for the field and for the valued field `K`.

## The proof

If `Γ = 0`, then `K` is finite, and the theory of a finite structure is NTP₂. Now let `Γ` be
divisible and not zero. It suffices to consider the valued field `K`: a pattern for the theory of
the field `K` is also a pattern for the theory of the valued field. We do not use that the valuation
ring of `K` is definable in the language of rings.

A *`q`-Frobenius lift* of a valued field is an automorphism that preserves the valuation ring and
induces the map `x ↦ x ^ q` on the residue field (`HahnField.IsFrobeniusLift`).

1. Every model of the theory of the valued field `K` is a valued subfield of the fixed field of a
   `q`-Frobenius lift of an algebraically closed valued field, and it is relatively algebraically
   closed in this fixed field (`HahnField.exists_isFrobeniusLift`). This is the only place where we
   use that `Γ` is divisible: the field `k((t^Γ))` is algebraically closed for an algebraic closure
   `k` of `F`. A field with this property is existentially closed in the fixed field, if its
   valuation is not trivial (`HahnField.exists_forall_valuation_le_iff`). It follows that the theory
   is model complete. This is a theorem of F.-V. Kuhlmann (*The algebra and model theory of tame
   valued fields*, J. Reine Angew. Math. 719 (2016), 1–43, arXiv:1304.0194v2, Theorem 7.7(a)).
2. The equations `x i = y` form an inp-pattern in `n` variables with `n` rows. Suppose that there is
   an inp-pattern in `n` variables with `n + 1` rows. Then there are a row of this pattern, given by
   a formula `φ(x; y)` and a number `k`, a model `U`, an elementary submodel `N` of `U`, an
   automorphism `g` of `N`, tuples `c j` in `N`, for `j ∈ ℤ`, with `g (c j) = c (j + 1)`, and a
   solution `a` of `φ(x; c 0)` in `U`, with two properties: no `k` of the formulas `φ(x; c j)` have
   a common solution, and the quantifier-free type of `a` over `N` is invariant under `g`. The
   second property can be achieved because in a valued field an `n`-tuple cannot depend on `n + 1`
   mutually indiscernible rows, as far as quantifier-free formulas are concerned. This follows from
   a bound for the number of the sets that are cut out by conditions `v (f x) ≤ v (g x)` with
   polynomials `f` and `g`. See `FirstOrder.Language.IsInpPattern.exists_shift` and
   `FirstOrder.Language.BoundedFormula.IsQF.exists_forall_not_hasIndependentRowsAt`.
3. On the other hand, `k` of the formulas `φ(x; c j)` do have a common solution in this situation
   (`HahnField.exists_card_eq_and_exists_forall_realize`). By step 1 we may assume that `φ` is an
   existential formula and that `φ(a; c 0)` has a witness that is algebraic over `N(a)`. The
   automorphism `g` moves it to witnesses for the formulas `φ(a; c j)`. We count how many of these
   witnesses are fixed by a `q`-Frobenius lift of the algebraic closure of `N(a)`, and we find a
   lift that fixes the elements of `N(a)` and the witnesses for `k` of the formulas. As `N` is
   existentially closed in the fixed field of this lift, these `k` formulas have a common solution
   in `N`. See the file `Formalized.Common.HahnField.Shift`.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language TauCeti
open scoped HahnSeries WithZero

universe u v w

namespace HahnField

/-! ### The burden for divisible groups of exponents -/

section HahnSeries

variable (Γ : Type w) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (F : Type u) [Field F]

/-- The theory of the valued field `F⟦Γ⟧` contains the axioms for valued fields. -/
theorem valuedField_subset_hahnSeriesTheory : Theory.valuedField ⊆ hahnSeriesTheory Γ F := by
  let := (hahnSeriesRing Γ F).valStructure
  exact fun ψ hψ => mem_completeTheory.2 (Theory.realize_sentence_of_mem Theory.valuedField hψ)

variable {Γ} in
/-- The field `F⟦Γ⟧` is infinite, if `Γ` is not zero. -/
theorem infinite_hahnSeries [Nontrivial Γ] : Infinite F⟦Γ⟧ :=
  .of_injective (fun g : Γ => HahnSeries.single g (1 : F)) fun g g' h => by
    by_contra hne
    have := congrArg (fun x : F⟦Γ⟧ => x.coeff g) h
    simp [HahnSeries.coeff_single_of_ne hne] at this

variable {Γ F} in
/-- **The upper bound.** Let `F` be a finite field, and let `Γ` be a divisible ordered abelian group
that is not zero. In the theory of the valued field `F⟦Γ⟧` there is no inp-pattern in `n` variables
with `n + 1` rows. -/
theorem not_hasInpPattern_hahnSeriesTheory [Finite F] [IsDivisibleBy Γ ℕ] [Nontrivial Γ] {n : ℕ}
    {ι : Type v} (hι : #ι = (n + 1 : ℕ)) : ¬ (hahnSeriesTheory Γ F).HasInpPattern (Fin n) ι := by
  rintro ⟨M, _, _, hM, m, φ, k, c, h⟩
  have : Finite ι := Cardinal.mk_lt_aleph0_iff.1 (hι ▸ Cardinal.natCast_lt_aleph0)
  have hcard : Nat.card (Fin n) < Nat.card ι := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card, hι, Cardinal.toNat_natCast]
    exact Nat.lt_succ_self n
  -- the shift in one of the rows
  obtain ⟨i, U, _, hMU, N, g, d, a, hd, ha, hk, hqf⟩ :=
    h.exists_shift (fun _ ψ => ψ.IsQF) fun r ψ hψ => by
      obtain ⟨m, hm⟩ := BoundedFormula.IsQF.exists_forall_not_hasIndependentRowsAt hcard hψ
      refine ⟨m, fun U _ hMU => ?_⟩
      have : U ⊨ Theory.valuedField :=
        (hMU.theory_model_iff.1 hM).mono (valuedField_subset_hahnSeriesTheory Γ F)
      exact hm U
  have : Nonempty U := hMU.nonempty_iff.1 inferInstance
  obtain ⟨J, hJ, h⟩ := exists_card_eq_and_exists_forall_realize F (hMU.theory_model_iff.1 hM) N g
    hd ha hqf (k i)
  exact hk J hJ h

/-- **The burden of `K ^ n` is `n` for the valued field `K = F⟦Γ⟧`**, for every finite field `F`,
every divisible ordered abelian group `Γ` that is not zero, and every natural number `n`. -/
theorem isBurden_hahnSeriesTheory [Finite F] [IsDivisibleBy Γ ℕ] [Nontrivial Γ] (n : ℕ) :
    (hahnSeriesTheory Γ F).IsBurden (Fin n) (n : Cardinal.{v}) := by
  let := (hahnSeriesRing Γ F).valStructure
  have : F⟦Γ⟧ ⊨ hahnSeriesTheory Γ F := inferInstanceAs (F⟦Γ⟧ ⊨ valLang.completeTheory F⟦Γ⟧)
  have := infinite_hahnSeries (Γ := Γ) F
  exact Theory.isBurden_natCast (ι₀ := ULift (Fin n)) (by simp)
    (Theory.hasInpPattern_of_infinite (N := F⟦Γ⟧) Equiv.ulift.toEmbedding)
    fun ι hι => not_hasInpPattern_hahnSeriesTheory hι

/-- **The burden of `K ^ n` is `n` for the field `K = F⟦Γ⟧` of Hahn series**, for every finite field
`F`, every divisible ordered abelian group `Γ` that is not zero, and every natural number `n`. -/
theorem isBurden_hahnSeries [Finite F] [IsDivisibleBy Γ ℕ] [Nontrivial Γ]
    [Ring.CompatibleRing F⟦Γ⟧] (n : ℕ) :
    (Language.ring.completeTheory F⟦Γ⟧).IsBurden (Fin n) (n : Cardinal.{v}) := by
  let := (hahnSeriesRing Γ F).valStructure
  have := (hahnSeriesRing Γ F).isExpansionOn_valStructure
  have := infinite_hahnSeries (Γ := Γ) F
  exact Theory.isBurden_natCast (ι₀ := ULift (Fin n)) (by simp)
    (Theory.hasInpPattern_of_infinite (N := F⟦Γ⟧) Equiv.ulift.toEmbedding)
    fun ι hι h => not_hasInpPattern_hahnSeriesTheory hι
      (h.of_isExpansionOn (LHom.sumInl : Language.ring →ᴸ valLang))

/-! ### The theories are NTP₂ for divisible groups of exponents -/

omit [IsOrderedAddMonoid Γ] in
/-- If `Γ = 0` and if `F` is finite, then the field `F⟦Γ⟧` is finite. -/
theorem finite_hahnSeries [Finite F] [Subsingleton Γ] : Finite F⟦Γ⟧ :=
  .of_injective (fun x : F⟦Γ⟧ => x.coeff 0) fun x y h => by
    ext g
    rw [Subsingleton.elim g 0]
    exact h

/-- **The theory of the valued field `F⟦Γ⟧` is NTP₂**, for every finite field `F` and every
divisible ordered abelian group `Γ`. -/
theorem isNTP2_hahnSeriesTheory [Finite F] [IsDivisibleBy Γ ℕ] : (hahnSeriesTheory Γ F).IsNTP2 := by
  rcases subsingleton_or_nontrivial Γ with h | h
  · have := finite_hahnSeries Γ F
    let := (hahnSeriesRing Γ F).valStructure
    exact Theory.isNTP2_completeTheory_of_finite F⟦Γ⟧
  · exact Theory.isNTP2_of_isBurden fun n => ⟨n, isBurden_hahnSeriesTheory Γ F n⟩

/-- **The theory of the field `F⟦Γ⟧` of Hahn series is NTP₂**, for every finite field `F` and every
divisible ordered abelian group `Γ`. -/
theorem isNTP2_hahnSeries [Finite F] [IsDivisibleBy Γ ℕ] [Ring.CompatibleRing F⟦Γ⟧] :
    (Language.ring.completeTheory F⟦Γ⟧).IsNTP2 :=
  isNTP2_hahnSeries_of_hahnSeriesTheory (isNTP2_hahnSeriesTheory Γ F)

end HahnSeries

end HahnField
