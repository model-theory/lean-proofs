module

public import Formalized.P0089
public import Formalized.P0089.All.Large
import Formalized.P0089.All.Transfer
import Formalized.P0089.IntPoly

/-!
# P0089: one quantifier does not suffice, and the complete answer

Let `k` be a pseudo-algebraically closed field. We show that the valuation ring `k[[t]]` of the
field `k((t))` is not defined by any formula without parameters that is obtained by finitely many
conjunctions and disjunctions from formulas `∃ y, θ(x, y)` with one existential quantifier. Here
each `θ` is a quantifier-free formula of the language of fields, that is, of the language of rings
together with a symbol for the inverse. This is Theorem 1.3 of the paper on P0089, *Two existential
quantifiers, but not one, define henselian valuation rings with pseudo-algebraically closed residue
field*.

The field `k((t))` with this valuation ring is henselian, and its residue field is `k`. So for no
pseudo-algebraically closed field `k` does such a formula define the valuation ring in all henselian
valued fields whose residue field is elementarily equivalent to `k`. This answers the second part of
Question 3.11 of S. Anscombe and B. Boissonneau, *Elimination results for tame fields with finite
residue fields*, arXiv:2604.26129v1. The first part is answered in the file `Formalized.P0089`: two
quantifiers suffice if `k` does not contain the algebraic closure of its prime field. The theorem
`P0089.answer` contains both answers. The notions are explained in the file `Formalized.P0089`.

## Main results

* `P0089.answer`: the complete answer to the question, for every field `k` as in the question.
* `P0089.not_forall_realize_iff_mem_powerSeriesRing`: Theorem 1.3 of the paper, for the single
  valued field `k((t))`. This includes the formulas `∃ y, g(x) = h₁(y) / h₂(y)`, where `g`, `h₁` and
  `h₂` are polynomials with coefficients in the prime field
  (`P0089.not_forall_exists_aeval_eq_iff`).
* `P0089.not_forall_henselian_realize_iff`: the consequence for the class of all henselian valued
  fields whose residue field is elementarily equivalent to `k`.
* `P0089.IsLarge.not_forall_realize_iff`: the theorem holds for every *large* field `k`, that is,
  for every field `k` that is existentially closed in `k((t))`. Every pseudo-algebraically closed
  field is large (`P0089.IsPAC.isLarge`). The paper says this in a remark at the end.

## The proof

The idea of the proof is that of the paper. Suppose that a formula `Φ` as above defines `k[[t]]` in
`k((t))`. Then it is true in `k((t))` at all elements of `k`. Hence it is true in `k` at all
elements of `k`: a witness in `k((t))` either is algebraic over `k` and so belongs to `k`, or it can
be replaced by an element of `k`, because only finitely many elements are excluded. So `Φ` is also
true in every elementary extension `k*` of `k` at all elements of `k*`. Now a suitable `k*` contains
a field of series in a variable `s`. So `Φ` is true in `k*` at `s⁻¹`. Let `F` be the field of the
elements of `k` that are algebraic over the prime field. The witnesses can be chosen in a finite
extension `E` of a field of series over `F`. This field embeds into `k((t))`, and `s⁻¹` is mapped to
an element outside `k[[t]]`. So `Φ` is true in `k((t))` at this element, a contradiction.

The proof differs from the one in the paper in the following points.

* In the paper, the field of series is `F((s))`. A finite extension `E` of this field is complete,
  and the structure theory of complete fields with a discrete valuation shows that `E` is isomorphic
  to `F((t))`. This theory is not used here. The field of series is now the field `L` of all Hahn
  series over `F` with exponents in `ℚ` that are algebraic over `F(s)`. It embeds into `k*`, and it
  is relatively algebraically closed there. This follows from a theorem of S. Mac Lane, by which the
  field of Hahn series over an algebraic closure of `F` is algebraically closed, and from Galois
  theory (`Formalized.P0089.All.HahnClosed`).
* So the witnesses lie in `L`, and hence in a finite extension `E` of `F(s)` in `L`. The field
  `E` embeds into `F((t))`: an element of `E` is expanded in powers of an element of least positive
  order (`Formalized.P0089.All.Expansion`).
* The elementary extension `k*` is an ultrapower of `k`, and not a model from the compactness
  theorem (`Formalized.P0089.All.Ultrapower`).
* Formulas with a symbol for the inverse are treated directly, and they are not replaced by formulas
  of the language of rings (`Formalized.P0089.Descent`).
-/

@[expose] public section

open FirstOrder FirstOrder.Ring IsLocalRing LaurentSeries Polynomial

universe u v

namespace P0089

/-! ### The field `k((t))` -/

/-- **One quantifier is not enough for large fields.** Let `k` be a large field. Let `Φ(x)` be a
formula that is obtained by finitely many conjunctions and disjunctions from formulas
`∃ y, θ(x, y)`, where each `θ` is a quantifier-free formula of the language of fields without
parameters. Then `Φ` does not define `k[[t]]` in `k((t))`. -/
theorem IsLarge.not_forall_realize_iff {k : Type u} [Field k] (hk : IsLarge k)
    {Φ : fieldLanguage.Formula (Fin 1)} (hΦ : IsOneQuantifierComb Φ) :
    ¬ ∀ x : k⸨X⸩, Φ.Realize (fun _ => x) ↔ x ∈ powerSeriesRing k := by
  intro hall
  -- `Φ` is true in `k((t))` at all elements of `k`, and hence it is true in `k`
  have := hk.infinite
  have h (a : k) : Φ.Realize fun _ => a :=
    hΦ.realize_of_algebraMap
      (LaurentSeries.mem_range_algebraMap_of_isAlgebraic fun x _ => ⟨x, rfl⟩)
      ((hall _).2 (algebraMap_mem_powerSeriesRing a))
  -- the elements of `k` that are algebraic over the prime field form a perfect field
  have : PerfectField (⊥ : Subfield k) := perfectField_bot k
  have : PerfectField (algebraicClosure (⊥ : Subfield k) k) :=
    Algebra.IsAlgebraic.perfectField (K := (⊥ : Subfield k))
  have hF (x : k) (hx : IsAlgebraic (algebraicClosure (⊥ : Subfield k) k) x) :
      x ∈ Set.range (algebraMap (algebraicClosure (⊥ : Subfield k) k) k) :=
    ⟨⟨x, mem_algebraicClosure_iff.2 (hx.restrictScalars (⊥ : Subfield k))⟩, rfl⟩
  obtain ⟨x, hx, hx'⟩ := exists_notMem_realize hF hk hΦ h
  exact hx ((hall x).1 hx')

/-- **Theorem 1.3 of the paper.** Let `k` be a pseudo-algebraically closed field. Let `Φ(x)` be a
formula that is obtained by finitely many conjunctions and disjunctions from formulas
`∃ y, θ(x, y)`, where each `θ` is a quantifier-free formula of the language of fields without
parameters. Then `Φ` does not define `k[[t]]` in `k((t))`. -/
theorem not_forall_realize_iff_mem_powerSeriesRing {k : Type u} [Field k] (hk : IsPAC k)
    {Φ : fieldLanguage.Formula (Fin 1)} (hΦ : IsOneQuantifierComb Φ) :
    ¬ ∀ x : k⸨X⸩, Φ.Realize (fun _ => x) ↔ x ∈ powerSeriesRing k :=
  hk.isLarge.not_forall_realize_iff hΦ

/-- No formula `∃ y, g(x) = h₁(y) / h₂(y)`, where `g`, `h₁` and `h₂` are polynomials with
coefficients in the prime field, defines `k[[t]]` in `k((t))`. Here `a / 0 = 0`. -/
theorem not_forall_exists_aeval_eq_iff {k : Type u} [Field k] (hk : IsPAC k)
    (g h₁ h₂ : (⊥ : Subfield k⸨X⸩)[X]) :
    ¬ ∀ x : k⸨X⸩, (∃ y : k⸨X⸩, aeval x g = aeval y h₁ / aeval y h₂) ↔ x ∈ powerSeriesRing k := by
  obtain ⟨θ, -, hθ, -, hθ', -⟩ := exists_isQF_separated g h₁ h₂
  refine fun hall => not_forall_realize_iff_mem_powerSeriesRing hk (.ex hθ) fun x => ?_
  rw [realize_ex_iff]
  simpa only [hθ'] using hall x

/-! ### All henselian valued fields with residue field elementarily equivalent to `k` -/

/-- Let `k` be a pseudo-algebraically closed field. Then no formula as in Theorem 1.3 defines the
valuation ring in all henselian valued fields whose residue field is elementarily equivalent
to `k`. -/
theorem not_forall_henselian_realize_iff {k : Type u} [Field k] (hk : IsPAC k)
    {Φ : fieldLanguage.Formula (Fin 1)} (hΦ : IsOneQuantifierComb Φ) :
    ¬ ∀ (K : Type u) [Field K] (O : ValuationSubring K) [HenselianLocalRing O],
      ElemEquiv (ResidueField O) k → ∀ x : K, Φ.Realize (fun _ => x) ↔ x ∈ O := fun hall =>
  not_forall_realize_iff_mem_powerSeriesRing hk hΦ
    (hall k⸨X⸩ (powerSeriesRing k) (elemEquiv_residueField k))

/-- **The answer to Question 3.11 of Anscombe and Boissonneau.** Let `k` be a pseudo-algebraically
closed field that does not contain the algebraic closure of its prime field. Consider all henselian
valued fields whose residue field is elementarily equivalent to `k`.

1. There is a formula `∃ y z, θ(x, y, z)` with `θ` quantifier-free and without parameters that
   defines the valuation ring in all these valued fields.
2. No formula `∃ y, θ(x, y)` with `θ` quantifier-free and without parameters does.
3. No formula `∃ y, g(x) = h₁(y) / h₂(y)` does, where `g`, `h₁` and `h₂` are polynomials with
   integer coefficients and `a / 0 = 0`.
4. Already in the single field `k((t))`, the valuation ring `k[[t]]` is not defined by any formula
   without parameters that is obtained by finitely many conjunctions and disjunctions from formulas
   `∃ y, θ(x, y)` with `θ` quantifier-free, even if these formulas contain a symbol for the
   inverse. -/
theorem answer (k : Type u) [Field k] (hk : IsPAC k) (hk' : ¬ ContainsAlgClosurePrimeField k) :
    (∃ θ : Language.ring.BoundedFormula (Fin 1) 2, θ.IsQF ∧ Defines.{u, v} k θ.ex.ex) ∧
    (∀ θ : Language.ring.BoundedFormula (Fin 1) 1, θ.IsQF → ¬ Defines.{u, u} k θ.ex) ∧
    (∀ g h₁ h₂ : ℤ[X], ¬ ∀ (K : Type u) [Field K] (O : ValuationSubring K) [HenselianLocalRing O],
      ElemEquiv (ResidueField O) k →
        ∀ x : K, (∃ y : K, aeval x g = aeval y h₁ / aeval y h₂) ↔ x ∈ O) ∧
    ∀ Φ : fieldLanguage.Formula (Fin 1), IsOneQuantifierComb Φ →
      ¬ ∀ x : k⸨X⸩, Φ.Realize (fun _ => x) ↔ x ∈ powerSeriesRing k := by
  refine ⟨two_quantifiers k hk hk', fun θ hθ hall => ?_, fun g h₁ h₂ hall => ?_,
    fun Φ hΦ => not_forall_realize_iff_mem_powerSeriesRing hk hΦ⟩
  · let := compatibleRingOfRing k⸨X⸩
    exact not_forall_realize_iff_mem_powerSeriesRing hk (isOneQuantifierComb_onFormula hθ) fun x =>
      (ringToField.realize_onFormula θ.ex).trans
        (hall k⸨X⸩ (powerSeriesRing k) (elemEquiv_residueField k) x)
  · refine not_forall_exists_aeval_eq_iff hk (g.map (Int.castRingHom _))
      (h₁.map (Int.castRingHom _)) (h₂.map (Int.castRingHom _)) fun x => ?_
    simpa only [aeval_map_intCastRingHom] using
      hall k⸨X⸩ (powerSeriesRing k) (elemEquiv_residueField k) x

end P0089
