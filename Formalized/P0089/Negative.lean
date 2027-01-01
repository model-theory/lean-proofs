module

public import Formalized.Common.LaurentSeries
public import Formalized.P0089.Defs
public import Formalized.P0089.FieldLanguage
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Formalized.P0089.Descent
import Formalized.P0089.PACExtension
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Data.Rat.Encodable
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# P0089: one quantifier does not suffice

Let `P` be a field, and let `P(s)` be the field of rational functions over `P`. Let `k` be an
extension of `P(s)` such that every element of `k` that is algebraic over `P(s)` belongs to `P(s)`.
We show that the valuation ring `k[[t]]` of the field `k((t))` is not defined by any formula `Φ(x)`
that is obtained by finitely many conjunctions and disjunctions from formulas `∃ y, θ(x, y)`, where
`θ` is a quantifier-free formula of the language of fields (`P0089.not_forall_realize_iff`).

The reason is the following (`P0089.realize_of_realize`). The elements of `k((t))` that are
algebraic over `P(s)` belong to `P(s)`, too. So if `∃ y, θ(s, y)` is true in `k((t))`, then it is
also true in `P(s)`; this is shown in the file on descent. There is an embedding of `P(s)` into
`k((t))` that maps `s` to `t⁻¹`. Hence `∃ y, θ(t⁻¹, y)` is true in `k((t))`. It follows that if
`Φ(s)` is true in `k((t))`, then so is `Φ(t⁻¹)`. But `s` lies in `k[[t]]`, and `t⁻¹` does not.

It remains to find such a field `k` that is pseudo-algebraically closed and does not contain the
algebraic closure of its prime field (`P0089.exists_field`). We take for `P` the prime field of
characteristic `p`. The field `P(s)` is countable, and so there is a pseudo-algebraically closed
field `k` in which `P(s)` is relatively algebraically closed; this is shown in the file on
extensions. A polynomial with integer coefficients, monic and of positive degree, that has no zero
in `P` has no zero in `k` either (`P0089.not_containsAlgClosurePrimeField`).
-/

@[expose] public section

open FirstOrder LaurentSeries Polynomial

namespace P0089

/-! ### Transfer from `s` to `t⁻¹` -/

section Transfer

/-- There is an embedding of the field `P(s)` of rational functions into `k((t))` that maps `s`
to `t⁻¹`. -/
theorem exists_ringHom_X_eq (P k : Type*) [Field P] [Field k] [Algebra P k] :
    ∃ ι : RatFunc P →+* k⸨X⸩, ι RatFunc.X = HahnSeries.single (-1) 1 :=
  ⟨((IntermediateField.val _).comp
    (RatFunc.algEquivOfTranscendental _ (transcendental_single_neg_one P)).toAlgHom).toRingHom,
    RatFunc.algEquivOfTranscendental_X _ (transcendental_single_neg_one P)⟩

variable {P k : Type*} [Field P] [Field k] [Algebra (RatFunc P) k]

/-- **Transfer.** Suppose that every element of `k` that is algebraic over the subfield `P(s)`
belongs to `P(s)`. Let `Φ(x)` be a formula that is obtained by finitely many conjunctions and
disjunctions from formulas `∃ y, θ(x, y)`, where `θ` is a quantifier-free formula of the language of
fields. If `Φ(s)` is true in `k((t))`, then so is `Φ(t⁻¹)`. -/
theorem realize_of_realize
    (h : ∀ x : k, IsAlgebraic (RatFunc P) x → x ∈ Set.range (algebraMap (RatFunc P) k))
    {Φ : fieldLanguage.Formula (Fin 1)} (hΦ : IsOneQuantifierComb Φ)
    (hs : Φ.Realize fun _ => algebraMap (RatFunc P) k⸨X⸩ RatFunc.X) :
    Φ.Realize fun _ => (HahnSeries.single (-1) 1 : k⸨X⸩) := by
  induction hΦ with
  | ex hθ =>
    let := ((algebraMap (RatFunc P) k).comp (algebraMap P (RatFunc P))).toAlgebra
    have : Infinite (RatFunc P) :=
      Infinite.of_injective _ (IsFractionRing.injective P[X] (RatFunc P))
    obtain ⟨ι, hι⟩ := exists_ringHom_X_eq P k
    rw [realize_ex_iff] at hs ⊢
    rw [← hι]
    exact exists_realize_of_ringHom (mem_range_algebraMap_of_isAlgebraic h) ι hθ
      (fun _ => RatFunc.X) hs
  | inf _ _ ih₁ ih₂ =>
    rw [Language.Formula.realize_inf] at hs ⊢
    exact ⟨ih₁ hs.1, ih₂ hs.2⟩
  | sup _ _ ih₁ ih₂ =>
    rw [Language.Formula.realize_sup] at hs ⊢
    exact hs.imp ih₁ ih₂

/-- Suppose that every element of `k` that is algebraic over the subfield `P(s)` belongs to `P(s)`.
Then the valuation ring `k[[t]]` of `k((t))` is not defined by any formula that is obtained by
finitely many conjunctions and disjunctions from formulas `∃ y, θ(x, y)`, where `θ` is a
quantifier-free formula of the language of fields. -/
theorem not_forall_realize_iff
    (h : ∀ x : k, IsAlgebraic (RatFunc P) x → x ∈ Set.range (algebraMap (RatFunc P) k))
    {Φ : fieldLanguage.Formula (Fin 1)} (hΦ : IsOneQuantifierComb Φ) :
    ¬ ∀ x : k⸨X⸩, Φ.Realize (fun _ => x) ↔ x ∈ powerSeriesRing k := fun hall =>
  single_neg_one_notMem_powerSeriesRing (k := k) ((hall _).1 (realize_of_realize h hΦ
    ((hall _).2 (algebraMap_mem_powerSeriesRing (RatFunc.X : RatFunc P)))))

end Transfer

/-! ### The field `k` -/

section Field

/-- Let `k` be an extension of the field `F` such that every element of `k` that is algebraic over
`F` belongs to `F`. If a monic polynomial with integer coefficients has a zero in `k`, then it has a
zero in `F`. -/
theorem exists_aeval_eq_zero {F k : Type*} [Field F] [Field k] [Algebra F k]
    (h : ∀ x : k, IsAlgebraic F x → x ∈ Set.range (algebraMap F k)) {r : ℤ[X]} (hr : r.Monic)
    (hy : ∃ y : k, aeval y r = 0) : ∃ z : F, aeval z r = 0 := by
  obtain ⟨y, hy⟩ := hy
  have hint : IsIntegral ℤ y := ⟨r, hr, by rwa [← aeval_def]⟩
  obtain ⟨z, rfl⟩ := h y (hint.tower_top (A := F)).isAlgebraic
  exact ⟨z, by rwa [aeval_algebraMap_apply, map_eq_zero] at hy⟩

/-- Suppose that every element of `k` that is algebraic over the subfield `P(s)` belongs to `P(s)`.
If some monic polynomial with integer coefficients and positive degree has no zero in `P`, then `k`
does not contain the algebraic closure of its prime field. -/
theorem not_containsAlgClosurePrimeField {P k : Type*} [Field P] [Field k] [Algebra (RatFunc P) k]
    (h : ∀ x : k, IsAlgebraic (RatFunc P) x → x ∈ Set.range (algebraMap (RatFunc P) k))
    {r : ℤ[X]} (hr : r.Monic) (hd : 0 < r.natDegree) (hz : ∀ x : P, aeval x r ≠ 0) :
    ¬ ContainsAlgClosurePrimeField k := by
  intro hk
  have : IsAlgClosed (algebraicClosure (⊥ : Subfield k) k) := hk
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (r.map (algebraMap ℤ (algebraicClosure (⊥ : Subfield k) k)))
    (by rw [hr.degree_map]; exact (natDegree_pos_iff_degree_pos.1 hd).ne')
  have hy : aeval (algebraMap _ k y) r = 0 := by
    rw [aeval_algebraMap_apply, ← eval_map_algebraMap, hy.eq_zero, map_zero]
  obtain ⟨z, hz'⟩ := exists_aeval_eq_zero (F := P) (k := RatFunc P)
    (fun x hx => IsIntegrallyClosedIn.isIntegral_iff.1 hx.isIntegral) hr
    (exists_aeval_eq_zero h hr ⟨_, hy⟩)
  exact hz z hz'

/-- For `p = 0` and for every prime number `p` there is a countable field `P` of characteristic `p`
in which some monic polynomial with integer coefficients and positive degree has no zero. We take
the prime field. For `P = ℚ` we use the polynomial `X ^ 2 + 1`, and for `P = 𝔽_p` the polynomial
`X ^ p - X + 1`. -/
theorem exists_countable_field (p : ℕ) (hp : p = 0 ∨ p.Prime) :
    ∃ (P : Type) (_ : Field P), Countable P ∧ CharP P p ∧
      ∃ r : ℤ[X], r.Monic ∧ 0 < r.natDegree ∧ ∀ x : P, aeval x r ≠ 0 := by
  obtain rfl | hp := hp
  · refine ⟨ℚ, inferInstance, inferInstance, inferInstance, X ^ 2 + 1, ?_, ?_, fun x => ?_⟩
    · monicity!
    · rw [show (X ^ 2 + 1 : ℤ[X]).natDegree = 2 by compute_degree!]
      exact two_pos
    · simp only [map_add, map_pow, aeval_X, map_one]
      positivity
  · have := Fact.mk hp
    have hd : (-X + 1 : ℤ[X]).degree < p := by
      calc (-X + 1 : ℤ[X]).degree ≤ 1 := by compute_degree
        _ < p := by exact_mod_cast hp.one_lt
    refine ⟨ZMod p, inferInstance, inferInstance, inferInstance, X ^ p + (-X + 1),
      monic_X_pow_add hd, ?_, fun x => ?_⟩
    · rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
      exact hp.pos
    · simp [ZMod.pow_card]

/-- **The field of the counterexample.** Let `p` be `0` or a prime number. There are a field `P` and
an extension `k` of `P(s)` of characteristic `p` such that `k` is pseudo-algebraically closed and
does not contain the algebraic closure of its prime field, and every element of `k` that is
algebraic over `P(s)` belongs to `P(s)`. -/
theorem exists_field (p : ℕ) (hp : p = 0 ∨ p.Prime) :
    ∃ (P : Type) (_ : Field P) (k : Type) (_ : Field k) (_ : Algebra (RatFunc P) k),
      CharP k p ∧ IsPAC k ∧ ¬ ContainsAlgClosurePrimeField k ∧
        ∀ x : k, IsAlgebraic (RatFunc P) x → x ∈ Set.range (algebraMap (RatFunc P) k) := by
  obtain ⟨P, _, _, _, r, hr, hd, hz⟩ := exists_countable_field p hp
  have : Countable P[X] := Cardinal.mk_le_aleph0_iff.1
    (Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have : Countable (RatFunc P) := by
    refine Function.Injective.countable (f := fun x : RatFunc P => (x.num, x.denom))
      fun x y hxy => ?_
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxy
    dsimp only at h₁ h₂
    rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y, h₁, h₂]
  obtain ⟨k, _, _, hk, h⟩ := exists_isPAC (RatFunc P)
  exact ⟨P, _, k, _, _, charP_of_injective_ringHom
    ((algebraMap (RatFunc P) k).comp (algebraMap P (RatFunc P))).injective p, hk,
    not_containsAlgClosurePrimeField h hr hd hz, h⟩

end Field

end P0089
