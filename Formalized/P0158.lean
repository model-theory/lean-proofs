module

public import Formalized.Common.DpMinimalNIP
public import Formalized.Common.IndependenceProperty
public import Formalized.P0158.Defs
public import Formalized.P0158.Finite
public import Formalized.P0158.Final

/-!
# P0158: partial types of dp-rank one have VC-density at most one

Let `p(x)` be a partial type in a complete theory `T`, where `x` is a finite tuple of variables. For
a formula `φ(x; y)` and a finite set `B` of tuples we count the types over `B` in the formula `φ`
that are consistent with `p`. The *VC-density* of `φ` with respect to `p` is the infimum of all real
numbers `r ≥ 0` for which there is a constant `C` such that this number is at most `C * |B| ^ r` for
all finite nonempty sets `B`.

I. Kaplan, A. Onshuus and A. Usvyatsov (*Additivity of the dp-rank*, Trans. Amer. Math. Soc. 365
(2013), 5783–5804, arXiv:1109.1601, Question 5.6) asked whether every dp-minimal theory has
VC-density one, that is, whether the VC-density of every formula `φ(x; y)`, where `x` is a single
variable, is at most one. The answer is yes. More generally, in a theory without the independence
property every formula has VC-density at most one with respect to every partial type of dp-rank at
most one, where `x` can be a tuple of any finite length.

The constant `C` depends on the exponent. For the exponent `1` itself the bound is false, see
`Formalized.P0050`.

## The notions in Lean

Languages, theories, models and formulas are those of Mathlib. The tuple `x` has the variables
`Fin n`, the tuple `y` has the variables `Fin m`, and a partial type is a set of formulas without
parameters. Parameters can be added to the language as new constants.

* `T.vcDensityOn p φ`: the VC-density of `φ` with respect to `p`, an element of `[0, ∞]`
  (`Formalized.P0158.Defs`). For the partial type `x = x`, which is given by the empty set, this is
  the VC-density `T.vcDensity φ` of `Formalized.Common.VCDensity`. A type over `B` in the formula
  `φ` is given by the set of all `b` in `B` for which `φ(x; b)` belongs to it.
* `T.HasVCExponentOn p φ r`: there is a constant `C` for the exponent `r`.
* `T.DpRankLE p 1`: the partial type `p` has dp-rank at most one: there are no formulas `φ₀(x; y₀)`
  and `φ₁(x; y₁)` and tuples `b₀ⱼ` and `b₁ⱼ` in a model of `T`, for `j < ω`, such that for all `k`
  and `l` some realization of `p` satisfies `φ₀(x; b₀ⱼ)` exactly for `j = k` and `φ₁(x; b₁ⱼ)`
  exactly for `j = l` (`Formalized.Common.DpRank`). In a monster model this agrees with the usual
  definition by indiscernible sequences (`Formalized.P0050.Source`).
* `T.IsDpMinimal`: the partial type `x = x` in a single variable has dp-rank at most one.
* `T.IsNIP`: no formula has the independence property in `T`.
* `T.vc 1`: the supremum of the VC-densities of all formulas `φ(x; y)` in which `x` is a single
  variable.

## Main results

* `P0158.exists_finset_hasVCExponentOn`: for every `r > 1` already a finite part of `p` is enough
  for the exponent `r`.
* `P0158.vcDensityOn_le_one`: the VC-density with respect to `p` is at most one.
* `P0158.vcDensity_le_one` and `P0158.vc_one_eq`: the answer to Question 5.6.
* `P0158.exists_ncard_range_typeOver_le`: the same for finitely many formulas at once. Kaplan,
  Onshuus and Usvyatsov define the VC-density for finite sets of formulas.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v

namespace P0158

variable {L : Language.{u, v}} {T : L.Theory} {n m : ℕ} {p : Set (L.Formula (Fin n))}

/-- **Theorem.** Let `T` be a complete theory without the independence property, let `p(x)` be a
partial type of dp-rank at most one, and let `φ(x; y)` be a formula. For every real number `r > 1`
there are a finite part `p₀` of `p` and a constant `C` such that for all finite nonempty sets `B`
there are at most `C * |B| ^ r` types over `B` in the formula `φ` that are consistent with `p₀`. -/
theorem exists_finset_hasVCExponentOn (hT : T.IsComplete) (hNIP : T.IsNIP) (hp : T.DpRankLE p 1)
    (φ : L.Formula (Fin n ⊕ Fin m)) {r : ℝ} (hr : 1 < r) :
    ∃ p₀ : Finset (L.Formula (Fin n)), (p₀ : Set (L.Formula (Fin n))) ⊆ p ∧
      T.HasVCExponentOn (p₀ : Set (L.Formula (Fin n))) φ r :=
  exists_finset_hasVCExponentOn_of_isNIP hT hNIP hp φ hr

/-- **Theorem.** In a complete theory without the independence property every formula `φ(x; y)` has
VC-density at most one with respect to every partial type `p(x)` of dp-rank at most one. -/
theorem vcDensityOn_le_one (hT : T.IsComplete) (hNIP : T.IsNIP) (hp : T.DpRankLE p 1)
    (φ : L.Formula (Fin n ⊕ Fin m)) : T.vcDensityOn p φ ≤ 1 := by
  refine mod_cast Theory.vcDensityOn_le (d := 1) fun ε hε => ?_
  obtain ⟨p₀, hp₀, h⟩ := exists_finset_hasVCExponentOn hT hNIP hp φ
    (r := ((1 : NNReal) : ℝ) + ε) (by simpa using hε)
  exact h.mono hp₀

/-- A complete dp-minimal theory does not have the independence property. -/
theorem isNIP_of_isDpMinimal (hT : T.IsComplete) (h : T.IsDpMinimal) : T.IsNIP :=
  h.isNIP hT

/-- **Theorem.** In a complete dp-minimal theory every formula `φ(x; y)`, where `x` is a single
variable, has VC-density at most one. This answers Question 5.6 of Kaplan, Onshuus and
Usvyatsov. -/
theorem vcDensity_le_one (hT : T.IsComplete) (h : T.IsDpMinimal) (φ : L.Formula (Fin 1 ⊕ Fin m)) :
    T.vcDensity φ ≤ 1 := by
  rw [← Theory.vcDensityOn_empty]
  exact vcDensityOn_le_one hT (isNIP_of_isDpMinimal hT h) (Theory.isDpMinimal_iff_dpRankLE.1 h) φ

/-- **The answer to Question 5.6**: a complete dp-minimal theory with an infinite model has
VC-density exactly one. -/
theorem vc_one_eq (hT : T.IsComplete) (h : T.IsDpMinimal) (M : Type (max u v)) [L.Structure M]
    [M ⊨ T] [Infinite M] : T.vc 1 = 1 :=
  le_antisymm (iSup₂_le fun _ φ => vcDensity_le_one hT h φ)
    (by simpa using Theory.natCast_le_vc (T := T) M 1)

/-- The answer to Question 5.6 for finitely many formulas at once, as in the definition of Kaplan,
Onshuus and Usvyatsov: let `T` be a complete dp-minimal theory, and let `φᵢ(x; y)` be finitely many
formulas, where `x` is a single variable. For every `ε > 0` there is a constant `C` such that over
every finite nonempty set `B` there are at most `C * |B| ^ (1 + ε)` types in these formulas. -/
theorem exists_ncard_range_typeOver_le (hT : T.IsComplete) (h : T.IsDpMinimal) {ι : Type}
    [Finite ι] (φ : ι → L.Formula (Fin 1 ⊕ Fin m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T]
      (B : Finset (Fin m → M)), B.Nonempty →
        ((Set.range fun (a : Fin 1 → M) (i : ι) => (φ i).typeOver (B : Set (Fin m → M)) a).ncard :
          ℝ) ≤ C * (B.card : ℝ) ^ (1 + ε) := by
  refine exists_ncard_range_le_of_hasVCExponent φ (by linarith) fun k ψ => ?_
  have h1 := Theory.vcDensity_le_iff.1 (vcDensity_le_one hT h (combine ψ)) ε hε
  simpa using h1

end P0158
