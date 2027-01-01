module

public import Formalized.P0066.Defs
public import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# P0066: families of weight `k`

We fix an o-minimal structure `D` on the real field. A family of functions `h a` on `ℝ ^ d`, where
`a` ranges over the sequences of coefficients, has *weight `k`* if, for every `m`, the gradient of
`h a w` with respect to the first `m` coefficients lies in `W k m` for almost all points; the
remaining coefficients are fixed. A family of closed sets `X a` has weight `k` if the functions
`dst (X a)` form a family of weight `k`. The sets that a formula without parameters defines in the
structures `str a` will be exhausted by such families of closed sets.
-/

@[expose] public section

namespace P0066

open Set MeasureTheory Real.OMinimalStructure

variable (D : Real.OMinimalStructure) {d : ℕ}

/-- The sets `S a` are *uniformly definable*: `{(p, w) | w ∈ S (p, b)}` is definable for every
bounded sequence `b`, where `(p, b)` is the sequence that begins with `p` and continues with `b`. -/
def UDef (S : Seq → Set (Fin d → ℝ)) : Prop :=
  ∀ (m : ℕ) (b : Seq), Bdd b →
    D.IsDefinable {z : Fin (m + d) → ℝ | splitRight z ∈ S (mix (splitLeft z) b)}

/-- The functions `h a` are *uniformly definable*. -/
def UDefFun (h : Seq → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (m : ℕ) (b : Seq), Bdd b →
    D.IsDefinableFun univ (fun z : Fin (m + d) → ℝ ↦ h (mix (splitLeft z) b) (splitRight z))

/-- The gradient of `(p, w) ↦ h (p, b) w` with respect to the first `m` coefficients `p`. -/
noncomputable def pgrad (m : ℕ) (h : Seq → (Fin d → ℝ) → ℝ) (b : Seq) (z : Fin (m + d) → ℝ) :
    Fin m → ℝ :=
  fun i ↦ partialDeriv (Fin.castAdd d i)
    (fun z : Fin (m + d) → ℝ ↦ h (mix (splitLeft z) b) (splitRight z)) z

/-- A family of functions *of weight `k`*: continuous, measurable and uniformly definable in the
coefficients, and almost all gradients in the coefficients are in `W k m`. -/
structure Wt (k : ℕ) (h : Seq → (Fin d → ℝ) → ℝ) : Prop where
  cont : ∀ a, Bdd a → Continuous (h a)
  meas : ∀ w, Measurable fun ω : ℕ → unitInterval ↦ h (fun j ↦ (ω j : ℝ)) w
  udef : UDefFun D h
  wt : ∀ (m : ℕ) (b : Seq), Bdd b → ∀ᵐ z, pgrad m h b z ∈ W k m

/-- A family of closed sets whose distance functions have weight `k`. -/
structure CFam (k : ℕ) (X : Seq → Set (Fin d → ℝ)) : Prop where
  closed : ∀ a, Bdd a → IsClosed (X a)
  wt : Wt D k fun a ↦ dst (X a)

/-- The sets `E a` are exhausted by the closed sets `X t a` of weight `k`, for `t → 0`. -/
structure Exh (k : ℕ) (E : Seq → Set (Fin d → ℝ)) (X : ℝ → Seq → Set (Fin d → ℝ)) : Prop where
  cfam : ∀ t > 0, CFam D k (X t)
  mono : ∀ a, Bdd a → ∀ s t, 0 < s → s ≤ t → X t a ⊆ X s a
  union : ∀ a, Bdd a → ⋃ t ∈ Ioi (0 : ℝ), X t a = E a
  joint : UDef D fun a ↦
    {y : Fin (d + 1) → ℝ | 0 < y (Fin.last d) ∧ Fin.init y ∈ X (y (Fin.last d)) a}

end P0066
