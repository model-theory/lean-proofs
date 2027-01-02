module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Tarski's problem for the free group factors

Do the free group factors of different ranks at least two have the same continuous theory?
This is Problem 36 of S. Kunnawalkam Elayavalli, *50 open problems: ultraproduct II₁ factors*,
arXiv:2511.20377v3. The answer is yes. The first theorem compares any two finite ranks.
The second compares any finite rank at least two with countably infinite rank. These are
consequences of the isomorphisms in *An isomorphism of the free group factors*, Theorem 1.2
and Corollary 6.1. Neither theorem asserts that a specified inclusion is elementary.

The statements quantify over all sentences in the language of tracial von Neumann algebras.
The trace has two real coordinates. The metric comes from the trace, and the balls for
quantification are closed balls in the operator norm.

The two inductive types below and the evaluation of terms come from PaperLib, under the
Apache License 2.0. The source is PaperLib/Analysis/VonNeumannAlgebra/ContinuousLogic.lean
in google-deepmind/formal-papers at a83cc06f548c. The evaluation of formulas is adapted
to an operator algebra with its vector state. The double commutant description follows
lean/OAI/Analysis/FreeGroupFactor/Model.lean in openai/math at 25d68c071b48, Apache 2.0.
-/

@[expose] public section

open scoped NNReal

namespace VonNeumannAlgebra

/-- Terms in `n` variables in a complex unital star-algebra. -/
inductive TracialTerm (n : ℕ) : Type
  | var (i : Fin n) | zero | one | add (t₁ t₂ : TracialTerm n) | sub (t₁ t₂ : TracialTerm n)
  | mul (t₁ t₂ : TracialTerm n) | star (t : TracialTerm n) | smul (c : ℂ) (t : TracialTerm n)

namespace TracialTerm

/-- The tuple `v` gives the values of the variables. A star denotes the adjoint. -/
def eval {A : Type*} [Ring A] [Star A] [SMul ℂ A] {n : ℕ} (v : Fin n → A) : TracialTerm n → A
  | var i => v i | zero => 0 | one => 1 | add t₁ t₂ => eval v t₁ + eval v t₂
  | sub t₁ t₂ => eval v t₁ - eval v t₂ | mul t₁ t₂ => eval v t₁ * eval v t₂
  | star t => Star.star (eval v t) | smul c t => c • eval v t

end TracialTerm

/-- A formula in `n` free variables. The atomic predicates are the 2-metric and the two
coordinates of the trace. Every continuous real connective of finite arity is allowed.
Each quantifier binds the last variable. A sentence has `n = 0`. -/
inductive TracialFormula : ℕ → Type
  | dist₂ {n : ℕ} (t₁ t₂ : TracialTerm n) : TracialFormula n
  | reTrace {n : ℕ} (t : TracialTerm n) : TracialFormula n
  | imTrace {n : ℕ} (t : TracialTerm n) : TracialFormula n
  | connective {n k : ℕ} (u : (Fin k → ℝ) → ℝ) (hu : Continuous u)
      (φs : Fin k → TracialFormula n) : TracialFormula n
  | supBall {n : ℕ} (r : ℝ≥0) (φ : TracialFormula (n + 1)) : TracialFormula n
  | infBall {n : ℕ} (r : ℝ≥0) (φ : TracialFormula (n + 1)) : TracialFormula n

end VonNeumannAlgebra

noncomputable section

namespace P0105

open VonNeumannAlgebra

/-- Bounded complex linear operators on the Hilbert space ℓ²(G). -/
abbrev Operator (G : Type) :=
  lp (fun _ : G => ℂ) 2 →L[ℂ] lp (fun _ : G => ℂ) 2

/-- Left translations act on functions by precomposition with left multiplication by `g⁻¹`. -/
def translations (G : Type) [Group G] : Set (Operator G) :=
  {T | ∃ g : G, ∀ (ξ : lp (fun _ : G => ℂ) 2) (h : G), T ξ h = ξ (g⁻¹ * h)}

/-- The group von Neumann algebra is the double commutant of the left translations. -/
def groupAlgebra (G : Type) [Group G] : StarSubalgebra ℂ (Operator G) :=
  StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (translations G) : Set (Operator G))

/-- The canonical trace of a group operator is its matrix coefficient at the identity. -/
def vectorTrace {G : Type} [Group G] (T : Operator G) : ℂ := by
  classical
  let δ := lp.single (E := fun _ : G => ℂ) 2 (1 : G) 1
  exact inner ℂ δ (T δ)

/-- The interpretation in an operator algebra with trace `τ`. For the group trace below,
values on products of balls are bounded. In the quantifier clauses, `Fin.snoc v x` appends `x`
to the tuple `v`. We take the supremum or infimum over all such extensions with `‖x‖ ≤ r`. -/
def eval {A : Type} [Ring A] [Star A] [SMul ℂ A] [Norm A]
    (τ : A → ℂ) {n : ℕ} (φ : TracialFormula n) (v : Fin n → A) : ℝ :=
  match φ with
  | .dist₂ t s =>
      let d := t.eval v - s.eval v
      Real.sqrt (τ (star d * d)).re
  | .reTrace t => (τ (t.eval v)).re
  | .imTrace t => (τ (t.eval v)).im
  | .connective u _ ψ => u (fun j => eval τ (ψ j) v)
  | .supBall r ψ => sSup ((fun x : A => eval τ ψ (Fin.snoc v x)) '' {x : A | ‖x‖ ≤ r})
  | .infBall r ψ => sInf ((fun x : A => eval τ ψ (Fin.snoc v x)) '' {x : A | ‖x‖ ≤ r})

/-- The value of a sentence in the free group factor on a set of generators `ι`.
The tuple of parameters is empty. -/
def sentenceValue (ι : Type) (σ : TracialFormula 0) : ℝ :=
  eval (A := groupAlgebra (FreeGroup ι)) (fun x => vectorTrace x.val) σ Fin.elim0

/-- Free group factors of finite ranks at least two are elementarily equivalent.
Every sentence has the same value in both. -/
theorem free_group_factors_elementarily_equivalent (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (σ : TracialFormula 0) :
    sentenceValue (Fin m) σ = sentenceValue (Fin n) σ := by
  sorry

/-- The free group factor of countably infinite rank has this same continuous theory. -/
theorem free_group_factors_elementarily_equivalent_infinity (m : ℕ) (hm : 2 ≤ m)
    (σ : TracialFormula 0) :
    sentenceValue (Fin m) σ = sentenceValue ℕ σ := by
  sorry

end P0105
