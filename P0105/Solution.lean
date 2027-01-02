module

public import Formalized.P0105

/-!
# Tarski's problem for the free group factors

PaperLib supplies the two inductive types and term evaluation in `P0105.Challenge`.
Below, `eval_eq` checks the evaluation of all formulas against that of PaperLib.
`sentenceValue_eq` identifies the concrete algebra and trace. The finite and infinite
rank theorems of `Formalized.P0105` then give equality of sentence values.
-/

@[expose] public section

open scoped NNReal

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

open scoped CStarAlgebra ComplexOrder

theorem eval_eq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) {n : ℕ} (φ : TracialFormula n)
    (v : Fin n → M) :
    eval (fun x => τ x) φ v = φ.eval M τ v := by
  induction φ with
  | dist₂ t s => rfl
  | reTrace t => rfl
  | imTrace t => rfl
  | connective u hu ψ ih =>
    rw [eval, TracialFormula.eval_connective]
    exact congrArg u (funext fun j => ih j v)
  | supBall r ψ ih =>
    rw [eval, TracialFormula.eval_supBall]
    simp only [ih]
  | infBall r ψ ih =>
    rw [eval, TracialFormula.eval_infBall]
    simp only [ih]

theorem groupAlgebra_eq (G : Type) [Group G] :
    groupAlgebra G = (groupVonNeumannAlgebra G).toStarSubalgebra := by
  ext T
  exact same_operators G T

theorem vectorTrace_eq (G : Type) [Group G] (x : groupVonNeumannAlgebra G) :
    vectorTrace x.val = groupTrace G x := by
  classical
  rw [groupTrace_apply_single]
  rfl

theorem sentenceValue_eq (ι : Type) (σ : TracialFormula 0) :
    sentenceValue ι σ =
      TracialSentence.eval σ (groupVonNeumannAlgebra (FreeGroup ι)) (groupTrace _) := by
  classical
  unfold sentenceValue
  rw [groupAlgebra_eq]
  change eval (A := groupVonNeumannAlgebra (FreeGroup ι))
    (fun x => vectorTrace x.val) σ Fin.elim0 = _
  rw [funext (vectorTrace_eq (FreeGroup ι))]
  exact eval_eq _ _ _ _

/-- Free group factors of finite ranks at least two are elementarily equivalent.
Every sentence has the same value in both. -/
theorem free_group_factors_elementarily_equivalent (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (σ : TracialFormula 0) :
    sentenceValue (Fin m) σ = sentenceValue (Fin n) σ := by
  rw [sentenceValue_eq, sentenceValue_eq]
  exact answer m n hm hn σ

/-- The free group factor of countably infinite rank has this same continuous theory. -/
theorem free_group_factors_elementarily_equivalent_infinity (m : ℕ) (hm : 2 ≤ m)
    (σ : TracialFormula 0) :
    sentenceValue (Fin m) σ = sentenceValue ℕ σ := by
  rw [sentenceValue_eq, sentenceValue_eq]
  exact answer_infinity m hm σ

end P0105
