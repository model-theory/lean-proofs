module

public import Formalized.Common.PeanoInduction
public import Formalized.P0028.SkolemLanguage

/-!
# P0028: loftiness

This file proves the last step of Proposition 8.1 of the paper. Let `M` be a model of Peano
arithmetic, and let `e` be an element of `M`. Suppose that for every `a` there is a sequence `s`
such that all elements that are definable from `a` occur in `s` at places `i < e`. Then `M` is
`e`-lofty (`P0028.isLofty_of_forall_exists`).

The proof has two parts.

* The values of a definable function on `[0,e)` belong to a definable set that has exactly `e`
  elements in the sense of `M` (`P0028.exists_hasCard`). Nothing has to be counted for this: if the
  value at a place `i` has already occurred at a smaller place, then it is replaced by the new
  element `b + i`, where `b` is larger than all values.
* Finitely many parameters are coded by one element `a`. If a finite set of formulas with these
  parameters is satisfied by an element of `M`, then the least such element is the value of a Skolem
  function at `a` (`P0028.exists_term_realize_eval`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0028

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ### Sets with exactly `e` elements -/

/-- A definable function is bounded on every interval `[0,e)`. -/
theorem exists_forall_lt_of_definable {f : M → M} (hf : ℒₒᵣ-function₁ f) (e : M) :
    ∃ b, ∀ i < e, f i < b := by
  have hP : ℒₒᵣ-predicate fun e : M ↦ ∃ b, ∀ i < e, f i < b := by definability
  refine definable_induction hP ⟨0, by simp⟩
    (fun x ⟨b, hb⟩ ↦ ⟨b + f x + 1, fun i hi ↦ ?_⟩) e
  rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi | rfl
  · exact (hb i hi).trans_le (by simp [add_assoc])
  · exact lt_succ_iff_le.mpr (by simp)

/-- The values of a definable function on `[0,e)` belong to a definable set that has exactly `e`
elements in the sense of `M`. -/
theorem exists_hasCard {g : M → M} (hg : ℒₒᵣ-function₁ g) (e : M) :
    ∃ R : Set M, HasCard R e ∧ ∀ i < e, g i ∈ R := by
  classical
  obtain ⟨b, hb⟩ := exists_forall_lt_of_definable hg e
  obtain ⟨f, hf₁, hf₂⟩ : ∃ f : M → M, (∀ i, (∀ j < i, g j ≠ g i) → f i = g i) ∧
      ∀ i, (¬ ∀ j < i, g j ≠ g i) → f i = b + i :=
    ⟨fun i ↦ if ∀ j < i, g j ≠ g i then g i else b + i, fun _ h ↦ ite_eq_left h,
      fun _ h ↦ ite_eq_right h⟩
  have hf : ℒₒᵣ-function₁ f := by
    have h : (ℒₒᵣ).Definable fun v : Fin 2 → M ↦ ((∀ j < v 1, g j ≠ g (v 1)) ∧ v 0 = g (v 1)) ∨
        (¬ (∀ j < v 1, g j ≠ g (v 1)) ∧ v 0 = b + v 1) := by definability
    refine h.of_iff fun v ↦ ?_
    change v 0 = f (v 1) ↔ _
    by_cases hv : ∀ j < v 1, g j ≠ g (v 1)
    · rw [hf₁ _ hv]; tauto
    · rw [hf₂ _ hv]; tauto
  have hinj : Set.InjOn f {i | i < e} := by
    intro i hi j hj hij
    by_cases h₁ : ∀ k < i, g k ≠ g i <;> by_cases h₂ : ∀ k < j, g k ≠ g j
    · rw [hf₁ i h₁, hf₁ j h₂] at hij
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij (h₂ i h)
      · exact h
      · exact absurd hij.symm (h₁ j h)
    · rw [hf₁ i h₁, hf₂ j h₂] at hij
      exact absurd (hij ▸ hb i hi) (by simp)
    · rw [hf₂ i h₁, hf₁ j h₂] at hij
      exact absurd (hij ▸ hb j hj) (by simp)
    · rw [hf₂ i h₁, hf₂ j h₂] at hij
      exact add_left_cancel hij
  have key : ∀ x, ∀ i < x, i < e → ∃ j < e, f j = g i := by
    have hP : ℒₒᵣ-predicate fun x ↦ ∀ i < x, i < e → ∃ j < e, f j = g i := by definability
    refine definable_induction hP (by simp) fun x hx i hi hie ↦ ?_
    rcases (lt_succ_iff_le.mp hi).lt_or_eq with hi | rfl
    · exact hx i hi hie
    · by_cases h : ∀ j < i, g j ≠ g i
      · exact ⟨i, hie, hf₁ i h⟩
      · push Not at h
        obtain ⟨j, hj, hji⟩ := h
        exact hji ▸ hx j hj (hj.trans hie)
  exact ⟨f '' {i | i < e}, ⟨f, hf, hinj.bijOn_image⟩, fun i hi ↦ key (i + 1) i (by simp) hi⟩

/-! ### Values of Skolem functions -/

/-- The Skolem functions are definable. -/
theorem definable_skolem {n : ℕ} (φ : ArithmeticSemisentence (n + 1)) :
    (ℒₒᵣ).DefinableFunction (skolem φ : (Fin n → M) → M) := by
  refine ⟨Rewriting.emb (skolemGraph φ), fun v ↦ ?_⟩
  have h := eval_skolemGraph φ (v ·.succ) (v 0)
  rw [show (v 0 :> (v ·.succ)) = v from Matrix.eq_vecCons v] at h
  simpa using h

/-- For every finite tuple there is an element `a` such that all entries of the tuple are values of
terms at `a`. -/
theorem exists_forall_exists_term_realize {m : ℕ} (b : Fin m → M) :
    let _ := skolemStructure M
    ∃ a : M, ∀ i, ∃ t : skolemLang.Term Unit, t.realize (fun _ ↦ a) = b i := by
  intro _
  induction m with
  | zero => exact ⟨0, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih fun i ↦ b i.succ
    refine ⟨⟪b 0, a⟫, Fin.cases ?_ fun i ↦ ?_⟩
    · refine ⟨.func (pi₁Def.val : skolemLang.Functions 1) fun _ ↦ .var (), ?_⟩
      exact skolem_eq_of_forall_iff fun y ↦ by simp
    · obtain ⟨t, ht⟩ := ha i
      refine ⟨t.subst fun _ ↦ .func (pi₂Def.val : skolemLang.Functions 1) fun _ ↦ .var (), ?_⟩
      rw [_root_.FirstOrder.Language.Term.realize_subst, ← ht]
      congr 1
      funext _
      exact skolem_eq_of_forall_iff fun y ↦ by simp

/-- Let `a` be an element such that the parameters `b` are values of terms at `a`. Every finite set
of formulas with the parameters `b` that is satisfied by an element of `M` is satisfied by the value
of a term at `a`. -/
theorem exists_term_realize_eval {m : ℕ} {b : Fin m → M} {a : M}
    (ha : let _ := skolemStructure M
      ∀ i, ∃ t : skolemLang.Term Unit, t.realize (fun _ ↦ a) = b i)
    (s : Finset (Semiformula ℒₒᵣ (Fin m) 1)) (hs : ∃ x : M, ∀ φ ∈ s, φ.Eval ![x] b) :
    let _ := skolemStructure M
    ∃ f : skolemLang.Term Unit, ∀ φ ∈ s, φ.Eval ![f.realize fun _ ↦ a] b := by
  intro _
  choose t ht using ha
  let χ : ArithmeticSemisentence (m + 1) :=
    ⩕ φ ∈ s, Rew.bind (ξ₂ := Empty) ![#0] (fun j ↦ #j.succ) ▹ φ
  have hχ (y : M) : M ⊧/(y :> b) χ ↔ ∀ φ ∈ s, φ.Eval ![y] b := by
    simp [χ, Semiformula.eval_rew, Function.comp_def, Matrix.constant_eq_singleton]
  refine ⟨.func (χ : skolemLang.Functions m) t, ?_⟩
  have h : (_root_.FirstOrder.Language.Term.func (χ : skolemLang.Functions m) t).realize
      (fun _ ↦ a) = skolem χ b := congrArg (skolem χ) (funext ht)
  rw [h, ← hχ]
  exact (isLeastWitness_skolem χ b (by simpa [hχ] using hs)).1

/-! ### Loftiness -/

/-- **The last step of Proposition 8.1 of the paper.** Let `app` be a binary function symbol, and
let `e` be an element of `M`. Suppose that for every `a` there is an `s` such that the set
`{app s i : i < e}` contains the values of all terms at `a`. Then `M` is `e`-lofty. -/
theorem isLofty_of_forall_exists (app : skolemLang.Functions 2) {e : M}
    (h : let _ := skolemStructure M
      ∀ a : M, ∃ s : M, ∀ f : skolemLang.Term Unit, ∃ i < e, ap app s i = f.realize fun _ ↦ a) :
    IsLofty e := by
  let _ := skolemStructure M
  intro m p b _ hp
  obtain ⟨a, ha⟩ := exists_forall_exists_term_realize b
  obtain ⟨s, hs⟩ := h a
  have hg : ℒₒᵣ-function₁ fun i ↦ ap app s i :=
    ((definable_skolem app).substitution (f := ![fun _ ↦ s, fun v ↦ v 0])
      (Fin.forall_fin_two.mpr ⟨.const s, .projection (0 : Fin 1)⟩)).of_iff fun v ↦
        iff_of_eq <| congrArg (fun y ↦ v 0 = skolem app y) <|
          funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  obtain ⟨R, hR, hgR⟩ := exists_hasCard hg e
  refine ⟨R, hR, fun q hq ↦ ?_⟩
  obtain ⟨x, hx⟩ := hp q hq
  obtain ⟨f, hf⟩ := exists_term_realize_eval ha q
    ⟨x 0, fun φ hφ ↦ by simpa [← Matrix.fun_eq_vec_one] using hx φ hφ⟩
  obtain ⟨i, hi, hif⟩ := hs f
  exact ⟨_, hgR i hi, by simpa only [hif] using hf⟩

end P0028
