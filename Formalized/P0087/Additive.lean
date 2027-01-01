module

public import Formalized.Common.RingHomTerm
public import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Algebra.Polynomial.AdditivePolynomial

/-!
# Additive polynomials and the additive fragment

This file defines additive polynomials (`P0087.IsAdditive`), the formulas `∃ w, P(x, w) = y`
(`P0087.genFormula`) and the additive fragment `F₊` that they generate
(`P0087.AdditiveFragment`), together with a larger set of formulas, which is also closed under
negation and under substitution of terms (`P0087.AdditiveFragmentTerms`). The lemma
`P0087.AdditiveFragment.exists_realize_iff` confirms that `F₊` contains the formulas
`∃ w, P(x, w) = y` for all polynomials `P ∈ 𝔽_p[x, w]` that are additive in `w`.

It proves the first half of the answer to P0087: a formula of `F₊` that is satisfiable in a field of
characteristic `p` is true there at the zero tuple (`P0087.AdditiveFragment.realize_zero`). Hence
the formula `x ≠ 0` is not equivalent to a formula of `F₊`
(`P0087.not_equiv_of_additiveFragment`). But it is equivalent to a formula of the larger set
(`P0087.exists_additiveFragmentTerms_ne_zero`).
-/

@[expose] public section

open Polynomial FirstOrder FirstOrder.Language FirstOrder.Ring

namespace P0087

/-! ### Additive polynomials -/

section Polynomials

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A polynomial `P(w)` over a commutative ring `R` is *additive* if `P(w + w') = P(w) + P(w')`,
where `w'` is a new variable. This is an identity in the polynomial ring `R[w'][w]`; in the formula
below, `X` is the variable `w` and `C X` is the variable `w'`. For `R = 𝔽_p[x]` it says that the
polynomial `P ∈ 𝔽_p[x, w]` is additive in `w`. -/
def IsAdditive (P : R[X]) : Prop :=
  aeval (X + C X : R[X][X]) P = aeval (X : R[X][X]) P + aeval (C X : R[X][X]) P

/-- An additive polynomial defines an additive map, for all values of its coefficients. -/
theorem IsAdditive.eval₂_add {P : R[X]} (hP : IsAdditive P) (f : R →+* S) (x y : S) :
    P.eval₂ f (x + y) = P.eval₂ f x + P.eval₂ f y := by
  let e : R[X][X] →+* S := eval₂RingHom (eval₂RingHom f y) x
  have he : e.comp (algebraMap R R[X][X]) = f := RingHom.ext fun r => by
    change eval₂ (eval₂RingHom f y) x (C (C r)) = f r
    simp
  have h := congrArg e hP
  simp only [map_add, aeval_def, hom_eval₂, he] at h
  simpa [e] using h

/-- An additive polynomial stays additive if a ring homomorphism is applied to its coefficients. -/
theorem IsAdditive.map {P : R[X]} (hP : IsAdditive P) (f : R →+* S) : IsAdditive (P.map f) := by
  simp only [IsAdditive, aeval_def, eval₂_map]
  exact hP.eval₂_add _ _ _

/-- In prime characteristic `p`, the additive polynomials are the linear combinations of the powers
`w ^ (p ^ i)`. -/
theorem isAdditive_iff_mem_span (p : ℕ) [Fact p.Prime] [CharP R p] {P : R[X]} :
    IsAdditive P ↔ P ∈ Submodule.span R (Set.range fun i : ℕ => (X : R[X]) ^ p ^ i) := by
  have h : aeval (C X : R[X][X]) P = C P := by
    simpa using aeval_algHom_apply (CAlgHom (R := R) (A := R[X])) X P
  rw [← aeval_C_X_add_Y_eq_iff_mem_span p (CharP.cast_eq_zero R p), IsAdditive, h,
    aeval_X_left_eq_map, add_comm (C X), add_comm (C P), Polynomial.algebraMap_eq]

end Polynomials

/-! ### Terms of the language of rings as polynomials -/

section Terms

/-- The polynomial `P ∈ 𝔽_p[x][w]` that is given by a term of the language of rings with the
variables `x` (indexed by `α`) and `w`: the value of the term in the ring `𝔽_p[x][w]` at the
variables. In other words, the term is a lift of `P` to integer coefficients, written as a term. -/
noncomputable def toPoly (p : ℕ) {α : Type*} (t : Language.ring.Term (α ⊕ Fin 1)) :
    (MvPolynomial α (ZMod p))[X] :=
  letI := compatibleRingOfRing (MvPolynomial α (ZMod p))[X]
  t.realize (Sum.elim (fun i => C (MvPolynomial.X i)) fun _ => X)

/-- Every polynomial over `𝔽_p` is given by a term. -/
theorem exists_toPoly_eq (p : ℕ) {α : Type*} (P : (MvPolynomial α (ZMod p))[X]) :
    ∃ t : Language.ring.Term (α ⊕ Fin 1), toPoly p t = P := by
  let := compatibleRingOfRing (MvPolynomial α (ZMod p))[X]
  let v : α ⊕ Fin 1 → (MvPolynomial α (ZMod p))[X] :=
    Sum.elim (fun i => C (MvPolynomial.X i)) fun _ => X
  suffices P ∈ (FreeCommRing.lift v).range by
    obtain ⟨q, rfl⟩ := this
    exact ⟨termOfFreeCommRing q, realize_termOfFreeCommRing q v⟩
  have hv : ∀ i, v i ∈ (FreeCommRing.lift v).range := fun i =>
    ⟨FreeCommRing.of i, FreeCommRing.lift_of _ _⟩
  induction P using Polynomial.induction_on with
  | C c =>
    induction c using MvPolynomial.induction_on with
    | C n =>
      obtain ⟨m, rfl⟩ := ZMod.intCast_surjective n
      simp
    | add _ _ h1 h2 => rw [C_add]; exact add_mem h1 h2
    | mul_X _ i h => rw [C_mul]; exact mul_mem h (hv (Sum.inl i))
  | add _ _ h1 h2 => exact add_mem h1 h2
  | monomial n c h => rw [pow_succ, ← mul_assoc]; exact mul_mem h (hv (Sum.inr 0))

/-- The value of a term in a ring of characteristic `p` is the value of its polynomial. -/
theorem realize_eq_eval₂ (p : ℕ) {K : Type*} [CommRing K] [CharP K p] [CompatibleRing K]
    {α : Type*} (t : Language.ring.Term (α ⊕ Fin 1)) (v : α → K) (w : K) :
    t.realize (Sum.elim v fun _ => w)
      = (toPoly p t).eval₂ (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) K) v) w := by
  let := compatibleRingOfRing (MvPolynomial α (ZMod p))[X]
  have h := map_realize_term
    (eval₂RingHom (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) K) v) w) t
    (Sum.elim (fun i => C (MvPolynomial.X i)) fun _ => X)
  rw [← coe_eval₂RingHom]
  refine Eq.trans ?_ h.symm
  congr 1
  ext (i | i) <;> simp

end Terms

/-! ### The additive fragment -/

section Fragments

/-- The formula `∃ w, t(x, w) = y`, where `t` is a term in the variables `x` and `w`, and `y` is one
of the variables. -/
def genFormula {α : Type*} (t : Language.ring.Term (α ⊕ Fin 1)) (y : α) :
    Language.ring.Formula α :=
  BoundedFormula.ex (Term.bdEqual t (Term.var (Sum.inl y)))

theorem realize_genFormula {α K : Type*} [Language.ring.Structure K]
    (t : Language.ring.Term (α ⊕ Fin 1)) (y : α) (v : α → K) :
    (genFormula t y).Realize v ↔ ∃ w : K, t.realize (Sum.elim v fun _ => w) = v y := by
  have h : ∀ w : K, (Fin.snoc (default : Fin 0 → K) w : Fin 1 → K) = fun _ => w := fun w => by
    ext i
    simp [Fin.snoc]
  simp [genFormula, Formula.Realize, h]

/-- The *additive fragment* `F₊` (Anscombe and Boissonneau, Definition 5.5): the smallest set of
formulas of the language of rings that contains the formulas `∃ w, P(x, w) = y` in which the
polynomial `P ∈ 𝔽_p[x, w]` is additive in `w`, contains `⊤` and `⊥`, and is closed under finite
conjunctions, finite disjunctions and substitution of variables for variables. In
`Formula.relabel f φ`, the variable `f i` is substituted for the free variable `i` of `φ`; the
function `f` is arbitrary, so that different variables may be identified. -/
inductive AdditiveFragment (p : ℕ) : {α : Type} → Language.ring.Formula α → Prop
  | gen {α : Type} (t : Language.ring.Term (α ⊕ Fin 1)) (y : α) (ht : IsAdditive (toPoly p t)) :
      AdditiveFragment p (genFormula t y)
  | top {α : Type} : AdditiveFragment p (⊤ : Language.ring.Formula α)
  | bot {α : Type} : AdditiveFragment p (⊥ : Language.ring.Formula α)
  | inf {α : Type} {φ ψ : Language.ring.Formula α} :
      AdditiveFragment p φ → AdditiveFragment p ψ → AdditiveFragment p (φ ⊓ ψ)
  | sup {α : Type} {φ ψ : Language.ring.Formula α} :
      AdditiveFragment p φ → AdditiveFragment p ψ → AdditiveFragment p (φ ⊔ ψ)
  | relabel {α β : Type} (f : α → β) {φ : Language.ring.Formula α} :
      AdditiveFragment p φ → AdditiveFragment p (Formula.relabel f φ)

/-- For every polynomial `P ∈ 𝔽_p[x, w]` that is additive in `w` and every variable `y`, the
additive fragment contains a formula that means `∃ w, P(x, w) = y` in all commutative rings of
characteristic `p`. -/
theorem AdditiveFragment.exists_realize_iff {p : ℕ} {α : Type} {P : (MvPolynomial α (ZMod p))[X]}
    (hP : IsAdditive P) (y : α) :
    ∃ φ : Language.ring.Formula α, AdditiveFragment p φ ∧
      ∀ (K : Type*) [CommRing K] [CharP K p] [CompatibleRing K] (v : α → K), φ.Realize v ↔
        ∃ w : K, P.eval₂ (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) K) v) w = v y := by
  obtain ⟨t, rfl⟩ := exists_toPoly_eq p P
  exact ⟨genFormula t y, .gen t y hP, fun K _ _ _ v => by
    simp only [realize_genFormula, realize_eq_eval₂ p]⟩

/-- The larger set of formulas for the second version of the question: it is generated by the same
formulas `∃ w, P(x, w) = y` as the additive fragment, but it is also closed under negation and under
substitution of arbitrary terms of the language of rings for variables. -/
inductive AdditiveFragmentTerms (p : ℕ) : {α : Type} → Language.ring.Formula α → Prop
  | gen {α : Type} (t : Language.ring.Term (α ⊕ Fin 1)) (y : α) (ht : IsAdditive (toPoly p t)) :
      AdditiveFragmentTerms p (genFormula t y)
  | top {α : Type} : AdditiveFragmentTerms p (⊤ : Language.ring.Formula α)
  | bot {α : Type} : AdditiveFragmentTerms p (⊥ : Language.ring.Formula α)
  | inf {α : Type} {φ ψ : Language.ring.Formula α} :
      AdditiveFragmentTerms p φ → AdditiveFragmentTerms p ψ → AdditiveFragmentTerms p (φ ⊓ ψ)
  | sup {α : Type} {φ ψ : Language.ring.Formula α} :
      AdditiveFragmentTerms p φ → AdditiveFragmentTerms p ψ → AdditiveFragmentTerms p (φ ⊔ ψ)
  | not {α : Type} {φ : Language.ring.Formula α} :
      AdditiveFragmentTerms p φ → AdditiveFragmentTerms p φ.not
  | relabel {α β : Type} (f : α → β) {φ : Language.ring.Formula α} :
      AdditiveFragmentTerms p φ → AdditiveFragmentTerms p (Formula.relabel f φ)
  | subst {α β : Type} (s : α → Language.ring.Term β) {φ : Language.ring.Formula α} :
      AdditiveFragmentTerms p φ → AdditiveFragmentTerms p (BoundedFormula.subst φ s)

/-- The second set of formulas contains the additive fragment. -/
theorem AdditiveFragment.toTerms {p : ℕ} {α : Type} {φ : Language.ring.Formula α}
    (h : AdditiveFragment p φ) : AdditiveFragmentTerms p φ := by
  induction h with
  | gen t y ht => exact .gen t y ht
  | top => exact .top
  | bot => exact .bot
  | inf _ _ h1 h2 => exact .inf h1 h2
  | sup _ _ h1 h2 => exact .sup h1 h2
  | relabel f _ h => exact .relabel f h

/-- **Theorem.** Let `K` be a field, or any commutative ring, of characteristic `p`. If a formula of
the additive fragment is satisfiable in `K`, then it is true in `K` when all its free variables take
the value `0`. -/
theorem AdditiveFragment.realize_zero {p : ℕ} {K : Type*} [CommRing K] [CharP K p]
    [CompatibleRing K] {α : Type} {φ : Language.ring.Formula α} (h : AdditiveFragment p φ) :
    ∀ v : α → K, φ.Realize v → φ.Realize fun _ => (0 : K) := by
  induction h with
  | gen t y ht =>
    intro v _
    have h0 := ht.eval₂_add (MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl p) K) fun _ => 0) 0 0
    rw [add_zero, left_eq_add] at h0
    exact (realize_genFormula _ _ _).2 ⟨0, (realize_eq_eval₂ p _ _ _).trans h0⟩
  | top => exact fun _ _ => Formula.realize_top.2 trivial
  | bot => exact fun _ h => (Formula.realize_bot.1 h).elim
  | inf _ _ h1 h2 =>
    intro v hv
    rw [Formula.realize_inf] at hv ⊢
    exact ⟨h1 v hv.1, h2 v hv.2⟩
  | sup _ _ h1 h2 =>
    intro v hv
    rw [Formula.realize_sup] at hv ⊢
    exact hv.imp (h1 v) (h2 v)
  | relabel f _ h1 =>
    intro v hv
    rw [Formula.realize_relabel] at hv ⊢
    exact h1 _ hv

/-- **Theorem.** Let `K` be a field of characteristic `p`, or any commutative ring of characteristic
`p` with `1 ≠ 0`. Then the condition `x ≠ 0` is not equivalent in `K` to a formula `ψ` of the
additive fragment. Here `x` is one of the free variables of `ψ`; there may be others. -/
theorem not_equiv_of_additiveFragment {p : ℕ} {K : Type*} [CommRing K] [Nontrivial K] [CharP K p]
    [CompatibleRing K] {α : Type} (x : α) {ψ : Language.ring.Formula α}
    (hψ : AdditiveFragment p ψ) : ¬ ∀ v : α → K, v x ≠ 0 ↔ ψ.Realize v := fun h =>
  (h _).2 (hψ.realize_zero _ ((h fun _ => 1).1 one_ne_zero)) rfl

/-- The restriction to variables is essential for the previous theorem. In all fields of
characteristic `p`, the condition `x ≠ 0` is expressed by a formula of the larger set, namely by
`∃ w, x * w = 1`: this is the formula `∃ w, x * w = y` of the additive fragment, with the term `1`
substituted for the variable `y`. -/
theorem exists_additiveFragmentTerms_ne_zero (p : ℕ) :
    ∃ ψ : Language.ring.Formula (Fin 1), AdditiveFragmentTerms p ψ ∧
      ∀ (K : Type*) [Field K] [CharP K p] [CompatibleRing K] (v : Fin 1 → K),
        ψ.Realize v ↔ v 0 ≠ 0 := by
  have hP : IsAdditive (C (MvPolynomial.X 0) * X : (MvPolynomial (Fin 2) (ZMod p))[X]) := by
    simp [IsAdditive, mul_add]
  obtain ⟨φ, hφ, h⟩ := AdditiveFragment.exists_realize_iff hP 1
  refine ⟨_, hφ.toTerms.subst ![Term.var 0, 1], fun K _ _ _ v => ?_⟩
  refine BoundedFormula.realize_subst.trans ((h K _).trans ?_)
  simpa using isUnit_iff_exists_inv.symm.trans (isUnit_iff_ne_zero (a := v 0))

/-- The formula `x ≠ 0`. -/
def neZeroFormula : Language.ring.Formula (Fin 1) :=
  (Term.equal (Term.var 0) (0 : Language.ring.Term (Fin 1))).not

theorem realize_neZeroFormula {K : Type*} [CommRing K] [CompatibleRing K] (v : Fin 1 → K) :
    neZeroFormula.Realize v ↔ v 0 ≠ 0 := by
  simp [neZeroFormula, Formula.realize_not, Formula.realize_equal]

end Fragments

end P0087
