module

public import Formalized.Common.HahnField.FrobeniusLift
public import Mathlib.FieldTheory.AlgebraicClosure
import Formalized.Common.HahnField.OneElement

/-!
# Fixed fields of Frobenius lifts are existentially closed

Let `A` be an algebraically closed field of characteristic `p` with a valuation ring `V`, let `σ` be
a `q`-Frobenius lift of `A`, where `q` is a power of `p`, and let `F` be the field of the fixed
points of `σ`. Let `N` be a subfield of `F` that is not contained in `V` and that is relatively
algebraically closed in `F`. We show that the valued field `N` is existentially closed in the valued
field `F` (`HahnField.exists_forall_valuation_le_iff`): for every tuple `e` in `F` and every finite
set `S` of polynomials over `N` there is a tuple `e'` in `N` such that the values of the polynomials
in `S` are compared at `e'` in the same way as at `e`. If `0 ∈ S`, then this also says that the same
polynomials in `S` vanish at `e'` and at `e`. So a quantifier-free formula with parameters in `N`,
in the language of rings with a symbol for the relation `v(x) ≤ v(y)`, that has a solution in `F`
has a solution in `N`.

The proof is an induction on the number of variables. Let `N₁` be the field of the fixed points that
are algebraic over `N(e 0)` (`HahnField.fixedAlgebraic`). It has the properties that we assumed for
`N`. We substitute `e 0` for the first variable. The induction hypothesis for `N₁` gives a tuple in
`N₁` that we can use instead of the other elements of `e`. So we may assume that all elements of `e`
are algebraic over `N(e 0)`. This is the case of one element,
`HahnField.exists_approx_of_isAlgebraic`.
-/

@[expose] public section

open MvPolynomial IntermediateField

universe u

namespace HahnField

/-! ### The fixed points that are algebraic over a simple extension -/

section FixedAlgebraic

variable {A : Type*} [Field A]

/-- The field of the fixed points of `σ` that are algebraic over `N(x)`. -/
def fixedAlgebraic (σ : A ≃+* A) (N : Subfield A) (x : A) : Subfield A :=
  (algebraicClosure N⟮x⟯ A).toSubfield ⊓ (σ : A →+* A).eqLocusField (RingHom.id A)

variable {σ : A ≃+* A} {N : Subfield A} {x y : A}

/-- An element lies in `HahnField.fixedAlgebraic σ N x` if and only if it is algebraic over `N(x)`
and fixed by `σ`. -/
theorem mem_fixedAlgebraic : y ∈ fixedAlgebraic σ N x ↔ IsAlgebraic N⟮x⟯ y ∧ σ y = y := by
  rw [fixedAlgebraic, Subfield.mem_inf, IntermediateField.mem_toSubfield,
    mem_algebraicClosure_iff, RingHom.mem_eqLocusField]
  rfl

/-- If `σ` fixes the elements of `N`, then `HahnField.fixedAlgebraic σ N x` contains `N`. -/
theorem le_fixedAlgebraic (hN : ∀ y ∈ N, σ y = y) : N ≤ fixedAlgebraic σ N x := fun y hy =>
  mem_fixedAlgebraic.2 ⟨isAlgebraic_algebraMap (algebraMap N N⟮x⟯ ⟨y, hy⟩), hN y hy⟩

/-- If `σ` fixes `x`, then `HahnField.fixedAlgebraic σ N x` contains `x`. -/
theorem self_mem_fixedAlgebraic (hx : σ x = x) : x ∈ fixedAlgebraic σ N x :=
  mem_fixedAlgebraic.2 ⟨isAlgebraic_algebraMap (AdjoinSimple.gen N x), hx⟩

/-- The field `HahnField.fixedAlgebraic σ N x` is relatively algebraically closed in the field of
all fixed points of `σ`. -/
theorem mem_fixedAlgebraic_of_isAlgebraic (hy : IsAlgebraic (fixedAlgebraic σ N x) y)
    (hσy : σ y = y) : y ∈ fixedAlgebraic σ N x := by
  have h : fixedAlgebraic σ N x ≤ (algebraicClosure N⟮x⟯ A).toSubfield := inf_le_left
  have h₁ : IsAlgebraic (algebraicClosure N⟮x⟯ A) y :=
    hy.ringHom_of_comp_eq (Subfield.inclusion h) (RingHom.id A) (RingHom.injective _) rfl
  exact mem_fixedAlgebraic.2 ⟨h₁.restrictScalars N⟮x⟯, hσy⟩

end FixedAlgebraic

/-! ### Values of polynomials over subfields -/

section Aeval

variable {A : Type*} [Field A] {N N₁ : Subfield A}

/-- The value of a polynomial over `N` at a tuple in `N` is the same in `N` and in `A`. -/
theorem coe_aeval {ι : Type*} (v : ι → N) (P : MvPolynomial ι N) :
    ((aeval v P : N) : A) = aeval (fun i => (v i : A)) P :=
  comp_aeval_apply (f := v) (Algebra.ofId N A) P

/-- **Substitution for the first variable.** Let `a` be an element of a field `N₁` that contains
`N`. For every polynomial `P` over `N` there is a polynomial over `N₁` with one variable less whose
value at `v` is the value of `P` at `(a, v)`. -/
theorem exists_aeval_eq_aeval_cons (h : N ≤ N₁) (a : N₁) {m : ℕ}
    (P : MvPolynomial (Fin (m + 1)) N) : ∃ P₁ : MvPolynomial (Fin m) N₁, ∀ v : Fin m → A,
      aeval v P₁ = aeval (Fin.cons (a : A) v : Fin (m + 1) → A) P := by
  refine ⟨eval₂Hom (C.comp (Subfield.inclusion h)) (Fin.cons (C a) X) P, fun v => ?_⟩
  induction P using MvPolynomial.induction_on with
  | C b => rw [coe_eval₂Hom, eval₂_C, RingHom.comp_apply, aeval_C, aeval_C]; rfl
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P i hP =>
    rw [map_mul, map_mul, map_mul, hP, aeval_X, coe_eval₂Hom, eval₂_X]
    congr 1
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, Fin.cons_zero, aeval_C]; rfl
    · rw [Fin.cons_succ, Fin.cons_succ, aeval_X]

end Aeval

/-! ### Existential closedness -/

/-- **Fixed fields of Frobenius lifts are existentially closed.** Let `σ` be a `q`-Frobenius lift of
an algebraically closed valued field `A` of characteristic `p`, where `q = p ^ f` and `f > 0`. Let
`N` be a nontrivially valued field of fixed points of `σ` that is relatively algebraically closed in
the field of all fixed points. Then the values of finitely many polynomials over `N` are compared at
a tuple `e` of fixed points in the same way as at some tuple `e'` in `N`. -/
theorem exists_forall_valuation_le_iff {A : Type u} [Field A] [IsAlgClosed A] (p f : ℕ)
    [Fact p.Prime] [CharP A p] (hf : 0 < f) (V : ValuationSubring A) {σ : A ≃+* A}
    (hσ : IsFrobeniusLift (p ^ f) V σ) (N : Subfield A) (hN : ∀ x ∈ N, σ x = x)
    (hN' : ∀ x, IsAlgebraic N x → σ x = x → x ∈ N) (hNV : ∃ x ∈ N, x ∉ V) {m : ℕ} (e : Fin m → A)
    (he : ∀ i, σ (e i) = e i) (S : Finset (MvPolynomial (Fin m) N)) :
    ∃ e' : Fin m → N, ∀ P ∈ S, ∀ Q ∈ S,
      (V.valuation (aeval e P) ≤ V.valuation (aeval e Q) ↔
        V.valuation (aeval e' P : N) ≤ V.valuation (aeval e' Q : N)) := by
  classical
  induction m generalizing N with
  | zero =>
    have h (P : MvPolynomial (Fin 0) N) :
        ((aeval (Fin.elim0 : Fin 0 → N) P : N) : A) = aeval e P := by
      rw [coe_aeval, Subsingleton.elim e]
    exact ⟨Fin.elim0, fun P _ Q _ => by rw [h, h]⟩
  | succ m ih =>
    -- the field `N₁` of the fixed points that are algebraic over `N(e 0)`
    let N₁ := fixedAlgebraic σ N (e 0)
    have hNN₁ : N ≤ N₁ := le_fixedAlgebraic hN
    have hN₁ (y : N₁) : IsAlgebraic N⟮e 0⟯ (y : A) ∧ σ y = y := mem_fixedAlgebraic.1 y.2
    let e₀ : N₁ := ⟨e 0, self_mem_fixedAlgebraic (he 0)⟩
    -- the induction hypothesis for `N₁`, after the substitution of `e 0` for the first variable
    choose φ hφ using fun P => exists_aeval_eq_aeval_cons (m := m) hNN₁ e₀ P
    obtain ⟨e₁, he₁⟩ := ih N₁ (fun y hy => (hN₁ ⟨y, hy⟩).2)
      (fun y hy hσy => mem_fixedAlgebraic_of_isAlgebraic hy hσy)
      (hNV.imp fun y hy => ⟨hNN₁ hy.1, hy.2⟩) (Fin.tail e) (fun i => he i.succ) (S.image φ)
    -- the case of one element
    let w : Fin (m + 1) → N₁ := Fin.cons e₀ e₁
    obtain ⟨e', he'⟩ := exists_approx_of_isAlgebraic hf hσ hN hN' hNV (he 0) (fun i => (w i : A))
      (fun i => (hN₁ (w i)).2) (fun i => (hN₁ (w i)).1) S
    refine ⟨e', fun P hP Q hQ => ?_⟩
    have h₁ (P : MvPolynomial (Fin (m + 1)) N) : aeval (Fin.tail e) (φ P) = aeval e P := by
      rw [hφ]
      exact congrArg (aeval · P) (Fin.cons_self_tail e)
    have h₂ (P : MvPolynomial (Fin (m + 1)) N) :
        ((aeval e₁ (φ P) : N₁) : A) = aeval (fun i => (w i : A)) P := by
      rw [coe_aeval, hφ]
      exact congrArg (aeval · P) (funext (Fin.cases rfl fun _ => rfl))
    have h := he₁ (φ P) (Finset.mem_image_of_mem φ hP) (φ Q) (Finset.mem_image_of_mem φ hQ)
    rw [h₁, h₁, h₂, h₂] at h
    exact h.trans (he' P hP Q hQ)

end HahnField
