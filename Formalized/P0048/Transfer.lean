module

public import Formalized.P0048.Ultrapower
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.ModelTheory.Algebra.Ring.Basic

/-!
# P0048: transfer of polynomial statements to elementary extensions

Let `j : K → U` be an elementary embedding of fields in the language of rings.

* If a finite system of polynomial equations over `K` has a solution in `U`, then it has a solution
  in `K` (`P0048.exists_solution`).
* Let a finite system of polynomial equations over `K` in the variables `x`, `y` be given. If for
  every tuple `x` in `K` there is a solution `y` in `K`, then for every tuple `x` in `U` there is a
  solution `y` in `U` (`P0048.forall_exists_solution`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial

universe w

namespace P0048

variable {K : Type*} [CommRing K] {γ β T : Type*}

/-- A polynomial with coefficients in `K` is given by a term with parameters in `K`. -/
theorem exists_term (p : MvPolynomial γ K) : ∃ t : Language.ring.Term (K ⊕ γ),
    ∀ (M : Type w) [CommRing M] [CompatibleRing M] (i : K →+* M) (x : γ → M),
      t.realize (Sum.elim i x) = eval₂ i x p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Term.var (Sum.inl a), fun M _ _ i x => by simp⟩
  | add p q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    exact ⟨s + t, fun M _ _ i x => by rw [realize_add, hs, ht, eval₂_add]⟩
  | mul_X p n hp =>
    obtain ⟨s, hs⟩ := hp
    exact ⟨s * Term.var (Sum.inr n), fun M _ _ i x => by
      rw [realize_mul, hs, eval₂_mul, eval₂_X, Term.realize_var, Sum.elim_inr]⟩

/-- The solvability of a finite system of polynomial equations is given by a formula. -/
theorem exists_formula [Finite β] [Finite T] (p : T → MvPolynomial (γ ⊕ β) K) :
    ∃ θ : Language.ring.Formula (K ⊕ γ),
      ∀ (M : Type w) [CommRing M] [CompatibleRing M] (i : K →+* M) (x : γ → M),
        θ.Realize (Sum.elim i x) ↔ ∃ y : β → M, ∀ t, eval₂ i (Sum.elim x y) (p t) = 0 := by
  choose s hs using fun t => exists_term.{w} (p t)
  refine ⟨Formula.iExs β (Formula.iInf fun t =>
    ((s t).relabel (Equiv.sumAssoc K γ β).symm).equal 0), fun M _ _ i x => ?_⟩
  rw [Formula.realize_iExs]
  refine exists_congr fun y => ?_
  rw [Formula.realize_iInf]
  refine forall_congr' fun t => ?_
  rw [Formula.realize_equal, Term.realize_relabel, realize_zero, ← hs t M i (Sum.elim x y)]
  refine iff_of_eq (congrArg (fun v => (s t).realize v = 0) (funext ?_))
  rintro (a | g | b) <;> rfl

variable {K U : Type w} [CommRing K] [CommRing U] [CompatibleRing K] [CompatibleRing U]
  (j : K ↪ₑ[Language.ring] U) (i : K →+* U) (hi : ∀ a, i a = j a)

include hi

/-- A finite system of polynomial equations that has a solution in an elementary extension has a
solution. -/
theorem exists_solution [Finite β] [Finite T] (p : T → MvPolynomial β K) {y : β → U}
    (hy : ∀ t, eval₂ i y (p t) = 0) : ∃ x : β → K, ∀ t, eval x (p t) = 0 := by
  obtain ⟨θ, hθ⟩ := exists_formula.{w} fun t => rename (Sum.inr : β → Empty ⊕ β) (p t)
  have h₁ : θ.Realize (Sum.elim i Empty.elim) := (hθ U i Empty.elim).2 ⟨y, fun t => by
    rw [eval₂_rename, Sum.elim_comp_inr]
    exact hy t⟩
  have h₂ : (Sum.elim i Empty.elim : K ⊕ Empty → U) =
      j ∘ Sum.elim (RingHom.id K) Empty.elim := by
    funext x
    rcases x with a | a
    · exact hi a
    · exact a.elim
  rw [h₂, j.map_formula, hθ] at h₁
  obtain ⟨x, hx⟩ := h₁
  refine ⟨x, fun t => ?_⟩
  have := hx t
  rwa [eval₂_rename, Sum.elim_comp_inr, eval₂_id] at this

/-- **Transfer.** If a finite system of polynomial equations can be solved for all values of some of
the variables, then this holds in every elementary extension. -/
theorem forall_exists_solution [Finite γ] [Finite β] [Finite T] (p : T → MvPolynomial (γ ⊕ β) K)
    (h : ∀ x : γ → K, ∃ y : β → K, ∀ t, eval (Sum.elim x y) (p t) = 0) (x : γ → U) :
    ∃ y : β → U, ∀ t, eval₂ i (Sum.elim x y) (p t) = 0 := by
  obtain ⟨θ, hθ⟩ := exists_formula.{w} p
  have h₁ : (θ.iAlls γ).Realize (RingHom.id K : K → K) := by
    rw [Formula.realize_iAlls]
    exact fun x => (hθ K (RingHom.id K) x).2 (h x)
  have h₂ : (i : K → U) = j ∘ (RingHom.id K : K → K) := funext hi
  rw [← j.map_formula, ← h₂, Formula.realize_iAlls] at h₁
  exact (hθ U i x).1 (h₁ x)

end P0048
