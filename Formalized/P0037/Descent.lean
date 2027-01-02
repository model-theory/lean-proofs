module

public import Formalized.P0037.Expansion
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Elementary descent of separable closedness

Use a term with parameters for a polynomial over a field and transfer the existence of a
root back along an elementary embedding. No saturation assumption is needed on the domain.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language FirstOrder.Ring Polynomial

namespace P0037

variable {k : Type w'} {K : Type w} [Field k] [Field K] [CompatibleRing k] [CompatibleRing K]

/-- A term for evaluation of a polynomial, with the same coefficients interpreted
in both fields. -/
private theorem polynomialTerm (i : k →+* K) (p : k[X]) :
    ∃ t : Language.ring.Term (k ⊕ Unit),
      (∀ x : Unit → k, Term.realize (Sum.elim id x) t = eval (x ()) p) ∧
      (∀ y : Unit → K, Term.realize (Sum.elim i y) t = eval₂ i (y ()) p) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨.var (.inl a), by simp, by simp⟩
  | add p q ih ih' =>
    obtain ⟨t, ht, ht'⟩ := ih
    obtain ⟨s, hs, hs'⟩ := ih'
    exact ⟨t + s, fun x => by rw [realize_add, ht, hs, eval_add],
      fun y => by rw [realize_add, ht', hs', eval₂_add]⟩
  | monomial n a ih =>
    obtain ⟨t, ht, ht'⟩ := ih
    rw [pow_succ, ← mul_assoc]
    refine ⟨t * .var (.inr ()), fun x => ?_, fun y => ?_⟩
    · rw [eval_mul, eval_X, realize_mul, ht, Term.realize_var]
      rfl
    rw [eval₂_mul, eval₂_X, realize_mul, ht', Term.realize_var]
    rfl

/-- Separable closedness descends along elementary embeddings of fields. -/
theorem descent [IsSepClosed K] (e : k ↪ₑ[Language.ring] K) : IsSepClosed k := by
  apply IsSepClosed.of_exists_root
  intro p _ hi hs
  obtain ⟨x, hx⟩ := IsSepClosed.exists_eval₂_eq_zero (asRingHom e) p hi.degree_pos.ne' hs
  obtain ⟨t, ht, ht'⟩ := polynomialTerm (asRingHom e) p
  have h := e.map_formula ((t.equal 0).iExs Unit) id
  rw [Formula.realize_iExs, Formula.realize_iExs] at h
  obtain ⟨y, hy⟩ := h.1 ⟨fun _ => x, Formula.realize_equal.2
    ((ht' _).trans (hx.trans (realize_zero _).symm))⟩
  exact ⟨y (), (ht y).symm.trans ((Formula.realize_equal.1 hy).trans (realize_zero _))⟩

/-- Forgetting extra structure commutes with descent. -/
theorem descent_expansion {L : Language.{u, v}} [L.Structure k] [L.Structure K]
    (φ : Language.ring →ᴸ L) [φ.IsExpansionOn k] [φ.IsExpansionOn K]
    [IsSepClosed K] (e : k ↪ₑ[L] K) : IsSepClosed k :=
  descent (ringReduct φ e)

end P0037
