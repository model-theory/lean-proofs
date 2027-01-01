module

public import Formalized.P0089.Curve
public import Formalized.P0089.IntPoly
public import Formalized.P0089.Valuation
public import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing

/-!
# P0089: two quantifiers suffice

Let `k` be a pseudo-algebraically closed field that does not contain the algebraic closure of its
prime field. There is a monic polynomial `f` with integer coefficients such that the formula
`∃ y z, x * f(y) * f(z) = z` defines the valuation ring in all henselian valued fields whose residue
field is elementarily equivalent to `k` (`P0089.exists_defines_matrix`).

The three steps are proved in other files: for such a field `k` there is a monic polynomial `f` with
integer coefficients that is separable over `k` and has no zero in `k`
(`P0089.exists_int_polynomial`); certain curves over `k` have suitable points
(`P0089.exists_simple_zero`), so that `f` has the property `P0089.Good` in `k`; and if `f` has this
property in the residue field of a henselian valued field, then the formula defines the valuation
ring (`P0089.mem_iff`). Here we show that `P0089.Good` is expressed by a first-order sentence, so
that it is the same for elementarily equivalent fields, and we write down the formula.
-/

@[expose] public section

open FirstOrder FirstOrder.Ring IsLocalRing Polynomial

universe u v

namespace P0089

/-- Let `k` be a pseudo-algebraically closed field, and let `f` be a nonconstant polynomial with
integer coefficients whose leading coefficient does not vanish in `k` and that is separable and has
no zero in `k`. Then `f` has the property `P0089.Good` in `k`. -/
theorem good_of_isPAC {k : Type*} [Field k] (hk : IsPAC k) {f : ℤ[X]} (hd : 0 < f.natDegree)
    (hf : (f.leadingCoeff : k) ≠ 0) (hs : (f.map (Int.castRingHom k)).Separable)
    (hz : ∀ x : k, aeval x f ≠ 0) : Good k f := by
  have h (x : k) (g : ℤ[X]) : (g.map (Int.castRingHom k)).eval x = aeval x g := by
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]
  refine ⟨hf, hz, fun c => ?_⟩
  obtain ⟨a, b, h₁, h₂⟩ := exists_simple_zero hk hs
    (by rwa [natDegree_map_of_leadingCoeff_ne_zero _ hf]) (fun x => (h x f).symm ▸ hz x) c
  rw [derivative_map] at h₂
  rw [h, h] at h₁ h₂
  exact ⟨a, b, h₁, h₂⟩

/-- The value of a polynomial with integer coefficients at a variable, as an element of the free
commutative ring, is mapped to its value at the element that is assigned to the variable. -/
theorem lift_aeval {α R : Type*} [CommRing R] (v : α → R) (a : α) (f : ℤ[X]) :
    FreeCommRing.lift v (aeval (FreeCommRing.of a) f) = aeval (v a) f := by
  simpa using (aeval_algHom_apply (FreeCommRing.lift v).toIntAlgHom (FreeCommRing.of a) f).symm

/-- The sentence of the language of rings that expresses `P0089.Good`. -/
noncomputable def goodSentence (f : ℤ[X]) : Language.ring.Sentence :=
  let v {n : ℕ} (i : Fin n) : FreeCommRing (Empty ⊕ Fin n) := .of (.inr i)
  ((termOfFreeCommRing (f.leadingCoeff : FreeCommRing (Empty ⊕ Fin 0))).bdEqual 0).not ⊓
  (((termOfFreeCommRing (aeval (v (0 : Fin 1)) f)).bdEqual 0).not.all ⊓
  (((termOfFreeCommRing (v (0 : Fin 3) * aeval (v 1) f * aeval (v 2) f)).bdEqual
        (termOfFreeCommRing (v 2)) ⊓
    ((termOfFreeCommRing (v (0 : Fin 3) * aeval (v 1) f * aeval (v 2) (derivative f))).bdEqual
        1).not).ex.ex.all))

theorem realize_goodSentence (κ : Type*) [Field κ] [CompatibleRing κ] (f : ℤ[X]) :
    κ ⊨ goodSentence f ↔ Good κ f := by
  have h : κ ⊨ goodSentence f ↔ (f.leadingCoeff : κ) ≠ 0 ∧ (∀ x : κ, aeval x f ≠ 0) ∧
      ∀ c : κ, ∃ a b : κ,
        c * aeval a f * aeval b f = b ∧ c * aeval a f * aeval b (derivative f) ≠ 1 := by
    simp [goodSentence, Language.Sentence.Realize, Language.Formula.Realize, Fin.snoc, lift_aeval]
  exact h.trans ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

/-- Elementarily equivalent fields agree on the property `P0089.Good`. -/
theorem ElemEquiv.good_iff {κ : Type u} {k : Type v} [Field κ] [Field k] (h : ElemEquiv κ k)
    (f : ℤ[X]) : Good κ f ↔ Good k f := by
  let := compatibleRingOfRing κ
  let := compatibleRingOfRing k
  rw [← realize_goodSentence κ, ← realize_goodSentence k]
  exact Language.ElementarilyEquivalent.realize_sentence h _

/-- The quantifier-free formula `x * f(y) * f(z) = z`, where `x` is the free variable with the index
`0`, and `y` and `z` are the variables that are to be quantified. -/
noncomputable def matrix (f : ℤ[X]) : Language.ring.BoundedFormula (Fin 1) 2 :=
  (termOfFreeCommRing (.of (.inl 0) * aeval (.of (.inr 0)) f * aeval (.of (.inr 1)) f)).bdEqual
    (Language.Term.var (.inr 1))

theorem isQF_matrix (f : ℤ[X]) : (matrix f).IsQF :=
  (Language.BoundedFormula.IsAtomic.equal _ _).isQF

/-- What the formula `∃ y z, x * f(y) * f(z) = z` says. -/
theorem realize_matrix {K : Type*} [Field K] [CompatibleRing K] (f : ℤ[X]) (x : Fin 1 → K) :
    Language.Formula.Realize (matrix f).ex.ex x ↔
      ∃ y z : K, x 0 * aeval y f * aeval z f = z := by
  simp [matrix, Language.Formula.Realize, Fin.snoc, lift_aeval]

/-- If `f` has degree at least `2` and has the property `P0089.Good` in `k`, then the formula
`∃ y z, x * f(y) * f(z) = z` defines the valuation ring in all henselian valued fields whose residue
field is elementarily equivalent to `k`. -/
theorem defines_matrix {k : Type u} [Field k] {f : ℤ[X]} (hd : 2 ≤ f.natDegree) (hf : Good k f) :
    Defines.{u, v} k (matrix f).ex.ex := by
  intro K _ O _ hO
  let := compatibleRingOfRing K
  intro x
  exact (realize_matrix f _).trans (mem_iff O hd ((hO.good_iff f).2 hf) x).symm

/-- Let `k` be a pseudo-algebraically closed field that does not contain the algebraic closure of
its prime field. Then there is a monic polynomial `f` with integer coefficients such that the
formula `∃ y z, x * f(y) * f(z) = z` defines the valuation ring in all henselian valued fields whose
residue field is elementarily equivalent to `k`. -/
theorem exists_defines_matrix {k : Type u} [Field k] (hk : IsPAC k)
    (hk' : ¬ ContainsAlgClosurePrimeField k) :
    ∃ f : ℤ[X], f.Monic ∧ Defines.{u, v} k (matrix f).ex.ex := by
  obtain ⟨f, hf, hd, hs, hz⟩ := exists_int_polynomial k hk'
  exact ⟨f, hf, defines_matrix hd
    (good_of_isPAC hk (two_pos.trans_le hd) (by simp [hf.leadingCoeff]) hs hz)⟩

end P0089
