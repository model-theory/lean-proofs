module

public import Formalized.Common.IndependenceProperty
public import Formalized.P0048.Models
public import Formalized.P0048.Orders
import Formalized.P0048.SignPatterns
import Formalized.P0048.Transfer
import TauCeti.Algebra.Order.Ring.Ordering.RealClosure

/-!
# P0048: the orders of a bounded field are definable and have no independence property

Let `K` be a field with finitely many square classes, and let `P` be an order of `K`. In every
elementary extension `M` of `K` the unique order that extends `P` is given by a formula in the
language of rings with constants for the elements of `K`. So there is a formula that says
`0 ≤ y₀ + y₁ x + … + y_{e-1} x ^ (e-1)` for this order. It does not have the independence property,
because the values of polynomials of bounded degree at one element have few sign patterns in a real
closed field (`P0048.exists_orderFormula`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti

universe u

namespace P0048

variable {K : Type u} [Field K]

/-- The interpretations of the symbols of the language of rings are the operations of the field. -/
theorem isExpansionOn_of_isFieldStructure (M : Type u) [Field M] [Algebra K M] [CompatibleRing M]
    [Language.ring[[K]].Structure M] [IsFieldStructure K M] :
    (lhomWithConstants Language.ring K).IsExpansionOn M where
  map_onFunction f x := by
    cases f
    · exact (IsFieldStructure.funMap_add (K := K) x).trans (CompatibleRing.funMap_add x).symm
    · exact (IsFieldStructure.funMap_mul (K := K) x).trans (CompatibleRing.funMap_mul x).symm
    · exact (IsFieldStructure.funMap_neg (K := K) x).trans (CompatibleRing.funMap_neg x).symm
    · exact (IsFieldStructure.funMap_zero (K := K) x).trans (CompatibleRing.funMap_zero x).symm
    · exact (IsFieldStructure.funMap_one (K := K) x).trans (CompatibleRing.funMap_one x).symm
  map_onRelation r := isEmptyElim r

/-- The solvability of a finite system of polynomial equations over `K` is given by a formula with
constants for the elements of `K`. -/
theorem exists_formula_constants {γ β T : Type*} [Finite β] [Finite T]
    (p : T → MvPolynomial (γ ⊕ β) K) : ∃ ψ : Language.ring[[K]].Formula γ,
      ∀ (M : Type u) [Field M] [Algebra K M] [Language.ring[[K]].Structure M]
        [IsFieldStructure K M] (x : γ → M),
        ψ.Realize x ↔ ∃ y : β → M, ∀ t, MvPolynomial.aeval (Sum.elim x y) (p t) = 0 := by
  obtain ⟨θ, hθ⟩ := exists_formula.{u} p
  refine ⟨BoundedFormula.constantsVarsEquiv.symm θ, fun M _ _ _ _ x => ?_⟩
  let := compatibleRingOfRing M
  have := isExpansionOn_of_isFieldStructure (K := K) M
  have h₁ := hθ M (algebraMap K M) x
  refine Iff.trans ?_ h₁
  rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, Equiv.apply_symm_apply]
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize θ) (funext ?_) rfl)
  rintro (a | g)
  · exact IsFieldStructure.funMap_con (K := K) (M := M) a _
  · rfl

/-- The value of a polynomial in one variable is in one of the square classes of the elements `d i`
for `i` in `J`. -/
theorem exists_formula_isSquare {r : ℕ} (d : Fin r → K) (J : Finset (Fin r)) (e : ℕ) :
    ∃ ψ : Language.ring[[K]].Formula (Fin 1 ⊕ Fin e),
      ∀ (M : Type u) [Field M] [Algebra K M] [Language.ring[[K]].Structure M]
        [IsFieldStructure K M] (x : Fin 1 → M) (y : Fin e → M),
        ψ.Realize (Sum.elim x y) ↔
          ∃ i ∈ J, IsSquare ((polyOf y).eval (x 0) * algebraMap K M (d i)) := by
  obtain ⟨ψ, hψ⟩ := exists_formula_constants (γ := Fin 1 ⊕ Fin e) (β := Unit) (T := Unit)
    fun _ => ∏ i ∈ J, ((∑ k : Fin e, MvPolynomial.X (Sum.inl (Sum.inr k)) *
      MvPolynomial.X (Sum.inl (Sum.inl 0)) ^ (k : ℕ)) * MvPolynomial.C (d i) -
        MvPolynomial.X (Sum.inr ()) * MvPolynomial.X (Sum.inr ()))
  refine ⟨ψ, fun M _ _ _ _ x y => ?_⟩
  rw [hψ]
  have key : ∀ (w : Unit → M) (i : Fin r), MvPolynomial.aeval (Sum.elim (Sum.elim x y) w)
      ((∑ k : Fin e, MvPolynomial.X (Sum.inl (Sum.inr k)) *
        MvPolynomial.X (Sum.inl (Sum.inl 0)) ^ (k : ℕ)) * MvPolynomial.C (d i) -
          MvPolynomial.X (Sum.inr ()) * MvPolynomial.X (Sum.inr ()) :
            MvPolynomial ((Fin 1 ⊕ Fin e) ⊕ Unit) K) =
      (polyOf y).eval (x 0) * algebraMap K M (d i) - w () * w () := fun w i => by
    simp [polyOf, Polynomial.eval_finsetSum]
  constructor
  · rintro ⟨w, hw⟩
    have h₁ := hw ()
    rw [map_prod] at h₁
    obtain ⟨i, hi, h₂⟩ := Finset.prod_eq_zero_iff.1 h₁
    rw [key] at h₂
    exact ⟨i, hi, w (), sub_eq_zero.1 h₂⟩
  · rintro ⟨i, hi, w, hw⟩
    refine ⟨fun _ => w, fun _ => ?_⟩
    rw [map_prod]
    refine Finset.prod_eq_zero hi ?_
    rw [key, hw, sub_self]

/-- **The order formula.** Let `P` be an order of a field `K` with finitely many square classes.
There is a formula without the independence property that says in every elementary extension `M` of
`K` that the value of a polynomial of degree less than `e` is nonnegative for the order of `M` that
extends `P`. -/
theorem exists_orderFormula [CompatibleRing K] {r : ℕ} {d : Fin r → K} (hd : IsSquareClasses d)
    (P : OrderingSpace K) (e : ℕ) :
    ∃ ψ : Language.ring[[K]].Formula (Fin 1 ⊕ Fin e),
      ¬ (Language.ring[[K]].completeTheory K).HasIndependenceProperty ψ ∧
      ∀ (M : Type u) [Field M] [Algebra K M] [Language.ring[[K]].Structure M]
        [IsFieldStructure K M], IsElementaryExtension K M → ∀ Q : OrderingSpace M,
        OrderingSpace.comap (algebraMap K M) Q = P → ∀ (x : Fin 1 → M) (y : Fin e → M),
          ψ.Realize (Sum.elim x y) ↔ (polyOf y).eval (x 0) ∈ Q.cone := by
  classical
  obtain ⟨ψ, hψ⟩ := exists_formula_isSquare d (Finset.univ.filter fun i => d i ∈ P.cone) e
  have key : ∀ (M : Type u) [Field M] [Algebra K M] [Language.ring[[K]].Structure M]
      [IsFieldStructure K M], IsElementaryExtension K M → ∀ Q : OrderingSpace M,
      OrderingSpace.comap (algebraMap K M) Q = P → ∀ (x : Fin 1 → M) (y : Fin e → M),
        ψ.Realize (Sum.elim x y) ↔ (polyOf y).eval (x 0) ∈ Q.cone := by
    intro M _ _ _ _ hM Q hQ x y
    rw [hψ, (hd.map hM).mem_cone_iff Q]
    refine exists_congr fun i => and_congr_left fun _ => ?_
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i), ← hQ, OrderingSpace.mem_comap_cone]
  refine ⟨ψ, fun hIP => ?_, key⟩
  obtain ⟨n, hn⟩ := exists_forall_not_shatter.{u} e
  obtain ⟨M, _, _, _, b, hb⟩ := hIP n
  obtain ⟨_, _, hM, hM'⟩ := exists_isFieldStructure K M
  obtain ⟨Q, hQ⟩ := hM'.exists_comap_eq P
  obtain ⟨R, _, _, hR⟩ := OrderingSpace.exists_isRealClosure Q
  have := hR.isRealClosed
  let := (default : OrderingSpace R).linearOrder
  have := (default : OrderingSpace R).isStrictOrderedRing_linearOrder
  refine hn R (fun i => (polyOf (b i)).map (algebraMap M R)) (fun i => ?_) fun I => ?_
  · refine Polynomial.natDegree_map_le.trans ?_
    exact Polynomial.natDegree_le_of_degree_le (degree_polyOf_lt (b i)).le
  · obtain ⟨a, ha⟩ := hb I
    refine ⟨algebraMap M R (a 0), fun i => ?_⟩
    rw [← ha i, key M hM' Q hQ, Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply,
      hR.mem_cone_iff, IsRealClosed.nonneg_iff_isSquare]
    rfl

omit [Field K] in
/-- The formula `x = y` does not have the independence property. -/
theorem exists_equalityFormula (T : Language.ring[[K]].Theory) :
    ∃ ψ : Language.ring[[K]].Formula (Fin 1 ⊕ Fin 1), ¬ T.HasIndependenceProperty ψ ∧
      ∀ (M : Type u) [Language.ring[[K]].Structure M] (x y : Fin 1 → M),
        ψ.Realize (Sum.elim x y) ↔ x 0 = y 0 := by
  let ψ : Language.ring[[K]].Formula (Fin 1 ⊕ Fin 1) :=
    (Term.var (Sum.inl 0)).equal (Term.var (Sum.inr 0))
  have key : ∀ (M : Type u) [Language.ring[[K]].Structure M] (x y : Fin 1 → M),
      ψ.Realize (Sum.elim x y) ↔ x 0 = y 0 := fun M _ x y => Formula.realize_equal
  refine ⟨ψ, fun hIP => ?_, key⟩
  obtain ⟨M, _, _, _, b, hb⟩ := hIP 2
  obtain ⟨a, ha⟩ := hb Set.univ
  obtain ⟨a', ha'⟩ := hb {0}
  have h₀ := (key M _ _).1 ((ha 0).2 (Set.mem_univ _))
  have h₁ := (key M _ _).1 ((ha 1).2 (Set.mem_univ _))
  have h₂ := (key M _ _).1 ((ha' 0).2 rfl)
  have h₃ := (ha' 1).1 ((key M _ _).2 (h₂.trans (h₀.symm.trans h₁)))
  exact absurd h₃ (by simp)

end P0048
