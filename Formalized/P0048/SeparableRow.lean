module

public import Formalized.Common.Forking
public import Formalized.P0048.ElementaryExtension
public import Formalized.P0048.Models
public import Formalized.P0048.Separable
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Formalized.Common.NTP2
import Formalized.Common.NTP2OneVariable
import Formalized.Common.UncountableRows
import Formalized.P0048.LambdaClosure
import Formalized.P0048.OrderFormula
import Formalized.P0048.SeparableBounded
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Polynomial.Basic

/-!
# P0048: the choice of a row in characteristic `p`

Let `K` be a field of characteristic `p > 0` whose theory is not NTP₂. This file finds the situation
to which the theorem on the homomorphisms (`P0048.exists_algHom_shift_of_charP`) applies
(`P0048.exists_row_of_charP`): elementary extensions `N ⊆ U` of `K`, a field `B` between them such
that `U` is separable over `B`, an automorphism `σ` of `N` over `K` with an extension `σ'` to `B`,
an element `a` of `B` that `σ'` fixes, a tuple `d` in `N`, a number `k` and a formula `φ(x; y)` in
the language of rings such that `φ(a; d)` is true in `U` and no element of `N` satisfies `k` of the
formulas `φ(x; σ ^ j d)`.

**The proof.** We add constants for the elements of `K` to the language. Since the theory is not
NTP₂, there is an inp-pattern for a formula in one variable `x`, all of whose rows belong to the
same formula and the same number `k`. By
`FirstOrder.Language.IsInpPattern.exists_uncountable_shift_isMonster` there is such a pattern with
uncountably many rows in an elementary submodel `N` of a model `U`, such that the shift of every row
induces an automorphism of `N`, and every element of `N` is fixed by the shifts of all but finitely
many rows. Let `a` be a common solution in `U` of the formulas in one column. There is a countable
set `C` that contains `a` such that `U` is separable over `B = N(C)`
(`P0048.exists_countable_isSeparableHom`). The polynomial relations between the elements of `C` over
`N` follow from countably many of them. So there is a countable subset `D` of `N` such that every
automorphism of `N` that fixes the elements of `D` extends to an automorphism of `B` that fixes the
elements of `C` (`P0048.exists_countable_forall_ringEquiv_adjoin`). The shift of some row fixes all
elements of `D`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring IntermediateField

universe u

namespace P0048

section Extension

variable {N U : Type*} [Field N] [Field U] [Algebra N U]

/-- The value of a polynomial at the elements of the set `C`. -/
noncomputable def evalSet (C : Set U) : MvPolynomial C N →ₐ[N] U :=
  MvPolynomial.aeval fun c => (c : U)

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- **Extension of an automorphism.** Let `σ` be an automorphism of `N` that maps the polynomial
relations between the elements of `C` to such relations, in both directions. Then `σ` extends to an
automorphism of `N(C)` that fixes the elements of `C`. -/
theorem exists_ringEquiv_adjoin {C : Set U} (σ : N ≃+* N)
    (h : ∀ P : MvPolynomial C N, evalSet C P = 0 ↔ evalSet C (P.map (σ : N →+* N)) = 0) :
    ∃ σ' : adjoin N C ≃+* adjoin N C, (∀ y, σ' (algebraMap N _ y) = algebraMap N _ (σ y)) ∧
      ∀ c (hc : c ∈ C), σ' ⟨c, subset_adjoin N C hc⟩ = ⟨c, subset_adjoin N C hc⟩ := by
  let R := Algebra.adjoin N C
  have hrange (P : MvPolynomial C N) : evalSet C P ∈ R := by
    have h₁ : evalSet C P ∈ (evalSet (N := N) C).range := ⟨P, rfl⟩
    rwa [evalSet, show (fun c : C => (c : U)) = ((↑) : C → U) from rfl,
      ← Algebra.adjoin_eq_range] at h₁
  have hsurj (x : R) : ∃ P : MvPolynomial C N, evalSet C P = x := by
    have h₁ : (x : U) ∈ Algebra.adjoin N C := x.2
    rw [Algebra.adjoin_eq_range] at h₁
    exact h₁
  choose P hP using hsurj
  have hwell (τ : N ≃+* N) (hτ : ∀ P : MvPolynomial C N, evalSet C P = 0 →
      evalSet C (P.map (τ : N →+* N)) = 0) {P Q : MvPolynomial C N}
      (hPQ : evalSet C P = evalSet C Q) :
      evalSet C (P.map (τ : N →+* N)) = evalSet C (Q.map (τ : N →+* N)) := by
    have h₁ := hτ (P - Q) (by rw [map_sub, hPQ, sub_self])
    rwa [map_sub, map_sub, sub_eq_zero] at h₁
  have hσ (P : MvPolynomial C N) := (h P).1
  have hσ' (P : MvPolynomial C N) (hP : evalSet C P = 0) :
      evalSet C (P.map (σ.symm : N →+* N)) = 0 := by
    refine (h _).2 ?_
    rw [MvPolynomial.map_map, RingEquiv.comp_symm, MvPolynomial.map_id]
    exact hP
  -- the automorphism of the algebra that `C` generates
  let T (τ : N ≃+* N) (x : R) : R := ⟨evalSet C ((P x).map (τ : N →+* N)), hrange _⟩
  have key (τ : N ≃+* N) (hτ : ∀ P : MvPolynomial C N, evalSet C P = 0 →
      evalSet C (P.map (τ : N →+* N)) = 0) (Q : MvPolynomial C N) (x : R)
      (hQ : evalSet C Q = x) : (T τ x : U) = evalSet C (Q.map (τ : N →+* N)) :=
    hwell τ hτ ((hP x).trans hQ.symm)
  let ρ : R ≃+* R :=
    { toFun := T σ
      invFun := T σ.symm
      left_inv := fun x => Subtype.ext ((key σ.symm hσ' _ _ rfl).trans (by
        rw [MvPolynomial.map_map, RingEquiv.symm_comp, MvPolynomial.map_id]
        exact hP x))
      right_inv := fun x => Subtype.ext ((key σ hσ _ _ rfl).trans (by
        rw [MvPolynomial.map_map, RingEquiv.comp_symm, MvPolynomial.map_id]
        exact hP x))
      map_mul' := fun x y => Subtype.ext ((key σ hσ (P x * P y) _ (by
        rw [map_mul, hP, hP]
        rfl)).trans (by
          rw [map_mul, map_mul]
          rfl))
      map_add' := fun x y => Subtype.ext ((key σ hσ (P x + P y) _ (by
        rw [map_add, hP, hP]
        rfl)).trans (by
          rw [map_add, map_add]
          rfl)) }
  refine ⟨IsFractionRing.ringEquivOfRingEquiv ρ, fun y => ?_, fun c hc => ?_⟩
  · have h₁ : algebraMap N (adjoin N C) y = algebraMap R (adjoin N C) (algebraMap N R y) := rfl
    rw [h₁, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    refine Subtype.ext ((key σ hσ (.C y) (algebraMap N R y) ((evalSet C).commutes y)).trans ?_)
    rw [MvPolynomial.map_C]
    exact (evalSet C).commutes _
  · have h₁ : (⟨c, subset_adjoin N C hc⟩ : adjoin N C) =
        algebraMap R (adjoin N C) ⟨c, Algebra.subset_adjoin hc⟩ := rfl
    have h₂ : evalSet (N := N) C (.X ⟨c, hc⟩) = c := MvPolynomial.aeval_X _ _
    rw [h₁, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    refine Subtype.ext ((key σ hσ (.X ⟨c, hc⟩) _ h₂).trans ?_)
    rw [MvPolynomial.map_X]
    exact h₂

/-- Let `C` be a countable subset of `U`. Then there is a countable subset `D` of `N` such that
every automorphism of `N` that fixes the elements of `D` extends to an automorphism of `N(C)` that
fixes the elements of `C`. -/
theorem exists_countable_forall_ringEquiv_adjoin {C : Set U} (hC : C.Countable) :
    ∃ D : Set N, D.Countable ∧ ∀ σ : N ≃+* N, (∀ x ∈ D, σ x = x) →
      ∃ σ' : adjoin N C ≃+* adjoin N C, (∀ y, σ' (algebraMap N _ y) = algebraMap N _ (σ y)) ∧
        ∀ c (hc : c ∈ C), σ' ⟨c, subset_adjoin N C hc⟩ = ⟨c, subset_adjoin N C hc⟩ := by
  classical
  have : Countable C := hC
  -- generators of the ideals of the relations between finitely many elements of `C`
  let ev (s : Finset C) : MvPolynomial s N →ₐ[N] U := MvPolynomial.aeval fun c : s => ((c : C) : U)
  have hgen (s : Finset C) : (RingHom.ker (ev s).toRingHom).FG := IsNoetherian.noetherian _
  choose G hG using hgen
  let D : Set N := ⋃ s : Finset C, ⋃ g ∈ G s, (g.coeffs : Set N)
  have key (τ : N ≃+* N) (hτ : ∀ x ∈ D, τ x = x) (s : Finset C) (q : MvPolynomial s N)
      (hq : ev s q = 0) : ev s (q.map (τ : N →+* N)) = 0 := by
    have h₁ : q ∈ Ideal.span (G s : Set (MvPolynomial s N)) := by
      rw [hG]
      exact hq
    have h₂ : Ideal.span (G s : Set (MvPolynomial s N)) ≤
        (RingHom.ker (ev s).toRingHom).comap (MvPolynomial.map (τ : N →+* N)) := by
      refine Ideal.span_le.2 fun g hg => ?_
      -- the automorphism fixes the coefficients of the generators
      have h₃ : g.map (τ : N →+* N) = g := by
        ext m
        rw [MvPolynomial.coeff_map]
        by_cases hm : g.coeff m = 0
        · rw [hm, map_zero]
        · exact hτ _ (Set.mem_iUnion.2 ⟨s, Set.mem_iUnion₂.2 ⟨g, hg,
            MvPolynomial.coeff_mem_coeffs m hm⟩⟩)
      have h₄ : g ∈ RingHom.ker (ev s).toRingHom := by
        rw [← hG]
        exact Ideal.subset_span hg
      change g.map (τ : N →+* N) ∈ RingHom.ker (ev s).toRingHom
      rwa [h₃]
    exact h₂ h₁
  refine ⟨D, Set.countable_iUnion fun s => (G s).countable_toSet.biUnion fun g _ =>
    Finset.countable_toSet _, fun σ hσ => exists_ringEquiv_adjoin σ fun P => ?_⟩
  obtain ⟨s, q, rfl⟩ := MvPolynomial.exists_finset_rename P
  have h₁ (q : MvPolynomial s N) : evalSet C (MvPolynomial.rename (↑) q) = ev s q :=
    MvPolynomial.aeval_rename _ _ _
  rw [MvPolynomial.map_rename, h₁, h₁]
  refine ⟨key σ hσ s q, fun h₂ => ?_⟩
  have h₃ := key σ.symm (fun x hx => σ.symm_apply_eq.2 (hσ x hx).symm) s _ h₂
  rwa [MvPolynomial.map_map, RingEquiv.symm_comp, MvPolynomial.map_id] at h₃

end Extension

section Constants

variable {K : Type u} [Field K]

/-- A formula with constants for the elements of `K` becomes a formula of the language of rings if
one replaces the constants by variables. -/
theorem exists_formula_realize_iff {m : ℕ} (φ₀ : Language.ring[[K]].Formula (Fin 1 ⊕ Fin m)) :
    ∃ φ : Language.ring.Formula (Fin 1 ⊕ (K ⊕ Fin m)), ∀ (M : Type u) [Field M] [Algebra K M]
      [Language.ring[[K]].Structure M] [IsFieldStructure K M] [CompatibleRing M] (x : Fin 1 → M)
      (y : Fin m → M), φ.Realize (Sum.elim x (Sum.elim (algebraMap K M) y)) ↔
        φ₀.Realize (Sum.elim x y) := by
  let e : K ⊕ (Fin 1 ⊕ Fin m) → Fin 1 ⊕ (K ⊕ Fin m) :=
    Sum.elim (fun c => .inr (.inl c)) (Sum.elim .inl fun y => .inr (.inr y))
  refine ⟨Formula.relabel e (BoundedFormula.constantsVarsEquiv φ₀), fun M _ _ _ _ _ x y => ?_⟩
  have := isExpansionOn_of_isFieldStructure (K := K) M
  rw [Formula.realize_relabel, Formula.Realize, Formula.Realize,
    ← BoundedFormula.realize_constantsVarsEquiv (φ := φ₀)]
  refine iff_of_eq (congrArg₂ (BoundedFormula.Realize (BoundedFormula.constantsVarsEquiv φ₀))
    (funext ?_) rfl)
  rintro (c | x | y)
  · exact (IsFieldStructure.funMap_con (K := K) (M := M) c _).symm
  · rfl
  · rfl

/-- An elementary substructure, for the language with constants for the elements of `K`, is an
elementary subfield. -/
theorem isElementaryExtension_of_subtype {U : Type u} [Language.ring[[K]].Structure U] [Field U]
    [Algebra K U] [IsFieldStructure K U] (N : Language.ring[[K]].ElementarySubstructure U) [Field N]
    [Algebra K N] [IsFieldStructure K N] [Algebra N U] (h : ∀ x : N, algebraMap N U x = x) :
    IsElementaryExtension N U := by
  let := compatibleRingOfRing N
  let := compatibleRingOfRing U
  have := isExpansionOn_of_isFieldStructure (K := K) N
  have := isExpansionOn_of_isFieldStructure (K := K) U
  refine ⟨inferInstance, inferInstance, ⟨fun x => (x : U), fun n φ x => ?_⟩, h⟩
  have h₁ := N.subtype.map_formula ((lhomWithConstants Language.ring K).onFormula φ) x
  rw [LHom.realize_onFormula, LHom.realize_onFormula] at h₁
  exact h₁

end Constants

/-- **The choice of a row in characteristic `p`.** Let `K` be a field of characteristic `p > 0`
whose theory is not NTP₂. Then there are elementary extensions `N ⊆ U` of `K`, a field `B` between
them such that `U` is separable over `N` and over `B`, an automorphism `σ` of `N` over `K` with an
extension `σ'` to `B`, an element `a` of `B` with `σ' a = a`, a family `d` in `N`, and a formula
`φ(x; y)` such that `φ(a; d)` is true in `U`, but no element of `N` satisfies `k` of the formulas
`φ(x; σ ^ j d)`. -/
theorem exists_row_of_charP (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [CharP K p]
    [CompatibleRing K] (hT : ¬ (Language.ring.completeTheory K).IsNTP2) :
    ∃ (β : Type u) (φ : Language.ring.Formula (Fin 1 ⊕ β)) (k : ℕ) (N B U : Type u)
      (_ : Field N) (_ : Field B) (_ : Field U) (_ : Algebra K N) (_ : Algebra K B)
      (_ : Algebra K U) (_ : Algebra N B) (_ : Algebra N U) (_ : Algebra B U)
      (_ : IsScalarTower K N B) (_ : IsScalarTower K N U) (_ : IsScalarTower K B U)
      (_ : IsScalarTower N B U) (_ : CompatibleRing N) (_ : CompatibleRing U) (σ : N ≃ₐ[K] N)
      (σ' : B ≃+* B) (a : B) (d : β → N),
      IsElementaryExtension K N ∧ IsElementaryExtension K U ∧
        IsSeparableHom p (algebraMap N U) ∧ IsSeparableHom p (algebraMap B U) ∧
        (∀ y, σ' (algebraMap N B y) = algebraMap N B (σ y)) ∧ σ' a = a ∧
        φ.Realize (Sum.elim (fun _ => algebraMap B U a) fun y => algebraMap N U (d y)) ∧
        ∀ (x : N) (j : Fin k → ℕ), StrictMono j →
          ¬ ∀ r, φ.Realize (Sum.elim (fun _ => x) fun y => (σ ^ j r) (d y)) := by
  classical
  -- an inp-pattern with uncountably many rows, for a formula in one variable
  have hT' : ¬ (Language.ring[[K]].completeTheory K).IsNTP2 := fun h =>
    hT (h.completeTheory_of_isExpansionOn (lhomWithConstants Language.ring K))
  obtain ⟨m, φ₀, hφ₀⟩ := Theory.exists_hasTreePropertyTwo_fin_one hT'
  obtain ⟨M, _, _, hMT, k, c, hrow, hpath⟩ := hφ₀
  have hpattern : IsInpPattern (fun _ : ℕ => φ₀) (fun _ => k) c := ⟨hrow, fun η s =>
    (hpath η (s.sup id + 1)).imp fun a ha i hi =>
      ha i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  obtain ⟨ι, _, U, _, hMU, -, N, g, d, a, -, -, hfix, hd, -, ha, hk, -⟩ :=
    hpattern.exists_uncountable_shift_isMonster 0
  have : U ⊨ Language.ring[[K]].completeTheory K := hMU.theory_model_iff.1 hMT
  have : Nonempty U := ⟨a 0⟩
  have : N ⊨ Language.ring[[K]].completeTheory K := inferInstance
  obtain ⟨_, _, hU, hKU⟩ := exists_isFieldStructure K U
  obtain ⟨_, _, hN, hKN⟩ := exists_isFieldStructure K N
  obtain ⟨i, hi⟩ := exists_algHom_eq_embedding (K := K) N.subtype.toEmbedding
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K N U := .of_algebraMap_eq fun x => (i.commutes x).symm
  have hiU (y : N) : algebraMap N U y = y := hi y
  let := compatibleRingOfRing N
  let := compatibleRingOfRing U
  have hcharN : CharP N p := charP_of_injective_algebraMap (algebraMap K N).injective p
  have hNU : IsSeparableHom p (algebraMap N U) :=
    (isElementaryExtension_of_subtype N hiU).isSeparableHom p
  -- a countable set `C` that contains the solution `a`, such that `U` is separable over `N(C)`
  obtain ⟨C, haC, hC, hBU⟩ := exists_countable_isSeparableHom p hNU (Set.countable_singleton (a 0))
  obtain ⟨D, hD, hσ'⟩ := exists_countable_forall_ringEquiv_adjoin (N := N) hC
  -- the shift of some row fixes the elements of a given countable set
  obtain ⟨l, hl⟩ : ∃ l : ι, ∀ x ∈ D, g l x = x := by
    by_contra! hno
    have h₁ : (⋃ x ∈ D, {l | g l x ≠ x}).Countable := hD.biUnion fun x _ => (hfix x).countable
    refine Set.not_countable_univ (α := ι) (h₁.mono fun l _ => ?_)
    obtain ⟨x, hx, hxl⟩ := hno l
    exact Set.mem_iUnion₂.2 ⟨x, hx, hxl⟩
  obtain ⟨s, hs⟩ := exists_algHom_eq_embedding (K := K) (g l).toEmbedding
  have hs' (y : N) : s y = g l y := hs y
  let σ : N ≃ₐ[K] N := .ofBijective s ⟨s.toRingHom.injective, fun y => ⟨(g l).symm y,
    (hs' _).trans ((g l).apply_symm_apply y)⟩⟩
  have hσg (y : N) : σ y = g l y := hs' y
  obtain ⟨σ', hσN, hσC⟩ := hσ' σ.toRingEquiv fun x hx => (hσg x).trans (hl x hx)
  have hpow (n : ℕ) (y : Fin m) : (σ ^ n) (d l 0 y) = d l n y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, hσg, hd]
      push_cast
      rfl
  -- the constants become variables
  obtain ⟨φ, hφ⟩ := exists_formula_realize_iff φ₀
  have hKBU : IsScalarTower K (IntermediateField.adjoin N C) U := .of_algebraMap_eq fun c => rfl
  refine ⟨K ⊕ Fin m, φ, k, N, IntermediateField.adjoin N C, U, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, σ, σ', ⟨a 0, subset_adjoin N C (haC rfl)⟩, Sum.elim (algebraMap K N) (d l 0),
    hKN, hKU, hNU, hBU, hσN, hσC (a 0) (haC rfl), ?_, fun x j hj hall => ?_⟩
  · have h₁ : (fun y => algebraMap N U (Sum.elim (algebraMap K N) (d l 0) y)) =
        Sum.elim (algebraMap K U) fun y => (d l 0 y : U) := by
      funext y
      rcases y with c | y
      · exact (IsScalarTower.algebraMap_apply K N U c).symm
      · exact hiU _
    have h₂ : (fun _ : Fin 1 => algebraMap (IntermediateField.adjoin N C) U
        ⟨a 0, subset_adjoin N C (haC rfl)⟩) = a := funext fun w => by
      rw [Subsingleton.elim w 0]
      rfl
    rw [h₁, h₂, hφ U]
    exact ha l
  · -- a common solution in `N` of `k` of the formulas
    refine hk l (Finset.univ.map ⟨fun r => (j r : ℤ), fun r r' h => hj.injective (by
      simpa using h)⟩) (by simp) ⟨fun _ => (x : U), fun z hz => ?_⟩
    obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 hz
    have h₁ : (fun y => (σ ^ j r) (Sum.elim (algebraMap K N) (d l 0) y)) =
        Sum.elim (algebraMap K N) (d l (j r)) := by
      funext y
      rcases y with c | y
      · exact (σ ^ j r).commutes c
      · exact hpow _ y
    have h₂ := hall r
    rw [h₁, hφ N] at h₂
    have h₃ := (N.subtype.map_formula φ₀ _).2 h₂
    have h₄ : (N.subtype ∘ Sum.elim (fun _ : Fin 1 => x) (d l (j r)) : _ → U) =
        Sum.elim (fun _ => (x : U)) fun y => (d l (j r) y : U) := by
      funext w
      rcases w with w | w <;> rfl
    rwa [h₄] at h₃

end P0048
