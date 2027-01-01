module

public import Formalized.Common.DCF.Step
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Etale.Field
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.Derivation.TrivSqZeroExt

/-!
# Existence of differentially closed fields

* `DCF.exists_isDifferentiallyClosed`: every differential field of characteristic zero embeds into a
  differentially closed field.
* `DCF.exists_isDifferentiallyClosed_constants`: every field of characteristic zero is contained in
  the field of constants of a differentially closed field.

The construction takes one step. Let `K` be a differential field of characteristic zero and let `Ω`
be an algebraic closure of the field of rational functions over `K` in infinitely many variables, at
least as many as `K` has elements. A derivation of `Ω` that extends the one of `K` can have
arbitrary values on the variables (`DCF.exists_derivation_eq`). For every pair `(p, q)` as in Blum's
axioms we reserve infinitely many blocks of `n` variables. The coefficients of `p` and `q` are
algebraic over finitely many variables, so one of the blocks consists of variables that are
independent of the coefficients (`DCF.exists_eval_ne_zero`). For the variables `x₀, …, xₙ₋₁` of this
block we choose a zero `y` of `p(x₀, …, xₙ₋₁, Y)`, and we define `δ x₀ = x₁`, …, `δ xₙ₋₁ = y`. Then
`x₀` is a solution of `p = 0`, `q ≠ 0`. There are not more pairs than variables, so this can be done
for all pairs at the same time.
-/

@[expose] public section

open MvPolynomial Cardinal

namespace DCF

/-! ### Derivations with given values on the variables -/

/-- Let `Ω` be an algebraic extension of the field `F = K(X)` of rational functions in variables
`X j`. For every derivation `δ` of `K` and every family of elements `v j` of `Ω` there is a
derivation of `Ω` that extends `δ` and maps `X j` to `v j`. -/
theorem exists_derivation_eq {K J Ω : Type*} (F : Type*) [Field K] [CharZero K] [Field F] [Field Ω]
    [Algebra (MvPolynomial J K) F] [IsFractionRing (MvPolynomial J K) F] [Algebra F Ω]
    [Algebra (MvPolynomial J K) Ω] [IsScalarTower (MvPolynomial J K) F Ω]
    [Algebra.IsAlgebraic F Ω] (δ : Derivation ℤ K K) (v : J → Ω) :
    ∃ D : Derivation ℤ Ω Ω,
      (∀ a : K, D (algebraMap (MvPolynomial J K) Ω (C a)) =
        algebraMap (MvPolynomial J K) Ω (C (δ a))) ∧
      ∀ j, D (algebraMap (MvPolynomial J K) Ω (X j)) = v j := by
  -- a derivation is the same thing as a homomorphism into the square-zero extension `Ω ⊕ ε Ω`
  let f : K →+* Ω := (algebraMap (MvPolynomial J K) Ω).comp C
  let : Algebra K Ω := f.toAlgebra
  let g : K →+* TrivSqZeroExt Ω Ω :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift ℤ K Ω ((Algebra.linearMap K Ω).compDer δ)).1
  have hg (a : K) : (g a).fst = f a ∧ (g a).snd = f (δ a) :=
    ⟨TauCeti.derivationToTrivSqZeroExtEquivLift_apply_fst _ a,
      TauCeti.derivationToTrivSqZeroExtEquivLift_apply_snd _ a⟩
  let ψ : MvPolynomial J K →+* TrivSqZeroExt Ω Ω := eval₂Hom g fun j =>
    TrivSqZeroExt.inl (algebraMap (MvPolynomial J K) Ω (X j)) + TrivSqZeroExt.inr (v j)
  have hψ (p : MvPolynomial J K) : (ψ p).fst = algebraMap (MvPolynomial J K) Ω p := by
    refine congrArg (fun h : MvPolynomial J K →+* Ω => h p)
      (MvPolynomial.ringHom_ext (f := (TrivSqZeroExt.fstHom ℤ Ω Ω).toRingHom.comp ψ)
        (g := algebraMap (MvPolynomial J K) Ω) (fun a => ?_) fun j => ?_)
    · exact (congrArg TrivSqZeroExt.fst (eval₂Hom_C _ _ a)).trans (hg a).1
    · refine (congrArg TrivSqZeroExt.fst (eval₂Hom_X' _ _ j)).trans ?_
      simp
  let D₀ : Derivation ℤ (MvPolynomial J K) Ω :=
    (TauCeti.derivationToTrivSqZeroExtEquivLift ℤ (MvPolynomial J K) Ω).symm
      ⟨ψ.toIntAlgHom, AlgHom.ext hψ⟩
  have hD₀ (p : MvPolynomial J K) : D₀ p = (ψ p).snd :=
    TauCeti.derivationToTrivSqZeroExtEquivLift_symm_apply _ p
  -- it extends to the field of fractions and to an algebraic extension of it
  have : CharZero F :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial J K) F)
  have := Algebra.FormallyEtale.of_isSeparable F Ω
  let D := (D₀.extendOfIsLocalization (T := F)
    (nonZeroDivisors (MvPolynomial J K))).extendOfFormallyEtale Ω
  have hD (p : MvPolynomial J K) : D (algebraMap (MvPolynomial J K) Ω p) = (ψ p).snd := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial J K) F Ω,
      Derivation.extendOfFormallyEtale_algebraMap, Derivation.extendOfIsLocalization_algebraMap,
      hD₀]
  refine ⟨D, fun a => ?_, fun j => ?_⟩
  · rw [hD]
    exact (congrArg TrivSqZeroExt.snd (eval₂Hom_C _ _ a)).trans (hg a).2
  · rw [hD]
    refine (congrArg TrivSqZeroExt.snd (eval₂Hom_X' _ _ j)).trans ?_
    simp

/-! ### A block of variables that is independent of finitely many elements -/

/-- Let `x j` be a transcendence basis of `Ω` over `K`, and let `r` be a nonzero polynomial over `Ω`
in `n` variables. In a double sequence of different members `x (e (k, l))` there is a row `k` such
that `r` does not vanish at its first `n` members. -/
theorem exists_eval_ne_zero {K Ω J : Type*} [Field K] [Field Ω] [Algebra K Ω] {x : J → Ω}
    (hx : IsTranscendenceBasis K x) {e : ℕ × ℕ → J} (he : Function.Injective e) {n : ℕ}
    {r : MvPolynomial (Fin n) Ω} (hr : r ≠ 0) :
    ∃ k, eval (fun l : Fin n => x (e (k, l))) r ≠ 0 := by
  -- the coefficients of `r` are algebraic over the `x j` with `j` in a finite set `s`
  obtain ⟨I, hI, hIfin, -, hrI⟩ :=
    (AlgebraicIndependent.matroid K Ω).exists_subset_finite_closure_of_subset_closure
      (X := (r.coeffs : Set Ω)) (Y := Set.range x) r.coeffs.finite_toSet (by
        rw [AlgebraicIndependent.matroid_closure_eq]
        exact fun c _ => hx.isAlgebraic.isAlgebraic c)
  rw [AlgebraicIndependent.matroid_closure_eq] at hrI
  have hs : (x ⁻¹' I).Finite := hIfin.preimage hx.1.injective.injOn
  rw [← Set.image_preimage_eq_of_subset hI] at hrI
  -- a row without members in `s`
  obtain ⟨k, hk⟩ := ((hs.preimage he.injOn).image Prod.fst).exists_notMem
  refine ⟨k, ?_⟩
  -- this row is algebraically independent over the algebraic closure of the `x j` with `j ∈ s`
  have h1 := hx.1.adjoin_of_disjoint (s := x ⁻¹' I) (t := Set.range fun l : Fin n => e (k, l))
    (Set.disjoint_right.2 (by
      rintro _ ⟨l, rfl⟩ hl
      exact hk ⟨(k, l), hl, rfl⟩))
  have h2 := h1.subalgebraAlgebraicClosure.comp
    (fun l : Fin n => (⟨e (k, l), l, rfl⟩ : Set.range fun l : Fin n => e (k, l)))
    (fun l l' h => Fin.val_injective (congrArg Prod.snd (he (congrArg Subtype.val h))))
  have h3 : r ∈ Set.range (map (algebraMap
      (Subalgebra.algebraicClosure (Algebra.adjoin K (x '' (x ⁻¹' I))) Ω) Ω)) :=
    mem_range_map_iff_coeffs_subset.2 fun c hc => ⟨⟨c, hrI hc⟩, rfl⟩
  obtain ⟨r', rfl⟩ := h3
  rw [eval_map]
  exact fun h => hr (by rw [(algebraicIndependent_iff.1 h2) r' h, map_zero])

/-- Let `p` be a polynomial of positive degree in the last variable, over an algebraically closed
field. If its leading coefficient does not vanish at `a`, then `p(a, Y)` has a zero. -/
theorem exists_eval_snoc_eq_zero {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) Ω} (hp : 0 < p.degreeOf (Fin.last n)) {a : Fin n → Ω}
    (ha : eval a (lastVar Ω n p).leadingCoeff ≠ 0) :
    ∃ y, eval (Fin.snoc a y : Fin (n + 1) → Ω) p = 0 := by
  have h1 : ((lastVar Ω n p).map (eval a)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_leadingCoeff_ne_zero _ ha]
    exact (Polynomial.natDegree_pos_iff_degree_pos.1 (natDegree_lastVar p ▸ hp)).ne'
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ h1
  refine ⟨y, ?_⟩
  rw [Polynomial.IsRoot, Polynomial.eval_map] at hy
  rw [← aeval_eq_eval]
  exact (eval₂_lastVar a y p).symm.trans hy

/-! ### The construction -/

/-- The pairs `(p, q)` in Blum's axioms for the field `Ω`, without the conditions on `p` and `q`: a
polynomial `p` in `n + 1` variables and a polynomial `q` in `n` variables, for some `n`. -/
abbrev BlumPair (Ω : Type*) [Field Ω] : Type _ :=
  Σ n : ℕ, MvPolynomial (Fin (n + 1)) Ω × MvPolynomial (Fin n) Ω

/-- Let `Ω` be an algebraic closure of the field `F = K(X)` of rational functions in variables
`X j`. If there are enough variables to reserve a double sequence of them for every pair `(p, q)` in
Blum's axioms, then every derivation of `K` extends to a derivation of `Ω` for which `Ω` is
differentially closed. -/
theorem exists_isDifferentiallyClosed_derivation {K J Ω : Type*} (F : Type*) [Field K] [CharZero K]
    [Field F] [Field Ω] [Algebra (MvPolynomial J K) F] [IsFractionRing (MvPolynomial J K) F]
    [Algebra F Ω] [Algebra (MvPolynomial J K) Ω] [IsScalarTower (MvPolynomial J K) F Ω]
    [Algebra.IsAlgebraic F Ω] [IsAlgClosed Ω] (δ : Derivation ℤ K K)
    (e : BlumPair Ω × ℕ × ℕ ↪ J) :
    ∃ D : Derivation ℤ Ω Ω, IsDifferentiallyClosed D ∧
      ∀ a : K, D (algebraMap (MvPolynomial J K) Ω (C a)) =
        algebraMap (MvPolynomial J K) Ω (C (δ a)) := by
  let : Algebra K Ω := ((algebraMap (MvPolynomial J K) Ω).comp C).toAlgebra
  have : IsScalarTower K (MvPolynomial J K) Ω := .of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap (MvPolynomial J K) Ω) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial J K) F Ω]
    exact (algebraMap F Ω).injective.comp (IsFractionRing.injective (MvPolynomial J K) F)
  have : FaithfulSMul (MvPolynomial J K) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Algebra.IsAlgebraic (MvPolynomial J K) Ω :=
    (IsFractionRing.comap_isAlgebraic_iff (K := F)).2 inferInstance
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let x : J → Ω := algebraMap (MvPolynomial J K) Ω ∘ X
  have hx : IsTranscendenceBasis K x := (IsTranscendenceBasis.mvPolynomial J K).algebraMap_comp
  -- for every pair a row `k` of its variables, independent of the pair, and a zero `y` of `p`
  have key (i : BlumPair Ω) : ∃ (k : ℕ) (y : Ω), 0 < i.2.1.degreeOf (Fin.last i.1) → i.2.2 ≠ 0 →
      eval (Fin.snoc (fun l : Fin i.1 => x (e (i, k, l))) y : Fin (i.1 + 1) → Ω) i.2.1 = 0 ∧
        eval (fun l : Fin i.1 => x (e (i, k, l))) i.2.2 ≠ 0 := by
    by_cases h : 0 < i.2.1.degreeOf (Fin.last i.1) ∧ i.2.2 ≠ 0
    · have h0 : (lastVar Ω i.1 i.2.1).leadingCoeff ≠ 0 := by
        rw [Polynomial.leadingCoeff_ne_zero]
        intro h0
        have := natDegree_lastVar i.2.1
        rw [h0, Polynomial.natDegree_zero] at this
        exact h.1.ne this
      obtain ⟨k, hk⟩ := exists_eval_ne_zero hx (e := fun t => e (i, t))
        (fun t t' h => (Prod.mk.inj (e.injective h)).2) (mul_ne_zero h0 h.2)
      rw [map_mul] at hk
      obtain ⟨y, hy⟩ := exists_eval_snoc_eq_zero h.1 (left_ne_zero_of_mul hk)
      exact ⟨k, y, fun _ _ => ⟨hy, right_ne_zero_of_mul hk⟩⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose k y hy using key
  -- the derivatives of the solution for the pair `i`, and the derivation
  let s (i : BlumPair Ω) (l : ℕ) : Ω := if l < i.1 then x (e (i, k i, l)) else y i
  obtain ⟨D, hDK, hDX⟩ :=
    exists_derivation_eq F δ (Function.extend e (fun t => s t.1 (t.2.2 + 1)) 0)
  have hs (i : BlumPair Ω) {l : ℕ} (hl : l < i.1) : D (s i l) = s i (l + 1) := by
    rw [show s i l = x (e (i, k i, l)) from ite_eq_left hl]
    exact (hDX _).trans (e.injective.extend_apply _ _ (i, k i, l))
  have hs' (i : BlumPair Ω) {l : ℕ} (hl : l ≤ i.1) : (⇑D)^[l] (s i 0) = s i l := by
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', ih (by lia), hs i (by lia)]
  refine ⟨D, ⟨inferInstance, fun n p q hp hq => ⟨s ⟨n, p, q⟩ 0, ?_⟩⟩, hDK⟩
  have h1 : (fun l : Fin n => (⇑D)^[l] (s ⟨n, p, q⟩ 0)) =
      fun l : Fin n => x (e (⟨n, p, q⟩, k ⟨n, p, q⟩, l)) :=
    funext fun l => (hs' ⟨n, p, q⟩ l.2.le).trans (ite_eq_left l.2)
  have h2 : (fun l : Fin (n + 1) => (⇑D)^[l] (s ⟨n, p, q⟩ 0)) =
      Fin.snoc (fun l : Fin n => x (e (⟨n, p, q⟩, k ⟨n, p, q⟩, l))) (y ⟨n, p, q⟩) := by
    funext l
    refine Fin.lastCases ?_ (fun l => ?_) l
    · rw [Fin.snoc_last]
      exact (hs' ⟨n, p, q⟩ le_rfl).trans (ite_eq_right (lt_irrefl n))
    · rw [Fin.snoc_castSucc]
      exact congrFun h1 l
  rw [h1, h2]
  exact hy ⟨n, p, q⟩ hp hq

universe u v

/-- Over an infinite field there are not more pairs `(p, q)` than elements of the field. -/
theorem mk_blumPair_le (Ω : Type u) [Field Ω] [Infinite Ω] : #(BlumPair Ω) ≤ #Ω := by
  have h (n : ℕ) : #(MvPolynomial (Fin n) Ω) ≤ #Ω := by
    refine cardinalMk_le_max_lift.trans (max_le (max_le (lift_uzero _).le ?_) (aleph0_le_mk Ω))
    exact ((lift_lt_aleph0.2 (mk_lt_aleph0 (α := Fin n))).le).trans (aleph0_le_mk Ω)
  rw [mk_sigma]
  refine (sum_le_sum _ (fun _ => #Ω) fun n => ?_).trans ?_
  · rw [← Cardinal.mul_def]
    exact mul_le_of_le (aleph0_le_mk Ω) (h _) (h _)
  · rw [sum_const, mk_nat, lift_aleph0, lift_uzero]
    exact mul_le_of_le (aleph0_le_mk Ω) (aleph0_le_mk Ω) le_rfl

/-- **Existence of differentially closed fields**: every differential field `K` of characteristic
zero embeds into a differentially closed field. -/
theorem exists_isDifferentiallyClosed {K : Type u} [Field K] [CharZero K] (δ : Derivation ℤ K K) :
    ∃ (U : Type u) (_ : Field U) (_ : Algebra K U) (δU : Derivation ℤ U U),
      IsDifferentiallyClosed δU ∧ ∀ a, δU (algebraMap K U a) = algebraMap K U (δ a) := by
  let F := FractionRing (MvPolynomial K K)
  let Ω := AlgebraicClosure F
  have hK : Infinite K := .of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hΩ : #Ω ≤ #K := by
    refine (Algebra.IsAlgebraic.cardinalMk_le_max F Ω).trans (max_le ?_ (aleph0_le_mk K))
    refine (IsLocalization.cardinalMk_le (nonZeroDivisors (MvPolynomial K K))).trans ?_
    exact cardinalMk_le_max.trans (max_le (max_le le_rfl le_rfl) (aleph0_le_mk K))
  have h : #(BlumPair Ω × ℕ × ℕ) ≤ #K := by
    rw [mk_prod, lift_uzero, mk_eq_aleph0 (ℕ × ℕ), lift_aleph0]
    exact mul_le_of_le (aleph0_le_mk K) ((mk_blumPair_le Ω).trans hΩ) (aleph0_le_mk K)
  obtain ⟨e⟩ := h
  obtain ⟨D, hD, hDK⟩ := exists_isDifferentiallyClosed_derivation (Ω := Ω) F δ e
  exact ⟨Ω, inferInstance, ((algebraMap (MvPolynomial K K) Ω).comp C).toAlgebra, D, hD, hDK⟩

/-- A derivation of a `k`-algebra that vanishes on the elements of `k` is linear over `k`. -/
theorem exists_restrictScalars_eq {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (δ : Derivation ℤ R R) (h : ∀ a, δ (algebraMap k R a) = 0) :
    ∃ δ' : Derivation k R R, δ'.restrictScalars ℤ = δ :=
  ⟨{ toFun := δ
     map_add' := map_add δ
     map_smul' := fun a x => by
       rw [Algebra.smul_def, δ.leibniz, h, smul_zero, add_zero, smul_eq_mul, RingHom.id_apply,
         Algebra.smul_def]
     map_one_eq_zero' := δ.map_one_eq_zero
     leibniz' := δ.leibniz }, rfl⟩

/-- Every field `k` of characteristic zero is contained in the field of constants of a
differentially closed field: there is a differentially closed field whose derivation is linear over
`k`. -/
theorem exists_isDifferentiallyClosed_constants (k : Type u) [Field k] [CharZero k] :
    ∃ (U : Type (max u v)) (_ : Field U) (_ : Algebra k U) (δ : Derivation k U U),
      IsDifferentiallyClosed (δ.restrictScalars ℤ) := by
  have : CharZero (ULift.{v} k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  obtain ⟨U, _, _, δ, hδ, h⟩ := exists_isDifferentiallyClosed (K := ULift.{v} k) 0
  let : Algebra k U := ((algebraMap (ULift.{v} k) U).comp (algebraMap k (ULift.{v} k))).toAlgebra
  obtain ⟨δ', rfl⟩ := exists_restrictScalars_eq (k := k) δ fun a => (h _).trans (map_zero _)
  exact ⟨U, inferInstance, inferInstance, δ', hδ⟩

end DCF
