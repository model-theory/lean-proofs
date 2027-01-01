module

public import Formalized.Common.DCF.CommonField
public import Formalized.Common.DCF.Theory
public import Formalized.Common.Monster.Saturated
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Localization.Integral

/-!
# Extension by one element in saturated differentially closed fields

Let `L` and `N` be differential fields that contain the differential field `K` of characteristic
zero. If `N` is differentially closed and `κ`-saturated, and `K` has fewer than `κ` elements, then
for every element `m` of `L` there is an element `b` of `N` such that `m` and `b` generate
isomorphic differential fields over `K` (`DCF.exists_hasCommonField`).

The proof looks at the sequence `m, δ m, δ² m, …`. If it is algebraically independent over `K`, then
there is `b` in `N` with the same property, by Blum's axioms and saturation
(`IsDifferentiallyClosed.exists_algebraicIndependent`). Otherwise there is a first `n` such that
`δⁿ m` is algebraic over `m, …, δⁿ⁻¹ m`. Its minimal polynomial is given by a differential
polynomial `P` of order `n` over `K`, and by Blum's axioms and saturation there is `b` in `N` with
`P(b) = 0` such that `b, …, δⁿ⁻¹ b` are algebraically independent over `K`
(`IsDifferentiallyClosed.exists_algebraicIndependent_aeval_eq_zero`).
-/

@[expose] public section

open MvPolynomial Cardinal

namespace DCF

universe u v w

variable {K : Type u} {L : Type v} {N : Type w} [Field K] [Field L] [Field N] [Algebra K L]
  [Algebra K N]

/-! ### The first algebraic relation between the derivatives of an element -/

section Relation

variable (K) in
/-- A polynomial in the variables `X 0, …, X n`, as a polynomial in the last variable `X n`. -/
noncomputable def lastVar (n : ℕ) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] Polynomial (MvPolynomial (Fin n) K) :=
  (renameEquiv K finSuccEquivLast).trans (optionEquivLeft K (Fin n))

theorem natDegree_lastVar {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) :
    (lastVar K n P).natDegree = P.degreeOf (Fin.last n) := by
  rw [lastVar, AlgEquiv.trans_apply, natDegree_optionEquivLeft, renameEquiv_apply,
    ← finSuccEquivLast_last, degreeOf_rename_of_injective finSuccEquivLast.injective]

theorem eval₂_lastVar {n : ℕ} (y : Fin n → N) (b : N) (P : MvPolynomial (Fin (n + 1)) K) :
    (lastVar K n P).eval₂ (aeval y : MvPolynomial (Fin n) K →ₐ[K] N).toRingHom b =
      aeval (Fin.snoc y b : Fin (n + 1) → N) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, show lastVar K n (C a) = Polynomial.C (C a) from (lastVar K n).commutes a,
      Polynomial.eval₂_C]
    exact aeval_C _ a
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul, aeval_X]
    congr 1
    rw [lastVar, AlgEquiv.trans_apply, renameEquiv_apply, rename_X]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [finSuccEquivLast_last, optionEquivLeft_X_none, Polynomial.eval₂_X, Fin.snoc_last]
    · rw [finSuccEquivLast_castSucc, optionEquivLeft_X_some, Polynomial.eval₂_C, Fin.snoc_castSucc]
      exact aeval_X _ i

/-- Let `x j` be algebraically independent over `K`, and let `a` be algebraic over them. Then `a` is
a zero of an irreducible polynomial `p` over the field of rational functions in the variables `X j`.
There is a polynomial `P` over `K`, in one more variable, that expresses this: if `y j` are
algebraically independent in some field and `P(y, b) = 0`, then `b` is a zero of `p`. -/
theorem exists_irreducible {n : ℕ} {x : Fin n → L} (hx : AlgebraicIndependent K x) {a : L}
    (ha : ¬ AlgebraicIndependent K (Fin.snoc x a : Fin (n + 1) → L)) :
    ∃ p : Polynomial (FractionRing (MvPolynomial (Fin n) K)), Irreducible p ∧ p.Monic ∧
      p.eval₂ (ratEmbedding hx) a = 0 ∧
      ∃ P : MvPolynomial (Fin (n + 1)) K, 0 < P.degreeOf (Fin.last n) ∧
        ∀ {y : Fin n → N} (hy : AlgebraicIndependent K y) (b : N),
          aeval (Fin.snoc y b : Fin (n + 1) → N) P = 0 → p.eval₂ (ratEmbedding hy) b = 0 := by
  let A := MvPolynomial (Fin n) K
  let F := FractionRing A
  let : Algebra F L := (ratEmbedding hx).toAlgebra
  let : Algebra A L := (aeval x : A →ₐ[K] L).toRingHom.toAlgebra
  have : IsScalarTower A F L := .of_algebraMap_eq fun p => (ratEmbedding_algebraMap hx p).symm
  have hA : IsAlgebraic A a := by
    rw [algebraicIndependent_iff] at ha
    push Not at ha
    obtain ⟨q, hq, hq0⟩ := ha
    exact ⟨lastVar K n q, (map_ne_zero_iff _ (lastVar K n).injective).2 hq0,
      (eval₂_lastVar x a q).trans hq⟩
  have hF : IsIntegral F a := (hA.extendScalars (IsFractionRing.injective A F)).isIntegral
  obtain ⟨c, hc, hP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) (minpoly F a)
  set P := IsLocalization.integerNormalization (nonZeroDivisors A) (minpoly F a)
  have hc' : algebraMap A F c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc
  have hP' : P.map (algebraMap A F) = Polynomial.C (algebraMap A F c) * minpoly F a := by
    rw [hP, Algebra.smul_def]
    rfl
  refine ⟨minpoly F a, minpoly.irreducible hF, minpoly.monic hF, minpoly.aeval F a,
    (lastVar K n).symm P, ?_, fun {y} hy b hb => ?_⟩
  · rw [← natDegree_lastVar, AlgEquiv.apply_symm_apply,
      ← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective A F) P, hP',
      Polynomial.natDegree_C_mul hc']
    exact minpoly.natDegree_pos hF
  · rw [← eval₂_lastVar, AlgEquiv.apply_symm_apply] at hb
    have h : (P.map (algebraMap A F)).eval₂ (ratEmbedding hy) b = 0 := by
      rw [Polynomial.eval₂_map, ← hb]
      congr 1
      exact RingHom.ext fun p => ratEmbedding_algebraMap hy p
    rw [hP', Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
    exact (mul_eq_zero.1 h).resolve_left ((map_ne_zero_iff _ (ratEmbedding hy).injective).2 hc')

/-- A sequence `x 0, x 1, …` that is not algebraically independent has a longest algebraically
independent initial part. -/
theorem exists_first_relation {x : ℕ → L} (hx : ¬ AlgebraicIndependent K x) :
    ∃ n, AlgebraicIndependent K (fun i : Fin n => x i) ∧
      ¬ AlgebraicIndependent K (Fin.snoc (fun i : Fin n => x i) (x n) : Fin (n + 1) → L) := by
  by_contra! h
  refine hx (algebraicIndependent_of_finite_type fun t ht => ?_)
  have key (n : ℕ) : AlgebraicIndependent K fun i : Fin n => x i := by
    induction n with
    | zero => exact algebraicIndependent_empty_type
    | succ n ih =>
      convert h n ih using 1
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, Fin.val_last]
      · rw [Fin.snoc_castSucc, Fin.val_castSucc]
  obtain ⟨n, hn⟩ := ht.bddAbove
  exact (key (n + 1)).comp (fun i : t => ⟨i, Nat.lt_succ_of_le (hn i.2)⟩) fun i j hij =>
    Subtype.ext (congrArg Fin.val hij)

end Relation

/-! ### Realization of differential polynomials in saturated fields -/

section Saturation

open FirstOrder FirstOrder.Language

variable {δK : Derivation ℤ K K} {δL : Derivation ℤ L L} {δN : Derivation ℤ N N}

variable (δN) in
/-- A differential polynomial `q` over `K` is given by a term with parameters from `K`. -/
theorem exists_term (q : MvPolynomial ℕ K) :
    ∃ t : diffLang.Term (K ⊕ Unit), ∀ b : N,
      letI := diffStructure δN
      t.realize (Sum.elim (algebraMap K N) fun _ => b) = aeval (fun i => (⇑δN)^[i] b) q := by
  let := diffStructure δN
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨Term.var (Sum.inl a), fun b => (aeval_C _ a).symm⟩
  | add p q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    refine ⟨Term.ofPoly (.of 0 + .of 1) ![s, t], fun b => ?_⟩
    rw [realize_ofPoly, map_add, map_add, FreeCommRing.lift_of, FreeCommRing.lift_of, ← hs, ← ht]
    rfl
  | mul_X p i hp =>
    obtain ⟨s, hs⟩ := hp
    refine ⟨Term.ofPoly (.of 0 * .of 1) ![s, Term.deriv^[i] (Term.var (Sum.inr ()))], fun b => ?_⟩
    rw [realize_ofPoly, map_mul, map_mul, FreeCommRing.lift_of, FreeCommRing.lift_of, aeval_X, ← hs]
    exact congrArg _ (realize_iterate_deriv δN _ _ _)

variable {κ : Cardinal.{w}}

/-- In a `κ`-saturated differential field, a set of equations and inequations between differential
polynomials over a field with fewer than `κ` elements has a solution, if all equations have a common
solution with any finitely many of the inequations. -/
theorem exists_forall_aeval (hN : letI := diffStructure δN; diffLang.IsSaturated κ N) (hκ : ℵ₀ ≤ κ)
    (hK : lift.{w} #K < lift.{u} κ) (P Q : Set (MvPolynomial ℕ K))
    (h : ∀ s : Finset (MvPolynomial ℕ K), ↑s ⊆ Q → ∃ b : N,
      (∀ p ∈ P, aeval (fun i => (⇑δN)^[i] b) p = 0) ∧
        ∀ q ∈ s, aeval (fun i => (⇑δN)^[i] b) q ≠ 0) :
    ∃ b : N, (∀ p ∈ P, aeval (fun i => (⇑δN)^[i] b) p = 0) ∧
      ∀ q ∈ Q, aeval (fun i => (⇑δN)^[i] b) q ≠ 0 := by
  classical
  let := diffStructure δN
  choose t ht using exists_term (K := K) δN
  let Ψ : MvPolynomial ℕ K ⊕ MvPolynomial ℕ K → diffLang.Formula (K ⊕ Unit) :=
    Sum.elim (fun p => (t p).equal (t 0)) fun q => ((t q).equal (t 0)).not
  have h1 (p : MvPolynomial ℕ K) (b : N) :
      (Ψ (Sum.inl p)).Realize (Sum.elim (algebraMap K N) fun _ => b) ↔
        aeval (fun i => (⇑δN)^[i] b) p = 0 := by
    refine Formula.realize_equal.trans ?_
    rw [ht, ht, map_zero]
  have h2 (q : MvPolynomial ℕ K) (b : N) :
      (Ψ (Sum.inr q)).Realize (Sum.elim (algebraMap K N) fun _ => b) ↔
        aeval (fun i => (⇑δN)^[i] b) q ≠ 0 :=
    Formula.realize_not.trans (not_congr (h1 q b))
  obtain ⟨x, hx⟩ := hN.exists_realize_of_small hκ hK (lift_mk_lt_of_finite (ι := Unit) hκ)
    (algebraMap K N) (Ψ '' (Sum.inl '' P ∪ Sum.inr '' Q)) fun s hs => by
      obtain ⟨u, hu, rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨b, hb, hb'⟩ := h u.toRight fun q hq => by
        rcases hu (Finset.mem_toRight.1 hq) with ⟨p, _, hp⟩ | ⟨p, hp, hpq⟩
        · cases hp
        · exact Sum.inr_injective hpq ▸ hp
      refine ⟨fun _ => b, fun φ hφ => ?_⟩
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hφ
      rcases r with p | q
      · refine (h1 p b).2 (hb p ?_)
        rcases hu hr with ⟨p', hp', e⟩ | ⟨p', _, e⟩
        · exact Sum.inl_injective e ▸ hp'
        · cases e
      · exact (h2 q b).2 (hb' q (Finset.mem_toRight.2 hr))
  exact ⟨x (), fun p hp => (h1 p _).1 (hx _ ⟨_, .inl ⟨p, hp, rfl⟩, rfl⟩),
    fun q hq => (h2 q _).1 (hx _ ⟨_, .inr ⟨q, hq, rfl⟩, rfl⟩)⟩

/-- Blum's axioms for finitely many inequations and with coefficients from a subfield. -/
theorem _root_.IsDifferentiallyClosed.exists_aeval_eq_zero (h : IsDifferentiallyClosed δN) {n : ℕ}
    {P : MvPolynomial (Fin (n + 1)) K} (hP : 0 < P.degreeOf (Fin.last n))
    (s : Finset (MvPolynomial (Fin n) K)) (hs : ∀ q ∈ s, q ≠ 0) :
    ∃ b : N, aeval (fun i : Fin (n + 1) => (⇑δN)^[i] b) P = 0 ∧
      ∀ q ∈ s, aeval (fun i : Fin n => (⇑δN)^[i] b) q ≠ 0 := by
  have hinj : Function.Injective (algebraMap K N) := (algebraMap K N).injective
  obtain ⟨b, h1, h2⟩ := h.exists_root n (map (algebraMap K N) P) (map (algebraMap K N) (∏ q ∈ s, q))
    (by rw [degreeOf, degrees_map_of_injective _ hinj]; exact hP)
    ((map_ne_zero_iff _ (map_injective _ hinj)).2 (Finset.prod_ne_zero_iff.2 hs))
  rw [eval_map] at h1 h2
  refine ⟨b, h1, fun q hq h0 => h2 ?_⟩
  change aeval _ _ = 0
  rw [map_prod]
  exact Finset.prod_eq_zero hq h0

/-- A `κ`-saturated differentially closed field contains an element whose derivatives are
algebraically independent over a given subfield with fewer than `κ` elements. -/
theorem _root_.IsDifferentiallyClosed.exists_algebraicIndependent (h : IsDifferentiallyClosed δN)
    (hN : letI := diffStructure δN; diffLang.IsSaturated κ N) (hκ : ℵ₀ ≤ κ)
    (hK : lift.{w} #K < lift.{u} κ) :
    ∃ b : N, AlgebraicIndependent K fun i : ℕ => (⇑δN)^[i] b := by
  obtain ⟨b, -, hb⟩ := exists_forall_aeval hN hκ hK ∅ {q | q ≠ 0} fun s hs => by
    let q := ∏ q ∈ s, q
    obtain ⟨n, hn⟩ : ∃ n, (q.vars : Set ℕ) ⊆ Set.range (Fin.val : Fin n → ℕ) :=
      ⟨q.vars.sup id + 1, fun i hi =>
        ⟨⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩, rfl⟩⟩
    obtain ⟨q', hq'⟩ := exists_rename_eq_of_vars_subset_range q _ Fin.val_injective hn
    have hq0 : q' ≠ 0 := by
      rintro rfl
      rw [map_zero] at hq'
      exact Finset.prod_ne_zero_iff.2 (fun q hq => hs hq) hq'.symm
    obtain ⟨b, -, hb⟩ := h.exists_aeval_eq_zero (P := (X (Fin.last n) : MvPolynomial _ K))
      (by rw [degreeOf_X_self]; exact one_pos) {q'} fun q hq => Finset.mem_singleton.1 hq ▸ hq0
    refine ⟨b, fun p hp => hp.elim, fun p hp h0 => hb q' (Finset.mem_singleton_self _) ?_⟩
    have := congrArg (aeval fun i : ℕ => (⇑δN)^[i] b) hq'
    rw [aeval_rename, map_prod, Finset.prod_eq_zero hp h0] at this
    exact this
  exact ⟨b, algebraicIndependent_iff.2 fun p hp => by_contra fun h0 => hb p h0 hp⟩

/-- In a `κ`-saturated differentially closed field, each differential polynomial `P` of order `n`
over a given subfield with fewer than `κ` elements has a zero `b` such that `b, δ b, …, δⁿ⁻¹ b` are
algebraically independent over the subfield. -/
theorem _root_.IsDifferentiallyClosed.exists_algebraicIndependent_aeval_eq_zero
    (h : IsDifferentiallyClosed δN) (hN : letI := diffStructure δN; diffLang.IsSaturated κ N)
    (hκ : ℵ₀ ≤ κ) (hK : lift.{w} #K < lift.{u} κ) {n : ℕ} {P : MvPolynomial (Fin (n + 1)) K}
    (hP : 0 < P.degreeOf (Fin.last n)) :
    ∃ b : N, AlgebraicIndependent K (fun i : Fin n => (⇑δN)^[i] b) ∧
      aeval (fun i : Fin (n + 1) => (⇑δN)^[i] b) P = 0 := by
  classical
  obtain ⟨b, hb, hb'⟩ := exists_forall_aeval hN hκ hK {rename Fin.val P}
    (rename Fin.val '' {q : MvPolynomial (Fin n) K | q ≠ 0}) fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨b, hb, hb'⟩ := h.exists_aeval_eq_zero hP t fun q hq => ht hq
      refine ⟨b, fun p hp => ?_, fun p hp => ?_⟩
      · rw [Set.mem_singleton_iff.1 hp, aeval_rename]
        exact hb
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
        rw [aeval_rename]
        exact hb' q hq
  refine ⟨b, algebraicIndependent_iff.2 fun p hp => by_contra fun h0 => hb' _ ⟨p, h0, rfl⟩ ?_, ?_⟩
  · rw [aeval_rename]
    exact hp
  · have := hb _ rfl
    rwa [aeval_rename] at this

/-- **Extension by one element.** Let `L` and `N` be differential fields that contain the
differential field `K` of characteristic zero. If `N` is differentially closed and `κ`-saturated,
and `K` has fewer than `κ` elements, then for every `m` in `L` there is `b` in `N` such that `m` and
`b` have a common differential field over `K`. -/
theorem exists_hasCommonField [CharZero K] (h : IsDifferentiallyClosed δN)
    (hN' : letI := diffStructure δN; diffLang.IsSaturated κ N) (hκ : ℵ₀ ≤ κ)
    (hK : lift.{w} #K < lift.{u} κ) (hL : ∀ a, δL (algebraMap K L a) = algebraMap K L (δK a))
    (hN : ∀ a, δN (algebraMap K N a) = algebraMap K N (δK a)) (m : L) :
    ∃ b : N, HasCommonField K δL δN m b := by
  by_cases hm : AlgebraicIndependent K fun i : ℕ => (⇑δL)^[i] m
  · obtain ⟨b, hb⟩ := h.exists_algebraicIndependent hN' hκ hK
    exact ⟨b, hasCommonField_of_algebraicIndependent hL hN hm hb⟩
  · obtain ⟨n, h1, h2⟩ := exists_first_relation hm
    obtain ⟨p, hp, hp', hp0, P, hP, hP'⟩ := exists_irreducible (N := N) h1 h2
    obtain ⟨b, hb, hb'⟩ := h.exists_algebraicIndependent_aeval_eq_zero hN' hκ hK hP
    refine ⟨b, hasCommonField_of_eval₂_eq_zero hL hN h1 hb hp hp' hp0 (hP' hb _ ?_)⟩
    convert hb' using 3
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last, Fin.val_last]
    · rw [Fin.snoc_castSucc, Fin.val_castSucc]

end Saturation

end DCF
