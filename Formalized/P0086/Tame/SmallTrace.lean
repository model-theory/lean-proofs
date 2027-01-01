module

public import Formalized.P0086.Tame.Bounded
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Trace.Defs
import Formalized.Common.ValuedExtension
import Formalized.P0086.Tame.AlgebraicElement
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Trace.Basic
import PaperLib.RingTheory.Henselian.Valuation

/-!
# P0086: elements with trace `1` and small values

Let `A₁` be a perfect henselian valued field of characteristic `p` with an archimedean value group,
and let `L` be a finite Galois extension of `A₁`. There is an element of `L` with trace `1`, and its
`p ^ n`-th roots also have trace `1`. So for every `u ∈ A₁` with a value larger than `1` there is an
element of trace `1` whose value is at most the value of `u`
(`P0086.Tame.exists_trace_eq_one_and_valuation_le`).

We express this property by formulas and transfer it to valued fields `U` with the elementary
subfield `A₁` (`P0086.Tame.IsElementarySubfield.exists_sum_eq_one`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language IntermediateField Module Polynomial TauCeti ValuationSubring

universe w

namespace P0086.Tame

/-! ### Archimedean value groups -/

section Archimedean

variable {C Ω : Type*} [Field C] [Field Ω] [Algebra C Ω] {O : ValuationSubring Ω}
  {L : IntermediateField C Ω} [FiniteDimensional C L]

/-- **Small elements with trace `1`.** Let `C` be a perfect valued field of characteristic `p` with
an archimedean value group, and let `L` be a finite Galois extension. For every `u ∈ C` with a value
larger than `1` there is an element of `L` with trace `1` whose value is at most the value of
`u`. -/
theorem exists_trace_eq_one_and_valuation_le [IsGalois C L] (p : ℕ) [Fact p.Prime] [CharP C p]
    [PerfectField C] [MulArchimedean (O.comap (algebraMap C Ω)).ValueGroup] {u : C}
    (hu : 1 < (O.comap (algebraMap C Ω)).valuation u) :
    ∃ c : L, Algebra.trace C L c = 1 ∧ O.valuation (c : Ω) ≤ O.valuation (algebraMap C Ω u) := by
  have hu' : 1 < O.valuation (algebraMap C Ω u) := by
    have h1 : (O.comap (algebraMap C Ω)).valuation 1 < (O.comap (algebraMap C Ω)).valuation u := by
      rwa [map_one]
    rwa [O.valuation_comap_lt_iff, map_one, map_one] at h1
  obtain ⟨c₀, hc₀⟩ := Algebra.trace_surjective C L 1
  -- a power of the value of `u` is larger than the value of `c₀`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, O.valuation (c₀ : Ω) ≤ O.valuation (algebraMap C Ω u) ^ N := by
    rcases eq_or_ne c₀ 0 with rfl | h0
    · exact ⟨0, by rw [show ((0 : L) : Ω) = 0 from rfl, map_zero]; exact zero_le⟩
    obtain ⟨n, hn, a, -, ha⟩ := Valuation.exists_pow_eq_of_isAlgebraic O.valuation
      (x := (c₀ : Ω)) ((isAlgebraic_algebraMap_iff (algebraMap L Ω).injective).2
        (Algebra.IsAlgebraic.isAlgebraic (R := C) c₀)) fun h => h0 (Subtype.ext h)
    obtain ⟨N, hN⟩ := MulArchimedean.arch ((O.comap (algebraMap C Ω)).valuation a) hu
    rw [← map_pow, O.valuation_comap_le_iff, map_pow, map_pow] at hN
    refine ⟨N, (pow_le_pow_iff_left₀ zero_le zero_le hn).1 ?_⟩
    rw [ha]
    exact hN.trans (le_self_pow₀ (one_le_pow₀ hu'.le) hn)
  have hNp : N ≤ p ^ N := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  -- the root of this order
  have : PerfectField L := Algebra.IsAlgebraic.perfectField (K := C)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap C L).injective p
  obtain ⟨c, hc⟩ := (bijective_iterateFrobenius L p N).surjective c₀
  rw [iterateFrobenius_def] at hc
  refine ⟨c, ?_, ?_⟩
  · refine iterateFrobenius_inj C p N ?_
    rw [iterateFrobenius_def, map_one]
    refine (algebraMap C L).injective ?_
    rw [map_pow, trace_eq_sum_automorphisms, sum_pow_char_pow, map_one]
    simp only [← map_pow, hc]
    rw [← trace_eq_sum_automorphisms, hc₀, map_one]
  · refine (pow_le_pow_iff_left₀ zero_le zero_le (pow_ne_zero N (Fact.out : p.Prime).ne_zero)).1 ?_
    have h1 : (c : Ω) ^ p ^ N = (c₀ : Ω) := by rw [← hc]; rfl
    rw [← map_pow, h1]
    exact hN.trans (pow_le_pow_right₀ hu'.le hNp)

/-- Let `L` be a finite extension of a henselian field with the basis `θ`. Then an integral element
of `L` satisfies a monic equation with integral coefficients whose degree is the degree of `L`. We
write it as an equation for the matrices of the multiplication by the elements of the basis. -/
theorem exists_matrixPoly_leftMulMatrix_eq_zero [HenselianLocalRing (O.comap (algebraMap C Ω))]
    {m : ℕ} (θ : Basis (Fin m) C L) {z : L} (hz : (z : Ω) ∈ O) :
    ∃ a : Fin m → C, (∀ i, a i ∈ O.comap (algebraMap C Ω)) ∧
      matrixPoly (fun k => Algebra.leftMulMatrix θ (θ k)) a (θ.repr z) = 0 := by
  let V := O.comap (algebraMap C Ω)
  have hV : (O.comap (algebraMap L Ω)).comap (algebraMap C L) = V := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  have hint : IsIntegral V z := by
    rw [← mem_algebraicExtension_iff, ← (eq_algebraicExtension_iff _).2 hV]
    exact hz
  let q := minpoly V z
  have hq : q.Monic := minpoly.monic hint
  have hqm : q.natDegree ≤ m := by
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' C hint
    have h2 : (minpoly C z).natDegree = q.natDegree := by
      rw [h1, hq.natDegree_map]
    rw [← h2, ← finrank_eq_card_basis θ |>.trans (Fintype.card_fin m)]
    exact minpoly.natDegree_le z
  let f := q * X ^ (m - q.natDegree)
  have hf : f.Monic := hq.mul (monic_X_pow _)
  have hfm : f.natDegree = m := by
    rw [hq.natDegree_mul (monic_X_pow _), natDegree_X_pow]
    omega
  have hfz : aeval z f = 0 := by rw [map_mul, minpoly.aeval, zero_mul]
  refine ⟨fun i => f.coeff i, fun i => (f.coeff i).2, ?_⟩
  rw [matrixPoly_leftMulMatrix]
  have h1 : z ^ m + ∑ i : Fin m, ((f.coeff i : V) : C) • z ^ (i : ℕ) = aeval z f := by
    conv_rhs => rw [hf.as_sum, hfm, Finset.sum_range]
    simp [Algebra.smul_def]
    rfl
  rw [h1, hfz, map_zero]

end Archimedean

/-! ### Transfer to valued fields with an archimedean elementary subfield -/

/-- The existence of elements with trace `1` and small values in a finite extension is a definable
condition on the matrices of the multiplication by the elements of a basis and on the traces of
these elements. -/
theorem definable_smallTrace (m : ℕ) : ValuedFieldType.Definable.{w}
    fun F (v : (Fin m × Fin m × Fin m) ⊕ Fin m → F.carrier) => ∀ u : Unit → F.carrier,
      1 < F.ring.valuation (u ()) → ∃ z : Fin m ⊕ Fin m → F.carrier,
        ((∀ i, F.ring.valuation (z (.inr i)) ≤ 1) ∧
          u () * ∑ k, z (.inl k) * v (.inr k) = 1) ∧
            matrixPoly (fun k => Matrix.of fun i j => v (.inl (k, i, j))) (fun i => z (.inr i))
              (fun k => z (.inl k)) = 0 := by
  let σ := (((Fin m × Fin m × Fin m) ⊕ Fin m) ⊕ Unit) ⊕ (Fin m ⊕ Fin m)
  let P : MvPolynomial σ ℤ := MvPolynomial.X (.inl (.inr ())) *
    ∑ k : Fin m, MvPolynomial.X (.inr (.inl k)) * MvPolynomial.X (.inl (.inl (.inr k)))
  have h1 := UniformlyDefinableOver.forall_finite fun i : Fin m =>
    ValuedFieldType.definable_valuation_le.{w} (MvPolynomial.X (.inr (.inr i)) : MvPolynomial σ ℤ) 1
  have h2 := ValuedFieldType.definable_valuation_le.{w} (P - 1) 0
  have h3 := definable_matrixPoly.{w} (σ := σ)
    (fun k => Matrix.of fun i j : Fin m => MvPolynomial.X (.inl (.inl (.inl (k, i, j)))))
    (fun i : Fin m => MvPolynomial.X (.inr (.inr i))) (fun k => MvPolynomial.X (.inr (.inl k)))
  have h4 := ((h1.and h2).and h3).exists_tuple
  have h5 := ValuedFieldType.definable_valuation_lt.{w} 1
    (MvPolynomial.X (.inr ()) : MvPolynomial (((Fin m × Fin m × Fin m) ⊕ Fin m) ⊕ Unit) ℤ)
  refine (h5.imp h4).forall_tuple.congr fun F v => forall_congr' fun u => imp_congr ?_ <|
    exists_congr fun z => and_congr (and_congr (forall_congr' fun i => ?_) ?_) <|
      iff_of_eq (congrArg (· = 0) ?_)
  · simp
  · simp
  · rw [map_zero, map_zero, nonpos_iff_eq_zero, F.ring.valuation.zero_iff, map_sub, map_one,
      sub_eq_zero]
    simp [P]
  · congr 1
    · funext k
      ext i j
      simp
    · funext i
      simp
    · funext k
      simp

/-- The roots of a monic polynomial with integral coefficients are integral. -/
theorem valuation_le_one_of_eval_eq_zero {Ω : Type*} [Field Ω] {O : ValuationSubring Ω} {m : ℕ}
    {a : Fin m → Ω} (ha : ∀ i, O.valuation (a i) ≤ 1) {ξ : Ω}
    (h : ξ ^ m + ∑ i, a i * ξ ^ (i : ℕ) = 0) : O.valuation ξ ≤ 1 := by
  by_contra hξ
  rw [not_le] at hξ
  have h1 : O.valuation (∑ i, a i * ξ ^ (i : ℕ)) < O.valuation ξ ^ m := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ (zero_lt_one.trans hξ).ne') fun i _ => ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (ha i)).trans_lt (pow_lt_pow_right₀ hξ i.2)
  rw [← neg_eq_of_add_eq_zero_right h, Valuation.map_neg, map_pow] at h1
  exact lt_irrefl _ h1

/-- **Small elements with trace `1` in large fields.** Let `U` be a valued field of characteristic
`p`, and let `A₁` be an elementary subfield that is perfect and henselian and has an archimedean
value group. Let `L` be a finite Galois extension of `A₁` with the group `Γ`. For every `u ∈ U` with
a value larger than `1` there are elements `D τ` of the field `U(L)`, for `τ ∈ Γ`, whose sum is `1`
and whose values are at most the value of `u`, and every automorphism over `U` that induces `γ` on
`L` maps `D τ` to `D (γ τ)`. -/
theorem IsElementarySubfield.exists_sum_eq_one {U : Type w} [Field U] {W : ValuationSubring U}
    {A₁ : Subfield U} (hA : IsElementarySubfield W A₁) (p : ℕ) [Fact p.Prime] [CharP U p]
    [PerfectField A₁] [HenselianLocalRing (W.comap A₁.subtype)]
    [MulArchimedean (W.comap A₁.subtype).ValueGroup] {Ω : Type*} [Field Ω] [Algebra U Ω]
    {O : ValuationSubring Ω} (hO : O.comap (algebraMap U Ω) = W) (L : IntermediateField A₁ Ω)
    [FiniteDimensional A₁ L] [IsGalois A₁ L] {u : U} (hu : 1 < W.valuation u) :
    ∃ D : (L ≃ₐ[A₁] L) → Ω, (∀ τ, D τ ∈ adjoin U (L : Set Ω)) ∧ ∑ τ, D τ = 1 ∧
      (∀ τ, O.valuation (D τ) ≤ O.valuation (algebraMap U Ω u)) ∧
        ∀ (g : Ω ≃ₐ[U] Ω) (γ : L ≃ₐ[A₁] L), (∀ l : L, g (l : Ω) = γ l) → ∀ τ,
          g (D τ) = D (γ * τ) := by
  have hO₁ : O.comap (algebraMap A₁ Ω) = W.comap A₁.subtype := by
    rw [IsScalarTower.algebraMap_eq A₁ U Ω, ← ValuationSubring.comap_comap, hO]
    rfl
  have : HenselianLocalRing (O.comap (algebraMap A₁ Ω)) := by rw [hO₁]; infer_instance
  have : MulArchimedean (O.comap (algebraMap A₁ Ω)).ValueGroup := by rw [hO₁]; infer_instance
  have : CharP A₁ p := (RingHom.charP_iff A₁.subtype A₁.subtype.injective p).2 inferInstance
  let m := finrank A₁ L
  let θ : Basis (Fin m) A₁ L := finBasis A₁ L
  let M (k : Fin m) : Matrix (Fin m) (Fin m) A₁ := Algebra.leftMulMatrix θ (θ k)
  let v : (Fin m × Fin m × Fin m) ⊕ Fin m → A₁ :=
    Sum.elim (fun q => M q.1 q.2.1 q.2.2) fun k => Algebra.trace A₁ L (θ k)
  -- the condition for the archimedean field
  have h1 := (hA.definable_iff (definable_smallTrace.{w} m) v).1 fun u hu => by
    have hu₁ : 1 < (O.comap (algebraMap A₁ Ω)).valuation (u ()) := by rw [hO₁]; exact hu
    obtain ⟨c, hc, hcu⟩ := exists_trace_eq_one_and_valuation_le (L := L) p hu₁
    have hu0 : (u () : A₁) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu₁
      exact not_lt_zero hu₁
    let z : L := (u ())⁻¹ • c
    have hz : (z : Ω) ∈ O := by
      rw [← O.valuation_le_one_iff]
      have h2 : (z : Ω) = (algebraMap A₁ Ω (u ()))⁻¹ * c := by
        rw [← map_inv₀]
        exact Algebra.smul_def _ _
      have h3 : O.valuation (algebraMap A₁ Ω (u ())) ≠ 0 :=
        O.valuation.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hu0)
      rw [h2, map_mul, map_inv₀]
      exact (inv_mul_le_one₀ (pos_iff_ne_zero.2 h3)).2 hcu
    obtain ⟨a, ha, haz⟩ := exists_matrixPoly_leftMulMatrix_eq_zero θ hz
    refine ⟨Sum.elim (θ.repr z) a, ⟨fun i => ?_, ?_⟩, haz⟩
    · have h2 := ha i
      rw [hO₁] at h2
      exact (ValuationSubring.valuation_le_one_iff _ _).2 h2
    · have h2 : Algebra.trace A₁ L z = ∑ k, θ.repr z k * Algebra.trace A₁ L (θ k) := by
        conv_lhs => rw [← θ.sum_repr z, map_sum]
        exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
      have h3 : u () * Algebra.trace A₁ L z = 1 := by
        rw [map_smul, hc, smul_eq_mul, mul_one, mul_inv_cancel₀ hu0]
      rw [h2] at h3
      exact h3
  -- the elements in the algebraic closure
  obtain ⟨z, ⟨hz, hzu⟩, hzM⟩ := h1 (fun _ => u) hu
  have hal (x : A₁) : algebraMap U Ω (x : U) = algebraMap A₁ Ω x :=
    (IsScalarTower.algebraMap_apply A₁ U Ω x).symm
  let ξ (τ : L ≃ₐ[A₁] L) : Ω := ∑ k, algebraMap U Ω (z (.inl k)) * (τ (θ k) : L)
  refine ⟨fun τ => algebraMap U Ω u * ξ τ, fun τ => ?_, ?_, fun τ => ?_, fun g γ hg τ => ?_⟩
  · refine mul_mem (_root_.algebraMap_mem _ _) (sum_mem fun k _ => mul_mem ?_ ?_)
    · exact _root_.algebraMap_mem _ _
    · exact subset_adjoin U _ (τ (θ k)).2
  · rw [← Finset.mul_sum, Finset.sum_comm]
    have h2 (k : Fin m) : ∑ τ : L ≃ₐ[A₁] L, algebraMap U Ω (z (.inl k)) * ((τ (θ k) : L) : Ω) =
        algebraMap U Ω (z (.inl k) * (Algebra.trace A₁ L (θ k) : A₁)) := by
      rw [← Finset.mul_sum, map_mul, hal]
      congr 1
      have h3 := congrArg (algebraMap L Ω) (trace_eq_sum_automorphisms (K := A₁) (θ k))
      rw [map_sum, ← IsScalarTower.algebraMap_apply] at h3
      exact h3.symm
    rw [Finset.sum_congr rfl fun k _ => h2 k, ← map_sum, ← map_mul]
    exact (congrArg (algebraMap U Ω) hzu).trans (map_one _)
  · have h2 : O.valuation (ξ τ) ≤ 1 := by
      refine valuation_le_one_of_eval_eq_zero (a := fun i => algebraMap U Ω (z (.inr i)))
        (fun i => ?_) ?_
      · have h3 : z (.inr i) ∈ O.comap (algebraMap U Ω) := by
          rw [hO]
          exact (W.valuation_le_one_iff _).1 (hz i)
        exact (O.valuation_le_one_iff _).2 h3
      · have hm : 0 < m := finrank_pos
        refine eval_eq_zero_of_matrixPoly_eq_zero (v := fun j => ((τ (θ j) : L) : Ω)) ?_
          (l := fun k => ((τ (θ k) : L) : Ω)) (fun k => ?_) hzM
        · intro h0
          have h3 : ((τ (θ ⟨0, hm⟩) : L) : Ω) = 0 := congrFun h0 ⟨0, hm⟩
          have h4 : τ (θ ⟨0, hm⟩) = 0 := Subtype.ext h3
          exact θ.ne_zero ⟨0, hm⟩ ((map_eq_zero τ).1 h4)
        · funext j
          have h3 : θ k * θ j = ∑ i, M k i j • θ i := by
            conv_lhs => rw [← θ.sum_repr (θ k * θ j)]
            exact Finset.sum_congr rfl fun i _ => by
              rw [show M k i j = _ from Algebra.leftMulMatrix_eq_repr_mul θ (θ k) i j]
          have h4 := congrArg (fun y : L => ((τ y : L) : Ω)) h3
          simp only [map_mul, map_sum, map_smul] at h4
          refine Eq.trans ?_ (h4.symm.trans rfl)
          rw [Matrix.vecMul, dotProduct, IntermediateField.coe_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm]
          refine Eq.trans ?_ (Algebra.smul_def (M k i j) ((τ (θ i) : L) : Ω)).symm
          exact congrArg (· * _) (hal _)
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le h2
  · rw [map_mul, g.commutes, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, g.commutes, hg]
    rfl

end P0086.Tame
