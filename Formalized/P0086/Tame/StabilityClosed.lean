module

public import Formalized.P0086.Tame.Count
public import Formalized.P0086.Tame.Newton
import Mathlib.Algebra.BigOperators.Field
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.SetTheory.Cardinal.Subfield

/-!
# P0086: finite extensions of a rational function field over an algebraically closed field

Let `C` be an algebraically closed field, let `N` be a finite normal extension of `C(t)`, and let
`v` be a valuation on `N` such that `t` is value transcendental over `C`. Let `e` be the index of
the value group of `C(t)` in the value group of `N`, and let `g` be the number of conjugates of `v`.
We show that `[N : C(t)] ≤ g * e` (`ValuationSubring.finrank_le_card_mul_of_isValueTranscendental`).

This is a case of the generalized stability theorem. For the proof we look at the space of all
combinations of a basis of `N` with polynomials of degree at most `d` as coefficients. Its dimension
over `C` is `[N : C(t)] * (d + 1)`. On the other hand the count of values
(`ValuationSubring.card_le_mul_add_one`) shows that the dimension is at most
`g * (e * (d + c) + 1)` with a constant `c`.
-/

@[expose] public section

open IsLocalRing Module Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace ValuationSubring

/-- Being algebraically closed is invariant under isomorphisms. -/
theorem isAlgClosed_of_ringEquiv {k k' : Type*} [Field k] [Field k'] [IsAlgClosed k]
    (e : k ≃+* k') : IsAlgClosed k' := by
  refine IsAlgClosed.of_exists_root _ fun p _ hirr => ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map (e.symm : k' →+* k)) (by
    rw [degree_map]
    exact (degree_pos_of_irreducible hirr).ne')
  refine ⟨e x, e.symm.injective ?_⟩
  rw [map_zero, ← hx, eval_map]
  have h1 := hom_eval₂ p (RingHom.id k') (e.symm : k' →+* k) (e x)
  rw [RingHom.comp_id, eval₂_id] at h1
  refine h1.trans ?_
  congr 1
  exact e.symm_apply_apply x

section Countable

/-- A finite set in an algebraically closed field lies in a countable algebraically closed
subfield. -/
theorem exists_countable_isAlgClosed_subfield {C : Type*} [Field C] [IsAlgClosed C] {S : Set C}
    (hS : S.Countable) : ∃ C₀ : Subfield C, S ⊆ C₀ ∧ Countable C₀ ∧ IsAlgClosed C₀ := by
  let P := Subfield.closure S
  have hP : Countable P := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max S).trans
      (max_le (Cardinal.mk_le_aleph0_iff.2 hS) le_rfl)
  let L := algebraicClosure P C
  have hL : IsAlgClosed L := IsAlgClosure.isAlgClosed (K := algebraicClosure P C) P
  refine ⟨L.toSubfield, fun x hx => ?_, ?_, hL⟩
  · exact L.algebraMap_mem ⟨x, Subfield.subset_closure hx⟩
  · change Countable L
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Algebra.IsAlgebraic.cardinalMk_le_max P L).trans
      (max_le (Cardinal.mk_le_aleph0_iff.2 hP) le_rfl)

variable {C N : Type*} [Field C] [Field N] [Algebra C N] {t : N}

/-- An element that is algebraic over `C(t)` is algebraic over `C'(t)` for all subfields `C'` of `C`
that contain a suitable finite set. -/
theorem exists_finite_isAlgebraic {y : N} (hy : IsAlgebraic C⟮t⟯ y) :
    ∃ S : Set C, S.Finite ∧ ∀ C' : Subfield C, S ⊆ C' →
      IsAlgebraic (C'.map (algebraMap C N))⟮t⟯ y := by
  obtain ⟨p, hp0, hp⟩ := hy
  choose P Q hPQ using fun i => (mem_adjoin_simple_iff C (p.coeff i : N)).1 (p.coeff i).2
  refine ⟨⋃ i ∈ p.support, ((P i).coeffs ∪ (Q i).coeffs : Set C),
    p.support.finite_toSet.biUnion fun i _ => (Finset.finite_toSet _).union (Finset.finite_toSet _),
    fun C' hC' => ?_⟩
  let F := (C'.map (algebraMap C N))⟮t⟯
  -- values of polynomials with coefficients in `C'`
  have haeval (R : C[X]) (hR : (R.coeffs : Set C) ⊆ C') : aeval t R ∈ F := by
    rw [aeval_eq_sum_range]
    refine F.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    refine F.mul_mem ?_ (by exact_mod_cast F.pow_mem (mem_adjoin_simple_self _ t) i)
    refine F.algebraMap_mem ⟨_, R.coeff i, ?_, rfl⟩
    by_cases h0 : R.coeff i = 0
    · rw [h0]
      exact C'.zero_mem
    · exact hR (coeff_mem_coeffs h0)
  have hcoeff (i : ℕ) : (p.coeff i : N) ∈ F := by
    by_cases h0 : p.coeff i = 0
    · rw [h0]
      exact F.zero_mem
    · have h1 : ((P i).coeffs ∪ (Q i).coeffs : Set C) ⊆ C' :=
        (Set.subset_biUnion_of_mem (u := fun i => ((P i).coeffs ∪ (Q i).coeffs : Set C))
          (mem_support_iff.2 h0)).trans hC'
      rw [hPQ]
      exact F.div_mem (haeval _ (Set.subset_union_left.trans h1))
        (haeval _ (Set.subset_union_right.trans h1))
  obtain ⟨q, hq⟩ := (lifts_iff_coeff_lifts (f := algebraMap F N)
    (p.map (algebraMap C⟮t⟯ N))).2 fun i => ⟨⟨_, hcoeff i⟩, by rw [coeff_map]; rfl⟩
  have hq' : q.map (algebraMap F N) = p.map (algebraMap C⟮t⟯ N) := hq
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero, eq_comm, Polynomial.map_eq_zero] at hq'
    exact hp0 hq'
  · rw [← eval_map_algebraMap, hq', eval_map_algebraMap, hp]

end Countable

section Integral

variable {C N : Type*} [Field C] [Field N] [Algebra C N] {t : N}

/-- A polynomial in `t` divided by a power of `t` that is at least its degree is a polynomial in
`t⁻¹`. -/
theorem aeval_mul_inv_pow_mem (ht0 : t ≠ 0) (P : C[X]) {k : ℕ} (hk : P.natDegree ≤ k) :
    aeval t P * t⁻¹ ^ k ∈ Algebra.adjoin C {t⁻¹} := by
  rw [aeval_eq_sum_range, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun i hi => ?_
  have hik : i ≤ k := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hk
  have h1 : P.coeff i • t ^ i * t⁻¹ ^ k = P.coeff i • t⁻¹ ^ (k - i) := by
    rw [smul_mul_assoc]
    congr 1
    conv_lhs => rw [← Nat.sub_add_cancel hik, pow_add, inv_pow _ i]
    field_simp
  rw [h1]
  exact Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton C _) _) _

/-- An element that is integral over `C[t]` becomes integral over `C[t⁻¹]` after division by a
power of `t`. -/
theorem exists_isIntegral_div_pow (ht0 : t ≠ 0) {y : N}
    (hy : IsIntegral (Algebra.adjoin C {t}) y) :
    ∃ c : ℕ, ∀ c' ≥ c, IsIntegral (Algebra.adjoin C {t⁻¹}) (y / t ^ c') := by
  obtain ⟨p, hp, hpy⟩ := hy
  have hcoeff (i : ℕ) : ∃ P : C[X], aeval t P = (p.coeff i : N) := by
    have h1 : (p.coeff i : N) ∈ (aeval (R := C) t).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact (p.coeff i).2
    exact h1
  choose P hP using hcoeff
  refine ⟨(Finset.range p.natDegree).sup fun i => (P i).natDegree, fun c hc => ?_⟩
  let r : N[X] := p.map (algebraMap (Algebra.adjoin C {t}) N)
  have hr : r.Monic := hp.map _
  have hrdeg : r.natDegree = p.natDegree := hp.natDegree_map _
  have hlift : r.scaleRoots (t⁻¹ ^ c) ∈ lifts (algebraMap (Algebra.adjoin C {t⁻¹}) N) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots, hrdeg, coeff_map]
    rcases lt_trichotomy i p.natDegree with hi | rfl | hi
    · refine ⟨⟨aeval t (P i) * t⁻¹ ^ (c * (p.natDegree - i)),
        aeval_mul_inv_pow_mem ht0 _ ?_⟩, ?_⟩
      · refine ((Finset.le_sup (f := fun i => (P i).natDegree)
          (Finset.mem_range.2 hi)).trans hc).trans ?_
        exact Nat.le_mul_of_pos_right c (Nat.sub_pos_of_lt hi)
      · change aeval t (P i) * _ = _
        rw [hP, ← pow_mul]
        rfl
    · refine ⟨1, ?_⟩
      rw [Nat.sub_self, pow_zero, mul_one, hp.coeff_natDegree, map_one, map_one]
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt hi, map_zero, map_zero, zero_mul]⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift
    ((monic_scaleRoots_iff _).2 hr)
  refine ⟨q, hqm, ?_⟩
  rw [← eval_map, hq, div_eq_inv_mul, ← inv_pow]
  have h1 : eval₂ (RingHom.id N) y r = 0 := by
    rw [eval₂_id, eval_map]
    exact hpy
  exact scaleRoots_eval₂_eq_zero (RingHom.id N) h1

end Integral

variable {C N : Type*} [Field C] [Field N] [Algebra C N] {V : ValuationSubring N} {t : N}
  [FiniteDimensional C⟮t⟯ N] [Normal C⟮t⟯ N]

/-- The exponent of the `e`-th power of the greatest value of a conjugate of `y` lies between `0`
and `e * D` if `y` is integral over `C[t]` and `y / t ^ D` is integral over `C[t⁻¹]`. -/
theorem IsValueTranscendental.exists_hasExponent_le (ht : V.IsValueTranscendental C t) {e : ℕ}
    (hexp : ∀ y : N, y ≠ 0 → ∃ s : ℤ, V.HasExponent C t (V.valuation y ^ e) s) {y : N}
    (hy0 : y ≠ 0) {D : ℕ} (h0 : IsIntegral (Algebra.adjoin C {t}) y)
    (hD : IsIntegral (Algebra.adjoin C {t⁻¹}) (y / t ^ D)) {σ₀ : N ≃ₐ[C⟮t⟯] N}
    (hmax : ∀ σ : N ≃ₐ[C⟮t⟯] N, V.valuation (σ y) ≤ V.valuation (σ₀ y)) :
    ∃ s : ℕ, s ≤ e * D ∧ V.HasExponent C t (V.valuation (σ₀ y) ^ e) s := by
  obtain ⟨K, hK, s, hs, hKs⟩ := ht.exists_hasExponent_of_isIntegral hy0 h0 hD hmax
  obtain ⟨r, hr⟩ := hexp (σ₀ y) ((map_ne_zero_iff σ₀ σ₀.injective).2 hy0)
  have h1 := hKs.pow e
  have h2 := hr.pow K
  rw [← pow_mul, mul_comm K e, pow_mul] at h1
  have h3 : r * K = s * e := h2.unique ht h1
  have hK' : (0 : ℤ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have h4 : 0 ≤ r := by
    by_contra! h4
    have h5 : r * K < 0 := mul_neg_of_neg_of_pos h4 hK'
    rw [h3] at h5
    exact absurd h5 (not_lt.2 (by positivity))
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h4
  refine ⟨m, ?_, hr⟩
  have h5 : m * K ≤ e * D * K := by
    have h6 : m * K = s * e := by exact_mod_cast h3
    rw [h6]
    calc s * e ≤ K * D * e := Nat.mul_le_mul_right e hs
      _ = e * D * K := by ring
  exact Nat.le_of_mul_le_mul_right h5 (Nat.pos_of_ne_zero hK)

/-- **Stability over an algebraically closed field, for a value transcendental element.** Let the
`e`-th powers of the values of `N` be values of `C(t)`, and let `J` be a set of automorphisms such
that every valuation `v ∘ σ` is equal to one with an automorphism in `J`. Then
`[N : C(t)] ≤ |J| * e`. -/
theorem finrank_le_card_mul_of_isValueTranscendental [IsAlgClosed C]
    (ht : V.IsValueTranscendental C t) {e : ℕ} (he : e ≠ 0)
    (hexp : ∀ y : N, y ≠ 0 → ∃ s : ℤ, V.HasExponent C t (V.valuation y ^ e) s)
    {J : Finset (N ≃ₐ[C⟮t⟯] N)}
    (hJ : ∀ σ : N ≃ₐ[C⟮t⟯] N, ∃ τ ∈ J, ∀ x, V.valuation (σ x) = V.valuation (τ x)) :
    finrank C⟮t⟯ N ≤ J.card * e := by
  classical
  have ht0 := ht.ne_zero
  let F := C⟮t⟯
  let Γ := N ≃ₐ[F] N
  let _ : Fintype Γ := AlgEquiv.fintype F N
  -- a basis of integral elements
  obtain ⟨w, hwint, hw⟩ : ∃ w : Fin (finrank F N) → N,
      (∀ l, IsIntegral (Algebra.adjoin C {t}) (w l)) ∧ LinearIndependent F w := by
    let b := finBasis F N
    obtain ⟨a, ha0, ha⟩ := exists_integral_multiples (Algebra.adjoin C {t}) F
      (Finset.univ.image b)
    refine ⟨fun l => a • b l, fun l => ha _ (Finset.mem_image_of_mem b (Finset.mem_univ l)), ?_⟩
    have ha0' : (algebraMap (Algebra.adjoin C {t}) F a) ≠ 0 := by
      intro h
      exact ha0 (FaithfulSMul.algebraMap_injective (Algebra.adjoin C {t}) F
        (h.trans (map_zero _).symm))
    exact b.linearIndependent.units_smul fun _ => Units.mk0 _ ha0'
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ l, IsIntegral (Algebra.adjoin C {t⁻¹}) (w l / t ^ c) := by
    choose c hc using fun l => exists_isIntegral_div_pow ht0 (hwint l)
    exact ⟨Finset.univ.sup c, fun l => hc l _ (Finset.le_sup (Finset.mem_univ l))⟩
  -- a countable field over which the conjugates of the basis are algebraic
  choose S hSfin hS using fun q : Γ × Fin (finrank F N) =>
    exists_finite_isAlgebraic (C := C) (t := t) (y := q.1 (w q.2))
      (Algebra.IsAlgebraic.isAlgebraic (R := F) _)
  obtain ⟨C', hSC', hcount, hclosed⟩ := exists_countable_isAlgClosed_subfield
    (S := ⋃ q, S q) (Set.countable_iUnion fun q => (hSfin q).countable)
  let C₀ : Subfield N := C'.map (algebraMap C N)
  have hC₀count : Countable C₀ := by
    refine Function.Surjective.countable
      (f := fun c : C' => (⟨algebraMap C N c, c, c.2, rfl⟩ : C₀)) ?_
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hC₀closed : IsAlgClosed C₀ := by
    let f : C' →+* C₀ := (algebraMap C N).restrict C' C₀ fun x hx => ⟨x, hx, rfl⟩
    refine isAlgClosed_of_ringEquiv (RingEquiv.ofBijective f ⟨f.injective, ?_⟩)
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  -- the count for polynomials of degree at most `d`
  have key (d : ℕ) : (d + 1) * finrank F N ≤ J.card * (e * (d + c) + 1) := by
    let u (q : Fin (d + 1) × Fin (finrank F N)) : N := t ^ (q.1 : ℕ) * w q.2
    have huC : LinearIndependent C u := by
      have h1 : LinearIndependent C fun i : Fin (d + 1) => (AdjoinSimple.gen C t) ^ (i : ℕ) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h2 : aeval t (∑ i : Fin (d + 1), Polynomial.C (g i) * X ^ (i : ℕ)) = 0 := by
          have h3 := congrArg (algebraMap F N) hg
          rw [map_sum, map_zero] at h3
          rw [map_sum, ← h3]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, map_mul, map_pow]
          rfl
        have h4 := congrArg (fun P => P.coeff (i : ℕ)) (transcendental_iff.1 ht.transcendental _ h2)
        simpa [Polynomial.coeff_sum, coeff_X_pow, Fin.val_inj] using h4
      exact linearIndependent_smul h1 hw
    have hu : LinearIndependent C₀ u := by
      rw [Fintype.linearIndependent_iff]
      intro g hg q
      choose g' hg' hgg using fun q => (g q).2
      have h1 : ∑ q, g' q • u q = 0 := by
        rw [← hg]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, hgg]
        rfl
      refine Subtype.ext ?_
      rw [← hgg, Fintype.linearIndependent_iff.1 huC g' h1 q, map_zero]
      rfl
    have hσt (σ : Γ) : σ t = t := σ.commutes (AdjoinSimple.gen C t)
    have h1 := card_le_mul_add_one (V := V) (C₀ := C₀) (t := t) (u := u) (e := e)
      (S := e * (d + c)) (σ := fun σ : Γ => (σ : N ≃+* N)) (J := J)
      (fun _ h => by obtain ⟨x, _, rfl⟩ := h; exact ⟨x, rfl⟩) ht ?_ ?_ hu he ?_ hJ
    · rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1
    · rintro σ _ ⟨x, -, rfl⟩
      exact σ.commutes (algebraMap C F x)
    · intro σ q
      have h2 : (σ : N ≃+* N) (u q) = t ^ (q.1 : ℕ) * σ (w q.2) := by
        change σ (t ^ (q.1 : ℕ) * w q.2) = _
        rw [map_mul, map_pow, hσt]
      rw [h2]
      refine IsAlgebraic.mul ?_ (hS (σ, q.2) C' ((Set.subset_iUnion S _).trans hSC'))
      exact (isAlgebraic_algebraMap (AdjoinSimple.gen C₀ t)).pow _
    · intro y hy hy0 σ₀ hmax
      obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun C₀).1 hy
      refine ht.exists_hasExponent_le hexp hy0 ?_ ?_ hmax
      · refine IsIntegral.sum _ fun q _ => ?_
        obtain ⟨x, -, hx⟩ := (g q).2
        rw [Algebra.smul_def, show algebraMap C₀ N (g q) = algebraMap C N x from hx.symm]
        refine IsIntegral.mul ?_ (IsIntegral.mul ?_ (hwint q.2))
        · exact isIntegral_algebraMap (x := algebraMap C (Algebra.adjoin C {t}) x)
        · exact (isIntegral_algebraMap
            (x := (⟨t, Algebra.self_mem_adjoin_singleton C t⟩ : Algebra.adjoin C {t}))).pow _
      · rw [Finset.sum_div]
        refine IsIntegral.sum _ fun q _ => ?_
        obtain ⟨x, -, hx⟩ := (g q).2
        have hq : (q.1 : ℕ) ≤ d := Nat.lt_succ_iff.1 q.1.2
        have h2 : g q • u q / t ^ (d + c) =
            algebraMap C N x * (t⁻¹ ^ (d - q.1) * (w q.2 / t ^ c)) := by
          have h3 : t ^ (d + c) = t ^ (q.1 : ℕ) * t ^ (d - q.1) * t ^ c := by
            rw [← pow_add, ← pow_add]
            congr 2
            omega
          rw [Algebra.smul_def, show algebraMap C₀ N (g q) = algebraMap C N x from hx.symm, h3,
            show u q = t ^ (q.1 : ℕ) * w q.2 from rfl, inv_pow]
          field_simp
        rw [h2]
        refine IsIntegral.mul ?_ (IsIntegral.mul ?_ (hc q.2))
        · exact isIntegral_algebraMap (x := algebraMap C (Algebra.adjoin C {t⁻¹}) x)
        · exact (isIntegral_algebraMap
            (x := (⟨t⁻¹, Algebra.self_mem_adjoin_singleton C t⁻¹⟩ : Algebra.adjoin C {t⁻¹}))).pow _
  by_contra! hlt
  have h1 := key (J.card * (e * c + 1))
  have h2 := Nat.mul_le_mul_left (J.card * (e * c + 1) + 1) (Nat.succ_le_of_lt hlt)
  nlinarith [h1.trans' h2]

end ValuationSubring
