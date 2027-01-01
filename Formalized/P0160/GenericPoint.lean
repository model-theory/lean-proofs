module

public import Formalized.P0160.Bivariate
public import Formalized.P0160.Positions
public import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Generic points of plane curves over algebraically closed fields

Let `T` be an algebraically closed field, and let `t`, `z` be elements of a larger field such that
`z` is integral over `T[t]`. Let `B` be a subring of the larger field that contains `T`, and suppose
that `t` is transcendental over `B`. Then elements of `T[t, z]` that are linearly independent over
`T` are linearly independent over `B` (`P0160.linearIndependent_of_transcendental`). In other words,
a curve over an algebraically closed field remains irreducible over every larger field. The proof
uses that the ring `T[t, z] ⊗ B` is a domain.

If the monomials `t ^ a * z ^ b`, for `b < D`, are linearly independent over a field and the point
`(t, z)` is a zero of a polynomial `G` that is monic of degree `D` in the second variable, then the
ideal `(G)` is prime, and it consists of the polynomials that vanish at the point
(`P0160.aeval_eq_zero_iff_mem_span`, `P0160.isPrime_span`).
-/

@[expose] public section

open MvPolynomial Function TensorProduct

namespace P0160

section Independence

variable {T 𝔽 : Type*} [Field T] [IsAlgClosed T] [Field 𝔽] [Algebra T 𝔽]

omit [IsAlgClosed T] in
/-- Every element of `T[t, z] ⊗ B` is integral over a subring whose elements are polynomials in
`t ⊗ 1` with coefficients `1 ⊗ b`. -/
theorem exists_isIntegral_tensor (B : Subalgebra T 𝔽) {t z : 𝔽}
    (hz : IsIntegral (Algebra.adjoin T {t}) z) :
    ∃ 𝓑 : Subalgebra T (Algebra.adjoin T {t, z} ⊗[T] B),
      (∀ β : Algebra.adjoin T {t, z} ⊗[T] B, IsIntegral 𝓑 β) ∧ ∀ c ∈ 𝓑, ∃ p : Polynomial B,
        Polynomial.eval₂ (Algebra.TensorProduct.includeRight :
          B →ₐ[T] Algebra.adjoin T {t, z} ⊗[T] B).toRingHom
          ((⟨t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : Algebra.adjoin T {t, z}) ⊗ₜ[T]
            (1 : B)) p = c := by
  set A := Algebra.adjoin T {t, z}
  set t' : A := ⟨t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  set 𝓑 := Algebra.adjoin T (insert (t' ⊗ₜ[T] (1 : B)) (Set.range fun b : B => (1 : A) ⊗ₜ[T] b))
  have hmem {c : A ⊗[T] B} (hc : c ∈ 𝓑) : IsIntegral 𝓑 c :=
    isIntegral_algebraMap (R := 𝓑) (A := A ⊗[T] B) (x := ⟨c, hc⟩)
  have hsub : ({t} : Set 𝔽) ⊆ {t, z} := Set.singleton_subset_iff.2 (Set.mem_insert _ _)
  -- elements of `T[t]`
  have h1 : ∀ c : 𝔽, ∀ hc : c ∈ Algebra.adjoin T {t},
      (⟨c, Algebra.adjoin_mono hsub hc⟩ : A) ⊗ₜ[T] (1 : B) ∈ 𝓑 := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem c hc =>
      obtain rfl := Set.mem_singleton_iff.1 hc
      exact Algebra.subset_adjoin (Set.mem_insert _ _)
    | algebraMap r =>
      have : ((⟨algebraMap T 𝔽 r, Algebra.adjoin_mono hsub
          (Subalgebra.algebraMap_mem _ r)⟩ : A) ⊗ₜ[T] (1 : B)) = algebraMap T (A ⊗[T] B) r := rfl
      rw [this]
      exact Subalgebra.algebraMap_mem _ r
    | add c d _ _ hc hd =>
      have := add_mem hc hd
      rwa [← TensorProduct.add_tmul] at this
    | mul c d _ _ hc hd =>
      have := mul_mem hc hd
      rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at this
  let ψ : Algebra.adjoin T {t} →+* 𝓑 :=
    { toFun := fun c => ⟨_, h1 c c.2⟩
      map_one' := rfl
      map_zero' := Subtype.ext (TensorProduct.zero_tmul _ _)
      map_add' := fun c d => Subtype.ext (TensorProduct.add_tmul
        (⟨c, Algebra.adjoin_mono hsub c.2⟩ : A) (⟨d, Algebra.adjoin_mono hsub d.2⟩ : A) (1 : B))
      map_mul' := fun c d => Subtype.ext (by
        change _ = (_ ⊗ₜ[T] (1 : B)) * (_ ⊗ₜ[T] (1 : B))
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rfl) }
  -- the element `z`
  have h2 : IsIntegral 𝓑 ((⟨z, Algebra.subset_adjoin (by simp)⟩ : A) ⊗ₜ[T] (1 : B)) := by
    obtain ⟨p, hp, hpz⟩ := hz
    refine ⟨p.map ψ, hp.map ψ, ?_⟩
    rw [Polynomial.eval₂_map]
    let j : A →+* A ⊗[T] B := (Algebra.TensorProduct.includeLeft : A →ₐ[T] A ⊗[T] B).toRingHom
    let i : Algebra.adjoin T {t} →+* A :=
      (Subalgebra.inclusion (Algebra.adjoin_mono hsub :
        Algebra.adjoin T {t} ≤ Algebra.adjoin T {t, z})).toRingHom
    have h3 : (algebraMap 𝓑 (A ⊗[T] B)).comp ψ = j.comp i := RingHom.ext fun c => rfl
    rw [h3]
    have h4 : Polynomial.eval₂ i (⟨z, Algebra.subset_adjoin (by simp)⟩ : A) p = 0 := by
      refine Subtype.val_injective ?_
      have h5 := Polynomial.hom_eval₂ p i A.val.toRingHom ⟨z, Algebra.subset_adjoin (by simp)⟩
      exact h5.trans hpz
    have h6 := Polynomial.hom_eval₂ p i j ⟨z, Algebra.subset_adjoin (by simp)⟩
    rw [h4, map_zero] at h6
    exact h6.symm
  have h7 : ∀ c : 𝔽, ∀ hc : c ∈ A, IsIntegral 𝓑 ((⟨c, hc⟩ : A) ⊗ₜ[T] (1 : B)) := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem c hc =>
      rcases hc with rfl | hc
      · exact hmem (Algebra.subset_adjoin (Set.mem_insert _ _))
      · obtain rfl := Set.mem_singleton_iff.1 hc
        exact h2
    | algebraMap r => exact hmem (Subalgebra.algebraMap_mem 𝓑 r)
    | add c d _ _ hc hd =>
      have := hc.add hd
      rwa [← TensorProduct.add_tmul] at this
    | mul c d _ _ hc hd =>
      have := hc.mul hd
      rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at this
  refine ⟨𝓑, fun β => ?_, fun c hc => ?_⟩
  swap
  · induction hc using Algebra.adjoin_induction with
    | mem c hc =>
      rcases hc with rfl | ⟨b, rfl⟩
      · exact ⟨Polynomial.X, Polynomial.eval₂_X _ _⟩
      · exact ⟨Polynomial.C b, Polynomial.eval₂_C _ _⟩
    | algebraMap r =>
      refine ⟨Polynomial.C (algebraMap T B r), ?_⟩
      rw [Polynomial.eval₂_C]
      exact (Algebra.TensorProduct.includeRight : B →ₐ[T] A ⊗[T] B).commutes r
    | add c d _ _ hc hd =>
      obtain ⟨p, rfl⟩ := hc
      obtain ⟨p', rfl⟩ := hd
      exact ⟨p + p', Polynomial.eval₂_add _ _⟩
    | mul c d _ _ hc hd =>
      obtain ⟨p, rfl⟩ := hc
      obtain ⟨p', rfl⟩ := hd
      exact ⟨p * p', Polynomial.eval₂_mul _ _⟩
  induction β with
  | tmul c b =>
    have h8 : c ⊗ₜ[T] b = (c ⊗ₜ[T] (1 : B)) * ((1 : A) ⊗ₜ[T] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [h8]
    exact (h7 c c.2).mul (hmem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨b, rfl⟩)))
  | add c d hc hd => exact hc.add hd

/-- Elements of `T[t, z]` that are linearly independent over the algebraically closed field `T` are
linearly independent over every ring `B` over which `t` is transcendental. -/
theorem linearIndependent_of_transcendental (B : Subalgebra T 𝔽) {t z : 𝔽}
    (ht : Transcendental B t) (hz : IsIntegral (Algebra.adjoin T {t}) z) {ι : Type*}
    {v : ι → 𝔽} (hv : ∀ i, v i ∈ Algebra.adjoin T {t, z}) (hli : LinearIndependent T v) :
    LinearIndependent B v := by
  set A := Algebra.adjoin T {t, z} with hA
  have hinj : Injective (A.mulMap B) := by
    rw [injective_iff_map_eq_zero]
    intro β hβ
    by_contra hβ0
    obtain ⟨𝓑, hint, h3⟩ := exists_isIntegral_tensor B hz
    -- a nonzero multiple of `β` is a polynomial in `t` with coefficients in `B`
    obtain ⟨γ, -, c, hc0, hc⟩ := (hint β).isAlgebraic.exists_ne_zero_eq_adjoin_mul
      (mem_nonZeroDivisors_of_ne_zero hβ0)
    have h1 : A.mulMap B (c : A ⊗[T] B) = 0 := by
      change β * γ = (c : A ⊗[T] B) at hc
      rw [← hc, map_mul, hβ, zero_mul]
    obtain ⟨p, hp⟩ := h3 _ c.2
    have h4 : Polynomial.aeval t p = 0 := by
      rw [← hp] at h1
      have h5 := Polynomial.hom_eval₂ p
        (Algebra.TensorProduct.includeRight : B →ₐ[T] A ⊗[T] B).toRingHom (A.mulMap B).toRingHom
        ((⟨t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : A) ⊗ₜ[T] (1 : B))
      have h6 : (A.mulMap B).toRingHom.comp
          (Algebra.TensorProduct.includeRight : B →ₐ[T] A ⊗[T] B).toRingHom = algebraMap B 𝔽 :=
        RingHom.ext fun b => by
          change A.mulMap B ((1 : A) ⊗ₜ[T] b) = b
          rw [Subalgebra.mulMap_tmul, OneMemClass.coe_one, one_mul]
      have h7 : (A.mulMap B).toRingHom
          ((⟨t, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : A) ⊗ₜ[T] (1 : B)) = t := by
        change A.mulMap B _ = t
        rw [Subalgebra.mulMap_tmul, OneMemClass.coe_one, mul_one]
      rw [h6, h7] at h5
      rw [Polynomial.aeval_def, ← h5]
      exact h1
    have h8 : p = 0 := by
      by_contra h9
      exact ht ⟨p, h9, h4⟩
    refine hc0 (Subtype.ext ?_)
    rw [← hp, h8, Polynomial.eval₂_zero]
    rfl
  have h := (Subalgebra.linearDisjoint_iff_injective.2 hinj).linearIndependent_left_of_flat
    (a := fun i => (⟨v i, hv i⟩ : A)) (LinearIndependent.of_comp A.val.toLinearMap hli)
  exact h

end Independence

section Prime

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {G : MvPolynomial (Fin 2) k} {D : ℕ}

/-- If the monomials `x 0 ^ a * x 1 ^ b` with `b < D` are linearly independent, and if `x` is a zero
of `G`, then a polynomial vanishes at `x` if and only if it is a multiple of `G`. -/
theorem aeval_eq_zero_iff_mem_span
    (hm : ((Polynomial.Bivariate.equivMvPolynomial k).symm G).Monic)
    (hd : ((Polynomial.Bivariate.equivMvPolynomial k).symm G).natDegree = D) {x : Fin 2 → L}
    (hx : aeval x G = 0)
    (hli : LinearIndependent k fun ν : ℕ × Fin D => x 0 ^ ν.1 * x 1 ^ (ν.2 : ℕ))
    (Φ : MvPolynomial (Fin 2) k) : aeval x Φ = 0 ↔ Φ ∈ Ideal.span {G} := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  swap
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
    rw [map_mul, hx, mul_zero]
  set g := (Polynomial.Bivariate.equivMvPolynomial k).symm G
  set φ := (Polynomial.Bivariate.equivMvPolynomial k).symm Φ with hφ
  have hDpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · have h1 := Polynomial.eq_one_of_monic_natDegree_zero hm (hd.trans h0)
      have h2 : G = 1 := by
        have h3 := congrArg (Polynomial.Bivariate.equivMvPolynomial k) h1
        rwa [AlgEquiv.apply_symm_apply, map_one] at h3
      rw [h2, map_one] at hx
      exact absurd hx one_ne_zero
    · exact h0
  have hr : φ %ₘ g = 0 := by
    have hlt : (φ %ₘ g).natDegree < D := by
      rw [← hd]
      refine Polynomial.natDegree_modByMonic_lt _ hm fun h1 => ?_
      rw [← hd, h1, Polynomial.natDegree_one] at hDpos
      exact lt_irrefl _ hDpos
    set r := φ %ₘ g
    have hM : ∀ n, (r.coeff n).natDegree < r.support.sup (fun n => (r.coeff n).natDegree) + 1 := by
      intro n
      by_cases hn : n ∈ r.support
      · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun n => (r.coeff n).natDegree) hn)
      · simp [Polynomial.notMem_support_iff.1 hn]
    have h1 : Polynomial.aevalAeval (x 0) (x 1) r = 0 := by
      have h2 := aevalAeval_equivMvPolynomial_symm x Φ
      have h3 := aevalAeval_equivMvPolynomial_symm x G
      rw [h] at h2
      rw [hx] at h3
      change Polynomial.aevalAeval (x 0) (x 1) φ = 0 at h2
      rw [← Polynomial.modByMonic_add_div φ g, map_add, map_mul, h3, zero_mul, add_zero] at h2
      exact h2
    rw [aevalAeval_eq_sum r hlt hM] at h1
    have h2 := linearIndependent_iff'.1 hli _ _ h1
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n =>
      AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_))
    rw [Polynomial.coeff_zero, Polynomial.coeff_zero]
    by_cases hn : n < D
    · by_cases hm : m < r.support.sup (fun n => (r.coeff n).natDegree) + 1
      · exact h2 (m, ⟨n, hn⟩) (by simpa using hm)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hM n).trans_le (not_lt.1 hm))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hlt.trans_le (not_lt.1 hn)),
        Polynomial.coeff_zero]
  have h4 : φ = g * (φ /ₘ g) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div φ g, hr, zero_add]
  have h5 := congrArg (Polynomial.Bivariate.equivMvPolynomial k) h4
  rw [hφ, map_mul] at h5
  simp only [AlgEquiv.apply_symm_apply, g] at h5
  rw [h5]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self G)

theorem isPrime_span
    (hm : ((Polynomial.Bivariate.equivMvPolynomial k).symm G).Monic)
    (hd : ((Polynomial.Bivariate.equivMvPolynomial k).symm G).natDegree = D) {x : Fin 2 → L}
    (hx : aeval x G = 0)
    (hli : LinearIndependent k fun ν : ℕ × Fin D => x 0 ^ ν.1 * x 1 ^ (ν.2 : ℕ)) :
    (Ideal.span {G}).IsPrime := by
  have h : Ideal.span {G} = RingHom.ker (aeval x : MvPolynomial (Fin 2) k →ₐ[k] L).toRingHom := by
    ext Φ
    rw [← aeval_eq_zero_iff_mem_span hm hd hx hli]
    rfl
  rw [h]
  exact RingHom.ker_isPrime _

end Prime

end P0160
