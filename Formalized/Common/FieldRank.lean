module

public import Formalized.Common.FieldClosure
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# The rank of a point and the height of its ideal

Let `E` be a subfield of a field `K`, and let `a` be a point with coordinates in `K`. The ideal of
`a` over `E` is the set `FieldClosure.ideal E a` of all polynomials over `E` that vanish at `a`. If
`a` has finitely many coordinates, then the sum of the height of this ideal and of the rank of the
coordinates over `E` is the number of the coordinates (`FieldClosure.height_ideal_add_rk`).
-/

@[expose] public section

open Set

universe u

namespace FieldClosure

variable {K : Type u} [Field K]

/-- A subset of `K` is algebraically independent over the subfield `E` if and only if it is
independent over `E` in the pregeometry. -/
theorem algebraicIndependent_iff (E : Subfield K) {S : Set K} :
    AlgebraicIndependent E ((↑) : S → K) ↔ (fcl K).IsIndependentOver E S := by
  constructor
  · intro h x hx hx'
    have h₁ := h.transcendental_adjoin (s := {y | y ≠ (⟨x, hx⟩ : S)}) (i := ⟨x, hx⟩) (by simp)
    refine h₁ ?_
    rw [mem_fcl_union_iff] at hx'
    have h₂ : ((↑) : S → K) '' {y | y ≠ (⟨x, hx⟩ : S)} = S \ {x} := by
      ext y
      simp [Subtype.ext_iff, and_comm]
    rwa [h₂]
  · intro h
    refine algebraicIndependent_of_finite' S (FaithfulSMul.algebraMap_injective E K)
      fun t ht _ _ a ha hat hx => h a ha ?_
    refine (fcl K).monotone (union_subset_union_right _ fun y hy => ?_) ((mem_fcl_union_iff E).2 hx)
    exact ⟨ht hy, fun h => hat (h ▸ hy)⟩

/-- The rank of finitely many elements over a subfield is the dimension of the algebra that they
generate. -/
theorem ringKrullDim_adjoin (E : Subfield K) {S : Set K} (hS : S.Finite) :
    ringKrullDim (Algebra.adjoin E S) = (fcl K).rk E S := by
  have hc := isPregeometry_fcl K
  have hfin : Algebra.FiniteType E (Algebra.adjoin E S) := by
    refine (Subalgebra.fg_iff_finiteType _).1 ?_
    have h := Subalgebra.fg_adjoin_finset (R := E) hS.toFinset
    rwa [hS.coe_toFinset] at h
  apply le_antisymm
  · by_contra h
    have h₁ : (((fcl K).rk E S + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Algebra.adjoin E S) := by
      have := ENat.WithBot.add_one_le_iff.2 (not_le.1 h)
      exact_mod_cast this
    obtain ⟨x, hxS, hx⟩ := TauCeti.exists_algebraicIndependent_of_le_ringKrullDim E
      (Algebra.adjoin_adjoin_coe_preimage (R := E) (s := S)) h₁
    have hx' : AlgebraicIndependent E fun i => (x i : K) :=
      hx.map' (f := (Algebra.adjoin E S).val) Subtype.val_injective
    have hr := (algebraicIndependent_iff E).1 hx'.coe_range
    have hsub : range (fun i => (x i : K)) ⊆ S := by
      rintro _ ⟨i, rfl⟩
      exact hxS i
    have h₂ := (hc.isIndependentOver_iff_rk (finite_range _)).1 hr
    have h₃ := hc.rk_mono (A := (E : Set K)) hS
      ((hsub.trans subset_union_right).trans ((fcl K).le_closure _))
    rw [h₂, ← image_univ, ncard_image_of_injective _ hx'.injective, ncard_univ, Nat.card_fin] at h₃
    omega
  · obtain ⟨I, hI⟩ := hc.exists_isBasisOver E S
    have hIf : I.Finite := hS.subset hI.subset
    have := hIf.to_subtype
    have h₁ := (algebraicIndependent_iff E).2 hI.isIndependentOver
    let x : I → Algebra.adjoin E S := fun i => ⟨i, Algebra.subset_adjoin (hI.subset i.2)⟩
    have hx : AlgebraicIndependent E x :=
      AlgebraicIndependent.of_comp (Algebra.adjoin E S).val h₁
    have h₂ := hx.natCard_le_ringKrullDim
    rwa [hc.rk_eq_ncard hIf hI, ← Nat.card_coe_set_eq]

/-- The ideal of all polynomials over the subfield `E` that vanish at the point `a`. -/
noncomputable def ideal (E : Subfield K) {σ : Type*} (a : σ → K) : Ideal (MvPolynomial σ E) :=
  RingHom.ker ((MvPolynomial.aeval a : MvPolynomial σ E →ₐ[E] K) : MvPolynomial σ E →+* K)

theorem mem_ideal {E : Subfield K} {σ : Type*} {a : σ → K} {H : MvPolynomial σ E} :
    H ∈ ideal E a ↔ MvPolynomial.aeval a H = 0 := RingHom.mem_ker

instance (E : Subfield K) {σ : Type*} (a : σ → K) : (ideal E a).IsPrime :=
  RingHom.ker_isPrime _

/-- **The dimension formula.** For a point `a` with finitely many coordinates the height of the
ideal of `a` over `E` and the rank of `a` over `E` add up to the number of the coordinates. -/
theorem height_ideal_add_rk (E : Subfield K) {σ : Type*} [Finite σ] (a : σ → K) :
    (ideal E a).height + (fcl K).rk E (range a) = Nat.card σ := by
  have h₁ := (ideal E a).height_add_ringKrullDim_quotient_of_finiteType E
  have h₂ : ringKrullDim (MvPolynomial σ E ⧸ ideal E a) = (fcl K).rk E (range a) := by
    let f : MvPolynomial σ E →ₐ[E] K := MvPolynomial.aeval a
    rw [← ringKrullDim_adjoin E (finite_range a), Algebra.adjoin_range_eq_range_aeval]
    exact ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivRange (f : MvPolynomial σ E →+* K))
  rw [h₂, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add] at h₁
  exact_mod_cast h₁

/-- If the chain `l` of prime ideals ends in `p`, then its length and the height of its first member
add up to at most the height of `p`. -/
private theorem height_head_add_length_le {R : Type*} [CommRing R] [IsNoetherianRing R]
    (l : LTSeries (PrimeSpectrum R)) :
    l.head.asIdeal.height + l.length ≤ l.last.asIdeal.height := by
  have hfin : l.head.asIdeal.height ≠ ⊤ := Ideal.height_ne_top l.head.isPrime.ne_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hfin
  rw [PrimeSpectrum.height_eq_orderHeight] at hn
  obtain ⟨p, hp, hpn⟩ := Order.exists_series_of_height_eq_coe l.head hn.symm
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight, ← hn]
  have h := Order.length_le_height_last (p := p.smash l hp)
  rw [RelSeries.last_smash, RelSeries.smash_length, hpn] at h
  exact_mod_cast h

/-- Let `P` be a prime ideal that contains `Q₀`, and suppose that the height of `P` exceeds the
height of a prime between `Q₀` and `P` by at most `c`. Then there are `c` elements such that `P` is
a minimal prime of the ideal generated by `Q₀` and these elements. -/
theorem exists_mem_minimalPrimes_sup_of_height_le {R : Type*} [CommRing R] [IsNoetherianRing R]
    {P Q₀ : Ideal R} [P.IsPrime] (h₀ : Q₀ ≤ P) {c : ℕ}
    (hc : ∀ Q : Ideal R, Q.IsPrime → Q₀ ≤ Q → Q ≤ P → P.height ≤ Q.height + c) :
    ∃ Φ : Fin c → R, (∀ i, Φ i ∈ P) ∧ P ∈ (Q₀ ⊔ Ideal.span (range Φ)).minimalPrimes := by
  classical
  obtain ⟨S, _, f, hsurj, hker⟩ : ∃ (S : Type _) (_ : CommRing S) (f : R →+* S),
      Function.Surjective f ∧ RingHom.ker f = Q₀ :=
    ⟨R ⧸ Q₀, inferInstance, Ideal.Quotient.mk Q₀, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  have : IsNoetherianRing S := isNoetherianRing_of_surjective _ _ f hsurj
  have hkP : RingHom.ker f ≤ P := hker.trans_le h₀
  have hPp : (P.map f).IsPrime := Ideal.map_isPrime_of_surjective hsurj hkP
  have hcm : (P.map f).comap f = P := by
    rw [Ideal.comap_map_of_surjective f hsurj, ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hkP]
  -- the height of `P` modulo `Q₀`
  have hheight : (P.map f).height ≤ c := by
    obtain ⟨l, hl, hl'⟩ := Ideal.exists_ltSeries_length_eq_height (P.map f)
    have hg : StrictMono (PrimeSpectrum.comap f) := by
      refine Monotone.strictMono_of_injective (fun x y h => Ideal.comap_mono h) ?_
      exact PrimeSpectrum.comap_injective_of_surjective f hsurj
    have h₁ := height_head_add_length_le (l.map _ hg)
    rw [LTSeries.map_length, LTSeries.last_map, LTSeries.head_map, hl] at h₁
    have h₂ := hc (PrimeSpectrum.comap f l.head).asIdeal (PrimeSpectrum.isPrime _) ?_ ?_
    · change _ + _ ≤ ((P.map f).comap f).height at h₁
      rw [hcm] at h₁
      have h₃ := h₁.trans h₂
      rw [← hl']
      refine (ENat.add_le_add_iff_left ?_).1 h₃
      exact Ideal.height_ne_top (PrimeSpectrum.isPrime _).ne_top
    · rw [← hker]
      exact Ideal.ker_le_comap f
    · rw [← hcm]
      refine Ideal.comap_mono ?_
      have h₄ : l.head ≤ l.last := LTSeries.head_le_last l
      rwa [hl] at h₄
  -- lift the generators
  obtain ⟨s, hs, hsc⟩ := (P.map f).exists_finset_card_eq_height_of_isNoetherianRing
  have hsc' : s.card ≤ c := by
    rw [← hsc] at hheight
    exact_mod_cast hheight
  let Φ : Fin c → R := fun i =>
    if h : i.1 < s.card then Function.surjInv hsurj (s.equivFin.symm ⟨i, h⟩) else 0
  have hΦ (i : Fin c) (h : i.1 < s.card) : f (Φ i) = s.equivFin.symm ⟨i, h⟩ := by
    simp only [Φ, h, dite_true]
    exact Function.surjInv_eq hsurj _
  have hΦP (i) : Φ i ∈ P := by
    by_cases h : i.1 < s.card
    · rw [← hcm, Ideal.mem_comap, hΦ i h]
      exact hs.1.2 (Ideal.subset_span (s.equivFin.symm ⟨i, h⟩).2)
    · simp only [Φ, h, dite_false]
      exact P.zero_mem
  refine ⟨Φ, hΦP, ⟨inferInstance, sup_le h₀ (Ideal.span_le.2 ?_)⟩, fun Q ⟨hQ, hQle⟩ hQP => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hΦP i
  · have hkQ : RingHom.ker f ≤ Q := hker.trans_le (le_sup_left.trans hQle)
    have h₁ := hs.2 ⟨Ideal.map_isPrime_of_surjective hsurj hkQ, Ideal.span_le.2 fun x hx => ?_⟩
      (Ideal.map_mono hQP)
    · have h₂ := Ideal.comap_mono (f := f) h₁
      rwa [hcm, Ideal.comap_map_of_surjective f hsurj, ← RingHom.ker_eq_comap_bot,
        sup_eq_left.2 hkQ] at h₂
    · let i := s.equivFin ⟨x, hx⟩
      have h₂ := hΦ ⟨i, i.2.trans_le hsc'⟩ i.2
      rw [show (⟨(⟨i.1, i.2.trans_le hsc'⟩ : Fin c).1, i.2⟩ : Fin s.card) = i from rfl,
        Equiv.symm_apply_apply] at h₂
      rw [show x = f (Φ ⟨i, i.2.trans_le hsc'⟩) from h₂.symm]
      exact Ideal.mem_map_of_mem _
        (hQle (Ideal.mem_sup_right (Ideal.subset_span (mem_range_self _))))

/-- **Cutting out a point.** Let `Q₀` be an ideal of polynomials over `E` that vanish at the point
`a`. Suppose that all primes between `Q₀` and the ideal of `a` have height at least `|σ| - r`, and
that the rank of `a` is at least `r - c`. Then there are `c` polynomials that vanish at `a` such
that the ideal of `a` is a minimal prime of the ideal generated by `Q₀` and these polynomials. -/
theorem exists_mem_minimalPrimes_sup {E : Subfield K} {σ : Type*} [Finite σ] (a : σ → K)
    {Q₀ : Ideal (MvPolynomial σ E)} (hQ₀ : Q₀ ≤ ideal E a) {r c : ℕ}
    (hr : ∀ Q : Ideal (MvPolynomial σ E), Q.IsPrime → Q₀ ≤ Q → Q ≤ ideal E a →
      (Nat.card σ : ℕ∞) ≤ Q.height + r) (hc : r ≤ (fcl K).rk E (range a) + c) :
    ∃ Φ : Fin c → MvPolynomial σ E, (∀ i, Φ i ∈ ideal E a) ∧
      ideal E a ∈ (Q₀ ⊔ Ideal.span (range Φ)).minimalPrimes := by
  refine exists_mem_minimalPrimes_sup_of_height_le hQ₀ fun Q hQ h₁ h₂ => ?_
  have h₃ := height_ideal_add_rk E a
  have h₄ := hr Q hQ h₁ h₂
  lift Q.height to ℕ using Q.height_ne_top hQ.ne_top with q
  lift (ideal E a).height to ℕ using
    (ideal E a).height_ne_top (Ideal.IsPrime.ne_top inferInstance) with p
  norm_cast at *
  omega

/-- If `P` is a minimal prime of `J`, then a power of every element of `P` belongs to `J` after
multiplication with an element outside of `P`. -/
theorem exists_mul_pow_mem {R : Type*} [CommRing R] {J P : Ideal R} (hP : P ∈ J.minimalPrimes)
    {x : R} (hx : x ∈ P) : ∃ s ∉ P, ∃ n : ℕ, s * x ^ n ∈ J := by
  have hp : P.IsPrime := hP.1.1
  have h₁ := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (Localization.AtPrime P) P J hP
  have h₂ : algebraMap R (Localization.AtPrime P) x ∈
      (J.map (algebraMap R (Localization.AtPrime P))).radical :=
    h₁ ▸ Ideal.mem_map_of_mem _ hx
  obtain ⟨n, hn⟩ := h₂
  rw [← map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at hn
  obtain ⟨s, hs, h⟩ := hn
  exact ⟨s, hs, n, h⟩

end FieldClosure
