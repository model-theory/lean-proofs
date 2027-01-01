module

public import Formalized.Common.Forking
public import Formalized.P0048.Hypersurface
public import Mathlib.ModelTheory.Algebra.Ring.Basic
import Formalized.Common.FiniteArrays
import Formalized.P0048.PerfectClosure
import Formalized.P0048.RegularPoint
import Formalized.P0048.Unbounded
import Formalized.P0048.UnboundedPoint
import Formalized.P0048.UnboundedTwist
import Mathlib.FieldTheory.PrimitiveElement

/-!
# P0048: a pseudo real closed field of positive characteristic whose theory is NTP₂ is bounded

A field of positive characteristic has no orders. So it is pseudo real closed if and only if it is
pseudo-algebraically closed. That the theory of an unbounded pseudo-algebraically closed field is
not NTP₂ is a theorem of Z. Chatzidakis, *Independence in (unbounded) PAC fields, and imaginaries*,
notes (2008), Section 3.5 (cited after A. Chernikov, I. Kaplan and P. Simon, *Groups and fields with
NTP₂*, arXiv:1212.6213, page 9). This file contains a proof for pseudo real closed fields of
positive characteristic (`P0048.isBounded_of_isNTP2_of_charP`). The field need not be perfect.

**The proof.** It is a variant of the proof in `Formalized.P0048.Unbounded`. Let `K` be a pseudo
real closed field of characteristic `p > 0` that has infinitely many Galois extensions `L j` of one
degree `m`. Then `K` is infinite. Let `q j` be the minimal polynomial of a generator of `L j`. If
`p` divides `m`, then we multiply it by `X`. So the degree `n` of the polynomials `q j` is not
divisible by `p`, and the roots of `q j` generate `L j`.

1. Suppose first that `K` is perfect. Let `c 0, c 1, …` be different elements of `K`. For finitely
   many of them and given `j i` there is a monic polynomial `r` of degree `n` such that the algebras
   `K[X]/(r - c i)` and `K[X]/(q (j i))` are isomorphic for all `i`
   (`P0048.exists_relations_of_perfectField`). The proof is the same as in characteristic zero, but
   there are no orders.
2. In general the perfect closure `K'` of `K` has points on hypersurfaces
   (`P0048.HasHypersurfacePoints.perfectClosure`), so it has a polynomial `r` of this kind. Some
   power `F` of the Frobenius homomorphism maps its coefficients to `K`, and also those of the
   polynomials that give the isomorphisms. So the algebras `K[X]/(F r - F (c i))` and `K[X]/(F (q (j
   i)))` are isomorphic (`P0048.exists_forall_relations`). One power `F` is enough for finitely many
   choices of `j`.
3. The roots of `F (q j)` are the images of the roots of `q j` under `F`. They also generate `L j`,
   because `L j` is separable (`P0048.rootSet_map_iterateFrobenius`).
4. Let `φ(t; c, a)` be the formula that says that the algebras `K[X]/(r - c)` and `K[X]/(q)` are
   isomorphic, where `r` and `q` are the monic polynomials of degree `n` with the coefficients `t`
   and `a`. For every `N` the numbers `F (c i)` and the coefficients of `F (q j)`, for `i, j < N`,
   form an array for this formula. Two formulas in one row have no common solution, because the
   roots of `r - c` and the roots of `q` generate the same field if the algebras are isomorphic
   (`P0048.adjoin_rootSet_eq`). By compactness it is enough to have arrays of all finite sizes.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring IntermediateField Polynomial

universe u

namespace P0048

/-! ### One polynomial for finitely many extensions of a perfect field -/

/-- **One polynomial for finitely many extensions.** Let `K` be a perfect field of characteristic
`p > 0` that has points on hypersurfaces, and let `q i` be finitely many separable monic polynomials
over `K` of one degree `n` that is not divisible by `p`. Let `c i` be different elements of `K`.
Then there is a monic polynomial `r` of degree `n` over `K` such that the algebras `K[X]/(r - c i)`
and `K[X]/(q i)` are isomorphic for every `i`. The polynomials `u i` and `v i` give the
isomorphisms. -/
theorem exists_relations_of_perfectField {K : Type u} [Field K] [PerfectField K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (hK : HasHypersurfacePoints K) {ι : Type*} [Finite ι] [Nonempty ι]
    {n : ℕ} (hn : ¬ p ∣ n) {c : ι → K} (hc : Function.Injective c) {q : ι → K[X]}
    (hq : ∀ i, (q i).Monic) (hqn : ∀ i, (q i).natDegree = n) (hqs : ∀ i, (q i).Separable) :
    ∃ (r : K[X]) (u v : ι → K[X]), r.Monic ∧ r.natDegree = n ∧
      ∀ i, (u i).degree < n ∧ (v i).degree < n ∧
        q i ∣ (r - C (c i)).comp (u i) ∧ q i ∣ (v i).comp (u i) - X := by
  let Ω := AlgebraicClosure K
  let Λ := AlgebraicClosure (FractionRing (MvPolynomial (Fin n) Ω))
  have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
  have hcharΩ : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hnΩ : (n : Ω) ≠ 0 := fun h => hn ((CharP.cast_eq_zero_iff Ω p n).1 h)
  -- the generic polynomial
  let t (k : Fin n) : Λ := algebraMap (MvPolynomial (Fin n) Ω) Λ (.X k)
  have ht : IsTranscendenceBasis Ω t := by
    let A := MvPolynomial (Fin n) Ω
    have : Algebra.IsAlgebraic A (FractionRing A) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors A)
    have : Algebra.IsAlgebraic A Λ := .trans A (FractionRing A) Λ
    have : FaithfulSMul A Λ := (faithfulSMul_iff_algebraMap_injective A Λ).2 <| by
      rw [IsScalarTower.algebraMap_eq A (FractionRing A) Λ]
      exact (algebraMap (FractionRing A) Λ).injective.comp (IsFractionRing.injective A _)
    exact (IsTranscendenceBasis.mvPolynomial (Fin n) Ω).algebraMap_comp
  let P : Λ[X] := monicPoly t
  have hP : IsTranscendenceBasis Ω fun k : Fin n => P.coeff k := by
    simpa only [P, coeff_monicPoly] using ht
  -- its roots, and those of the given polynomials
  have hx (i : ι) : ∃ y : Fin n → Λ,
      P - C (algebraMap Ω Λ (algebraMap K Ω (c i))) = ∏ j, (X - C (y j)) := by
    have hdeg : (C (algebraMap Ω Λ (algebraMap K Ω (c i)))).degree < P.degree := by
      refine degree_C_le.trans_lt ?_
      rw [degree_eq_natDegree (monic_monicPoly t).ne_zero, natDegree_monicPoly]
      exact_mod_cast hn0.bot_lt
    refine exists_eq_prod_X_sub_C ((monic_monicPoly t).sub_of_left hdeg) ?_
    rw [natDegree_sub_eq_left_of_natDegree_lt (by
      rw [natDegree_C, natDegree_monicPoly]; exact hn0.bot_lt), natDegree_monicPoly]
  choose x hx using hx
  choose α hα using fun i => exists_eq_prod_X_sub_C (F := Ω) ((hq i).map (algebraMap K Ω))
    (((hq i).natDegree_map _).trans (hqn i))
  have hαi (i) : Function.Injective (α i) :=
    separable_prod_X_sub_C_iff.1 (hα i ▸ (hqs i).map)
  have hrows : IsRows P (fun i => algebraMap K Ω (c i)) x := hx
  let F := fixedBy (twistSet K P x α)
  have hreg : IsIntegrallyClosedIn K F := isIntegrallyClosedIn_twist hnΩ hrows (monic_monicPoly t)
    (natDegree_monicPoly t) hP hc hαi hα
  -- so `F` has points in `K`
  have hpoints (S : Finset F) : Nonempty (Algebra.adjoin K (S : Set F) →ₐ[K] K) :=
    hK.exists_algHom hreg (fun R _ _ hR _ => (not_isRealClosed_of_charP (K := K) p hR).elim) S
  obtain ⟨r, u, v, hr, hrel⟩ := exists_relations hrows
    (fun i => (hrows.isTranscendenceBasis hP i).1.injective) hαi hα
  have hinj : Function.Injective (algebraMap F Λ) := (algebraMap F Λ).injective
  refine exists_relations_of_algHom hpoints hq (p := r) (u := u) (v := v)
    (hinj.monic_map_iff.2 (hr ▸ monic_monicPoly t)) ?_ hrel
  rw [← natDegree_map_eq_of_injective hinj, hr, natDegree_monicPoly]

/-! ### The fields that the roots generate -/

section Galois

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- Suppose that the algebras `K[X]/(r)` and `K[X]/(q)` are isomorphic, where `r` and `q` are monic
of the same degree and `q` is separable. Then the roots of `r` and the roots of `q` generate the
same field. -/
theorem adjoin_rootSet_eq {r q u v : K[X]} (hr : r.Monic) (hdeg : r.natDegree = q.natDegree)
    (hq : q.Separable) (h₁ : q ∣ r.comp u) (h₂ : q ∣ v.comp u - X) :
    adjoin K (r.rootSet Ω) = adjoin K (q.rootSet Ω) := by
  classical
  have hq0 : q ≠ 0 := hq.ne_zero
  have hu (β : Ω) (hβ : β ∈ q.rootSet Ω) : aeval β u ∈ r.rootSet Ω := by
    obtain ⟨s, hs⟩ := h₁
    have := congrArg (aeval β) hs
    rw [map_mul, (mem_rootSet.1 hβ).2, zero_mul, aeval_comp] at this
    exact mem_rootSet.2 ⟨hr.ne_zero, this⟩
  have hv (β : Ω) (hβ : β ∈ q.rootSet Ω) : aeval (aeval β u) v = β := by
    obtain ⟨s, hs⟩ := h₂
    have := congrArg (aeval β) hs
    rw [map_mul, (mem_rootSet.1 hβ).2, zero_mul, map_sub, aeval_comp, aeval_X] at this
    exact sub_eq_zero.1 this
  have hmem (y : Ω) (s : K[X]) (S : Set Ω) (hy : y ∈ adjoin K S) : aeval y s ∈ adjoin K S := by
    have h : aeval y s = aeval (⟨y, hy⟩ : adjoin K S) s :=
      IntermediateField.aeval_coe (adjoin K S) ⟨y, hy⟩ s
    exact h ▸ (aeval (⟨y, hy⟩ : adjoin K S) s).2
  -- the map `u` from the roots of `q` to those of `r` is surjective, because it is injective
  have hsurj (γ : Ω) (hγ : γ ∈ r.rootSet Ω) : ∃ β ∈ q.rootSet Ω, aeval β u = γ := by
    have hinj : Set.InjOn (fun β : Ω => aeval β u) (q.rootSet Ω) := fun β hβ β' hβ' h => by
      rw [← hv β hβ, ← hv β' hβ']
      exact congrArg (fun z => aeval z v) h
    have hcard : (q.rootSet Ω).ncard = q.natDegree := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      exact card_rootSet_eq_natDegree hq (IsAlgClosed.splits _)
    have himage : (fun β : Ω => aeval β u) '' q.rootSet Ω = r.rootSet Ω := by
      refine Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.2 hu) ?_ (rootSet_finite r Ω)
      rw [hinj.ncard_image, hcard, ← hdeg]
      exact ncard_rootSet_le r Ω
    exact himage.ge hγ
  refine le_antisymm (adjoin_le_iff.2 fun γ hγ => ?_) (adjoin_le_iff.2 fun β hβ => ?_)
  · obtain ⟨β, hβ, rfl⟩ := hsurj γ hγ
    exact hmem β u _ (subset_adjoin K _ hβ)
  · rw [← hv β hβ]
    exact hmem _ v _ (subset_adjoin K _ (hu β hβ))

/-- Let `L` be a normal extension of `K` that is generated by `α`. Then the roots of the minimal
polynomial of `α` generate `L`, also together with the root `0` of a power of `X`. -/
theorem adjoin_rootSet_minpoly_mul {L : IntermediateField K Ω} [Normal K L] {α : Ω}
    (hα : K⟮α⟯ = L) (ε : ℕ) : adjoin K ((minpoly K α * X ^ ε).rootSet Ω) = L := by
  have hαL : α ∈ L := hα ▸ mem_adjoin_simple_self K α
  have hint : IsIntegral K α := by
    have := (Normal.isIntegral (F := K) inferInstance (⟨α, hαL⟩ : L)).map L.val
    exact this
  have hne : minpoly K α * X ^ ε ≠ 0 := mul_ne_zero (minpoly.ne_zero hint) (pow_ne_zero _ X_ne_zero)
  refine le_antisymm (adjoin_le_iff.2 fun β hβ => ?_) ?_
  · have h₁ := (mem_rootSet.1 hβ).2
    rw [map_mul, map_pow, aeval_X] at h₁
    rcases mul_eq_zero.1 h₁ with h₂ | h₂
    · have h₃ : ((minpoly K α).map (algebraMap K L)).Splits := by
        have := Normal.splits (F := K) (K := L) inferInstance ⟨α, hαL⟩
        rwa [← minpoly.algebraMap_eq (algebraMap L Ω).injective] at this
      exact (splits_iff_mem (IsAlgClosed.splits _)).1 h₃ β
        (mem_rootSet.2 ⟨minpoly.ne_zero hint, h₂⟩)
    · rw [eq_zero_of_pow_eq_zero h₂]
      exact zero_mem L
  · rw [← hα, adjoin_simple_le_iff]
    exact subset_adjoin K _ (mem_rootSet.2 ⟨hne, by rw [map_mul, minpoly.aeval, zero_mul]⟩)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- If one applies the Frobenius homomorphism to the coefficients of `q`, then the roots are
replaced by their powers. -/
theorem rootSet_map_iterateFrobenius (q : K[X]) (e : ℕ) :
    (q.map (iterateFrobenius K p e)).rootSet Ω = (· ^ p ^ e) '' q.rootSet Ω := by
  have hΩ : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have key (γ : Ω) : aeval (γ ^ p ^ e) (q.map (iterateFrobenius K p e)) = aeval γ q ^ p ^ e := by
    have h₁ := hom_eval₂ q (algebraMap K Ω) (iterateFrobenius Ω p e) γ
    rw [← (algebraMap K Ω).iterateFrobenius_comm p e, ← eval₂_map] at h₁
    exact h₁.symm
  have hinj : Function.Injective (iterateFrobenius K p e) := (iterateFrobenius K p e).injective
  ext β
  constructor
  · intro hβ
    obtain ⟨γ, rfl⟩ : ∃ γ : Ω, γ ^ p ^ e = β := (bijective_iterateFrobenius Ω p e).2 β
    obtain ⟨h₁, h₂⟩ := mem_rootSet.1 hβ
    rw [key] at h₂
    exact ⟨γ, mem_rootSet.2 ⟨(Polynomial.map_ne_zero_iff hinj).1 h₁, eq_zero_of_pow_eq_zero h₂⟩,
      rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨h₁, h₂⟩ := mem_rootSet.1 hγ
    refine mem_rootSet.2 ⟨(Polynomial.map_ne_zero_iff hinj).2 h₁, ?_⟩
    change aeval (γ ^ p ^ e) _ = 0
    rw [key, h₂, zero_pow (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out))]

end Galois

/-! ### The same for fields that are not perfect -/

section Frobenius

variable {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- **One polynomial for finitely many extensions, up to a power of the Frobenius homomorphism.**
Let `K` be a field of characteristic `p > 0` that has points on hypersurfaces. Let `q f i` be
finitely many separable monic polynomials over `K` of one degree `n` that is not divisible by `p`,
and let `c i` be different elements of `K`. Then there are a number `e` and monic polynomials `r f`
of degree `n` over `K` such that, for every `f` and `i`, the algebras `K[X]/(r f - c i ^ p ^ e)` and
`K[X]/(q')` are isomorphic, where the coefficients of `q'` are the powers of the coefficients of
`q f i` with the exponent `p ^ e`. -/
theorem exists_forall_relations (hK : HasHypersurfacePoints K) {ι A : Type*} [Finite ι]
    [Nonempty ι] [Finite A] {n : ℕ} (hn : ¬ p ∣ n) {c : ι → K} (hc : Function.Injective c)
    {q : A → ι → K[X]} (hq : ∀ f i, (q f i).Monic) (hqn : ∀ f i, (q f i).natDegree = n)
    (hqs : ∀ f i, (q f i).Separable) :
    ∃ e : ℕ, ∀ f, ∃ (r : K[X]) (u v : ι → K[X]), r.Monic ∧ r.natDegree = n ∧
      ∀ i, (u i).degree < n ∧ (v i).degree < n ∧
        (q f i).map (iterateFrobenius K p e) ∣ (r - C (c i ^ p ^ e)).comp (u i) ∧
        (q f i).map (iterateFrobenius K p e) ∣ (v i).comp (u i) - X := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite A
  let K' := perfectClosure K (AlgebraicClosure K)
  have hK' : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
  have hinj : Function.Injective (algebraMap K K') := (algebraMap K K').injective
  choose r u v hr hrn hrel using fun f => exists_relations_of_perfectField (K := K') p
    (hK.perfectClosure p) hn (hinj.comp hc) (q := fun i => (q f i).map (algebraMap K K'))
    (fun i => (hq f i).map _) (fun i => ((hq f i).natDegree_map _).trans (hqn f i))
    fun i => (hqs f i).map
  obtain ⟨e, he⟩ := exists_forall_pow_mem (K := K) (Ω := AlgebraicClosure K) p
    (Finset.univ.biUnion fun f => (r f).coeffs ∪
      Finset.univ.biUnion fun i => (u f i).coeffs ∪ (v f i).coeffs)
  refine ⟨e, fun f => ?_⟩
  obtain ⟨r', hr'⟩ := exists_map_eq_map_iterateFrobenius p (e := e) (s := r f) fun x hx =>
    he x (by simp only [Finset.mem_biUnion, Finset.mem_union]; exact ⟨f, by simp, .inl hx⟩)
  choose u' hu' using fun i => exists_map_eq_map_iterateFrobenius p (e := e) (s := u f i)
    fun x hx => he x (by
      simp only [Finset.mem_biUnion, Finset.mem_union]
      exact ⟨f, by simp, .inr ⟨i, by simp, .inl hx⟩⟩)
  choose v' hv' using fun i => exists_map_eq_map_iterateFrobenius p (e := e) (s := v f i)
    fun x hx => he x (by
      simp only [Finset.mem_biUnion, Finset.mem_union]
      exact ⟨f, by simp, .inr ⟨i, by simp, .inr hx⟩⟩)
  have hσ (s : K[X]) : (s.map (iterateFrobenius K p e)).map (algebraMap K K') =
      (s.map (algebraMap K K')).map (iterateFrobenius K' p e) := by
    rw [Polynomial.map_map, Polynomial.map_map, (algebraMap K K').iterateFrobenius_comm p e]
  refine ⟨r', u', v', hinj.monic_map_iff.2 (hr' ▸ (hr f).map _), ?_, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← natDegree_map_eq_of_injective hinj, hr', (hr f).natDegree_map, hrn]
  · rw [← degree_map_eq_of_injective hinj, hu',
      degree_map_eq_of_injective (iterateFrobenius K' p e).injective]
    exact (hrel f i).1
  · rw [← degree_map_eq_of_injective hinj, hv',
      degree_map_eq_of_injective (iterateFrobenius K' p e).injective]
    exact (hrel f i).2.1
  · rw [← map_dvd_map' (algebraMap K K'), hσ, Polynomial.map_comp, Polynomial.map_sub, hr', hu',
      map_C, map_pow]
    have h₁ := map_dvd (mapRingHom (iterateFrobenius K' p e)) (hrel f i).2.2.1
    simp only [coe_mapRingHom, Polynomial.map_comp, Polynomial.map_sub, map_C] at h₁
    exact h₁
  · rw [← map_dvd_map' (algebraMap K K'), hσ, Polynomial.map_sub, Polynomial.map_comp, hv', hu',
      map_X]
    have h₁ := map_dvd (mapRingHom (iterateFrobenius K' p e)) (hrel f i).2.2.2
    simpa only [coe_mapRingHom, Polynomial.map_comp, Polynomial.map_sub, map_X] using h₁

end Frobenius

/-! ### The theorem -/

/-- **A pseudo real closed field of positive characteristic whose theory is NTP₂ is bounded.** -/
theorem isBounded_of_isNTP2_of_charP {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [CompatibleRing K] (hK : IsPRC K) (h : (Language.ring.completeTheory K).IsNTP2) :
    IsBounded K := by
  classical
  by_contra hb
  obtain ⟨m, hm⟩ := not_forall.1 hb
  let Ω := AlgebraicClosure K
  -- a sequence of different Galois extensions of degree `m`, and generators of them
  let L (j : ℕ) : IntermediateField K Ω := (Set.Infinite.natEmbedding _ hm j).1
  have hL : Function.Injective L :=
    Subtype.val_injective.comp (Set.Infinite.natEmbedding _ hm).injective
  have hL₁ (j : ℕ) : FiniteDimensional K (L j) := (Set.Infinite.natEmbedding _ hm j).2.1
  have hL₂ (j : ℕ) : IsGalois K (L j) := (Set.Infinite.natEmbedding _ hm j).2.2.1
  have hL₃ (j : ℕ) : Module.finrank K (L j) = m := (Set.Infinite.natEmbedding _ hm j).2.2.2
  have hm0 : m ≠ 0 := hL₃ 0 ▸ Module.finrank_pos.ne'
  have hα (j : ℕ) : ∃ α : Ω, K⟮α⟯ = L j := by
    obtain ⟨α, hα⟩ := Field.exists_primitive_element K (L j)
    refine ⟨α, ?_⟩
    have := congrArg lift hα
    rwa [lift_adjoin_simple, lift_top] at this
  choose α hα using hα
  have hint (j : ℕ) : IsIntegral K (α j) := Algebra.IsIntegral.isIntegral _
  have hmj (j : ℕ) : (minpoly K (α j)).natDegree = m := by
    rw [← adjoin.finrank (hint j), hα, hL₃]
  -- the field is infinite
  have hinf : Infinite K := by
    by_contra hfin
    have : Finite K := not_infinite_iff_finite.1 hfin
    refine not_injective_infinite_finite
      (fun (j : ℕ) (k : Fin (m + 1)) => (minpoly K (α j)).coeff k) fun j j' h => hL ?_
    refine (hα j).symm.trans (adjoin_eq_of_minpoly_eq ?_ (hα j'))
    refine ((ext_iff_natDegree_le (hmj j).le (hmj j').le).2 fun k hk => ?_).symm
    exact congrFun h ⟨k, Nat.lt_succ_of_le hk⟩
  let c : ℕ ↪ K := Infinite.natEmbedding K
  -- multiply the minimal polynomials by `X` if the degree is divisible by `p`
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℕ, ¬ p ∣ m + ε ∧ (ε = 0 ∨ 2 ≤ m ∧ ε = 1) := by
    have hp : p.Prime := Fact.out
    by_cases h : p ∣ m
    · exact ⟨1, fun h₁ => hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h).1 h₁)),
        .inr ⟨hp.two_le.trans (Nat.le_of_dvd hm0.bot_lt h), rfl⟩⟩
    · exact ⟨0, h, .inl rfl⟩
  let q (j : ℕ) : K[X] := minpoly K (α j) * X ^ ε
  have hq (j : ℕ) : (q j).Monic := (minpoly.monic (hint j)).mul (monic_X_pow ε)
  have hqn (j : ℕ) : (q j).natDegree = m + ε := by
    rw [(minpoly.monic (hint j)).natDegree_mul (monic_X_pow ε), hmj, natDegree_X_pow]
  have hqs (j : ℕ) : (q j).Separable := by
    have h₁ : (minpoly K (α j)).Separable := by
      have hαL : α j ∈ L j := hα j ▸ mem_adjoin_simple_self K (α j)
      have := Algebra.IsSeparable.isSeparable K (⟨α j, hαL⟩ : L j)
      rwa [IsSeparable, ← minpoly.algebraMap_eq (algebraMap (L j) Ω).injective] at this
    rcases hε' with rfl | ⟨h2, rfl⟩
    · simpa [q] using h₁
    · refine h₁.mul (by simpa using separable_X) ?_
      refine (minpoly.irreducible (hint j)).coprime_iff_not_dvd.2 fun h₂ => ?_
      have h₃ := natDegree_le_of_dvd h₂ (pow_ne_zero _ X_ne_zero)
      rw [hmj, natDegree_X_pow] at h₃
      omega
  obtain ⟨φ, hφ⟩ := exists_formula_areInverse.{u} (m + ε)
  refine h.not_hasTreePropertyTwo φ (Theory.hasTreePropertyTwo_of_forall_exists_isArray
    (k := 2) fun N => ⟨K, inferInstance, inferInstance, inferInstance, ?_⟩)
  -- for all paths through an array with `N + 1` rows and columns there is a solution, up to a power
  -- of the Frobenius homomorphism
  obtain ⟨e, he⟩ := exists_forall_relations p hK.hasHypersurfacePoints hε
    (c := fun i : Fin (N + 1) => c i) (c.injective.comp Fin.val_injective)
    (q := fun (f : Fin (N + 1) → Fin (N + 1)) i => q (f i)) (fun _ _ => hq _) (fun _ _ => hqn _)
    fun _ _ => hqs _
  let q' (j : ℕ) : K[X] := (q j).map (iterateFrobenius K p e)
  have hq' (j : ℕ) : (q' j).Monic := (hq j).map _
  have hqn' (j : ℕ) : (q' j).natDegree = m + ε := ((hq j).natDegree_map _).trans (hqn j)
  have hLq (j : ℕ) : adjoin K ((q' j).rootSet Ω) = L j := by
    have h₁ : adjoin K ((q j).rootSet Ω) = L j := adjoin_rootSet_minpoly_mul (hα j) ε
    have h₂ : Algebra.IsSeparable K (adjoin K ((q j).rootSet Ω)) := by
      rw [h₁]
      infer_instance
    rw [rootSet_map_iterateFrobenius, ← adjoin_eq_adjoin_pow_expChar_pow_of_isSeparable, h₁]
  let b (i j : Fin (N + 1)) : Fin (m + ε + 1) → K :=
    Fin.cons (c i ^ p ^ e) fun k => (q' j).coeff k
  have hqb (i j : Fin (N + 1)) : monicPoly (fun k : Fin (m + ε) => b i j k.succ) = q' j := by
    simpa [b] using monicPoly_coeff (hq' j) (hqn' j)
  have hb : φ.IsArray 2 b := by
    refine ⟨?_, fun f => ?_⟩
    · -- two formulas in a row are inconsistent
      rintro i J hJ ⟨t, ht⟩
      have hn0 : 0 < m + ε := Nat.add_pos_left hm0.bot_lt ε
      have hdeg : (C (c i ^ p ^ e)).degree < (monicPoly t).degree := by
        refine degree_C_le.trans_lt ?_
        rw [degree_eq_natDegree (monic_monicPoly t).ne_zero, natDegree_monicPoly]
        exact_mod_cast hn0
      have hr : (monicPoly t - C (c i ^ p ^ e)).Monic := (monic_monicPoly t).sub_of_left hdeg
      have hrn : (monicPoly t - C (c i ^ p ^ e)).natDegree = m + ε := by
        rw [natDegree_sub_eq_left_of_natDegree_lt (by
          rw [natDegree_C, natDegree_monicPoly]; exact hn0), natDegree_monicPoly]
      have key (j : Fin (N + 1)) (hj : j ∈ J) :
          adjoin K ((monicPoly t - C (c i ^ p ^ e)).rootSet Ω) = L j := by
        obtain ⟨u, v, h₁, h₂⟩ := (hφ K _ _).1 (ht j hj)
        rw [hqb] at h₁ h₂
        exact (adjoin_rootSet_eq hr (hrn.trans (hqn' j).symm) ((hqs j).map) h₁ h₂).trans (hLq j)
      obtain ⟨j, j', hne, rfl⟩ := Finset.card_eq_two.1 hJ
      exact hne (Fin.ext (hL ((key j (by simp)).symm.trans (key j' (by simp)))))
    · -- paths
      obtain ⟨r, u, v, hr, hrn, hrel⟩ := he f
      refine ⟨fun k => r.coeff k, fun i => (hφ K _ _).2 ?_⟩
      obtain ⟨hu, hv, h₁, h₂⟩ := hrel i
      refine ⟨fun k => (u i).coeff k, fun k => (v i).coeff k, ?_, ?_⟩
      · rw [hqb, monicPoly_coeff hr hrn, lowPoly_coeff hu]
        exact h₁
      · rw [hqb, lowPoly_coeff hu, lowPoly_coeff hv]
        exact h₂
  exact ⟨_, hb.comp Fin.castSuccEmb Fin.castSuccEmb⟩

end P0048
