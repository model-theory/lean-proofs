module

public import Mathlib.RingTheory.Ideal.Height
public import TauCeti.RingTheory.CohenMacaulay.Ring
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.AlgebraicGeometry.PuncturedSpectrum.Connected
import TauCeti.RingTheory.CohenMacaulay.Codimension
import TauCeti.RingTheory.CohenMacaulay.Quotient
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Components of a complete intersection meet in codimension one

Let `R` be a Cohen–Macaulay ring, for example a polynomial ring over a field, and let `f` be a
family of `c` elements of `R`. Let `m` be a prime ideal such that all minimal primes of the ideal
`(f)` that are contained in `m` have height `c`. If these minimal primes are divided into two
classes that are not empty, then two of them that belong to different classes meet in codimension
one inside `m`: there are a minimal prime `z` in the first class, a minimal prime `z'` in the second
class and a prime `r ≤ m` of height at most `c + 1` that contains `z` and `z'`
(`Ideal.exists_height_le_of_minimalPrimes`).

This is Hartshorne's theorem that a complete intersection is connected in codimension one. In the
proof `r` is a minimal prime of the sum of two ideals, the intersections of the minimal primes of
the two classes. The dimension of the local ring of `R / (f)` at `r` is the height of `r` minus `c`.
If it were at least two, then the punctured spectrum of this ring would be connected, because the
ring is Cohen–Macaulay. But it is the disjoint union of two nonempty closed sets, which belong to
the two classes.

## References

* R. Hartshorne, *Complete intersections and connectedness*, Amer. J. Math. 84 (1962), 497–508.
-/

public section

open Ideal IsLocalRing

universe u

/-- The local form of the theorem: let `A` be a noetherian local ring that is Cohen–Macaulay, and
let `I` and `J` be ideals such that every prime ideal contains `I` or `J`, and only the maximal
ideal contains both. If there are primes different from the maximal ideal that contain `I`, and
others that contain `J`, then `A` has dimension at most one. -/
theorem IsLocalRing.ringKrullDim_le_one_of_disconnected {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (hA : Module.IsCohenMacaulay A A) {I J : Ideal A}
    (h : ∀ P : Ideal A, P.IsPrime → I ≤ P ∨ J ≤ P)
    (h' : ∀ P : Ideal A, P.IsPrime → I ≤ P → J ≤ P → P = maximalIdeal A)
    (hI : ∃ P : Ideal A, P.IsPrime ∧ I ≤ P ∧ P ≠ maximalIdeal A)
    (hJ : ∃ P : Ideal A, P.IsPrime ∧ J ≤ P ∧ P ≠ maximalIdeal A) : ringKrullDim A ≤ 1 := by
  by_contra hdim
  -- the depth is at least two, so the punctured spectrum is connected
  have hdepth : 2 ≤ IsLocalRing.depth (ModuleCat.of A A) := by
    have h₁ := hA.depth_eq
    rw [Module.supportDim_self_eq_ringKrullDim] at h₁
    rw [← h₁, not_le] at hdim
    have h₂ : (1 : ℕ∞) < IsLocalRing.depth (ModuleCat.of A A) := by exact_mod_cast hdim
    simpa [one_add_one_eq_two] using Order.add_one_le_of_lt h₂
  have hc := TauCeti.IsLocalRing.connectedSpace_puncturedSpectrum A hdepth
  have hc' : IsConnected
      (SetLike.coe (TauCeti.IsLocalRing.puncturedSpectrum A) : Set (PrimeSpectrum A)) :=
    isConnected_iff_connectedSpace.2 hc
  rw [TauCeti.IsLocalRing.coe_puncturedSpectrum] at hc'
  -- it is the union of two disjoint closed subsets that are not empty
  obtain ⟨P₁, hP₁, hIP₁, hne₁⟩ := hI
  obtain ⟨P₂, hP₂, hJP₂, hne₂⟩ := hJ
  obtain ⟨P, hP, hP'⟩ := isPreconnected_closed_iff.1 hc'.isPreconnected _ _
    (PrimeSpectrum.isClosed_zeroLocus (I : Set A)) (PrimeSpectrum.isClosed_zeroLocus (J : Set A))
    (fun P _ => (h P.asIdeal P.isPrime).imp id id)
    ⟨⟨P₁, hP₁⟩, fun h => hne₁ (congrArg PrimeSpectrum.asIdeal h), hIP₁⟩
    ⟨⟨P₂, hP₂⟩, fun h => hne₂ (congrArg PrimeSpectrum.asIdeal h), hJP₂⟩
  exact hP (PrimeSpectrum.ext (h' P.asIdeal P.isPrime hP'.1 hP'.2))

/-- The primes of the quotient by `S` of the localization of `R` at the prime `r` correspond to the
primes of `R` between `S` and `r`. -/
private theorem exists_comap_eq_of_le {R : Type u} [CommRing R] {S r p : Ideal R} [r.IsPrime]
    [p.IsPrime] (hS : S ≤ p) (hr : p ≤ r) :
    ∃ P : Ideal (Localization.AtPrime r ⧸ S.map (algebraMap R (Localization.AtPrime r))),
      P.IsPrime ∧ P.comap ((Ideal.Quotient.mk _).comp (algebraMap R (Localization.AtPrime r))) =
        p := by
  have hd : Disjoint (r.primeCompl : Set R) p := Set.disjoint_left.2 fun x hx hx' => hx (hr hx')
  have h₁ := IsLocalization.isPrime_of_isPrime_disjoint r.primeCompl (Localization.AtPrime r) p
    ‹_› hd
  have h₂ : (p.map (algebraMap R (Localization.AtPrime r))).comap (algebraMap R _) = p :=
    IsLocalization.under_map_of_isPrime_disjoint r.primeCompl (Localization.AtPrime r) ‹_› hd
  have h₃ : RingHom.ker (Ideal.Quotient.mk (S.map (algebraMap R (Localization.AtPrime r)))) ≤
      p.map (algebraMap R (Localization.AtPrime r)) := by
    rw [Ideal.mk_ker]
    exact Ideal.map_mono hS
  refine ⟨(p.map (algebraMap R (Localization.AtPrime r))).map (Ideal.Quotient.mk _),
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective h₃, ?_⟩
  rw [← Ideal.comap_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, sup_eq_left.2 h₃, h₂]

/-- A prime of the quotient by `S` of the localization of `R` at the prime `r` that lies over `r` is
the maximal ideal. -/
private theorem eq_maximalIdeal_of_comap_eq {R : Type u} [CommRing R] {S r : Ideal R} [r.IsPrime]
    [IsLocalRing (Localization.AtPrime r ⧸ S.map (algebraMap R (Localization.AtPrime r)))]
    {P : Ideal (Localization.AtPrime r ⧸ S.map (algebraMap R (Localization.AtPrime r)))}
    (hP : P.IsPrime)
    (h : P.comap ((Ideal.Quotient.mk _).comp (algebraMap R (Localization.AtPrime r))) = r) :
    P = maximalIdeal _ := by
  refine le_antisymm (le_maximalIdeal hP.ne_top) fun x hx => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq r.primeCompl y
  have ha : a ∈ r := by
    by_contra ha
    refine (mem_maximalIdeal _).1 hx (IsUnit.map _ ?_)
    exact (IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime r) r a s).2 ha
  rw [← h, Ideal.mem_comap, RingHom.comp_apply] at ha
  rw [IsLocalization.mk'_eq_mul_mk'_one, map_mul]
  exact P.mul_mem_right _ ha

/-- **Krull's height theorem** for a family of `c` elements: a minimal prime of the ideal that they
generate has height at most `c`. -/
theorem Ideal.height_le_of_mem_minimalPrimes_span_range {R : Type u} [CommRing R]
    [IsNoetherianRing R] {c : ℕ} {f : Fin c → R} {p : Ideal R}
    (hp : p ∈ (span (Set.range f)).minimalPrimes) : p.height ≤ c := by
  refine (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ p hp).trans ?_
  have h₁ : (span (Set.range f)).spanRank.toENat ≤ (Set.range f).encard :=
    (Submodule.spanRank_toENat_eq_iInf_encard _).trans_le
      (iInf₂_le (f := fun (s : Set R) (_ : Submodule.span R s = span (Set.range f)) => s.encard)
        (Set.range f) rfl)
  refine h₁.trans ?_
  rw [← Set.image_univ]
  exact (Set.encard_image_le f _).trans (by simp)

/-- **Components of a complete intersection meet in codimension one.** Let `R` be a Cohen–Macaulay
ring, let `f` be a family of `c` elements of `R`, and let `m` be a prime ideal such that the minimal
primes of `(f)` that are contained in `m` have height at least `c`. Let these minimal primes be
divided into two classes that are not empty, those with the property `p` and the others. Then there
are a minimal prime `z` in the first class, a minimal prime `z'` in the second class, and a prime
ideal `r ≤ m` of height at most `c + 1` that contains `z` and `z'`. -/
theorem Ideal.exists_height_le_of_minimalPrimes {R : Type u} [CommRing R]
    [TauCeti.Ring.IsCohenMacaulay R] {c : ℕ} (f : Fin c → R) (m : Ideal R) [m.IsPrime]
    (hf : ∀ p ∈ (span (Set.range f)).minimalPrimes, p ≤ m → (c : ℕ∞) ≤ p.height)
    (p : Ideal R → Prop) (h₁ : ∃ z ∈ (span (Set.range f)).minimalPrimes, z ≤ m ∧ p z)
    (h₂ : ∃ z ∈ (span (Set.range f)).minimalPrimes, z ≤ m ∧ ¬ p z) :
    ∃ z ∈ (span (Set.range f)).minimalPrimes, p z ∧
      ∃ z' ∈ (span (Set.range f)).minimalPrimes, ¬ p z' ∧
        ∃ r : Ideal R, r.IsPrime ∧ r ≤ m ∧ z ≤ r ∧ z' ≤ r ∧ r.height ≤ c + 1 := by
  set S : Ideal R := span (Set.range f) with hS
  -- the intersections of the minimal primes of the two classes, and a minimal prime `r` of the sum
  let Q (b : Prop) : Set (Ideal R) := {q ∈ S.minimalPrimes | q ≤ m ∧ (p q ↔ b)}
  have hQf (b) : (Q b).Finite :=
    (S.finite_minimalPrimes_of_isNoetherianRing R).subset fun q hq => hq.1
  have hQm (b) (h : (Q b).Nonempty) : sInf (Q b) ≤ m := by
    obtain ⟨z, hz⟩ := h
    exact (sInf_le hz).trans hz.2.1
  obtain ⟨z₁, hz₁, hz₁m, hpz₁⟩ := h₁
  obtain ⟨z₂, hz₂, hz₂m, hpz₂⟩ := h₂
  obtain ⟨r, hr, hrm⟩ := Ideal.exists_minimalPrimes_le
    (sup_le (hQm True ⟨z₁, hz₁, hz₁m, iff_true_intro hpz₁⟩)
      (hQm False ⟨z₂, hz₂, hz₂m, iff_false_intro hpz₂⟩))
  have hrp : r.IsPrime := hr.1.1
  have hQr (b) (h : sInf (Q b) ≤ r) : ∃ z' ∈ Q b, z' ≤ r := by
    rw [← (hQf b).coe_toFinset, ← Finset.inf_id_eq_sInf] at h
    obtain ⟨z', hz', h⟩ := (Ideal.IsPrime.inf_le' hrp).1 h
    exact ⟨z', (hQf b).mem_toFinset.1 hz', h⟩
  obtain ⟨z, hz, hzr⟩ := hQr True (le_sup_left.trans hr.1.2)
  obtain ⟨z', hz', hz'r⟩ := hQr False (le_sup_right.trans hr.1.2)
  refine ⟨z, hz.1, hz.2.2.2 trivial, z', hz'.1, fun h => hz'.2.2.1 h, r, hrp, hrm, hzr, hz'r, ?_⟩
  by_contra hh
  rw [not_le] at hh
  have hSr : S ≤ r := hz.1.1.2.trans hzr
  -- the local ring `A` of `R / (f)` at `r` is Cohen–Macaulay
  set A₀ := Localization.AtPrime r with hA₀
  set T : Ideal A₀ := S.map (algebraMap R A₀) with hT
  have hTm : T ≤ maximalIdeal A₀ := by
    rw [hT, Ideal.map_le_iff_le_comap]
    exact hSr.trans (IsLocalization.AtPrime.under_maximalIdeal A₀ r).ge
  have hTtop : T ≠ ⊤ := fun h => (maximalIdeal.isMaximal A₀).ne_top (top_le_iff.1 (h ▸ hTm))
  have : Nontrivial (A₀ ⧸ T) := Ideal.Quotient.nontrivial_iff.2 hTtop
  have : IsLocalRing (A₀ ⧸ T) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hA₀c : Module.IsCohenMacaulay A₀ A₀ :=
    TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization r
  have hTh : T.height = c := by
    refine le_antisymm ?_ ((le_iInf₂ fun P hP => ?_).trans_eq T.height_eq_inf_minimalPrimes.symm)
    · refine (T.height_le_spanFinrank hTtop).trans ?_
      have h₁ : T = span (Set.range fun i => algebraMap R A₀ (f i)) := by
        rw [hT, hS, Ideal.map_span, ← Set.range_comp]
        rfl
      rw [h₁]
      refine Nat.cast_le.2 ((Submodule.spanFinrank_span_le_ncard_of_finite
        (Set.finite_range _)).trans ?_)
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans (by simp)
    · have hPp : P.IsPrime := hP.1.1
      have hPr : P.under R ≤ r :=
        (Ideal.comap_mono (le_maximalIdeal hPp.ne_top)).trans
          (IsLocalization.AtPrime.under_maximalIdeal A₀ r).le
      obtain ⟨p₀, hp₀, hp₀P⟩ := Ideal.exists_minimalPrimes_le (I := S) (J := P.under R)
        (Ideal.map_le_iff_le_comap.1 hP.1.2)
      rw [← IsLocalization.height_under r.primeCompl P]
      exact (hf p₀ hp₀ (hp₀P.trans (hPr.trans hrm))).trans (Ideal.height_mono hp₀P)
  have hdim : ringKrullDim (A₀ ⧸ T) + c = r.height := by
    have h₁ := hA₀c.height_add_ringKrullDim_quotient_of_ne_top hTtop
    rw [hTh, IsLocalization.AtPrime.ringKrullDim_eq_height r A₀] at h₁
    rw [← h₁, add_comm]
    rfl
  have hAc : Module.IsCohenMacaulay (A₀ ⧸ T) (A₀ ⧸ T) := by
    refine hA₀c.of_surjective_of_ringKrullDim_add_length_eq Ideal.Quotient.mk_surjective
      (List.ofFn fun i => algebraMap R A₀ (f i)) ?_ ?_
    · rw [Ideal.ofList_ofFn]
      refine (Ideal.mk_ker (I := T)).trans ?_
      rw [hT, hS, Ideal.map_span, ← Set.range_comp]
      rfl
    · rw [List.length_ofFn, hdim, IsLocalization.AtPrime.ringKrullDim_eq_height r A₀]
  -- so its dimension is at most one, because the primes of the two classes disconnect it
  set φ : R →+* A₀ ⧸ T := (Ideal.Quotient.mk T).comp (algebraMap R A₀) with hφ
  have hPr : ∀ P : Ideal (A₀ ⧸ T), P.IsPrime → P.comap φ ≤ r := fun P hP => by
    rw [hφ, ← Ideal.comap_comap]
    exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
      (IsLocalization.AtPrime.under_maximalIdeal A₀ r).le
  have hSP : ∀ P : Ideal (A₀ ⧸ T), S ≤ P.comap φ := fun P x hx => by
    rw [Ideal.mem_comap, hφ, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hx)]
    exact P.zero_mem
  have hne' : ∀ p ∈ S.minimalPrimes, ∀ P : Ideal (A₀ ⧸ T), P.comap φ = p →
      P ≠ maximalIdeal (A₀ ⧸ T) := by
    rintro p hp P hPp rfl
    have h₁ := Ideal.height_le_of_mem_minimalPrimes_span_range hp
    have h₂ : p = r := by
      rw [← hPp, hφ, ← Ideal.comap_comap]
      rw [show (maximalIdeal (A₀ ⧸ T)).comap (Ideal.Quotient.mk T) = maximalIdeal A₀ from
        eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)]
      exact IsLocalization.AtPrime.under_maximalIdeal A₀ r
    rw [h₂] at h₁
    exact (hh.trans_le h₁).not_ge (by exact_mod_cast Nat.le_succ c)
  have : IsNoetherianRing A₀ := IsLocalization.isNoetherianRing r.primeCompl A₀ inferInstance
  have : IsNoetherianRing (A₀ ⧸ T) :=
    isNoetherianRing_of_surjective _ _ _ Ideal.Quotient.mk_surjective
  have hle : ringKrullDim (A₀ ⧸ T) ≤ 1 := by
    refine IsLocalRing.ringKrullDim_le_one_of_disconnected hAc (I := (sInf (Q True)).map φ)
      (J := (sInf (Q False)).map φ) (fun P hP => ?_) (fun P hP h₁ h₂ => ?_) ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      have hPp : (P.comap φ).IsPrime := hP.comap φ
      obtain ⟨p₀, hp₀, hp₀P⟩ := Ideal.exists_minimalPrimes_le (hSP P)
      have hp₀m := hp₀P.trans ((hPr P hP).trans hrm)
      by_cases h : p p₀
      · exact .inl ((sInf_le (show p₀ ∈ Q True from
          ⟨hp₀, hp₀m, iff_true_intro h⟩)).trans hp₀P)
      · exact .inr ((sInf_le (show p₀ ∈ Q False from
          ⟨hp₀, hp₀m, iff_false_intro h⟩)).trans hp₀P)
    · rw [Ideal.map_le_iff_le_comap] at h₁ h₂
      exact eq_maximalIdeal_of_comap_eq hP
        (le_antisymm (hPr P hP) (hr.2 ⟨hP.comap φ, sup_le h₁ h₂⟩ (hPr P hP)))
    · have : z.IsPrime := hz.1.1.1
      obtain ⟨P, hP, hPz⟩ := exists_comap_eq_of_le hz.1.1.2 hzr
      exact ⟨P, hP, Ideal.map_le_iff_le_comap.2 ((sInf_le hz).trans hPz.ge), hne' z hz.1 P hPz⟩
    · have : z'.IsPrime := hz'.1.1.1
      obtain ⟨P, hP, hPz⟩ := exists_comap_eq_of_le hz'.1.1.2 hz'r
      exact ⟨P, hP, Ideal.map_le_iff_le_comap.2 ((sInf_le hz').trans hPz.ge),
        hne' z' hz'.1 P hPz⟩
  have h₁ : ((r.height : ℕ∞) : WithBot ℕ∞) ≤ ((c + 1 : ℕ∞) : WithBot ℕ∞) := by
    rw [← hdim, add_comm (c : ℕ∞) 1]
    exact add_le_add_left hle _
  exact hh.not_ge (WithBot.coe_le_coe.1 h₁)
