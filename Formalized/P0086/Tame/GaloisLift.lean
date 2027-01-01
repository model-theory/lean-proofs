module

public import Formalized.P0086.Tame.TrivialRamification
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# P0086: automorphisms over a relatively closed subfield

Let `C ⊆ U ⊆ Ω` be fields such that `Ω` is an algebraic closure of `U` and every element of `U` that
is algebraic over `C` lies in `C`. Then every automorphism of a finite Galois extension of `C` in
`Ω` extends to an automorphism of `Ω` over `U` (`P0086.Tame.exists_algEquiv_forall_eq`).

If moreover `Ω` has a valuation such that `U` is henselian, then the extension of an element of the
ramification group can be chosen such that it does not move the residues of finitely many given
elements, if these residues are algebraic over the residue field of `C`
(`P0086.Tame.exists_algEquiv_forall_valuation_sub_lt_one`). This is the main step in the proof that
certain subfields of tame fields are tame.
-/

@[expose] public section

open IsLocalRing Module Polynomial IntermediateField ValuationSubring

namespace P0086.Tame

variable {C U Ω : Type*} [Field C] [Field U] [Field Ω] [Algebra C U] [Algebra U Ω] [Algebra C Ω]
  [IsScalarTower C U Ω]

/-- The minimal polynomial over `C` is the minimal polynomial over `U`. -/
theorem minpoly_eq_map (hrel : ∀ y : U, IsAlgebraic C y → ∃ c : C, algebraMap C U c = y) {x : Ω}
    (hx : IsAlgebraic C x) : minpoly U x = (minpoly C x).map (algebraMap C U) := by
  have hxC := hx.isIntegral
  have hxU : IsIntegral U x := hxC.tower_top
  have hp := minpoly.monic hxC
  have hq := minpoly.monic hxU
  have hdvd : minpoly U x ∣ (minpoly C x).map (algebraMap C U) := by
    refine minpoly.dvd U x ?_
    rw [aeval_map_algebraMap, minpoly.aeval]
  -- the coefficients of the minimal polynomial over `U` lie in `C`
  have hlift : minpoly U x ∈ lifts (algebraMap C U) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    obtain ⟨c, hc⟩ := hrel _ (isIntegral_coeff_of_dvd _ _ hp hq hdvd i).isAlgebraic
    exact ⟨c, hc⟩
  obtain ⟨r, hr, -, hrm⟩ := lifts_and_natDegree_eq_and_monic hlift hq
  have hrx : aeval x r = 0 := by
    rw [← aeval_map_algebraMap U, hr, minpoly.aeval]
  have h1 : (minpoly C x).map (algebraMap C U) ∣ minpoly U x := by
    rw [← hr]
    exact map_dvd _ (minpoly.dvd C x hrx)
  exact eq_of_monic_of_associated hq (hp.map _) (associated_of_dvd_dvd hdvd h1)

/-- **Extension of automorphisms.** -/
theorem exists_algEquiv_forall_eq [IsAlgClosed Ω] [Algebra.IsAlgebraic U Ω]
    (hrel : ∀ y : U, IsAlgebraic C y → ∃ c : C, algebraMap C U c = y) {N : IntermediateField C Ω}
    [FiniteDimensional C N] [Algebra.IsSeparable C N] (g : N ≃ₐ[C] N) :
    ∃ σ : Ω ≃ₐ[U] Ω, ∀ x : N, σ x = g x := by
  have : IsAlgClosure U Ω := ⟨inferInstance, inferInstance⟩
  have : Normal U Ω := IsAlgClosure.normal U Ω
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element C N
  have hθalg : IsAlgebraic C (θ : Ω) := (Algebra.IsAlgebraic.isAlgebraic θ).algebraMap
  -- `θ` and `g θ` are conjugate over `U`
  have hroot : aeval (g θ : Ω) (minpoly U (θ : Ω)) = 0 := by
    rw [minpoly_eq_map hrel hθalg, aeval_map_algebraMap,
      show minpoly C (θ : Ω) = minpoly C θ from (minpoly_eq θ).symm]
    have h1 : aeval (g θ) (minpoly C θ) = 0 := by
      rw [aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
    exact (aeval_algebraMap_apply Ω (g θ) _).trans (by rw [h1, map_zero])
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := U) (x := (g θ : Ω)) (y := (θ : Ω))
    hθalg.isIntegral.tower_top.isAlgebraic hroot
  refine ⟨σ, fun x => ?_⟩
  -- two homomorphisms from `N` that agree at `θ`
  have h2 : ((σ.toAlgHom.restrictScalars C).comp N.val) = N.val.comp (g : N →ₐ[C] N) := by
    have h3 : Algebra.adjoin C {θ} = ⊤ := by
      rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic θ), hθ,
        top_toSubalgebra]
    exact AlgHom.ext_of_adjoin_eq_top h3 fun x hx => by
      rw [Set.mem_singleton_iff.1 hx]
      exact hσ
  exact DFunLike.congr_fun h2 x

/-- Over a henselian field automorphisms do not change the values of algebraic elements. -/
theorem valuation_algEquiv_apply [Algebra.IsAlgebraic U Ω] {O : ValuationSubring Ω}
    [HenselianLocalRing (O.comap (algebraMap U Ω))] (σ : Ω ≃ₐ[U] Ω) (x : Ω) :
    O.valuation (σ x) = O.valuation x :=
  valuation_algEquiv (rfl : O.comap (algebraMap U Ω) = _) σ x

/-- An element whose residue is algebraic over the residue field of `C` has the residue of an
element that is algebraic over `C`. -/
theorem exists_isAlgebraic_valuation_sub_lt_one [IsAlgClosed Ω] {O : ValuationSubring Ω} {β : O}
    (hβ : (residueFieldMap (rfl : O.comap (algebraMap C Ω) = _)).IsIntegralElem (residue O β)) :
    ∃ β' : Ω, IsAlgebraic C β' ∧ O.valuation (β - β') < 1 := by
  let V := O.comap (algebraMap C Ω)
  -- lift the polynomial
  obtain ⟨q, hq, hq0⟩ := hβ
  obtain ⟨p, hpq, hpdeg, hp⟩ := lifts_and_natDegree_eq_and_monic (f := residue V)
    ((lifts_iff_coeff_lifts q).2 fun i => residue_surjective (q.coeff i)) hq
  let P : Ω[X] := p.map ((algebraMap C Ω).comp V.subtype)
  have hP : P.Monic := hp.map _
  have hval : O.valuation (P.eval (β : Ω)) < 1 := by
    let y : O := eval₂ (restrictAlgebraMap (rfl : O.comap (algebraMap C Ω) = V)) β p
    have h1 : P.eval (β : Ω) = y := by
      change _ = O.subtype (eval₂ _ β p)
      rw [hom_eval₂, eval_map]
      rfl
    rw [h1, ← valuation_lt_one_iff, ← residue_eq_zero_iff]
    change residue O (eval₂ _ β p) = 0
    rw [hom_eval₂]
    rw [← hpq, eval₂_map] at hq0
    exact hq0
  -- one of the roots has the same residue
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hP] at hval
  by_contra! hno
  refine absurd hval (not_lt.2 ?_)
  rw [map_multiset_prod, Multiset.map_map]
  refine Multiset.one_le_prod_of_one_le fun r hr => ?_
  obtain ⟨β', hβ', rfl⟩ := Multiset.mem_map.1 hr
  refine hno β' ⟨p.map V.subtype, ?_, ?_⟩
  · exact (hp.map _).ne_zero
  · rw [aeval_def, eval₂_map]
    have h1 := (mem_roots hP.ne_zero).1 hβ'
    rwa [IsRoot.def, eval_map] at h1

variable [PerfectField C] [IsAlgClosed Ω] [Algebra.IsAlgebraic U Ω]
  (hrel : ∀ y : U, IsAlgebraic C y → ∃ c : C, algebraMap C U c = y)
  {O : ValuationSubring Ω} [HenselianLocalRing (O.comap (algebraMap C Ω))]
  {N : IntermediateField C Ω} [FiniteDimensional C N] [IsGalois C N] {g : N ≃ₐ[C] N}
  (hg : g ∈ (O.comap (algebraMap N Ω)).ramificationGroup C)

include hrel hg

/-- **Extension of elements of the ramification group.** Let `g` be an element of the ramification
group of a finite Galois extension of `C`, and let `T` be a finite set of elements that are
algebraic over `C`. Then `g` extends to an automorphism of `Ω` over `U` that moves no element
`y ≠ 0` of `C(T)` by an element of the value of `y`. -/
theorem exists_algEquiv_forall_valuation_sub_lt {T : Set Ω} (hT : T.Finite)
    (hTC : ∀ x ∈ T, IsAlgebraic C x) :
    ∃ σ : Ω ≃ₐ[U] Ω, (∀ x : N, σ x = g x) ∧
      ∀ y ∈ adjoin C T, y ≠ 0 → O.valuation (σ y - y) < O.valuation y := by
  -- a finite Galois extension that contains `N` and `T`
  let b := finBasis C N
  obtain ⟨N', hfin, hgal, hN'⟩ := exists_isGalois_forall_mem (C := C)
    (hT.union (Set.finite_range fun i => (b i : Ω))) (by
      rintro x (hx | ⟨i, rfl⟩)
      · exact hTC x hx
      · exact (Algebra.IsAlgebraic.isAlgebraic (b i)).algebraMap)
  have hNN' : N ≤ N' := by
    intro x hx
    have h1 : N.val (∑ i, b.repr ⟨x, hx⟩ i • b i) ∈ N' := by
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      rw [map_smul]
      exact N'.smul_mem (hN' (Or.inr ⟨i, rfl⟩))
    rwa [b.sum_repr] at h1
  let _ : Algebra N N' := (inclusion hNN').toAlgebra
  have hNT : IsScalarTower C N N' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcomap : (O.comap (algebraMap N' Ω)).comap (algebraMap N N') = O.comap (algebraMap N Ω) := by
    rw [ValuationSubring.comap_comap]
    rfl
  have hCN' : (O.comap (algebraMap N' Ω)).comap (algebraMap C N') = O.comap (algebraMap C Ω) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  obtain ⟨g', hg', hgg'⟩ := exists_mem_ramificationGroup_restrictNormalHom_eq
    (B := O.comap (algebraMap N' Ω)) (E := N) (g := g) hCN' (hcomap ▸ hg)
  obtain ⟨σ, hσ⟩ := exists_algEquiv_forall_eq hrel g'
  refine ⟨σ, fun x => ?_, fun y hy hy0 => ?_⟩
  · have h1 := hσ (algebraMap N N' x)
    have h2 : algebraMap N N' (AlgEquiv.restrictNormalHom N g' x) = g' (algebraMap N N' x) :=
      AlgEquiv.restrictNormal_commutes g' N x
    rw [← h2, hgg'] at h1
    exact h1
  · have hyN' : y ∈ N' := (adjoin_le_iff.2 fun x hx => hN' (Or.inl hx)) hy
    have h3 := (mem_ramificationGroup_iff_valuation_sub_lt.1 hg').2 ⟨y, hyN'⟩
      fun h => hy0 (congrArg Subtype.val h)
    rw [← valuation_algebraMap_lt_iff (rfl : O.comap (algebraMap N' Ω) = _), map_sub] at h3
    rw [show σ y = σ ((⟨y, hyN'⟩ : N') : Ω) from rfl, hσ]
    exact h3

/-- **Elements of the ramification group do not move algebraic residues.** Let `g` be an element of
the ramification group of a finite Galois extension of `C`, and let `T` be a finite set of integral
elements whose residues are algebraic over the residue field of `C`. Then `g` extends to an
automorphism of `Ω` over `U` that does not change the residues of the elements of `T`. -/
theorem exists_algEquiv_forall_valuation_sub_lt_one
    [HenselianLocalRing (O.comap (algebraMap U Ω))] {T : Set O} (hT : T.Finite)
    (hTC : ∀ β ∈ T,
      (residueFieldMap (rfl : O.comap (algebraMap C Ω) = _)).IsIntegralElem (residue O β)) :
    ∃ σ : Ω ≃ₐ[U] Ω, (∀ x : N, σ x = g x) ∧ ∀ β ∈ T, O.valuation (σ β - β) < 1 := by
  choose! β' hβ'alg hβ' using fun β hβ => exists_isAlgebraic_valuation_sub_lt_one (hTC β hβ)
  obtain ⟨σ, hσ, hσT⟩ := exists_algEquiv_forall_valuation_sub_lt hrel hg (hT.image β') (by
    rintro _ ⟨β, hβ, rfl⟩
    exact hβ'alg β hβ)
  refine ⟨σ, hσ, fun β hβ => ?_⟩
  have hβ'O : O.valuation (β' β) ≤ 1 := by
    rw [← sub_sub_cancel (β : Ω) (β' β)]
    exact O.valuation.map_sub_le ((O.valuation_le_one_iff _).2 β.2) (hβ' β hβ).le
  have h1 : O.valuation (σ (β' β) - β' β) < 1 := by
    rcases eq_or_ne (β' β) 0 with h0 | h0
    · rw [h0, map_zero, sub_self, map_zero]
      exact zero_lt_one
    · exact (hσT _ (subset_adjoin C _ ⟨β, hβ, rfl⟩) h0).trans_le hβ'O
  rw [show σ β - β = (σ (β - β' β) + (σ (β' β) - β' β)) - (β - β' β) by rw [map_sub]; ring]
  refine O.valuation.map_sub_lt (O.valuation.map_add_lt ?_ h1) (hβ' β hβ)
  rw [valuation_algEquiv_apply]
  exact hβ' β hβ

end P0086.Tame
