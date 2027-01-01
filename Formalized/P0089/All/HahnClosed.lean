module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.GroupTheory.Divisible
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.HahnSeries.Summable
public import TauCeti.RingTheory.HahnSeries.Map
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Lagrange
import PaperLib.RingTheory.NovikovSeries.HahnEmbedding

/-!
# P0089: relatively algebraically closed subfields of fields of series

Let `F` be a perfect field, and let `Γ` be a divisible ordered abelian group, for example `ℚ`. The
field `F⟦Γ⟧` of Hahn series consists of the series `∑ a γ * s ^ γ` with coefficients `a γ` in `F`
and exponents `γ` in `Γ` that have a well-ordered support. Let `L` be a subfield of `F⟦Γ⟧` that
contains `F` and is relatively algebraically closed in `F⟦Γ⟧`. We show: if `K` is any extension
field of `L` in which `F` is relatively algebraically closed, then `L` is relatively algebraically
closed in `K` (`P0089.mem_range_algebraMap_of_isAlgebraic`).

For the proof, let `x ∈ K` be algebraic over `L`, and let `Ω` be an algebraic closure of `F`. The
field `Ω⟦Γ⟧` is algebraically closed, because `Γ` is divisible. This is a theorem of S. Mac Lane,
and its proof in every characteristic is in the library PaperLib. So the minimal polynomial of `x`
over `L` has a zero `β` in `Ω⟦Γ⟧`. The group `Gal(Ω/F)` acts on the coefficients of the series in
`Ω⟦Γ⟧`. The elements of the orbit of `β` are zeros of the same polynomial, and so the orbit is
finite. Let `c` be a coefficient of `β`. Every automorphism that fixes `β` also fixes `c`. By
Lagrange interpolation there is a polynomial `P` with the values `P(σ β) = σ c` on the orbit, and it
is invariant under the group. So its coefficients lie in `L`, and `c = P(β)`
(`P0089.exists_aeval_eq_of_forall_smul_eq`). Since `x` and `β` have the same minimal polynomial over
`L` and `c` is algebraic over `F`, the element `P(x)` of `K` is algebraic over `F`, too. Hence it
lies in `F`, and therefore `c` lies in `F`. So all coefficients of `β` lie in `F`. This shows that
`β` lies in `F⟦Γ⟧` and hence in `L`, and so does `x`.
-/

@[expose] public section

open Polynomial
open scoped HahnSeries

namespace P0089

/-! ### Interpolation on an orbit -/

/-- **Interpolation.** Let a group `G` act on a field `M` by automorphisms over a subfield `L`.
Suppose that every element of `M` that is algebraic over `L` and fixed by `G` lies in `L`. Let `β`
and `γ` be algebraic over `L`, and suppose that every element of `G` that fixes `β` also fixes `γ`.
Then `γ` is the value of a polynomial over `L` at `β`. -/
theorem exists_aeval_eq_of_forall_smul_eq {G L M : Type*} [Group G] [Field L] [Field M]
    [Algebra L M] [MulSemiringAction G M] [SMulCommClass G L M]
    (hL : ∀ z : M, IsAlgebraic L z → (∀ g : G, g • z = z) → z ∈ Set.range (algebraMap L M))
    {β γ : M} (hβ : IsAlgebraic L β) (hγ : IsAlgebraic L γ)
    (h : ∀ g : G, g • β = β → g • γ = γ) : ∃ P : L[X], aeval β P = γ := by
  classical
  -- the orbit of `β` is finite, because it consists of roots of the minimal polynomial
  have halg (g : G) {z : M} (hz : IsAlgebraic L z) : IsAlgebraic L (g • z) :=
    hz.algHom (MulSemiringAction.toAlgHom L M g)
  have hfin : (MulAction.orbit G β).Finite := by
    refine ((minpoly L β).rootSet_finite M).subset ?_
    rintro _ ⟨g, rfl⟩
    rw [mem_rootSet_of_ne (minpoly.ne_zero hβ.isIntegral)]
    have h1 := aeval_algHom_apply (MulSemiringAction.toAlgHom L M g) β (minpoly L β)
    rw [minpoly.aeval, map_zero] at h1
    exact h1
  let s : Finset M := hfin.toFinset
  have hs (g : G) : g • β ∈ s := hfin.mem_toFinset.2 (MulAction.mem_orbit β g)
  -- the function on the orbit that maps `g • β` to `g • γ`
  let r : M → M := fun b => if hb : ∃ g : G, g • β = b then hb.choose • γ else 0
  have hr (g : G) : r (g • β) = g • γ := by
    have hb : ∃ g' : G, g' • β = g • β := ⟨g, rfl⟩
    have h1 := h (g⁻¹ * hb.choose) (by rw [mul_smul, hb.choose_spec, inv_smul_smul])
    rw [mul_smul, inv_smul_eq_iff] at h1
    exact (dite_eq_left hb).trans h1
  -- the polynomial of small degree with these values is invariant
  let P : M[X] := Lagrange.interpolate s id r
  have hP (g : G) : P.eval (g • β) = g • γ :=
    (Lagrange.eval_interpolate_at_node r (Set.injOn_id _) (hs g)).trans (hr g)
  have hd : P.degree < s.card := Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
  have hinv (g : G) : P.map (MulSemiringAction.toRingHom G M g) = P := by
    refine eq_of_degrees_lt_of_eval_finset_eq s (by rwa [degree_map]) hd fun b hb => ?_
    obtain ⟨g', rfl⟩ := hfin.mem_toFinset.1 hb
    have h1 : g' • β = MulSemiringAction.toRingHom G M g ((g⁻¹ * g') • β) := by
      simp [← mul_smul]
    change eval (g' • β) _ = eval (g' • β) _
    rw [hP, h1, eval_map, eval₂_hom, hP]
    simp [← mul_smul]
  -- its coefficients are algebraic over `L`
  have hPA : P ∈ lifts (algebraMap (algebraicClosure L M) M) := by
    have hC {z : M} (hz : IsAlgebraic L z) : C z ∈ lifts (algebraMap (algebraicClosure L M) M) :=
      C_mem_lifts _ (⟨z, mem_algebraicClosure_iff.2 hz⟩ : algebraicClosure L M)
    have hsA {b : M} (hb : b ∈ s) : IsAlgebraic L b := by
      obtain ⟨g, rfl⟩ := hfin.mem_toFinset.1 hb
      exact halg g hβ
    change Lagrange.interpolate s id r ∈ _
    rw [Lagrange.interpolate_apply]
    refine sum_mem fun b hb => mul_mem (hC ?_) (prod_mem fun b' hb' => mul_mem (hC ?_) ?_)
    · obtain ⟨g, rfl⟩ := hfin.mem_toFinset.1 hb
      exact hr g ▸ halg g hγ
    · exact ((hsA hb).sub (hsA (Finset.mem_of_mem_erase hb'))).inv
    · rw [sub_eq_add_neg, ← C_neg]
      exact add_mem (X_mem_lifts _) (hC (hsA (Finset.mem_of_mem_erase hb')).neg)
  -- so they lie in `L`
  obtain ⟨Q, hQ⟩ : ∃ Q : L[X], Q.map (algebraMap L M) = P := by
    rw [← mem_lifts, lifts_iff_coeff_lifts]
    intro n
    obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).1 hPA n
    refine hL _ (hc ▸ mem_algebraicClosure_iff.1 c.2) fun g => ?_
    have h1 := congrArg (fun p : M[X] => p.coeff n) (hinv g)
    simpa using h1
  refine ⟨Q, ?_⟩
  rw [← eval_map_algebraMap, hQ]
  simpa using hP 1

/-! ### Automorphisms of a field of series -/

section Hahn

variable {F Ω Γ : Type*} [Field F] [Field Ω] [Algebra F Ω] [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ]

omit [AddCommGroup Γ] [IsOrderedAddMonoid Γ] in
/-- An automorphism of `Ω` over `F` is applied to the coefficients of a series. -/
theorem coeff_gal_smul (σ : Gal(Ω/F)) (x : Ω⟦Γ⟧) (q : Γ) : (σ • x).coeff q = σ (x.coeff q) := by
  rw [HahnSeries.coeff_smul]
  rfl

/-- The action of an automorphism of `Ω` over `F` on `Ω⟦Γ⟧` is a homomorphism of rings. -/
theorem gal_smul_eq_mapRingHom (σ : Gal(Ω/F)) (x : Ω⟦Γ⟧) :
    σ • x = HahnSeries.mapRingHom (σ : Ω →+* Ω) x := by
  ext q
  rw [coeff_gal_smul, HahnSeries.coeff_mapRingHom]
  rfl

/-- The automorphisms of `Ω` over `F` act on the field `Ω⟦Γ⟧` by automorphisms. -/
noncomputable abbrev galAction : MulSemiringAction Gal(Ω/F) Ω⟦Γ⟧ where
  __ := (inferInstance : DistribMulAction Gal(Ω/F) Ω⟦Γ⟧)
  smul_one σ := by rw [gal_smul_eq_mapRingHom, map_one]
  smul_mul σ x y := by rw [gal_smul_eq_mapRingHom, map_mul, ← gal_smul_eq_mapRingHom,
    ← gal_smul_eq_mapRingHom]

end Hahn

/-! ### Relatively algebraically closed subfields -/

/-- Let `F` be a perfect field, and let `L` be a subfield of the field `F⟦Γ⟧` of series with a
divisible group `Γ` of exponents. Suppose that `L` contains `F`, and that every element of `F⟦Γ⟧`
that is algebraic over `L` belongs to `L`. Let `K` be another extension field of `L`. If every
element of `K` that is algebraic over `F` belongs to `F`, then every element of `K` that is
algebraic over `L` belongs to `L`. -/
theorem mem_range_algebraMap_of_isAlgebraic {F L K Γ : Type*} [Field F] [PerfectField F] [Field L]
    [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [IsDivisibleBy Γ ℕ]
    [Algebra F L] [Algebra L F⟦Γ⟧] [IsScalarTower F L F⟦Γ⟧] [Algebra F K] [Algebra L K]
    [IsScalarTower F L K]
    (hL : ∀ y : F⟦Γ⟧, IsAlgebraic L y → y ∈ Set.range (algebraMap L F⟦Γ⟧))
    (hF : ∀ z : K, IsAlgebraic F z → z ∈ Set.range (algebraMap F K))
    {x : K} (hx : IsAlgebraic L x) : x ∈ Set.range (algebraMap L K) := by
  let Ω := AlgebraicClosure F
  have : IsAlgClosed Ω⟦Γ⟧ := HahnSeries.isAlgClosed_of_isAlgClosed_of_divisibleBy
  let i : F⟦Γ⟧ →+* Ω⟦Γ⟧ := HahnSeries.mapRingHom (algebraMap F Ω)
  let : Algebra L Ω⟦Γ⟧ := (i.comp (algebraMap L F⟦Γ⟧)).toAlgebra
  let : MulSemiringAction Gal(Ω/F) Ω⟦Γ⟧ := galAction
  have hi (y : F⟦Γ⟧) (q : Γ) : (i y).coeff q = algebraMap F Ω (y.coeff q) :=
    HahnSeries.coeff_mapRingHom _ _ _
  have hiL (y : F⟦Γ⟧) (hy : IsAlgebraic L (i y)) : ∃ l : L, algebraMap L Ω⟦Γ⟧ l = i y := by
    let i' : F⟦Γ⟧ →ₐ[L] Ω⟦Γ⟧ := { i with commutes' := fun _ => rfl }
    obtain ⟨l, hl⟩ := hL y ((isAlgebraic_algHom_iff i' i'.injective).1 hy)
    exact ⟨l, congrArg i hl⟩
  have hiC (c : F) : algebraMap L Ω⟦Γ⟧ (algebraMap F L c) = HahnSeries.C (algebraMap F Ω c) := by
    change i (algebraMap L F⟦Γ⟧ (algebraMap F L c)) = _
    rw [← IsScalarTower.algebraMap_apply]
    exact HahnSeries.mapRingHom_single (algebraMap F Ω) 0 c
  have : SMulCommClass Gal(Ω/F) L Ω⟦Γ⟧ := ⟨fun σ l z => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    congr 1
    ext q
    rw [coeff_gal_smul]
    exact (congrArg σ (hi _ q)).trans ((σ.commutes _).trans (hi _ q).symm)⟩
  have hfix (z : Ω⟦Γ⟧) (hz : IsAlgebraic L z) (h : ∀ σ : Gal(Ω/F), σ • z = z) :
      z ∈ Set.range (algebraMap L Ω⟦Γ⟧) := by
    obtain ⟨y, rfl⟩ : ∃ y, i y = z := HahnSeries.mem_map_rangeS.2 fun q =>
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) _).2 fun σ => by
        rw [← coeff_gal_smul, h]
    exact hiL y hz
  -- a root `β` of the minimal polynomial of `x` in the field of series over `Ω`
  obtain ⟨β, hβ⟩ : ∃ β : Ω⟦Γ⟧, aeval β (minpoly L x) = 0 :=
    IsAlgClosed.exists_aeval_eq_zero _ _ (minpoly.degree_pos hx.isIntegral).ne'
  have hmin : minpoly L x = minpoly L β := minpoly.eq_of_irreducible_of_monic
    (minpoly.irreducible hx.isIntegral) hβ (minpoly.monic hx.isIntegral)
  have key (P : L[X]) : aeval β P = 0 ↔ aeval x P = 0 := by
    rw [← minpoly.dvd_iff, ← hmin, minpoly.dvd_iff]
  have hβ' : IsAlgebraic L β := ⟨_, minpoly.ne_zero hx.isIntegral, hβ⟩
  -- the coefficients of `β` lie in `F`
  obtain ⟨b, hb⟩ : ∃ b, i b = β := by
    refine HahnSeries.mem_map_rangeS.2 fun q => ?_
    let m : F[X] := minpoly F (β.coeff q)
    have hm : m ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
    have hmC : eval₂ ((algebraMap L Ω⟦Γ⟧).comp (algebraMap F L)) (HahnSeries.C (β.coeff q)) m =
        0 := by
      rw [show (algebraMap L Ω⟦Γ⟧).comp (algebraMap F L) =
        (HahnSeries.C : Ω →+* Ω⟦Γ⟧).comp (algebraMap F Ω) from RingHom.ext hiC, ← hom_eval₂,
        ← aeval_def, minpoly.aeval, map_zero]
    have halg : IsAlgebraic L (HahnSeries.C (β.coeff q) : Ω⟦Γ⟧) :=
      ⟨m.map (algebraMap F L), (Polynomial.map_ne_zero_iff (algebraMap F L).injective).2 hm, by
        rw [aeval_def, eval₂_map, hmC]⟩
    -- the constant series with the coefficient at `q` is a polynomial in `β`
    obtain ⟨P, hP⟩ := exists_aeval_eq_of_forall_smul_eq (G := Gal(Ω/F)) (L := L) hfix hβ' halg
      fun σ hσ => by
        have h1 := congrArg (fun y : Ω⟦Γ⟧ => y.coeff q) hσ
        simp only [coeff_gal_smul] at h1
        ext r
        rw [coeff_gal_smul]
        by_cases hr : r = 0
        · subst hr
          simpa using h1
        · simp [hr]
    -- the same polynomial has a value at `x` that is algebraic over `F`, and so it lies in `F`
    have h0 : aeval β ((m.map (algebraMap F L)).comp P) = 0 := by
      rw [aeval_comp, aeval_def, eval₂_map, hP, hmC]
    rw [key, aeval_comp, aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq] at h0
    obtain ⟨c, hc⟩ := hF (aeval x P) ⟨m, hm, h0⟩
    refine ⟨c, ?_⟩
    have h1 := (key (P - C (algebraMap F L c))).2 (by
      rw [map_sub, aeval_C, ← hc, ← IsScalarTower.algebraMap_apply, sub_self])
    rw [map_sub, aeval_C, hP, hiC, sub_eq_zero] at h1
    have h2 := congrArg (fun y : Ω⟦Γ⟧ => y.coeff 0) h1
    simpa using h2.symm
  obtain ⟨l, hl⟩ := hiL b (hb ▸ hβ')
  refine ⟨l, ?_⟩
  have h1 := (key (X - C l)).1 (by
    rw [map_sub, aeval_X, aeval_C]
    exact sub_eq_zero.2 (hl.trans hb).symm)
  rw [map_sub, aeval_X, aeval_C] at h1
  exact (sub_eq_zero.1 h1).symm

end P0089
