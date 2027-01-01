module

public import Formalized.P0086.Tame.AlgebraicElement
public import Formalized.P0086.Tame.GermSubfield
public import Formalized.P0086.Tame.Limit
public import Formalized.P0086.Tame.SortMap

/-!
# P0086: immediate extensions given by limits

Let `(K, V)` be a tame field, and let `c` be an element of an ultrapower of `K` that has no best
approximation in `K`. Then every element of the ultrapower that is algebraic over `K(c)` has the
same leading term as some element of `K` (`P0086.Tame.exists_valuation_sub_lt_germ`). So the
relative algebraic closure `C` of `K(c)` in the ultrapower is an immediate extension of `K`, and `C`
is tame if the residue field of `K` is Artin–Schreier finite
(`ValuationSubring.IsTame.of_isAlgebraic_germ`).
-/

@[expose] public section

open Filter IntermediateField IsLocalRing Polynomial ValuationSubring

universe u

namespace P0086.Tame

/-- The residue of an integral element that is algebraic over a subfield is algebraic over the
residue field of this subfield. -/
theorem isIntegralElem_residue {M L : Type*} [Field M] [Field L] [Algebra M L]
    {V : ValuationSubring M} {W : ValuationSubring L} (hW : W.comap (algebraMap M L) = V) {y : W}
    (hy : IsAlgebraic M (y : L)) : (residueFieldMap hW).IsIntegralElem (residue W y) := by
  let F := M⟮(y : L)⟯
  have : FiniteDimensional M F := adjoin.finiteDimensional hy.isIntegral
  have hF : (W.comap (algebraMap F L)).comap (algebraMap M F) = V := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, hW]
  let _ : Algebra (ResidueField V) (ResidueField (W.comap (algebraMap F L))) :=
    (residueFieldMap hF).toAlgebra
  have : FiniteDimensional (ResidueField V) (ResidueField (W.comap (algebraMap F L))) :=
    finiteDimensional_residueField_of_comap_eq hF
  let y' : W.comap (algebraMap F L) := ⟨AdjoinSimple.gen M (y : L), y.2⟩
  obtain ⟨q, hq, hq0⟩ := Algebra.IsIntegral.isIntegral (R := ResidueField V) (residue _ y')
  refine ⟨q, hq, ?_⟩
  have h1 := congrArg (residueFieldMap (rfl : W.comap (algebraMap F L) = _)) hq0
  rw [hom_eval₂, map_zero, residueFieldMap_residue] at h1
  have h2 : (residueFieldMap (rfl : W.comap (algebraMap F L) = _)).comp (residueFieldMap hF) =
      residueFieldMap hW := residueFieldMap_comp hF rfl hW
  rw [← h2]
  exact h1

/-- **Approximation of the elements of a simple extension.** Let `K` be henselian and defectless,
and let `x` be an element without a best approximation in `K`. Then every element of `K(x)` has the
same leading term as some element of `K`. -/
theorem exists_valuation_sub_lt_of_mem_adjoin {K N : Type u} [Field K] [Field N] [Algebra K N]
    {W : ValuationSubring N} [HenselianLocalRing (W.comap (algebraMap K N))]
    (hK : (W.comap (algebraMap K N)).IsDefectless) {x : N} (hx : ∀ a : K, ∃ a' : K,
      W.valuation (x - algebraMap K N a') < W.valuation (x - algebraMap K N a)) {y : N}
    (hy : y ∈ K⟮x⟯) (hy0 : y ≠ 0) :
    ∃ k : K, W.valuation (y - algebraMap K N k) < W.valuation y := by
  let Ω := AlgebraicClosure N
  obtain ⟨O, hO⟩ := W.extensions_nonempty (L := Ω)
  rw [mem_extensions_iff] at hO
  have hOK : O.comap (algebraMap K Ω) = W.comap (algebraMap K N) := by
    rw [IsScalarTower.algebraMap_eq K N Ω, ← ValuationSubring.comap_comap, hO]
  have hh : HenselianLocalRing (O.comap (algebraMap K Ω)) := hOK ▸ inferInstance
  have hlt {a b : N} : O.valuation (algebraMap N Ω a) < O.valuation (algebraMap N Ω b) ↔
      W.valuation a < W.valuation b := valuation_algebraMap_lt_iff hO
  have hx' (a : K) : ∃ a' : K, O.valuation (algebraMap N Ω x - algebraMap K Ω a') <
      O.valuation (algebraMap N Ω x - algebraMap K Ω a) := by
    obtain ⟨a', ha'⟩ := hx a
    refine ⟨a', ?_⟩
    rwa [← hlt, (algebraMap N Ω).map_sub, (algebraMap N Ω).map_sub,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at ha'
  -- the values of polynomials
  have key {P : K[X]} (hP : P ≠ 0) :
      ∃ k : K, W.valuation (aeval x P - algebraMap K N k) < W.valuation (aeval x P) := by
    obtain ⟨a, -, ha⟩ := (hOK.symm ▸ hK : (O.comap (algebraMap K Ω)).IsDefectless)
      |>.exists_forall_valuation_sub_lt hx' hP 0
    have h1 := ha (algebraMap N Ω x) (by rw [sub_self, map_zero]; exact zero_le)
    refine ⟨P.eval a, ?_⟩
    rw [← hlt, (algebraMap N Ω).map_sub, ← IsScalarTower.algebraMap_apply,
      ← aeval_algebraMap_apply]
    rwa [← Valuation.map_eq_of_sub_lt _ h1] at h1
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff K y).1 hy
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hy0
    exact hy0 rfl
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [map_zero, div_zero] at hy0
    exact hy0 rfl
  obtain ⟨p, hp⟩ := key hP0
  obtain ⟨q, hq⟩ := key hQ0
  exact ⟨p / q, by rw [map_div₀]; exact W.valuation.map_div_sub_div_lt hp hq⟩

section Germ

variable {K : Type u} [Field K] {V : ValuationSubring K} {ι : Type u} {D : Ultrafilter ι}

/-- Let the residues of almost all members of a family in `K` be roots of a monic polynomial over
the residue field of `K`. Then almost all of these residues are equal. -/
theorem exists_eventually_valuation_sub_lt_one {q : (ResidueField V)[X]} (hq : q.Monic) {y : ι → K}
    (hy : ∀ᶠ n in (D : Filter ι), ∃ h : y n ∈ V, q.eval (residue V ⟨y n, h⟩) = 0) :
    ∃ k : K, ∀ᶠ n in (D : Filter ι), V.valuation (y n - k) < 1 := by
  classical
  -- one of the finitely many roots is the residue of almost all members
  have h1 : ∀ᶠ n in (D : Filter ι), ∃ ρ ∈ q.roots.toFinset,
      ∃ h : y n ∈ V, residue V ⟨y n, h⟩ = ρ := by
    filter_upwards [hy] with n ⟨h, hn⟩
    exact ⟨_, Multiset.mem_toFinset.2 ((mem_roots hq.ne_zero).2 hn), h, rfl⟩
  have h2 : ∃ ρ ∈ q.roots.toFinset, ∀ᶠ n in (D : Filter ι),
      ∃ h : y n ∈ V, residue V ⟨y n, h⟩ = ρ :=
    (D.eventually_exists_mem_iff (is := (q.roots.toFinset : Set (ResidueField V)))
      (Finset.finite_toSet _)).1 h1
  obtain ⟨ρ, -, hρ⟩ := h2
  obtain ⟨k, rfl⟩ := residue_surjective ρ
  refine ⟨k, ?_⟩
  filter_upwards [hρ] with n ⟨h, hn⟩
  exact (residue_eq_residue_iff _ _).1 hn

/-- An element of the ultrapower that has, up to a power, the value of an element of `K` has the
value of an element of `K`. -/
theorem exists_valuation_eq_of_pow_eq {y : (D : Filter ι).Germ K} {n : ℕ} (hn : n ≠ 0) {k : K}
    (h : (V.germ D).valuation (y ^ n) =
      (V.germ D).valuation (algebraMap K ((D : Filter ι).Germ K) k)) :
    ∃ k' : K, (V.germ D).valuation y =
      (V.germ D).valuation (algebraMap K ((D : Filter ι).Germ K) k') := by
  induction y using Filter.Germ.inductionOn with | _ f => ?_
  have h1 : ∀ᶠ m in (D : Filter ι), V.valuation (f m) ^ n = V.valuation k := by
    have h2 := (V.valuation_germ_le_iff (D := D) (f := f ^ n) (g := fun _ => k)).1 h.le
    have h3 := (V.valuation_germ_le_iff (D := D) (f := fun _ => k) (g := f ^ n)).1 h.ge
    filter_upwards [h2, h3] with m h2 h3
    rw [← map_pow]
    exact le_antisymm h2 h3
  obtain ⟨m₀, hm₀⟩ := h1.exists
  have h2 : ∀ᶠ m in (D : Filter ι), V.valuation (f m) = V.valuation (f m₀) := by
    filter_upwards [h1] with m hm
    exact (pow_left_inj₀ zero_le zero_le hn).1 (hm.trans hm₀.symm)
  refine ⟨f m₀, le_antisymm ?_ ?_⟩
  · exact (V.valuation_germ_le_iff (g := fun _ => f m₀)).2 (h2.mono fun m hm => hm.le)
  · exact (V.valuation_germ_le_iff (f := fun _ => f m₀)).2 (h2.mono fun m hm => hm.ge)

/-- The value of a polynomial over `K` at a germ is the germ of the values. -/
theorem aeval_germ_eq (f : ι → K) (P : K[X]) : aeval (f : (D : Filter ι).Germ K) P =
    ((fun m => P.eval (f m) : ι → K) : (D : Filter ι).Germ K) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, hP, hQ]
    simp only [eval_add]
    rfl
  | monomial n a =>
    rw [aeval_monomial]
    simp only [eval_monomial]
    rfl

/-- **Immediate extensions given by limits.** Let `K` be a tame field, and let `c` be an element of
an ultrapower of `K` that has no best approximation in `K`. Then every element of the ultrapower
that is algebraic over `K(c)` has the same leading term as some element of `K`. -/
theorem exists_valuation_sub_lt_germ (hV : V.IsTame) {c : (D : Filter ι).Germ K}
    (hc : ∀ a : K, ∃ a' : K,
      (V.germ D).valuation (c - algebraMap K _ a') < (V.germ D).valuation (c - algebraMap K _ a))
    {y : (D : Filter ι).Germ K} (hy : IsAlgebraic K⟮c⟯ y) (hy0 : y ≠ 0) :
    ∃ k : K, (V.germ D).valuation (y - algebraMap K _ k) < (V.germ D).valuation y := by
  obtain ⟨hh, hd, -⟩ := isTame_iff.1 hV
  let N := (D : Filter ι).Germ K
  have hVN : (V.germ D).comap (algebraMap K N) = V := germ_comap_constRingHom V D
  have hh' : HenselianLocalRing ((V.germ D).comap (algebraMap K N)) := hVN.symm ▸ hh
  have hd' : ((V.germ D).comap (algebraMap K N)).IsDefectless := hVN.symm ▸ hd
  have hsimple {z : N} (hz : z ∈ K⟮c⟯) (hz0 : z ≠ 0) :
      ∃ k : K, (V.germ D).valuation (z - algebraMap K N k) < (V.germ D).valuation z :=
    exists_valuation_sub_lt_of_mem_adjoin hd' hc hz hz0
  -- the value of `y`
  obtain ⟨n, hn, a, ha0, ha⟩ := (V.germ D).valuation.exists_pow_eq_of_isAlgebraic hy hy0
  obtain ⟨k₀, hk₀⟩ := hsimple a.2 fun h => ha0 (Subtype.ext h)
  obtain ⟨k₁, hk₁⟩ := exists_valuation_eq_of_pow_eq (V := V) (y := y) hn (k := k₀) (by
    rw [map_pow, ha]
    exact (Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])).symm)
  have hvy : (V.germ D).valuation y ≠ 0 := (V.germ D).valuation.ne_zero_iff.2 hy0
  have hk₁0 : k₁ ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hk₁
    exact hvy hk₁
  -- the residue of `z = y / k₁` is a root of a monic polynomial over the residue field of `K`
  let M := K⟮c⟯
  obtain ⟨V₁, hV₁⟩ : ∃ V₁, (V.germ D).comap (algebraMap M N) = V₁ := ⟨_, rfl⟩
  have hV₁K : V₁.comap (algebraMap K M) = V := by
    rw [← hV₁, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, hVN]
  have hz1 : (V.germ D).valuation (y / algebraMap K N k₁) = 1 := by
    rw [map_div₀, hk₁, div_self (hk₁ ▸ hvy)]
  have hzV : y / algebraMap K N k₁ ∈ V.germ D := ((V.germ D).valuation_le_one_iff _).1 hz1.le
  have hzalg : IsAlgebraic M (y / algebraMap K N k₁) := by
    rw [div_eq_mul_inv]
    refine hy.mul (IsAlgebraic.inv ?_)
    exact isAlgebraic_algebraMap (algebraMap K M k₁)
  obtain ⟨q₀, hq₀, hq₀0⟩ := isIntegralElem_residue hV₁ (y := ⟨_, hzV⟩) hzalg
  have hsurj : Function.Surjective (residueFieldMap hV₁K) := by
    intro ρ
    obtain ⟨a, rfl⟩ := residue_surjective ρ
    rcases eq_or_ne a 0 with rfl | ha0
    · exact ⟨0, by rw [map_zero, map_zero]⟩
    obtain ⟨k, hk⟩ := hsimple (z := algebraMap M N a) (a : M).2
      fun h => ha0 (Subtype.ext (Subtype.ext h))
    have haV : algebraMap M N a ∈ V.germ D := by
      rw [← ValuationSubring.mem_comap, hV₁]
      exact a.2
    have hk1 := hk.trans_le (((V.germ D).valuation_le_one_iff _).2 haV)
    have hkV : k ∈ V := by
      rw [← hVN, ValuationSubring.mem_comap]
      have h1 := (V.germ D).toSubring.sub_mem haV (((V.germ D).valuation_le_one_iff _).1 hk1.le)
      rwa [sub_sub_cancel] at h1
    refine ⟨residue V ⟨k, hkV⟩, ?_⟩
    rw [residueFieldMap_residue, eq_comm, residue_eq_residue_iff, ← map_one V₁.valuation,
      ← valuation_algebraMap_lt_iff hV₁, (algebraMap M N).map_sub, map_one, map_one]
    exact hk1
  obtain ⟨q, hqq₀, -, hq⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts q₀).2 fun k => hsurj (q₀.coeff k)) hq₀
  obtain ⟨p, hpq, -, hp⟩ := lifts_and_natDegree_eq_and_monic (f := residue V)
    ((lifts_iff_coeff_lifts q).2 fun k => residue_surjective (q.coeff k)) hq
  have hpz : (V.germ D).valuation (aeval (y / algebraMap K N k₁) (p.map V.subtype)) < 1 := by
    have h1 : ((eval₂ (restrictAlgebraMap hVN) (⟨_, hzV⟩ : V.germ D) p : V.germ D) : N) =
        aeval (y / algebraMap K N k₁) (p.map V.subtype) := by
      rw [aeval_def, eval₂_map]
      exact hom_eval₂ p (restrictAlgebraMap hVN) (V.germ D).subtype _
    rw [← h1, ← valuation_lt_one_iff, ← residue_eq_zero_iff, hom_eval₂]
    rw [← hqq₀, ← hpq, eval₂_map, eval₂_map] at hq₀0
    refine Eq.trans ?_ hq₀0
    congr 1
  -- almost all members of a representing family have the same residue
  obtain ⟨f, hf⟩ := Quotient.exists_rep (y / algebraMap K N k₁)
  obtain ⟨k₂, hk₂⟩ := exists_eventually_valuation_sub_lt_one (D := D) hq (y := f) (by
    have h1 : (V.germ D).valuation (aeval (f : (D : Filter ι).Germ K) (p.map V.subtype)) < 1 := by
      rw [show (f : (D : Filter ι).Germ K) = y / algebraMap K N k₁ from hf]
      exact hpz
    rw [aeval_germ_eq, valuation_germ_lt_one_iff] at h1
    have h2 : ∀ᶠ m in (D : Filter ι), f m ∈ V := by
      rw [← hf] at hzV
      exact hzV
    filter_upwards [h1, h2] with m h1 h2
    refine ⟨h2, ?_⟩
    rw [← hpq, eval_map_apply, residue_eq_zero_iff, valuation_lt_one_iff]
    rw [eval_map] at h1
    exact (congrArg V.valuation (hom_eval₂ p (RingHom.id V) V.subtype ⟨f m, h2⟩)).trans_lt h1)
  refine ⟨k₁ * k₂, ?_⟩
  have hz2 : (V.germ D).valuation (y / algebraMap K N k₁ - algebraMap K N k₂) < 1 := by
    rw [← hf]
    exact (valuation_germ_lt_one_iff V (f := fun m => f m - k₂)).2 hk₂
  have hk₁0' : algebraMap K N k₁ ≠ 0 := (_root_.map_ne_zero _).2 hk₁0
  rw [show y - algebraMap K N (k₁ * k₂) =
    algebraMap K N k₁ * (y / algebraMap K N k₁ - algebraMap K N k₂) by
      rw [map_mul]
      field_simp, map_mul, hk₁]
  exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 (hk₁ ▸ hvy)) hz2

/-- The relative algebraic closure of `K(c)` in the ultrapower is tame, if `c` has no best
approximation in the tame field `K` and the residue field of `K` is Artin–Schreier finite. -/
theorem _root_.ValuationSubring.IsTame.of_isAlgebraic_germ (hV : V.IsTame)
    (hAF : IsArtinSchreierFinite (ResidueField V)) {c : (D : Filter ι).Germ K}
    (hc : ∀ a : K, ∃ a' : K,
      (V.germ D).valuation (c - algebraMap K _ a') < (V.germ D).valuation (c - algebraMap K _ a)) :
    ((V.germ D).comap (algebraMap (algebraicClosure K⟮c⟯ ((D : Filter ι).Germ K)) _)).IsTame := by
  refine hV.of_germ hAF (algebraMap K (algebraicClosure K⟮c⟯ ((D : Filter ι).Germ K)))
    (algebraMap (algebraicClosure K⟮c⟯ ((D : Filter ι).Germ K)) _) (fun x => rfl)
      (fun y hy => ?_) fun x hx => ?_
  · have h1 : IsAlgebraic K⟮c⟯ y := by
      have h2 : IsAlgebraic (algebraicClosure K⟮c⟯ ((D : Filter ι).Germ K)) y :=
        hy.of_ringHom_of_comp_eq (algebraMap (algebraicClosure K⟮c⟯ ((D : Filter ι).Germ K))
          ((D : Filter ι).Germ K)).rangeRestrictField (RingHom.id _)
          (RingHom.rangeRestrictField_bijective _).2 Function.injective_id rfl
      exact IsAlgebraic.restrictScalars K⟮c⟯ h2
    exact ⟨⟨y, mem_algebraicClosure_iff.2 h1⟩, rfl⟩
  · obtain ⟨k, hk⟩ := exists_valuation_sub_lt_germ hV hc (mem_algebraicClosure_iff.1 x.2)
      fun h => hx (Subtype.ext h)
    exact ⟨k, hk⟩

end Germ

end P0086.Tame
