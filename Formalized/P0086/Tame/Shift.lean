module

public import Formalized.P0086.Tame.ImmediateCopies
public import Formalized.P0086.Tame.InvariantField
import Formalized.Common.ValuedExtension
import Formalized.P0086.Tame.EmbeddingImmediate
import Formalized.P0086.Tame.GermSubfield
import Formalized.P0086.Tame.Limit

/-!
# P0086: automorphisms that fix a limit

Let `(K, V)` be a henselian defectless field, let `(Ω, O)` be an algebraically closed valued
extension field, and let `x` be an element of `Ω` that has no best approximation in `K`. Let `σ` be
an automorphism of the valued field `K` that fixes a set of elements which are arbitrarily close to
`x`. We show that `σ` extends to an automorphism of the valued field `Ω` that fixes `x`, if `Ω` is
algebraic over `K(x)` (`P0086.Tame.exists_ringEquiv_forall_eq`).

Then we apply the theorem on many copies to automorphisms of this kind
(`P0086.Tame.exists_isTame_copies`).
-/

@[expose] public section

open IntermediateField IsLocalRing Polynomial ValuationSubring

universe u

namespace P0086.Tame

/-! ### Extension of automorphisms -/

section Extension

/-- A homomorphism from an algebraically closed field `Ω` to itself is surjective if `Ω` is
algebraic over a subfield of its image. -/
theorem surjective_of_le_fieldRange {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (ψ : Ω →+* Ω)
    {K : Subfield Ω} [Algebra.IsAlgebraic K Ω] (hK : K ≤ ψ.fieldRange) :
    Function.Surjective ψ := by
  intro y
  have : IsAlgClosed ψ.fieldRange := IsAlgClosed.of_ringEquiv Ω ψ.fieldRange
    (RingEquiv.ofBijective ψ.rangeRestrictField ⟨ψ.rangeRestrictField.injective, by
      rintro ⟨_, z, rfl⟩
      exact ⟨z, rfl⟩⟩)
  have h1 : IsAlgebraic ψ.fieldRange y := (Algebra.IsAlgebraic.isAlgebraic (R := K) y)
    |>.ringHom_of_comp_eq (Subfield.inclusion hK) (RingHom.id Ω) (RingHom.injective _) rfl
  obtain ⟨⟨_, z, rfl⟩, hz⟩ := mem_range_of_isAlgebraic h1
  exact ⟨z, hz⟩

variable {K Ω : Type u} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {O : ValuationSubring Ω}
  [HenselianLocalRing (O.comap (algebraMap K Ω))] (hK : (O.comap (algebraMap K Ω)).IsDefectless)
  {x : Ω}

include hK

/-- The value of `f(y)` is constant for all `y` that are close to `x`. -/
theorem exists_forall_valuation_aeval_eq
    (hx : ∀ a : K, ∃ a' : K,
      O.valuation (x - algebraMap K Ω a') < O.valuation (x - algebraMap K Ω a)) (f : K[X]) :
    ∃ m : K, ∀ y : Ω, O.valuation (x - y) ≤ O.valuation (x - algebraMap K Ω m) →
      O.valuation (aeval y f) = O.valuation (aeval x f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨0, fun y _ => by simp⟩
  · obtain ⟨m, -, hm⟩ := hK.exists_forall_valuation_sub_lt hx hf 0
    refine ⟨m, fun y hy => ?_⟩
    have h1 := Valuation.map_eq_of_sub_lt _ (hm y hy)
    have h2 := Valuation.map_eq_of_sub_lt _ (hm x (by rw [sub_self, map_zero]; exact zero_le))
    rw [h1, h2]

/-- **Automorphisms that fix a limit.** Let `(K, V)` be a henselian defectless field, and let `x` be
an element of an algebraically closed valued extension field `Ω` that is algebraic over `K(x)`. Let
`N` be a subset of `K` such that for every element of `K` there is an element of `N` that is closer
to `x`, and let `σ` be an automorphism of the valued field `K` that fixes the elements of `N`. Then
`σ` extends to an automorphism of the valued field `Ω` that fixes `x`. -/
theorem exists_ringEquiv_forall_eq [Algebra.IsAlgebraic K⟮x⟯ Ω] {N : Set K}
    (hx : ∀ a : K, ∃ d ∈ N,
      O.valuation (x - algebraMap K Ω d) < O.valuation (x - algebraMap K Ω a)) {σ : K ≃+* K}
    (hσ : (O.comap (algebraMap K Ω)).comap (σ : K →+* K) = O.comap (algebraMap K Ω))
    (hσN : ∀ d ∈ N, σ d = d) :
    ∃ τ : Ω ≃+* Ω, O.comap (τ : Ω →+* Ω) = O ∧ τ x = x ∧
      ∀ y : K, τ (algebraMap K Ω y) = algebraMap K Ω (σ y) := by
  have hx' (a : K) : ∃ a' : K,
      O.valuation (x - algebraMap K Ω a') < O.valuation (x - algebraMap K Ω a) := by
    obtain ⟨d, -, hd⟩ := hx a
    exact ⟨d, hd⟩
  -- values of polynomials at `x`
  have key (r s : K[X]) : O.valuation (aeval x r) ≤ O.valuation (aeval x s) ↔
      O.valuation (aeval x (r.map (σ : K →+* K))) ≤
        O.valuation (aeval x (s.map (σ : K →+* K))) := by
    have hev (F : Finset K[X]) : ∃ m : K, ∀ f ∈ F, ∀ y : Ω,
        O.valuation (x - y) ≤ O.valuation (x - algebraMap K Ω m) →
          O.valuation (aeval y f) = O.valuation (aeval x f) := by
      classical
      induction F using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert f F _ ih =>
        obtain ⟨m, hm⟩ := ih
        obtain ⟨m', hm'⟩ := exists_forall_valuation_aeval_eq hK hx' f
        rcases le_total (O.valuation (x - algebraMap K Ω m))
          (O.valuation (x - algebraMap K Ω m')) with h | h
        · refine ⟨m, fun g hg y hy => ?_⟩
          rcases Finset.mem_insert.1 hg with rfl | hg
          · exact hm' y (hy.trans h)
          · exact hm g hg y hy
        · refine ⟨m', fun g hg y hy => ?_⟩
          rcases Finset.mem_insert.1 hg with rfl | hg
          · exact hm' y hy
          · exact hm g hg y (hy.trans h)
    classical
    obtain ⟨m, hm⟩ := hev {r, s, r.map (σ : K →+* K), s.map (σ : K →+* K)}
    obtain ⟨d, hdN, hd⟩ := hx m
    have h1 (f : K[X]) : aeval (algebraMap K Ω d) f = algebraMap K Ω (f.eval d) :=
      aeval_algebraMap_apply_eq_algebraMap_eval d f
    have h2 (f : K[X]) : (f.map (σ : K →+* K)).eval d = σ (f.eval d) := by
      have h3 := eval_map_apply (σ : K →+* K) d (p := f)
      rwa [show (σ : K →+* K) d = d from hσN d hdN] at h3
    rw [← hm r (by simp) _ hd.le, ← hm s (by simp) _ hd.le,
      ← hm (r.map (σ : K →+* K)) (by simp) _ hd.le, ← hm (s.map (σ : K →+* K)) (by simp) _ hd.le,
      h1, h1, h1, h1, h2, h2, ← O.valuation_comap_le_iff, ← O.valuation_comap_le_iff]
    have h3 := (O.comap (algebraMap K Ω)).valuation_comap_le_iff (σ : K →+* K) (x := r.eval d)
      (y := s.eval d)
    rw [hσ] at h3
    exact h3
  -- the extension to `Ω`
  let K₀ : Subfield Ω := K⟮x⟯.toSubfield
  have : Algebra.IsAlgebraic K₀ Ω := ‹Algebra.IsAlgebraic K⟮x⟯ Ω›
  obtain ⟨ψ, hψ, hψO⟩ := O.exists_ringHom_comap_eq O ((aeval x : K[X] →ₐ[K] Ω) : K[X] →+* Ω)
    (((aeval x : K[X] →ₐ[K] Ω) : K[X] →+* Ω).comp (mapRingHom (σ : K →+* K))) key K₀
      fun y hy => (mem_adjoin_simple_iff K y).1 hy
  have hψx : ψ x = x := by simpa using hψ X
  have hψK (y : K) : ψ (algebraMap K Ω y) = algebraMap K Ω (σ y) := by simpa using hψ (C y)
  have hsurj : Function.Surjective ψ := by
    refine surjective_of_le_fieldRange ψ (K := K₀) ?_
    let R : IntermediateField K Ω :=
      { ψ.fieldRange with
        algebraMap_mem' := fun y => ⟨algebraMap K Ω (σ.symm y), by
          rw [hψK, σ.apply_symm_apply]⟩ }
    have h1 : K⟮x⟯ ≤ R := adjoin_simple_le_iff.2 ⟨x, hψx⟩
    exact h1
  exact ⟨RingEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩, hψO, hψx, hψK⟩

end Extension

/-! ### Many copies -/

section Copies

/-- The group of the automorphisms of the valued field `(Ω, O)` that fix the element `x` and map the
subfield `K` onto itself. -/
def fixingAutomorphisms {Ω : Type*} [Field Ω] (O : ValuationSubring Ω) (K : Subfield Ω) (x : Ω) :
    Subgroup (Ω ≃+* Ω) where
  carrier := {τ | O.comap (τ : Ω →+* Ω) = O ∧ τ x = x ∧
    (∀ y ∈ K, τ y ∈ K) ∧ ∀ y ∈ K, τ.symm y ∈ K}
  one_mem' := ⟨rfl, rfl, fun _ hy => hy, fun _ hy => hy⟩
  mul_mem' := by
    rintro τ τ' ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    refine ⟨?_, ?_, fun y hy => h3 _ (h3' y hy), fun y hy => h4' _ (h4 y hy)⟩
    · have h5 : (O.comap (τ : Ω →+* Ω)).comap (τ' : Ω →+* Ω) = O := by rw [h1, h1']
      exact h5
    · exact (congrArg τ h2').trans h2
  inv_mem' := by
    rintro τ ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, h4, h3⟩
    · ext y
      have h5 : τ⁻¹ y ∈ O.comap (τ : Ω →+* Ω) ↔ τ⁻¹ y ∈ O := by rw [h1]
      have h6 : (τ : Ω →+* Ω) (τ⁻¹ y) = y := τ.apply_symm_apply y
      rw [ValuationSubring.mem_comap, h6] at h5
      exact h5.symm
    · exact τ.symm_apply_eq.2 h2.symm

/-- Leading terms can be compared in steps. -/
theorem valuation_sub_lt_trans {Ω : Type*} [Field Ω] {O : ValuationSubring Ω} {y c d : Ω}
    (h : O.valuation (y - c) < O.valuation y) (h' : O.valuation (c - d) < O.valuation c) :
    O.valuation (y - d) < O.valuation y := by
  have h1 : O.valuation c = O.valuation y :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have h2 := Valuation.map_add_lt O.valuation h (h1 ▸ h')
  rwa [sub_add_sub_cancel] at h2

/-- An immediate extension of a field with an Artin–Schreier finite residue field has an
Artin–Schreier finite residue field. -/
theorem IsArtinSchreierFinite.of_forall_exists {K L : Type u} [Field K] [Field L] [Algebra K L]
    {W : ValuationSubring L}
    (himm : ∀ y : L, y ≠ 0 → ∃ c : K, W.valuation (y - algebraMap K L c) < W.valuation y)
    (h : IsArtinSchreierFinite (ResidueField (W.comap (algebraMap K L)))) :
    IsArtinSchreierFinite (ResidueField W) := by
  have h1 := ((isImmediate_iff rfl).1 (IsImmediate.of_forall_exists rfl himm)).2
  exact h.of_ringEquiv (RingEquiv.ofBijective (residueFieldMap rfl)
    ⟨RingHom.injective _, (inertiaDegree_eq_one_iff_surjective _).1 h1⟩)

/-- **Many copies of a finite set in one tame immediate extension.** Let `(K, V)` be a tame field
with an Artin–Schreier finite residue field, and let `x` be an element of an algebraically closed
valued extension field `Ω` that is algebraic over `K(x)`. Let `E` be a field between `K(x)` and `Ω`
that is an immediate extension of `K` and tame. Let `(τ j)`, for `j ∈ ℤ`, be automorphisms of the
valued field `Ω` that fix `x` and map `K` onto `K`, and let `B` be a finite subset of `E`. Then for
every `r` there are `r` indices `j` such that the sets `τ j '' B` and the element `x` lie in one
immediate extension of `K` that is tame. -/
theorem exists_isTame_copies {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {O : ValuationSubring Ω} (hK : (O.comap (algebraMap K Ω)).IsTame)
    (hAF : IsArtinSchreierFinite (ResidueField (O.comap (algebraMap K Ω)))) {x : Ω}
    [Algebra.IsAlgebraic K⟮x⟯ Ω] {E : IntermediateField K Ω} (hxE : x ∈ E)
    (himm : ∀ y ∈ E, y ≠ 0 → ∃ c : K, O.valuation (y - algebraMap K Ω c) < O.valuation y)
    (hE : (O.comap (algebraMap E Ω)).IsTame) {τ : ℤ → Ω ≃+* Ω}
    (hτO : ∀ j, O.comap (τ j : Ω →+* Ω) = O) (hτx : ∀ j, τ j x = x)
    (hτK : ∀ j (y : K), ∃ z : K, τ j (algebraMap K Ω y) = algebraMap K Ω z)
    (hτK' : ∀ j (y : K), ∃ z : K, (τ j).symm (algebraMap K Ω y) = algebraMap K Ω z)
    {B : Set Ω} (hB : B.Finite) (hBE : ∀ b ∈ B, b ∈ E) (r : ℕ) :
    ∃ (J : Finset ℤ) (F : IntermediateField K Ω), J.card = r ∧ x ∈ F ∧
      (∀ j ∈ J, ∀ b ∈ B, τ j b ∈ F) ∧
        (∀ y ∈ F, y ≠ 0 → ∃ c : K, O.valuation (y - algebraMap K Ω c) < O.valuation y) ∧
          (O.comap (algebraMap F Ω)).IsTame := by
  -- the largest subfield of `E` that is invariant under the automorphisms
  let K' : Subfield Ω := (algebraMap K Ω).fieldRange
  let Γ := fixingAutomorphisms O K' x
  let H := invariantSubfield Γ E.toSubfield
  have hKH (y : K) : algebraMap K Ω y ∈ H := mem_invariantSubfield.2 fun τ hτ => by
    obtain ⟨z, hz⟩ := hτ.2.2.1 _ ⟨y, rfl⟩
    rw [← hz]
    exact E.algebraMap_mem z
  have hxH : x ∈ H := mem_invariantSubfield.2 fun τ hτ => by
    rw [hτ.2.1]
    exact hxE
  have hHE : H ≤ E.toSubfield := invariantSubfield_le
  have hτΓ (j : ℤ) : τ j ∈ Γ := by
    refine ⟨hτO j, hτx j, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := hτK j y
      exact ⟨z, hz.symm⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := hτK' j y
      exact ⟨z, hz.symm⟩
  -- this field is perfect and henselian
  obtain ⟨hh, hd, hpd⟩ := isTame_iff.1 hE
  have hEperf : PerfectField E := hd.isAlgebraicallyMaximal.perfectField_field hpd
  have : PerfectField E.toSubfield := hEperf
  have : HenselianLocalRing (O.comap (algebraMap E.toSubfield Ω)) := hh
  have : PerfectField H := perfectField_invariantSubfield
  have : HenselianLocalRing (O.comap (algebraMap H Ω)) :=
    henselianLocalRing_invariantSubfield fun τ hτ => hτ.1
  have hxH' : K⟮x⟯.toSubfield ≤ H := by
    let H' : IntermediateField K Ω := { H with algebraMap_mem' := hKH }
    have h1 : K⟮x⟯ ≤ H' := adjoin_simple_le_iff.2 hxH
    exact h1
  have : Algebra.IsAlgebraic H Ω := ⟨fun y =>
    (Algebra.IsAlgebraic.isAlgebraic (R := K⟮x⟯) y).ringHom_of_comp_eq
      (Subfield.inclusion (S := K⟮x⟯.toSubfield) hxH') (RingHom.id Ω) (RingHom.injective _) rfl⟩
  have hPD : (O.comap (algebraMap H Ω)).IsPerfectDivisible := by
    let _ : Algebra K H := ((algebraMap K Ω).codRestrict H hKH).toAlgebra
    refine .of_forall_exists (V := O.comap (algebraMap K Ω)) rfl (isTame_iff.1 hK).2.2
      fun y hy => ?_
    obtain ⟨c, hc⟩ := himm y (hHE y.2) fun h => hy (Subtype.ext h)
    exact ⟨c, (O.valuation_comap_lt_iff (algebraMap H Ω)).2 hc⟩
  -- the theorem on many copies
  let E' : IntermediateField H Ω := Subfield.extendScalars hHE
  have hE' : (O.comap (algebraMap E' Ω)).IsTame := hE
  have hAF' : IsArtinSchreierFinite (ResidueField (O.comap (algebraMap E' Ω))) := by
    have h1 : IsArtinSchreierFinite (ResidueField (O.comap (algebraMap E Ω))) := by
      refine IsArtinSchreierFinite.of_forall_exists (K := K) (fun y hy => ?_) ?_
      · obtain ⟨c, hc⟩ := himm y y.2 fun h => hy (Subtype.ext h)
        exact ⟨c, (O.valuation_comap_lt_iff (algebraMap E Ω)).2 hc⟩
      · rwa [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact h1
  obtain ⟨J, F, hJ, hJF, hF, hFT⟩ := exists_isTame_forall_mem hPD (E := E') (fun y hy hy0 => by
      obtain ⟨c, hc⟩ := himm y hy hy0
      exact ⟨⟨algebraMap K Ω c, hKH c⟩, hc⟩) hE' hAF' hτO
    (fun j y => ⟨⟨_, apply_mem_invariantSubfield (hτΓ j) y.2⟩, rfl⟩)
    (fun j y => ⟨⟨_, apply_mem_invariantSubfield (Γ.inv_mem (hτΓ j)) y.2⟩, rfl⟩) hB hBE r
  refine ⟨J, { F.toSubfield with algebraMap_mem' := fun y => F.algebraMap_mem ⟨_, hKH y⟩ }, hJ,
    F.algebraMap_mem ⟨x, hxH⟩, hJF, fun y hy hy0 => ?_, hFT⟩
  obtain ⟨c, hc⟩ := hF y hy hy0
  have hc0 : (c : Ω) ≠ 0 := by
    intro h
    have h1 : O.valuation (y - (c : Ω)) < O.valuation y := hc
    rw [h, sub_zero] at h1
    exact lt_irrefl _ h1
  obtain ⟨d, hd⟩ := himm c (hHE c.2) hc0
  exact ⟨d, valuation_sub_lt_trans hc hd⟩

end Copies

end P0086.Tame
