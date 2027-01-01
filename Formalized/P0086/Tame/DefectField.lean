module

public import Formalized.Common.Forking
public import Formalized.Common.HahnField.FrobeniusLift
public import Formalized.P0086.Tame.Defs
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Henselian
public import TauCeti.ModelTheory.Algebra.ValuedField.Language
import Formalized.Common.HahnValuation
import Formalized.P0086.Tame.Basic
import Formalized.P0086.Tame.BoundedMain
import Formalized.P0086.Tame.Coarsening
import Formalized.P0086.Tame.Defect
import Formalized.P0086.Tame.FixedByHoms
import Formalized.P0086.Tame.ImmediateExtensions
import Formalized.P0086.Tame.TwoGenerators
import TauCeti.FieldTheory.ArtinSchreier.Basic

/-!
# P0086: the fixed field of two automorphisms

Let `L` be a valued field of characteristic `p` with value group `ℚ`, and let `Ω` be an
algebraically closed subfield of `L`. Let `s` be an automorphism of `L` that is a lift of the
Frobenius map, and let `u` be an automorphism of `Ω` that preserves the valuation and acts trivially
on the residue field. We study the field `K` of the elements of `Ω` that are fixed by `s` and `u`.
If all values are values of `K`, then `K` has the residue field of `p` elements, the value group `ℚ`
and only finitely many extensions of each degree. If moreover `u` moves a root of a polynomial
`X ^ p - X - b` with `b ∈ K`, and if `s` moves a root of `X ^ p - X - 1` that is fixed by `u`, then
`K` has exactly `p` immediate Galois extensions of degree `p`
(`P0086.Tame.ncard_eq_and_not_isTame_of_fixedField`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language HahnField IsLocalRing Module TauCeti
open scoped WithZero

universe u

namespace P0086.Tame

/-! ### Valued fields over the prime field -/

/-- A valued field of characteristic `p` whose residues are all equal to their `p`-th powers has the
residue field of `p` elements. -/
theorem nonempty_residueField_equiv_zmod {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {V : ValuationSubring K} (h : ∀ x ∈ V, V.valuation (x ^ p - x) < 1) :
    Nonempty (ResidueField V ≃+* ZMod p) := by
  have : CharP (ResidueField V) p := charP_residueField p V
  let f : ZMod p →+* ResidueField V := ZMod.castHom (dvd_refl p) _
  refine ⟨(RingEquiv.ofBijective f ⟨f.injective, fun z => ?_⟩).symm⟩
  obtain ⟨x, rfl⟩ := residue_surjective z
  refine TauCeti.ArtinSchreier.exists_zmod_eq_of_pow_eq_self f _ ?_
  rw [← map_pow]
  exact (ValuationSubring.residue_eq_residue_iff _ _).2 (h x x.2)

/-- The value group of the valuation ring of a surjective valuation. -/
theorem nonempty_valueGroup_orderMonoidIso {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (hv : Function.Surjective v) :
    Nonempty (v.valuationSubring.ValueGroup ≃*o Γ) :=
  v.isEquiv_valuation_valuationSubring.symm.nonempty_orderMonoidIso
    v.valuationSubring.valuation_surjective hv

/-! ### The fixed field -/

/-- An automorphism of an extension that fixes the ground field induces an automorphism of every
normal extension of the ground field inside. -/
theorem exists_algEquiv_algebraMap_apply {K C L : Type*} [Field K] [Field C] [Field L] [Algebra K C]
    [Algebra K L] [Algebra C L] [IsScalarTower K C L] [Normal K C] (g : L ≃+* L)
    (hg : ∀ c : K, g (algebraMap K L c) = algebraMap K L c) :
    ∃ g₁ : C ≃ₐ[K] C, ∀ x, algebraMap C L (g₁ x) = g (algebraMap C L x) :=
  ⟨(AlgEquiv.ofCommutes g hg).restrictNormal C, AlgEquiv.restrictNormal_commutes _ C⟩

/-- An algebraically closed algebraic extension contains all algebraic elements. -/
theorem exists_algebraMap_eq_of_isIntegral {K C Ω : Type*} [Field K] [Field C] [Field Ω]
    [Algebra K C] [Algebra K Ω] [Algebra C Ω] [IsScalarTower K C Ω] [IsAlgClosed C] {x : Ω}
    (hx : IsIntegral K x) : ∃ y : C, algebraMap C Ω y = x := by
  have h1 : x ∈ (minpoly K x).rootSet Ω :=
    Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero hx, minpoly.aeval K x⟩
  rw [← (IsAlgClosed.splits ((minpoly K x).map (algebraMap K C))).image_rootSet
    (IsScalarTower.toAlgHom K C Ω)] at h1
  obtain ⟨y, -, hy⟩ := h1
  exact ⟨y, hy⟩

/-- The roots of the polynomials `X ^ p - X - d` are integral. -/
theorem isIntegral_of_pow_sub {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ}
    (hp : p.Prime) {z : Ω} {d : K} (hz : z ^ p - z = algebraMap K Ω d) : IsIntegral K z := by
  refine ⟨Polynomial.X ^ p - Polynomial.X - Polynomial.C d, ?_, ?_⟩
  · rw [sub_sub]
    refine (Polynomial.monic_X_pow p).sub_of_left ?_
    rw [Polynomial.degree_X_add_C, Polynomial.degree_X_pow]
    exact_mod_cast hp.one_lt
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, hz, sub_self]

/-- A lift of the Frobenius map that fixes an integral element `c` gives the residue equation
`c ^ p = c`. -/
theorem valuation_pow_sub_lt_one {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] {w : Valuation L Γ} {p : ℕ} {s : L ≃+* L}
    (hs : IsFrobeniusLift p w.valuationSubring s) {c : K}
    (hsc : s (algebraMap K L c) = algebraMap K L c) (hc : w (algebraMap K L c) ≤ 1) :
    w (algebraMap K L (c ^ p - c)) < 1 := by
  have h1 := hs.lt_one (algebraMap K L c) hc
  rw [hsc] at h1
  rw [map_sub, map_pow, Valuation.map_sub_swap]
  exact w.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.2 h1

section FixedField

variable {K C Ω L : Type u} [Field K] [Field C] [Field Ω] [Field L] [Algebra K C] [Algebra K Ω]
  [Algebra K L] [Algebra C Ω] [Algebra C L] [Algebra Ω L] [IsScalarTower K C Ω]
  [IsScalarTower K C L] [IsScalarTower K Ω L] [IsScalarTower C Ω L] [PerfectField K]
  [IsAlgClosed C] [Algebra.IsAlgebraic K C] {p : ℕ} [Fact p.Prime] [CharP K p]
  {w : Valuation L ℚᵐ⁰} {s : L ≃+* L} {u : Ω ≃+* Ω}
  (hK : ∀ x : Ω, x ∈ Set.range (algebraMap K Ω) ↔
    s (algebraMap Ω L x) = algebraMap Ω L x ∧ u x = x)

include hK

/-- Every extension of degree `n` of the fixed field is one of finitely many fields. -/
theorem finite_setOf_finrank_eq_of_fixedField {n : ℕ} (hn : n ≠ 0) :
    {E : IntermediateField K C | finrank K E = n}.Finite := by
  have : IsAlgClosure K C := ⟨inferInstance, inferInstance⟩
  have : Normal K C := IsAlgClosure.normal K C
  have hfix (c : K) := (hK (algebraMap K Ω c)).1 ⟨c, rfl⟩
  obtain ⟨s₁, hs₁⟩ := exists_algEquiv_algebraMap_apply (C := C) s fun c : K => by
    rw [IsScalarTower.algebraMap_apply K Ω L, (hfix c).1]
  obtain ⟨u₁, hu₁⟩ := exists_algEquiv_algebraMap_apply (C := C) u fun c : K => (hfix c).2
  refine finite_setOf_finrank_eq_of_generators (s := s₁) (u := u₁) (fun x h1 h2 => ?_) hn
  obtain ⟨c, hc⟩ := (hK (algebraMap C Ω x)).2
    ⟨by rw [← IsScalarTower.algebraMap_apply, ← hs₁, h1], by rw [← hu₁, h2]⟩
  refine ⟨c, (algebraMap C Ω).injective ?_⟩
  rw [← hc, ← IsScalarTower.algebraMap_apply]

/-- **The fixed field of two automorphisms.** Let `s` be a lift of the Frobenius map, let `u`
preserve the valuation and act trivially on the residue field, and let all values be values of the
fixed field `K`. Let `s` move a root `η` of the polynomial `X ^ p - X - 1` that is fixed by `u`, and
let `u` move a root `ξ` of a polynomial `X ^ p - X - b` such that `b ∈ K`. Then `K` has exactly `p`
immediate Galois extensions of degree `p`, and `K` is not tame. -/
theorem ncard_eq_and_not_isTame_of_fixedField (hs : IsFrobeniusLift p w.valuationSubring s)
    (hu : ∀ x : Ω, w (algebraMap Ω L x) ≤ 1 → w (algebraMap Ω L (u x - x)) < 1)
    (hval : ∀ γ : ℚᵐ⁰, ∃ c : K, w (algebraMap K L c) = γ)
    [HenselianLocalRing (w.comap (algebraMap K L)).valuationSubring]
    {η ξ : Ω} {b : K} (hη : η ^ p - η = 1) (hsη : s (algebraMap Ω L η) = algebraMap Ω L η + 1)
    (huη : u η = η) (hξ : ξ ^ p - ξ = algebraMap K Ω b) (huξ : u ξ ≠ ξ) :
    {E : IntermediateField K C | IsGalois K E ∧ finrank K E = p ∧ ∃ W : ValuationSubring E,
      (w.comap (algebraMap K L)).valuationSubring.IsImmediate W}.ncard = p ∧
      ¬ (w.comap (algebraMap K L)).valuationSubring.IsTame := by
  have hp : p.Prime := Fact.out
  have : IsAlgClosure K C := ⟨inferInstance, inferInstance⟩
  have : Normal K C := IsAlgClosure.normal K C
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hKCL (c : K) : algebraMap C L (algebraMap K C c) = algebraMap K L c :=
    (IsScalarTower.algebraMap_apply K C L c).symm
  have hCΩL (x : C) : algebraMap Ω L (algebraMap C Ω x) = algebraMap C L x :=
    (IsScalarTower.algebraMap_apply C Ω L x).symm
  have hfix (c : K) := (hK (algebraMap K Ω c)).1 ⟨c, rfl⟩
  have hsK (c : K) : s (algebraMap K L c) = algebraMap K L c := by
    rw [IsScalarTower.algebraMap_apply K Ω L, (hfix c).1]
  obtain ⟨s₁, hs₁⟩ := exists_algEquiv_algebraMap_apply (C := C) s hsK
  obtain ⟨u₁, hu₁⟩ := exists_algEquiv_algebraMap_apply (C := C) u fun c : K => (hfix c).2
  have hsu (x : C) (h1 : s₁ x = x) (h2 : u₁ x = x) : x ∈ Set.range (algebraMap K C) := by
    obtain ⟨c, hc⟩ := (hK (algebraMap C Ω x)).2 ⟨by rw [hCΩL, ← hs₁, h1], by rw [← hu₁, h2]⟩
    refine ⟨c, (algebraMap C Ω).injective ?_⟩
    rw [← hc, ← IsScalarTower.algebraMap_apply]
  -- the valuation on the algebraic closure
  let O : ValuationSubring C := (w.comap (algebraMap C L)).valuationSubring
  have hOV : O.comap (algebraMap K C) = (w.comap (algebraMap K L)).valuationSubring := by
    ext c
    change w (algebraMap C L (algebraMap K C c)) ≤ 1 ↔ w (algebraMap K L c) ≤ 1
    rw [hKCL]
  have hequiv := (w.comap (algebraMap C L)).isEquiv_valuation_valuationSubring
  have hO1 (x : C) : O.valuation x < 1 ↔ w (algebraMap C L x) < 1 := hequiv.lt_one_iff_lt_one.symm
  have hmem (x : C) : x ∈ O ↔ w (algebraMap C L x) ≤ 1 := Iff.rfl
  have : HenselianLocalRing (O.comap (algebraMap K C)) := hOV ▸ ‹_›
  have hu' (x : C) (hx : x ∈ O) : O.valuation (u₁ x - x) < 1 := by
    rw [hO1, ← hCΩL, map_sub, hu₁]
    exact hu _ (by rw [hCΩL]; exact hx)
  have hval' (x : C) : ∃ c : K, O.valuation x = O.valuation (algebraMap K C c) := by
    obtain ⟨c, hc⟩ := hval (w (algebraMap C L x))
    have h1 : w (algebraMap C L x) = w (algebraMap C L (algebraMap K C c)) := by rw [hKCL, hc]
    exact ⟨c, le_antisymm ((hequiv _ _).1 h1.le) ((hequiv _ _).1 h1.ge)⟩
  have hres (c : K) (hc : algebraMap K C c ∈ O) :
      O.valuation (algebraMap K C (c ^ p - c)) < 1 := by
    rw [hO1, hKCL]
    exact valuation_pow_sub_lt_one hs (hsK c) (by rw [hmem, hKCL] at hc; exact hc)
  -- the two roots
  obtain ⟨η₁, rfl⟩ := exists_algebraMap_eq_of_isIntegral (C := C)
    (isIntegral_of_pow_sub (K := K) hp (hη.trans (map_one _).symm))
  obtain ⟨ξ₁, rfl⟩ := exists_algebraMap_eq_of_isIntegral (C := C) (isIntegral_of_pow_sub hp hξ)
  have hinj := (algebraMap C Ω).injective
  have hη₁ : η₁ ^ p - η₁ = 1 := hinj (by rw [map_sub, map_pow, hη, map_one])
  have hsη₁ : s₁ η₁ = η₁ + 1 := (algebraMap C L).injective (by
    rw [hs₁, ← hCΩL, hsη, map_add, map_one, hCΩL])
  have huη₁ : u₁ η₁ = η₁ := hinj (by rw [hu₁, huη])
  have hξ₁ : ξ₁ ^ p - ξ₁ = algebraMap K C b := hinj (by
    rw [map_sub, map_pow, hξ, ← IsScalarTower.algebraMap_apply])
  have huξ₁ : u₁ ξ₁ ≠ ξ₁ := fun h => huξ (by rw [← hu₁, h])
  have h1 := ncard_setOf_isImmediate hsu hu' hval' hres hη₁ hsη₁ huη₁ hξ₁ huξ₁
  have h2 := not_isTame_of_generators hsu hu' hval' hres hη₁ hsη₁ huη₁ hξ₁ huξ₁
  rw [hOV] at h1 h2
  exact ⟨h1, h2⟩

end FixedField

/-! ### The existence of the field -/

/-- Let `s` be a lift of the Frobenius map, and let `u` preserve the valuation and act trivially on
the residue field. Let all values be values of elements that are fixed by `s` and `u`. Let `s` move
a root `η` of the polynomial `X ^ p - X - 1` that is fixed by `u`, and let `u` move a root `ξ` of a
polynomial `X ^ p - X - b` such that `b` is fixed by `s` and `u`. Then the field of the elements
that are fixed by `s` and `u` is a perfect henselian field that is NTP₂ and not tame. -/
theorem exists_isNTP2_and_not_isTame_of_automorphisms {Ω L : Type u} [Field Ω] [Field L]
    [Algebra Ω L] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p] {w : Valuation L ℚᵐ⁰}
    {s : L ≃+* L} {u : Ω ≃+* Ω} (hs : IsFrobeniusLift p w.valuationSubring s)
    (huw : ∀ x : Ω, w (algebraMap Ω L (u x)) ≤ 1 ↔ w (algebraMap Ω L x) ≤ 1)
    (hu : ∀ x : Ω, w (algebraMap Ω L x) ≤ 1 → w (algebraMap Ω L (u x - x)) < 1)
    (hval : ∀ γ : ℚᵐ⁰, ∃ x : Ω, w (algebraMap Ω L x) = γ ∧
      s (algebraMap Ω L x) = algebraMap Ω L x ∧ u x = x)
    {η ξ b : Ω} (hη : η ^ p - η = 1) (hsη : s (algebraMap Ω L η) = algebraMap Ω L η + 1)
    (huη : u η = η) (hξ : ξ ^ p - ξ = b) (hsb : s (algebraMap Ω L b) = algebraMap Ω L b)
    (hub : u b = b) (huξ : u ξ ≠ ξ) :
    ∃ (K : Type u) (_ : Field K) (V : ValuationSubring K), CharP K p ∧ PerfectField K ∧
      HenselianLocalRing V ∧ Nonempty (ResidueField V ≃+* ZMod p) ∧
      Nonempty (V.ValueGroup ≃*o ℚᵐ⁰) ∧
      (letI := V.valStructure; valLang.completeTheory K).IsNTP2 ∧
      {E : IntermediateField K (AlgebraicClosure K) | IsGalois K E ∧ finrank K E = p ∧
        ∃ W : ValuationSubring E, V.IsImmediate W}.ncard = p ∧ ¬ V.IsTame := by
  have hp : p.Prime := Fact.out
  -- the field of the fixed elements
  obtain ⟨K, hK, hperf, hhens⟩ : ∃ K : Subfield Ω, (∀ x : Ω, x ∈ K ↔
      s (algebraMap Ω L x) = algebraMap Ω L x ∧ u x = x) ∧ PerfectField K ∧
      HenselianLocalRing
        ((w.valuationSubring.comap (algebraMap Ω L)).comap (algebraMap K Ω)) := by
    let S : Set (Ω →+* L) :=
      {(s : L →+* L).comp (algebraMap Ω L), (algebraMap Ω L).comp (u : Ω →+* Ω)}
    refine ⟨fixedByHoms (algebraMap Ω L) S, fun x => ?_, perfectField_fixedByHoms,
      henselianLocalRing_fixedByHoms ?_⟩
    · rw [mem_fixedByHoms]
      constructor
      · exact fun h => ⟨h _ (Or.inl rfl), (algebraMap Ω L).injective (h _ (Or.inr rfl))⟩
      · rintro ⟨h1, h2⟩ ψ (rfl | rfl)
        · exact h1
        · exact congrArg (algebraMap Ω L) h2
    · rintro ψ (rfl | rfl)
      · exact ValuationSubring.ext _ _ fun x => hs.mem_iff _
      · exact ValuationSubring.ext _ _ huw
  have hK' (x : Ω) : x ∈ Set.range (algebraMap K Ω) ↔
      s (algebraMap Ω L x) = algebraMap Ω L x ∧ u x = x := by
    rw [← hK]
    exact ⟨fun ⟨c, hc⟩ => hc ▸ c.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  have : CharP K p := (algebraMap K Ω).charP (algebraMap K Ω).injective p
  let v : Valuation K ℚᵐ⁰ := w.comap (algebraMap K L)
  have : HenselianLocalRing v.valuationSubring := hhens
  have hvK (γ : ℚᵐ⁰) : ∃ c : K, v c = γ := by
    obtain ⟨x, hx, h1⟩ := hval γ
    exact ⟨⟨x, (hK x).2 h1⟩, hx⟩
  -- the residue field
  obtain ⟨r⟩ : Nonempty (ResidueField v.valuationSubring ≃+* ZMod p) := by
    exact nonempty_residueField_equiv_zmod p fun c hc =>
      v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.1
        (valuation_pow_sub_lt_one hs ((hK c).1 c.2).1 hc)
  -- the value group
  obtain ⟨e⟩ := nonempty_valueGroup_orderMonoidIso v hvK
  -- the algebraic closure
  let j : AlgebraicClosure K →ₐ[K] Ω := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) Ω := j.toRingHom.toAlgebra
  let _ : Algebra (AlgebraicClosure K) L := ((algebraMap Ω L).comp j.toRingHom).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) Ω :=
    .of_algebraMap_eq fun c => (j.commutes c).symm
  have : IsScalarTower (AlgebraicClosure K) Ω L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K (AlgebraicClosure K) L := .of_algebraMap_eq fun c =>
    congrArg (algebraMap Ω L) (j.commutes c).symm
  have hcount := ncard_eq_and_not_isTame_of_fixedField (C := AlgebraicClosure K) hK' hs hu hvK hη
    hsη huη (b := ⟨b, (hK b).2 ⟨hsb, hub⟩⟩) hξ huξ
  refine ⟨K, inferInstance, v.valuationSubring, inferInstance, hperf, inferInstance, ⟨r⟩, ⟨e⟩, ?_,
    hcount⟩
  have : Finite (ResidueField v.valuationSubring) := Finite.of_equiv _ r.symm.toEquiv
  have : MulArchimedean v.valuationSubring.ValueGroup :=
    MulArchimedean.comap (e : v.valuationSubring.ValueGroup →* ℚᵐ⁰) e.strictMono
  refine isNTP2_of_isBoundedOver p ?_ ?_ (isBoundedOver_of_finite fun n hn =>
    finite_setOf_finrank_eq_of_fixedField hK' hn)
  · intro htop
    obtain ⟨c, hc⟩ := hvK (WithZero.exp 1)
    have h1 : c ∈ v.valuationSubring := htop ▸ ValuationSubring.mem_top c
    rw [Valuation.mem_valuationSubring_iff, hc, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
    exact zero_lt_one.not_ge h1
  · intro x n hn
    obtain ⟨δ, hδ⟩ : ∃ δ : ℚᵐ⁰, δ ^ n = v x := by
      rcases eq_or_ne (v x) 0 with h1 | h1
      · exact ⟨0, by rw [h1, zero_pow hn]⟩
      · refine ⟨WithZero.exp (WithZero.log (v x) / n), ?_⟩
        rw [← WithZero.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn),
          WithZero.exp_log h1]
    obtain ⟨y, rfl⟩ := hvK δ
    have h1 : v (y ^ n) = v x := by rw [map_pow, hδ]
    have h2 := v.isEquiv_valuation_valuationSubring
    exact ⟨y, le_antisymm ((h2 _ _).1 h1.le) ((h2 _ _).1 h1.ge)⟩

end P0086.Tame
