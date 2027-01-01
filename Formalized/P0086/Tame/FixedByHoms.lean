module

public import Formalized.P0086.Tame.InvariantField
public import Mathlib.Algebra.MvPolynomial.Eval
import Formalized.Common.ValuedExtension
import Formalized.P0086.Tame.Basic

/-!
# P0086: fields that are fixed by embeddings, and Gauss valuations

Let `(Ω₁, O₁)` be an algebraically closed valued field that is embedded in a valued field `(Ω, O)`,
and let `S` be a set of further embeddings of the valued field `Ω₁` into `Ω`. The elements of `Ω₁`
on which all embeddings in `S` agree with the given one form a perfect and henselian field
(`P0086.Tame.perfectField_fixedByHoms`, `P0086.Tame.henselianLocalRing_fixedByHoms`).

We also compute the values of polynomials in elements whose residues are algebraically independent:
the value is the largest value of a coefficient (`P0086.Tame.valuation_eval₂_eq`).
-/

@[expose] public section

open IsLocalRing ValuationSubring

universe u

namespace P0086.Tame

/-! ### Fixed fields -/

section Fixed

variable {Ω₁ : Type u} {Ω : Type*} [Field Ω₁] [Field Ω]

/-- The field of all elements on which the homomorphisms in `S` agree with the homomorphism `i`. -/
def fixedByHoms (i : Ω₁ →+* Ω) (S : Set (Ω₁ →+* Ω)) : Subfield Ω₁ :=
  ⨅ ψ : S, (ψ : Ω₁ →+* Ω).eqLocusField i

variable {i : Ω₁ →+* Ω} {S : Set (Ω₁ →+* Ω)}

theorem mem_fixedByHoms {z : Ω₁} : z ∈ fixedByHoms i S ↔ ∀ ψ ∈ S, ψ z = i z := by
  rw [fixedByHoms, Subfield.mem_iInf]
  exact ⟨fun h ψ hψ => h ⟨ψ, hψ⟩, fun h ψ => h ψ ψ.2⟩

/-- The valuation rings of algebraically closed fields are henselian. -/
theorem henselianLocalRing_of_isAlgClosed [IsAlgClosed Ω₁] (O₁ : ValuationSubring Ω₁) :
    HenselianLocalRing O₁ := by
  refine IsAlgebraicallyMaximal.henselianLocalRing fun L _ _ _ _ _ => ?_
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2

/-- The fixed field of a set of embeddings of an algebraically closed field is perfect. -/
theorem perfectField_fixedByHoms [IsAlgClosed Ω₁] : PerfectField (fixedByHoms i S) := by
  obtain ⟨p, hp⟩ := CharP.exists Ω₁
  rcases CharP.char_is_prime_or_zero Ω₁ p with hpp | rfl
  · have : Fact p.Prime := ⟨hpp⟩
    have : CharP Ω p := charP_of_injective_ringHom i.injective p
    have : CharP (fixedByHoms i S) p :=
      (RingHom.charP_iff (fixedByHoms i S).subtype (fixedByHoms i S).subtype.injective p).2 hp
    have : PerfectRing (fixedByHoms i S) p := PerfectRing.ofSurjective _ p fun x => by
      obtain ⟨y, hy⟩ := surjective_frobenius Ω₁ p x
      refine ⟨⟨y, mem_fixedByHoms.2 fun ψ hψ => ?_⟩, Subtype.ext hy⟩
      refine frobenius_inj Ω p ?_
      rw [frobenius_def, frobenius_def, ← map_pow, ← map_pow, ← frobenius_def, hy]
      exact mem_fixedByHoms.1 x.2 ψ hψ
    exact PerfectRing.toPerfectField _ p
  · have := CharP.charP_to_charZero Ω₁
    infer_instance

/-- **The fixed field of a set of embeddings of an algebraically closed valued field is
henselian.** -/
theorem henselianLocalRing_fixedByHoms [IsAlgClosed Ω₁] {O : ValuationSubring Ω}
    (hS : ∀ ψ ∈ S, O.comap ψ = O.comap i) :
    HenselianLocalRing ((O.comap i).comap (algebraMap (fixedByHoms i S) Ω₁)) where
  is_henselian f hf a₀ h1 h2 := by
    have := henselianLocalRing_of_isAlgClosed (O.comap i)
    let N := fixedByHoms i S
    let V := (O.comap i).comap (algebraMap N Ω₁)
    obtain ⟨b, hb, hba⟩ := exists_eval₂_eq_zero (φ := algebraMap N Ω₁) (A := O.comap i) rfl hf h1 h2
    have hba' (ψ : Ω₁ →+* Ω) (hψ : O.comap ψ = O.comap i) :
        O.valuation (ψ b - ψ (a₀ : N)) < 1 := by
      have h3 : (O.comap ψ).valuation (b - (a₀ : N)) < (O.comap ψ).valuation 1 := by
        rw [hψ, map_one]
        exact hba
      rwa [O.valuation_comap_lt_iff, map_one, map_one, map_sub] at h3
    have hroot (ψ : Ω₁ →+* Ω) : f.eval₂ ((ψ.comp (algebraMap N Ω₁)).comp V.subtype) (ψ b) = 0 :=
      (Polynomial.hom_eval₂ f _ ψ b).symm.trans ((congrArg ψ hb).trans (map_zero ψ))
    -- the lift is fixed by the homomorphisms
    have hbN : b ∈ N := mem_fixedByHoms.2 fun ψ hψ => by
      have h3 : ψ.comp (algebraMap N Ω₁) = i.comp (algebraMap N Ω₁) :=
        RingHom.ext fun x => mem_fixedByHoms.1 x.2 ψ hψ
      have h4 := hroot ψ
      rw [h3] at h4
      refine eq_of_eval₂_eq_zero (A := O) (φ := i.comp (algebraMap N Ω₁)) rfl h2 h4 (hroot i) ?_
        (hba' i rfl)
      have h5 := hba' ψ (hS ψ hψ)
      rwa [mem_fixedByHoms.1 (a₀ : N).2 ψ hψ] at h5
    have hbV : (⟨b, hbN⟩ : N) ∈ V := by
      have h3 := (O.comap i).toSubring.add_mem (((O.comap i).valuation_le_one_iff _).1 hba.le) a₀.2
      rwa [show b - algebraMap N Ω₁ a₀ + algebraMap N Ω₁ a₀ = b from sub_add_cancel _ _] at h3
    refine ⟨⟨⟨b, hbN⟩, hbV⟩, ?_, ?_⟩
    · have h3 : (algebraMap N Ω₁).comp V.subtype (f.eval ⟨⟨b, hbN⟩, hbV⟩) = 0 := by
        rw [← Polynomial.eval₂_hom]
        exact hb
      exact Subtype.ext ((map_eq_zero (algebraMap N Ω₁)).1 h3)
    · refine (V.valuation_lt_one_iff _).2 ?_
      have h3 : V.valuation ((⟨b, hbN⟩ : N) - a₀) < V.valuation 1 := by
        rw [(O.comap i).valuation_comap_lt_iff, map_one, map_one, map_sub]
        exact hba
      rwa [map_one] at h3

end Fixed

/-! ### Gauss valuations -/

section Gauss

open MvPolynomial

variable {V Ω I : Type*} [Field V] [Field Ω] [Algebra V Ω] {O : ValuationSubring Ω} {y : I → Ω}
  (hy : ∀ k, y k ∈ O)
  (hind : ∀ Q : MvPolynomial I (ResidueField (O.comap (algebraMap V Ω))),
    Q.eval₂ (residueFieldMap rfl) (fun k => residue O ⟨y k, hy k⟩) = 0 → Q = 0)

include hind

/-- Let the residues of `y` be algebraically independent over the residue field of `V`. A polynomial
over `V` with integral coefficients and a coefficient of the value `1` has the value `1` at `y`.
Its residue lies in every field that contains the residues of `V` and of `y`. -/
theorem exists_eval₂_eq_coe {P : MvPolynomial I V}
    (hP : ∀ ν, O.valuation (algebraMap V Ω (P.coeff ν)) ≤ 1) {ν : I →₀ ℕ}
    (hν : O.valuation (algebraMap V Ω (P.coeff ν)) = 1) {k₁ : Subfield (ResidueField O)}
    (hk : ∀ r : ResidueField (O.comap (algebraMap V Ω)), residueFieldMap rfl r ∈ k₁)
    (hk' : ∀ k, residue O ⟨y k, hy k⟩ ∈ k₁) :
    ∃ z : O, (z : Ω) = P.eval₂ (algebraMap V Ω) y ∧ residue O z ≠ 0 ∧ residue O z ∈ k₁ := by
  let V₀ := O.comap (algebraMap V Ω)
  have hP' (μ : I →₀ ℕ) : P.coeff μ ∈ V₀ := (O.valuation_le_one_iff _).1 (hP μ)
  let Q : MvPolynomial I V₀ := ∑ μ ∈ P.support, monomial μ ⟨P.coeff μ, hP' μ⟩
  have hQ : Q.map V₀.subtype = P := by
    rw [map_sum]
    conv_rhs => rw [← P.support_sum_monomial_coeff]
    exact Finset.sum_congr rfl fun μ _ => map_monomial _ _ _
  let j : V₀ →+* O := restrictAlgebraMap rfl
  let z : O := Q.eval₂ j fun k => ⟨y k, hy k⟩
  have hz : residue O z = (Q.map (residue V₀)).eval₂ (residueFieldMap rfl)
      fun k => residue O ⟨y k, hy k⟩ := by
    rw [eval₂_map]
    exact eval₂_comp_left (residue O) j _ Q
  refine ⟨z, ?_, fun h0 => ?_, ?_⟩
  · conv_rhs => rw [← hQ, eval₂_map]
    exact eval₂_comp_left O.subtype j _ Q
  · rw [hz] at h0
    have h1 : (Q.map (residue V₀)).coeff ν = 0 := by
      rw [hind _ h0]
      rfl
    rw [coeff_map, residue_eq_zero_iff, valuation_lt_one_iff] at h1
    have h2 : Q.coeff ν = ⟨P.coeff ν, hP' ν⟩ := Subtype.ext (by
      have h3 := congrArg (fun R => R.coeff ν) hQ
      rwa [coeff_map] at h3)
    rw [h2] at h1
    have h3 : V₀.valuation (P.coeff ν) < V₀.valuation 1 := by rwa [map_one]
    rw [O.valuation_comap_lt_iff, hν, map_one, map_one] at h3
    exact lt_irrefl _ h3
  · rw [hz, eval₂_eq]
    exact Subfield.sum_mem _ fun μ _ => k₁.mul_mem (hk _)
      (Subfield.prod_mem _ fun k _ => k₁.pow_mem (hk' k) _)

/-- **Gauss valuations.** Let the residues of `y` be algebraically independent over the residue
field of `V`. The value of a polynomial at `y` is the largest value of a coefficient. -/
theorem valuation_eval₂_eq {P : MvPolynomial I V} {ν : I →₀ ℕ} (hν : P.coeff ν ≠ 0)
    (hmax : ∀ μ, O.valuation (algebraMap V Ω (P.coeff μ)) ≤
      O.valuation (algebraMap V Ω (P.coeff ν))) {k₁ : Subfield (ResidueField O)}
    (hk : ∀ r : ResidueField (O.comap (algebraMap V Ω)), residueFieldMap rfl r ∈ k₁)
    (hk' : ∀ k, residue O ⟨y k, hy k⟩ ∈ k₁) :
    O.valuation (P.eval₂ (algebraMap V Ω) y) = O.valuation (algebraMap V Ω (P.coeff ν)) ∧
      ∃ z : O, P.eval₂ (algebraMap V Ω) y = algebraMap V Ω (P.coeff ν) * z ∧ residue O z ≠ 0 ∧
        residue O z ∈ k₁ := by
  have hc : O.valuation (algebraMap V Ω (P.coeff ν)) ≠ 0 := by
    rw [O.valuation.ne_zero_iff]
    exact (_root_.map_ne_zero _).2 hν
  have hcoeff (μ : I →₀ ℕ) : O.valuation (algebraMap V Ω ((C (P.coeff ν)⁻¹ * P).coeff μ)) =
      (O.valuation (algebraMap V Ω (P.coeff ν)))⁻¹ * O.valuation (algebraMap V Ω (P.coeff μ)) := by
    rw [coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀]
  obtain ⟨z, hz, hz0, hzk⟩ := exists_eval₂_eq_coe hy hind (P := C (P.coeff ν)⁻¹ * P) (ν := ν)
    (fun μ => by
      rw [hcoeff]
      exact (mul_le_mul_right (hmax μ) _).trans (inv_mul_cancel₀ hc).le)
    (by rw [hcoeff, inv_mul_cancel₀ hc]) hk hk'
  have h1 : P.eval₂ (algebraMap V Ω) y = algebraMap V Ω (P.coeff ν) * z := by
    rw [hz, eval₂_mul, eval₂_C, map_inv₀, mul_inv_cancel_left₀]
    exact (_root_.map_ne_zero _).2 hν
  refine ⟨?_, z, h1, hz0, hzk⟩
  rw [h1, map_mul]
  have h2 : O.valuation (z : Ω) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 z.2) (not_lt.1 fun h => hz0 ?_)
    exact (residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff z).2 h)
  rw [h2, mul_one]

end Gauss

end P0086.Tame
