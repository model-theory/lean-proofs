module

public import Formalized.P0086.Tame.Subfield
import Formalized.Common.ValuedExtension

/-!
# P0086: the largest invariant subfield of a henselian field

Let `(Ω, O)` be a valued field, let `Γ` be a group of automorphisms of the valued field `Ω`, and let
`E` be a subfield of `Ω`. The elements `x` such that `τ x` lies in `E` for all `τ ∈ Γ` form the
largest subfield `H` of `E` that is invariant under `Γ` (`P0086.Tame.invariantSubfield`). We show
that `H` is perfect and henselian if `E` is perfect and henselian
(`P0086.Tame.perfectField_invariantSubfield`,
`P0086.Tame.henselianLocalRing_invariantSubfield`).
-/

@[expose] public section

open IsLocalRing Polynomial ValuationSubring

namespace P0086.Tame

/-! ### Simple roots -/

section Root

variable {K L : Type*} [Field K] [Field L] {φ : K →+* L} {V : ValuationSubring K}
  {A : ValuationSubring L} (hA : A.comap φ = V) {f : V[X]} {a₀ : V}

include hA

/-- Simple zeros of the residue polynomial lift to a henselian extension field. -/
theorem exists_eval₂_eq_zero [HenselianLocalRing A] (hf : f.Monic)
    (h1 : f.eval a₀ ∈ maximalIdeal V) (h2 : IsUnit (f.derivative.eval a₀)) :
    ∃ b : L, f.eval₂ (φ.comp V.subtype) b = 0 ∧ A.valuation (b - φ a₀) < 1 := by
  let _ : Algebra K L := φ.toAlgebra
  let j : V →+* A := restrictAlgebraMap hA
  have h1' : (f.map j).eval (j a₀) ∈ maximalIdeal A := by
    rw [eval_map_apply]
    exact map_nonunit j _ h1
  have h2' : IsUnit ((f.map j).derivative.eval (j a₀)) := by
    rw [derivative_map, eval_map_apply]
    exact h2.map j
  obtain ⟨b, hb, hba⟩ := HenselianLocalRing.is_henselian (f.map j) (hf.map j) (j a₀) h1' h2'
  refine ⟨b, ?_, ?_⟩
  · have h3 := congrArg A.subtype hb
    rwa [eval_map, hom_eval₂, map_zero] at h3
  · exact (A.valuation_lt_one_iff _).1 hba

/-- A simple zero of the residue polynomial has at most one lift. -/
theorem eq_of_eval₂_eq_zero (h2 : IsUnit (f.derivative.eval a₀)) {b b' : L}
    (hb : f.eval₂ (φ.comp V.subtype) b = 0) (hb' : f.eval₂ (φ.comp V.subtype) b' = 0)
    (hba : A.valuation (b - φ a₀) < 1) (hba' : A.valuation (b' - φ a₀) < 1) : b = b' := by
  let _ : Algebra K L := φ.toAlgebra
  let j : V →+* A := restrictAlgebraMap hA
  have hmem {b : L} (h : A.valuation (b - φ a₀) < 1) : b ∈ A := by
    have h1 := A.toSubring.add_mem ((A.valuation_le_one_iff _).1 h.le) (j a₀).2
    rwa [show b - φ a₀ + (j a₀ : L) = b from sub_add_cancel b (φ a₀)] at h1
  obtain ⟨b, rfl⟩ : ∃ c : A, (c : L) = b := ⟨⟨b, hmem hba⟩, rfl⟩
  obtain ⟨b', rfl⟩ : ∃ c : A, (c : L) = b' := ⟨⟨b', hmem hba'⟩, rfl⟩
  have hroot {b : A} (h : f.eval₂ (φ.comp V.subtype) (b : L) = 0) : (f.map j).eval b = 0 := by
    refine Subtype.ext ?_
    rw [eval_map]
    exact (hom_eval₂ f j A.subtype b).trans h
  have hm : b - j a₀ ∈ maximalIdeal A := (A.valuation_lt_one_iff _).2 hba
  have hm' : b' - j a₀ ∈ maximalIdeal A := (A.valuation_lt_one_iff _).2 hba'
  have hd : b' - b ∈ maximalIdeal A := by
    have h3 := Ideal.sub_mem _ hm' hm
    rwa [sub_sub_sub_cancel_right] at h3
  -- the derivative does not vanish
  have hunit : IsUnit ((f.map j).derivative.eval b) := by
    have h3 : IsUnit ((f.map j).derivative.eval (j a₀)) := by
      rw [derivative_map, eval_map_apply]
      exact h2.map j
    have h4 : (f.map j).derivative.eval b - (f.map j).derivative.eval (j a₀) ∈ maximalIdeal A :=
      Ideal.mem_of_dvd _ (sub_dvd_eval_sub _ _ _) hm
    by_contra h5
    have h6 := Ideal.sub_mem _ ((mem_maximalIdeal _).2 h5) h4
    rw [sub_sub_cancel] at h6
    exact (mem_maximalIdeal _).1 h6 h3
  obtain ⟨k, hk⟩ := (f.map j).binom_expansion b (b' - b)
  rw [add_sub_cancel, hroot hb, hroot hb', zero_add] at hk
  have h3 : ((f.map j).derivative.eval b + k * (b' - b)) * (b' - b) = 0 := by
    rw [hk]
    ring
  rcases mul_eq_zero.1 h3 with h4 | h4
  · have h5 : (f.map j).derivative.eval b ∈ maximalIdeal A := by
      rw [eq_neg_of_add_eq_zero_left h4]
      exact Ideal.neg_mem_iff _ |>.2 (Ideal.mul_mem_left _ _ hd)
    exact absurd hunit ((mem_maximalIdeal _).1 h5)
  · exact congrArg Subtype.val (sub_eq_zero.1 h4).symm

end Root

/-! ### The invariant subfield -/

section Invariant

variable {Ω : Type*} [Field Ω]

/-- The largest subfield of `E` that is invariant under the group `Γ` of automorphisms. -/
def invariantSubfield (Γ : Subgroup (Ω ≃+* Ω)) (E : Subfield Ω) : Subfield Ω :=
  ⨅ τ : Γ, E.comap ((τ : Ω ≃+* Ω) : Ω →+* Ω)

variable {Γ : Subgroup (Ω ≃+* Ω)} {E : Subfield Ω}

theorem mem_invariantSubfield {x : Ω} : x ∈ invariantSubfield Γ E ↔ ∀ τ ∈ Γ, τ x ∈ E := by
  rw [invariantSubfield, Subfield.mem_iInf]
  exact ⟨fun h τ hτ => h ⟨τ, hτ⟩, fun h τ => h τ τ.2⟩

theorem invariantSubfield_le : invariantSubfield Γ E ≤ E := fun _ hx =>
  mem_invariantSubfield.1 hx 1 Γ.one_mem

theorem apply_mem_invariantSubfield {τ : Ω ≃+* Ω} (hτ : τ ∈ Γ) {x : Ω}
    (hx : x ∈ invariantSubfield Γ E) : τ x ∈ invariantSubfield Γ E :=
  mem_invariantSubfield.2 fun τ' hτ' => mem_invariantSubfield.1 hx (τ' * τ) (Γ.mul_mem hτ' hτ)

/-- The invariant subfield of a perfect field is perfect. -/
theorem perfectField_invariantSubfield [PerfectField E] :
    PerfectField (invariantSubfield Γ E) := by
  obtain ⟨p, hp⟩ := CharP.exists Ω
  rcases CharP.char_is_prime_or_zero Ω p with hpp | rfl
  · have : Fact p.Prime := ⟨hpp⟩
    have : CharP E p := (RingHom.charP_iff E.subtype E.subtype.injective p).2 hp
    have : CharP (invariantSubfield Γ E) p :=
      (RingHom.charP_iff (invariantSubfield Γ E).subtype
        (invariantSubfield Γ E).subtype.injective p).2 hp
    have hE (x : Ω) (hx : x ∈ E) : ∃ y ∈ E, y ^ p = x := by
      obtain ⟨y, hy⟩ := surjective_frobenius E p ⟨x, hx⟩
      exact ⟨y, y.2, congrArg Subtype.val hy⟩
    have : PerfectRing (invariantSubfield Γ E) p := PerfectRing.ofSurjective _ p fun x => by
      obtain ⟨y, -, hy⟩ := hE x (invariantSubfield_le x.2)
      refine ⟨⟨y, mem_invariantSubfield.2 fun τ hτ => ?_⟩, Subtype.ext hy⟩
      obtain ⟨z, hz, hzy⟩ := hE (τ x) (mem_invariantSubfield.1 x.2 τ hτ)
      have h1 : z = τ y := by
        refine frobenius_inj Ω p ?_
        rw [frobenius_def, frobenius_def, hzy, ← map_pow, hy]
      exact h1 ▸ hz
    exact PerfectRing.toPerfectField _ p
  · have := CharP.charP_to_charZero Ω
    infer_instance

/-- **The invariant subfield of a henselian field is henselian.** -/
theorem henselianLocalRing_invariantSubfield {O : ValuationSubring Ω}
    [HenselianLocalRing (O.comap (algebraMap E Ω))]
    (hΓ : ∀ τ ∈ Γ, O.comap (τ : Ω →+* Ω) = O) :
    HenselianLocalRing (O.comap (algebraMap (invariantSubfield Γ E) Ω)) where
  is_henselian f hf a₀ h1 h2 := by
    let H := invariantSubfield Γ E
    let V := O.comap (algebraMap H Ω)
    -- the zeros for the automorphisms in `Γ`
    have key (τ : Ω ≃+* Ω) (hτ : τ ∈ Γ) : ∃ b ∈ E,
        f.eval₂ (((τ : Ω →+* Ω).comp (algebraMap H Ω)).comp V.subtype) b = 0 ∧
          O.valuation (b - τ (a₀ : H)) < 1 := by
      let φ : H →+* E := ((τ : Ω →+* Ω).comp (algebraMap H Ω)).codRestrict E fun x =>
        mem_invariantSubfield.1 x.2 τ hτ
      have hφ : (O.comap (algebraMap E Ω)).comap φ = V := by
        have h3 : (O.comap (τ : Ω →+* Ω)).comap (algebraMap H Ω) = V := by rw [hΓ τ hτ]
        exact h3
      obtain ⟨b, hb, hba⟩ := exists_eval₂_eq_zero hφ hf h1 h2
      refine ⟨b, b.2, ?_, ?_⟩
      · exact (hom_eval₂ f (φ.comp V.subtype) (algebraMap E Ω) b).symm.trans
          ((congrArg _ hb).trans (map_zero _))
      · have h3 : (O.comap (algebraMap E Ω)).valuation (b - φ a₀) <
            (O.comap (algebraMap E Ω)).valuation 1 := by rwa [map_one]
        rw [O.valuation_comap_lt_iff, map_one, map_one] at h3
        exact h3
    obtain ⟨b, hbE, hb, hba⟩ := key 1 Γ.one_mem
    have hbH : b ∈ H := by
      refine mem_invariantSubfield.2 fun τ hτ => ?_
      obtain ⟨b', hb'E, hb', hba'⟩ := key τ hτ
      have hφ : O.comap ((τ : Ω →+* Ω).comp (algebraMap H Ω)) = V := by
        have h3 : (O.comap (τ : Ω →+* Ω)).comap (algebraMap H Ω) = V := by rw [hΓ τ hτ]
        exact h3
      have h3 : τ b = b' := by
        refine eq_of_eval₂_eq_zero hφ h2 ?_ hb' ?_ hba'
        · exact (hom_eval₂ f _ (τ : Ω →+* Ω) b).symm.trans ((congrArg _ hb).trans (map_zero _))
        · have h4 : (O.comap (τ : Ω →+* Ω)).valuation (b - (a₀ : H)) <
              (O.comap (τ : Ω →+* Ω)).valuation 1 := by
            rw [hΓ τ hτ, map_one]
            exact hba
          rw [O.valuation_comap_lt_iff, map_one, map_one, map_sub] at h4
          exact h4
      exact h3 ▸ hb'E
    have hbV : (⟨b, hbH⟩ : H) ∈ V := by
      have h3 := O.toSubring.add_mem ((O.valuation_le_one_iff _).1 hba.le) a₀.2
      rwa [show b - (1 : Ω ≃+* Ω) (a₀ : H) + algebraMap H Ω a₀ = b from sub_add_cancel _ _] at h3
    refine ⟨⟨⟨b, hbH⟩, hbV⟩, ?_, ?_⟩
    · have h3 : (algebraMap H Ω).comp V.subtype (f.eval ⟨⟨b, hbH⟩, hbV⟩) = 0 := by
        rw [← eval₂_hom]
        exact hb
      exact Subtype.ext ((map_eq_zero (algebraMap H Ω)).1 h3)
    · refine (V.valuation_lt_one_iff _).2 ?_
      have h3 : V.valuation ((⟨b, hbH⟩ : H) - a₀) < V.valuation 1 := by
        rw [O.valuation_comap_lt_iff, map_one, map_one, map_sub]
        exact hba
      rwa [map_one] at h3

end Invariant

end P0086.Tame
