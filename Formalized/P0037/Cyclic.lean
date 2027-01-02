module

public import Formalized.P0037.Surjectivity
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Finite.Basic

/-!
# Excluding cyclic extensions of prime degree

In characteristic `p` the difference operator of a generator is nilpotent. A nonzero
fixed difference, after rescaling, gives a solution of `σ x = x + 1`, contradicting
Artin–Schreier closure. Away from `p` use Kummer theory in the presence of the
`p`-th roots of unity.
-/

@[expose] public section

universe u v

open Module Polynomial

namespace P0037.SurjectiveMaps

variable {K : Type u} [Field K] {E : Type v} [Field E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E] {p : ℕ} [Fact p.Prime]

private theorem in_base {σ : Gal(E/K)} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ)
    {x : E} (hx : σ x = x) : ∃ b : K, algebraMap K E b = x := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed x).2
  intro τ
  obtain ⟨n, rfl : σ ^ n = τ⟩ := mem_powers_iff_mem_zpowers.2 (hσ τ)
  induction n with
  | zero => rw [pow_zero, AlgEquiv.one_apply]
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hx, ih]

/-- There can be no element translated by one under a cyclic generator. -/
private theorem no_translation (h : SurjectiveMaps K) (p : ℕ) [Fact p.Prime] [CharP K p]
    {σ : Gal(E/K)} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (x : E) (hx : σ x = x + 1) :
    False := by
  have : CharP E p := (Algebra.charP_iff K E p).1 inferInstance
  have hfx : σ (x ^ p - x) = x ^ p - x := by
    rw [map_sub, map_pow, hx, add_pow_char, one_pow, add_sub_add_right_eq_sub]
  obtain ⟨b, hb⟩ := in_base hσ hfx
  obtain ⟨c, hc⟩ := h.artinSchreier p b
  change c ^ p - c = b at hc
  rw [← hc, map_sub, map_pow] at hb
  have hy : (x - algebraMap K E c) ^ p = x - algebraMap K E c := by
    rw [sub_pow_char]
    rw [← sub_eq_zero, sub_sub_sub_comm, ← hb, sub_self]
  have hm := (Subfield.mem_bot_iff_pow_eq_self E p).2 hy
  have hle : (⊥ : Subfield E) ≤ (algebraMap K E).fieldRange := bot_le
  obtain ⟨d, hd⟩ := RingHom.mem_fieldRange.1 (hle hm)
  have ht : σ x = x := by
    rw [← sub_add_cancel x (algebraMap K E c), ← hd, map_add, σ.commutes, σ.commutes]
  exact one_ne_zero (add_left_cancel (hx.symm.trans (ht.trans (add_zero _).symm)))

omit [FiniteDimensional K E] [IsGalois K E] in
private theorem nilpotent_ext {D : Module.End K E} (hn : IsNilpotent D)
    (h : ∀ x, D (D x) = 0 → D x = 0) : D = 0 := by
  have step (n : ℕ) (x : E) (hx : (D ^ n) x = 0) : D x = 0 := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero, one_apply_eq_self] at hx
      rw [hx, map_zero]
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp] at hx
      exact h x (ih _ hx)
  obtain ⟨n, hn⟩ := hn
  exact LinearMap.ext fun x => step n x (by rw [hn, LinearMap.zero_apply])

/-- A Galois extension of prime degree equal to the characteristic contradicts
Artin–Schreier closure. -/
theorem no_wild (h : SurjectiveMaps K) [CharP K p] (he : finrank K E = p) : False := by
  have hp := Fact.out (p := p.Prime)
  have : IsCyclic Gal(E/K) :=
    isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank K E).trans he)
  obtain ⟨σ, hσ⟩ := ‹IsCyclic Gal(E/K)›
  have ho := orderOf_eq_card_of_forall_mem_zpowers hσ
  rw [IsGalois.card_aut_eq_finrank, he] at ho
  have hn : IsNilpotent (σ.toLinearMap - 1) := by
    have hm : minpoly K σ.toLinearMap = (X - 1) ^ p := by
      rw [minpoly_algEquiv_toLinearMap σ (isOfFinOrder_of_finite σ), ho, sub_pow_char,
        one_pow, map_one]
    have hz := minpoly.aeval K σ.toLinearMap
    rw [hm, map_pow, map_sub, aeval_X, map_one] at hz
    exact ⟨p, hz⟩
  have hd : σ.toLinearMap - 1 = 0 := by
    apply nilpotent_ext hn
    intro x
    change σ (σ x - x) - (σ x - x) = 0 → σ x - x = 0
    intro hx
    by_contra hne
    apply h.no_translation p hσ (x / (σ x - x))
    rw [map_div₀, sub_eq_zero.mp hx, div_add_one hne, add_sub_cancel]
  have hσ' : σ = 1 := by
    ext x
    exact DFunLike.congr_fun (sub_eq_zero.mp hd) x
  rw [hσ', orderOf_one] at ho
  exact hp.ne_one ho.symm

/-- A Galois extension of prime degree prime to the characteristic contradicts
power surjectivity when the ground field has the corresponding roots of unity. -/
theorem no_tame (h : SurjectiveMaps K) (he : finrank K E = p) (hp : (p : K) ≠ 0)
    (hr : (primitiveRoots p K).Nonempty) : False := by
  have : IsCyclic Gal(E/K) :=
    isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank K E).trans he)
  obtain ⟨α, ⟨a, ha⟩, hα⟩ := exists_root_adjoin_eq_top_of_isCyclic K E (by rwa [he])
  have hi := irreducible_X_pow_sub_C_of_root_adjoin_eq_top ha.symm hα
  rw [he] at hi
  obtain ⟨x, hx⟩ := h.power p hp a
  have hroot : IsRoot (X ^ p - C a) x := by
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
    exact hx
  have hone := degree_eq_one_of_irreducible_of_root hi hroot
  have hp' := Fact.out (p := p.Prime)
  rw [degree_X_pow_sub_C hp'.pos] at hone
  exact hp'.ne_one (by exact_mod_cast hone)

end P0037.SurjectiveMaps
