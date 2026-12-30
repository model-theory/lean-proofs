module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Torsion that is supported on a closed set

Let `A` be a Noetherian ring, `J` an ideal, `s` an element and `𝔞` an ideal of `A`. Suppose that
every associated prime of `A / J` that contains `s` contains `𝔞`. Then a power of `𝔞` kills the
`s`-torsion of `A / J`: there is `e` such that `x f ∈ J` for all `x ∈ 𝔞 ^ e` and all `f` with
`s ^ t f ∈ J` for some `t`.

Proof: the `s`-torsion `N` of `A / J` is a finitely generated module. An associated prime of `N`
is an associated prime of `A / J`, and it contains `s`, because it is the annihilator of an
element that is killed by a power of `s`. So all associated primes of `N` contain `𝔞`; the
radical of the annihilator of `N` is their intersection, and `𝔞` is finitely generated.

* `P0102.exists_pow_mul_mem_of_associatedPrimes`: the statement.
-/

@[expose] public section

namespace P0102

/-- If every associated prime of `A / J` that contains `s` contains `𝔞`, then a power of `𝔞`
kills the `s`-torsion of `A / J`. -/
theorem exists_pow_mul_mem_of_associatedPrimes {A : Type*} [CommRing A] [IsNoetherianRing A]
    (J : Ideal A) (s : A) (𝔞 : Ideal A)
    (h : ∀ 𝔮 ∈ associatedPrimes A (A ⧸ J), s ∈ 𝔮 → 𝔞 ≤ 𝔮) :
    ∃ e : ℕ, ∀ f : A, (∃ t : ℕ, s ^ t * f ∈ J) → ∀ x ∈ 𝔞 ^ e, x * f ∈ J := by
  let N : Submodule A (A ⧸ J) := Submodule.torsion' A (A ⧸ J) (Submonoid.powers s)
  have hN : 𝔞 ≤ (Module.annihilator A N).radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine le_sInf fun 𝔮 h𝔮 => ?_
    have h𝔮N : 𝔮 ∈ associatedPrimes A N :=
      Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A N h𝔮
    refine h 𝔮 (associatedPrimes.subset_of_injective N.injective_subtype h𝔮N) ?_
    obtain ⟨_, ⟨x, ⟨⟨_, t, rfl⟩, hx⟩⟩, rfl⟩ := h𝔮N
    exact ⟨t, Submodule.mem_colon_singleton.2 (Subtype.ext hx)⟩
  obtain ⟨e, he⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hN (IsNoetherian.noetherian 𝔞)
  refine ⟨e, fun f ⟨t, hf⟩ x hx => ?_⟩
  have hfN : Ideal.Quotient.mk J f ∈ N :=
    ⟨⟨s ^ t, t, rfl⟩, (Ideal.Quotient.eq_zero_iff_mem (I := J)).2 hf⟩
  exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1
    (congrArg Subtype.val (Module.mem_annihilator.1 (he hx) ⟨_, hfN⟩))

end P0102
