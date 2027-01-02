module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Elements that annihilate a minimal prime ideal on a Noetherian subring

Let `𝔮` be a minimal prime ideal of a reduced commutative ring `R`. For every `x` in `𝔮` there is an
element `y` outside of `𝔮` such that `y * x = 0` (`P0160.exists_mul_eq_zero_of_mem_minimalPrimes`).
If `R₀` is a Noetherian subring of `R`, then there is one `y` outside of `𝔮` for all elements `x` of
`𝔮 ∩ R₀` (`P0160.exists_forall_mul_eq_zero`). So equations between elements of `R₀` that hold modulo
`𝔮` become equations in `R` after multiplication by `y`.
-/

@[expose] public section

namespace P0160

variable {R : Type*} [CommRing R] [IsReduced R] {𝔮 : Ideal R}

theorem exists_mul_eq_zero_of_mem_minimalPrimes (h𝔮 : 𝔮 ∈ minimalPrimes R) {x : R} (hx : x ∈ 𝔮) :
    ∃ y ∉ 𝔮, y * x = 0 := by
  have hprime : 𝔮.IsPrime := h𝔮.1.1
  by_contra! h
  let M : Submonoid R := 𝔮.primeCompl ⊔ Submonoid.powers x
  have hM : Disjoint ((⊥ : Ideal R) : Set R) M := by
    rw [Set.disjoint_left]
    rintro _ rfl h0
    obtain ⟨y, hy, _, ⟨n, rfl⟩, hyx⟩ := Submonoid.mem_sup.1 h0
    have h1 : (y * x) ^ (n + 1) = 0 := by
      have h2 : y * x ^ n = 0 := hyx
      linear_combination (y ^ n * x) * h2
    exact h y hy (pow_eq_zero_iff (n.succ_ne_zero) |>.1 h1)
  obtain ⟨p, hp, -, hpM⟩ := Ideal.exists_le_prime_disjoint _ _ hM
  have h1 : p ≤ 𝔮 := fun a ha => by
    by_contra haq
    exact Set.disjoint_left.1 hpM ha (Submonoid.mem_sup_left haq)
  have h2 : 𝔮 ≤ p := h𝔮.2 ⟨hp, bot_le⟩ h1
  exact Set.disjoint_left.1 hpM (h2 hx) (Submonoid.mem_sup_right (Submonoid.mem_powers x))

theorem exists_forall_mul_eq_zero (h𝔮 : 𝔮 ∈ minimalPrimes R) (R₀ : Subring R)
    [IsNoetherianRing R₀] : ∃ y ∉ 𝔮, ∀ x ∈ R₀, x ∈ 𝔮 → y * x = 0 := by
  classical
  have hprime : 𝔮.IsPrime := h𝔮.1.1
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (𝔮.comap R₀.subtype) : (𝔮.comap R₀.subtype).FG)
  have hG' (x : G) : ((x : R₀) : R) ∈ 𝔮 := by
    have h1 : (x : R₀) ∈ 𝔮.comap R₀.subtype := hG ▸ Submodule.subset_span x.2
    exact h1
  choose y hy hyx using fun x : G => exists_mul_eq_zero_of_mem_minimalPrimes h𝔮 (hG' x)
  refine ⟨∏ x, y x, fun h => ?_, fun x hx hxq => ?_⟩
  · obtain ⟨x, -, hx⟩ := hprime.prod_mem_iff.1 h
    exact hy x hx
  · have key : ∀ a ∈ Submodule.span R₀ (G : Set R₀), (∏ x, y x) * (a : R) = 0 := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem a ha =>
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨a, ha⟩ : G)), mul_right_comm,
          hyx ⟨a, ha⟩, zero_mul]
      | zero => simp
      | add a b _ _ ha hb => rw [Subring.coe_add, mul_add, ha, hb, add_zero]
      | smul a b _ hb => rw [smul_eq_mul, Subring.coe_mul, mul_left_comm, hb, mul_zero]
    exact key ⟨x, hx⟩ (by rw [hG]; exact hxq)

end P0160
