module

public import Formalized.P0158.Nets
public import Formalized.P0153.VC
public import TauCeti.Combinatorics.SetFamily.Shatter

/-!
# Nets for tests of several sorts

* `P0158.exists_net_of_vcDimLE`: the nets of `Formalized.P0158.Nets`, with the assumption on the
  VC-dimension in the form of `P0153.VCDimLE`.
* `P0158.exists_net_sigma`: if the tests are of finitely many sorts and every sort has nets of
  bounded size, then so has the set of all tests.
-/

@[expose] public section

open Finset

namespace P0158

variable {W Tst : Type*} [Fintype W] [Fintype Tst]

open Classical in
/-- **Nets**, for a family without large shattered sets in the sense of `P0153.VCDimLE`. -/
theorem exists_net_of_vcDimLE (ans : Tst → W → Prop) {d : ℕ} (hd : 1 ≤ d)
    (hvc : P0153.VCDimLE (fun (ww : W × W) (τ : Tst) => ¬ (ans τ ww.1 ↔ ans τ ww.2)) d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ β ∈ FiniteMinimax.simplex Tst, ∃ N : Finset Tst,
      N.card ≤ Nat.floor ((2 * (d : ℝ) / ε) * Real.log (11 / ε)) ∧
      ∀ w w', (∀ τ ∈ N, ans τ w ↔ ans τ w') →
        ∑ τ, (if (ans τ w ↔ ans τ w') then 0 else β τ) ≤ ε := by
  refine exists_net ans hd (Finset.vcDim_le_iff.2 fun t ht => ?_) hε0 hε1
  by_contra hlt
  refine hvc.not_shatters (ι := t) (by simpa using hlt) (fun i => i.1) fun s => ?_
  obtain ⟨u, hu, hut⟩ := @ht (s.toFinset.map (Function.Embedding.subtype _))
    (Finset.map_subtype_subset _)
  obtain ⟨ww, -, rfl⟩ := mem_image.1 hu
  refine ⟨ww, fun i => ?_⟩
  have := congrArg ((i : Tst) ∈ ·) hut
  simpa [diffSet] using this

variable {ι : Type*} [Fintype ι] {Ts : ι → Type*} [∀ i, Fintype (Ts i)]

omit [Fintype W] in
open Classical in
/-- **Nets for tests of several sorts.** -/
theorem exists_net_sigma (ans : ∀ i, Ts i → W → Prop) (n : ι → ℕ) {ε : ℝ}
    (hnet : ∀ i, ∀ β ∈ FiniteMinimax.simplex (Ts i), ∃ N : Finset (Ts i), N.card ≤ n i ∧
      ∀ w w', (∀ τ ∈ N, ans i τ w ↔ ans i τ w') →
        ∑ τ, (if (ans i τ w ↔ ans i τ w') then 0 else β τ) ≤ ε) :
    ∀ β ∈ FiniteMinimax.simplex (Σ i, Ts i), ∃ N : Finset (Σ i, Ts i), N.card ≤ ∑ i, n i ∧
      ∀ w w', (∀ τ ∈ N, ans τ.1 τ.2 w ↔ ans τ.1 τ.2 w') →
        ∑ τ : Σ i, Ts i, (if (ans τ.1 τ.2 w ↔ ans τ.1 τ.2 w') then 0 else β τ) ≤ ε := by
  intro β hβ
  -- the mass of every sort
  set mass : ι → ℝ := fun i => ∑ τ : Ts i, β ⟨i, τ⟩ with hmass
  have hmass0 : ∀ i, 0 ≤ mass i := fun i => sum_nonneg fun τ _ => hβ.1 _
  have hmass1 : ∑ i, mass i = 1 := by
    rw [← hβ.2, Fintype.sum_sigma]
  have key : ∀ i, ∃ N : Finset (Ts i), N.card ≤ n i ∧
      ∀ w w', (∀ τ ∈ N, ans i τ w ↔ ans i τ w') →
        ∑ τ, (if (ans i τ w ↔ ans i τ w') then 0 else β ⟨i, τ⟩) ≤ mass i * ε := by
    intro i
    rcases (hmass0 i).eq_or_lt with h0 | h0
    · refine ⟨∅, Nat.zero_le _, fun w w' _ => ?_⟩
      have hz : ∀ τ : Ts i, β ⟨i, τ⟩ = 0 := fun τ =>
        (sum_eq_zero_iff_of_nonneg fun τ _ => hβ.1 _).1 h0.symm τ (mem_univ τ)
      rw [← h0, zero_mul]
      exact (sum_eq_zero fun τ _ => by split_ifs <;> simp [hz]).le
    · obtain ⟨N, hN, hNnet⟩ := hnet i (fun τ => β ⟨i, τ⟩ / mass i)
        ⟨fun τ => div_nonneg (hβ.1 _) h0.le, by rw [← sum_div]; exact div_self h0.ne'⟩
      refine ⟨N, hN, fun w w' hagree => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (hNnet w w' hagree) h0.le
      refine le_trans (le_of_eq ?_) h1
      rw [mul_sum]
      refine sum_congr rfl fun τ _ => ?_
      split_ifs
      · rw [mul_zero]
      · field_simp
  choose N hN hNnet using key
  refine ⟨univ.sigma N, ?_, fun w w' hagree => ?_⟩
  · rw [card_sigma]
    exact sum_le_sum fun i _ => hN i
  · rw [Fintype.sum_sigma]
    calc ∑ i, ∑ τ : Ts i, (if (ans i τ w ↔ ans i τ w') then 0 else β ⟨i, τ⟩)
        ≤ ∑ i, mass i * ε := sum_le_sum fun i _ =>
          hNnet i w w' fun τ hτ => hagree ⟨i, τ⟩ (mem_sigma.2 ⟨mem_univ i, hτ⟩)
      _ = ε := by rw [← sum_mul, hmass1, one_mul]

end P0158
