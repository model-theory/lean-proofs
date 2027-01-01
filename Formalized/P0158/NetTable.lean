module

public import Formalized.P0158.Stages
public import Formalized.P0158.TestNets
public import Formalized.P0153.Approx

/-!
# Nets and tables for a finite probability space

Let `P` be a probability distribution on a finite set `Ω`, and let `R` be a relation between a set
`V` and `Ω` such that the family of the sets `{ω | R v ω}` has bounded VC-dimension.

* `P0158.exists_net_points`: a *net*. There are boundedly many elements `v₁, …, v_N` of `V` such
  that for every `v` some `vᵢ` has the property that `R v ω` and `R vᵢ ω` have different truth
  values with probability at most `ε`.
* `P0158.exists_table`: a *table*. There are boundedly many points `ω₁, …, ω_s` of `Ω` such that
  for every `v` the share of the `i` with `R v ωᵢ` differs from the probability of `R v ω` by at
  most `ε`.

The bounds depend only on the VC-dimension and on `ε`. Both statements are forms of the theorem
of Vapnik and Chervonenkis.
-/

@[expose] public section

open Finset FiniteEntropy

namespace P0158

/-- A finite nonempty set with at most `N` elements is contained in the range of a function on
`Fin N`. -/
theorem exists_fin_forall_mem {α : Type*} (S : Finset α) (a₀ : α) {N : ℕ} (hN : S.card ≤ N) :
    ∃ f : Fin N → α, ∀ a ∈ S, ∃ i, f i = a := by
  classical
  refine ⟨fun i => if h : i.1 < S.card then (S.equivFin.symm ⟨i.1, h⟩).1 else a₀, fun a ha => ?_⟩
  refine ⟨⟨(S.equivFin ⟨a, ha⟩).1, (S.equivFin ⟨a, ha⟩).2.trans_le hN⟩, ?_⟩
  simp

variable {Ω V : Type*} [Fintype Ω] {P : Ω → ℝ}

open Classical in
/-- **Nets.** -/
theorem exists_net_points (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1) [Nonempty V]
    (R : V → Ω → Prop) {d : ℕ} (hd : 1 ≤ d)
    (hvc : P0153.VCDimLE (fun (vv : V × V) (ω : Ω) => ¬ (R vv.1 ω ↔ R vv.2 ω)) d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ pts : Fin (2 ^ Nat.floor ((2 * (d : ℝ) / ε) * Real.log (11 / ε))) → V,
      ∀ v, ∃ i, cprob P (fun ω => ¬ (R v ω ↔ R (pts i) ω)) ≤ ε := by
  -- the traces
  let W := {A : Finset Ω // ∃ v, ∀ ω, ω ∈ A ↔ R v ω}
  have hrep : ∀ A : W, ∃ v, ∀ ω, ω ∈ A.1 ↔ R v ω := fun A => A.2
  choose rep hrep using hrep
  have hvc' : P0153.VCDimLE (fun (AA : W × W) (ω : Ω) => ¬ (ω ∈ AA.1.1 ↔ ω ∈ AA.2.1)) d := by
    intro y hy
    refine hvc y fun s => ?_
    obtain ⟨AA, hAA⟩ := hy s
    refine ⟨(rep AA.1, rep AA.2), fun i => ?_⟩
    change ¬ (R (rep AA.1) (y i) ↔ R (rep AA.2) (y i)) ↔ i ∈ s
    rw [← hrep, ← hrep]
    exact hAA i
  obtain ⟨N₀, hN₀, hnet⟩ := exists_net_of_vcDimLE (W := W) (fun (ω : Ω) (A : W) => ω ∈ A.1) hd
    hvc' hε0 hε1 P ⟨hP, hP1⟩
  -- one point for every pattern on the net
  have hc : ∀ Q : Finset Ω, ∃ v : V, (∃ v', ∀ ω ∈ N₀, (R v' ω ↔ ω ∈ Q)) →
      ∀ ω ∈ N₀, (R v ω ↔ ω ∈ Q) := fun Q => by
    by_cases h : ∃ v', ∀ ω ∈ N₀, (R v' ω ↔ ω ∈ Q)
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨Classical.arbitrary V, fun h' => absurd h' h⟩
  choose c hc using hc
  have hcard : (N₀.powerset.image c).card ≤
      2 ^ Nat.floor ((2 * (d : ℝ) / ε) * Real.log (11 / ε)) :=
    card_image_le.trans ((card_powerset N₀).le.trans (Nat.pow_le_pow_right (by norm_num) hN₀))
  obtain ⟨pts, hpts⟩ := exists_fin_forall_mem (N₀.powerset.image c) (Classical.arbitrary V) hcard
  refine ⟨pts, fun v => ?_⟩
  obtain ⟨i, hi⟩ := hpts (c (N₀.filter fun ω => R v ω))
    (mem_image_of_mem c (mem_powerset.2 (filter_subset _ _)))
  refine ⟨i, ?_⟩
  rw [hi]
  have hagree := hc (N₀.filter fun ω => R v ω) ⟨v, fun ω hω => by simp [hω]⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = c (N₀.filter fun ω => R v ω) := ⟨_, rfl⟩
  rw [← hv'] at hagree ⊢
  have h := hnet ⟨univ.filter fun ω => R v ω, v, fun ω => by simp⟩
    ⟨univ.filter fun ω => R v' ω, v', fun ω => by simp⟩ fun ω hω => by
      have := hagree ω hω
      simp only [mem_filter, mem_univ, true_and]
      rw [this, mem_filter]
      exact ⟨fun h => ⟨hω, h⟩, fun h => h.2⟩
  refine le_trans (le_of_eq ?_) h
  rw [cprob_eq_prob]
  unfold prob
  refine sum_congr rfl fun ω _ => ?_
  simp only [mem_filter, mem_univ, true_and]
  by_cases hiff : (R v ω ↔ R v' ω)
  · rw [ite_eq_right (not_not.2 hiff), ite_eq_left hiff]
  · rw [ite_eq_left hiff, ite_eq_right hiff]

universe u₁ u₂

/-- **Tables.** For every `D` and every `ε > 0` there is a number `s > 0` such that the following
holds for every probability distribution `P` on a finite set `Ω` and every relation `R` between a
set `V` and `Ω` such that the sets `{ω | R v ω}` have VC-dimension at most `D`. There is a sequence
of `s` elements of `Ω` such that, for every `v`, the share of the `i` with `R v (ω i)` differs
from the probability of `R v ω` by at most `ε`. -/
theorem exists_table (D : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ s : ℕ, 0 < s ∧
    ∀ {V : Type u₁} {Ω : Type u₂} [Fintype Ω] (P : Ω → ℝ), (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      ∀ R : V → Ω → Prop, P0153.VCDimLE R D →
      ∃ ω : Fin s → Ω, ∀ v, |P0153.freq (fun i => R v (ω i)) - cprob P (R v)| ≤ ε := by
  classical
  obtain ⟨s, hs, hsample⟩ := P0153.exists_sample.{u₁, u₂} D (half_pos hε)
  refine ⟨s, hs, fun {V Ω} _ P hP hP1 R hR => ?_⟩
  -- every point is repeated, in proportion to its probability
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card Ω := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = n + ⌈4 * (n : ℝ) / ε⌉₊ := ⟨_, rfl⟩
  have hn0 : 0 < n := by
    rw [hn, Fintype.card_pos_iff]
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp at hP1
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hMn : 4 * (n : ℝ) / ε ≤ (M : ℝ) - n := by
    rw [hM]
    push_cast
    have := Nat.le_ceil (4 * (n : ℝ) / ε)
    linarith
  have hMn0 : 0 < 4 * (n : ℝ) / ε := by positivity
  let c : Ω → ℕ := fun ω => ⌊(M : ℝ) * P ω⌋₊
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hc1 : ∀ ω, (c ω : ℝ) ≤ M * P ω := fun ω => Nat.floor_le (mul_nonneg hM0 (hP ω))
  have hc2 : ∀ ω, (M : ℝ) * P ω - 1 ≤ c ω := fun ω => by
    have := Nat.lt_floor_add_one ((M : ℝ) * P ω)
    linarith
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = ∑ ω, (c ω : ℝ) := ⟨_, rfl⟩
  have hM'1 : M' ≤ M := by
    rw [hM']
    calc ∑ ω, (c ω : ℝ) ≤ ∑ ω, (M : ℝ) * P ω := sum_le_sum fun ω _ => hc1 ω
      _ = M := by rw [← mul_sum, hP1, mul_one]
  have hM'2 : (M : ℝ) - n ≤ M' := by
    rw [hM']
    calc (M : ℝ) - n = ∑ ω, ((M : ℝ) * P ω - 1) := by
          rw [sum_sub_distrib, ← mul_sum, hP1, mul_one, sum_const, card_univ, ← hn]
          simp
      _ ≤ ∑ ω, (c ω : ℝ) := sum_le_sum fun ω _ => hc2 ω
  have hM'0 : 0 < M' := by linarith
  have hcard : (Fintype.card (Σ ω : Ω, Fin (c ω)) : ℝ) = M' := by
    rw [hM', Fintype.card_sigma]
    simp
  have : Nonempty (Σ ω : Ω, Fin (c ω)) := by
    rw [← Fintype.card_pos_iff]
    have : (0 : ℝ) < Fintype.card (Σ ω : Ω, Fin (c ω)) := by rw [hcard]; exact hM'0
    exact_mod_cast this
  obtain ⟨ω', hω'⟩ := hsample (X := V) (Ω := Σ ω : Ω, Fin (c ω)) (fun v ω' => R v ω'.1)
    (hR.comp id Sigma.fst)
  refine ⟨fun i => (ω' i).1, fun v => ?_⟩
  have h1 := hω' v
  -- the frequency among the repeated points
  have h2 : P0153.freq (fun ω' : Σ ω : Ω, Fin (c ω) => R v ω'.1) =
      (∑ ω, (c ω : ℝ) * if R v ω then 1 else 0) / M' := by
    unfold P0153.freq
    rw [hcard, Fintype.sum_sigma]
    congr 1
    refine sum_congr rfl fun ω _ => ?_
    change (∑ _y : Fin (c ω), if R v ω then (1 : ℝ) else 0) = _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : cprob P (R v) = ∑ ω, P ω * if R v ω then 1 else 0 := by
    rw [cprob_eq_prob]
    unfold prob
    exact sum_congr rfl fun ω _ => by split_ifs <;> simp
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∑ ω, (c ω : ℝ) * if R v ω then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨pr, hpr⟩ : ∃ pr : ℝ, pr = ∑ ω, P ω * if R v ω then 1 else 0 := ⟨_, rfl⟩
  rw [← ha] at h2
  rw [← hpr] at h3
  have hpr0 : 0 ≤ pr := by
    rw [hpr]
    exact sum_nonneg fun ω _ => mul_nonneg (hP ω) (by split_ifs <;> norm_num)
  have hpr1 : pr ≤ 1 := by
    rw [hpr]
    refine le_trans (sum_le_sum fun ω _ => ?_) hP1.le
    have := hP ω
    split_ifs <;> simp [this]
  have ha1 : a ≤ M * pr := by
    rw [ha, hpr, mul_sum]
    refine sum_le_sum fun ω _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc1 ω) (by split_ifs <;> norm_num)
  have ha2 : (M : ℝ) * pr - n ≤ a := by
    rw [ha, hpr, mul_sum]
    calc ∑ ω, (M : ℝ) * (P ω * if R v ω then 1 else 0) - n
        = ∑ ω, ((M : ℝ) * (P ω * if R v ω then 1 else 0) - 1) := by
          rw [sum_sub_distrib, sum_const, card_univ, ← hn]
          simp
      _ ≤ ∑ ω, (c ω : ℝ) * if R v ω then 1 else 0 := by
          refine sum_le_sum fun ω _ => ?_
          have := hc2 ω
          have := hP ω
          split_ifs
          · linarith
          · simp
  have hn4 : (n : ℝ) ≤ ε / 4 * M' := by
    have h4 : 4 * (n : ℝ) / ε ≤ M' := by linarith
    rw [div_le_iff₀ hε] at h4
    linarith
  have h5 : |a / M' - pr| ≤ ε / 2 := by
    have e : a / M' - pr = (a - pr * M') / M' := by
      field_simp
    have h6 : 0 ≤ pr * ((M : ℝ) - M') := mul_nonneg hpr0 (by linarith)
    have h7 : pr * ((M : ℝ) - M') ≤ n := by
      calc pr * ((M : ℝ) - M') ≤ 1 * ((M : ℝ) - M') :=
            mul_le_mul_of_nonneg_right hpr1 (by linarith)
        _ ≤ n := by linarith
    rw [e, abs_le]
    constructor
    · rw [le_div_iff₀ hM'0]
      nlinarith
    · rw [div_le_iff₀ hM'0]
      nlinarith
  rw [h2] at h1
  rw [h3]
  calc |P0153.freq (fun i => R v (ω' i).1) - pr|
      = |(P0153.freq (fun i => R v (ω' i).1) - a / M') + (a / M' - pr)| := by ring_nf
    _ ≤ |P0153.freq (fun i => R v (ω' i).1) - a / M'| + |a / M' - pr| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h5
    _ = ε := by ring

end P0158
