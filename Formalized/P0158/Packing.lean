module

public import Formalized.Common.FiniteGibbs

/-!
# Families of sets that are far from each other

Let `p` be a probability distribution on a finite set `Ω`, let `W : Ω → 𝒱` be a random point and
let `R` be a relation between `𝒱` and `𝒰`. Every `u : 𝒰` gives the set `{v | R v u}`, and
`P0158.sdist p W R u u'` is the probability that `W` lies in exactly one of the sets of `u` and
`u'`.

* `P0158.exists_hitting`: if finitely many events have a probability of at least `δ`, then for
  every `N` there are `N` points of `Ω` such that at most the part `(1 - δ) ^ N` of the events
  contains none of them.
* `P0158.card_le_of_separated`: suppose that for all finite sets `V` and `T`, if the members of
  `T` give different subsets of `V`, then `|T| ≤ C * |V| ^ 4 + 1`. Then a family `T` whose members
  have pairwise a distance of at least `δ` has at most `(65536 * C + 1) ^ 2 / δ ^ 8` members.
* `P0158.exists_sdist_net`: every finite set `S` contains such a family `T` for which every
  member of `S` has a distance of at most `δ` from a member of `T`.
-/

@[expose] public section

open Finset FiniteEntropy

namespace P0158

variable {Ω 𝒱 𝒰 ι : Type*} [Fintype Ω] {p : Ω → ℝ}

/-- **Greedy choice of points.** -/
theorem exists_hitting (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (I : Finset ι)
    (D : ι → Ω → Prop) [∀ i, DecidablePred (D i)] {δ : ℝ} (hδ1 : δ ≤ 1)
    (hD : ∀ i ∈ I, δ ≤ prob p (D i)) (N : ℕ) :
    ∃ (S : Finset Ω) (I' : Finset ι), S.card ≤ N ∧ I' ⊆ I ∧
      (∀ i ∈ I, i ∉ I' → ∃ ω ∈ S, D i ω) ∧ (I'.card : ℝ) ≤ (1 - δ) ^ N * I.card := by
  classical
  induction N with
  | zero => exact ⟨∅, I, le_rfl, subset_rfl, fun i _ hi => absurd ‹_› hi, by simp⟩
  | succ N ih =>
    obtain ⟨S, I', hS, hI', hhit, hcard⟩ := ih
    -- a point that lies in many of the remaining events
    have hsum : δ * I'.card ≤ ∑ ω, p ω * ((I'.filter fun i => D i ω).card : ℝ) := by
      have e : ∑ ω, p ω * ((I'.filter fun i => D i ω).card : ℝ) = ∑ i ∈ I', prob p (D i) := by
        simp only [prob, card_filter, Nat.cast_sum, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
        split_ifs <;> simp
      rw [e]
      calc δ * I'.card = ∑ i ∈ I', δ := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ I', prob p (D i) := sum_le_sum fun i hi => hD i (hI' hi)
    obtain ⟨ω, hω⟩ : ∃ ω, δ * I'.card ≤ ((I'.filter fun i => D i ω).card : ℝ) := by
      by_contra hcon
      push Not at hcon
      have h0 : ∑ ω, p ω * (δ * I'.card - ((I'.filter fun i => D i ω).card : ℝ)) ≤ 0 := by
        have : ∑ ω, p ω * (δ * I'.card - ((I'.filter fun i => D i ω).card : ℝ)) =
            δ * I'.card - ∑ ω, p ω * ((I'.filter fun i => D i ω).card : ℝ) := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
        linarith
      have hnn : ∀ ω ∈ (univ : Finset Ω),
          0 ≤ p ω * (δ * I'.card - ((I'.filter fun i => D i ω).card : ℝ)) :=
        fun ω _ => mul_nonneg (hp ω) (sub_nonneg.2 (hcon ω).le)
      have hz := (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm h0 (sum_nonneg hnn))
      have hp0 : ∀ ω, p ω = 0 := fun ω => by
        rcases mul_eq_zero.1 (hz ω (mem_univ ω)) with h | h
        · exact h
        · exact absurd h (sub_pos.2 (hcon ω)).ne'
      simp [hp0] at hp1
    have h3 : (0 : ℝ) ≤ 1 - δ := by linarith
    have h2 := card_filter_add_card_filter_not (s := I') fun i => D i ω
    have h2' : ((I'.filter fun i => D i ω).card : ℝ) + ((I'.filter fun i => ¬ D i ω).card : ℝ) =
        I'.card := by exact_mod_cast h2
    refine ⟨insert ω S, I'.filter fun i => ¬ D i ω, (card_insert_le _ _).trans
      (Nat.succ_le_succ hS), (filter_subset _ _).trans hI', fun i hi hi' => ?_, ?_⟩
    · by_cases hiI' : i ∈ I'
      · exact ⟨ω, mem_insert_self _ _, not_not.1 fun h => hi' (mem_filter.2 ⟨hiI', h⟩)⟩
      · obtain ⟨ω', hω', hDω'⟩ := hhit i hi hiI'
        exact ⟨ω', mem_insert_of_mem hω', hDω'⟩
    · calc ((I'.filter fun i => ¬ D i ω).card : ℝ) ≤ (1 - δ) * I'.card := by linarith
        _ ≤ (1 - δ) * ((1 - δ) ^ N * I.card) := mul_le_mul_of_nonneg_left hcard h3
        _ = (1 - δ) ^ (N + 1) * I.card := by ring

open Classical in
/-- The probability that `W` lies in exactly one of the sets that are given by `u` and `u'`. -/
noncomputable def sdist (p : Ω → ℝ) (W : Ω → 𝒱) (R : 𝒱 → 𝒰 → Prop) (u u' : 𝒰) : ℝ :=
  prob p fun ω => ¬ (R (W ω) u ↔ R (W ω) u')

variable {W : Ω → 𝒱} {R : 𝒱 → 𝒰 → Prop}

open Classical in
theorem sdist_nonneg (hp : ∀ ω, 0 ≤ p ω) (u u' : 𝒰) : 0 ≤ sdist p W R u u' :=
  prob_nonneg hp _

open Classical in
theorem sdist_self (u : 𝒰) : sdist p W R u u = 0 := by
  unfold sdist prob
  exact sum_eq_zero fun ω _ => ite_eq_right (not_not.2 Iff.rfl)

open Classical in
theorem sdist_comm (u u' : 𝒰) : sdist p W R u u' = sdist p W R u' u := by
  unfold sdist prob
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : R (W ω) u ↔ R (W ω) u'
  · rw [ite_eq_right (not_not.2 h), ite_eq_right (not_not.2 h.symm)]
  · rw [ite_eq_left h, ite_eq_left fun h' => h h'.symm]

open Classical in
theorem sdist_triangle (hp : ∀ ω, 0 ≤ p ω) (u u' u'' : 𝒰) :
    sdist p W R u u'' ≤ sdist p W R u u' + sdist p W R u' u'' := by
  unfold sdist prob
  rw [← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have := hp ω
  by_cases h1 : R (W ω) u ↔ R (W ω) u'
  · by_cases h2 : R (W ω) u' ↔ R (W ω) u''
    · rw [ite_eq_right (not_not.2 (h1.trans h2)), ite_eq_right (not_not.2 h1),
        ite_eq_right (not_not.2 h2)]
      simp
    · rw [ite_eq_left h2, ite_eq_right (not_not.2 h1)]
      split_ifs <;> simp [this]
  · rw [ite_eq_left h1]
    split_ifs <;> simp [this]

theorem le_sdist (hp : ∀ ω, 0 ≤ p ω) {u u' : 𝒰} {ω : Ω} (h : ¬ (R (W ω) u ↔ R (W ω) u')) :
    p ω ≤ sdist p W R u u' := by
  classical
  unfold sdist prob
  refine le_trans ?_ (single_le_sum (f := fun ω => if ¬ (R (W ω) u ↔ R (W ω) u') then p ω else 0)
    (fun ω _ => by split_ifs <;> simp [hp]) (mem_univ ω))
  simp [h]

theorem prob_eq_sdist (u u' : 𝒰) [inst : DecidablePred fun ω => ¬ (R (W ω) u ↔ R (W ω) u')] :
    prob p (fun ω => ¬ (R (W ω) u ↔ R (W ω) u')) = sdist p W R u u' := by
  unfold sdist prob
  exact sum_congr rfl fun ω _ => by congr

/-- Few points of `Ω` distinguish all members of a family whose members are far from each
other. -/
theorem exists_distinguishing (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (T : Finset 𝒰) {δ : ℝ}
    (hδ1 : δ ≤ 1) (hsep : ∀ u ∈ T, ∀ u' ∈ T, u ≠ u' → δ ≤ sdist p W R u u') (N : ℕ)
    (hN : (1 - δ) ^ N * (T.card : ℝ) ^ 2 < 1) :
    ∃ S : Finset Ω, S.card ≤ N ∧
      ∀ u ∈ T, ∀ u' ∈ T, u ≠ u' → ∃ ω ∈ S, ¬ (R (W ω) u ↔ R (W ω) u') := by
  classical
  obtain ⟨S, I', hS, hI', hhit, hcard⟩ := exists_hitting hp hp1 T.offDiag
    (fun x ω => ¬ (R (W ω) x.1 ↔ R (W ω) x.2)) hδ1 (fun x hx => by
      rw [mem_offDiag] at hx
      rw [prob_eq_sdist]
      exact hsep _ hx.1 _ hx.2.1 hx.2.2) N
  have h0 : (0 : ℝ) ≤ (1 - δ) ^ N := pow_nonneg (by linarith) N
  have hoff : (T.offDiag.card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
    have : T.offDiag.card ≤ T.card * T.card := by
      rw [offDiag_card]
      exact Nat.sub_le _ _
    calc (T.offDiag.card : ℝ) ≤ ((T.card * T.card : ℕ) : ℝ) := by exact_mod_cast this
      _ = (T.card : ℝ) ^ 2 := by push_cast; ring
  have hlt : (I'.card : ℝ) < 1 :=
    (hcard.trans (mul_le_mul_of_nonneg_left hoff h0)).trans_lt hN
  have hI'0 : I' = ∅ := card_eq_zero.1 (Nat.lt_one_iff.1 (by exact_mod_cast hlt))
  refine ⟨S, hS, fun u hu u' hu' hne => ?_⟩
  exact hhit (u, u') (mem_offDiag.2 ⟨hu, hu', hne⟩) (by simp [hI'0])

/-- **Families whose members are far from each other are small.** -/
theorem card_le_of_separated (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {C : ℝ} (hC : 0 ≤ C)
    (hVC : ∀ (V : Finset 𝒱) (T : Finset 𝒰),
      (∀ u ∈ T, ∀ u' ∈ T, (∀ v ∈ V, R v u ↔ R v u') → u = u') →
      (T.card : ℝ) ≤ C * (V.card : ℝ) ^ 4 + 1)
    (T : Finset 𝒰) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ u ∈ T, ∀ u' ∈ T, u ≠ u' → δ ≤ sdist p W R u u') :
    (T.card : ℝ) ≤ (65536 * C + 1) ^ 2 / δ ^ 8 := by
  classical
  rcases Nat.eq_zero_or_pos T.card with hK0 | hKpos
  · rw [hK0, Nat.cast_zero]
    positivity
  have hK1 : (1 : ℝ) ≤ T.card := by exact_mod_cast hKpos
  set K : ℝ := (T.card : ℝ) with hKdef
  -- the eighth root of the number of members
  set y : ℝ := Real.sqrt (Real.sqrt (Real.sqrt K)) with hy
  have hs1 : 1 ≤ Real.sqrt K := Real.one_le_sqrt.2 hK1
  have hs2 : 1 ≤ Real.sqrt (Real.sqrt K) := Real.one_le_sqrt.2 hs1
  have hy1 : 1 ≤ y := Real.one_le_sqrt.2 hs2
  have hy2 : y ^ 2 = Real.sqrt (Real.sqrt K) := Real.sq_sqrt (by linarith)
  have hy4 : y ^ 4 = Real.sqrt K := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2, Real.sq_sqrt (by linarith)]
  have hy8 : (y ^ 4) ^ 2 = K := by rw [hy4, Real.sq_sqrt (by linarith)]
  have hlog : Real.log K ≤ 8 * (y - 1) := by
    have h1 : Real.log y = Real.log K / 8 := by
      rw [hy, Real.log_sqrt (by linarith), Real.log_sqrt (by linarith),
        Real.log_sqrt (by linarith)]
      ring
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
    linarith
  have hlog0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  -- the number of points
  set N : ℕ := ⌊2 * Real.log K / δ⌋₊ + 1 with hNdef
  have hN1 : 2 * Real.log K / δ < N := by
    rw [hNdef]
    push_cast
    exact Nat.lt_floor_add_one _
  have hN2 : (N : ℝ) ≤ 2 * Real.log K / δ + 1 := by
    rw [hNdef]
    push_cast
    have := Nat.floor_le (div_nonneg (by linarith) hδ0.le : 0 ≤ 2 * Real.log K / δ)
    linarith
  have hlt : (1 - δ) ^ N * K ^ 2 < 1 := by
    have h1 : (1 - δ) ^ N ≤ Real.exp (-(δ * N)) := by
      have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - δ) (Real.one_sub_le_exp_neg δ) N
      rwa [← Real.exp_natCast_mul, show (N : ℝ) * -δ = -(δ * N) by ring] at this
    have h2 : K ^ 2 = Real.exp (2 * Real.log K) := by
      rw [show 2 * Real.log K = Real.log K + Real.log K by ring, Real.exp_add,
        Real.exp_log (by linarith)]
      ring
    have h3 : 2 * Real.log K < δ * N := by
      have := (div_lt_iff₀ hδ0).1 hN1
      linarith
    calc (1 - δ) ^ N * K ^ 2 ≤ Real.exp (-(δ * N)) * Real.exp (2 * Real.log K) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (2 * Real.log K - δ * N) := by rw [← Real.exp_add]; ring_nf
      _ < 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_lt_exp.2 (by linarith)
  obtain ⟨S, hS, hdist⟩ := exists_distinguishing hp hp1 T hδ1 hsep N hlt
  have hcard := hVC (S.image W) T fun u hu u' hu' h => by
    by_contra hne
    obtain ⟨ω, hω, hR⟩ := hdist u hu u' hu' hne
    exact hR (h (W ω) (mem_image_of_mem W hω))
  -- the computation
  have hV : ((S.image W).card : ℝ) ≤ N := by exact_mod_cast card_image_le.trans hS
  have hN3 : (N : ℝ) ≤ 16 * y / δ := by
    have h1 : (1 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    have h2 : 2 * Real.log K / δ + 1 ≤ (2 * Real.log K + 1) / δ := by
      rw [add_div]
      linarith
    have h3 : (2 * Real.log K + 1) / δ ≤ 16 * y / δ :=
      div_le_div_of_nonneg_right (by linarith) hδ0.le
    linarith
  have hδ4 : 0 < δ ^ 4 := by positivity
  have hδ41 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have hz1 : 1 ≤ y ^ 4 := one_le_pow₀ hy1
  have hN4 : (N : ℝ) ^ 4 ≤ 65536 * (y ^ 4 / δ ^ 4) := by
    calc (N : ℝ) ^ 4 ≤ (16 * y / δ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg N) hN3 4
      _ = 65536 * (y ^ 4 / δ ^ 4) := by rw [div_pow, mul_pow]; ring
  have hq1 : 1 ≤ y ^ 4 / δ ^ 4 := by
    rw [le_div_iff₀ hδ4]
    linarith
  have h5 : (y ^ 4) ^ 2 ≤ (65536 * C + 1) * (y ^ 4 / δ ^ 4) := by
    rw [hy8]
    calc K ≤ C * ((S.image W).card : ℝ) ^ 4 + 1 := hcard
      _ ≤ C * (N : ℝ) ^ 4 + 1 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg _) hV 4
          nlinarith
      _ ≤ C * (65536 * (y ^ 4 / δ ^ 4)) + y ^ 4 / δ ^ 4 := by nlinarith
      _ = (65536 * C + 1) * (y ^ 4 / δ ^ 4) := by ring
  have h6 : y ^ 4 ≤ (65536 * C + 1) / δ ^ 4 := by
    have hzpos : 0 < y ^ 4 := by linarith
    have : y ^ 4 * y ^ 4 ≤ (65536 * C + 1) / δ ^ 4 * y ^ 4 := by
      calc y ^ 4 * y ^ 4 = (y ^ 4) ^ 2 := by ring
        _ ≤ (65536 * C + 1) * (y ^ 4 / δ ^ 4) := h5
        _ = (65536 * C + 1) / δ ^ 4 * y ^ 4 := by ring
    exact le_of_mul_le_mul_right this hzpos
  calc K = (y ^ 4) ^ 2 := hy8.symm
    _ ≤ ((65536 * C + 1) / δ ^ 4) ^ 2 := pow_le_pow_left₀ (by linarith) h6 2
    _ = (65536 * C + 1) ^ 2 / δ ^ 8 := by rw [div_pow]; ring

/-- **Nets.** A finite set contains a family whose members are far from each other and such
that every member of the set is near to a member of the family. -/
theorem exists_sdist_net (S : Finset 𝒰) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ T ⊆ S, (∀ u ∈ T, ∀ u' ∈ T, u ≠ u' → δ < sdist p W R u u') ∧
      ∀ u ∈ S, ∃ t ∈ T, sdist p W R u t ≤ δ := by
  classical
  let F : Finset (Finset 𝒰) := S.powerset.filter fun T =>
    ∀ u ∈ T, ∀ u' ∈ T, u ≠ u' → δ < sdist p W R u u'
  have hF : F.Nonempty := ⟨∅, mem_filter.2 ⟨empty_mem_powerset S, by simp⟩⟩
  obtain ⟨T, hT, hmax⟩ := exists_max_image F card hF
  rw [mem_filter, mem_powerset] at hT
  refine ⟨T, hT.1, hT.2, fun u hu => ?_⟩
  by_contra hcon
  push Not at hcon
  have huT : u ∉ T := fun h => by
    have := hcon u h
    rw [sdist_self] at this
    linarith
  have hins : insert u T ∈ F := by
    rw [mem_filter, mem_powerset]
    refine ⟨insert_subset hu hT.1, fun a ha b hb hab => ?_⟩
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hcon b hb
    · rw [sdist_comm]
      exact hcon a ha
    · exact hT.2 a ha b hb hab
  have := hmax _ hins
  rw [card_insert_of_notMem huT] at this
  omega

end P0158
