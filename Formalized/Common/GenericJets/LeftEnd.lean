module

public import Formalized.Common.GenericJets.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Expansions in powers with rational exponents

This file contains what we need about `GenericJets.HasLeftExpansion` for real numbers.

* A *chain* on `[a, b]` is a sequence of functions `F i` such that `F (i + 1)` is the derivative of
  `F i`, divided by a power `(x - a) ^ (ν i - 1)` with a rational number `ν i`. If two chains begin
  with the same function, then the functions of each of them are combinations of those of the other
  one, with powers of `x - a` as coefficients (`comb_of_isChain`). In particular, the derivatives of
  a function with an expansion grow at most like a power of `1 / (x - a)`
  (`HasLeftExpansion.exists_bound`).
* **Rolle's theorem for chains** (`IsChain.exists_zero`). If the functions `F 0, …, F (h - 1)` of a
  chain vanish at `T` different points, then `F i` has a zero for every `i < T * h`.
* **Interpolation by powers.** Let `μ 0 = 0` and `μ (i + 1) = μ i + ν i`. The powers `s ^ μ m` for
  `m < T * h` can interpolate the functions `g 0, …, g (h - 1)` of an expansion at `T` different
  points in exactly one way (`eq_zero_of_interpolation`), and if the points are close to `a`, then
  the coefficients are close to the numbers `g m a` (`IsChain.exists_interpolation_bound`).
-/

@[expose] public section

open Filter Set Topology

namespace GenericJets

/-! ### Chains -/

/-- The functions `F i` are a chain on `[a, b]`: for `a < x ≤ b` the derivative of `F i` at `x` is
`(x - a) ^ (ν i - 1) * F (i + 1) x`. -/
def IsChain (a b : ℝ) (ν : ℕ → ℚ) (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ i, ∀ x ∈ Ioc a b,
    HasDerivWithinAt (F i) ((x - a) ^ ((ν i : ℝ) - 1) * F (i + 1) x) (Icc a b) x

/-- The linear combinations of the functions `(x - a) ^ q * F i x` with rational numbers `q` and
`i ≤ k`. Only the values on `(a, b]` matter. -/
inductive Comb (a b : ℝ) (F : ℕ → ℝ → ℝ) (k : ℕ) : (ℝ → ℝ) → Prop
  | base (q : ℚ) (i : ℕ) (hi : i ≤ k) : Comb a b F k fun x => (x - a) ^ (q : ℝ) * F i x
  | add {G H : ℝ → ℝ} : Comb a b F k G → Comb a b F k H → Comb a b F k fun x => G x + H x
  | smul (r : ℚ) {G : ℝ → ℝ} : Comb a b F k G → Comb a b F k fun x => r * G x
  | congr {G H : ℝ → ℝ} : Comb a b F k G → (∀ x ∈ Ioc a b, G x = H x) → Comb a b F k H

variable {a b : ℝ} {ν ν' : ℕ → ℚ} {F F' : ℕ → ℝ → ℝ} {k : ℕ} {G : ℝ → ℝ}

theorem Comb.mono (hG : Comb a b F k G) {l : ℕ} (hkl : k ≤ l) : Comb a b F l G := by
  induction hG with
  | base q i hi => exact .base q i (hi.trans hkl)
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul r _ h => exact h.smul r
  | congr _ h h' => exact h'.congr h

/-- A combination can be multiplied by a power of `x - a`. -/
theorem Comb.rpow_mul (hG : Comb a b F k G) (q : ℚ) :
    Comb a b F k fun x => (x - a) ^ (q : ℝ) * G x := by
  induction hG with
  | base q' i hi =>
    refine (Comb.base (q + q') i hi).congr fun x hx => ?_
    rw [← mul_assoc, ← Real.rpow_add (sub_pos.2 hx.1)]
    push_cast
    rfl
  | add _ _ h₁ h₂ => exact (h₁.add h₂).congr fun x _ => by ring
  | smul r _ h => exact (h.smul r).congr fun x _ => by ring
  | congr _ h h' => exact h'.congr fun x hx => by rw [h x hx]

/-- The derivative of a combination of the functions of a chain is such a combination. -/
theorem Comb.exists_deriv (hF : IsChain a b ν F) (hG : Comb a b F k G) :
    ∃ G', Comb a b F (k + 1) G' ∧ ∀ x ∈ Ioc a b, HasDerivWithinAt G (G' x) (Icc a b) x := by
  induction hG with
  | base q i hi =>
    refine ⟨_, ((Comb.base (F := F) (q - 1) i (hi.trans k.le_succ)).smul q).add
      (Comb.base (q + ν i - 1) (i + 1) (Nat.succ_le_succ hi)), fun x hx => ?_⟩
    have h0 : 0 < x - a := sub_pos.2 hx.1
    have h1 : HasDerivAt (fun x => (x - a) ^ (q : ℝ)) (q * (x - a) ^ ((q : ℝ) - 1)) x := by
      simpa using (((hasDerivAt_id x).sub_const a).rpow_const (p := (q : ℝ)) (.inl h0.ne'))
    convert h1.hasDerivWithinAt.mul (hF i x hx) using 1
    rw [← mul_assoc ((x - a) ^ (q : ℝ)), ← Real.rpow_add h0]
    push_cast
    ring_nf
  | add _ _ h₁ h₂ =>
    obtain ⟨G₁, hG₁, h₁⟩ := h₁
    obtain ⟨G₂, hG₂, h₂⟩ := h₂
    exact ⟨_, hG₁.add hG₂, fun x hx => (h₁ x hx).add (h₂ x hx)⟩
  | smul r _ h =>
    obtain ⟨G', hG', h⟩ := h
    exact ⟨_, hG'.smul r, fun x hx => (h x hx).const_mul (r : ℝ)⟩
  | @congr G₁ G₂ _ h h' =>
    obtain ⟨G', hG', h'⟩ := h'
    refine ⟨G', hG', fun x hx => (h' x hx).congr_of_eventuallyEq ?_ (h x hx).symm⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx.1)]
      with y hy hy' using (h y ⟨hy', hy.2⟩).symm

/-- If two chains begin with the same function, then the functions of the second chain are
combinations of those of the first one. -/
theorem comb_of_isChain (hab : a < b) (hF : IsChain a b ν F) (hF' : IsChain a b ν' F')
    (h0 : ∀ x ∈ Ioc a b, F 0 x = F' 0 x) (k : ℕ) : Comb a b F k (F' k) := by
  induction k with
  | zero => exact (Comb.base 0 0 le_rfl).congr fun x hx => by simpa using h0 x hx
  | succ k ih =>
    obtain ⟨G, hG, h⟩ := ih.exists_deriv hF
    refine (hG.rpow_mul (1 - ν' k)).congr fun x hx => ?_
    have h1 := (uniqueDiffOn_Icc hab x (Ioc_subset_Icc_self hx)).eq_deriv _ (h x hx) (hF' k x hx)
    rw [h1, ← mul_assoc, ← Real.rpow_add (sub_pos.2 hx.1)]
    push_cast
    simp

/-- If the functions of a chain are bounded, then their combinations grow at most like a power of
`1 / (x - a)`. -/
theorem Comb.exists_bound (hab : a < b) (hF : ∀ i, ∃ B : ℝ, ∀ x ∈ Ioc a b, |F i x| ≤ B)
    (hG : Comb a b F k G) :
    ∃ C N : ℕ, ∀ x ∈ Ioc a b, |G x| ≤ C * (x - a)⁻¹ ^ N := by
  have hmono {H : ℝ → ℝ} {C : ℝ} {N : ℕ} (M : ℕ)
      (h : ∀ x ∈ Ioc a b, |H x| ≤ C * (x - a)⁻¹ ^ N) :
      ∃ C' : ℕ, ∀ x ∈ Ioc a b, |H x| ≤ C' * (x - a)⁻¹ ^ (N + M) := by
    obtain ⟨C', hC'⟩ := exists_nat_ge (|C| * (b - a) ^ M)
    refine ⟨C', fun x hx => (h x hx).trans ?_⟩
    have h0 : 0 < x - a := sub_pos.2 hx.1
    have h1 : (x - a)⁻¹ ^ N = (x - a) ^ M * (x - a)⁻¹ ^ (N + M) := by
      rw [pow_add, mul_comm ((x - a)⁻¹ ^ N), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0.ne',
        one_pow, one_mul]
    rw [h1, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ hC'
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ h0.le (by linarith [hx.2]) M)
      (by positivity) (abs_nonneg C)
  induction hG with
  | base q i hi =>
    obtain ⟨B, hB⟩ := hF i
    obtain ⟨N, hN⟩ := exists_nat_ge (-(q : ℝ))
    obtain ⟨C, hC⟩ := exists_nat_ge ((b - a) ^ ((q : ℝ) + N) * |B|)
    refine ⟨C, N, fun x hx => ?_⟩
    have h0 : 0 < x - a := sub_pos.2 hx.1
    have h1 : (x - a) ^ (q : ℝ) = (x - a) ^ ((q : ℝ) + N) * (x - a)⁻¹ ^ N := by
      rw [Real.rpow_add h0, Real.rpow_natCast, mul_assoc, ← mul_pow, mul_inv_cancel₀ h0.ne',
        one_pow, mul_one]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h0 _), h1, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ hC
    exact mul_le_mul (Real.rpow_le_rpow h0.le (by linarith [hx.2]) (by linarith))
      ((hB x hx).trans (le_abs_self B)) (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
  | add _ _ h₁ h₂ =>
    obtain ⟨C₁, N₁, h₁⟩ := h₁
    obtain ⟨C₂, N₂, h₂⟩ := h₂
    obtain ⟨C₁', h₁'⟩ := hmono N₂ h₁
    obtain ⟨C₂', h₂'⟩ := hmono N₁ h₂
    refine ⟨C₁' + C₂', N₁ + N₂, fun x hx => (abs_add_le _ _).trans ?_⟩
    have h3 := h₂' x hx
    rw [add_comm N₂ N₁] at h3
    push_cast
    rw [add_mul]
    exact add_le_add (h₁' x hx) h3
  | smul r _ h =>
    obtain ⟨C, N, h⟩ := h
    obtain ⟨C', hC'⟩ := exists_nat_ge (|(r : ℝ)| * C)
    refine ⟨C', N, fun x hx => ?_⟩
    have h0 : 0 < x - a := sub_pos.2 hx.1
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC' (by positivity)
  | congr _ h h' =>
    obtain ⟨C, N, h'⟩ := h'
    exact ⟨C, N, fun x hx => h x hx ▸ h' x hx⟩

/-- A combination vanishes where the functions of the chain vanish. -/
theorem Comb.eq_zero (hG : Comb a b F k G) {x : ℝ} (hx : x ∈ Ioc a b)
    (h : ∀ i ≤ k, F i x = 0) : G x = 0 := by
  induction hG with
  | base q i hi => simp [h i hi]
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | smul r _ h => simp [h]
  | congr _ h' h'' => rw [← h' x hx, h'']

/-- **The growth at the left end point.** The derivatives of a function with an expansion at `a` are
bounded by powers of `1 / (x - a)`. -/
theorem HasLeftExpansion.exists_bound {f : ℕ → ℝ → ℝ} (h : HasLeftExpansion a b f) (hab : a < b)
    (hf : ∀ i, ∀ x ∈ Ioc a b, HasDerivWithinAt (f i) (f (i + 1) x) (Icc a b) x) (i : ℕ) :
    ∃ C N : ℕ, ∀ x ∈ Ioc a b, |f i x| ≤ C * (x - a)⁻¹ ^ N := by
  obtain ⟨ν, g, -, h0, -, hg, hg'⟩ := h
  have hf' : IsChain a b (fun _ => 1) f := fun i x hx => by simpa using hf i x hx
  refine (comb_of_isChain hab hg' hf' (fun x hx => h0 x (Ioc_subset_Icc_self hx)) i).exists_bound
    hab fun k => ?_
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg k)
  exact ⟨B, fun x hx => hB x (Ioc_subset_Icc_self hx)⟩

/-! ### Rolle's theorem -/

/-- Rolle's theorem for a finite set of zeros: between two neighbouring zeros of `F` there is a zero
of the derivative. Here the derivative is the product of `G` and a function without zeros. -/
theorem exists_zeros_deriv {F G w : ℝ → ℝ} (hF : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (w x * G x) x) (hw : ∀ x ∈ Ioo a b, w x ≠ 0) (A : Finset ℝ)
    (hA : ∀ x ∈ A, x ∈ Icc a b ∧ F x = 0) : ∃ B : Finset ℝ,
      (∀ x ∈ B, x ∈ Ioo a b ∧ G x = 0 ∧ x ∉ A ∧ ∃ y ∈ A, x < y) ∧ A.card ≤ B.card + 1 := by
  induction A using Finset.induction_on_max with
  | empty => exact ⟨∅, by simp⟩
  | insert m A hm ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp⟩
    obtain ⟨B, hB, hcard⟩ := ih fun x hx => hA x (Finset.mem_insert_of_mem hx)
    have hm' := A.max'_mem hne
    have h1 := hA _ (Finset.mem_insert_of_mem hm')
    have h2 := hA m (Finset.mem_insert_self _ _)
    obtain ⟨ξ, hξ, h3⟩ := exists_hasDerivAt_eq_zero (f' := fun x => w x * G x) (hm _ hm')
      (hF.mono (Icc_subset_Icc h1.1.1 h2.1.2)) (h1.2.trans h2.2.symm)
      fun x hx => hd x ⟨h1.1.1.trans_lt hx.1, hx.2.trans_le h2.1.2⟩
    have hξ' : ξ ∈ Ioo a b := ⟨h1.1.1.trans_lt hξ.1, hξ.2.trans_le h2.1.2⟩
    have hlt : ∀ x ∈ A, x < ξ := fun x hx => (A.le_max' x hx).trans_lt hξ.1
    refine ⟨insert ξ B, fun x hx => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · refine ⟨hξ', (mul_eq_zero.1 h3).resolve_left (hw x hξ'), fun h => ?_, m,
          Finset.mem_insert_self _ _, hξ.2⟩
        rcases Finset.mem_insert.1 h with rfl | h
        exacts [hξ.2.false, (hlt x h).false]
      · obtain ⟨h4, h5, h6, y, hy, hxy⟩ := hB x hx
        refine ⟨h4, h5, fun h => ?_, y, Finset.mem_insert_of_mem hy, hxy⟩
        rcases Finset.mem_insert.1 h with rfl | h
        exacts [(hxy.trans (hm y hy)).false, h6 h]
    · rw [Finset.card_insert_of_notMem fun h => (hm _ h).false, Finset.card_insert_of_notMem]
      · omega
      · intro h
        obtain ⟨-, -, -, y, hy, hxy⟩ := hB ξ h
        exact (hxy.trans (hlt y hy)).false

/-- **Rolle's theorem for chains.** If the functions `F 0, …, F (h - 1)` of a chain of continuous
functions vanish at `T` different points, then `F i` has a zero for every `i < T * h`. -/
theorem IsChain.exists_zero (hF : IsChain a b ν F) (hc : ∀ i, ContinuousOn (F i) (Icc a b))
    {T h : ℕ} {w : Fin T → ℝ} (hw : Function.Injective w) (hwI : ∀ t, w t ∈ Icc a b)
    (h0 : ∀ t, ∀ i < h, F i (w t) = 0) {i : ℕ} (hi : i < T * h) : ∃ ξ ∈ Icc a b, F i ξ = 0 := by
  classical
  have hW : (Finset.univ.image w).card = T := by
    rw [Finset.card_image_of_injective _ hw, Finset.card_fin]
  have key (i : ℕ) : ∃ A : Finset ℝ, (∀ x ∈ A, x ∈ Icc a b ∧ F i x = 0) ∧
      T * min (i + 1) h ≤ A.card + i ∧ (i < h → Finset.univ.image w ⊆ A) := by
    induction i with
    | zero =>
      rcases Nat.eq_zero_or_pos h with rfl | hh
      · exact ⟨∅, by simp⟩
      · refine ⟨Finset.univ.image w, fun x hx => ?_, ?_, fun _ => Subset.rfl⟩
        · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx
          exact ⟨hwI t, h0 t 0 hh⟩
        · rw [hW, Nat.min_eq_left (by omega)]; omega
    | succ i ih =>
      obtain ⟨A, hA, hcard, hsub⟩ := ih
      obtain ⟨B, hB, hAB⟩ := exists_zeros_deriv (G := F (i + 1)) (hc i) (fun x hx =>
        (hF i x (Ioo_subset_Ioc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
        (fun x hx => (Real.rpow_pos_of_pos (sub_pos.2 hx.1) _).ne') A hA
      have hB' : ∀ x ∈ B, x ∈ Icc a b ∧ F (i + 1) x = 0 := fun x hx =>
        ⟨Ioo_subset_Icc_self (hB x hx).1, (hB x hx).2.1⟩
      by_cases hi : i + 1 < h
      · have hsub' := hsub (by omega)
        refine ⟨B ∪ Finset.univ.image w, fun x hx => ?_, ?_, fun _ => Finset.subset_union_right⟩
        · rcases Finset.mem_union.1 hx with hx | hx
          · exact hB' x hx
          · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx
            exact ⟨hwI t, h0 t _ hi⟩
        · rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x hx hx' =>
            (hB x hx).2.2.1 (hsub' hx')), hW, Nat.min_eq_left (by omega)]
          rw [Nat.min_eq_left (by omega)] at hcard
          nlinarith
      · refine ⟨B, hB', ?_, fun h' => absurd h' hi⟩
        rw [Nat.min_eq_right (by omega)] at hcard ⊢
        omega
  obtain ⟨A, hA, hcard, -⟩ := key i
  obtain ⟨x, hx⟩ : A.Nonempty := by
    rw [← Finset.card_pos]
    have hT : 0 < T := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hi)
    rcases le_total (i + 1) h with h1 | h1
    · rw [Nat.min_eq_left h1] at hcard
      have := Nat.le_mul_of_pos_left (i + 1) hT
      omega
    · rw [Nat.min_eq_right h1] at hcard
      omega
  exact ⟨x, hA x hx⟩

/-! ### Functions of a chain with zeros -/

/-- Let `F` be a continuous function on `[a, c]` with a zero. If its derivative is
`(x - a) ^ (ν - 1) * G x` with `|G x| ≤ M`, then `|F x| ≤ M / ν * (c - a) ^ ν`. -/
theorem abs_le_of_zero {a c ν M : ℝ} (hν : 0 < ν) {F G : ℝ → ℝ} (hF : ContinuousOn F (Icc a c))
    (hd : ∀ x ∈ Ioo a c, HasDerivAt F ((x - a) ^ (ν - 1) * G x) x) (hM : 0 ≤ M)
    (hG : ∀ x ∈ Ioo a c, |G x| ≤ M) {ξ : ℝ} (hξ : ξ ∈ Icc a c) (h0 : F ξ = 0) :
    ∀ x ∈ Icc a c, |F x| ≤ M / ν * (c - a) ^ ν := by
  let H : ℝ → ℝ := fun x => M / ν * (x - a) ^ ν
  have hHc : Continuous H := ((continuous_id.sub continuous_const).rpow_const
    fun _ => .inr hν.le).const_mul _
  have hHd : ∀ x ∈ Ioo a c, HasDerivAt H ((x - a) ^ (ν - 1) * M) x := fun x hx => by
    have h1 : HasDerivAt (fun x => (x - a) ^ ν) (ν * (x - a) ^ (ν - 1)) x := by
      simpa using ((hasDerivAt_id x).sub_const a).rpow_const (p := ν)
        (.inl (sub_pos.2 hx.1).ne')
    have h2 : (x - a) ^ (ν - 1) * M = M / ν * (ν * (x - a) ^ (ν - 1)) := by field_simp
    rw [h2]
    exact h1.const_mul (M / ν)
  have h1 : MonotoneOn (fun x => H x - F x) (Icc a c) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a c) (hHc.continuousOn.sub hF)
      (f' := fun x => (x - a) ^ (ν - 1) * M - (x - a) ^ (ν - 1) * G x) ?_ ?_ <;>
      rw [interior_Icc] <;> intro x hx
    · exact ((hHd x hx).sub (hd x hx)).hasDerivWithinAt
    · rw [← mul_sub]
      exact mul_nonneg (Real.rpow_nonneg (sub_pos.2 hx.1).le _)
        (sub_nonneg.2 (le_of_abs_le (hG x hx)))
  have h2 : MonotoneOn (fun x => H x + F x) (Icc a c) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a c) (hHc.continuousOn.add hF)
      (f' := fun x => (x - a) ^ (ν - 1) * M + (x - a) ^ (ν - 1) * G x) ?_ ?_ <;>
      rw [interior_Icc] <;> intro x hx
    · exact ((hHd x hx).add (hd x hx)).hasDerivWithinAt
    · rw [← mul_add]
      exact mul_nonneg (Real.rpow_nonneg (sub_pos.2 hx.1).le _)
        (by linarith [neg_le_of_abs_le (hG x hx)])
  have h3 : ∀ x ∈ Icc a c, 0 ≤ H x ∧ H x ≤ H c := fun x hx =>
    ⟨mul_nonneg (div_nonneg hM hν.le) (Real.rpow_nonneg (sub_nonneg.2 hx.1) _),
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.2 hx.1) (by linarith [hx.2]) hν.le)
        (div_nonneg hM hν.le)⟩
  intro x hx
  change |F x| ≤ H c
  have h4 := h3 x hx
  have h5 := h3 ξ hξ
  rcases le_total ξ x with h | h
  · have h6 := h1 hξ hx h
    have h7 := h2 hξ hx h
    simp only [h0] at h6 h7
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h6 := h1 hx hξ h
    have h7 := h2 hx hξ h
    simp only [h0] at h6 h7
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem IsChain.hasDerivAt (hF : IsChain a b ν F) (i : ℕ) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (F i) ((x - a) ^ ((ν i : ℝ) - 1) * F (i + 1) x) x :=
  (hF i x (Ioo_subset_Ioc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- If `F 0, …, F (N - 1)` have zeros in `[a, c]` and `|F N| ≤ B`, then the functions `F i` with
`i < N` are small if the interval is short. The constants depend only on `N` and the numbers
`ν i`. -/
theorem exists_bound_of_zeros (hν : ∀ i, 0 < ν i) (N : ℕ) : ∃ (n : ℕ) (K : ℝ), 0 < n ∧ 0 ≤ K ∧
    ∀ (a c B : ℝ) (F : ℕ → ℝ → ℝ), a < c → c - a ≤ 1 → IsChain a c ν F →
      (∀ i, ContinuousOn (F i) (Icc a c)) → (∀ i < N, ∃ ξ ∈ Icc a c, F i ξ = 0) →
      (∀ x ∈ Icc a c, |F N x| ≤ B) →
      ∀ i < N, ∀ x ∈ Icc a c, |F i x| ≤ K * B * (c - a) ^ ((n : ℝ)⁻¹) := by
  have hν' (i : ℕ) : (0 : ℝ) < ν i := by exact_mod_cast hν i
  have hS : ∀ i < N, (ν i : ℝ)⁻¹ ≤ ∑ i ∈ Finset.range N, (ν i : ℝ)⁻¹ := fun i hi =>
    Finset.single_le_sum (f := fun i => (ν i : ℝ)⁻¹) (fun i _ => (inv_pos.2 (hν' i)).le)
      (Finset.mem_range.2 hi)
  set σ := ∑ i ∈ Finset.range N, (ν i : ℝ)⁻¹
  have hσ : 0 ≤ σ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hν' i)).le
  obtain ⟨n, hn⟩ := exists_nat_gt σ
  have hn0 : (0 : ℝ) < n := hσ.trans_lt hn
  have hnν : ∀ i < N, (n : ℝ)⁻¹ ≤ ν i := fun i hi => by
    rw [← inv_inv (ν i : ℝ)]
    exact inv_anti₀ (inv_pos.2 (hν' i)) ((hS i hi).trans hn.le)
  suffices key : ∀ j : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ (a c B : ℝ) (F : ℕ → ℝ → ℝ), a < c → c - a ≤ 1 →
      IsChain a c ν F → (∀ i, ContinuousOn (F i) (Icc a c)) →
      (∀ i < N, ∃ ξ ∈ Icc a c, F i ξ = 0) → (∀ x ∈ Icc a c, |F N x| ≤ B) →
      ∀ i < N, N ≤ i + j → ∀ x ∈ Icc a c, |F i x| ≤ K * B * (c - a) ^ ((n : ℝ)⁻¹) by
    obtain ⟨K, hK, h⟩ := key N
    exact ⟨n, K, by exact_mod_cast hn0, hK, fun a c B F h1 h2 h3 h4 h5 h6 i hi =>
      h a c B F h1 h2 h3 h4 h5 h6 i hi (Nat.le_add_left _ _)⟩
  intro j
  induction j with
  | zero => exact ⟨0, le_rfl, fun a c B F _ _ _ _ _ _ i hi hi' => absurd hi' (by omega)⟩
  | succ j ih =>
    obtain ⟨K, hK, ih⟩ := ih
    refine ⟨K + (K + 1) * σ, by positivity, fun a c B F h1 h2 h3 h4 h5 h6 i hi hij x hx => ?_⟩
    have hB : 0 ≤ B := (abs_nonneg _).trans (h6 x hx)
    have hr0 : 0 < c - a := sub_pos.2 h1
    have hr : 0 ≤ (c - a) ^ ((n : ℝ)⁻¹) := (Real.rpow_pos_of_pos hr0 _).le
    have hr1 : (c - a) ^ ((n : ℝ)⁻¹) ≤ 1 := Real.rpow_le_one hr0.le h2 (by positivity)
    rcases Nat.lt_or_ge (i + j) N with hij' | hij'
    · -- the next function is bounded by `(K + 1) * B`
      have h7 : ∀ x ∈ Icc a c, |F (i + 1) x| ≤ (K + 1) * B := fun x hx => by
        rcases Nat.lt_or_ge (i + 1) N with h8 | h8
        · refine (ih a c B F h1 h2 h3 h4 h5 h6 _ h8 (by omega) x hx).trans ?_
          refine (mul_le_of_le_one_right (by positivity) hr1).trans ?_
          exact mul_le_mul_of_nonneg_right (by linarith) hB
        · rw [show i + 1 = N by omega]
          exact (h6 x hx).trans (le_mul_of_one_le_left hB (by linarith))
      obtain ⟨ξ, hξ, h8⟩ := h5 i hi
      refine (abs_le_of_zero (hν' i) (h4 i) (fun x hx => h3.hasDerivAt i hx) (by positivity)
        (fun x hx => h7 x (Ioo_subset_Icc_self hx)) hξ h8 x hx).trans ?_
      have h9 : (c - a) ^ (ν i : ℝ) ≤ (c - a) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow_of_exponent_ge hr0 h2 (hnν i hi)
      have h10 : (K + 1) * B / ν i ≤ (K + (K + 1) * σ) * B := by
        rw [div_eq_mul_inv]
        nlinarith [mul_le_mul_of_nonneg_left (hS i hi) (by positivity : 0 ≤ (K + 1) * B),
          mul_nonneg hK hB]
      exact mul_le_mul h10 h9 (Real.rpow_nonneg hr0.le _) (by positivity)
    · refine (ih a c B F h1 h2 h3 h4 h5 h6 i hi hij' x hx).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB) hr
      nlinarith [mul_nonneg (by linarith : 0 ≤ K + 1) hσ]

/-! ### Interpolation by powers -/

/-- The exponent `μ i = ν 0 + ⋯ + ν (i - 1)`. -/
def expo (ν : ℕ → ℚ) (i : ℕ) : ℚ := ∑ k ∈ Finset.range i, ν k

/-- The chain that begins with a multiple of the power `s ^ μ m`. Its member with the number `k` is
a multiple of `s ^ (μ m - μ k)` for `k ≤ m`, equal to `1` for `k = m`, and zero for `k > m`. -/
noncomputable def chainPow (ν : ℕ → ℚ) (m k : ℕ) (s : ℝ) : ℝ :=
  if m < k then 0 else
    ((∏ i ∈ Finset.Ico k m, (expo ν m - expo ν i)⁻¹ : ℚ) : ℝ) * s ^ ((expo ν m - expo ν k : ℚ) : ℝ)

theorem expo_succ (ν : ℕ → ℚ) (i : ℕ) : expo ν (i + 1) = expo ν i + ν i :=
  Finset.sum_range_succ _ _

theorem strictMono_expo (hν : ∀ i, 0 < ν i) : StrictMono (expo ν) :=
  strictMono_nat_of_lt_succ fun i => by rw [expo_succ]; linarith [hν i]

theorem chainPow_of_lt {m k : ℕ} (h : m < k) (s : ℝ) : chainPow ν m k s = 0 := ite_eq_left h

theorem chainPow_self (m : ℕ) (s : ℝ) : chainPow ν m m s = 1 := by simp [chainPow]

theorem chainPow_zero (hν : ∀ i, 0 < ν i) (m k : ℕ) :
    chainPow ν m k 0 = if m = k then 1 else 0 := by
  rcases lt_trichotomy m k with h | rfl | h
  · rw [chainPow_of_lt h, ite_eq_right h.ne]
  · simp [chainPow_self]
  · rw [chainPow, ite_eq_right h.not_gt, ite_eq_right h.ne', Real.zero_rpow, mul_zero]
    have := strictMono_expo hν h
    exact_mod_cast (sub_pos.2 this).ne'

theorem continuous_chainPow (hν : ∀ i, 0 < ν i) (m k : ℕ) : Continuous (chainPow ν m k) := by
  unfold chainPow
  split_ifs with h
  · exact continuous_const
  · refine (continuous_id.rpow_const fun _ => .inr ?_).const_mul _
    exact_mod_cast sub_nonneg.2 ((strictMono_expo hν).monotone (not_lt.1 h))

/-- The functions `chainPow ν m 0, chainPow ν m 1, …` are a chain. -/
theorem hasDerivAt_chainPow (hν : ∀ i, 0 < ν i) (m k : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (chainPow ν m k) (s ^ ((ν k : ℝ) - 1) * chainPow ν m (k + 1) s) s := by
  rcases lt_trichotomy m k with h | rfl | h
  · rw [chainPow_of_lt (h.trans k.lt_succ_self), mul_zero, funext (chainPow_of_lt h)]
    exact hasDerivAt_const s 0
  · rw [chainPow_of_lt m.lt_succ_self, mul_zero, funext (chainPow_self m)]
    exact hasDerivAt_const s 1
  · have h1 : (0 : ℚ) < expo ν m - expo ν k := sub_pos.2 (strictMono_expo hν h)
    have h2 := (Real.hasDerivAt_rpow_const (x := s) (p := ((expo ν m - expo ν k : ℚ) : ℝ))
      (.inl hs.ne')).const_mul ((∏ i ∈ Finset.Ico k m, (expo ν m - expo ν i)⁻¹ : ℚ) : ℝ)
    have h3 : chainPow ν m k = fun s => ((∏ i ∈ Finset.Ico k m, (expo ν m - expo ν i)⁻¹ : ℚ) : ℝ) *
        s ^ ((expo ν m - expo ν k : ℚ) : ℝ) := funext fun s => ite_eq_right h.not_gt
    rw [h3]
    convert h2 using 1
    rw [chainPow, ite_eq_right (by omega : ¬ m < k + 1), Finset.prod_eq_prod_Ico_succ_bot h,
      expo_succ]
    have h4 : s ^ (((expo ν m - expo ν k : ℚ) : ℝ) - 1) = s ^ ((ν k : ℝ) - 1) *
        s ^ ((expo ν m - (expo ν k + ν k) : ℚ) : ℝ) := by
      rw [← Real.rpow_add hs]
      push_cast
      ring_nf
    rw [h4]
    have h5 : (((expo ν m - expo ν k : ℚ) : ℝ)) ≠ 0 := by exact_mod_cast h1.ne'
    push_cast at h5 ⊢
    field_simp

/-- A combination of the powers `s ^ μ m` with `m < T * h` and the other members of its chain. -/
noncomputable def powSum (ν : ℕ → ℚ) {N : ℕ} (u : Fin N → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∑ m, u m * chainPow ν m k s

theorem powSum_zero (hν : ∀ i, 0 < ν i) {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    powSum ν u i 0 = u i := by
  simp [powSum, chainPow_zero hν, Fin.val_inj]

theorem powSum_of_le {N : ℕ} (u : Fin N → ℝ) {k : ℕ} (hk : N ≤ k) (s : ℝ) :
    powSum ν u k s = 0 :=
  Finset.sum_eq_zero fun m _ => by rw [chainPow_of_lt (m.2.trans_le hk), mul_zero]

theorem continuous_powSum (hν : ∀ i, 0 < ν i) {N : ℕ} (u : Fin N → ℝ) (k : ℕ) :
    Continuous (powSum ν u k) :=
  continuous_finsetSum _ fun m _ => (continuous_chainPow hν m k).const_mul _

theorem hasDerivAt_powSum (hν : ∀ i, 0 < ν i) {N : ℕ} (u : Fin N → ℝ) (k : ℕ) {s : ℝ}
    (hs : 0 < s) : HasDerivAt (powSum ν u k) (s ^ ((ν k : ℝ) - 1) * powSum ν u (k + 1) s) s := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun (m : Fin N) _ =>
    (hasDerivAt_chainPow hν m k hs).const_mul (u m)
  have h1 : s ^ ((ν k : ℝ) - 1) * powSum ν u (k + 1) s =
      ∑ m, u m * (s ^ ((ν k : ℝ) - 1) * chainPow ν m (k + 1) s) := by
    rw [powSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [h1]
  exact h

theorem isChain_powSum (hν : ∀ i, 0 < ν i) {N : ℕ} (u : Fin N → ℝ) (a c : ℝ) :
    IsChain a c ν fun k x => powSum ν u k (x - a) := fun k x hx => by
  have h1 := (hasDerivAt_powSum hν u k (sub_pos.2 hx.1)).comp_sub_const x a
  exact h1.hasDerivWithinAt

/-- **Interpolation by powers is unique.** If a combination of the powers `s ^ μ m`, `m < T * h`,
and the next `h - 1` functions of its chain vanish at `T` different points, then all coefficients
are zero. -/
theorem eq_zero_of_interpolation (hν : ∀ i, 0 < ν i) {T h : ℕ} {w : Fin T → ℝ}
    (hw : Function.Injective w) (hw0 : ∀ t, 0 ≤ w t) {u : Fin (T * h) → ℝ}
    (h0 : ∀ t, ∀ k < h, powSum ν u k (w t) = 0) : u = 0 := by
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ t, w t ≤ c :=
    ⟨1 + ∑ t, w t, by linarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => hw0 t],
      fun t => by linarith [Finset.single_le_sum (fun t _ => hw0 t) (Finset.mem_univ t)]⟩
  have hF : IsChain 0 c ν (powSum ν u) := by simpa using isChain_powSum hν u 0 c
  have hFc (i : ℕ) : ContinuousOn (powSum ν u i) (Icc 0 c) :=
    (continuous_powSum hν u i).continuousOn
  have key (j : ℕ) : ∀ i, T * h ≤ i + j → ∀ x ∈ Icc 0 c, powSum ν u i x = 0 := by
    induction j with
    | zero => exact fun i hi x _ => powSum_of_le u hi x
    | succ j ih =>
      intro i hi x hx
      rcases Nat.lt_or_ge i (T * h) with h1 | h1
      · obtain ⟨ξ, hξ, h2⟩ := hF.exists_zero hFc hw (fun t => ⟨hw0 t, hc t⟩) h0 h1
        have h3 := abs_le_of_zero (M := 0) (by exact_mod_cast hν i : (0 : ℝ) < ν i) (hFc i)
          (fun x hx => hF.hasDerivAt i hx) le_rfl
          (fun x hx => by rw [ih (i + 1) (by omega) x (Ioo_subset_Icc_self hx), abs_zero])
          hξ h2 x hx
        simpa using h3
      · exact powSum_of_le u h1 x
  funext i
  rw [Pi.zero_apply, ← powSum_zero hν u i]
  exact key (T * h) i (Nat.le_add_left _ _) 0 ⟨le_rfl, hc0.le⟩

/-- **Interpolation by powers near the left end point.** Let the functions `g i` be a chain of
continuous functions on `[a, b]`. Suppose that the combination of powers with the coefficients
`u m`, `m < T * h`, and the next `h - 1` functions of its chain have at `T` different points of
`[a, a + ρ]` the same values as `g 0, …, g (h - 1)`. Then `|g i a - u i| ^ n ≤ C * ρ` with constants
`n` and `C` that do not depend on the points. -/
theorem IsChain.exists_interpolation_bound {g : ℕ → ℝ → ℝ} (hg : IsChain a b ν g)
    (hν : ∀ i, 0 < ν i) (hc : ∀ i, ContinuousOn (g i) (Icc a b)) (T h : ℕ) :
    ∃ n C : ℕ, 0 < n ∧ ∀ ρ, 0 < ρ → ρ ≤ 1 → ρ ≤ b - a → ∀ w : Fin T → ℝ, Function.Injective w →
      (∀ t, w t ∈ Icc a (a + ρ)) → ∀ u : Fin (T * h) → ℝ,
      (∀ t, ∀ k < h, powSum ν u k (w t - a) = g k (w t)) →
      ∀ i : Fin (T * h), |g i a - u i| ^ n ≤ C * ρ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc (T * h))
  obtain ⟨n, K, hn, hK, h1⟩ := exists_bound_of_zeros hν (T * h)
  obtain ⟨C, hC⟩ := exists_nat_ge ((K * B) ^ n)
  refine ⟨n, C, hn, fun ρ hρ hρ1 hρb w hw hwI u hu i => ?_⟩
  have hsub : Icc a (a + ρ) ⊆ Icc a b := Icc_subset_Icc_right (by linarith)
  have hF : IsChain a (a + ρ) ν fun k x => g k x - powSum ν u k (x - a) := fun k x hx => by
    have h2 := (hg k x ⟨hx.1, (hsub (Ioc_subset_Icc_self hx)).2⟩).mono hsub
    have h3 := h2.sub (isChain_powSum hν u a (a + ρ) k x hx)
    rw [← mul_sub] at h3
    exact h3
  have hFc (k : ℕ) : ContinuousOn (fun x => g k x - powSum ν u k (x - a)) (Icc a (a + ρ)) :=
    ((hc k).mono hsub).sub ((continuous_powSum hν u k).comp
      (continuous_id.sub continuous_const)).continuousOn
  have h3 := h1 a (a + ρ) B _ (by linarith) (by linarith) hF hFc
    (fun i hi => hF.exists_zero hFc hw hwI (fun t k hk => by rw [hu t k hk, sub_self]) hi)
    (fun x hx => by
      rw [powSum_of_le u le_rfl, sub_zero]
      exact hB x (hsub hx)) i i.2 a ⟨le_rfl, by linarith⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB a ⟨le_rfl, by linarith⟩)
  simp only [sub_self, powSum_zero hν, add_sub_cancel_left] at h3
  calc |g i a - u i| ^ n ≤ (K * B * ρ ^ ((n : ℝ)⁻¹)) ^ n := pow_le_pow_left₀ (abs_nonneg _) h3 n
    _ = (K * B) ^ n * ρ := by rw [mul_pow, Real.rpow_inv_natCast_pow hρ.le hn.ne']
    _ ≤ C * ρ := mul_le_mul_of_nonneg_right hC hρ.le

end GenericJets
