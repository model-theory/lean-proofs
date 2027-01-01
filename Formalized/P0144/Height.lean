module

public import Formalized.P0144.Split
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum

/-!
# The height of a tree without long ladders

Suppose that all mixed ladders in the binary tree of height `H` have length at most `K`. We start
with the position that consists of the whole tree, with `A true = A false = K`, and we split it
again and again, until `A true + A false = K` (`P0144.HasPosition.le_sum`). The positions at the end
have different values `j` of `A true`. By the prediction lemma, each of them has at most
`4 * choose K j` nodes on some path, up to a small error. The sum of these numbers is `4 * 2 ^ K`.
The result is `P0144.height_le`.
-/

@[expose] public section

namespace P0144

variable {c : Node → Node → Bool} {H K : ℕ}

/-- The prediction lemma gives a bound for `n` in every position. -/
theorem HasPosition.le_errorBound (hcomp : IsColouring c H) {A : Bool → ℕ} {l n : ℕ}
    (h : HasPosition c H A l n) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    (n : ℝ) ≤ (2 + 4 * η) * errorBound (A true) (A false) + 2 / η * l := by
  obtain ⟨h, w, S, L, hC⟩ := h
  obtain ⟨g, hg⟩ := exists_predictor hcomp _ A rfl S L (fun u hu => (hC.leaf u hu).2) hC.chain
  exact le_of_errors_le hη hη' hC.row hC.dens (fun u hu _ _ => hC.count u hu)
    fun u hu _ _ => hg u hu

/-- **The recursion.** We split a position until `A true + A false = K`. The end points of the
recursion belong to different numbers `j = A true`, and so we get a sum over these numbers. -/
theorem HasPosition.le_sum (hcomp : IsColouring c H) (hK : MixedLadderBound c H K) {R M t N : ℕ}
    (ht : (H + 2) ^ K < 2 ^ t) (hM : t * K ≤ M)
    (hR : (H + 2) ^ M * (K * (H + 1)) * 2 ^ 6 ≤ 2 ^ R) (hR6 : 6 ≤ R) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 2) : ∀ (i : ℕ) (A : Bool → ℕ) (l n : ℕ), A true + A false = K + i →
      (∀ e, A e ≤ K) → l + i * R ≤ N → HasPosition c H A l n →
      (n : ℝ) + 10 * N ≤ ∑ j ∈ Finset.Ico (K - A false) (A true + 1),
        ((2 + 4 * η) * errorBound j (K - j) + (2 / η + 10) * N) := by
  have hη4 : 4 ≤ 2 / η := by
    rw [le_div_iff₀ hη]
    linarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro A l n hA hAK hl h
    have hl' : (l : ℝ) ≤ N := by exact_mod_cast (Nat.le_add_right _ _).trans hl
    have hA1 := hAK true
    have hA0 := hAK false
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have h1 := h.le_errorBound hcomp hη hη'
      have h2 : K - A false = A true := by omega
      have h3 : K - A true = A false := by omega
      rw [h2, Nat.Ico_succ_singleton, Finset.sum_singleton, h3]
      have h4 := mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2 / η by positivity)
      linarith
    · have hiR : R ≤ i * R := Nat.le_mul_of_pos_left R hi
      rcases h.split hcomp hK hAK (by omega) ht hM hR with h1 | ⟨P, n', hP, hPK, h1, h2⟩
      · have h3 : (n : ℝ) ≤ 2 * l := by exact_mod_cast h1
        have h4 : (0 : ℝ) ≤ (2 + 4 * η) * errorBound (A true) (K - A true) := by positivity
        have h5 := mul_le_mul_of_nonneg_right hη4 hN
        refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
          (2 + 4 * η) * (errorBound j (K - j) : ℝ) + (2 / η + 10) * N) (fun j _ => by positivity)
          (Finset.mem_Ico.2 ⟨show K - A false ≤ A true by omega, Nat.lt_succ_self _⟩))
        linarith
      · have hP1 := hP true
        have hP0 := hP false
        have hstep : ∀ i' < i, l + R + i' * R ≤ N := fun i' hi' => by
          have : (i' + 1) * R ≤ i * R := Nat.mul_le_mul_right R hi'
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        have h3 := ih (P true + A false - K) (by omega) _ _ _ (by simp; omega) (by
          rintro (_ | _) <;> simp <;> omega) (hstep _ (by omega)) (h1 true)
        have h4 := ih (A true + P false - K) (by omega) _ _ _ (by simp; omega) (by
          rintro (_ | _) <;> simp <;> omega) (hstep _ (by omega)) (h1 false)
        simp only [Function.update_self, ne_eq, Bool.true_eq_false, Bool.false_eq_true,
          not_false_eq_true, Function.update_of_ne] at h3 h4
        rw [show K - P false = P true + 1 by omega] at h4
        rw [← Finset.sum_Ico_consecutive _ (show K - A false ≤ P true + 1 by omega)
          (show P true + 1 ≤ A true + 1 by omega)]
        have h5 : (n : ℝ) ≤ n' true + n' false + (10 * l + 57) := by exact_mod_cast h2
        have h6 : (l : ℝ) + R ≤ N := by exact_mod_cast (by omega : l + R ≤ N)
        have h7 : (6 : ℝ) ≤ R := by exact_mod_cast hR6
        linarith

/-- The whole tree is a position. -/
theorem hasPosition_top (hK : MixedLadderBound c H K) : HasPosition c H (fun _ => K) 0 H :=
  ⟨H, [], Set.univ, {u | u.length = H}, by simp, fun _ _ => List.nil_suffix,
    fun _ hu => ⟨List.nil_suffix, hu⟩,
    by rw [dens_eq_one fun u _ hu => by simpa using hu, pow_zero],
    fun u hu => by rw [visits_univ, show u.length = H from hu],
    hK.chainBound fun _ hu => hu⟩

/-- The loss of density in one step of the recursion: the density decreases at most by the factor
`2 ^ (-loss K)`. -/
def loss (K : ℕ) : ℕ := (2 * K + 3) * (((2 * K + 3) * K + 1) * K + 2) + 6

/-- The loss is bounded by a polynomial in `K`. -/
theorem loss_le (K : ℕ) : loss K ≤ 12 * (K + 1) ^ 4 := by
  have h1 : loss K = 4 * K ^ 4 + 12 * K ^ 3 + 11 * K ^ 2 + 7 * K + 12 := by simp only [loss]; ring
  have h2 : 12 * (K + 1) ^ 4 = 12 * K ^ 4 + 48 * K ^ 3 + 72 * K ^ 2 + 48 * K + 12 := by ring
  omega

/-- A first bound for the height. We need it because the number of classes of leaves in the proof of
`P0144.dens_not_good_le` depends on `H`. -/
theorem height_add_two_le (hcomp : IsColouring c H) (hK : MixedLadderBound c H K) :
    H + 2 ≤ 2 ^ (2 * K + 3) := by
  have h1 := (hasPosition_top hK).le_errorBound hcomp (η := 1 / 2) (by norm_num) le_rfl
  have h2 : (H : ℝ) ≤ 4 * errorBound K K := by
    norm_num at h1
    exact h1
  have h3 : H ≤ 4 * errorBound K K := by exact_mod_cast h2
  have h4 : (K + K).choose K ≤ 2 ^ (2 * K) := two_mul K ▸ Nat.choose_le_two_pow (K + K) K
  have h5 : 0 < (K + K).choose K := Nat.choose_pos (Nat.le_add_left K K)
  rw [errorBound] at h3
  rw [pow_add]
  omega

/-- **The height of a tree without long ladders.** If all mixed ladders in the binary tree of
height `H` have length at most `K`, then
`H ≤ (4 + 8 η) 2 ^ K + 12 (2 / η + 10) (K + 1) ^ 6` for all `η` with `0 < η ≤ 1 / 2`. -/
theorem height_le (hcomp : IsColouring c H) (hK : MixedLadderBound c H K) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 2) :
    (H : ℝ) ≤ (4 + 8 * η) * 2 ^ K + 12 * (2 / η + 10) * (K + 1) ^ 6 := by
  set d := 2 * K + 3 with hd
  set t := d * K + 1 with ht
  set M := t * K with hM
  have hH : H + 2 ≤ 2 ^ d := height_add_two_le hcomp hK
  have ht' : (H + 2) ^ K < 2 ^ t :=
    calc (H + 2) ^ K ≤ (2 ^ d) ^ K := Nat.pow_le_pow_left hH K
      _ = 2 ^ (d * K) := (pow_mul 2 d K).symm
      _ < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  have hR : (H + 2) ^ M * (K * (H + 1)) * 2 ^ 6 ≤ 2 ^ loss K :=
    calc (H + 2) ^ M * (K * (H + 1)) * 2 ^ 6 ≤ (2 ^ d) ^ M * (2 ^ d * 2 ^ d) * 2 ^ 6 := by
          have h1 : K ≤ 2 ^ d :=
            Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          gcongr
          omega
      _ = 2 ^ loss K := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
          congr 1
          simp only [loss, hM, ht, hd]
          ring
  have key := (hasPosition_top hK).le_sum hcomp hK (N := K * loss K) ht' hM.ge hR
    (Nat.le_add_left _ _) hη hη' K _ 0 H rfl (fun _ => le_rfl) (by omega)
  rw [Nat.sub_self, ← Finset.range_eq_Ico, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at key
  have h1 : ∑ j ∈ Finset.range (K + 1), (errorBound j (K - j) : ℝ) ≤ 2 * 2 ^ K := by
    have h2 : ∑ j ∈ Finset.range (K + 1), errorBound j (K - j) ≤ 2 * 2 ^ K := by
      rw [← Nat.sum_range_choose, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [errorBound, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
      omega
    exact_mod_cast h2
  have h2 : ((K + 1 : ℕ) : ℝ) * (K * loss K : ℕ) ≤ 12 * (K + 1) ^ 6 := by
    have h3 : (K + 1) * (K * loss K) ≤ 12 * (K + 1) ^ 6 :=
      calc (K + 1) * (K * loss K) ≤ (K + 1) * ((K + 1) * (12 * (K + 1) ^ 4)) := by
            gcongr
            · omega
            · exact loss_le K
        _ = 12 * (K + 1) ^ 6 := by ring
    exact_mod_cast h3
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 + 4 * η by positivity)
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / η + 10 by positivity)
  have h5 : (0 : ℝ) ≤ (K * loss K : ℕ) := Nat.cast_nonneg _
  linarith

end P0144
