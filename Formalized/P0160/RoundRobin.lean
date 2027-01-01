module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Sums over indices whose types repeat periodically

The index `k < M` gets the type `k mod s`. We estimate sums of functions that depend only on the
types.

* `P0160.sum_types_le`, `P0160.sum_types_le_abs`: sums over the indices.
* `P0160.le_sum_type_pairs`: sums over the pairs of different indices, for a function of the two
  types that may depend on the order of the indices.
-/

@[expose] public section

namespace P0160

variable {s : ℕ} [NeZero s]

theorem sum_range_types (g : Fin s → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (s * m), g (Fin.ofNat s k) = m * ∑ r, g r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range]
    have h (i : Fin s) : Fin.ofNat s (s * m + i) = i := by
      ext
      simp [Fin.ofNat, Nat.mod_eq_of_lt i.2]
    simp only [h]
    push_cast
    ring

theorem sum_types_le_abs (g : Fin s → ℝ) (M : ℕ) :
    ∑ k : Fin M, g (Fin.ofNat s k) ≤ (M / s : ℕ) * ∑ r, g r + ∑ r, |g r| := by
  rw [Fin.sum_univ_eq_sum_range (fun k => g (Fin.ofNat s k)) M]
  conv_lhs => rw [← Nat.div_add_mod M s, Finset.sum_range_add, sum_range_types]
  have hlt : M % s ≤ s := (Nat.mod_lt M (NeZero.pos s)).le
  have h1 : ∑ i ∈ Finset.range (M % s), g (Fin.ofNat s (s * (M / s) + i)) ≤
      ∑ i ∈ Finset.range s, |g (Fin.ofNat s (s * (M / s) + i))| :=
    (Finset.sum_le_sum fun i _ => le_abs_self _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt) fun _ _ _ => abs_nonneg _)
  have h2 : ∑ i ∈ Finset.range s, |g (Fin.ofNat s (s * (M / s) + i))| = ∑ r, |g r| := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt i.2]
  linarith

theorem sum_types_le {g : Fin s → ℝ} (hg : ∀ r, 0 ≤ g r) (M : ℕ) :
    ∑ k : Fin M, g (Fin.ofNat s k) ≤ ((M / s : ℕ) + 1) * ∑ r, g r := by
  refine (sum_types_le_abs g M).trans (le_of_eq ?_)
  simp only [abs_of_nonneg (hg _)]
  ring

/-- The sum over the pairs of different indices. -/
theorem le_sum_type_pairs {W : Fin s → Fin s → ℝ} (hW : ∀ r r', 0 ≤ W r r') (M : ℕ) :
    (M / s : ℕ) * ((M / s : ℕ) - 1) * ∑ r, ∑ r', W r r' ≤
      ∑ k : Fin M, ∑ k' : Fin M, if k = k' then 0 else if k < k' then
        W (Fin.ofNat s k) (Fin.ofNat s k') else W (Fin.ofNat s k') (Fin.ofNat s k) := by
  set m := M / s with hm
  have hmM : s * m ≤ M := Nat.mul_div_le M s
  have hlt (x : Fin m × Fin s) : s * x.1 + x.2 < M := by
    calc s * (x.1 : ℕ) + x.2 < s * x.1 + s := by omega
      _ = s * (x.1 + 1) := by ring
      _ ≤ s * m := Nat.mul_le_mul_left s x.1.2
      _ ≤ M := hmM
  let ι (x : Fin m × Fin s) : Fin M := ⟨s * x.1 + x.2, hlt x⟩
  have hs : 0 < s := NeZero.pos s
  have hdiv (x : Fin m × Fin s) : (ι x : ℕ) / s = x.1 := by
    change (s * (x.1 : ℕ) + x.2) / s = x.1
    rw [Nat.mul_add_div hs, Nat.div_eq_of_lt x.2.2, add_zero]
  have hmod (x : Fin m × Fin s) : Fin.ofNat s (ι x) = x.2 := by
    ext
    simp [ι, Fin.ofNat, Nat.mod_eq_of_lt x.2.2]
  have hι : Function.Injective ι := fun x y hxy => by
    refine Prod.ext (Fin.ext ?_) ?_
    · rw [← hdiv, ← hdiv, hxy]
    · rw [← hmod x, ← hmod y, hxy]
  have hιlt {x y : Fin m × Fin s} (h : x.1 < y.1) : ι x < ι y := by
    change s * (x.1 : ℕ) + x.2 < s * y.1 + y.2
    calc s * (x.1 : ℕ) + x.2 < s * x.1 + s := by omega
      _ = s * (x.1 + 1) := by ring
      _ ≤ s * y.1 := Nat.mul_le_mul_left s h
      _ ≤ _ := Nat.le_add_right _ _
  let F (k k' : Fin M) : ℝ := if k = k' then 0 else if k < k' then
    W (Fin.ofNat s k) (Fin.ofNat s k') else W (Fin.ofNat s k') (Fin.ofNat s k)
  have hF (k k') : 0 ≤ F k k' := by
    simp only [F]
    split
    · exact le_rfl
    · split
      exacts [hW _ _, hW _ _]
  have h1 : ∑ x : (Fin m × Fin s) × (Fin m × Fin s), F (ι x.1) (ι x.2) ≤
      ∑ y : Fin M × Fin M, F y.1 y.2 := by
    have h2 : Function.Injective (Prod.map ι ι) := hι.prodMap hι
    calc ∑ x : (Fin m × Fin s) × (Fin m × Fin s), F (ι x.1) (ι x.2)
        = ∑ y ∈ Finset.univ.image (Prod.map ι ι), F y.1 y.2 := by
          rw [Finset.sum_image fun x _ y _ h => h2 h]
          rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hF _ _
  change _ ≤ ∑ k, ∑ k', F k k'
  refine le_trans ?_ (h1.trans_eq (Fintype.sum_prod_type' F))
  set I := ∑ r, ∑ r', W r r' with hI
  have h3 (u u' : Fin m) : (if u = u' then 0 else I) ≤
      ∑ r : Fin s, ∑ r' : Fin s, F (ι (u, r)) (ι (u', r')) := by
    split
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hF _ _
    · next h =>
      rcases lt_or_gt_of_ne h with h4 | h4
      · refine le_of_eq (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_)
        have h5 : ι (u, r) < ι (u', r') := hιlt h4
        simp only [F, h5, h5.ne, ite_true, ite_false, hmod]
      · rw [hI, Finset.sum_comm]
        refine le_of_eq (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_)
        have h5 : ι (u', r') < ι (u, r) := hιlt h4
        simp only [F, h5.not_gt, h5.ne', ite_false, hmod]
  calc (m : ℝ) * (m - 1) * I = ∑ u : Fin m, ∑ u' : Fin m, if u = u' then 0 else I := by
        have h4 (u : Fin m) : ∑ u' : Fin m, (if u = u' then 0 else I) = (m - 1) * I := by
          have h5 (u' : Fin m) : (if u = u' then 0 else I) = I - if u = u' then I else 0 := by
            split <;> simp
          simp only [h5, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        simp only [h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ ∑ u : Fin m, ∑ u' : Fin m, ∑ r : Fin s, ∑ r' : Fin s, F (ι (u, r)) (ι (u', r')) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun u' _ => h3 u u'
    _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]

end P0160
