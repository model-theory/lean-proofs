module

public import Formalized.P0140.Walk
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Samples from a convex combination of means

Let `ν j` be finitely many means on `X` with weights `c j`, and let `m` be their convex combination.
Let `φ` be a bounded map from `X` to a normed space, and let `F j` be its barycentre with respect to
`ν j`. For a random sample `a` of length `n` from `m`, we compare the sum of the vectors `φ (a i)`
with `n` times the barycentre `∑ j, c j • F j`.

The main result `P0140.Mean.mixture_pow_le` says that the expected norm of the difference is at most
`(n / k) * ∑ j, c j * W j + O(√n)`, where `W j` is the corresponding number for samples of length
`k` from `ν j`. So, if long samples from most of the means `ν j` approximate these means, then long
samples from `m` approximate `m`.

For the proof, a random element of `X` with respect to `m` is chosen in two steps: first the label
`j` with probability `c j`, and then an element of `X` with respect to `ν j`. The sum of the vectors
`φ (a i) - F j`, where `j` is the label of `a i`, is treated for each label separately. The number
of the indices with label `j` is close to `n * c j`, since its variance is at most `n`.
-/

public section

open Set Filter Topology

namespace P0140

namespace Mean

variable {X X' : Type*}

/-- The image of a mean under a map. -/
@[expose] def push (m : Mean X') (g : X' → X) : Mean X where
  toLinearMap := m.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ g
  nonneg' F := by
    rintro ⟨C, hC⟩ hF
    exact m.nonneg' _ ⟨C, fun x => hC _⟩ fun x => hF _
  one' := m.one'

theorem push_apply (m : Mean X') (g : X' → X) (F : X → ℝ) : m.push g F = m fun x => F (g x) := rfl

theorem push_pow (m : Mean X') (g : X' → X) (n : ℕ) (F : (Fin n → X) → ℝ) :
    (m.push g).pow n F = m.pow n fun a => F fun i => g (a i) := by
  induction n with
  | zero =>
    rw [pow_zero_apply, pow_zero_apply]
    exact congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
    rw [pow_succ_apply, pow_succ_apply, ih]
    congr 1
    ext c
    rw [push_apply]
    congr 1
    ext a
    congr 1
    exact (Fin.comp_cons g a c).symm

variable {J : Type*} [Fintype J] {c : J → ℝ} (ν : J → Mean X)

/-- The convex combination of the means `ν j` with weights `c j`, where the label `j` is
remembered. -/
@[expose] def labelled (hc : ∀ j, 0 ≤ c j) (hc1 : ∑ j, c j = 1) : Mean (J × X) where
  toLinearMap :=
    { toFun G := ∑ j, c j * ν j fun x => G (j, x)
      map_add' G G' := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_add, ← map_fun_add]
        rfl
      map_smul' r G := by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change c j * ν j (r • fun x => G (j, x)) = _
        rw [map_smul, smul_eq_mul, mul_left_comm] }
  nonneg' G := by
    rintro ⟨C, hC⟩ hG
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (hc j) ((ν j).nonneg' _ ⟨C, fun x => hC _⟩ fun x => hG _)
  one' := by
    change ∑ j, c j * ν j (fun _ => 1) = 1
    simpa using hc1

theorem labelled_apply (hc : ∀ j, 0 ≤ c j) (hc1 : ∑ j, c j = 1) (G : J × X → ℝ) :
    labelled ν hc hc1 G = ∑ j, c j * ν j fun x => G (j, x) := rfl

/-- The convex combination of the means `ν j` with weights `c j`. -/
@[expose] def mixture (hc : ∀ j, 0 ≤ c j) (hc1 : ∑ j, c j = 1) : Mean X :=
  (labelled ν hc hc1).push Prod.snd

theorem mixture_apply (hc : ∀ j, 0 ≤ c j) (hc1 : ∑ j, c j = 1) (F : X → ℝ) :
    mixture ν hc hc1 F = ∑ j, c j * ν j F := rfl

variable {B : Type*} [SeminormedAddCommGroup B] {ν} {φ : X → B} {F : J → B} {C : ℝ}

/-- The walk whose steps are the vectors `h x` for the elements with label `j`, whereas the elements
with other labels are ignored. If the expected norm after `n` steps of the walk with respect to
`ν j` is at most `α * n + β`, then here `n` is replaced by the expected number `n * c j` of the
elements with label `j`. -/
theorem labelled_pow_le [DecidableEq J] (hc : ∀ j, 0 ≤ c j) (hc1 : ∑ j, c j = 1) (j : J)
    {h : X → B} {α β : ℝ}
    (hα : ∀ n : ℕ, (ν j).pow n (fun a => ‖∑ i, h (a i)‖) ≤ α * n + β) (n : ℕ) :
    (labelled ν hc hc1).pow n (fun a => ‖∑ i, if (a i).1 = j then h (a i).2 else 0‖) ≤
      α * (n * c j) + β := by
  let Q := (labelled ν hc hc1).step fun y : J × X => if y.1 = j then h y.2 else 0
  have hQ : ∀ (g : B → ℝ) (w : B), Q g w = (1 - c j) * g w + c j * (ν j).step h g w := by
    intro g w
    change ∑ j', c j' * ν j' (fun x => g (w + if j' = j then h x else 0)) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_comm]
    congr 1
    · have : ∀ j' ∈ Finset.univ.erase j,
          c j' * ν j' (fun x => g (w + if j' = j then h x else 0)) = c j' * g w := by
        intro j' hj'
        simp only [ite_eq_right (Finset.ne_of_mem_erase hj'), add_zero, map_const]
      rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
      congr 1
      rw [← hc1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      ring
    · simp only [ite_true]
      rfl
  have key : ∀ (n k : ℕ), (Q ^ n) (((ν j).step h ^ k) norm) 0 ≤ α * (k + n * c j) + β := by
    intro n
    induction n with
    | zero =>
      intro k
      have h1 := (ν j).pow_walk h k norm 0
      simp only [zero_add] at h1
      simpa [← h1] using hα k
    | succ n ih =>
      intro k
      have h1 : Q (((ν j).step h ^ k) norm) =
          (1 - c j) • ((ν j).step h ^ k) norm + c j • ((ν j).step h ^ (k + 1)) norm := by
        ext w
        rw [hQ, pow_succ', mul_apply_eq_comp]
        rfl
      rw [pow_succ, mul_apply_eq_comp, h1, _root_.map_add, _root_.map_smul, _root_.map_smul]
      have h2 : c j ≤ 1 := hc1 ▸ Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ j)
      have h3 := mul_le_mul_of_nonneg_left (ih k) (sub_nonneg.2 h2)
      have h4 := mul_le_mul_of_nonneg_left (ih (k + 1)) (hc j)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast at h4 ⊢
      linarith
  have h1 := (labelled ν hc hc1).pow_walk
    (fun y : J × X => if y.1 = j then h y.2 else 0) n norm 0
  simp only [zero_add] at h1
  rw [h1]
  simpa using key n 0

/-- The barycentre is not longer than the bound of the map. -/
theorem norm_barycentre_le {m : Mean X} (hφ : ∀ x, ‖φ x‖ ≤ C) {F : B}
    (hF : ∀ w, ‖w + F‖ ≤ m fun x => ‖w + φ x‖) : ‖F‖ ≤ C := by
  have h1 := hF 0
  simp only [zero_add] at h1
  exact h1.trans (abs_le.1 (m.abs_map_le fun x => by rw [abs_norm]; exact hφ x)).2

/-- Samples from a convex combination of means. The slope of the bound is the average of the
corresponding numbers for the given means. -/
theorem mixture_pow_le [NormedSpace ℝ B] (hc : ∀ j, 0 ≤ c j) (hc1 : ∑ j, c j = 1)
    (hφ : ∀ x, ‖φ x‖ ≤ C) (hC : 0 ≤ C) (hF : ∀ j w, ‖w + F j‖ ≤ ν j fun x => ‖w + φ x‖) {k : ℕ}
    (hk : 0 < k) (n : ℕ) :
    (mixture ν hc hc1).pow n (fun a => ‖∑ i, (φ (a i) - ∑ j, c j • F j)‖) ≤
      (∑ j, c j * (ν j).pow k fun a => ‖∑ i, (φ (a i) - F j)‖) / k * n +
        (Fintype.card J * (k * (2 * C)) + Fintype.card J * C * √n) := by
  classical
  have hFC : ∀ j, ‖F j‖ ≤ C := fun j => norm_barycentre_le hφ (hF j)
  have hstep : ∀ j x, ‖φ x - F j‖ ≤ 2 * C := fun j x =>
    (norm_sub_le _ _).trans (by linarith [hφ x, hFC j])
  have h2C : 0 ≤ 2 * C := by positivity
  -- decomposition of the sum
  let u : J → J × X → ℝ := fun j y => (if y.1 = j then 1 else 0) - c j
  have hdec : ∀ a : Fin n → J × X, ∑ i, (φ (a i).2 - ∑ j, c j • F j) =
      ∑ j, (∑ i, if (a i).1 = j then φ (a i).2 - F j else 0) +
        ∑ j, (∑ i, u j (a i)) • F j := by
    intro a
    have h1 : ∀ i, φ (a i).2 - ∑ j, c j • F j =
        ∑ j, ((if (a i).1 = j then φ (a i).2 - F j else 0) + u j (a i) • F j) := by
      intro i
      simp only [u, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      abel
    simp only [h1]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_smul]
  have hu : ∀ j y, |u j y| ≤ 1 := by
    intro j y
    have h2 : c j ≤ 1 := hc1 ▸ Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ j)
    have h3 := hc j
    simp only [u]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hu0 : ∀ j, labelled ν hc hc1 (u j) = 0 := by
    intro j
    have h1 : ∀ j', ν j' (fun x => u j (j', x)) = (if j' = j then 1 else 0) - c j :=
      fun j' => (ν j').map_const ((if j' = j then 1 else 0) - c j)
    rw [labelled_apply]
    simp only [h1, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, hc1, one_mul, sub_self]
  -- bounds
  have hb1 : ∀ (j : J) (a : Fin n → J × X),
      |‖∑ i, if (a i).1 = j then φ (a i).2 - F j else 0‖| ≤ n * (2 * C) := by
    intro j a
    rw [abs_norm]
    refine norm_sum_le_mul (h := fun y : J × X => if y.1 = j then φ y.2 - F j else 0)
      (fun y => ?_) a
    split_ifs
    · exact hstep j _
    · rwa [norm_zero]
  have hb2 : ∀ (j : J) (a : Fin n → J × X), |C * abs (∑ i, u j (a i))| ≤ C * n := by
    intro j a
    rw [abs_mul, abs_abs, abs_of_nonneg hC]
    refine mul_le_mul_of_nonneg_left ?_ hC
    simpa using norm_sum_le_mul (h := u j) (hu j) a
  rw [mixture, push_pow]
  have h1 : (labelled ν hc hc1).pow n (fun a => ‖∑ i, (φ (a i).2 - ∑ j, c j • F j)‖) ≤
      (labelled ν hc hc1).pow n fun a =>
        ∑ j, (‖∑ i, if (a i).1 = j then φ (a i).2 - F j else 0‖ + C * |∑ i, u j (a i)|) := by
    refine ((labelled ν hc hc1).pow n).mono (C := n * (2 * C))
      (D := ∑ _j : J, (n * (2 * C) + C * n)) (fun a => ?_) (fun a => ?_) fun a => ?_
    · rw [abs_norm]
      refine norm_sum_le_mul (h := fun y : J × X => φ y.2 - ∑ j, c j • F j) (fun y => ?_) a
      refine (norm_sub_le _ _).trans ?_
      have h2 : ‖∑ j, c j • F j‖ ≤ ∑ j, c j * C := by
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hc j)]
        exact mul_le_mul_of_nonneg_left (hFC j) (hc j)
      rw [← Finset.sum_mul, hc1, one_mul] at h2
      linarith [hφ y.2]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact (abs_add_le _ _).trans (add_le_add (hb1 j a) (hb2 j a))
    · rw [hdec, Finset.sum_add_distrib]
      refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hFC j) (abs_nonneg _)
  refine h1.trans ?_
  rw [map_fun_sum]
  have h2 : ∀ j ∈ Finset.univ, ((labelled ν hc hc1).pow n fun a =>
      ‖∑ i, if (a i).1 = j then φ (a i).2 - F j else 0‖ + C * |∑ i, u j (a i)|) ≤
        c j * ((ν j).pow k fun a => ‖∑ i, (φ (a i) - F j)‖) / k * n +
          (k * (2 * C) + C * √n) := by
    intro j _
    rw [map_fun_add, map_const_mul]
    have h3 := labelled_pow_le hc hc1 j (h := fun x => φ x - F j)
      (fun n => (ν j).pow_norm_sum_le (hstep j) h2C hk n) n
    have h4 := mul_le_mul_of_nonneg_left
      ((labelled ν hc hc1).pow_abs_sum_le (hu j) (hu0 j) n) hC
    refine (add_le_add h3 h4).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul,
    ← Finset.sum_div]
  ring

end Mean

end P0140
