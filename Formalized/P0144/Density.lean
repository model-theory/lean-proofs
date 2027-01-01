module

public import Formalized.P0144.Paths
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Mean values and densities in the binary tree

The mean value `P0144.mean F h w` of a function `F` on the `2 ^ h` nodes that extend `w` by `h` bits
is defined by recursion on `h`. The density `P0144.dens A h w` of a set `A` of nodes is the mean
value of its indicator function. The main facts are

* `P0144.dens_le_card_mul`: a union bound for a set that is divided into classes;
* `P0144.dens_le_of_cover`: a set is small if every element has a node on its path such that the set
  is small above this node;
* `P0144.exists_pair`: the choice of a pair of nodes that avoids small sets of bad pairs;
* `P0144.le_of_errors_le`: if the paths to the elements of a dense set can be predicted with few
  errors, then they do not meet many nodes.
-/

@[expose] public section

namespace P0144

/-! ### Mean values -/

/-- The mean value of `F` on the `2 ^ h` nodes that lie `h` levels above `w`. -/
noncomputable def mean (F : Node → ℝ) : ℕ → Node → ℝ
  | 0, w => F w
  | h + 1, w => (mean F h (false :: w) + mean F h (true :: w)) / 2

theorem mean_mono {F G : Node → ℝ} : ∀ {h : ℕ} {w : Node},
    (∀ u, w <:+ u → u.length = w.length + h → F u ≤ G u) → mean F h w ≤ mean G h w
  | 0, w, H => H w List.suffix_rfl rfl
  | h + 1, w, H => by
    have key : ∀ b, mean F h (b :: w) ≤ mean G h (b :: w) := fun b =>
      mean_mono fun u hu hl => H u ((List.suffix_cons b w).trans hu) (by
        rw [hl, List.length_cons]; omega)
    have h0 := key false
    have h1 := key true
    simp only [mean]
    linarith

theorem mean_const (a : ℝ) : ∀ (h : ℕ) (w : Node), mean (fun _ => a) h w = a
  | 0, _ => rfl
  | h + 1, w => by simp [mean, mean_const a h]

theorem mean_add (F G : Node → ℝ) : ∀ (h : ℕ) (w : Node),
    mean (fun u => F u + G u) h w = mean F h w + mean G h w
  | 0, _ => rfl
  | h + 1, w => by simp only [mean, mean_add F G h]; ring

theorem mean_mul (a : ℝ) (F : Node → ℝ) : ∀ (h : ℕ) (w : Node),
    mean (fun u => a * F u) h w = a * mean F h w
  | 0, _ => rfl
  | h + 1, w => by simp only [mean, mean_mul a F h]; ring

theorem mean_sum {α : Type*} (I : Finset α) (F : α → Node → ℝ) : ∀ (h : ℕ) (w : Node),
    mean (fun u => ∑ i ∈ I, F i u) h w = ∑ i ∈ I, mean (F i) h w
  | 0, _ => rfl
  | h + 1, w => by simp only [mean, mean_sum I F h, ← Finset.sum_add_distrib, Finset.sum_div]

/-- The order of two mean values can be exchanged. -/
theorem mean_comm (F : Node → Node → ℝ) (h' : ℕ) (w' : Node) : ∀ (h : ℕ) (w : Node),
    mean (fun u => mean (F u) h' w') h w = mean (fun v => mean (fun u => F u v) h w) h' w'
  | 0, _ => rfl
  | h + 1, w => by
    have : (fun v => mean (fun u => F u v) (h + 1) w) = fun v =>
        2⁻¹ * (mean (fun u => F u v) h (false :: w) + mean (fun u => F u v) h (true :: w)) :=
      funext fun v => by simp only [mean]; ring
    rw [this, mean_mul, mean_add, ← mean_comm F h' w' h, ← mean_comm F h' w' h]
    simp only [mean]
    ring

/-- The density of the set `A` among the `2 ^ h` nodes that lie `h` levels above `w`. -/
noncomputable def dens (A : Set Node) (h : ℕ) (w : Node) : ℝ :=
  mean (A.indicator fun _ => 1) h w

theorem dens_zero (A : Set Node) (w : Node) : dens A 0 w = A.indicator (fun _ => 1) w := rfl

theorem dens_succ (A : Set Node) (h : ℕ) (w : Node) :
    dens A (h + 1) w = (dens A h (false :: w) + dens A h (true :: w)) / 2 := rfl

theorem dens_mono {A B : Set Node} {h : ℕ} {w : Node}
    (H : ∀ u ∈ A, w <:+ u → u.length = w.length + h → u ∈ B) : dens A h w ≤ dens B h w :=
  mean_mono fun u hu hl => by
    by_cases hA : u ∈ A
    · simp [hA, H u hA hu hl]
    · simp only [Set.indicator_of_notMem hA]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem dens_nonneg (A : Set Node) (h : ℕ) (w : Node) : 0 ≤ dens A h w :=
  (mean_const 0 h w).symm.trans_le
    (mean_mono fun _ _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem dens_le_one (A : Set Node) (h : ℕ) (w : Node) : dens A h w ≤ 1 :=
  (mean_mono fun u _ _ => Set.indicator_le_self' (f := fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) u).trans_eq (mean_const 1 h w)

theorem dens_eq_one {A : Set Node} {h : ℕ} {w : Node}
    (H : ∀ u, w <:+ u → u.length = w.length + h → u ∈ A) : dens A h w = 1 :=
  (dens_le_one A h w).antisymm <| (mean_const 1 h w).symm.trans_le <|
    mean_mono fun u hu hl => by simp [H u hu hl]

/-- A set of positive density is not empty. -/
theorem exists_mem_of_dens_pos {A : Set Node} {h : ℕ} {w : Node} (H : 0 < dens A h w) :
    ∃ u ∈ A, w <:+ u ∧ u.length = w.length + h := by
  by_contra hne
  push Not at hne
  refine H.not_ge ((mean_mono fun u hu hl => ?_).trans_eq (mean_const 0 h w))
  rw [Set.indicator_of_notMem fun hA => hne u hA hu hl]

/-! ### Union bounds -/

/-- The density of a union is at most the sum of the densities. We use this in the following form:
the set `A` is divided into classes by a function `κ` with values in the finite set `I` on `A`, and
the class of every element of `A` has density at most `τ`. -/
theorem dens_le_card_mul {α : Type*} {A B : Set Node} {h : ℕ} {w : Node} (κ : Node → α)
    (I : Finset α) {τ : ℝ} (hτ : 0 ≤ τ) (hAB : ∀ u ∈ A, w <:+ u → u.length = w.length + h → u ∈ B)
    (hI : ∀ u ∈ A, w <:+ u → u.length = w.length + h → κ u ∈ I)
    (hA : ∀ u ∈ A, w <:+ u → u.length = w.length + h → dens {v ∈ B | κ v = κ u} h w ≤ τ) :
    dens A h w ≤ I.card * τ := by
  classical
  let I' := I.filter fun i => dens {v ∈ B | κ v = i} h w ≤ τ
  calc dens A h w
      ≤ mean (fun u => ∑ i ∈ I', {v ∈ B | κ v = i}.indicator (fun _ => (1 : ℝ)) u) h w := by
        refine mean_mono fun u hu hl => ?_
        have hnn : ∀ i ∈ I', 0 ≤ {v ∈ B | κ v = i}.indicator (fun _ => (1 : ℝ)) u := fun i _ =>
          Set.indicator_nonneg (fun _ _ => zero_le_one) _
        by_cases huA : u ∈ A
        · have hi : κ u ∈ I' := Finset.mem_filter.2 ⟨hI u huA hu hl, hA u huA hu hl⟩
          refine le_trans ?_ (Finset.single_le_sum hnn hi)
          have : u ∈ {v ∈ B | κ v = κ u} := ⟨hAB u huA hu hl, rfl⟩
          simp [huA, this]
        · rw [Set.indicator_of_notMem huA]
          exact Finset.sum_nonneg hnn
    _ = ∑ i ∈ I', dens {v ∈ B | κ v = i} h w := mean_sum _ _ _ _
    _ ≤ ∑ i ∈ I', τ := Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2
    _ = I'.card * τ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ I.card * τ := by
        have : I'.card ≤ I.card := Finset.card_filter_le _ _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hτ

/-- The density of a union of two sets is at most the sum of the densities. -/
theorem dens_union_le (A B : Set Node) (h : ℕ) (w : Node) :
    dens (A ∪ B) h w ≤ dens A h w + dens B h w := by
  refine le_trans (mean_mono fun u _ _ => ?_) (mean_add _ _ h w).le
  by_cases hA : u ∈ A <;> by_cases hB : u ∈ B <;> simp [hA, hB]

/-- **Small sets are recognized locally.** Suppose that every `u ∈ A` above `w` has a node `w'` on
the path from `w` to `u` such that `A` has density at most `ε` above `w'`. Then `A` has density at
most `ε` above `w`. -/
theorem dens_le_of_cover {A : Set Node} {ε : ℝ} (hε : 0 ≤ ε) : ∀ {h : ℕ} {w : Node},
    (∀ u ∈ A, w <:+ u → u.length = w.length + h → ∃ h' w', w <:+ w' ∧ w' <:+ u ∧
      w'.length + h' = w.length + h ∧ dens A h' w' ≤ ε) → dens A h w ≤ ε
  | 0, w, H => by
    by_cases hw : w ∈ A
    · obtain ⟨h', w', h1, h2, h3, h4⟩ := H w hw List.suffix_rfl rfl
      have h5 := h1.length_le
      obtain rfl := h1.eq_of_length_le h2.length_le
      obtain rfl : h' = 0 := by omega
      exact h4
    · simpa [dens_zero, hw] using hε
  | h + 1, w, H => by
    by_cases hd : dens A (h + 1) w ≤ ε
    · exact hd
    have key : ∀ b, dens A h (b :: w) ≤ ε := fun b => dens_le_of_cover hε fun u huA hu hl => by
      rw [List.length_cons] at hl
      obtain ⟨h', w', h1, h2, h3, h4⟩ := H u huA ((List.suffix_cons b w).trans hu) (by omega)
      have h5 : w ≠ w' := by
        rintro rfl
        obtain rfl : h' = h + 1 := by omega
        exact hd h4
      have h6 : w.length < w'.length := h1.length_le.lt_of_ne fun h => h5 (h1.eq_of_length h)
      exact ⟨h', w', List.suffix_of_suffix_length_le hu h2 h6, h2, by
        rw [List.length_cons]; omega, h4⟩
    have h0 := key false
    have h1 := key true
    rw [dens_succ]
    linarith

/-- **Choice of a pair.** If the sets `B b z` have a small density in comparison with `L b`, then
there are `u b ∈ L b`, for the two bits `b`, such that `u b ∉ B b (u (!b))`. -/
theorem exists_pair {L : Bool → Set Node} {B : Bool → Node → Set Node} {h : ℕ} {w : Bool → Node}
    {ε : ℝ} (hε : 0 ≤ ε) (hB : ∀ b, ∀ z ∈ L (!b), dens (B b z) h (w b) ≤ ε)
    (hL : ∀ b, 2 * ε < dens (L b) h (w b)) :
    ∃ u : Bool → Node, ∀ b, u b ∈ L b ∧ u b ∉ B b (u (!b)) := by
  classical
  by_contra hne
  push Not at hne
  set χ : Set Node → Node → ℝ := fun A => A.indicator fun _ => 1 with hχ
  have hχ0 : ∀ A u, 0 ≤ χ A u := fun A u => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hχ1 : ∀ {A u}, u ∈ A → χ A u = 1 := fun hu => Set.indicator_of_mem hu _
  have hχn : ∀ {A u}, u ∉ A → χ A u = 0 := fun hu => Set.indicator_of_notMem hu _
  have key : ∀ u v, χ (L false) u * χ (L true) v ≤
      χ (L true) v * χ (B false v) u + χ (L false) u * χ (B true u) v := fun u v => by
    have h0 := mul_nonneg (hχ0 (L true) v) (hχ0 (B false v) u)
    have h1 := mul_nonneg (hχ0 (L false) u) (hχ0 (B true u) v)
    by_cases hu : u ∈ L false
    · by_cases hv : v ∈ L true
      · obtain ⟨b, hb⟩ := hne fun b => bif b then v else u
        rw [hχ1 hu, hχ1 hv] at *
        cases b
        · have h2 : u ∈ B false v := hb hu
          rw [hχ1 h2]
          linarith
        · have h2 : v ∈ B true u := hb hv
          rw [hχ1 h2]
          linarith
      · rw [hχn hv, mul_zero]
        rw [hχn hv] at h0
        linarith
    · rw [hχn hu, zero_mul]
      rw [hχn hu] at h1
      linarith
  have hd : ∀ (A : Set Node) (h : ℕ) (w : Node), mean (χ A) h w = dens A h w := fun _ _ _ => rfl
  have h1 : dens (L false) h (w false) * dens (L true) h (w true) ≤
      ε * dens (L true) h (w true) + ε * dens (L false) h (w false) :=
    calc dens (L false) h (w false) * dens (L true) h (w true)
        = mean (fun u => mean (fun v => χ (L false) u * χ (L true) v) h (w true)) h (w false) := by
          simp only [mean_mul, hd, mul_comm _ (dens (L true) h (w true))]
      _ ≤ mean (fun u => mean (fun v => χ (L true) v * χ (B false v) u +
            χ (L false) u * χ (B true u) v) h (w true)) h (w false) :=
          mean_mono fun u _ _ => mean_mono fun v _ _ => key u v
      _ = mean (fun v => χ (L true) v * dens (B false v) h (w false)) h (w true) +
            mean (fun u => χ (L false) u * dens (B true u) h (w true)) h (w false) := by
          simp only [mean_add, mean_mul, hd]
          rw [mean_comm]
          simp only [mean_mul, hd]
      _ ≤ mean (fun v => ε * χ (L true) v) h (w true) +
            mean (fun u => ε * χ (L false) u) h (w false) := by
          have h2 : ∀ (b : Bool) (v : Node), χ (L (!b)) v * dens (B b v) h (w b) ≤
              ε * χ (L (!b)) v := fun b v => by
            by_cases hv : v ∈ L (!b)
            · rw [hχ1 hv, one_mul, mul_one]
              exact hB b v hv
            · rw [hχn hv, zero_mul, mul_zero]
          exact add_le_add (mean_mono fun v _ _ => h2 false v) (mean_mono fun u _ _ => h2 true u)
      _ = _ := by simp only [mean_mul, hd]
  have h2 := hL false
  have h3 := hL true
  have h4 : 0 < dens (L false) h (w false) := by linarith
  have h5 : 0 < dens (L true) h (w true) := by linarith
  nlinarith [mul_pos (sub_pos.2 h2) h5, mul_pos (sub_pos.2 h3) h4]

/-! ### The weight of a path -/

/-- The weight of a path: a factor `1 + η` for each node in `S` at which the path takes the bit
`g s`, and a factor `1 - η` for each node in `S` at which it does not. -/
noncomputable def weight (η : ℝ) (S : Set Node) (g : Node → Bool) (u : Node) : ℝ :=
  (1 + η) ^ (visits S u - errors S g u) * (1 - η) ^ errors S g u

/-- The weight of a node is the mean value of the weights of its two children. -/
theorem weight_add (η : ℝ) (S : Set Node) (g : Node → Bool) (w : Node) :
    (weight η S g (false :: w) + weight η S g (true :: w)) / 2 = weight η S g w := by
  have h := errors_le_visits S g w
  by_cases hw : w ∈ S
  · have h1 : weight η S g (g w :: w) = weight η S g w * (1 + η) := by
      simp only [weight, visits, errors, hw, ne_eq, not_true_eq_false, and_false, ite_true,
        ite_false, add_zero]
      rw [Nat.sub_add_comm h, pow_succ]
      ring
    have h2 : weight η S g ((!g w) :: w) = weight η S g w * (1 - η) := by
      have h3 : g w ≠ !g w := by simp
      simp only [weight, visits, errors, hw, h3, true_and, ite_true, ne_eq, not_false_eq_true]
      rw [Nat.add_sub_add_right, pow_succ]
      ring
    cases hg : g w <;> rw [hg] at h1 h2 <;> simp only [Bool.not_false, Bool.not_true] at h2 <;>
      rw [h1, h2] <;> ring
  · simp [weight, visits, errors, hw]

/-- The mean value of the weights above `w` is the weight of `w`. -/
theorem mean_weight (η : ℝ) (S : Set Node) (g : Node → Bool) : ∀ (h : ℕ) (w : Node),
    mean (weight η S g) h w = weight η S g w
  | 0, _ => rfl
  | h + 1, w => by simp only [mean, mean_weight η S g h, weight_add]

/-- **A set of paths that can be predicted is small.** Let `S` be a set of nodes above `w`, and let
`A` be a set of density at least `2 ^ (-ℓ)` above `w` such that each path to a node of `A` meets `S`
at least `n` times, and at most `d` times it does not take the bit given by `g`. Then
`n ≤ (2 + 4 η) d + (2 / η) ℓ` for all `η` with `0 < η ≤ 1 / 2`. -/
theorem le_of_errors_le {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) {S A : Set Node} {g : Node → Bool}
    {h : ℕ} {w : Node} {n d l : ℕ} (hS : ∀ s ∈ S, w <:+ s) (hA : (1 / 2) ^ l ≤ dens A h w)
    (hn : ∀ u ∈ A, w <:+ u → u.length = w.length + h → n ≤ visits S u)
    (hd : ∀ u ∈ A, w <:+ u → u.length = w.length + h → errors S g u ≤ d) :
    (n : ℝ) ≤ (2 + 4 * η) * d + 2 / η * l := by
  have h1η : 0 < 1 - η := by linarith
  rcases le_total n d with hnd | hnd
  · have h1 : (n : ℝ) ≤ d := by exact_mod_cast hnd
    have h2 : 0 ≤ 2 / η * l := by positivity
    have h3 : 0 ≤ η * d := by positivity
    have h4 : (0 : ℝ) ≤ d := by positivity
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnd
  -- the weights on `A` are at least `κ`
  set κ : ℝ := (1 + η) ^ m * (1 - η) ^ d with hκ
  have hκ0 : 0 < κ := by positivity
  have h1 : κ * dens A h w ≤ 1 := by
    have hv := visits_eq_zero_of_suffix hS
    have he : errors S g w = 0 := Nat.le_zero.1 (hv ▸ errors_le_visits S g w)
    have hw : weight η S g w = 1 := by simp [weight, hv, he]
    rw [← hw, ← mean_weight η S g h w, dens, ← mean_mul]
    refine mean_mono fun u hu hl => ?_
    by_cases huA : u ∈ A
    · have h2 := hn u huA hu hl
      have h3 := hd u huA hu hl
      simp only [Set.indicator_of_mem huA, mul_one, hκ, weight]
      exact mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega))
        (pow_le_pow_of_le_one h1η.le (by linarith) h3) (by positivity) (by positivity)
    · simp only [Set.indicator_of_notMem huA, mul_zero, weight]
      positivity
  have h2 : κ ≤ 2 ^ l := by
    have h3 : κ * (1 / 2) ^ l ≤ 1 := (mul_le_mul_of_nonneg_left hA hκ0.le).trans h1
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)] at h3
    exact h3
  -- take logarithms
  have h3 : m * Real.log (1 + η) + d * Real.log (1 - η) ≤ l * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_pow, ← Real.log_pow, ← Real.log_mul (by positivity)
      (by positivity)]
    exact Real.log_le_log hκ0 h2
  have h4 : η / (1 + η) ≤ Real.log (1 + η) := by
    refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by linarith))
    field_simp
    ring
  have h5 : -(η / (1 - η)) ≤ Real.log (1 - η) := by
    refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos h1η)
    field_simp
    ring
  have h6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have hm : (0 : ℝ) ≤ m := by positivity
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hl : (0 : ℝ) ≤ l := by positivity
  have h7 : m * (η / (1 + η)) - d * (η / (1 - η)) ≤ l := by
    have h8 := mul_le_mul_of_nonneg_left h4 hm
    have h9 := mul_le_mul_of_nonneg_left h5 hd0
    have h10 := mul_le_mul_of_nonneg_left h6 hl
    linarith
  have h8 : (m : ℝ) ≤ (1 + η) / (1 - η) * d + (1 + η) / η * l := by
    have h9 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ (1 + η) / η by positivity)
    have h10 : (1 + η) / η * (m * (η / (1 + η)) - d * (η / (1 - η))) =
        m - (1 + η) / (1 - η) * d := by
      field_simp
    linarith
  have h9 : (1 + η) / (1 - η) ≤ 1 + 4 * η := by
    rw [div_le_iff₀ h1η]
    nlinarith
  have h10 : (1 + η) / η ≤ 2 / η := by gcongr; linarith
  have h11 := mul_le_mul_of_nonneg_right h9 hd0
  have h12 := mul_le_mul_of_nonneg_right h10 hl
  push_cast
  linarith

end P0144
