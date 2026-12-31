module

public import Formalized.P0091.RandomOrder
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Random orders do not see the choice in independent rows

Consider pairs of tuples `w i true` and `w i false` for `i = 0, 1, 2, …`, and a further tuple `v`,
in a set with a random order. Suppose that the distribution of the order on the union of all tuples
`w i (σ i)` does not depend on the choice `σ`, and that the distribution of the order on `v` and
`w i s` depends only on `s`, but not on `i`. Then it does not depend on `s` either
(`P0091.RandomOrder.p_eq_of_signs`).

The proof is a counting argument. A linear order on `v` and on the tuples `w i (σ i)` for `i < m` is
determined by the order on these tuples and by a *key*: the order on `v` and the positions of the
elements of `v` among the other elements. For a fixed order on the tuples there are only
polynomially many keys, but there are `2 ^ m` choices `σ`. So for most choices `σ` there is no key
for which the event in question holds in many more rows with `σ i = true` than rows with
`σ i = false`. This is made precise by means of exponential moments (`P0091.sum_le_of_le_sup`).

* `P0091.sum_le_of_le_sup`: the inequality for the average over all choices of signs.
* `P0091.Lin.pattern_sumElim_eq`: an order on `v` and on another family is determined by the order
  on the family and by the key.
* `P0091.FinProb.sum_signs_le`: the counting argument.
* `P0091.RandomOrder.p_eq_of_signs`: the statement above.
-/

@[expose] public section

namespace P0091

open Function Set

/-- The sign that belongs to a truth value. -/
def sgn (s : Bool) : ℝ := if s then 1 else -1

/-- **Averages over all choices of signs.** Let `x k` be vectors with entries in `[-1, 1]`, for `k`
in a finite set of keys. For every choice of signs `σ` let `f σ` be at most the largest of the sums
`∑ i, sgn (σ i) * x k i`. Then the average of `f` is at most `log N / t + t * m / 2`, where `N` is
the number of keys, and `t` is an arbitrary positive number. -/
theorem sum_le_of_le_sup {Key : Type*} [Fintype Key] [Nonempty Key] {m : ℕ}
    (x : Key → Fin m → ℝ) (hx : ∀ k i, |x k i| ≤ 1) (f : (Fin m → Bool) → ℝ)
    (hf : ∀ σ, ∃ k, f σ ≤ ∑ i, sgn (σ i) * x k i) {t : ℝ} (ht : 0 < t) :
    ∑ σ, f σ ≤ 2 ^ m * (Real.log (Fintype.card Key) / t + t * m / 2) := by
  have hN : (0 : ℝ) < Fintype.card Key := by exact_mod_cast Fintype.card_pos
  -- the exponential moments
  have h₁ (k : Key) : ∑ σ : Fin m → Bool, Real.exp (t * ∑ i, sgn (σ i) * x k i) ≤
      2 ^ m * Real.exp (t ^ 2 * m / 2) := by
    have h₂ : ∑ σ : Fin m → Bool, Real.exp (t * ∑ i, sgn (σ i) * x k i) =
        ∏ i, ∑ s : Bool, Real.exp (t * (sgn s * x k i)) := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum, Real.exp_sum]
    rw [h₂]
    have h₃ (i : Fin m) : ∑ s : Bool, Real.exp (t * (sgn s * x k i)) ≤
        2 * Real.exp (t ^ 2 / 2) := by
      have h₄ : ∑ s : Bool, Real.exp (t * (sgn s * x k i)) = 2 * Real.cosh (t * x k i) := by
        rw [Fintype.sum_bool, Real.cosh_eq]
        simp only [sgn]
        norm_num
        ring
      rw [h₄]
      refine mul_le_mul_of_nonneg_left ((Real.cosh_le_exp_half_sq _).trans
        (Real.exp_le_exp.2 ?_)) two_pos.le
      have := mul_le_mul_of_nonneg_left ((sq_le_one_iff_abs_le_one _).2 (hx k i)) (sq_nonneg t)
      rw [mul_pow]
      linarith
    refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
      fun i _ => h₃ i).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← Real.exp_natCast_mul]
    ring_nf
  have h₂ : ∑ σ, Real.exp (t * f σ) ≤
      Fintype.card Key * (2 ^ m * Real.exp (t ^ 2 * m / 2)) := by
    calc ∑ σ, Real.exp (t * f σ)
        ≤ ∑ σ : Fin m → Bool, ∑ k, Real.exp (t * ∑ i, sgn (σ i) * x k i) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          obtain ⟨k, hk⟩ := hf σ
          exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hk ht.le)).trans
            (Finset.single_le_sum (f := fun k => Real.exp (t * ∑ i, sgn (σ i) * x k i))
              (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ k))
      _ = ∑ k, ∑ σ : Fin m → Bool, Real.exp (t * ∑ i, sgn (σ i) * x k i) := Finset.sum_comm
      _ ≤ ∑ _k : Key, 2 ^ m * Real.exp (t ^ 2 * m / 2) := Finset.sum_le_sum fun k _ => h₁ k
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the tangent of the exponential function at the point `c`
  set c := Real.log (Fintype.card Key) + t ^ 2 * m / 2 with hc
  have h₃ (y : ℝ) : y ≤ Real.exp y * Real.exp (-c) + (c - 1) := by
    have := Real.add_one_le_exp (y - c)
    rw [← Real.exp_add, ← sub_eq_add_neg]
    linarith
  have h₄ : t * ∑ σ, f σ ≤ 2 ^ m * c := by
    calc t * ∑ σ, f σ ≤ ∑ σ, (Real.exp (t * f σ) * Real.exp (-c) + (c - 1)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun σ _ => h₃ _
      _ = (∑ σ, Real.exp (t * f σ)) * Real.exp (-c) + 2 ^ m * (c - 1) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ]
          simp
      _ ≤ Fintype.card Key * (2 ^ m * Real.exp (t ^ 2 * m / 2)) * Real.exp (-c) +
            2 ^ m * (c - 1) := by
          gcongr
      _ = 2 ^ m * c := by
          rw [hc, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hN,
            Real.exp_neg]
          field_simp
          ring
  rw [show Real.log (Fintype.card Key) / t + t * m / 2 = c / t by rw [hc]; field_simp,
    ← mul_div_assoc, le_div_iff₀ ht, mul_comm]
  exact h₄

/-- **An order on two families is determined by the order on one of them and by the key.** The
families `b` and `b'` have the same pattern `q` for the orders `r` and `r'`. The orders agree on the
family `v`, and every member of `v` has the same number of members of `b` and of `b'` below it and
above it. Then the orders also agree on the union of `v` and `b`, and of `v` and `b'`. -/
theorem Lin.pattern_sumElim_eq {M γ J : Type*} [Finite J] {r r' : Lin M} {b b' : J → M} {v : γ → M}
    (hb : Lin.pattern b r = Lin.pattern b' r') (hv : Lin.pattern v r = Lin.pattern v r')
    (hlo : ∀ y, {j | r.lt (b j) (v y)}.ncard = {j | r'.lt (b' j) (v y)}.ncard)
    (hup : ∀ y, {j | r.lt (v y) (b j)}.ncard = {j | r'.lt (v y) (b' j)}.ncard) :
    Lin.pattern (Sum.elim v b) r = Lin.pattern (Sum.elim v b') r' := by
  -- two initial segments with the same number of elements are equal
  have key {q : J → J → Prop} (hq : ∀ j j', q j j' → ¬ q j' j) {D D' : Set J}
      (hD : ∀ j ∈ D, ∀ j' ∉ D, q j j') (hD' : ∀ j ∈ D', ∀ j' ∉ D', q j j')
      (h : D.ncard = D'.ncard) : D = D' := by
    by_contra hne
    obtain ⟨j, hj, hj'⟩ := not_subset.1 fun h' =>
      hne (eq_of_subset_of_ncard_le h' h.ge (toFinite _))
    obtain ⟨i, hi, hi'⟩ := not_subset.1 fun h' =>
      hne (eq_of_subset_of_ncard_le h' h.le (toFinite _)).symm
    exact hq j i (hD j hj i hi') (hD' i hi j hj')
  have hb' (i j : J) : r.lt (b i) (b j) ↔ r'.lt (b' i) (b' j) := iff_of_eq (congrFun₂ hb i j)
  -- an element that is not below `y` is above all elements that are below `y`
  have hbelow (r : Lin M) {x x' y : M} (h : r.lt x y) (h' : ¬ r.lt x' y) : r.lt x x' := by
    by_cases e : x' = y
    · rwa [e]
    · exact r.trans _ _ _ h ((r.total x' y e).resolve_left h')
  have habove (r : Lin M) {x x' y : M} (h : r.lt y x) (h' : ¬ r.lt y x') : r.lt x' x := by
    by_cases e : y = x'
    · rwa [← e]
    · exact r.trans _ _ _ ((r.total y x' e).resolve_left h') h
  have hlo' (y : γ) : {j | r.lt (b j) (v y)} = {j | r'.lt (b' j) (v y)} :=
    key (q := Lin.pattern b r) (fun _ _ h => r.asymm h) (fun _ h _ h' => hbelow r h h')
      (fun _ h _ h' => (hb' _ _).2 (hbelow r' h h')) (hlo y)
  have hup' (y : γ) : {j | r.lt (v y) (b j)} = {j | r'.lt (v y) (b' j)} :=
    key (q := fun i j => Lin.pattern b r j i) (fun _ _ h => r.asymm h)
      (fun _ h _ h' => habove r h h') (fun _ h _ h' => (hb' _ _).2 (habove r' h h')) (hup y)
  funext x y
  rcases x with x | x <;> rcases y with y | y
  exacts [congrFun₂ hv x y, propext (Set.ext_iff.1 (hup' x) y),
    propext (Set.ext_iff.1 (hlo' y) x), congrFun₂ hb x y]

/-- **The counting argument.** For every choice of signs `σ` let events `A σ i` be given, where
`i < m`. Suppose that whether a point `r` belongs to `A σ i` depends only on `i`, on the value
`P σ r` in a finite set, and on the value `key σ r` in another finite set with `N` elements. Suppose
also that the distribution of `P σ` does not depend on `σ`. Then the average over all `σ` of the sum
of the probabilities `μ (A σ i)` with the signs `σ i` is at most `log N / t + t * m / 2`. -/
theorem FinProb.sum_signs_le {Ω C Key : Type*} [Fintype C] [Fintype Key] [Nonempty Key] {m : ℕ}
    (μ : FinProb Ω) (P : (Fin m → Bool) → Ω → C)
    (hP : ∀ σ τ c, μ (P σ ⁻¹' {c}) = μ (P τ ⁻¹' {c})) (key : (Fin m → Bool) → Ω → Key)
    (A : (Fin m → Bool) → Fin m → Set Ω)
    (hA : ∀ σ τ i r r', P σ r = P τ r' → key σ r = key τ r' → (r ∈ A σ i ↔ r' ∈ A τ i))
    {t : ℝ} (ht : 0 < t) : ∑ σ, ∑ i, sgn (σ i) * μ (A σ i) ≤
      2 ^ m * (Real.log (Fintype.card Key) / t + t * m / 2) := by
  classical
  -- the events as functions of the two values
  let x (c : C) (k : Key) (i : Fin m) : ℝ :=
    if ∃ σ r, P σ r = c ∧ key σ r = k ∧ r ∈ A σ i then 1 else 0
  have hx (c : C) (k : Key) (i : Fin m) : |x c k i| ≤ 1 := by
    simp only [x]
    split_ifs <;> simp
  choose best hbest using fun (c : C) (σ : Fin m → Bool) =>
    Finite.exists_max fun k => ∑ i, sgn (σ i) * x c k i
  let F (c : C) (σ : Fin m → Bool) : ℝ := ∑ i, sgn (σ i) * x c (best c σ) i
  have h₁ (σ : Fin m → Bool) : ∑ i, sgn (σ i) * μ (A σ i) ≤ ∑ c, μ (P σ ⁻¹' {c}) * F c σ := by
    have h₂ (i : Fin m) :
        μ (A σ i) = ∑ c, ∑ k, μ (P σ ⁻¹' {c} ∩ key σ ⁻¹' {k}) * x c k i := by
      rw [← μ.sum_inter_fiber (fun r => (P σ r, key σ r)) (A σ i), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases h : ∃ τ r, P τ r = c ∧ key τ r = k ∧ r ∈ A τ i
      · obtain ⟨τ, r', h₃, h₄, h₅⟩ := id h
        rw [show x c k i = 1 from ite_eq_left h, mul_one]
        refine congrArg _ (Set.ext fun r => ⟨fun hr => ?_, fun hr => ⟨?_, ?_⟩⟩)
        · exact ⟨congrArg Prod.fst hr.2, congrArg Prod.snd hr.2⟩
        · exact (hA σ τ i r r' (hr.1.trans h₃.symm) (hr.2.trans h₄.symm)).2 h₅
        · exact Prod.ext hr.1 hr.2
      · rw [show x c k i = 0 from ite_eq_right h, mul_zero, ← μ.empty]
        refine congrArg _ (Set.eq_empty_of_forall_notMem fun r hr => h ⟨σ, r, ?_, ?_, hr.1⟩)
        exacts [congrArg Prod.fst hr.2, congrArg Prod.snd hr.2]
    calc ∑ i, sgn (σ i) * μ (A σ i)
        = ∑ c, ∑ k, μ (P σ ⁻¹' {c} ∩ key σ ⁻¹' {k}) * ∑ i, sgn (σ i) * x c k i := by
          simp_rw [h₂, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ c, ∑ k, μ (P σ ⁻¹' {c} ∩ key σ ⁻¹' {k}) * F c σ :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hbest c σ k) (μ.nonneg _)
      _ = ∑ c, μ (P σ ⁻¹' {c}) * F c σ := by simp_rw [← Finset.sum_mul, μ.sum_inter_fiber]
  let σ₀ : Fin m → Bool := fun _ => true
  calc ∑ σ, ∑ i, sgn (σ i) * μ (A σ i)
      ≤ ∑ σ, ∑ c, μ (P σ₀ ⁻¹' {c}) * F c σ := Finset.sum_le_sum fun σ _ =>
        (h₁ σ).trans_eq (Finset.sum_congr rfl fun c _ => by rw [hP σ σ₀])
    _ = ∑ c, μ (P σ₀ ⁻¹' {c}) * ∑ σ, F c σ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ c, μ (P σ₀ ⁻¹' {c}) * (2 ^ m * (Real.log (Fintype.card Key) / t + t * m / 2)) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
          (sum_le_of_le_sup (x c) (hx c) (F c) (fun σ => ⟨best c σ, le_rfl⟩) ht) (μ.nonneg _)
    _ = _ := by rw [← Finset.sum_mul, μ.sum_fiber, one_mul]

/-- The logarithm of a polynomial grows more slowly than a linear function. -/
theorem exists_log_lt (C s h : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ m : ℕ, 0 < m ∧ Real.log (C * (m * s + 1) ^ h) < c * m := by
  have h₁ : Filter.Tendsto (fun m : ℕ => C * (s + 1) ^ h * ((m : ℝ) ^ h * Real.exp (-c) ^ m))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one h (r := Real.exp (-c)) (by
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_zero, Real.exp_lt_exp]
      linarith)).const_mul ((C : ℝ) * (s + 1) ^ h)
  obtain ⟨m, h₂, hm⟩ := ((h₁.eventually_lt_const one_pos).and
    (Filter.eventually_gt_atTop 0)).exists
  refine ⟨m, hm, ?_⟩
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · simpa using mul_pos hc (show (0 : ℝ) < m by linarith)
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have h₃ : (C : ℝ) * (m * s + 1) ^ h ≤ C * (s + 1) ^ h * m ^ h := by
    rw [mul_assoc, ← mul_pow]
    gcongr
    nlinarith
  have h₄ : C * (s + 1) ^ h * ((m : ℝ) ^ h * Real.exp (-c) ^ m) * Real.exp (c * m) =
      C * (s + 1) ^ h * m ^ h := by
    have h₅ : Real.exp (-c) ^ m * Real.exp (c * m) = 1 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, mul_neg, mul_comm c, neg_add_cancel,
        Real.exp_zero]
    rw [mul_assoc, mul_assoc ((m : ℝ) ^ h), h₅, mul_one]
  have := mul_lt_mul_of_pos_right h₂ (Real.exp_pos (c * m))
  rw [h₄, one_mul] at this
  exact h₃.trans_lt this

/-- One half of `P0091.RandomOrder.p_eq_of_signs`, for finite families. -/
theorem RandomOrder.p_le_of_signs {M γ δ : Type*} [Finite γ] [Finite δ] (μ : RandomOrder M)
    (v : γ → M) (w : ℕ → Bool → δ → M)
    (h₁ : ∀ (σ τ : ℕ → Bool) {l : ℕ} (e : Fin (l + 2) → ℕ × δ),
      μ.p (fun x => w (e x).1 (σ (e x).1) (e x).2) = μ.p fun x => w (e x).1 (τ (e x).1) (e x).2)
    (h₂ : ∀ (i : ℕ) (s : Bool) {l : ℕ} (e : Fin (l + 2) → γ ⊕ δ),
      μ.p (Sum.elim v (w i s) ∘ e) = μ.p (Sum.elim v (w 0 s) ∘ e))
    {l : ℕ} (e : Fin (l + 2) → γ ⊕ δ) :
    μ.p (Sum.elim v (w 0 true) ∘ e) ≤ μ.p (Sum.elim v (w 0 false) ∘ e) := by
  classical
  have := Fintype.ofFinite γ
  have := Fintype.ofFinite δ
  by_contra! hlt
  set d := μ.p (Sum.elim v (w 0 true) ∘ e) - μ.p (Sum.elim v (w 0 false) ∘ e) with hd
  have hd₀ : 0 < d := sub_pos.2 hlt
  obtain ⟨m, hm, hlog⟩ := exists_log_lt (2 ^ (Fintype.card γ * Fintype.card γ)) (Fintype.card δ)
    (Fintype.card γ + Fintype.card γ) (c := d ^ 2 / 8) (by positivity)
  -- the order on the first `m` rows, and the position of `v`
  let b (σ : Fin m → Bool) : Fin m × δ → M := fun x => w x.1 (σ x.1) x.2
  let key (σ : Fin m → Bool) (r : Lin M) : (γ → Fin (Nat.card (Fin m × δ) + 1)) ×
      (γ → Fin (Nat.card (Fin m × δ) + 1)) × (γ → γ → Prop) :=
    (fun y => ⟨{j | r.lt (b σ j) (v y)}.ncard, Nat.lt_succ_of_le (Set.ncard_le_card _)⟩,
      fun y => ⟨{j | r.lt (v y) (b σ j)}.ncard, Nat.lt_succ_of_le (Set.ncard_le_card _)⟩,
      Lin.pattern v r)
  let A (σ : Fin m → Bool) (i : Fin m) : Set (Lin M) := {r | r.Chain (Sum.elim v (w i (σ i)) ∘ e)}
  have hP (σ τ : Fin m → Bool) (c : Fin m × δ → Fin m × δ → Prop) :
      μ (Lin.pattern (b σ) ⁻¹' {c}) = μ (Lin.pattern (b τ) ⁻¹' {c}) := by
    refine μ.pattern_congr μ (b σ) (b τ) (fun e => ?_) c
    simpa [b, comp_def] using h₁ (fun i => if h : i < m then σ ⟨i, h⟩ else true)
      (fun i => if h : i < m then τ ⟨i, h⟩ else true) fun x => (((e x).1 : ℕ), (e x).2)
  have hA (σ τ : Fin m → Bool) (i : Fin m) (r r' : Lin M)
      (h : Lin.pattern (b σ) r = Lin.pattern (b τ) r') (h' : key σ r = key τ r') :
      r ∈ A σ i ↔ r' ∈ A τ i := by
    have h₃ := Lin.pattern_sumElim_eq h (congrArg (fun x => x.2.2) h')
      (fun y => congrArg Fin.val (congrFun (congrArg Prod.fst h') y))
      fun y => congrArg Fin.val (congrFun (congrArg (fun x => x.2.1) h') y)
    have hι (σ : Fin m → Bool) (z : γ ⊕ δ) :
        Sum.elim v (w i (σ i)) z = Sum.elim v (b σ) (Sum.map id (Prod.mk i) z) := by
      cases z <;> rfl
    refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun _ => ?_
    simp only [comp_apply, hι]
    exact iff_of_eq (congrFun₂ h₃ _ _)
  have hsum := μ.sum_signs_le (fun σ => Lin.pattern (b σ)) hP key A hA (half_pos hd₀)
  -- the average on the left side is `m * d / 2`
  have hleft : ∑ σ : Fin m → Bool, ∑ i, sgn (σ i) * μ (A σ i) = 2 ^ m * (m * d / 2) := by
    let G (s : Bool) : ℝ := sgn s * μ.p (Sum.elim v (w 0 s) ∘ e)
    have h₃ : ∑ σ : Fin m → Bool, ∑ i, G (σ i) = ∑ σ : Fin m → Bool, ∑ i, G (!σ i) :=
      (Equiv.sum_comp (Equiv.piCongrRight fun _ => Bool.involutive_not.toPerm) fun
        σ : Fin m → Bool => ∑ i, G (σ i)).symm
    have h₄ (s : Bool) : G s + G (!s) = d := by
      cases s <;> simp [G, sgn, hd] <;> ring
    have h₅ : ∑ σ : Fin m → Bool, ∑ i, G (σ i) + ∑ σ : Fin m → Bool, ∑ i, G (!σ i) =
        2 ^ m * (m * d) := by
      simp_rw [← Finset.sum_add_distrib, h₄]
      simp
    have h₆ (σ : Fin m → Bool) (i : Fin m) : sgn (σ i) * μ (A σ i) = G (σ i) :=
      congrArg (sgn (σ i) * ·) (h₂ i (σ i) e)
    simp_rw [h₆]
    linarith
  have hcard : (Fintype.card ((γ → Fin (Nat.card (Fin m × δ) + 1)) ×
      (γ → Fin (Nat.card (Fin m × δ) + 1)) × (γ → γ → Prop)) : ℝ) =
      (2 ^ (Fintype.card γ * Fintype.card γ) : ℕ) *
        (m * Fintype.card δ + 1) ^ (Fintype.card γ + Fintype.card γ) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_prop,
      Nat.card_eq_fintype_card]
    push_cast
    ring
  rw [hleft, hcard] at hsum
  have h₃ := le_of_mul_le_mul_left hsum (by positivity : (0 : ℝ) < 2 ^ m)
  -- for large `m` this is a contradiction
  have h₄ := div_lt_div_of_pos_right hlog (half_pos hd₀)
  rw [show d ^ 2 / 8 * m / (d / 2) = m * d / 4 by field_simp; ring] at h₄
  linarith

/-- **Random orders do not see the choice in independent rows.** Let `v` be a family of points, and
let `w i true` and `w i false`, for `i = 0, 1, 2, …`, be families of points, in a set with a random
order `μ`. Suppose that the distribution of the order on all families `w i (σ i)` together does not
depend on `σ`, and that the distribution of the order on `v` and `w i s` does not depend on `i`.
Then it does not depend on `s`. -/
theorem RandomOrder.p_eq_of_signs {M γ δ : Type*} (μ : RandomOrder M) (v : γ → M)
    (w : ℕ → Bool → δ → M)
    (h₁ : ∀ (σ τ : ℕ → Bool) {l : ℕ} (e : Fin (l + 2) → ℕ × δ),
      μ.p (fun x => w (e x).1 (σ (e x).1) (e x).2) = μ.p fun x => w (e x).1 (τ (e x).1) (e x).2)
    (h₂ : ∀ (i : ℕ) (s : Bool) {l : ℕ} (e : Fin (l + 2) → γ ⊕ δ),
      μ.p (Sum.elim v (w i s) ∘ e) = μ.p (Sum.elim v (w 0 s) ∘ e))
    {l : ℕ} (e : Fin (l + 2) → γ ⊕ δ) :
    μ.p (Sum.elim v (w 0 true) ∘ e) = μ.p (Sum.elim v (w 0 false) ∘ e) := by
  -- only finitely many members of the families occur
  let γ' : Set γ := Sum.inl ⁻¹' range e
  let δ' : Set δ := Sum.inr ⁻¹' range e
  have : Finite γ' := ((finite_range e).preimage Sum.inl_injective.injOn).to_subtype
  have : Finite δ' := ((finite_range e).preimage Sum.inr_injective.injOn).to_subtype
  have key (x : Fin (l + 2)) : ∃ z : γ' ⊕ δ', Sum.map (↑) (↑) z = e x := by
    rcases h : e x with y | y
    exacts [⟨.inl ⟨y, x, h⟩, rfl⟩, ⟨.inr ⟨y, x, h⟩, rfl⟩]
  choose e' he' using key
  have hcomp (i : ℕ) (s : Bool) {l' : ℕ} (e₀ : Fin (l' + 2) → γ' ⊕ δ') :
      Sum.elim (fun y : γ' => v y) (fun y : δ' => w i s y) ∘ e₀ =
        Sum.elim v (w i s) ∘ Sum.map (↑) (↑) ∘ e₀ :=
    funext fun x => by
      simp only [comp_apply]
      cases e₀ x <;> rfl
  have he : e = Sum.map (↑) (↑) ∘ e' := (funext he').symm
  rw [he, ← hcomp, ← hcomp]
  refine le_antisymm (μ.p_le_of_signs _ (fun i s (y : δ') => w i s y) (fun σ τ l e₀ => ?_)
    (fun i s l e₀ => ?_) e') (μ.p_le_of_signs _ (fun i s (y : δ') => w i (!s) y)
      (fun σ τ l e₀ => ?_) (fun i s l e₀ => ?_) e')
  · exact h₁ σ τ fun x => ((e₀ x).1, (e₀ x).2)
  · rw [hcomp, hcomp]
    exact h₂ i s _
  · exact h₁ (fun i => !σ i) (fun i => !τ i) fun x => ((e₀ x).1, (e₀ x).2)
  · rw [hcomp i (!s), hcomp 0 (!s)]
    exact h₂ i (!s) _

end P0091
