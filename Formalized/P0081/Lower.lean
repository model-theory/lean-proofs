module

public import Formalized.P0081.LowerCombinatorics
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# P0081: the lower bound

`P0081.lower_bound`: let `k ≥ 3` and `0 < c < 1 / e`. Then for all sufficiently large `n` there is a
`K_k`-free graph with `n` vertices such that every `K_k`-free EPPA witness for it has at least
`(c n / log log n) ^ n` vertices. That there is such a witness at all is shown together with the
upper bounds.

## The proof

Let `ε > 0` be small. The graph consists of an independent set `A` with `m` elements, of a second
independent set `B`, of a clique of `k - 3` vertices, which are adjacent to all elements of `A` and
`B`, and of isolated vertices. There are only about `2 ε n / log n` vertices outside `A`. For each
of the numbers `t_i = ⌈(1 - ε) ^ i m⌉`, the set `B` contains about `ε ^ 2 t_i / log n` vertices with
a common neighbourhood in `A` that has `t_i` elements.

For every witness there are numbers `v 0, …, v m` such that `v 0 ≥ 1`, such that `v m` is at most
the number of vertices of the witness, and such that `binom t_i d * v (h - d) ≤ L * v h` for
`t_i ≤ h`, where `L` is about `log n / ε ^ 2` (`Lower.exists_recursion`). If `1 ≤ h ≤ m`, then one
of the numbers `t_i` lies between `(1 - ε) h` and `h`. With steps of the length `d = ⌈log log n⌉`
this gives `v m ≥ q ^ m * m! / h₀!`, where `q = (1 - 3 ε) / d` and `h₀ = ⌈log n⌉`
(`Lower.growth`). The rest is Stirling's formula.

## Differences from the paper on P0081

* The clique of `k - 3` vertices is in the graph from the start. In the paper the bound is first
  proved for `k = 3`, and then transferred to larger `k`.
* The numbers `t_i` are rounded up, and not down. So `(1 - ε) h ≤ t_i` holds without an error term.
* The product over all steps is replaced by one induction on `h`.
-/

@[expose] public section

namespace P0081.Lower

open Finset Real Filter
open scoped Nat Topology

/-! ### The recursion -/

/-- The recursion, solved. Let `v 0 ≥ 1`, and suppose that for every `h` with `1 ≤ h ≤ m` there is
a number `t ≥ 1` with `t ≥ (1 - ε) h` such that `binom t d' * v (h - d') ≤ L * v h` for all
`d' ≥ 1`. If `d ≤ ε h₀`, and if `0 ≤ q ≤ 1` and `q ^ d * d! * L ≤ (1 - 2 ε) ^ d`, then
`v h ≥ q ^ h * h! / h₀!` for all `h ≤ m`. -/
theorem growth {v : ℕ → ℕ} {m L d h₀ : ℕ} {ε q : ℝ} (hv : 1 ≤ v 0) (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hdh : (d : ℝ) ≤ ε * h₀) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hq : q ^ d * (d ! * L) ≤ (1 - 2 * ε) ^ d)
    (hstep : ∀ h, 1 ≤ h → h ≤ m → ∃ t : ℕ, 1 ≤ t ∧ (1 - ε) * h ≤ t ∧
      ∀ d', 1 ≤ d' → t.choose d' * v (h - d') ≤ L * v h) :
    ∀ h ≤ m, q ^ h * h ! ≤ v h * h₀ ! := by
  have hpos : ∀ h ≤ m, 1 ≤ v h := by
    intro h
    induction h with
    | zero => exact fun _ => hv
    | succ h ih =>
      intro hm
      obtain ⟨t, ht, -, h'⟩ := hstep (h + 1) (by omega) hm
      have h₁ := h' 1 le_rfl
      rw [Nat.choose_one_right, Nat.add_sub_cancel] at h₁
      have h₂ : 0 < t * v h := Nat.mul_pos ht (ih (by omega))
      exact Nat.pos_of_mul_pos_left (h₂.trans_le h₁)
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro hm
    rcases lt_or_ge h h₀ with hlt | hge
    · have h₁ : (1 : ℝ) ≤ v h := mod_cast hpos h hm
      have h₂ : (h ! : ℝ) ≤ h₀ ! := mod_cast Nat.factorial_le hlt.le
      calc q ^ h * h ! ≤ 1 * h₀ ! := by gcongr; exact pow_le_one₀ hq₀ hq₁
        _ ≤ v h * h₀ ! := by gcongr
    · have hge' : (h₀ : ℝ) ≤ h := mod_cast hge
      have hdh₁ : (d : ℝ) ≤ ε * h := hdh.trans (by gcongr)
      have hh : (0 : ℝ) ≤ h := h.cast_nonneg
      have hdh₂ : d ≤ h := by
        have : (d : ℝ) ≤ h := by nlinarith
        exact_mod_cast this
      obtain ⟨t, ht, hεt, hst⟩ := hstep h (hd.trans hdh₂) hm
      have h₁ : (t.choose d : ℝ) * v (h - d) ≤ L * v h := mod_cast hst d hd
      have h₂ := ih (h - d) (by omega) (by omega)
      have h₃ : ((1 - 2 * ε) * h) ^ d ≤ d ! * t.choose d := by
        have h₄ : (1 - 2 * ε) * h ≤ ((t + 1 - d : ℕ) : ℝ) := by
          have h₅ : ((t + 1 : ℕ) : ℝ) ≤ ((t + 1 - d : ℕ) : ℝ) + d := by
            exact_mod_cast Nat.sub_le_iff_le_add.1 le_rfl
          push_cast at h₅
          linarith
        calc ((1 - 2 * ε) * h) ^ d ≤ ((t + 1 - d : ℕ) : ℝ) ^ d := by
              gcongr
              nlinarith
          _ ≤ (t.descFactorial d : ℝ) := mod_cast Nat.pow_sub_le_descFactorial t d
          _ = d ! * t.choose d := by rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; rfl
      have h₅ : (h ! : ℝ) ≤ h ^ d * (h - d)! := by
        rw [← Nat.factorial_mul_descFactorial hdh₂, mul_comm]
        push_cast
        gcongr
        exact_mod_cast Nat.descFactorial_le_pow h d
      have h₆ : q ^ d * h ^ d * v (h - d) ≤ v h := by
        have hpos : (0 : ℝ) < d ! * L := by positivity
        refine le_of_mul_le_mul_right ?_ hpos
        calc q ^ d * h ^ d * v (h - d) * (d ! * L)
            = q ^ d * (d ! * L) * h ^ d * v (h - d) := by ring
          _ ≤ (1 - 2 * ε) ^ d * h ^ d * v (h - d) := by gcongr
          _ = ((1 - 2 * ε) * h) ^ d * v (h - d) := by rw [mul_pow]
          _ ≤ d ! * t.choose d * v (h - d) := by gcongr
          _ = d ! * (t.choose d * v (h - d)) := by ring
          _ ≤ d ! * (L * v h) := by gcongr
          _ = v h * (d ! * L) := by ring
      calc q ^ h * h ! ≤ q ^ h * (h ^ d * (h - d)!) := by gcongr
        _ = q ^ d * h ^ d * (q ^ (h - d) * (h - d)!) := by rw [← pow_sub_mul_pow q hdh₂]; ring
        _ ≤ q ^ d * h ^ d * (v (h - d) * h₀ !) := by gcongr
        _ = q ^ d * h ^ d * v (h - d) * h₀ ! := by ring
        _ ≤ v h * h₀ ! := by gcongr

/-! ### Factorials -/

/-- An upper bound for factorials, a weak form of Stirling's formula. -/
theorem factorial_le {d : ℕ} (hd : 1 ≤ d) : (d ! : ℝ) ≤ exp 1 * d * (d / exp 1) ^ d := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le d)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at h
  refine h.trans ?_
  have h₁ : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith [d.cast_nonneg (α := ℝ)]
  have h₂ : √((d + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
    rw [sqrt_le_left (by positivity)]
    nlinarith
  rw [sqrt_mul (by positivity)]
  calc exp 1 / √2 * (√2 * √((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) / exp 1) ^ (d + 1))
      = exp 1 * √((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) / exp 1) ^ (d + 1) := by
        field_simp
    _ ≤ _ := by gcongr

/-- A lower bound for factorials. -/
theorem pow_le_factorial (m : ℕ) : (m / exp 1) ^ m ≤ (m ! : ℝ) := by
  have h := pow_div_factorial_le_exp (x := m) m.cast_nonneg m
  rw [div_le_iff₀ (by positivity)] at h
  rw [div_pow, div_le_iff₀ (by positivity), ← exp_natCast_mul, mul_one, mul_comm]
  exact h

/-- The condition on `q` in `growth` holds for `q = (1 - 3 ε) / d`, if `d` is large, and if `L` is
at most `2 * exp d / ε ^ 2`. -/
theorem eventually_pow_mul_le {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ 1 / 4) :
    ∀ᶠ d : ℕ in atTop, ∀ L : ℕ, (L : ℝ) ≤ 2 * exp d / ε ^ 2 →
      ((1 - 3 * ε) / d) ^ d * (d ! * L) ≤ (1 - 2 * ε) ^ d := by
  have h₂ : 0 < 1 - 2 * ε := by linarith
  have h₃ : 0 < 1 - 3 * ε := by linarith
  have hρ : (1 - 3 * ε) / (1 - 2 * ε) < 1 := (div_lt_one h₂).2 (by linarith)
  have hlim := tendsto_self_mul_const_pow_of_lt_one (by positivity) hρ
  have hC : 0 < ε ^ 2 / (2 * exp 1) := by positivity
  filter_upwards [hlim.eventually (gt_mem_nhds hC), eventually_ge_atTop 1] with d hd hd₁ L hL
  have hd₀ : (0 : ℝ) < d := mod_cast hd₁
  have h₄ : d * (1 - 3 * ε) ^ d * (2 * exp 1 / ε ^ 2) ≤ (1 - 2 * ε) ^ d := by
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hd
    calc d * (1 - 3 * ε) ^ d * (2 * exp 1 / ε ^ 2)
        ≤ ε ^ 2 / (2 * exp 1) * (1 - 2 * ε) ^ d * (2 * exp 1 / ε ^ 2) := by gcongr
      _ = (1 - 2 * ε) ^ d := by field_simp
  calc ((1 - 3 * ε) / d) ^ d * (d ! * L)
      ≤ ((1 - 3 * ε) / d) ^ d * ((exp 1 * d * (d / exp 1) ^ d) * (2 * exp d / ε ^ 2)) := by
        gcongr
        exact factorial_le hd₁
    _ = d * (1 - 3 * ε) ^ d * (2 * exp 1 / ε ^ 2) := by
        have h₅ : exp d = exp 1 ^ d := by rw [← exp_natCast_mul, mul_one]
        rw [h₅, div_pow, div_pow]
        field_simp
    _ ≤ (1 - 2 * ε) ^ d := h₄

/-! ### The sizes of the neighbourhoods -/

/-- The sizes `t_i` of the neighbourhoods: the numbers `(1 - ε) ^ i * m`, rounded up. -/
noncomputable def size (ε : ℝ) (m i : ℕ) : ℕ := ⌈(1 - ε) ^ i * m⌉₊

theorem size_zero (ε : ℝ) (m : ℕ) : size ε m 0 = m := by simp [size]

theorem one_le_size {ε : ℝ} (hε : ε < 1) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : 1 ≤ size ε m i := by
  have h₁ : (0 : ℝ) < m := mod_cast hm
  have h₂ : 0 < 1 - ε := by linarith
  exact Nat.ceil_pos.2 (by positivity)

theorem size_le {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1) (m i : ℕ) : size ε m i ≤ m :=
  Nat.ceil_le.2 (mul_le_of_le_one_left m.cast_nonneg
    (pow_le_one₀ (by linarith) (by linarith)))

/-- For every `h` with `1 ≤ h ≤ m` one of the sizes lies between `(1 - ε) h` and `h`. -/
theorem exists_size {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1) {m j h : ℕ} (hj : (1 - ε) ^ j * m ≤ 1)
    (h₁ : 1 ≤ h) (hm : h ≤ m) : ∃ i ≤ j, size ε m i ≤ h ∧ (1 - ε) * h ≤ size ε m i := by
  classical
  have hex : ∃ i, (1 - ε) ^ i * m ≤ h := ⟨j, hj.trans (mod_cast h₁)⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (hj.trans (mod_cast h₁)),
    Nat.ceil_le.2 (Nat.find_spec hex), ?_⟩
  refine le_trans ?_ (Nat.le_ceil _)
  rcases h₀ : Nat.find hex with - | i
  · have h₂ : (h : ℝ) ≤ m := mod_cast hm
    have h₃ : (0 : ℝ) ≤ h := h.cast_nonneg
    rw [pow_zero, one_mul]
    nlinarith
  · have h₂ : (h : ℝ) < (1 - ε) ^ i * m := not_le.1 (Nat.find_min hex (h₀ ▸ Nat.lt_succ_self i))
    rw [pow_succ', mul_assoc]
    have h₃ : 0 ≤ 1 - ε := by linarith
    gcongr

/-- An upper bound for the number of the vertices of the graph that belong to the sizes `t_i` with
`i < r`. -/
theorem sum_size_le {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1) (m r : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    ((∑ i ∈ range r, (size ε m i / L + 1) : ℕ) : ℝ) ≤ 2 * r + m / (ε * L) := by
  have hL' : (1 : ℝ) ≤ L := mod_cast hL
  have hL₀ : (0 : ℝ) < L := by linarith
  have h₀ : 0 < 1 - ε := by linarith
  have h₁ : ∀ i, ((size ε m i / L + 1 : ℕ) : ℝ) ≤ (1 - ε) ^ i * (m / L) + 2 := fun i => by
    have h₂ : (size ε m i : ℝ) ≤ (1 - ε) ^ i * m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h₃ : ((size ε m i / L : ℕ) : ℝ) ≤ size ε m i / L := Nat.cast_div_le
    have h₄ : (size ε m i : ℝ) / L ≤ ((1 - ε) ^ i * m + 1) / L := by gcongr
    have h₅ : 1 / (L : ℝ) ≤ 1 := (div_le_one hL₀).2 hL'
    have h₆ : ((1 - ε) ^ i * m + 1) / L = (1 - ε) ^ i * (m / L) + 1 / L := by ring
    push_cast
    linarith
  have h₂ : ∑ i ∈ range r, (1 - ε) ^ i ≤ 1 / ε := by
    have h₃ := mul_neg_geom_sum (1 - ε) r
    rw [sub_sub_cancel] at h₃
    rw [le_div_iff₀ hε₀, mul_comm, h₃]
    have : 0 ≤ (1 - ε) ^ r := by positivity
    linarith
  calc ((∑ i ∈ range r, (size ε m i / L + 1) : ℕ) : ℝ)
      = ∑ i ∈ range r, ((size ε m i / L + 1 : ℕ) : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ i ∈ range r, ((1 - ε) ^ i * (m / L) + 2) := sum_le_sum fun i _ => h₁ i
    _ = (∑ i ∈ range r, (1 - ε) ^ i) * (m / L) + 2 * r := by
      rw [sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ 1 / ε * (m / L) + 2 * r := by gcongr
    _ = 2 * r + m / (ε * L) := by field_simp; ring

/-! ### The estimates for a single number `n` -/

/-- The choice of the parameters. Here `Λ` is `log n`. The graph has an independent set with `m`
elements and `u` other vertices, and the sizes `t_i` with `i ≤ j` are used. -/
theorem exists_parameters {k n : ℕ} {ε Λ : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ 1 / 4) (hΛ : exp Λ = n)
    (hΛ₅ : 5 ≤ Λ) (hn : (2 / ε + 4 + k) * Λ ^ 2 ≤ ε * n) :
    ∃ m u L j : ℕ, n = m + u ∧ 1 ≤ m ∧ (1 - ε) * n ≤ m ∧ u * Λ ≤ 3 * (ε * n) ∧ 2 ≤ L ∧
      (L : ℝ) ≤ 2 * Λ / ε ^ 2 ∧ (1 - ε) ^ j * m ≤ 1 ∧
      m + ∑ i ∈ range (j + 1), (size ε m i / L + 1) + (k - 3) ≤ n := by
  have hε₁ : ε < 1 := by linarith
  have hε₂ : 0 < 1 - ε := by linarith
  have hΛ₀ : 0 < Λ := by linarith
  have hn₀ : (0 : ℝ) < n := hΛ ▸ exp_pos Λ
  have hk₀ : (0 : ℝ) ≤ k := k.cast_nonneg
  have hε₄ : 0 < 2 / ε := by positivity
  have hn₁ : 4 * Λ ^ 2 ≤ ε * n := by nlinarith [sq_nonneg Λ]
  have hn₂ : (2 / ε + 4 + k) * Λ ≤ ε * n / Λ := by
    rw [le_div_iff₀ hΛ₀]
    linarith
  -- the number `u` of the vertices outside the independent set
  obtain ⟨u, hu⟩ : ∃ u, u = ⌈2 * ε * n / Λ⌉₊ := ⟨_, rfl⟩
  have hu₁ : 2 * (ε * n / Λ) ≤ u := by
    rw [← mul_div_assoc, ← mul_assoc, hu]
    exact Nat.le_ceil _
  have hu₂ : (u : ℝ) ≤ 2 * (ε * n / Λ) + 1 := by
    rw [← mul_div_assoc, ← mul_assoc, hu]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hu₃ : ε * n / Λ * Λ = ε * n := div_mul_cancel₀ _ hΛ₀.ne'
  have hu₄ : (u : ℝ) * Λ ≤ 3 * (ε * n) := by nlinarith
  have hu₅ : (u : ℝ) ≤ ε * n := by nlinarith
  have hun : u ≤ n := by
    have : (u : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ : ∃ m, n = m + u := ⟨n - u, by omega⟩
  have hmR : (n : ℝ) = m + u := mod_cast hm
  have hm₁ : (1 - ε) * n ≤ m := by linarith
  have hm₃ : 1 ≤ m := by
    have : (0 : ℝ) < m := (by positivity : 0 < (1 - ε) * n).trans_le hm₁
    exact_mod_cast this
  have hm₄ : (m : ℝ) ≤ n := by linarith [u.cast_nonneg (α := ℝ)]
  -- the number `L`
  obtain ⟨L, hL⟩ : ∃ L, L = ⌈Λ / ε ^ 2⌉₊ := ⟨_, rfl⟩
  have hL₁ : Λ / ε ^ 2 ≤ L := hL ▸ Nat.le_ceil _
  have hL₂ : (L : ℝ) ≤ Λ / ε ^ 2 + 1 := hL ▸ (Nat.ceil_lt_add_one (by positivity)).le
  have hL₃ : Λ ≤ Λ / ε ^ 2 := le_div_self hΛ₀.le (by positivity) (pow_le_one₀ hε₀.le hε₁.le)
  have hL₄ : 2 ≤ L := by
    have : (2 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hL₅ : (L : ℝ) ≤ 2 * Λ / ε ^ 2 := by
    rw [mul_div_assoc]
    linarith
  -- the number `j`
  obtain ⟨j, hj⟩ : ∃ j, j = ⌈Λ / ε⌉₊ := ⟨_, rfl⟩
  have hj₁ : Λ ≤ ε * j := by
    rw [← div_le_iff₀' hε₀, hj]
    exact Nat.le_ceil _
  have hj₂ : (j : ℝ) ≤ Λ / ε + 1 := hj ▸ (Nat.ceil_lt_add_one (by positivity)).le
  have hj₃ : (1 - ε) ^ j * m ≤ 1 := by
    have h₁ : (1 - ε) ^ j ≤ exp (-Λ) := by
      calc (1 - ε) ^ j ≤ exp (-ε) ^ j := by gcongr; exact one_sub_le_exp_neg ε
        _ = exp (j * -ε) := (exp_natCast_mul _ _).symm
        _ ≤ exp (-Λ) := exp_le_exp.2 (by linarith)
    calc (1 - ε) ^ j * m ≤ exp (-Λ) * exp Λ := by gcongr; rwa [hΛ]
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  refine ⟨m, u, L, j, hm, hm₃, hm₁, hu₄, hL₄, hL₅, hj₃, ?_⟩
  -- the number of vertices
  have h₁ := sum_size_le hε₀ hε₁ m (j + 1) (L := L) (by omega)
  have h₂ : (m : ℝ) / (ε * L) ≤ ε * n / Λ := by
    calc (m : ℝ) / (ε * L) ≤ n / (ε * (Λ / ε ^ 2)) := by gcongr
      _ = ε * n / Λ := by field_simp
  have h₃ : ((k - 3 : ℕ) : ℝ) ≤ k := mod_cast Nat.sub_le k 3
  have h₄ : ((∑ i ∈ range (j + 1), (size ε m i / L + 1) : ℕ) : ℝ) + ((k - 3 : ℕ) : ℝ) ≤ u := by
    have h₅ : (2 / ε + 4 + k) * Λ = 2 * (Λ / ε) + 4 * Λ + k * Λ := by ring
    have h₆ : (k : ℝ) ≤ k * Λ := le_mul_of_one_le_right hk₀ (by linarith)
    push_cast at h₁ ⊢
    linarith
  have h₅ : ∑ i ∈ range (j + 1), (size ε m i / L + 1) + (k - 3) ≤ u := by exact_mod_cast h₄
  omega

/-- The final estimate. Here `Λ` is `log n`, and `ℓ` is `log (log n)`. If the number `M` satisfies
the inequality that is given by `growth`, then `M ≥ (c n / ℓ) ^ n`. -/
theorem pow_le_of_growth {n m u d h₀ M : ℕ} {c ε Λ ℓ : ℝ} (hc : 0 < c) (hε₀ : 0 < ε)
    (hε : ε ≤ 1 / 4) (hcε : c * exp 1 * exp (8 * ε) ≤ (1 - 3 * ε) * (1 - ε) ^ 2)
    (hΛ : exp Λ = n) (hΛ₁ : 1 ≤ Λ) (hℓ₀ : 1 ≤ ℓ) (hℓ₁ : 1 ≤ ε * ℓ) (hn : 4 * Λ ^ 2 ≤ ε * n)
    (hm : n = m + u) (hu : u * Λ ≤ 3 * (ε * n)) (hm₁ : (1 - ε) * n ≤ m) (hd₁ : ℓ ≤ d)
    (hd₂ : (d : ℝ) ≤ ℓ + 1) (hh₀ : (h₀ : ℝ) ≤ Λ + 1)
    (key : ((1 - 3 * ε) / d) ^ m * m ! ≤ M * h₀ !) : (c * n / ℓ) ^ n ≤ (M : ℝ) := by
  have hε₂ : 0 < 1 - ε := by linarith
  have hε₃ : 0 < 1 - 3 * ε := by linarith
  have hn₀ : (0 : ℝ) < n := hΛ ▸ exp_pos Λ
  have hd₀ : (0 : ℝ) < d := by linarith
  have hℓ : 0 < ℓ := by linarith
  have hc₁ : c ≤ 1 := by
    have h₁ : 1 ≤ exp 1 * exp (8 * ε) := by
      rw [← exp_add]
      exact one_le_exp (by positivity)
    calc c ≤ c * (exp 1 * exp (8 * ε)) := le_mul_of_one_le_right hc.le h₁
      _ = c * exp 1 * exp (8 * ε) := (mul_assoc _ _ _).symm
      _ ≤ (1 - 3 * ε) * (1 - ε) ^ 2 := hcε
      _ ≤ 1 * 1 := by
        gcongr
        · linarith
        · exact pow_le_one₀ hε₂.le (by linarith)
      _ = 1 := one_mul 1
  -- the factors that do not matter
  have hfac : (h₀ ! : ℝ) ≤ exp (ε * n) := by
    have h₁ : (h₀ : ℝ) ≤ exp Λ := hh₀.trans (add_one_le_exp Λ)
    have h₂ : (h₀ : ℝ) * Λ ≤ (Λ + 1) * Λ := by gcongr
    calc (h₀ ! : ℝ) ≤ (h₀ : ℝ) ^ h₀ := mod_cast Nat.factorial_le_pow h₀
      _ ≤ exp Λ ^ h₀ := by gcongr
      _ = exp (h₀ * Λ) := (exp_natCast_mul _ _).symm
      _ ≤ exp (ε * n) := exp_le_exp.2 (by nlinarith)
  have hy₀ : 0 ≤ c * n / ℓ := by positivity
  have hy₁ : c * n / ℓ ≤ n := by
    rw [div_le_iff₀ hℓ, mul_comm]
    gcongr
    linarith
  have hyu : (c * n / ℓ) ^ u ≤ exp (3 * (ε * n)) := by
    calc (c * n / ℓ) ^ u ≤ exp Λ ^ u := by gcongr; rwa [hΛ]
      _ = exp (u * Λ) := (exp_natCast_mul _ _).symm
      _ ≤ exp (3 * (ε * n)) := exp_le_exp.2 hu
  have hexp : exp (3 * (ε * n)) * exp (ε * n) ≤ exp (8 * ε) ^ m := by
    rw [← exp_add, ← exp_natCast_mul]
    exact exp_le_exp.2 (by nlinarith)
  -- the main factor
  have hy₂ : c * n / ℓ * exp (8 * ε) ≤ (1 - 3 * ε) / d * (m / exp 1) := by
    have h₁ : (1 - ε) * d ≤ ℓ := by nlinarith
    rw [div_mul_eq_mul_div, div_mul_div_comm, div_le_div_iff₀ hℓ (by positivity)]
    calc c * n * exp (8 * ε) * (d * exp 1) = c * exp 1 * exp (8 * ε) * (n * d) := by ring
      _ ≤ (1 - 3 * ε) * (1 - ε) ^ 2 * (n * d) := by gcongr
      _ = (1 - 3 * ε) * ((1 - ε) * n) * ((1 - ε) * d) := by ring
      _ ≤ (1 - 3 * ε) * m * ℓ := by gcongr
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < h₀ !)
  calc (c * n / ℓ) ^ n * h₀ ! = (c * n / ℓ) ^ m * (c * n / ℓ) ^ u * h₀ ! := by
        rw [← pow_add, ← hm]
    _ ≤ (c * n / ℓ) ^ m * exp (3 * (ε * n)) * exp (ε * n) := by gcongr
    _ = (c * n / ℓ) ^ m * (exp (3 * (ε * n)) * exp (ε * n)) := mul_assoc _ _ _
    _ ≤ (c * n / ℓ) ^ m * exp (8 * ε) ^ m := by gcongr
    _ = (c * n / ℓ * exp (8 * ε)) ^ m := (mul_pow _ _ _).symm
    _ ≤ ((1 - 3 * ε) / d * (m / exp 1)) ^ m := by gcongr
    _ = ((1 - 3 * ε) / d) ^ m * (m / exp 1) ^ m := mul_pow _ _ _
    _ ≤ ((1 - 3 * ε) / d) ^ m * m ! := by gcongr; exact pow_le_factorial m
    _ ≤ M * h₀ ! := key

/-- The lower bound for a single number `n` that is large enough. Here `Λ` is `log n`, and `ℓ` is
`log (log n)`. -/
theorem exists_graph_of_large {k n : ℕ} (hk : 3 ≤ k) {c ε Λ ℓ : ℝ} (hc : 0 < c) (hε₀ : 0 < ε)
    (hε : ε ≤ 1 / 4) (hcε : c * exp 1 * exp (8 * ε) ≤ (1 - 3 * ε) * (1 - ε) ^ 2)
    (hΛ : exp Λ = n) (hℓ : exp ℓ = Λ) (hℓ₁ : 1 ≤ ε * ℓ) (hℓ₂ : ℓ + 1 ≤ ε * Λ)
    (hn : (2 / ε + 4 + k) * Λ ^ 2 ≤ ε * n)
    (hq : ∀ L : ℕ, (L : ℝ) ≤ 2 * exp ⌈ℓ⌉₊ / ε ^ 2 →
      ((1 - 3 * ε) / ⌈ℓ⌉₊) ^ ⌈ℓ⌉₊ * (⌈ℓ⌉₊ ! * L) ≤ (1 - 2 * ε) ^ ⌈ℓ⌉₊) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧
      ∀ M : ℕ, HasWitness k G M → (c * n / ℓ) ^ n ≤ (M : ℝ) := by
  have hε₁ : ε < 1 := by linarith
  have hℓ₄ : 4 ≤ ℓ := by
    by_contra! h
    rcases le_or_gt ℓ 0 with h' | h' <;> nlinarith
  have hΛ₅ : 5 ≤ Λ := by linarith [hℓ ▸ add_one_le_exp ℓ]
  have hn₁ : 4 * Λ ^ 2 ≤ ε * n := by
    refine le_trans ?_ hn
    gcongr
    linarith [(by positivity : 0 ≤ 2 / ε), k.cast_nonneg (α := ℝ)]
  obtain ⟨m, u, L, j, hm, hm₁, hm₂, hu, hL, hL', hj, hsum⟩ := exists_parameters hε₀ hε hΛ hΛ₅ hn
  obtain ⟨G, hG, h⟩ := exists_recursion hk (Nat.succ_pos j) hL (one_le_size hε₁ hm₁)
    (size_le hε₀.le hε₁.le m) (size_zero ε m) hsum
  refine ⟨G, hG, fun M hM => ?_⟩
  obtain ⟨v, hv₀, hvM, hv⟩ := h M hM
  -- the numbers `d` and `h₀`
  obtain ⟨d, hd⟩ : ∃ d, d = ⌈ℓ⌉₊ := ⟨_, rfl⟩
  rw [← hd] at hq
  have hd₁ : ℓ ≤ d := hd ▸ Nat.le_ceil _
  have hd₂ : (d : ℝ) ≤ ℓ + 1 := hd ▸ (Nat.ceil_lt_add_one (by linarith)).le
  have hd₃ : (1 : ℝ) ≤ d := by linarith
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, h₀ = ⌈Λ⌉₊ := ⟨_, rfl⟩
  have hh₁ : Λ ≤ h₀ := hh₀ ▸ Nat.le_ceil _
  have hh₂ : (h₀ : ℝ) ≤ Λ + 1 := hh₀ ▸ (Nat.ceil_lt_add_one (by linarith)).le
  have key : ((1 - 3 * ε) / d) ^ m * m ! ≤ v m * h₀ ! := by
    refine growth hv₀ (by omega) (mod_cast hd₃) hε₀ hε ?_ ?_ ?_ (hq L ?_) (fun h h₁ h₂ => ?_) m
      le_rfl
    · exact hd₂.trans (hℓ₂.trans (by gcongr))
    · exact div_nonneg (by linarith) (by linarith)
    · exact (div_le_one (by linarith)).2 (by linarith)
    · refine hL'.trans ?_
      gcongr
      exact hℓ ▸ exp_le_exp.2 hd₁
    · obtain ⟨i, hi, hi₁, hi₂⟩ := exists_size hε₀.le hε₁ hj h₁ h₂
      exact ⟨size ε m i, one_le_size hε₁ hm₁ i, hi₂,
        fun d' hd' => hv i (Nat.lt_succ_of_le hi) h d' hi₁ h₂ hd'⟩
  exact pow_le_of_growth hc hε₀ hε hcε hΛ (by linarith) (by linarith) hℓ₁ hn₁ hm hu hm₂ hd₁ hd₂
    hh₂ (key.trans (by gcongr))

end P0081.Lower

namespace P0081

open Filter
open scoped Topology

/-- **The lower bound.** Let `k ≥ 3` and `0 < c < 1 / e`. Then for all sufficiently large `n` there
is a `K_k`-free graph with `n` vertices such that every `K_k`-free EPPA witness for it has at least
`(c n / log log n) ^ n` vertices. -/
theorem lower_bound {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (hc₀ : 0 < c) (hc : c < 1 / Real.exp 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧
      ∀ m : ℕ, HasWitness k G m → (c * n / Real.log (Real.log n)) ^ n ≤ (m : ℝ) := by
  -- the choice of `ε`
  obtain ⟨ε, ⟨hcε, hε⟩, hε₀⟩ : ∃ ε : ℝ, (c * Real.exp 1 * Real.exp (8 * ε) ≤
      (1 - 3 * ε) * (1 - ε) ^ 2 ∧ ε ≤ 1 / 4) ∧ 0 < ε := by
    have h₁ : c * Real.exp 1 < 1 := (lt_div_iff₀ (Real.exp_pos 1)).1 hc
    have h₂ : ∀ᶠ ε : ℝ in 𝓝 0,
        c * Real.exp 1 * Real.exp (8 * ε) < (1 - 3 * ε) * (1 - ε) ^ 2 :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using h₁)
    have h₃ : ∀ᶠ ε : ℝ in 𝓝 0, ε ≤ 1 / 4 := eventually_le_nhds (by norm_num)
    exact ((((h₂.mono fun _ h => h.le).and h₃).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  -- all conditions on `n` hold for large `n`
  have hΛ : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hℓ : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hΛ
  have hC : 0 < 2 / ε + 4 + k := by positivity
  have h₁ : ∀ᶠ n : ℕ in atTop, Real.log (Real.log n) + 1 ≤ ε * Real.log n := by
    filter_upwards [hΛ.eventually (Real.isLittleO_log_id_atTop.bound (half_pos hε₀)),
      hΛ.eventually_ge_atTop (2 / ε)] with n h₁ h₂
    have h₃ : 0 < Real.log n := (by positivity : 0 < 2 / ε).trans_le h₂
    have h₄ : 2 ≤ ε * Real.log n := (div_le_iff₀' hε₀).1 h₂
    have h₅ := (Real.le_norm_self _).trans h₁
    rw [id_eq, Real.norm_of_nonneg h₃.le] at h₅
    linarith
  have h₂ : ∀ᶠ n : ℕ in atTop, (2 / ε + 4 + k) * Real.log n ^ 2 ≤ ε * n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((Real.isLittleO_pow_log_id_atTop (n := 2)).bound (div_pos hε₀ hC))] with n h₁
    have h₂ := (Real.le_norm_self _).trans h₁
    rwa [id_eq, Real.norm_of_nonneg n.cast_nonneg, div_mul_eq_mul_div, le_div_iff₀' hC] at h₂
  filter_upwards [h₁, h₂, hℓ.eventually_ge_atTop (1 / ε), hΛ.eventually_gt_atTop 0,
    eventually_gt_atTop 0,
    (tendsto_nat_ceil_atTop.comp hℓ).eventually (Lower.eventually_pow_mul_le hε₀ hε)]
    with n h₁ h₂ h₃ h₄ h₅ h₆
  exact Lower.exists_graph_of_large hk hc₀ hε₀ hε hcε (Real.exp_log (mod_cast h₅))
    (Real.exp_log h₄) ((div_le_iff₀' hε₀).1 h₃) h₁ h₂ h₆

end P0081
