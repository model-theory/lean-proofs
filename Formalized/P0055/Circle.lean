module

public import Formalized.P0055.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# P0055: the line and the circle

This file has the facts about the maps `λ, μ : ℚ² → ℝ` and `θ = μ mod 1` that the proof uses.

* `P0055.lam_injective` and `P0055.eq_zero_of_mu_eq_ratCast`: the map `λ` is injective, and `μ(v)`
  is irrational for `v ≠ 0`.
* `P0055.exists_lam_th`: the pairs `(λ(v), θ(v))` are dense in `ℝ × [0, 1]`.
* `P0055.th_add_smul`: the addition formula for `θ`.
* `P0055.exists_triple`: every nontrivial subgroup of `ℚ²` contains an element `t` such that, for
  every `x`, at least one of the three points `x`, `x + t`, `x + 2t` lies in the first half of the
  circle, and at least one of them does not. This holds if `θ(t)` lies between `1/4` and `1/2`.
-/

@[expose] public section

open Real

namespace P0055

/-! ### Injectivity -/

theorem eq_zero_of_lam_eq_zero {v : V} (h : lam v = 0) : v = 0 := by
  obtain ⟨r, s⟩ := v
  rw [lam_apply] at h
  have hs : s = 0 := by
    by_contra hs
    refine irrational_sqrt_two ⟨-r / s, ?_⟩
    have : (s : ℝ) ≠ 0 := by exact_mod_cast hs
    push_cast
    field_simp
    linarith
  subst hs
  simp at h
  simp [h]

/-- The map `λ` is injective, because `√2` is irrational. -/
theorem lam_injective : Function.Injective lam :=
  (injective_iff_map_eq_zero lam).2 fun _ => eq_zero_of_lam_eq_zero

/-- If `μ(v)` is rational, then `v = 0`. -/
theorem eq_zero_of_mu_eq_ratCast {v : V} {q : ℚ} (h : mu v = q) : v = 0 := by
  obtain ⟨r, s⟩ := v
  rw [mu_apply] at h
  simp only at h
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have h3 : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  have h6 : √2 * √3 = √6 := by rw [← sqrt_mul (by norm_num)]; norm_num
  have hsq : (2 * r * s : ℝ) * √6 = q * q - 2 * (r * r) - 3 * (s * s) := by
    rw [← h, ← h6]
    linear_combination (-(r * r : ℝ)) * h2 - (s * s : ℝ) * h3
  have hrs : r * s = 0 := by
    by_contra hrs
    have h6' : Irrational √6 := by
      refine irrational_sqrt_ofNat_iff.2 ?_
      rintro ⟨k, hk⟩
      have : k ≤ 2 := by nlinarith
      interval_cases k <;> omega
    refine h6' ⟨(q * q - 2 * (r * r) - 3 * (s * s)) / (2 * r * s), ?_⟩
    have : (r * s : ℝ) ≠ 0 := by exact_mod_cast hrs
    have hr : (r : ℝ) ≠ 0 := left_ne_zero_of_mul this
    have hs : (s : ℝ) ≠ 0 := right_ne_zero_of_mul this
    push_cast
    rw [← hsq]
    field_simp
  rcases mul_eq_zero.1 hrs with rfl | rfl
  · have hs : s = 0 := by
      by_contra hs
      refine (Nat.prime_three.irrational_sqrt) ⟨q / s, ?_⟩
      have : (s : ℝ) ≠ 0 := by exact_mod_cast hs
      push_cast
      field_simp
      simp at h
      linarith
    simp [hs]
  · have hr : r = 0 := by
      by_contra hr
      refine irrational_sqrt_two ⟨q / r, ?_⟩
      have : (r : ℝ) ≠ 0 := by exact_mod_cast hr
      push_cast
      field_simp
      simp at h
      linarith
    simp [hr]

/-! ### Density -/

/-- The pairs `(λ(v), μ(v))` are dense in the plane. -/
theorem exists_lam_mu {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∃ v : V, (a < lam v ∧ lam v < b) ∧ c < mu v ∧ mu v < d := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + p.2 * √2, p.1 * √2 + p.2 * √3)
  have hF : Continuous F := by fun_prop
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have h3 : √3 - 2 ≠ 0 := by
    have : √3 < 2 := (sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  have hsurj : Function.Surjective F := by
    rintro ⟨p, q⟩
    refine ⟨(p - (q - p * √2) / (√3 - 2) * √2, (q - p * √2) / (√3 - 2)), Prod.ext ?_ ?_⟩
    · simp only [F]
      ring
    · simp only [F]
      have : (p - (q - p * √2) / (√3 - 2) * √2) * √2 + (q - p * √2) / (√3 - 2) * √3 =
          p * √2 + (q - p * √2) / (√3 - 2) * (√3 - √2 * √2) := by ring
      rw [this, h2, div_mul_cancel₀ _ h3]
      ring
  have hd : DenseRange (F ∘ Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    hsurj.denseRange.comp (Rat.denseRange_cast.prodMap Rat.denseRange_cast) hF
  obtain ⟨v, hv⟩ := hd.exists_mem_open (isOpen_Ioo.prod isOpen_Ioo)
    (((Set.nonempty_Ioo (a := a) (b := b)).2 hab).prod ((Set.nonempty_Ioo (a := c) (b := d)).2 hcd))
  obtain ⟨h₁, h₂⟩ := hv
  refine ⟨v, ?_, ?_⟩
  · rw [lam_apply]
    exact h₁
  · rw [mu_apply]
    exact h₂

/-- The pairs `(λ(v), θ(v))` are dense in `ℝ × [0, 1]`. -/
theorem exists_lam_th {a b c d : ℝ} (hab : a < b) (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1) :
    ∃ v : V, (a < lam v ∧ lam v < b) ∧ c < th v ∧ th v < d := by
  obtain ⟨v, h, h₁, h₂⟩ := exists_lam_mu hab hcd
  have : th v = mu v := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  exact ⟨v, h, by rwa [this], by rwa [this]⟩

/-! ### The addition formula -/

theorem th_nonneg (v : V) : 0 ≤ th v := Int.fract_nonneg _

theorem th_lt_one (v : V) : th v < 1 := Int.fract_lt_one _

theorem th_add_smul (v w : V) (m : ℤ) : th (v + (m : ℚ) • w) = Int.fract (th v + m * th w) := by
  refine Int.fract_eq_fract.2 ⟨⌊mu v⌋ + m * ⌊mu w⌋, ?_⟩
  simp only [th, Int.fract, map_add, map_smul, Rat.smul_def]
  push_cast
  ring

theorem th_add (v w : V) : th (v + w) = Int.fract (th v + th w) := by
  simpa using th_add_smul v w 1

/-- Adding an element to a point of the circle, in terms of the interval `[0, 1)`. -/
theorem th_add_eq (v w : V) : th (v + w) = th v + th w ∨ th (v + w) = th v + th w - 1 := by
  have h₁ := th_nonneg v
  have h₂ := th_nonneg w
  have h₃ := th_lt_one v
  have h₄ := th_lt_one w
  rw [th_add]
  rcases lt_or_ge (th v + th w) 1 with h | h
  · exact Or.inl (Int.fract_eq_self.2 ⟨by linarith, h⟩)
  · refine Or.inr ?_
    rw [← Int.fract_sub_one]
    exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩

/-! ### Three points on the circle -/

/-- A nontrivial subgroup of `ℚ²` contains elements `t` for which `θ(t)` lies between `1/4` and
`1/2`. -/
theorem exists_th_mem {S : Set V} (hS : ∀ x ∈ S, ∀ y ∈ S, x + -y ∈ S) {g : V} (hg : g ∈ S)
    (hg0 : g ≠ 0) : ∃ t ∈ S, 1 / 4 < th t ∧ th t < 1 / 2 := by
  have h0 : (0 : V) ∈ S := by simpa using hS g hg g hg
  have hneg : ∀ x ∈ S, -x ∈ S := fun x hx => by simpa using hS 0 h0 x hx
  have hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := fun x hx y hy => by
    simpa using hS x hx (-y) (hneg y hy)
  let S' : AddSubgroup V :=
    { carrier := S
      zero_mem' := h0
      add_mem' := fun hx hy => hadd _ hx _ hy
      neg_mem' := fun hx => hneg _ hx }
  have hirr : Irrational (mu g / 1) := by
    rw [div_one]
    rintro ⟨q, hq⟩
    exact hg0 (eq_zero_of_mu_eq_ratCast hq.symm)
  obtain ⟨z, hz, hz'⟩ := (dense_addSubgroupClosure_pair_iff.2 hirr).exists_mem_open
    (isOpen_Ioo (a := (1 / 4 : ℝ)) (b := 1 / 2)) (Set.nonempty_Ioo.2 (by norm_num))
  obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.1 hz
  have : th (m • g) = z := by
    refine Int.fract_eq_iff.2 ⟨by linarith [hz'.1], by linarith [hz'.2], -n, ?_⟩
    rw [← hmn, map_zsmul]
    push_cast
    simp
  exact ⟨m • g, S'.zsmul_mem hg m, by rw [this]; exact hz'⟩

/-- **The lemma on three points.** Every nontrivial subgroup of `ℚ²` contains an element `t` such
that, for every `x`, at least one of the points `x`, `x + t`, `x + 2t` lies in the first half of the
circle, and at least one of them does not. -/
theorem exists_triple {S : Set V} (hS : ∀ x ∈ S, ∀ y ∈ S, x + -y ∈ S) {g : V} (hg : g ∈ S)
    (hg0 : g ≠ 0) :
    ∃ t ∈ S, ∀ x : V, (th x < 1 / 2 ∨ th (x + t) < 1 / 2 ∨ th (x + t + t) < 1 / 2) ∧
      ¬ (th x < 1 / 2 ∧ th (x + t) < 1 / 2 ∧ th (x + t + t) < 1 / 2) := by
  obtain ⟨t, ht, h₁, h₂⟩ := exists_th_mem hS hg hg0
  refine ⟨t, ht, fun x => ?_⟩
  have h₃ := th_nonneg x
  have h₄ := th_nonneg (x + t)
  have h₅ := th_nonneg (x + t + t)
  have h₆ := th_lt_one x
  have h₇ := th_lt_one (x + t)
  have h₈ := th_lt_one (x + t + t)
  constructor
  · by_contra! h
    obtain ⟨ha, hb, hc⟩ := h
    rcases th_add_eq x t with h | h <;> rcases th_add_eq (x + t) t with h' | h' <;> linarith
  · rintro ⟨ha, hb, hc⟩
    rcases th_add_eq x t with h | h <;> rcases th_add_eq (x + t) t with h' | h' <;> linarith

end P0055
