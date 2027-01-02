module

public import Formalized.P0025.Addition.Expr
public import Formalized.P0025.Addition.Ring
import Mathlib.Tactic.LinearCombination

/-!
# P0025: simultaneous approximation

Let `R` be the ring of differences of a model of `PA⁻`, and let `J` be a nonstandard initial segment
that satisfies induction. We show the following version of Dirichlet's theorem on simultaneous
approximation. For every nonstandard `K` in `J` and every `n` there is a nonstandard `u` in `J` such
that for all `x > 0` and `y₁, …, yₙ` in `R` there are `s ≥ 1` in `J` and `a₁, …, aₙ` in `R` with
`u |s yᵢ - aᵢ x| ≤ x` and `s u ≤ K` (`P0025.exists_simultaneous`).

For one number `y` between `0` and `x` and a standard number `u`, we find `s` by induction on `u`.
If `|s y - a x| = r` with `u r ≤ x`, but `(u + 1) r > x`, then we replace `s` by `u s`. This gives
`x - u r` in place of `r`. Then we use overspill in `J`. For this we approximate `y / x` by a
fraction `q / w` with `q` and `w` in `J`.
-/

@[expose] public section

open FirstOrder

universe u

namespace P0025

open Question

/-- **Dirichlet's theorem for standard numbers.** -/
theorem exists_approx (M : Type u) [PAMinus M] (u : ℕ) : ∃ V : ℕ, 1 ≤ V ∧ ∀ x y : M, y ≤ x →
    ∃ (s a : ℕ) (r : M), 1 ≤ s ∧ s ≤ V ∧
      ((s : M) * y = a * x + r ∨ (s : M) * y + r = a * x) ∧ r ≤ x ∧ ((u + 1 : ℕ) : M) * r ≤ x := by
  induction u with
  | zero =>
    refine ⟨1, le_rfl, fun x y h => ⟨1, 0, y, le_rfl, le_rfl, .inl ?_, h, ?_⟩⟩
    · rw [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, zero_add]
    · rwa [Nat.zero_add, Nat.cast_one, one_mul]
  | succ u ih =>
    obtain ⟨V, hV, ih⟩ := ih
    refine ⟨(u + 1) * V, Nat.mul_pos u.succ_pos hV, fun x y h => ?_⟩
    obtain ⟨s, a, r, hs, hsV, h₁, hr, hr'⟩ := ih x y h
    have hVV : V ≤ (u + 1) * V := Nat.le_mul_of_pos_left _ u.succ_pos
    by_cases h₂ : ((u + 1 + 1 : ℕ) : M) * r ≤ x
    · exact ⟨s, a, r, hs, hsV.trans hVV, h₁, hr, h₂⟩
    · obtain ⟨r', hx⟩ := exists_add_of_le hr'
      have h₃ : ((u + 1 + 1 : ℕ) : M) * r = ((u + 1 : ℕ) : M) * r + r := by push_cast; ring
      have h₄ : r' < r := by
        rw [h₃, not_le, hx] at h₂
        exact lt_of_add_lt_add_left h₂
      have h₅ : ((u + 1 + 1 : ℕ) : M) * r' ≤ x := by
        rw [hx]
        calc ((u + 1 + 1 : ℕ) : M) * r' = ((u + 1 : ℕ) : M) * r' + r' := by push_cast; ring
          _ ≤ ((u + 1 : ℕ) : M) * r + r' := by gcongr
      refine ⟨(u + 1) * s, ?_⟩
      rcases h₁ with h₁ | h₁
      · refine ⟨(u + 1) * a + 1, r', Nat.mul_pos u.succ_pos hs, Nat.mul_le_mul_left _ hsV,
          .inr ?_, hx ▸ le_add_self, h₅⟩
        calc (((u + 1) * s : ℕ) : M) * y + r' = ((u + 1 : ℕ) : M) * (s * y) + r' := by
              push_cast; ring
          _ = ((u + 1 : ℕ) : M) * a * x + (((u + 1 : ℕ) : M) * r + r') := by rw [h₁]; ring
          _ = (((u + 1) * a + 1 : ℕ) : M) * x := by rw [← hx]; push_cast; ring
      · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := by
          refine Nat.exists_eq_succ_of_ne_zero fun ha => ?_
          rw [ha, Nat.cast_zero, zero_mul] at h₁
          rw [(add_eq_zero.1 h₁).2] at h₄
          exact not_lt_zero h₄
        refine ⟨(u + 1) * a + u, r', Nat.mul_pos u.succ_pos hs, Nat.mul_le_mul_left _ hsV,
          .inl ?_, hx ▸ le_add_self, h₅⟩
        refine add_right_cancel (b := ((u + 1 : ℕ) : M) * r) ?_
        calc (((u + 1) * s : ℕ) : M) * y + ((u + 1 : ℕ) : M) * r
            = ((u + 1 : ℕ) : M) * (s * y + r) := by push_cast; ring
          _ = (((u + 1) * a + u : ℕ) : M) * x + x := by rw [h₁]; push_cast; ring
          _ = _ := by nth_rw 2 [hx]; ring

variable {J : Type u} [PAMinus J] (hind : ∀ (n : ℕ) (φ : lang.BoundedFormula Empty (n + 1)),
  @SatisfiesInduction J (lstr J) n φ)

include hind

/-- Overspill for Dirichlet's theorem. -/
theorem exists_approx_overspill {K : J} (hK : ∀ k : ℕ, (k : J) < K) :
    ∃ u : J, (∀ k : ℕ, (k : J) < u) ∧ ∃ V ≤ K, 1 ≤ V ∧ 2 * u * V ≤ K ∧ ∀ w ≤ K, ∀ q ≤ w,
      ∃ s ≤ V, 1 ≤ s ∧ ∃ a ≤ K, ∃ r ≤ K, (s * q = a * w + r ∨ s * q + r = a * w) ∧
        2 * u * r ≤ w := by
  have hR : IsExpr fun v : Option Unit → J => ∃ V ≤ v (some ()), 1 ≤ V ∧
      2 * v none * V ≤ v (some ()) ∧ ∀ w ≤ v (some ()), ∀ q ≤ w, ∃ s ≤ V, 1 ≤ s ∧
        ∃ a ≤ v (some ()), ∃ r ≤ v (some ()), (s * q = a * w + r ∨ s * q + r = a * w) ∧
          2 * v none * r ≤ w := by express
  refine hR.overspill hind hK (fun _ => K) fun u => ?_
  obtain ⟨V, hV, h⟩ := exists_approx J (2 * u)
  refine ⟨V, (hK V).le, mod_cast hV, ?_, fun w hw q hq => ?_⟩
  · exact (show ((2 * u * V : ℕ) : J) = 2 * (u : J) * V by push_cast; ring) ▸ (hK _).le
  · obtain ⟨s, a, r, hs, hsV, h₁, h₂, h₃⟩ := h w q hq
    refine ⟨s, mod_cast hsV, mod_cast hs, a, (hK a).le, r, h₂.trans hw, h₁, le_trans ?_ h₃⟩
    push_cast
    exact mul_le_mul_left le_self_add r

variable {M : Type u} [PAMinus M] {R : Type u} [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R] {f : M →+* R} (hf : IsRingOf f) {g : J →+* M} (hg : IsInitial g)
  (hdiv : ∀ y z : M, 0 < z → ∃ q j, y = z * q + j ∧ j < z)

include hf hg hdiv

/-- Dirichlet's theorem for one element of the ring of differences. -/
theorem exists_approx_ring {K : J} (hK : ∀ k : ℕ, (k : J) < K) :
    ∃ u : J, (∀ k : ℕ, (k : J) < u) ∧ ∃ V : J, u * V ≤ K ∧ ∀ x y : R, 0 < x →
      ∃ s : J, 1 ≤ s ∧ s ≤ V ∧ ∃ a : R, f (g u) * |f (g s) * y - a * x| ≤ x := by
  obtain ⟨u, hu, V, _, hV, hK', h⟩ := exists_approx_overspill hind hK
  refine ⟨u, hu, V, le_trans ?_ hK', fun x y hx => ?_⟩
  · exact mul_le_mul_left (by rw [two_mul]; exact le_self_add) V
  -- reduction to an element between `0` and `x`
  obtain ⟨c, y', rfl, hy₀, hy⟩ := hf.exists_div hdiv y hx
  obtain ⟨X, rfl⟩ := hf.exists_eq hx.le
  obtain ⟨Y, rfl⟩ := hf.exists_eq hy₀
  have hX : 0 < X := by rwa [← map_zero f, hf.lt_iff] at hx
  rw [hf.lt_iff] at hy
  obtain ⟨q, j, hq, hj⟩ := hdiv (g (2 * u * V) * Y) X hX
  have hqw : q ≤ g (2 * u * V) := by
    refine le_of_mul_le_mul_left ?_ hX
    calc X * q ≤ X * q + j := le_self_add
      _ = g (2 * u * V) * Y := hq.symm
      _ ≤ X * g (2 * u * V) := by rw [mul_comm X]; gcongr
  obtain ⟨q, hq', rfl⟩ := hg.exists_le_eq hqw
  obtain ⟨s, hsV, hs, a, _, r, _, h₁, h₂⟩ := h _ hK' q hq'
  refine ⟨s, hs, hsV, f (g s) * c + f (g a), ?_⟩
  -- calculation in the ring
  have hu₀ : 0 < u := lt_of_le_of_lt zero_le (hu 0)
  have hW : 0 < f (g (2 * u * V)) := by
    rw [← map_zero f, hf.lt_iff, ← map_zero g, hg.strictMono.lt_iff_lt]
    exact mul_pos (mul_pos two_pos hu₀) (lt_of_lt_of_le one_pos hV)
  have e₁ : f (g (2 * u * V)) * f Y = f X * f (g q) + f j := by
    rw [← map_mul, hq, map_add, map_mul]
  have e₂ : |f (g s) * f (g q) - f (g a) * f (g (2 * u * V))| = f (g r) := by
    rcases h₁ with h₁ | h₁
    · have := congrArg (fun z => f (g z)) h₁
      simp only [map_add, map_mul f, map_mul g] at this ⊢
      rw [this, add_sub_cancel_left, abs_of_nonneg (hf.map_nonneg _)]
    · have := congrArg (fun z => f (g z)) h₁
      simp only [map_add, map_mul f, map_mul g] at this ⊢
      rw [← this, sub_add_cancel_left, abs_neg, abs_of_nonneg (hf.map_nonneg _)]
  have e₃ : 2 * f (g u) * f (g r) ≤ f (g (2 * u * V)) := by
    have := hf.le_iff.2 (hg.strictMono.monotone h₂)
    simpa only [map_mul, map_ofNat] using this
  have e₄ : f (g (2 * u * V)) = 2 * f (g u) * f (g V) := by simp only [map_mul, map_ofNat]
  have e₅ : f (g s) ≤ f (g V) := hf.le_iff.2 (hg.strictMono.monotone hsV)
  have e₆ : f j ≤ f X := hf.le_iff.2 hj.le
  have hs₀ := hf.map_nonneg (g s)
  have hu₁ := hf.map_nonneg (g u)
  have hV₀ := hf.map_nonneg (g V)
  have hj₀ := hf.map_nonneg j
  set W := f (g (2 * u * V))
  have e₇ : f (g s) * (f X * c + f Y) - (f (g s) * c + f (g a)) * f X =
      f (g s) * f Y - f (g a) * f X := by ring
  rw [e₇]
  refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hW)
  calc 2 * W * (f (g u) * |f (g s) * f Y - f (g a) * f X|)
      = 2 * f (g u) * |W * (f (g s) * f Y - f (g a) * f X)| := by
        rw [abs_mul, abs_of_pos hW]; ring
    _ = 2 * f (g u) * |f X * (f (g s) * f (g q) - f (g a) * W) + f (g s) * f j| := by
        congr 2
        linear_combination f (g s) * e₁
    _ ≤ 2 * f (g u) * (f X * f (g r) + f (g V) * f X) := by
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, e₂, abs_of_pos hx, abs_of_nonneg (mul_nonneg hs₀ hj₀)]
        gcongr
    _ = f X * (2 * f (g u) * f (g r)) + f X * (2 * f (g u) * f (g V)) := by ring
    _ ≤ f X * W + f X * W := by rw [← e₄]; gcongr
    _ = 2 * W * f X := by ring

/-- **Simultaneous approximation.** For every nonstandard `K` in `J` there is a nonstandard `u` in
`J` such that all `x > 0` and `y₁, …, yₙ` in the ring of differences have the following property:
there is some `s ≥ 1` in `J` with `s u ≤ K` such that every `s yᵢ` differs from a multiple of `x` by
at most `x / u`. -/
theorem exists_simultaneous (n : ℕ) : ∀ {K : J}, (∀ k : ℕ, (k : J) < K) →
    ∃ u : J, (∀ k : ℕ, (k : J) < u) ∧ ∀ (x : R) (y : Fin n → R), 0 < x →
      ∃ s : J, 1 ≤ s ∧ s * u ≤ K ∧ ∀ i, ∃ a : R, f (g u) * |f (g s) * y i - a * x| ≤ x := by
  induction n with
  | zero =>
    exact fun {K} hK => ⟨K, hK, fun _ _ _ => ⟨1, le_rfl, (one_mul K).le, fun i => i.elim0⟩⟩
  | succ n ih =>
    intro K hK
    obtain ⟨u', hu', h'⟩ := ih hK
    obtain ⟨u, hu, V, hV, h⟩ := exists_approx_ring hind hf hg hdiv hu'
    refine ⟨u, hu, fun x y hx => ?_⟩
    obtain ⟨s', hs', hsK, h₁⟩ := h' x (Fin.tail y) hx
    obtain ⟨s, hs, hsV, h₂⟩ := h x (f (g s') * y 0) hx
    refine ⟨s * s', one_le_mul hs hs', ?_, Fin.cases ?_ fun i => ?_⟩
    · calc s * s' * u = s' * (u * s) := by ring
        _ ≤ s' * (u * V) := by gcongr
        _ ≤ s' * u' := by gcongr
        _ ≤ K := hsK
    · obtain ⟨a, ha⟩ := h₂
      refine ⟨a, ?_⟩
      rwa [map_mul, map_mul, mul_assoc]
    · obtain ⟨a, ha⟩ := h₁ i
      refine ⟨f (g s) * a, le_trans ?_ ha⟩
      have h₃ : f (g (s * s')) * y i.succ - f (g s) * a * x =
          f (g s) * (f (g s') * Fin.tail y i - a * x) := by
        rw [map_mul, map_mul, Fin.tail]; ring
      rw [h₃, abs_mul, abs_of_nonneg (hf.map_nonneg _), ← mul_assoc, ← map_mul, ← map_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine hf.le_iff.2 (hg.strictMono.monotone (le_trans ?_ hV))
      gcongr

end P0025
