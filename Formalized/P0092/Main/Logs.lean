module

public import Formalized.P0092.Main.Tower
public import Formalized.P0092.Model
public import Formalized.P0092.Overspill

/-!
# P0092: the digits of a logarithm are internal

Let `𝒯` be the internal tower (`P0092.Main.exists_internal_tower`), and let `B` be the class of the
sequence `0, 1, 2, …`. Let `D` be a sequence of truth values such that `patternReal D` is the
logarithm to the base `B` of some element `y ≤ B` of the hull of the branches. We show that `D` is
*internal* (`P0092.Main.exists_internal_digits`): there is an internal relation `R` such that, for
every `m`, `R n m` holds if and only if `D m` is true, for almost all `n`.

* `P0092.Main.exists_intSeq_of_mem_hull`: up to a factor `2`, the element `y` is the class of an
  internal sequence `z`. Indeed, `y` is the value of an internal term at generators. After some
  step of the construction, this value is the same for all tuples of the stage, up to a factor `2`.
  So we may replace the generators by an internal sequence of tuples.
* Let `s` be the number that consists of the first `m + 1` digits of `patternReal D` to the base
  `4`, and let `q = 4 ^ (m + 1)`. For almost all `n`, the number `s` is the only number with
  `n ^ (16 * s) ≤ z n ^ (16 * q) * n ^ 2 < n ^ (16 * s + 16)`, and `D m` is its last digit. So `D m`
  is determined by an internal property of `n` and `m`.
-/

@[expose] public section

open Filter Finset FirstOrder.Arithmetic

namespace P0092.Main

set_option linter.concreteInstances false

/-- The real number of a pattern is at most `1 / 2`. -/
theorem patternReal_le_half (D : ℕ → Bool) : patternReal D ≤ 1 / 2 := by
  have h₁ := patternReal_succ D
  have h₂ := patternReal_le_one fun n => D (n + 1)
  have h₃ : ((D 0).toNat : ℝ) ≤ 1 := by exact_mod_cast Bool.toNat_le _
  linarith

variable [Models] {𝒯 : Tower}

/-- **Elements below `B` are internal up to a factor `2`.** Let `a ≤ B` be an element of the hull of
the branches of a tower whose terms and stages are internal. Then `a` is the class of a sequence `y`
for which there is an internal sequence `z` such that `y n ≤ 2 * z n` and `z n ≤ 2 * y n` for almost
all `n`. -/
theorem exists_intSeq_of_mem_hull (hint : ∀ t ∈ 𝒯.𝕋, IntTerm t) (hS : ∀ k, IsInternal (𝒯.S k))
    {a : HyperNat} (ha : a ∈ 𝒯.hull Set.univ) (haB : a ≤ cls fun n => n) :
    ∃ y z : ℕ → ℕ, cls y = a ∧ IntSeq z ∧ ∀ᶠ n in 𝒰, y n ≤ 2 * z n ∧ z n ≤ 2 * y n := by
  obtain ⟨t, ht, u, -, rfl⟩ := ha
  obtain ⟨k, hsep, hstep⟩ := Tower.exists_step_separated ht ht u
  -- an internal sequence of tuples
  obtain ⟨q, hq, hqΓ⟩ := Internal.exists_intFun (X := Unit)
    (R := fun n _ l => fs l ∈ (𝒯.S (k + 1)).Γ n)
    ((hS (k + 1)).Γ.comp_intFun (intFun_of_computable (by comput))) (by
      filter_upwards [(𝒯.good (k + 1)).thick.eventually_pos] with n hn _
      have hne : ((𝒯.S (k + 1)).Γ n).Nonempty := by
        by_contra h
        rw [Stage.dens, not_nonempty_iff_eq_empty.1 h] at hn
        simp at hn
      obtain ⟨x, hx⟩ := hne
      obtain ⟨l, rfl⟩ := fs_surjective x
      exact ⟨l, hx⟩)
  refine ⟨_, fun n => min (t.2 n fun l => fs (q n ()) ((u l).1 (k + 1))) n, rfl,
    ((hint t ht).apply hq fun l => (u l).1 (k + 1)).min intFun_index, ?_⟩
  filter_upwards [cls_le_cls.1 haB, Tower.tuple_mem (k + 1) u hsep, hqΓ,
    hstep.logConst (fun l => (u l).1 (k + 1)) fun l => ((u l).2 _).1] with
    n hn ⟨x, hx, hxu⟩ hqn hlog
  have h₁ := hlog x hx _ (hqn ())
  have h₂ := hlog _ (hqn ()) x hx
  have h₃ : t.2 n (fun l => x ((u l).1 (k + 1))) = 𝒯.ev t.2 u n := by simp only [hxu, Tower.ev]
  rw [h₃, min_eq_left hn] at h₁ h₂
  exact ⟨h₁, h₂⟩

omit [Models] in
/-- The number `s` that consists of the first `m + 1` digits of `patternReal D` is determined by the
powers of a number `z` that is equal to `y` up to a factor `2`, if `patternReal D` is approximately
the logarithm of `y` to the base `n`. Here `q = 4 ^ (m + 1)`. -/
theorem digit_iff {D : ℕ → Bool} {m n y z q s : ℕ} (hq : q = 4 ^ (m + 1))
    (hs : s = patternDigits D (m + 1)) (hn : 2 ^ (16 * q) ≤ n) (hyz : y ≤ 2 * z) (hzy : z ≤ 2 * y)
    (hup : y ^ (16 * q) ≤ n ^ (16 * s + 9)) (hlo : s = 0 ∨ n ^ (16 * s) ≤ y ^ (16 * q) * n) :
    (∃ s' < 4 ^ (m + 1), s' % 4 = 1 ∧ n ^ (16 * s') ≤ z ^ (16 * 4 ^ (m + 1)) * n ^ 2 ∧
      z ^ (16 * 4 ^ (m + 1)) * n ^ 2 < n ^ (16 * s' + 16)) ↔ D m = true := by
  have hq₀ : 16 * q ≠ 0 := by rw [hq]; positivity
  rw [← hq]
  have h2n : 2 ≤ n := (Nat.le_self_pow hq₀ 2).trans hn
  have hs4 : s = 4 * patternDigits D m + (D m).toNat := hs
  have hZup : z ^ (16 * q) * n ^ 2 ≤ n ^ (16 * s + 12) := calc
    z ^ (16 * q) * n ^ 2 ≤ (2 * y) ^ (16 * q) * n ^ 2 := by gcongr
    _ = 2 ^ (16 * q) * y ^ (16 * q) * n ^ 2 := by rw [mul_pow]
    _ ≤ n * n ^ (16 * s + 9) * n ^ 2 := by gcongr
    _ = n ^ (16 * s + 12) := by ring
  have hZlo : s = 0 ∨ n ^ (16 * s) ≤ z ^ (16 * q) * n ^ 2 := hlo.imp_right fun h => calc
    n ^ (16 * s) ≤ y ^ (16 * q) * n := h
    _ ≤ (2 * z) ^ (16 * q) * n := by gcongr
    _ = 2 ^ (16 * q) * z ^ (16 * q) * n := by rw [mul_pow]
    _ ≤ n * z ^ (16 * q) * n := by gcongr
    _ = z ^ (16 * q) * n ^ 2 := by ring
  constructor
  · rintro ⟨s', -, hs', h₁, h₂⟩
    have h₃ := (Nat.pow_le_pow_iff_right h2n).1 (h₁.trans hZup)
    have h₄ : s ≤ s' := by
      rcases hZlo with h | h
      · omega
      · have := (Nat.pow_lt_pow_iff_right h2n).1 (h.trans_lt h₂)
        omega
    cases hD : D m
    · rw [hD, Bool.toNat_false] at hs4
      omega
    · rfl
  · intro hD
    rw [hD, Bool.toNat_true] at hs4
    refine ⟨s, ?_, by omega, hZlo.resolve_left (by omega),
      hZup.trans_lt ((Nat.pow_lt_pow_iff_right h2n).2 (by omega))⟩
    have := (patternDigits_add D 0 (m + 1)).2
    rw [zero_add, ← hs, ← hq, patternDigits] at this
    omega

/-- **The digits of a logarithm are internal.** Let `𝒯` be a tower whose terms and stages are
internal. Suppose that `patternReal D` is the logarithm to the base `B` of an element `a ≤ B` of the
hull of the branches. Then there is an internal relation `R` such that, for every `m`, `R n m` holds
if and only if `D m` is true, for almost all `n`. -/
theorem exists_internal_digits (hint : ∀ t ∈ 𝒯.𝕋, IntTerm t) (hS : ∀ k, IsInternal (𝒯.S k))
    {D : ℕ → Bool} {a : HyperNat} (ha : a ∈ 𝒯.hull Set.univ) (haB : a ≤ cls fun n => n)
    (h : IsLog (cls fun n => n) a (patternReal D)) :
    ∃ R : ℕ → ℕ → Prop, Internal R ∧ ∀ m, ∀ᶠ n in 𝒰, (R n m ↔ D m = true) := by
  obtain ⟨y, z, rfl, hz, hyz⟩ := exists_intSeq_of_mem_hull hint hS ha haB
  refine ⟨fun n m => ∃ s < 4 ^ (m + 1), s % 4 = 1 ∧
    n ^ (16 * s) ≤ z n ^ (16 * 4 ^ (m + 1)) * n ^ 2 ∧
      z n ^ (16 * 4 ^ (m + 1)) * n ^ 2 < n ^ (16 * s + 16), ?_, fun m => ?_⟩
  · -- the relation is internal
    have h₁ : IntFun fun _ (p : ℕ × ℕ) => 4 ^ (p.1 + 1) :=
      (intFun_const 4).pow ((intFun_of_computable (by comput)).add (intFun_const 1))
    have h₂ : IntFun fun n (p : ℕ × ℕ) => z n ^ (16 * 4 ^ (p.1 + 1)) * n ^ 2 :=
      (hz.intFun.pow ((intFun_const 16).mul h₁)).mul (intFun_index.pow (intFun_const 2))
    have h₃ : IntFun fun _ (p : ℕ × ℕ) => p.2 := intFun_of_computable (by comput)
    have h₄ : IntFun fun _ (p : ℕ × ℕ) => p.2 % 4 :=
      h₃.map₂ (intFun_const 4) Primrec.nat_mod.to_comp
    have h₅ : Internal fun n (p : ℕ × ℕ) => p.2 % 4 = 1 ∧
        n ^ (16 * p.2) ≤ z n ^ (16 * 4 ^ (p.1 + 1)) * n ^ 2 ∧
          z n ^ (16 * 4 ^ (p.1 + 1)) * n ^ 2 < n ^ (16 * p.2 + 16) :=
      (h₄.eq (intFun_const 1)).and (((intFun_index.pow ((intFun_const 16).mul h₃)).le h₂).and
        (h₂.lt (intFun_index.pow (((intFun_const 16).mul h₃).add (intFun_const 16)))))
    exact (Internal.exists_lt (R := fun n m s => s % 4 = 1 ∧
      n ^ (16 * s) ≤ z n ^ (16 * 4 ^ (m + 1)) * n ^ 2 ∧
        z n ^ (16 * 4 ^ (m + 1)) * n ^ 2 < n ^ (16 * s + 16)) h₅).comp_intFun
      (intFun_id.pair ((intFun_const 4).pow (intFun_id.add (intFun_const 1))))
  · -- the relation gives the digit `D m`
    obtain ⟨q, hq⟩ : ∃ q, q = 4 ^ (m + 1) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = patternDigits D (m + 1) := ⟨_, rfl⟩
    have hq₀ : 0 < 16 * q := by rw [hq]; positivity
    have hq₁ : (0 : ℝ) < ((16 * q : ℕ) : ℝ) := by exact_mod_cast hq₀
    have hqr : (q : ℝ) * patternReal D = s + patternReal fun n => D (n + (m + 1)) := by
      rw [hq, hs, ← pow_mul_patternReal]
      push_cast
      rfl
    have h₀ := patternReal_nonneg fun n => D (n + (m + 1))
    have h₁ := patternReal_le_half fun n => D (n + (m + 1))
    have hup : ∀ᶠ n in 𝒰, y n ^ (16 * q) ≤ n ^ (16 * s + 9) := by
      have := (h.2 (16 * s + 9) (16 * q) hq₀).2 (by
        rw [lt_div_iff₀ hq₁]
        push_cast
        nlinarith)
      rwa [← cls_pow, ← cls_pow, cls_le_cls] at this
    have hlo : ∀ᶠ n in 𝒰, s = 0 ∨ n ^ (16 * s) ≤ y n ^ (16 * q) * n := by
      rcases Nat.eq_zero_or_pos s with h' | h'
      · exact Eventually.of_forall fun _ => .inl h'
      · obtain ⟨p, hp⟩ : ∃ p, 16 * s = p + 1 := ⟨16 * s - 1, by omega⟩
        have := (h.2 p (16 * q) hq₀).1 (by
          have : (16 : ℝ) * s = p + 1 := by exact_mod_cast hp
          rw [div_lt_iff₀ hq₁]
          push_cast
          nlinarith)
        rw [← cls_pow, ← cls_pow, cls_le_cls] at this
        filter_upwards [this] with n hn
        rw [hp, _root_.pow_succ]
        exact .inr (Nat.mul_le_mul_right n hn)
    filter_upwards [hyz, hup, hlo, eventually_ge (2 ^ (16 * q))] with n h₂ h₃ h₄ h₅
    exact digit_iff hq hs h₅ h₂.1 h₂.2 h₃ h₄

end P0092.Main
