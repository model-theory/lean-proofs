module

public import Formalized.P0055.Circle
public import Formalized.P0055.SignSets
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.CountableDenseLinearOrder

/-!
# P0055: comparisons

A *comparison* is a condition on tuples `x` from `ℚ²` of one of the following two kinds. Here `ℓ`
and `ℓ₁, …, ℓₙ` are linear forms with rational coefficients, and `c, c₁, …, cₙ` are rational
numbers.

* a condition on the sign of `λ(ℓ(x))`;
* a condition on the sign of `c + c₁ θ(ℓ₁(x)) + … + cₙ θ(ℓₙ(x))`.

This file defines the Boolean combinations of comparisons (`P0055.Cmp`). It proves how comparisons
behave under linear substitutions (`P0055.Cmp.comp`), and it separates one variable `z` from the
other variables `x`: a linear form is the sum of a linear form in `x` and a multiple of `z`
(`P0055.exists_split_unit`), and there are similar results for the functions in the comparisons
(`P0055.comp_mem_ext` and `P0055.exists_pw_ext`). The elimination of the variable `z` is in
`Formalized.P0055.Elimination`.
-/

@[expose] public section

namespace P0055

section Defs

variable (ι : Type)

/-- The rational linear forms `ℓ(x) = ∑ cᵢ xᵢ`, as functions `(ι → V) → V`. -/
def Fm : Submodule ℚ ((ι → V) → V) :=
  Submodule.span ℚ (Set.range fun (i : ι) (x : ι → V) => x i)

/-- The functions `x ↦ λ(ℓ(x))` for the rational linear forms `ℓ`. -/
noncomputable def La : Submodule ℚ ((ι → V) → ℝ) := (Fm ι).map (lam.compLeft (ι → V))

/-- The rational linear combinations of the constant `1` and the functions `x ↦ θ(ℓ(x))`. -/
noncomputable def Th : Submodule ℚ ((ι → V) → ℝ) :=
  Submodule.span ℚ (insert 1 {f | ∃ ℓ ∈ Fm ι, f = fun x => th (ℓ x)})

variable {ι}

/-- The condition `P` on tuples from `V` is a Boolean combination of comparisons. -/
def Cmp (P : (ι → V) → Prop) : Prop :=
  SD ((La ι : Set ((ι → V) → ℝ)) ∪ (Th ι : Set ((ι → V) → ℝ))) P

end Defs

variable {ι ι' : Type}

theorem coord_mem_Fm (i : ι) : (fun x : ι → V => x i) ∈ Fm ι := Submodule.subset_span ⟨i, rfl⟩

theorem lam_mem_La {ℓ : (ι → V) → V} (h : ℓ ∈ Fm ι) : (fun x => lam (ℓ x)) ∈ La ι := ⟨ℓ, h, rfl⟩

theorem one_mem_Th : (1 : (ι → V) → ℝ) ∈ Th ι := Submodule.subset_span (Set.mem_insert _ _)

theorem th_mem_Th {ℓ : (ι → V) → V} (h : ℓ ∈ Fm ι) : (fun x => th (ℓ x)) ∈ Th ι :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨ℓ, h, rfl⟩)

/-! ### Linear substitution -/

section Comp

variable {σ : (ι' → V) → ι → V} (hσ : ∀ i, (fun y => σ y i) ∈ Fm ι')

include hσ

theorem comp_mem_Fm {ℓ : (ι → V) → V} (h : ℓ ∈ Fm ι) : ℓ ∘ σ ∈ Fm ι' := by
  have : Fm ι ≤ (Fm ι').comap (LinearMap.funLeft ℚ V σ) :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hσ i)
  exact this h

theorem comp_mem_La {f : (ι → V) → ℝ} (h : f ∈ La ι) : f ∘ σ ∈ La ι' := by
  obtain ⟨ℓ, hℓ, rfl⟩ := h
  exact lam_mem_La (comp_mem_Fm hσ hℓ)

theorem comp_mem_Th {f : (ι → V) → ℝ} (h : f ∈ Th ι) : f ∘ σ ∈ Th ι' := by
  have : Th ι ≤ (Th ι').comap (LinearMap.funLeft ℚ ℝ σ) := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨ℓ, hℓ, rfl⟩)
    · exact one_mem_Th
    · exact th_mem_Th (comp_mem_Fm hσ hℓ)
  exact this h

/-- Boolean combinations of comparisons are preserved under linear substitutions. -/
theorem Cmp.comp {P : (ι → V) → Prop} (h : Cmp P) : Cmp fun y => P (σ y) :=
  SD.comap h σ fun _ hg => hg.imp (comp_mem_La hσ) (comp_mem_Th hσ)

end Comp

/-! ### Linear forms in two groups of variables -/

/-- A linear form in two groups of variables is a sum of two linear forms. -/
theorem exists_split {ℓ : (ι ⊕ ι' → V) → V} (h : ℓ ∈ Fm (ι ⊕ ι')) :
    ∃ u ∈ Fm ι, ∃ v ∈ Fm ι', ∀ x y, ℓ (Sum.elim x y) = u x + v y := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i | i, rfl⟩ := hf
    · exact ⟨_, coord_mem_Fm i, 0, zero_mem _, fun x y => by simp⟩
    · exact ⟨0, zero_mem _, _, coord_mem_Fm i, fun x y => by simp⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, fun x y => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨u, hu, v, hv, h⟩ := hf
    obtain ⟨u', hu', v', hv', h'⟩ := hg
    refine ⟨_, add_mem hu hu', _, add_mem hv hv', fun x y => ?_⟩
    simp only [Pi.add_apply, h, h']
    abel
  | smul c f _ hf =>
    obtain ⟨u, hu, v, hv, h⟩ := hf
    exact ⟨_, Submodule.smul_mem _ c hu, _, Submodule.smul_mem _ c hv, fun x y => by
      simp only [Pi.smul_apply, h, smul_add]⟩

theorem exists_eq_smul {ℓ : (Unit → V) → V} (h : ℓ ∈ Fm Unit) : ∃ c : ℚ, ∀ z, ℓ z = c • z () := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, rfl⟩ := hf
    exact ⟨1, fun z => by simp⟩
  | zero => exact ⟨0, fun z => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨c, h⟩ := hf
    obtain ⟨c', h'⟩ := hg
    exact ⟨c + c', fun z => by simp only [Pi.add_apply, h, h', add_smul]⟩
  | smul c f _ hf =>
    obtain ⟨c', h⟩ := hf
    exact ⟨c * c', fun z => by simp only [Pi.smul_apply, h, mul_smul]⟩

/-- A linear form in the variables `x` and one more variable `z` is of the form `ℓ₀(x) + c z`. -/
theorem exists_split_unit {ℓ : (ι ⊕ Unit → V) → V} (h : ℓ ∈ Fm (ι ⊕ Unit)) :
    ∃ ℓ₀ ∈ Fm ι, ∃ c : ℚ, ∀ x z, ℓ (Sum.elim x fun _ => z) = ℓ₀ x + c • z := by
  obtain ⟨u, hu, v, hv, h⟩ := exists_split h
  obtain ⟨c, hc⟩ := exists_eq_smul hv
  exact ⟨u, hu, c, fun x z => by rw [h, hc]⟩

/-- Every function from `Th ι` is of the form `μ(ℓ(x))` up to rational numbers. -/
theorem exists_eq_mu_add {f : (ι → V) → ℝ} (h : f ∈ Th ι) :
    ∃ ℓ ∈ Fm ι, ∀ x, ∃ q : ℚ, f x = mu (ℓ x) + q := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain rfl | ⟨ℓ, hℓ, rfl⟩ := hf
    · exact ⟨0, zero_mem _, fun x => ⟨1, by simp⟩⟩
    · exact ⟨ℓ, hℓ, fun x => ⟨-⌊mu (ℓ x)⌋, by simp [th, Int.fract, sub_eq_add_neg]⟩⟩
  | zero => exact ⟨0, zero_mem _, fun x => ⟨0, by simp⟩⟩
  | add f g _ _ hf hg =>
    obtain ⟨ℓ, hℓ, h⟩ := hf
    obtain ⟨ℓ', hℓ', h'⟩ := hg
    refine ⟨_, add_mem hℓ hℓ', fun x => ?_⟩
    obtain ⟨q, hq⟩ := h x
    obtain ⟨q', hq'⟩ := h' x
    exact ⟨q + q', by simp only [Pi.add_apply, hq, hq', map_add]; push_cast; ring⟩
  | smul c f _ hf =>
    obtain ⟨ℓ, hℓ, h⟩ := hf
    refine ⟨_, Submodule.smul_mem _ c hℓ, fun x => ?_⟩
    obtain ⟨q, hq⟩ := h x
    exact ⟨c * q, by
      simp only [Pi.smul_apply, hq, map_smul, Rat.smul_def]; push_cast; ring⟩

/-! ### The common denominator -/

/-- The functions `(x, w) ↦ a(x) + c h(w)`, where `a` belongs to a given linear space `A` of
functions, and `c` is a rational number. -/
def Ext (A : Submodule ℚ ((ι → V) → ℝ)) (h : V → ℝ) : Submodule ℚ ((ι → V) × V → ℝ) where
  carrier := {f | ∃ a ∈ A, ∃ c : ℚ, ∀ p, f p = a p.1 + c * h p.2}
  zero_mem' := ⟨0, zero_mem _, 0, fun p => by simp⟩
  add_mem' := by
    rintro f g ⟨a, ha, c, hf⟩ ⟨a', ha', c', hg⟩
    exact ⟨a + a', add_mem ha ha', c + c', fun p => by
      simp only [Pi.add_apply, hf, hg]; push_cast; ring⟩
  smul_mem' := by
    rintro r f ⟨a, ha, c, hf⟩
    exact ⟨r • a, Submodule.smul_mem _ r ha, r * c, fun p => by
      simp only [Pi.smul_apply, hf, Rat.smul_def]; push_cast; ring⟩

theorem one_mem_Ext (h : V → ℝ) : (1 : (ι → V) × V → ℝ) ∈ Ext (Th ι) h :=
  ⟨1, one_mem_Th, 0, fun p => by simp⟩

theorem th_add_mul_mem_Ext {ℓ : (ι → V) → V} (hℓ : ℓ ∈ Fm ι) (m : ℤ) :
    (fun p : (ι → V) × V => th (ℓ p.1) + m * th p.2) ∈ Ext (Th ι) th :=
  ⟨fun x => th (ℓ x), th_mem_Th hℓ, m, fun p => by rw [Rat.cast_intCast]⟩

theorem abs_th_add_mul_le (u v : V) (m : ℤ) : |th u + m * th v| ≤ (1 + m.natAbs : ℕ) := by
  have h₁ := th_nonneg u
  have h₂ := (th_lt_one u).le
  have h₃ := th_nonneg v
  have h₄ := (th_lt_one v).le
  calc |th u + m * th v| ≤ |th u| + |(m : ℝ) * th v| := abs_add_le _ _
    _ ≤ 1 + |(m : ℝ)| := by
      rw [abs_mul, abs_of_nonneg h₁, abs_of_nonneg h₃]
      exact add_le_add h₂ (mul_le_of_le_one_right (abs_nonneg _) h₄)
    _ = ((1 + m.natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs]

/-- The case of a function `θ(ℓ₀(x) + c z)` in `P0055.exists_pw_ext`: if `N` is a multiple of the
denominator of `c`, then `c N` is an integer `m`, and `θ(ℓ₀(x) + m w)` is the fractional part of
`θ(ℓ₀(x)) + m θ(w)`. -/
theorem pw_ext_th {ℓ₀ : (ι → V) → V} (hℓ₀ : ℓ₀ ∈ Fm ι) (c : ℚ) {N : ℕ} (hN : c.den ∣ N) :
    PW (Ext (Th ι) th : Set ((ι → V) × V → ℝ)) fun p => th (ℓ₀ p.1 + c • (N : ℚ) • p.2) := by
  obtain ⟨k, rfl⟩ := hN
  have hm : c * ((c.den * k : ℕ) : ℚ) = ((c.num * k : ℤ) : ℚ) := by
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hval (p : (ι → V) × V) : th (ℓ₀ p.1 + c • ((c.den * k : ℕ) : ℚ) • p.2) =
      Int.fract (th (ℓ₀ p.1) + (c.num * k : ℤ) * th p.2) := by
    rw [smul_smul, hm, th_add_smul]
  simp only [hval]
  exact PW.fract (one_mem_Ext th) (th_add_mul_mem_Ext hℓ₀ _) _ fun p => abs_th_add_mul_le _ _ _

/-- For a function `g(x, z)` from `Th (ι ⊕ Unit)`, there is `N₀ > 0` such that for all multiples `N`
of `N₀` the function `g(x, N w)` agrees piecewise with functions of the form `e(x) + c θ(w)`. -/
theorem exists_pw_ext {g : (ι ⊕ Unit → V) → ℝ} (h : g ∈ Th (ι ⊕ Unit)) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ∣ N → PW (Ext (Th ι) th : Set ((ι → V) × V → ℝ))
      fun p => g (Sum.elim p.1 fun _ => (N : ℚ) • p.2) := by
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain rfl | ⟨ℓ, hℓ, rfl⟩ := hg
    · exact ⟨1, one_pos, fun N _ => PW.of_mem (one_mem_Ext th)⟩
    · obtain ⟨ℓ₀, hℓ₀, c, hc⟩ := exists_split_unit hℓ
      refine ⟨c.den, c.den_pos, fun N hN => ?_⟩
      simp only [hc]
      exact pw_ext_th hℓ₀ c hN
  | zero => exact ⟨1, one_pos, fun N _ => PW.of_mem (zero_mem _)⟩
  | add f g _ _ hf hg =>
    obtain ⟨N₀, h₀, h⟩ := hf
    obtain ⟨N₁, h₁, h'⟩ := hg
    exact ⟨N₀ * N₁, Nat.mul_pos h₀ h₁, fun N hN =>
      (h N (dvd_of_mul_right_dvd hN)).add (h' N (dvd_of_mul_left_dvd hN))⟩
  | smul c f _ hf =>
    obtain ⟨N₀, h₀, h⟩ := hf
    exact ⟨N₀, h₀, fun N hN => (h N hN).smul c⟩

theorem comp_mem_ext {g : (ι ⊕ Unit → V) → ℝ} (h : g ∈ La (ι ⊕ Unit)) (N : ℚ) :
    (fun p : (ι → V) × V => g (Sum.elim p.1 fun _ => N • p.2)) ∈ Ext (La ι) lam := by
  obtain ⟨ℓ, hℓ, rfl⟩ := h
  obtain ⟨ℓ₀, hℓ₀, c, hc⟩ := exists_split_unit hℓ
  refine ⟨_, lam_mem_La hℓ₀, c * N, fun p => ?_⟩
  simp only [LinearMap.compLeft_apply, Function.comp_apply, hc, map_add, map_smul, Rat.smul_def]
  push_cast
  ring

end P0055
