module

public import Formalized.Common.HahnFrobenius
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.HahnSeries.Summable

/-!
# A coefficientwise operator on the Hahn field `𝔽_q((t^ℚ))`

Let `F` be a finite field with `q` elements, let `p` be its characteristic, and let `a ∈ F` be
different from `0`. The Hahn field `K = F((t^ℚ))` is `F⟦ℚ⟧` in Mathlib, and the monomial `b t ^ γ`
is `HahnSeries.single γ b`.

If `γ` is a rational number whose denominator is a power of `p`, then `a ^ γ` has a meaning in `F`,
because `x ↦ x ^ p` is a bijection of `F`. We put `χ_a(γ) = a ^ γ` for these `γ`, and `χ_a(γ) = 0`
for all other rational numbers (`P0087.chi`). The operator

`T_a (∑ h_γ t ^ γ) = ∑ χ_a(γ) h_γ t ^ γ`

(`P0087.twist`) is additive, but it is not multiplicative. It is the composition `σ ∘ π` of the two
maps that the paper uses. The map `π` omits all terms of a series except those whose exponent has a
power of `p` as denominator; it is a projection of `K` onto a subfield `K₀`. The map `σ` is the
automorphism `∑ h_γ t ^ γ ↦ ∑ a ^ γ h_γ t ^ γ` of `K₀`, which maps `t` to `a t`. We do not need this
description. We only show

* `P0087.twist_aeval_mul`: `T_a (f(b t) h) = f(a b t) T_a(h)` for all polynomials `f` over `F`;
* `P0087.twist_pow_char_pow`: `T_a (h ^ (p ^ i)) = T_a(h) ^ (p ^ i)`.

The second formula follows from the well-known formula `HahnSeries.coeff_pow_char_smul` for the
`p`-th power of a Hahn series in characteristic `p`. Together they give `P0087.twist_aevalAeval`: if
the polynomial `P ∈ F[x, w]` is a linear combination of the powers `w ^ (p ^ i)` with coefficients
in `F[x]`, then `T_a (P(b t, h)) = P(a b t, T_a(h))`.
-/

@[expose] public section

open Polynomial
open scoped HahnSeries

namespace P0087

variable {F : Type*} [Field F] [Fintype F]

/-! ### The function `χ_a` -/

open scoped Classical in
/-- The function `χ_a : ℚ → F`. If `q ^ n * γ` is an integer `m` for some `n`, where `q` is the
number of elements of `F`, then `χ_a(γ) = a ^ m`. This does not depend on `n`, because `x ^ q = x`
in `F`; see `P0087.chi_eq`. For all other `γ`, we put `χ_a(γ) = 0`. -/
noncomputable def chi (a : F) (γ : ℚ) : F :=
  if h : ∃ (m : ℤ) (n : ℕ), (Fintype.card F : ℚ) ^ n * γ = m then a ^ h.choose else 0

/-- If `q ^ n * γ` is the integer `m`, then `χ_a(γ) = a ^ m`. -/
theorem chi_eq (a : F) {γ : ℚ} {m : ℤ} {n : ℕ} (h : (Fintype.card F : ℚ) ^ n * γ = m) :
    chi a γ = a ^ m := by
  have hex : ∃ (m : ℤ) (n : ℕ), (Fintype.card F : ℚ) ^ n * γ = m := ⟨m, n, h⟩
  rw [chi, dite_eq_left hex]
  obtain ⟨n', h'⟩ := hex.choose_spec
  generalize hex.choose = m' at h' ⊢
  have key : m' * ((Fintype.card F ^ n : ℕ) : ℤ) = m * ((Fintype.card F ^ n' : ℕ) : ℤ) := by
    have : (m' : ℚ) * (Fintype.card F : ℚ) ^ n = m * (Fintype.card F : ℚ) ^ n' := by
      rw [← h, ← h']
      ring
    exact_mod_cast this
  calc a ^ m' = (a ^ m') ^ Fintype.card F ^ n := (FiniteField.pow_card_pow n _).symm
    _ = a ^ (m' * ((Fintype.card F ^ n : ℕ) : ℤ)) := by rw [zpow_mul, zpow_natCast]
    _ = a ^ (m * ((Fintype.card F ^ n' : ℕ) : ℤ)) := by rw [key]
    _ = (a ^ m) ^ Fintype.card F ^ n' := by rw [zpow_mul, zpow_natCast]
    _ = a ^ m := FiniteField.pow_card_pow n' _

theorem chi_eq_zero (a : F) {γ : ℚ}
    (h : ¬ ∃ (m : ℤ) (n : ℕ), (Fintype.card F : ℚ) ^ n * γ = m) : chi a γ = 0 :=
  dite_eq_right h

theorem chi_zero (a : F) : chi a 0 = 1 := by
  simpa using chi_eq a (γ := 0) (m := 0) (n := 0) (by simp)

/-- `χ_a(γ + 1) = χ_a(γ) a`. -/
theorem chi_add_one {a : F} (ha : a ≠ 0) (γ : ℚ) : chi a (γ + 1) = chi a γ * a := by
  by_cases h : ∃ (m : ℤ) (n : ℕ), (Fintype.card F : ℚ) ^ n * γ = m
  · obtain ⟨m, n, h⟩ := h
    rw [chi_eq a h, chi_eq a (m := m + ((Fintype.card F ^ n : ℕ) : ℤ)) (n := n)
      (by push_cast; rw [mul_add, h, mul_one]), zpow_add₀ ha, zpow_natCast,
      FiniteField.pow_card_pow]
  · rw [chi_eq_zero a h, zero_mul]
    refine chi_eq_zero a ?_
    rintro ⟨m, n, h'⟩
    exact h ⟨m - ((Fintype.card F ^ n : ℕ) : ℤ), n, by push_cast; rw [← h']; ring⟩

/-- `χ_a(p γ) = χ_a(γ) ^ p`. -/
theorem chi_char_mul (p : ℕ) [Fact p.Prime] [CharP F p] (a : F) (γ : ℚ) :
    chi a (p * γ) = chi a γ ^ p := by
  obtain ⟨e, -, he⟩ := FiniteField.card F p
  by_cases h : ∃ (m : ℤ) (n : ℕ), (Fintype.card F : ℚ) ^ n * γ = m
  · obtain ⟨m, n, h⟩ := h
    rw [chi_eq a h, chi_eq a (m := m * (p : ℤ)) (n := n) (by push_cast; rw [← h]; ring),
      zpow_mul, zpow_natCast]
  · rw [chi_eq_zero a h, zero_pow (Fact.out : p.Prime).ne_zero]
    refine chi_eq_zero a ?_
    rintro ⟨m, n, h'⟩
    have hq : (Fintype.card F : ℚ) = (p : ℚ) ^ ((e : ℕ) - 1) * p := by
      rw [he, ← pow_succ, Nat.sub_add_cancel e.pos]
      push_cast
      rfl
    refine h ⟨(p : ℤ) ^ ((e : ℕ) - 1) * m, n + 1, ?_⟩
    calc (Fintype.card F : ℚ) ^ (n + 1) * γ
        = (Fintype.card F : ℚ) ^ n * ((p : ℚ) ^ ((e : ℕ) - 1) * p) * γ := by rw [pow_succ, ← hq]
      _ = (p : ℚ) ^ ((e : ℕ) - 1) * ((Fintype.card F : ℚ) ^ n * (p * γ)) := by ring
      _ = _ := by rw [h']; push_cast; rfl

/-! ### The operator `T_a` and multiplication by polynomials in `t` -/

/-- The operator `T_a (∑ h_γ t ^ γ) = ∑ χ_a(γ) h_γ t ^ γ` on the Hahn field. It is additive, but not
multiplicative. -/
noncomputable def twist (a : F) : F⟦ℚ⟧ →+ F⟦ℚ⟧ where
  toFun h := ⟨fun γ => chi a γ * h.coeff γ,
    h.isPWO_support.mono fun _ hγ => right_ne_zero_of_mul (Function.mem_support.1 hγ)⟩
  map_zero' := by ext γ; simp
  map_add' x y := by ext γ; simp [mul_add]

theorem coeff_twist (a : F) (h : F⟦ℚ⟧) (γ : ℚ) : (twist a h).coeff γ = chi a γ * h.coeff γ := rfl

theorem twist_one (a : F) : twist a 1 = 1 := by
  ext γ
  rw [coeff_twist, HahnSeries.coeff_one]
  split_ifs with h
  · rw [h, chi_zero, one_mul]
  · rw [mul_zero]

theorem twist_C_mul (a r : F) (h : F⟦ℚ⟧) :
    twist a (HahnSeries.C r * h) = HahnSeries.C r * twist a h := by
  ext γ
  rw [coeff_twist, HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    HahnSeries.coeff_smul, coeff_twist, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem twist_single_mul {a : F} (ha : a ≠ 0) (b : F) (h : F⟦ℚ⟧) :
    twist a (HahnSeries.single (1 : ℚ) b * h) = HahnSeries.single (1 : ℚ) (a * b) * twist a h := by
  ext γ
  have h1 := chi_add_one ha (γ - 1)
  rw [sub_add_cancel] at h1
  rw [coeff_twist, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, coeff_twist, h1]
  ring

/-- `T_a (f(b t) h) = f(a b t) T_a(h)` for every polynomial `f` over `F`. -/
theorem twist_aeval_mul {a : F} (ha : a ≠ 0) (b : F) (f : F[X]) (h : F⟦ℚ⟧) :
    twist a (aeval (HahnSeries.single (1 : ℚ) b) f * h)
      = aeval (HahnSeries.single (1 : ℚ) (a * b)) f * twist a h := by
  have hn : ∀ n : ℕ, twist a (HahnSeries.single (1 : ℚ) b ^ n * h)
      = HahnSeries.single (1 : ℚ) (a * b) ^ n * twist a h := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
    | succ n ih => rw [pow_succ', mul_assoc, twist_single_mul ha, ih, pow_succ', mul_assoc]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, add_mul, map_add, hf, hg, map_add, add_mul]
  | monomial n r =>
    rw [aeval_monomial, aeval_monomial, HahnSeries.algebraMap_apply, mul_assoc, twist_C_mul, hn,
      mul_assoc]

/-- `T_a (f(b t)) = f(a b t)` for every polynomial `f` over `F`. -/
theorem twist_aeval {a : F} (ha : a ≠ 0) (b : F) (f : F[X]) :
    twist a (aeval (HahnSeries.single (1 : ℚ) b) f)
      = aeval (HahnSeries.single (1 : ℚ) (a * b)) f := by
  simpa [twist_one] using twist_aeval_mul ha b f 1

/-! ### The operator `T_a` and the Frobenius map -/

/-- The operator `T_a` commutes with the Frobenius map and its iterates. -/
theorem twist_pow_char_pow (p : ℕ) [Fact p.Prime] [CharP F p] (a : F) (h : F⟦ℚ⟧) (i : ℕ) :
    twist a (h ^ p ^ i) = twist a h ^ p ^ i := by
  have h1 : ∀ h : F⟦ℚ⟧, twist a (h ^ p) = twist a h ^ p := by
    intro h
    ext γ
    have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    obtain ⟨δ, rfl⟩ : ∃ δ : ℚ, γ = p • δ :=
      ⟨γ / p, by rw [nsmul_eq_mul, mul_div_cancel₀ γ hp]⟩
    rw [coeff_twist, HahnSeries.coeff_pow_char_smul, HahnSeries.coeff_pow_char_smul, coeff_twist,
      nsmul_eq_mul, chi_char_mul, mul_pow]
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, h1, ih, ← pow_mul]

/-- If `P ∈ F[x, w]` is a linear combination of the powers `w ^ (p ^ i)` with coefficients in
`F[x]`, then `T_a (P(b t, h)) = P(a b t, T_a(h))`. Here `aevalAeval x w P` is the value
`P(x, w)`. -/
theorem twist_aevalAeval (p : ℕ) [Fact p.Prime] [CharP F p] {a : F} (ha : a ≠ 0) (b : F)
    {P : F[X][X]} (hP : P ∈ Submodule.span F[X] (Set.range fun i : ℕ => (X : F[X][X]) ^ p ^ i))
    (h : F⟦ℚ⟧) : twist a (aevalAeval (HahnSeries.single (1 : ℚ) b) h P)
      = aevalAeval (HahnSeries.single (1 : ℚ) (a * b)) (twist a h) P := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨i, rfl⟩ := hP
    simp [twist_pow_char_pow p]
  | zero => simp
  | add P Q _ _ h1 h2 => simp only [map_add, h1, h2]
  | smul c P _ h1 =>
    rw [smul_eq_C_mul, map_mul (aevalAeval _ h), aevalAeval_C, twist_aeval_mul ha, h1,
      map_mul (aevalAeval _ (twist a h)), aevalAeval_C]

end P0087
