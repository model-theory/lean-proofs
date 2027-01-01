module

public import Formalized.P0092.Basic
public import Mathlib.Analysis.Real.Cardinality
public import PaperLib.ModelTheory.Arithmetic.Provability

/-!
# P0092: logarithms with prescribed digits

Let `M` be a model of Peano arithmetic, let `δ(x)` be a formula, and let `D : ℕ → Bool` be the
pattern of the truth values of `δ(0), δ(1), δ(2), …` in `M`. We show that for *every* nonstandard
element `B` of `M` there is some `y ≤ B` whose logarithm to the base `B` is the real number with the
digits `D 0, D 1, D 2, …` to the base `4` (`P0092.exists_isLog_patternReal`).

The proof has two steps.

* For a standard number `n`, some `y ≤ B` has the first `n` digits right: take an integral root of
  order `4 ^ n` of a suitable power of `B` (`P0092.exists_approx_digits`).
* That some `y ≤ B` has the first `k` digits right is expressed by one formula, in which `k` is a
  variable for elements of `M` (`P0092.approxLogFormula`). It speaks about two sequences with the
  entries `uᵢ` and `vᵢ` for `i ≤ k`, which are defined by recursion on `i` and coded by Gödel's
  `β`-function. For standard `i` we have `vᵢ = y ^ (4 ^ i)` and `uᵢ = B ^ s`, where the number `s`
  consists of the first `i` digits. The formula holds for all standard `k`, hence, by induction in
  `M`, also for some nonstandard `k` (`P0092.exists_nonstandard_approxLog`). The element `y` that
  belongs to this `k` has all digits right.

The formalization of Gödel's `β`-function in Peano arithmetic is taken from PaperLib.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula
open FirstOrder.Arithmetic hiding pow_succ
open FirstOrder.Arithmetic.ArithTheoryPresentation

namespace P0092

/-! ### The real number of a pattern -/

/-- The real number whose digits to the base `4` are `D 0, D 1, D 2, …`, that is, the sum of all
`4 ^ (-(j + 1))` with `D j = true`. -/
noncomputable def patternReal (D : ℕ → Bool) : ℝ := Cardinal.cantorFunction (1 / 4) D / 4

/-- The first `j` digits of `patternReal D`, read as a natural number to the base `4`. -/
def patternDigits (D : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 4 * patternDigits D j + (D j).toNat

theorem patternReal_injective : Function.Injective patternReal := fun D D' h =>
  Cardinal.cantorFunction_injective (c := 1 / 4) (by norm_num) (by norm_num) (by
    simpa [patternReal] using h)

theorem patternReal_nonneg (D : ℕ → Bool) : 0 ≤ patternReal D :=
  div_nonneg (tsum_nonneg fun _ => Cardinal.cantorFunctionAux_nonneg (by norm_num)) (by norm_num)

theorem patternReal_succ (D : ℕ → Bool) :
    4 * patternReal D = (D 0).toNat + patternReal fun n => D (n + 1) := by
  rw [patternReal, patternReal, Cardinal.cantorFunction_succ D (by norm_num) (by norm_num)]
  cases D 0 <;> simp <;> ring

theorem patternReal_le_one (D : ℕ → Bool) : patternReal D ≤ 1 := by
  have h₁ : patternReal D ≤ patternReal fun _ => true :=
    div_le_div_of_nonneg_right
      (Cardinal.cantorFunction_le (by norm_num) (by norm_num) fun _ _ => rfl) (by norm_num)
  have h₂ := patternReal_succ fun _ => true
  simp only [Bool.toNat_true, Nat.cast_one] at h₂
  linarith

theorem pow_mul_patternReal (D : ℕ → Bool) (j : ℕ) :
    4 ^ j * patternReal D = patternDigits D j + patternReal fun n => D (n + j) := by
  induction j with
  | zero => simp [patternDigits]
  | succ j ih =>
    have h := patternReal_succ fun n => D (n + j)
    simp only [zero_add] at h
    rw [pow_succ', mul_assoc, ih, mul_add, h, patternDigits]
    push_cast
    simp only [add_assoc, add_comm 1 j]

theorem patternDigits_le_pow_mul (D : ℕ → Bool) (j : ℕ) :
    (patternDigits D j : ℝ) ≤ 4 ^ j * patternReal D := by
  rw [pow_mul_patternReal]
  exact le_add_of_nonneg_right (patternReal_nonneg _)

theorem pow_mul_le_patternDigits (D : ℕ → Bool) (j : ℕ) :
    4 ^ j * patternReal D ≤ patternDigits D j + 1 := by
  rw [pow_mul_patternReal]
  exact add_le_add_right (patternReal_le_one _) _

/-- The first `j + i` digits determine a number that lies in the interval given by the first `j`. -/
theorem patternDigits_add (D : ℕ → Bool) (j i : ℕ) :
    4 ^ i * patternDigits D j ≤ patternDigits D (j + i) ∧
      patternDigits D (j + i) + 1 ≤ 4 ^ i * (patternDigits D j + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : (D (j + i)).toNat ≤ 1 := Bool.toNat_le _
    rw [← add_assoc, patternDigits, pow_succ]
    constructor <;> nlinarith [ih.1, ih.2]

/-- If `B ^ s ≤ y ^ (4 ^ j) ≤ B ^ (s + 1)` for all `j`, where `s` consists of the first `j` digits
of the real number of `D`, then this real number is the logarithm of `y` to the base `B`. -/
theorem isLog_patternReal {M : Type*} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
    [CanonicallyOrderedAdd M] {B y : M} (hB : 1 ≤ B) {D : ℕ → Bool}
    (h : ∀ j, B ^ patternDigits D j ≤ y ^ 4 ^ j ∧ y ^ 4 ^ j ≤ B ^ (patternDigits D j + 1)) :
    IsLog B y (patternReal D) := by
  -- a power of `4` that is larger than a given positive real number
  have harch : ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, 1 < 4 ^ j * ε := fun ε hε => by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 4)
    exact ⟨j, by rwa [div_lt_iff₀ hε] at hj⟩
  refine ⟨patternReal_nonneg D, fun p q hq => ⟨fun hpq => ?_, fun hpq => ?_⟩⟩
  · have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
    rw [div_lt_iff₀ hq'] at hpq
    obtain ⟨j, hj⟩ := harch _ (div_pos (sub_pos.2 hpq) hq')
    have h₁ : p * 4 ^ j ≤ patternDigits D j * q := by
      have h₂ := pow_mul_le_patternDigits D j
      have h₃ : (q : ℝ) < 4 ^ j * (patternReal D * q - p) := by
        rwa [← mul_div_assoc, one_lt_div hq'] at hj
      have h₄ : (p * 4 ^ j : ℝ) ≤ patternDigits D j * q := by nlinarith
      exact_mod_cast h₄
    refine (pow_le_pow_iff_left₀ zero_le zero_le (pow_ne_zero j four_ne_zero)).1 ?_
    calc (B ^ p) ^ 4 ^ j = B ^ (p * 4 ^ j) := (pow_mul _ _ _).symm
      _ ≤ B ^ (patternDigits D j * q) := pow_le_pow_right₀ hB h₁
      _ = (B ^ patternDigits D j) ^ q := pow_mul _ _ _
      _ ≤ (y ^ 4 ^ j) ^ q := pow_le_pow_left₀ zero_le (h j).1 q
      _ = (y ^ q) ^ 4 ^ j := pow_right_comm _ _ _
  · have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
    rw [lt_div_iff₀ hq'] at hpq
    obtain ⟨j, hj⟩ := harch _ (div_pos (sub_pos.2 hpq) hq')
    have h₁ : (patternDigits D j + 1) * q ≤ p * 4 ^ j := by
      have h₂ := patternDigits_le_pow_mul D j
      have h₃ : (q : ℝ) < 4 ^ j * (p - patternReal D * q) := by
        rwa [← mul_div_assoc, one_lt_div hq'] at hj
      have h₄ : ((patternDigits D j + 1) * q : ℝ) ≤ p * 4 ^ j := by nlinarith
      exact_mod_cast h₄
    refine (pow_le_pow_iff_left₀ zero_le zero_le (pow_ne_zero j four_ne_zero)).1 ?_
    calc (y ^ q) ^ 4 ^ j = (y ^ 4 ^ j) ^ q := pow_right_comm _ _ _
      _ ≤ (B ^ (patternDigits D j + 1)) ^ q := pow_le_pow_left₀ zero_le (h j).2 q
      _ = B ^ ((patternDigits D j + 1) * q) := (pow_mul _ _ _).symm
      _ ≤ B ^ (p * 4 ^ j) := pow_le_pow_right₀ hB h₁
      _ = (B ^ p) ^ 4 ^ j := pow_mul _ _ _

/-! ### Roots and codes of finite sequences -/

section Models

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]

/-- In a model of Peano arithmetic, every element `b` has an integral `n`-th root `d`, for every
standard number `n > 0`. -/
theorem exists_integralRoot {n : ℕ} (hn : 0 < n) (b : M) :
    ∃ d : M, d ^ n ≤ b ∧ b < (d + 1) ^ n := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let φ : Lₐ.BoundedFormula Empty 1 :=
    ∃' (Term.le (&1 ^ n) &0 ⊓ Term.lt &0 ((&1 + 1) ^ n))
  have hφ : ∀ b : M, φ.Realize Empty.elim (Fin.snoc ![] b) ↔
      ∃ d : M, d ^ n ≤ b ∧ b < (d + 1) ^ n := fun b => by
    rw [show Fin.snoc ![] b = ![b] from fin_snoc_default1 b]
    simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, fin_snoc_1,
      Term.realize_le, Term.realize_lt, realize_pow, realize_add, realize_one, realize_bvar_M]
    rfl
  refine (hφ b).1 (pa_induction φ ![] ((hφ 0).2 ⟨0, (zero_pow hn.ne').le, by simp⟩)
    (fun b hb => (hφ _).2 ?_) b)
  obtain ⟨d, hd, hd'⟩ := (hφ b).1 hb
  rcases lt_or_ge (b + 1) ((d + 1) ^ n) with h | h
  · exact ⟨d, hd.trans (le_add_of_nonneg_right zero_le_one), h⟩
  · exact ⟨d + 1, h, (Order.add_one_le_iff.2 hd').trans_lt
      (pow_lt_pow_left₀ (lt_add_one _) zero_le hn.ne')⟩

/-- The entry number `i` of the sequence with the code `c` is `r`. The coding is that by Gödel's
`β`-function. -/
def CodedEntry (c i r : M) : Prop := betaFormula.Realize Empty.elim ![c, i, r]

/-- A sequence with a code has only one entry with a given number. -/
theorem CodedEntry.unique {c i r r' : M} (h : CodedEntry c i r) (h' : CodedEntry c i r') : r = r' :=
  unique_eq_of_existsUnique (existsUnique_betaFormula_of_models_peanoTheory c i) h h'

/-- Every sequence of standard finite length has a code. -/
theorem exists_codedEntry (f : ℕ → M) (n : ℕ) : ∃ c : M, ∀ j ≤ n, CodedEntry c j (f j) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  induction n with
  | zero =>
    obtain ⟨c, hc⟩ := exists_betaFormula_base_of_models_peanoTheory (f 0)
    exact ⟨c, fun j hj => by obtain rfl := Nat.le_zero.1 hj; simpa [CodedEntry] using hc⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', h₁, h₂⟩ :=
      exists_betaFormula_extend_of_models_peanoTheory c ((n + 1 : ℕ) : M) (f (n + 1))
    refine ⟨c', fun j hj => ?_⟩
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact (h₁ j (Nat.cast_lt.2 h) _).2 (hc j (Nat.lt_succ_iff.1 h))
    · obtain rfl := le_antisymm hj h
      exact h₂

/-! ### A logarithm with given digits -/

/-- Codes `c` and `c'` of two sequences `u₀, u₁, …` and `v₀, v₁, …` such that `u₀ = 1` and
`v₀ = y ≤ B`, and for all `i ≤ k`: `uᵢ ≤ vᵢ ≤ uᵢ B`, `vᵢ₊₁ = vᵢ ^ 4`, and `uᵢ₊₁` is `uᵢ ^ 4 * B` if
`δ(i)` holds and `uᵢ ^ 4` otherwise. For a standard number `i` this means that `vᵢ = y ^ (4 ^ i)`
and `uᵢ = B ^ s`, where `s` is the number with the digits `δ(0), …, δ(i - 1)` to the base `4`. -/
def ApproxLog (δ : Lₐ.BoundedFormula Empty 1) (B k : M) : Prop :=
  ∃ y c c' : M, y ≤ B ∧ CodedEntry c 0 1 ∧ CodedEntry c' 0 y ∧ ∀ i ≤ k, ∃ u v : M,
    CodedEntry c i u ∧ CodedEntry c' i v ∧ u ≤ v ∧ v ≤ u * B ∧ CodedEntry c' (i + 1) (v ^ 4) ∧
      (δ.Realize Empty.elim ![i] ∧ CodedEntry c (i + 1) (u ^ 4 * B) ∨
        ¬ δ.Realize Empty.elim ![i] ∧ CodedEntry c (i + 1) (u ^ 4))

/-- The formula that defines `ApproxLog δ B k`, with the variables `B` and `k`. -/
def approxLogFormula (δ : Lₐ.BoundedFormula Empty 1) : Lₐ.BoundedFormula Empty 2 :=
  ∃' ∃' ∃' (Term.le &2 &0 ⊓ (betaFormula.substBound ![&3, 0, 1] ⊓
    (betaFormula.substBound ![&4, 0, &2] ⊓ ∀' (Term.le &5 &1 ⟹ ∃' ∃'
      (betaFormula.substBound ![&3, &5, &6] ⊓ (betaFormula.substBound ![&4, &5, &7] ⊓
        (Term.le &6 &7 ⊓ (Term.le &7 (&6 * &0) ⊓ (betaFormula.substBound ![&4, &5 + 1, &7 ^ 4] ⊓
          ((δ.substBound ![&5] ⊓ betaFormula.substBound ![&3, &5 + 1, &6 ^ 4 * &0]) ⊔
            (∼(δ.substBound ![&5]) ⊓ betaFormula.substBound ![&3, &5 + 1, &6 ^ 4])))))))))))

omit [M ⊨ peanoTheory] in
theorem realize_approxLogFormula {δ : Lₐ.BoundedFormula Empty 1} {B k : M} :
    (approxLogFormula δ).Realize Empty.elim ![B, k] ↔ ApproxLog δ B k := by
  simp only [approxLogFormula, ApproxLog, CodedEntry, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_not,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, fin_snoc_2, fin_snoc_3, fin_snoc_4,
    fin_snoc_5, fin_snoc_6, fin_snoc_7, realize_subst1_M, realize_subst3_M, Term.realize_le,
    realize_pow, realize_add, realize_mul, realize_zero, realize_one, realize_bvar_M]
  rfl

variable {δ : Lₐ.BoundedFormula Empty 1} {D : ℕ → Bool} {B : M}

/-- For every standard number `n` there is an element `y` whose logarithm to the base `B` agrees
with the real number of the pattern `D` up to `n` digits, if `B` is nonstandard. -/
theorem exists_approx_digits (D : ℕ → Bool) (hB : ∀ n : ℕ, (n : M) < B) (n : ℕ) :
    ∃ y ≤ B, ∀ j ≤ n,
      B ^ patternDigits D j ≤ y ^ 4 ^ j ∧ y ^ 4 ^ j ≤ B ^ (patternDigits D j + 1) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hB₀ : 0 < B := by simpa using hB 0
  have hB₁ : 1 ≤ B := by simpa using (hB 1).le
  obtain ⟨y, hy, hy'⟩ := exists_integralRoot (pow_pos four_pos n) (B ^ (patternDigits D n + 1))
  have hy₁ : 1 ≤ y := by
    by_contra h
    obtain rfl : y = 0 := Order.lt_one_iff.1 (not_le.1 h)
    rw [zero_add, one_pow] at hy'
    exact hy'.not_ge (one_le_pow₀ hB₁)
  -- `B ^ s ≤ y ^ (4 ^ n)`, since `(y + 1) ^ (4 ^ n) ≤ 2 ^ (4 ^ n) * y ^ (4 ^ n)`
  have hlow : B ^ patternDigits D n ≤ y ^ 4 ^ n := by
    refine le_of_mul_le_mul_right (a := B) ?_ hB₀
    calc B ^ patternDigits D n * B = B ^ (patternDigits D n + 1) := (pow_succ _ _).symm
      _ ≤ (y + 1) ^ 4 ^ n := hy'.le
      _ ≤ (2 * y) ^ 4 ^ n := pow_le_pow_left₀ zero_le (by rw [two_mul]; gcongr) _
      _ = y ^ 4 ^ n * ((2 ^ 4 ^ n : ℕ) : M) := by rw [mul_pow, mul_comm]; push_cast; rfl
      _ ≤ y ^ 4 ^ n * B := mul_le_mul_of_nonneg_left (hB _).le zero_le
  have key : ∀ j ≤ n,
      B ^ patternDigits D j ≤ y ^ 4 ^ j ∧ y ^ 4 ^ j ≤ B ^ (patternDigits D j + 1) := by
    intro j hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨h₁, h₂⟩ := patternDigits_add D j i
    have h4 : 4 ^ i ≠ 0 := pow_ne_zero i four_ne_zero
    constructor
    · refine (pow_le_pow_iff_left₀ zero_le zero_le h4).1 ?_
      rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm]
      exact (pow_le_pow_right₀ hB₁ h₁).trans hlow
    · refine (pow_le_pow_iff_left₀ zero_le zero_le h4).1 ?_
      rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm (patternDigits D j + 1)]
      exact hy.trans (pow_le_pow_right₀ hB₁ h₂)
  exact ⟨y, by simpa [patternDigits] using (key 0 (Nat.zero_le n)).2, key⟩

/-- If `B` is nonstandard, then `ApproxLog δ B n` holds for every standard number `n`. -/
theorem approxLog_natCast (hD : ∀ m : ℕ, δ.Realize Empty.elim ![(m : M)] ↔ D m = true)
    (hB : ∀ n : ℕ, (n : M) < B) (n : ℕ) : ApproxLog δ B n := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨y, hy, h⟩ := exists_approx_digits D hB n
  obtain ⟨c, hc⟩ := exists_codedEntry (fun j => B ^ patternDigits D j) (n + 1)
  obtain ⟨c', hc'⟩ := exists_codedEntry (fun j => y ^ 4 ^ j) (n + 1)
  refine ⟨y, c, c', hy, by simpa [patternDigits] using hc 0 (Nat.zero_le _),
    by simpa using hc' 0 (Nat.zero_le _), fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ := mem_range_natCast_of_le_natCast hi
  have hj : j ≤ n := Nat.cast_le.1 hi
  refine ⟨B ^ patternDigits D j, y ^ 4 ^ j, hc j (by omega), hc' j (by omega), (h j hj).1,
    ?_, ?_, ?_⟩
  · rw [← pow_succ]
    exact (h j hj).2
  · have := hc' (j + 1) (by omega)
    rwa [pow_succ, pow_mul, Nat.cast_add, Nat.cast_one] at this
  · have := hc (j + 1) (by omega)
    rw [patternDigits, Nat.cast_add, Nat.cast_one] at this
    cases hj' : D j
    · refine .inr ⟨fun h => by simp [(hD j).1 h] at hj', ?_⟩
      rwa [hj', Bool.toNat_false, add_zero, mul_comm, pow_mul] at this
    · refine .inl ⟨(hD j).2 hj', ?_⟩
      rwa [hj', Bool.toNat_true, pow_succ, mul_comm 4, pow_mul] at this

/-- **Overspill.** If `B` is nonstandard, then `ApproxLog δ B k` holds for some nonstandard `k`. -/
theorem exists_nonstandard_approxLog (hD : ∀ m : ℕ, δ.Realize Empty.elim ![(m : M)] ↔ D m = true)
    (hB : ∀ n : ℕ, (n : M) < B) : ∃ k : M, (∀ n : ℕ, (n : M) < k) ∧ ApproxLog δ B k := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  by_contra! h
  have hall : ∀ k : M, ApproxLog δ B k := fun k => by
    rw [← realize_approxLogFormula, ← fin_snoc_1]
    refine pa_induction _ ![B] ?_ (fun x hx => ?_) k
    · rw [fin_snoc_1, realize_approxLogFormula]
      simpa using approxLog_natCast hD hB 0
    · rw [fin_snoc_1, realize_approxLogFormula] at hx ⊢
      by_cases hx' : x ∈ Set.range ((↑) : ℕ → M)
      · obtain ⟨n, rfl⟩ := hx'
        simpa using approxLog_natCast hD hB (n + 1)
      · exact absurd hx (h x fun n => natCast_lt_of_notMem_range hx' n)
  exact h B hB (hall B)

/-- Let `D` be the pattern of the truth values of `δ(0), δ(1), …` in a model of Peano arithmetic,
and let `B` be a nonstandard element of this model. Then some `y ≤ B` has the logarithm
`patternReal D` to the base `B`. -/
theorem exists_isLog_patternReal (hD : ∀ m : ℕ, δ.Realize Empty.elim ![(m : M)] ↔ D m = true)
    (hB : ∀ n : ℕ, (n : M) < B) : ∃ y ≤ B, IsLog B y (patternReal D) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨k, hk, y, c, c', hy, hc₀, hc'₀, h⟩ := exists_nonstandard_approxLog hD hB
  have key : ∀ j : ℕ, CodedEntry c j (B ^ patternDigits D j) ∧ CodedEntry c' j (y ^ 4 ^ j) := by
    intro j
    induction j with
    | zero => simpa [patternDigits] using ⟨hc₀, hc'₀⟩
    | succ j ih =>
      obtain ⟨u, v, hu, hv, -, -, hv', hu'⟩ := h j (hk j).le
      obtain rfl := hu.unique ih.1
      obtain rfl := hv.unique ih.2
      rw [Nat.cast_add, Nat.cast_one, pow_succ 4, pow_mul, patternDigits]
      refine ⟨?_, hv'⟩
      rcases hu' with ⟨hj, hu'⟩ | ⟨hj, hu'⟩
      · rwa [(hD j).1 hj, Bool.toNat_true, pow_succ, mul_comm 4, pow_mul]
      · rwa [Bool.eq_false_iff.2 (mt (hD j).2 hj), Bool.toNat_false, add_zero, mul_comm, pow_mul]
  refine ⟨y, hy, isLog_patternReal (by simpa using (hB 1).le) fun j => ?_⟩
  obtain ⟨u, v, hu, hv, huv, hvu, -⟩ := h j (hk j).le
  obtain rfl := hu.unique (key j).1
  obtain rfl := hv.unique (key j).2
  exact ⟨huv, by rwa [pow_succ]⟩

end Models

end P0092
