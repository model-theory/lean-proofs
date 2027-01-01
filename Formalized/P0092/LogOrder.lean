module

public import Formalized.P0092.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# P0092: the order of a model determines logarithms

Let `M` and `N` be discretely ordered semirings with division with remainder, for example models of
Peano arithmetic, and let `e` be an isomorphism between the orders of `M` and `N`. It need not
respect addition and multiplication. Let `B` be a nonstandard element of `M` such that the interval
`[0, B²)` does not embed in the interval `[0, B)`. We show that the logarithms to the base `B` of
the elements `y ≤ B` depend only on the order: if `r` is the standard part of the quotient
`log (e y) / log (e B)` in `N`, then `r` is the standard part of `log y / log B` in `M`
(`P0092.IsLog.of_orderIso`).

The proof has two ideas. First, `[0, U * V)` is the lexicographic product of `[0, V)` and `[0, U)`,
by division with remainder. So an embedding of `[0, U)` in `[0, U')` gives embeddings of the
intervals below the powers of `U` in the intervals below the powers of `U'`. Second, if `[0, B²)`
does not embed in `[0, B)`, then an embedding of `[0, V)` in `[0, U)`, where `U ≤ B`, implies that
`log V ≤ log U` up to an error that is infinitesimal in comparison with `log B`
(`P0092.logLE_of_intervalEmb`). This is expressed by the relation `P0092.LogLE`.
-/

@[expose] public section

universe u v w

namespace P0092

/-! ### Embeddings of intervals -/

section IntervalEmb

/-- Every interval embeds in itself. -/
theorem IntervalEmb.refl {M : Type u} [Preorder M] (U : M) : IntervalEmb U U :=
  ⟨id, strictMono_id.strictMonoOn _, Set.mapsTo_id _⟩

/-- Embeddings of intervals can be composed. -/
theorem IntervalEmb.trans {M : Type u} {N : Type v} {K : Type w} [Preorder M] [Preorder N]
    [Preorder K] {U : M} {V : N} {W : K} (h₁ : IntervalEmb U V) (h₂ : IntervalEmb V W) :
    IntervalEmb U W := by
  obtain ⟨f, hf, hf'⟩ := h₁
  obtain ⟨g, hg, hg'⟩ := h₂
  exact ⟨g ∘ f, hg.comp hf hf', hg'.comp hf'⟩

/-- The first interval can be made shorter, and the second one can be made longer. -/
theorem IntervalEmb.mono {M : Type u} {N : Type v} [Preorder M] [Preorder N] {U U' : M} {V V' : N}
    (h : IntervalEmb U V) (hU : U' ≤ U) (hV : V ≤ V') : IntervalEmb U' V' := by
  obtain ⟨f, hf, hf'⟩ := h
  exact ⟨f, hf.mono (Set.Iio_subset_Iio hU), fun x hx => (hf' (lt_of_lt_of_le hx hU)).trans_le hV⟩

/-- An isomorphism of orders embeds the interval below `U` in the interval below `e U`. -/
theorem IntervalEmb.of_orderIso {M : Type u} {N : Type v} [Preorder M] [Preorder N] (e : M ≃o N)
    (U : M) : IntervalEmb U (e U) :=
  ⟨e, e.strictMono.strictMonoOn _, fun _ hx => e.strictMono hx⟩

variable {M : Type u} {N : Type v}
  [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [CanonicallyOrderedAdd M]
  [SuccAddOrder M]
  [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N] [CanonicallyOrderedAdd N]
  [SuccAddOrder N]

/-- The interval `[0, U * Y)` is the lexicographic product of `[0, Y)` and `[0, U)`. So embeddings
of the factors give an embedding of the product. -/
theorem IntervalEmb.mul (hM : ∀ a b : M, 0 < b → ∃ q r, a = b * q + r ∧ r < b)
    {U Y : M} {U' Y' : N} (h₁ : IntervalEmb U U') (h₂ : IntervalEmb Y Y') (hU : 0 < U) :
    IntervalEmb (U * Y) (U' * Y') := by
  obtain ⟨f₁, hf₁, hf₁'⟩ := h₁
  obtain ⟨f₂, hf₂, hf₂'⟩ := h₂
  choose q r hqr hr using fun a => hM a U hU
  have hq : ∀ x, x < U * Y → q x < Y := fun x hx =>
    lt_of_mul_lt_mul_left (lt_of_le_of_lt (le_self_add.trans_eq (hqr x).symm) hx) hU.le
  have step : ∀ {a b c d : N}, a < b → c < U' → U' * a + c < U' * b + d := by
    intro a b c d hab hc
    calc U' * a + c < U' * a + U' := by gcongr
      _ = U' * (a + 1) := by ring
      _ ≤ U' * b := by gcongr; exact Order.add_one_le_iff.2 hab
      _ ≤ U' * b + d := le_self_add
  refine ⟨fun x => U' * f₂ (q x) + f₁ (r x), fun x hx x' hx' hlt => ?_, fun x hx => ?_⟩
  · rcases lt_trichotomy (q x) (q x') with h | h | h
    · exact step (hf₂ (hq x hx) (hq x' hx') h) (hf₁' (hr x))
    · have h' : r x < r x' := by
        have := hlt
        rw [hqr x, hqr x', h] at this
        exact lt_of_add_lt_add_left this
      simp only [h]
      gcongr
      exact hf₁ (hr x) (hr x') h'
    · exfalso
      refine lt_irrefl x (hlt.trans ?_)
      calc x' = U * q x' + r x' := hqr x'
        _ < U * q x' + U := by gcongr; exact hr x'
        _ = U * (q x' + 1) := by ring
        _ ≤ U * q x := by gcongr; exact Order.add_one_le_iff.2 h
        _ ≤ U * q x + r x := le_self_add
        _ = x := (hqr x).symm
  · simpa using step (d := 0) (hf₂' (hq x hx)) (hf₁' (hr x))

/-- An embedding of intervals gives embeddings of the intervals below the powers with standard
exponents. -/
theorem IntervalEmb.pow (hM : ∀ a b : M, 0 < b → ∃ q r, a = b * q + r ∧ r < b)
    {U : M} {U' : N} (h : IntervalEmb U U') (hU : 0 < U) (p : ℕ) :
    IntervalEmb (U ^ p) (U' ^ p) := by
  induction p with
  | zero =>
    refine ⟨fun _ => 0, fun x hx y hy hxy => ?_, fun x _ => by simp⟩
    rw [pow_zero, Set.mem_Iio, Order.lt_one_iff] at hx hy
    exact absurd hxy (by rw [hx, hy]; exact lt_irrefl _)
  | succ p ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hM h (pow_pos hU p)

end IntervalEmb

/-! ### Comparison of logarithms -/

section LogLE

variable {M : Type u} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
  [CanonicallyOrderedAdd M]

/-- `LogLE B s t` says that `log s ≤ log t + ε * log B` for all standard `ε > 0`. -/
def LogLE (B s t : M) : Prop := ∀ k : ℕ, s ^ k ≤ t ^ k * B

variable {B s t s' t' : M}

/-- The logarithm is monotone. -/
theorem LogLE.of_le (hB : 1 ≤ B) (h : s ≤ t) : LogLE B s t := fun k =>
  (pow_le_pow_left₀ zero_le h k).trans (le_mul_of_one_le_right zero_le hB)

/-- The relation `LogLE` is transitive, because the errors are infinitesimal. -/
theorem LogLE.trans (h : LogLE B s t) (h' : LogLE B t s') : LogLE B s s' := fun k => by
  refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 ?_
  calc (s ^ k) ^ 2 = s ^ (k * 2) := (pow_mul _ _ _).symm
    _ ≤ t ^ (k * 2) * B := h _
    _ ≤ s' ^ (k * 2) * B * B := by gcongr; exact h' _
    _ = (s' ^ k * B) ^ 2 := by ring

/-- The logarithm of a product is the sum of the logarithms. -/
theorem LogLE.mul (h : LogLE B s t) (h' : LogLE B s' t') : LogLE B (s * s') (t * t') := fun k => by
  refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 ?_
  calc ((s * s') ^ k) ^ 2 = s ^ (k * 2) * s' ^ (k * 2) := by ring
    _ ≤ (t ^ (k * 2) * B) * (t' ^ (k * 2) * B) := by gcongr; exacts [h _, h' _]
    _ = ((t * t') ^ k * B) ^ 2 := by ring

omit [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] in
/-- Comparisons of logarithms can be multiplied by a standard number. -/
theorem LogLE.pow (h : LogLE B s t) (n : ℕ) : LogLE B (s ^ n) (t ^ n) := fun k => by
  rw [← pow_mul, ← pow_mul]
  exact h _

/-- Comparisons of logarithms can be divided by a standard number. -/
theorem LogLE.of_pow (hB : 1 ≤ B) {n : ℕ} (hn : n ≠ 0) (h : LogLE B (s ^ n) (t ^ n)) :
    LogLE B s t := fun k => by
  refine (pow_le_pow_iff_left₀ zero_le zero_le hn).1 ?_
  calc (s ^ k) ^ n = (s ^ n) ^ k := pow_right_comm _ _ _
    _ ≤ (t ^ n) ^ k * B := h k
    _ ≤ (t ^ n) ^ k * B ^ n := by gcongr; exact le_self_pow₀ hB hn
    _ = (t ^ k * B) ^ n := by rw [mul_pow, pow_right_comm]

omit [IsStrictOrderedRing M] in
/-- Standard factors do not change logarithms, if `B` is nonstandard. -/
theorem LogLE.two_mul (hB : ∀ n : ℕ, (n : M) < B) (s : M) : LogLE B (2 * s) s := fun k => by
  have h : (2 : M) ^ k ≤ B := by exact_mod_cast (hB (2 ^ k)).le
  rw [mul_pow, mul_comm]
  gcongr

end LogLE

/-! ### The first step: embeddings bound logarithms -/

section Step

variable {M : Type u} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
  [CanonicallyOrderedAdd M] [SuccAddOrder M]

/-- If `[0, B²)` does not embed in `[0, B)`, then an embedding of `[0, V)` in `[0, U)`, where
`U ≤ B`, implies that `log V ≤ log U` up to an error that is infinitesimal in comparison with
`log B`. Otherwise the interval below `B` could be enlarged by the factor `V / U` again and again,
until it is longer than `B²`. -/
theorem logLE_of_intervalEmb (hM : ∀ a b : M, 0 < b → ∃ q r, a = b * q + r ∧ r < b)
    {B U V : M} (hB : ∀ n : ℕ, (n : M) < B) (hemb : ¬ IntervalEmb (B ^ 2) B)
    (hU : 1 ≤ U) (hUB : U ≤ B) (h : IntervalEmb V U) : LogLE B V U := by
  by_contra hcon
  obtain ⟨n, hn⟩ : ∃ n : ℕ, U ^ n * B < V ^ n := by
    simpa only [LogLE, not_forall, not_le] using hcon
  have hB1 : 1 < B := by exact_mod_cast hB 1
  have hB0 : 0 < B := zero_lt_one.trans hB1
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero, pow_zero, one_mul] at hn
    exact lt_asymm hn hB1
  have hV : 0 < V := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, zero_pow hn0] at hn
    exact not_lt_zero hn
  have two_pow_le : ∀ k : ℕ, (2 : M) ^ k ≤ B := fun k => by exact_mod_cast (hB (2 ^ k)).le
  have key : ∀ j : ℕ, ∃ X : M, B ≤ X ∧ IntervalEmb X B ∧ B ^ j * B ^ n ≤ 2 ^ (n * j) * X ^ n := by
    intro j
    induction j with
    | zero => exact ⟨B, le_rfl, .refl B, by simp⟩
    | succ j ih =>
      obtain ⟨X, hBX, hXB, hX⟩ := ih
      obtain ⟨q, r, hqr, hr⟩ := hM X U (zero_lt_one.trans_le hU)
      have hq : 1 ≤ q := by
        refine Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 fun h0 => ?_)
        rw [h0, mul_zero, zero_add] at hqr
        exact lt_irrefl X ((hqr ▸ hr).trans_le (hUB.trans hBX))
      have h1 : X ≤ 2 * (U * q) := by
        calc X = U * q + r := hqr
          _ ≤ U * q + U * q := by gcongr; exact hr.le.trans (le_mul_of_one_le_right zero_le hq)
          _ = 2 * (U * q) := (two_mul _).symm
      have h2 : X ^ n * B ≤ 2 ^ n * (V * q) ^ n := by
        calc X ^ n * B ≤ (2 * (U * q)) ^ n * B := by gcongr
          _ = 2 ^ n * ((U ^ n * B) * q ^ n) := by ring
          _ ≤ 2 ^ n * (V ^ n * q ^ n) := by gcongr
          _ = 2 ^ n * (V * q) ^ n := by rw [mul_pow V]
      have h3 : X ≤ V * q := by
        refine (pow_le_pow_iff_left₀ zero_le zero_le hn0).1 (le_of_mul_le_mul_right ?_ hB0)
        calc X ^ n * B ≤ 2 ^ n * (V * q) ^ n := h2
          _ ≤ B * (V * q) ^ n := by gcongr; exact two_pow_le n
          _ = (V * q) ^ n * B := mul_comm _ _
      refine ⟨V * q, hBX.trans h3, ?_, ?_⟩
      · exact ((h.mul hM (.refl q) hV).mono le_rfl (by rw [hqr]; exact le_self_add)).trans hXB
      · calc B ^ (j + 1) * B ^ n = B ^ j * B ^ n * B := by ring
          _ ≤ 2 ^ (n * j) * X ^ n * B := by gcongr
          _ = 2 ^ (n * j) * (X ^ n * B) := mul_assoc _ _ _
          _ ≤ 2 ^ (n * j) * (2 ^ n * (V * q) ^ n) := by gcongr
          _ = 2 ^ (n * (j + 1)) * (V * q) ^ n := by ring
  obtain ⟨X, -, hXB, hX⟩ := key (2 * n)
  refine hemb (hXB.mono ?_ le_rfl)
  refine (pow_le_pow_iff_left₀ zero_le zero_le hn0).1 (le_of_mul_le_mul_right ?_ (pow_pos hB0 n))
  calc (B ^ 2) ^ n * B ^ n = B ^ (2 * n) * B ^ n := by rw [← pow_mul]
    _ ≤ 2 ^ (n * (2 * n)) * X ^ n := hX
    _ = (2 ^ (2 * n)) ^ n * X ^ n := by rw [← pow_mul, mul_comm n]
    _ ≤ B ^ n * X ^ n := by gcongr; exact two_pow_le _
    _ = X ^ n * B ^ n := mul_comm _ _

end Step

/-! ### Logarithms as real numbers -/

section IsLog

variable {M : Type u} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
  [CanonicallyOrderedAdd M] {B y y' : M} {r r' : ℝ}

/-- A rational number `p / q` strictly between two real numbers, the smaller of which is
nonnegative. -/
theorem exists_nat_div_btwn {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ p q : ℕ, 0 < q ∧ a < (p : ℝ) / q ∧ (p : ℝ) / q < b := by
  obtain ⟨x, hax, hxb⟩ := exists_rat_btwn hab
  have hx : 0 ≤ x := by exact_mod_cast (ha.trans_lt hax).le
  have h : ((x.num.toNat : ℕ) : ℝ) / (x.den : ℝ) = x := by
    have h1 : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hx)
    have h2 : ((x.num.toNat : ℕ) : ℝ) = (x.num : ℝ) := by
      exact_mod_cast congrArg (Int.cast (R := ℝ)) h1
    rw [h2]
    exact_mod_cast Rat.num_div_den x
  exact ⟨x.num.toNat, x.den, x.den_pos, by rwa [h], by rwa [h]⟩

/-- If `y ^ q ≤ B ^ p₁` and `log (B ^ p) ≤ log (y ^ n)` up to an infinitesimal error, then
`p / n ≤ p₁ / q`. -/
theorem mul_le_mul_of_logLE_left (hB : 1 < B) {p q p₁ n : ℕ} (h : y ^ q ≤ B ^ p₁)
    (h' : LogLE B (B ^ p) (y ^ n)) : p * q ≤ p₁ * n := by
  have h1 : B ^ (p * (q * 2)) ≤ B ^ (p₁ * (n * 2) + 1) := by
    calc B ^ (p * (q * 2)) = (B ^ p) ^ (q * 2) := pow_mul _ _ _
      _ ≤ (y ^ n) ^ (q * 2) * B := h' _
      _ = (y ^ q) ^ (n * 2) * B := by ring
      _ ≤ (B ^ p₁) ^ (n * 2) * B := by gcongr
      _ = B ^ (p₁ * (n * 2) + 1) := by rw [← pow_mul, pow_succ]
  have h2 := (pow_le_pow_iff_right₀ hB).1 h1
  rw [← mul_assoc, ← mul_assoc] at h2
  omega

/-- If `B ^ p₁ ≤ y ^ q` and `log (y ^ n) ≤ log (B ^ p)` up to an infinitesimal error, then
`p₁ / q ≤ p / n`. -/
theorem mul_le_mul_of_logLE_right (hB : 1 < B) {p q p₁ n : ℕ} (h : B ^ p₁ ≤ y ^ q)
    (h' : LogLE B (y ^ n) (B ^ p)) : p₁ * n ≤ p * q := by
  have h1 : B ^ (p₁ * (n * 2)) ≤ B ^ (p * (q * 2) + 1) := by
    calc B ^ (p₁ * (n * 2)) = (B ^ p₁) ^ (n * 2) := pow_mul _ _ _
      _ ≤ (y ^ q) ^ (n * 2) := by gcongr
      _ = (y ^ n) ^ (q * 2) := by ring
      _ ≤ (B ^ p) ^ (q * 2) * B := h' _
      _ = B ^ (p * (q * 2) + 1) := by rw [← pow_mul, pow_succ]
  have h2 := (pow_le_pow_iff_right₀ hB).1 h1
  rw [← mul_assoc, ← mul_assoc] at h2
  omega

/-- If `log (B ^ p) ≤ log (y ^ n)` up to an infinitesimal error, then the logarithm of `y` is at
least `p / n`. -/
theorem IsLog.div_le (hB : 1 < B) (h : IsLog B y r) {p n : ℕ} (hn : 0 < n)
    (h' : LogLE B (B ^ p) (y ^ n)) : (p : ℝ) / n ≤ r := by
  by_contra! hr
  obtain ⟨p₁, q₁, hq₁, h1, h2⟩ := exists_nat_div_btwn h.1 hr
  have h3 := mul_le_mul_of_logLE_left hB ((h.2 p₁ q₁ hq₁).2 h1) h'
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h2
  exact absurd h2 (not_lt.2 (by exact_mod_cast h3))

/-- If `log (y ^ n) ≤ log (B ^ p)` up to an infinitesimal error, then the logarithm of `y` is at
most `p / n`. -/
theorem IsLog.le_div (hB : 1 < B) (h : IsLog B y r) {p n : ℕ} (hn : 0 < n)
    (h' : LogLE B (y ^ n) (B ^ p)) : r ≤ (p : ℝ) / n := by
  by_contra! hr
  obtain ⟨p₁, q₁, hq₁, h1, h2⟩ := exists_nat_div_btwn (by positivity) hr
  have h3 := mul_le_mul_of_logLE_right hB ((h.2 p₁ q₁ hq₁).1 h2) h'
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
  exact absurd h1 (not_lt.2 (by exact_mod_cast h3))

/-- A real number is the logarithm of `y` if it can be approximated by fractions `p / n` such that
`B ^ p` and `y ^ n` have almost the same logarithm. -/
theorem isLog_of_approx (hB : 1 < B) (hr : 0 ≤ r)
    (h : ∀ n : ℕ, 0 < n → ∃ p p' : ℕ, p' ≤ p + 1 ∧ (p : ℝ) / n ≤ r ∧ r ≤ (p' : ℝ) / n ∧
      LogLE B (B ^ p) (y ^ n) ∧ LogLE B (y ^ n) (B ^ p')) : IsLog B y r := by
  refine ⟨hr, fun p₁ q₁ hq₁ => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
    obtain ⟨p, p', hp, h2, h3, h4, h5⟩ := h (m + 1) m.succ_pos
    by_contra! hlt
    have h6 := mul_le_mul_of_logLE_left hB hlt.le h4
    have h7 : (p : ℝ) / (m + 1 : ℕ) ≤ (p₁ : ℝ) / q₁ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast h6
    have h8 : (p' : ℝ) / (m + 1 : ℕ) ≤ (p : ℝ) / (m + 1 : ℕ) + 1 / (m + 1 : ℕ) := by
      rw [← add_div]
      gcongr
      exact_mod_cast hp
    push_cast at h3 h7 h8 hm
    linarith
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
    obtain ⟨p, p', hp, h2, h3, h4, h5⟩ := h (m + 1) m.succ_pos
    by_contra! hlt
    have h6 := mul_le_mul_of_logLE_right hB hlt.le h5
    have h7 : (p₁ : ℝ) / q₁ ≤ (p' : ℝ) / (m + 1 : ℕ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast h6
    have h8 : (p' : ℝ) / (m + 1 : ℕ) ≤ (p : ℝ) / (m + 1 : ℕ) + 1 / (m + 1 : ℕ) := by
      rw [← add_div]
      gcongr
      exact_mod_cast hp
    push_cast at h2 h7 h8 hm
    linarith

/-- If `y ≤ 2 * y'`, then the logarithm of `y` is at most the logarithm of `y'`. -/
theorem IsLog.le_of_le_two_mul (hB : ∀ n : ℕ, (n : M) < B) (h : IsLog B y r) (h' : IsLog B y' r')
    (hy : y ≤ 2 * y') : r ≤ r' := by
  have hB1 : 1 < B := by exact_mod_cast hB 1
  by_contra! hr
  obtain ⟨p, q, hq, h1, h2⟩ := exists_nat_div_btwn h'.1 hr
  have h3 : LogLE B y y' := (LogLE.of_le hB1.le hy).trans (.two_mul hB y')
  exact absurd h1 (not_lt.2 (h'.div_le hB1 hq
    ((LogLE.of_le hB1.le ((h.2 p q hq).1 h2)).trans (h3.pow q))))

/-- Elements that differ by at most the factor `2` have the same logarithm. In particular, the
logarithm of `y` is unique. -/
theorem IsLog.unique (hB : ∀ n : ℕ, (n : M) < B) (h : IsLog B y r) (h' : IsLog B y' r')
    (h₁ : y ≤ 2 * y') (h₂ : y' ≤ 2 * y) : r = r' :=
  le_antisymm (h.le_of_le_two_mul hB h' h₁) (h'.le_of_le_two_mul hB h h₂)

end IsLog

/-! ### Order isomorphisms preserve logarithms -/

section OrderIso

variable {M : Type u} {N : Type v}
  [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [CanonicallyOrderedAdd M]
  [SuccAddOrder M]
  [CommSemiring N] [LinearOrder N] [IsStrictOrderedRing N] [CanonicallyOrderedAdd N]
  [SuccAddOrder N]

omit [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [IsStrictOrderedRing N]
  [CanonicallyOrderedAdd N] in
/-- An isomorphism between the orders of two discretely ordered semirings respects the successor. -/
theorem orderIso_add_one (e : M ≃o N) (x : M) : e (x + 1) = e x + 1 := by
  rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one, e.map_succ]

omit [IsStrictOrderedRing M] [IsStrictOrderedRing N] in
/-- An isomorphism between the orders of two discretely ordered semirings respects the numerals. -/
theorem orderIso_natCast (e : M ≃o N) (n : ℕ) : e n = n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero]
    exact le_antisymm ((e.monotone zero_le).trans_eq (e.apply_symm_apply 0)) zero_le
  | succ n ih => rw [Nat.cast_succ, orderIso_add_one, ih, Nat.cast_succ]

/-- If `P 0` holds, then there is `p ≤ n` with `P p` such that `p = n` or `P (p + 1)` is false. -/
theorem exists_le_and_not_succ {P : ℕ → Prop} (h0 : P 0) (n : ℕ) :
    ∃ p ≤ n, P p ∧ (p = n ∨ ¬ P (p + 1)) := by
  induction n with
  | zero => exact ⟨0, le_rfl, h0, .inl rfl⟩
  | succ n ih =>
    obtain ⟨p, hp, hP, h⟩ := ih
    by_cases h' : P (p + 1)
    · obtain rfl : p = n := h.resolve_right (not_not.2 h')
      exact ⟨p + 1, le_rfl, h', .inl rfl⟩
    · exact ⟨p, hp.trans n.le_succ, hP, .inr h'⟩

/-- **The order determines logarithms.** Let `M` and `N` be discretely ordered semirings with
division with remainder, such that `N` has integer parts of `n`-th roots, for example models of
Peano arithmetic. Let `e` be an isomorphism between their orders, and let `B` be a nonstandard
element of `M` such that the interval `[0, B ^ 2)` does not embed in `[0, B)`. If `y ≤ B` and `r` is
the logarithm of `e y` to the base `e B` in `N`, then `r` is the logarithm of `y` to the base `B` in
`M`. -/
theorem IsLog.of_orderIso
    (hM : ∀ a b : M, 0 < b → ∃ q r, a = b * q + r ∧ r < b)
    (hN : ∀ a b : N, 0 < b → ∃ q r, a = b * q + r ∧ r < b)
    (hroot : ∀ (b : N) (n : ℕ), 0 < n → 1 ≤ b → ∃ d : N, d ^ n ≤ b ∧ b < (d + 1) ^ n)
    (e : M ≃o N) {B : M} (hB : ∀ n : ℕ, (n : M) < B) (hemb : ¬ IntervalEmb (B ^ 2) B)
    {y : M} (hy : y ≤ B) {r : ℝ} (h : IsLog (e B) (e y) r) : IsLog B y r := by
  have hB1 : 1 < B := by exact_mod_cast hB 1
  have hB' : ∀ n : ℕ, (n : N) < e B := fun n => by
    rw [← orderIso_natCast e n]
    exact e.strictMono (hB n)
  have hB1' : 1 < e B := by exact_mod_cast hB' 1
  have he1 : e 1 = 1 := by exact_mod_cast orderIso_natCast e 1
  rcases eq_or_ne y 0 with rfl | hy0
  · -- the element `0` has the logarithm `0` and no other
    have he0 : e 0 = 0 := by exact_mod_cast orderIso_natCast e 0
    rw [he0] at h
    obtain rfl : r = 0 := by
      refine le_antisymm (not_lt.1 fun hr => ?_) h.1
      obtain ⟨p, q, hq, h1, h2⟩ := exists_nat_div_btwn le_rfl hr
      have h3 := (h.2 p q hq).1 h2
      rw [zero_pow hq.ne'] at h3
      exact absurd h3 (not_le.2 (pow_pos (zero_lt_one.trans hB1') p))
    refine ⟨le_rfl, fun p q hq => ⟨fun h1 => absurd h1 (not_lt.2 (by positivity)), fun _ => ?_⟩⟩
    rw [zero_pow hq.ne']
    exact zero_le
  have hy1 : 1 ≤ e y := by
    rw [← he1]
    exact e.monotone (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hy0))
  refine isLog_of_approx hB1 h.1 fun n hn => ?_
  -- `e d` is the integer part of the `n`-th root of `e B`
  obtain ⟨d', hd1, hd2⟩ := hroot (e B) n hn hB1'.le
  obtain ⟨d, rfl⟩ := e.surjective d'
  have hd' : 1 ≤ e d := by
    refine Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 fun h0 => ?_)
    rw [h0, zero_add, one_pow] at hd2
    exact lt_asymm hd2 hB1'
  have hd : 1 ≤ d := by rwa [← e.le_iff_le, he1]
  have fwd (x : M) : IntervalEmb x (e x) := .of_orderIso e x
  have bwd (z : N) : IntervalEmb z (e.symm z) := .of_orderIso e.symm z
  have bwd' (x : M) (hx : 1 ≤ x) (p : ℕ) : IntervalEmb (e x ^ p) (x ^ p) := by
    have h1 := (bwd (e x)).pow hN (U := e x) ?_ p
    · rwa [e.symm_apply_apply] at h1
    · rw [← Order.one_le_iff_pos, ← he1]
      exact e.monotone hx
  -- the logarithms of `d ^ n` and `B` agree
  have hdB : LogLE B (d ^ n) B := by
    refine logLE_of_intervalEmb hM hB hemb hB1.le le_rfl ?_
    have h1 := (((fwd d).pow hM (zero_lt_one.trans_le hd) n).mono le_rfl hd1).trans (bwd (e B))
    rwa [e.symm_apply_apply] at h1
  have hBd : LogLE B B (d ^ n) := by
    have h1 : LogLE B B ((d + 1) ^ n) := by
      rcases le_total ((d + 1) ^ n) B with h1 | h1
      · refine logLE_of_intervalEmb hM hB hemb (one_le_pow₀ le_add_self) h1 ?_
        refine ((fwd B).mono le_rfl hd2.le).trans ?_
        rw [← orderIso_add_one]
        exact bwd' _ le_add_self n
      · exact .of_le hB1.le h1
    have h2 : LogLE B (d + 1) d := by
      refine (LogLE.of_le hB1.le ?_).trans (.two_mul hB d)
      rw [two_mul]
      gcongr
    exact h1.trans (h2.pow n)
  -- the same for the elements of `M` that correspond to the powers of `e d`
  have hu (p : ℕ) (hp : p ≤ n) : LogLE B (B ^ p) (e.symm (e d ^ p) ^ n) ∧
      LogLE B (e.symm (e d ^ p) ^ n) (B ^ p) := by
    have h1 : LogLE B (d ^ p) (e.symm (e d ^ p)) := by
      refine logLE_of_intervalEmb hM hB hemb ?_ ?_
        (((fwd d).pow hM (zero_lt_one.trans_le hd) p).trans (bwd _))
      · rw [e.le_symm_apply, he1]
        exact one_le_pow₀ hd'
      · rw [e.symm_apply_le]
        exact (pow_le_pow_right₀ hd' hp).trans hd1
    have h2 : LogLE B (e.symm (e d ^ p)) (d ^ p) := by
      rcases le_total (d ^ p) B with h2 | h2
      · refine logLE_of_intervalEmb hM hB hemb (one_le_pow₀ hd) h2 ?_
        refine IntervalEmb.trans ?_ (bwd' d hd p)
        simpa using fwd (e.symm (e d ^ p))
      · refine .of_le hB1.le (le_trans ?_ h2)
        rw [e.symm_apply_le]
        exact (pow_le_pow_right₀ hd' hp).trans hd1
    constructor
    · refine (hBd.pow p).trans ?_
      rw [pow_right_comm]
      exact h1.pow n
    · refine (h2.pow n).trans ?_
      rw [pow_right_comm]
      exact hdB.pow p
  -- the same in `N`
  have hBd' (p : ℕ) : LogLE (e B) (e B ^ p) ((e d ^ p) ^ n) := by
    rw [pow_right_comm]
    refine LogLE.pow ((LogLE.of_le hB1'.le hd2.le).trans (LogLE.pow ?_ n)) p
    refine (LogLE.of_le hB1'.le ?_).trans (.two_mul hB' (e d))
    rw [two_mul]
    gcongr
  obtain ⟨p, hp, hp1, hp2⟩ := exists_le_and_not_succ (P := fun p => e d ^ p ≤ e y)
    (by simpa using hy1) n
  have h1 : (p : ℝ) / n ≤ r := h.div_le hB1' hn
    ((hBd' p).trans (.of_le hB1'.le (pow_le_pow_left₀ zero_le hp1 n)))
  have h3 : LogLE B (B ^ p) (y ^ n) :=
    (hu p hp).1.trans (.of_le hB1.le (pow_le_pow_left₀ zero_le (e.symm_apply_le.2 hp1) n))
  rcases hp.eq_or_lt with rfl | hlt
  · refine ⟨p, p, p.le_succ, h1, h.le_div hB1' hn (.of_le hB1'.le ?_), h3, .of_le hB1.le ?_⟩
    · exact pow_le_pow_left₀ zero_le (e.monotone hy) p
    · exact pow_le_pow_left₀ zero_le hy p
  · have h4 : e y ≤ e d ^ (p + 1) := (not_le.1 (hp2.resolve_left hlt.ne)).le
    refine ⟨p, p + 1, le_rfl, h1, h.le_div hB1' hn (.of_le hB1'.le ?_), h3, ?_⟩
    · calc e y ^ n ≤ (e d ^ (p + 1)) ^ n := by gcongr
        _ = (e d ^ n) ^ (p + 1) := pow_right_comm _ _ _
        _ ≤ e B ^ (p + 1) := by gcongr
    · exact (LogLE.of_le hB1.le (pow_le_pow_left₀ zero_le (e.le_symm_apply.2 h4) n)).trans
        (hu (p + 1) hlt).2

end OrderIso

end P0092
