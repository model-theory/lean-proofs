module

public import Formalized.P0025.Sentences.Bounded
public import Formalized.P0025.SlowFunction.Index
public import Formalized.P0025.SlowFunction.Points

/-!
# P0025: a slowly growing function with a bounded existential graph

`P0025.exists_slow_function_bdioph`: there are a real number `γ > 0` and a function `g` on `ℕ` such
that the relation `u = g(x)` is bounded Diophantine, and `g(x)` differs from `γ √(log x)` by a
bounded amount.

Let `u n` be the numerators of `P0025.Curve.exists_numerators`, and let `k` be the number of the
point `(1, 1)`. For large `x` there are exactly `k` pairs `(u n, u (n + k))` with
`u n ≤ x < u (n + k)`, and they belong to `k` successive numbers `n`. So the first of these pairs is
found by an existential formula that asks for `k` different pairs. Let `a` be the integer part of
the quotient `u (n + k) / u n` for the first pair. Then `g(x)` is the index of the last solution
`(s, t)` of the Pell equation `s² - (a² - 1) t² = 1` with `s ≤ x`.
-/

@[expose] public section

namespace P0025

namespace Curve

/-! ### The windows -/

/-- The numbers `U` and `U'` are the numerators of two points `Q` and `Q + (1, 1)` of the curve, and
`U ≤ x < U'`. -/
def IsPair (x U U' : ℕ) : Prop := U ≤ x ∧ x < U' ∧ ∃ B C B', IsStep U B C U' B'

theorem IsPair.isWindow {x U U' a : ℕ} (h : IsPair x U U') (h₁ : a * U ≤ U')
    (h₂ : U' < (a + 1) * U) : ∃ B C B', IsWindow x a U B C U' B' :=
  have ⟨h₃, h₄, B, C, B', h₅⟩ := h
  ⟨B, C, B', h₅, h₃, h₄, h₁, h₂⟩

theorem IsPair.exists_quotient {x U U' : ℕ} (h : IsPair x U U') : ∃ a, a * U ≤ U' ∧
    U' < (a + 1) * U := by
  obtain ⟨_, _, B, C, B', h₅⟩ := h
  exact ⟨U' / U, Nat.div_mul_le_self _ _, by
    have := Nat.lt_mul_div_succ U' h₅.1.1
    rwa [mul_comm]⟩

/-- The relation `P0025.Curve.IsPair` is bounded Diophantine for large `x`. -/
theorem exists_bdioph_isPair : ∃ X₀ : ℕ, 0 < X₀ ∧ ∀ X ≥ X₀,
    BDioph {v : Fin 3 → ℕ | X ≤ v 0 ∧ IsPair (v 0) (v 1) (v 2)} ∧
    ∀ {x a U U' : ℕ}, X ≤ x → IsPair x U U' → a * U ≤ U' → U' < (a + 1) * U →
      U' ≤ x ^ 2 ∧ 1 < a ∧ ∀ l, a ^ l ≤ x → l + 1 < a := by
  obtain ⟨D, X₀, hX₀, h₁, -⟩ := exists_window
  refine ⟨X₀, hX₀, fun X hX => ⟨?_, ?_⟩⟩
  · refine (BDioph.exists (α := Fin 3) (β := Fin 4) (R := fun v w => X ≤ v 0 ∧ v 1 ≤ v 0 ∧
      v 0 < v 2 ∧ IsStep (v 1) (w 0) ((w 1 : ℤ) - w 2) (v 2) (w 3)) ?_ 10 2
        fun v w ⟨hx, hU, hU', hW⟩ => ?_).congr fun v => ?_
    · have h₂ := bdioph_isStep.reindex (γ := Fin 3 ⊕ Fin 4)
        ![.inl 1, .inr 0, .inr 1, .inr 2, .inl 2, .inr 3]
      exact BDioph.and (by bdioph) (BDioph.and (by bdioph) (BDioph.and (by bdioph) h₂))
    · obtain ⟨a, ha, ha'⟩ := IsPair.exists_quotient ⟨hU, hU', _, _, _, hW⟩
      obtain ⟨hB, hU'', hB', -, -⟩ := h₁ (hX.le.trans hx) ⟨hW, hU, hU', ha, ha'⟩
      have hC := abs_le_of_isStep hW hU hB
      have hx' : v 0 ≤ v 0 ^ 2 := Nat.le_self_pow two_ne_zero _
      have hb : 10 * v 0 ^ 2 ≤ polyBound 10 2 v := by
        refine Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left ?_ 2)
        have := Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ (0 : Fin 3))
        omega
      obtain ⟨c, hc'⟩ : ∃ c : ℤ, (w 1 : ℤ) - w 2 = c := ⟨_, rfl⟩
      rw [hc'] at hC
      have hC' : |c| ≤ ((10 * v 0 ^ 2 : ℕ) : ℤ) := by exact_mod_cast hC
      obtain ⟨hC₁, hC₂⟩ := abs_le.1 hC'
      refine ⟨![w 0, c.toNat, (-c).toNat, w 3], fun j => ?_, hx, hU, hU', ?_⟩
      · refine le_trans ?_ hb
        generalize v 0 ^ 2 = y at *
        fin_cases j
        · change w 0 ≤ _; omega
        · change c.toNat ≤ _; omega
        · change (-c).toNat ≤ _; omega
        · change w 3 ≤ _; omega
      · change IsStep (v 1) (w 0) ((c.toNat : ℤ) - ((-c).toNat : ℤ)) (v 2) (w 3)
        rwa [show (c.toNat : ℤ) - ((-c).toNat : ℤ) = c by omega, ← hc']
    · constructor
      · rintro ⟨w, hx, hU, hU', hW⟩
        exact ⟨hx, hU, hU', _, _, _, hW⟩
      · rintro ⟨hx, hU, hU', B, C, B', hW⟩
        refine ⟨![B, C.toNat, (-C).toNat, B'], hx, hU, hU', ?_⟩
        change IsStep (v 1) B ((C.toNat : ℤ) - ((-C).toNat : ℤ)) (v 2) B'
        rwa [show (C.toNat : ℤ) - ((-C).toNat : ℤ) = C by omega]
  · intro x a U U' hx hP ha ha'
    obtain ⟨B, C, B', hW⟩ := hP.isWindow ha ha'
    obtain ⟨-, h₂, -, h₃, -⟩ := h₁ (hX.le.trans hx) hW
    exact ⟨h₂, by simpa using h₃ 0 (by simp; omega), h₃⟩

theorem le_of_le_of_forall_lt {u : ℕ → ℕ} {N : ℕ} (hu : ∀ n, N ≤ n → u n < u (n + 1)) {m n : ℕ}
    (hm : N ≤ m) (hmn : m ≤ n) : u m ≤ u n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (hu n (hm.trans hn)).le

/-- Let `u` be strictly increasing from `N` on, and let `x ≥ u (N + k)`. Then the numbers `n ≥ N`
with `u n ≤ x < u (n + k)` are `k` successive numbers. -/
theorem exists_first {u : ℕ → ℕ} {N k x : ℕ} (hk : 0 < k) (hu : ∀ n, N ≤ n → u n < u (n + 1))
    (hx : u (N + k) ≤ x) : ∃ n₀, N < n₀ ∧ ∀ n, N ≤ n →
      (u n ≤ x ∧ x < u (n + k) ↔ n₀ ≤ n ∧ n < n₀ + k) := by
  have hle : ∀ m n, N ≤ m → m ≤ n → u m ≤ u n := fun m n => le_of_le_of_forall_lt hu
  have hge : ∀ n, n ≤ u (N + n) := fun n => by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hu _ (by omega)))
  have hex : ∃ n, N ≤ n ∧ x < u (n + k) := by
    refine ⟨N + (x + 1), by omega, ?_⟩
    have h₁ := hge (x + 1 + k)
    rw [show N + (x + 1) + k = N + (x + 1 + k) by omega]
    omega
  classical
  obtain ⟨h₁, h₂⟩ := Nat.find_spec hex
  have h₃ : ∀ m, m < Nat.find hex → ¬ (N ≤ m ∧ x < u (m + k)) := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = n₀ at *
  have h₄ : N < n₀ := by
    refine lt_of_le_of_ne h₁ fun h => ?_
    subst h
    omega
  refine ⟨n₀, h₄, fun n hn => ⟨fun ⟨h₅, h₆⟩ => ⟨?_, ?_⟩, fun ⟨h₅, h₆⟩ => ⟨?_, ?_⟩⟩⟩
  · by_contra! h
    exact h₃ n h ⟨hn, h₆⟩
  · by_contra! h
    exact (h₂.trans_le (hle _ _ (by omega) h)).not_ge h₅
  · have h₇ := h₃ (n₀ - 1) (by omega)
    push Not at h₇
    exact (hle _ _ hn (by omega)).trans (h₇ (by omega))
  · exact h₂.trans_le (hle _ _ (by omega) (by omega))

/-- The numbers that are used to find `m = g(x)`: there are `k` pairs `(Uᵢ, Uᵢ')` as in
`P0025.Curve.IsPair` with `U₀ < U₁ < …`, the number `a` is the integer part of `U₀' / U₀`, and `m`
is the index of the last solution of the Pell equation up to `x`. -/
def IsValue {k : ℕ} (hk : 0 < k) (x m : ℕ) (w : (Fin k ⊕ Fin k) ⊕ Fin 4 → ℕ) : Prop :=
  (∀ i, IsPair x (w (.inl (.inl i))) (w (.inl (.inr i)))) ∧
  (∀ i j, i < j → w (.inl (.inl i)) < w (.inl (.inl j))) ∧
  w (.inr 0) * w (.inl (.inl ⟨0, hk⟩)) ≤ w (.inl (.inr ⟨0, hk⟩)) ∧
  w (.inl (.inr ⟨0, hk⟩)) < (w (.inr 0) + 1) * w (.inl (.inl ⟨0, hk⟩)) ∧
  IsIndex x m (w (.inr 0)) (w (.inr 1)) (w (.inr 2)) (w (.inr 3))

/-- The relation "there are such numbers" is bounded Diophantine. -/
theorem bdioph_isValue {k : ℕ} (hk : 0 < k) {X : ℕ}
    (h₁ : BDioph {v : Fin 3 → ℕ | X ≤ v 0 ∧ IsPair (v 0) (v 1) (v 2)})
    (h₂ : ∀ {x a U U' : ℕ}, X ≤ x → IsPair x U U' → a * U ≤ U' → U' < (a + 1) * U → U' ≤ x ^ 2) :
    BDioph {v : Fin 2 → ℕ | X ≤ v 0 ∧ ∃ w, IsValue hk (v 0) (v 1) w} := by
  refine (BDioph.exists (β := (Fin k ⊕ Fin k) ⊕ Fin 4)
    (R := fun v w => X ≤ v 0 ∧ IsValue hk (v 0) (v 1) w) ?_ 1 2 fun v w h => ⟨w, ?_, h⟩).congr
      fun v => ⟨fun ⟨w, h, h'⟩ => ⟨h, w, h'⟩, fun ⟨h, w, h'⟩ => ⟨w, h, h'⟩⟩
  · have h₃ (i : Fin k) := h₁.reindex (γ := Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ Fin 4))
      ![.inl 0, .inr (.inl (.inl i)), .inr (.inl (.inr i))]
    have h₄ (i j : Fin k) : BDioph {u : Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ Fin 4) → ℕ |
        i < j → u (.inr (.inl (.inl i))) < u (.inr (.inl (.inl j)))} := by
      by_cases h : i < j
      · simp only [h, forall_const]
        bdioph
      · simp only [h, false_imp_iff]
        exact (BDioph.eq_zero 0).congr fun v => iff_of_true rfl trivial
    have h₅ := bdioph_isIndex.reindex (γ := Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ Fin 4))
      ![.inl 0, .inl 1, .inr (.inr 0), .inr (.inr 1), .inr (.inr 2), .inr (.inr 3)]
    have h₆ : BDioph {u : Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ Fin 4) → ℕ |
        X ≤ u (.inl 0)} := by bdioph
    have h₇ : BDioph {u : Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ Fin 4) → ℕ |
        u (.inr (.inr 0)) * u (.inr (.inl (.inl ⟨0, hk⟩))) ≤ u (.inr (.inl (.inr ⟨0, hk⟩)))} := by
      bdioph
    have h₈ : BDioph {u : Fin 2 ⊕ ((Fin k ⊕ Fin k) ⊕ Fin 4) → ℕ |
        u (.inr (.inl (.inr ⟨0, hk⟩))) <
          (u (.inr (.inr 0)) + 1) * u (.inr (.inl (.inl ⟨0, hk⟩)))} := by
      bdioph
    refine (h₆.and ((BDioph.forall h₃).and ((BDioph.forall fun i => BDioph.forall fun j =>
      h₄ i j).and (h₇.and (h₈.and h₅))))).congr fun u => ?_
    exact ⟨fun ⟨a, b, c⟩ => ⟨a, fun i => (b i).2, c⟩,
      fun ⟨a, b, c⟩ => ⟨a, fun i => ⟨a, b i⟩, c⟩⟩
  · obtain ⟨hx, hP, -, ha, ha', hI⟩ := h
    have hU' := h₂ hx (hP ⟨0, hk⟩) ha ha'
    have hx' : v 0 ≤ v 0 ^ 2 := Nat.le_self_pow two_ne_zero _
    have hb : v 0 ^ 2 ≤ polyBound 1 2 v := by
      rw [polyBound, one_mul]
      refine Nat.pow_le_pow_left ?_ 2
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ (0 : Fin 2))
      omega
    have hU₀ : 0 < w (.inl (.inl ⟨0, hk⟩)) := by
      obtain ⟨-, -, B, C, B', h⟩ := hP ⟨0, hk⟩
      exact h.1.1
    have haa : w (.inr 0) ≤ w (.inl (.inr ⟨0, hk⟩)) := (Nat.le_mul_of_pos_right _ hU₀).trans ha
    obtain ⟨ht, hj⟩ := hI.isCount.bounds
    have hs := hI.2.1
    rintro ((i | i) | i)
    · exact ((hP i).1.trans hx').trans hb
    · obtain ⟨a, h, h'⟩ := (hP i).exists_quotient
      exact (h₂ hx (hP i) h h').trans hb
    · refine le_trans ?_ hb
      fin_cases i
      · exact haa.trans hU'
      · exact hs.trans hx'
      · exact ht.trans hx'
      · exact hj.trans hx'

/-- The first of the `k` pairs is `(u n₀, u (n₀ + k))`, where `n₀` is the first number `n` with
`u n ≤ x < u (n + k)`. -/
theorem IsValue.first {u : ℕ → ℕ} {N k x m n₀ : ℕ} {hk : 0 < k} {w : (Fin k ⊕ Fin k) ⊕ Fin 4 → ℕ}
    (hu : ∀ n, N ≤ n → u n < u (n + 1))
    (hP : ∀ {U U' : ℕ}, IsPair x U U' → ∃ n, N ≤ n ∧ U = u n ∧ U' = u (n + k))
    (hn₀ : ∀ n, N ≤ n → (u n ≤ x ∧ x < u (n + k) ↔ n₀ ≤ n ∧ n < n₀ + k))
    (h : IsValue hk x m w) :
    w (.inl (.inl ⟨0, hk⟩)) = u n₀ ∧ w (.inl (.inr ⟨0, hk⟩)) = u (n₀ + k) := by
  choose n hn hU hU' using fun i => hP (h.1 i)
  have h₁ : ∀ i, n₀ ≤ n i ∧ n i < n₀ + k := fun i =>
    (hn₀ (n i) (hn i)).1 ⟨hU i ▸ (h.1 i).1, hU' i ▸ (h.1 i).2.1⟩
  have h₂ : ∀ i j, i < j → n i < n j := fun i j hij => by
    by_contra! hle
    have h₃ := h.2.1 i j hij
    rw [hU, hU] at h₃
    exact h₃.not_ge (le_of_le_of_forall_lt hu (hn j) hle)
  have h₃ : ∀ (i : ℕ) (hi : i < k), n ⟨0, hk⟩ + i ≤ n ⟨i, hi⟩ := fun i => by
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih =>
      intro hi
      have h₄ := ih (by omega)
      have h₅ := h₂ ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
      omega
  have h₄ := h₃ (k - 1) (by omega)
  have h₅ := (h₁ ⟨k - 1, by omega⟩).2
  have h₆ := (h₁ ⟨0, hk⟩).1
  have h₇ : n ⟨0, hk⟩ = n₀ := by omega
  exact ⟨h₇ ▸ hU _, h₇ ▸ hU' _⟩

/-- There are numbers as in `P0025.Curve.IsValue`. -/
theorem exists_isValue {u : ℕ → ℕ} {N k x n₀ : ℕ} (hk : 0 < k) (hx : 0 < x) (hN : N ≤ n₀)
    (hu : ∀ n, N ≤ n → u n < u (n + 1))
    (hu' : ∀ n, N ≤ n → ∃ B C B', IsStep (u n) B C (u (n + k)) B')
    (hn₀ : ∀ n, N ≤ n → (u n ≤ x ∧ x < u (n + k) ↔ n₀ ≤ n ∧ n < n₀ + k))
    (ha : ∀ {a U U' : ℕ}, IsPair x U U' → a * U ≤ U' → U' < (a + 1) * U →
      1 < a ∧ ∀ l, a ^ l ≤ x → l + 1 < a) : ∃ m w, IsValue hk x m w := by
  have hP : ∀ i < k, IsPair x (u (n₀ + i)) (u (n₀ + i + k)) := fun i hi => by
    obtain ⟨h₁, h₂⟩ := (hn₀ (n₀ + i) (by omega)).2 ⟨by omega, by omega⟩
    exact ⟨h₁, h₂, hu' _ (by omega)⟩
  obtain ⟨a, h₁, h₂⟩ := (hP 0 hk).exists_quotient
  obtain ⟨h₃, h₄⟩ := ha (hP 0 hk) h₁ h₂
  obtain ⟨m, s, t, j, h₅⟩ := exists_isIndex h₃ hx h₄
  refine ⟨m, Sum.elim (Sum.elim (fun i => u (n₀ + i)) fun i => u (n₀ + i + k)) ![a, s, t, j],
    fun i => hP i i.2, fun i j hij => ?_, h₁, h₂, h₅⟩
  exact (hu (n₀ + i) (by omega)).trans_le
    (le_of_le_of_forall_lt hu (by omega) (by have : (i : ℕ) < j := hij; omega))

end Curve

/-- **A slowly growing function with a bounded existential graph.** There are a real number `γ > 0`
and a function `g` on `ℕ` such that the relation `u = g(x)` is bounded Diophantine, and `g(x)`
differs from `γ √(log x)` by a bounded amount. -/
theorem exists_slow_function_bdioph : ∃ (γ : ℝ) (g : ℕ → ℕ) (C : ℝ), 0 < γ ∧
    BDioph {v : Fin 2 → ℕ | v 1 = g (v 0)} ∧
    ∀ x : ℕ, 1 ≤ x → |(g x : ℝ) - γ * √(Real.log x)| ≤ C := by
  obtain ⟨c, K, k, N, u, hc, hK, hk, hu₁, hu₂, hu₃, X₁, hX₁⟩ := Curve.exists_numerators
  obtain ⟨X₂, hX₂, h₁⟩ := Curve.exists_bdioph_isPair
  obtain ⟨C, N₀, hC⟩ := Curve.exists_sqrt_estimate hc hK hk
  obtain ⟨N₁, hN₁, hN₁'⟩ : ∃ N₁ : ℕ, N ≤ N₁ ∧ N₀ ≤ N₁ :=
    ⟨max N ⌈N₀⌉₊, le_max_left _ _, (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)⟩
  obtain ⟨X, hX⟩ : ∃ X, X = X₁ + X₂ + u (N + k) + u (N₁ + k) := ⟨_, rfl⟩
  obtain ⟨hB, hB'⟩ := h₁ X (by omega)
  have hγ : 0 < 1 / (2 * k * √c) := by
    have : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have := Real.sqrt_pos.2 hc
    positivity
  set γ := 1 / (2 * k * √c)
  have hP : ∀ {x U U' : ℕ}, X ≤ x → Curve.IsPair x U U' →
      ∃ n, N ≤ n ∧ U = u n ∧ U' = u (n + k) := by
    rintro x U U' hx ⟨h₂, h₃, B, C, B', h₄⟩
    exact hX₁ (by omega) h₄ h₂ h₃
  -- the first number `n` with `u n ≤ x < u (n + k)`
  have hfirst : ∀ x, X ≤ x → ∃ n₀, N₁ < n₀ ∧
      ∀ n, N ≤ n → (u n ≤ x ∧ x < u (n + k) ↔ n₀ ≤ n ∧ n < n₀ + k) := fun x hx => by
    obtain ⟨n₀, h₂, h₃⟩ := Curve.exists_first hk hu₂ (by omega : u (N + k) ≤ x)
    refine ⟨n₀, ?_, h₃⟩
    by_contra! h
    have h₄ := ((h₃ n₀ h₂.le).2 ⟨le_rfl, by omega⟩).2
    have h₅ := Curve.le_of_le_of_forall_lt hu₂ (by omega : N ≤ n₀ + k)
      (by omega : n₀ + k ≤ N₁ + k)
    omega
  have hex : ∀ x, ∃ m, X ≤ x → ∃ w, Curve.IsValue hk x m w := fun x => by
    by_cases hx : X ≤ x
    · obtain ⟨n₀, h₂, h₃⟩ := hfirst x hx
      obtain ⟨m, w, h⟩ := Curve.exists_isValue hk (by omega) (hN₁.trans h₂.le) hu₂ hu₃ h₃
        fun h₄ h₅ h₆ => (hB' hx h₄ h₅ h₆).2
      exact ⟨m, fun _ => ⟨w, h⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose g hg using hex
  -- the value is unique
  have huniq : ∀ {x m : ℕ}, X ≤ x → (∃ w, Curve.IsValue hk x m w) → m = g x := by
    rintro x m hx ⟨w, hw⟩
    obtain ⟨n₀, h₂, h₃⟩ := hfirst x hx
    obtain ⟨w', hw'⟩ := hg x hx
    obtain ⟨h₄, h₅⟩ := hw.first hu₂ (hP hx) h₃
    obtain ⟨h₆, h₇⟩ := hw'.first hu₂ (hP hx) h₃
    have hP₀ := hw.1 ⟨0, hk⟩
    obtain ⟨-, -, h₈, h₉, h₁₀⟩ := hw
    obtain ⟨-, -, h₁₁, h₁₂, h₁₃⟩ := hw'
    have h₁₄ := (hB' hx hP₀ h₈ h₉).2.2
    rw [h₄, h₅] at h₈ h₉
    rw [h₆, h₇] at h₁₁ h₁₂
    have ha : w (.inr 0) = w' (.inr 0) := by
      have h₁₅ := lt_of_mul_lt_mul_right (h₈.trans_lt h₁₂) (Nat.zero_le _)
      have h₁₆ := lt_of_mul_lt_mul_right (h₁₁.trans_lt h₉) (Nat.zero_le _)
      omega
    rw [← ha] at h₁₃
    exact h₁₀.unique h₁₃ h₁₄
  refine ⟨γ, fun x => if X ≤ x then g x else 0, |C| + γ * √(Real.log X), hγ, ?_, fun x hx => ?_⟩
  · have h₂ : BDioph {v : Fin 2 → ℕ | v 0 < X ∧ v 1 = 0} := by bdioph
    refine (h₂.or (Curve.bdioph_isValue hk hB fun h₃ h₄ h₅ h₆ =>
      (hB' h₃ h₄ h₅ h₆).1)).congr fun v => ?_
    change (v 0 < X ∧ v 1 = 0 ∨ X ≤ v 0 ∧ ∃ w, Curve.IsValue hk (v 0) (v 1) w) ↔
      v 1 = if X ≤ v 0 then g (v 0) else 0
    by_cases h : X ≤ v 0
    · rw [ite_eq_left h]
      refine ⟨fun h₃ => h₃.elim (fun h₄ => absurd h h₄.1.not_ge) fun h₄ => huniq h h₄.2,
        fun h₃ => .inr ⟨h, h₃ ▸ hg _ h⟩⟩
    · rw [ite_eq_right h]
      exact ⟨fun h₃ => h₃.elim And.right fun h₄ => absurd h₄.1 h, fun h₃ => .inl ⟨not_le.1 h, h₃⟩⟩
  · have hlogX : 0 ≤ γ * √(Real.log X) := mul_nonneg hγ.le (Real.sqrt_nonneg _)
    have hxR : (0 : ℝ) < x := Nat.cast_pos.2 hx
    by_cases h : X ≤ x
    · simp only [ite_eq_left h]
      refine le_add_of_le_of_nonneg (le_trans ?_ (le_abs_self C)) hlogX
      obtain ⟨n₀, h₂, h₃⟩ := hfirst x h
      obtain ⟨w, hw⟩ := hg x h
      obtain ⟨h₄, h₅⟩ := hw.first hu₂ (hP h) h₃
      have hP₀ := hw.1 ⟨0, hk⟩
      obtain ⟨-, -, h₈, h₉, h₁₀⟩ := hw
      obtain ⟨-, h₁₁, h₁₂⟩ := hB' h hP₀ h₈ h₉
      obtain ⟨h₁₃, h₁₄⟩ := h₁₀.isCount.pow_le h₁₂
      obtain ⟨h₁₅, h₁₆, -⟩ := hP₀
      rw [h₄] at h₁₅
      rw [h₅] at h₁₆
      rw [h₄, h₅] at h₈ h₉
      obtain ⟨h₁₇, h₁₈⟩ := hu₁ n₀ (by omega)
      obtain ⟨h₁₉, h₂₀⟩ := hu₁ (n₀ + k) (by omega)
      generalize w (.inr 0) = a at *
      have haR : (0 : ℝ) < a := Nat.cast_pos.2 (by omega)
      have hUR : (0 : ℝ) < u n₀ := Nat.cast_pos.2 h₁₇
      have hUR' : (0 : ℝ) < u (n₀ + k) := Nat.cast_pos.2 h₁₉
      push_cast at h₂₀
      refine hC n₀ (Real.log (u n₀)) (Real.log (u (n₀ + k))) (Real.log x) (Real.log a) (g x)
        (hN₁'.trans (Nat.cast_le.2 h₂.le)) h₁₈ h₂₀ (Real.log_le_log hUR (Nat.cast_le.2 h₁₅))
        (Real.log_le_log hxR (Nat.cast_le.2 h₁₆.le)) (Nat.cast_nonneg _) ?_ ?_ ?_ ?_
      · rw [le_sub_iff_add_le, ← Real.log_mul haR.ne' hUR.ne']
        exact Real.log_le_log (by positivity) (by exact_mod_cast h₈)
      · rw [sub_le_iff_le_add, ← Real.log_mul haR.ne' two_ne_zero,
          ← Real.log_mul (by positivity) hUR.ne']
        refine Real.log_le_log hUR' ?_
        have h₂₁ : u (n₀ + k) ≤ a * 2 * u n₀ :=
          h₉.le.trans (Nat.mul_le_mul_right _ (by omega))
        exact_mod_cast h₂₁
      · rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast h₁₃)
      · have h₂₁ := Real.log_le_log hxR
          (by exact_mod_cast h₁₄.le : (x : ℝ) ≤ (2 * a) ^ (g x + 1))
        rw [Real.log_pow, Real.log_mul two_ne_zero haR.ne'] at h₂₁
        push_cast at h₂₁
        linarith
    · simp only [ite_eq_right h]
      rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      have hC0 : 0 ≤ |C| := abs_nonneg C
      have h₂ : √(Real.log x) ≤ √(Real.log X) :=
        Real.sqrt_le_sqrt (Real.log_le_log hxR (Nat.cast_le.2 (not_le.1 h).le))
      have h₃ := mul_le_mul_of_nonneg_left h₂ hγ.le
      linarith

end P0025
