module

public import Formalized.P0092.Finite
public import Formalized.P0092.Stage

/-!
# P0092: the splitting lemma

Let `e` be a leaf of a good stage, let `σ` be a function, and let `f l` be other leaves. The
splitting lemma (`P0092.exists_split`) gives a good extension of the stage that replaces `e` by
finitely many leaves and splits `e` by `σ` (`P0092.Splits`): for every increasing map `φ` for which
`e` is usable, some usable leaf `c` below `e` has the property that the value of `σ` does not lie
between the images of the endpoints of `c`.

The proof is an induction on the width `W` of `e`, measured in powers of `n`.
* First the tuples are restricted such that all quotients `σ / W` have the same parity. Then the
  difference of two values of `σ` is the difference of their remainders modulo `W`, if the values
  lie between the images of the endpoints of two leaves below `e` (`P0092.Split.mod_add_of_fit`).
* The interval of `e` is divided into `2 ^ h` blocks, where `2 ^ h` is about `n ^ κ`
  (`P0092.Split.exists_blocks`).
* If there are many inversions between two neighbouring dyadic intervals, that is, pairs of points
  `x < x'` for which the remainder at `x'` is not larger than the remainder at `x`, then these two
  intervals are the new leaves (`P0092.Split.canSplit_of_inversions`).
* Otherwise there are three consecutive intervals in one block such that the remainders for the
  first and the third one differ by less than `T`, where `T` is about `W / n ^ κ`. They are the new
  leaves, with the widths `W`, `T` and `W`. If the leaf in the middle is not usable, then one of the
  other two leaves has the required property. If it is usable, then the induction hypothesis is
  applied to it (`P0092.Split.canSplit_or_exists_reduction`).
-/

@[expose] public section

open Filter Finset

namespace P0092

set_option linter.concreteInstances false

variable [Index]

namespace Split

variable {S : Stage} {e : ℕ}

omit [Index] in
/-- A set of pairs over an interval of length `len` is moved to the origin, and the interval is
shortened to a multiple of `K`. At most `K` columns are lost. -/
theorem card_le_card_translate {ζ : Type*} [DecidableEq ζ] {P : Finset (ℕ × ζ)} {Z : Finset ζ}
    {lo len K : ℕ} (hK : 0 < K) (hP : P ⊆ Ico lo (lo + len) ×ˢ Z) :
    #P ≤ #{p ∈ range (K * (len / K)) ×ˢ Z | (lo + p.1, p.2) ∈ P} + K * #Z := by
  rw [← card_filter_add_card_filter_not (s := P) fun p => p.1 < lo + K * (len / K)]
  have hmem : ∀ t z, (t, z) ∈ P → (lo ≤ t ∧ t < lo + len) ∧ z ∈ Z := fun t z h => by
    simpa using hP h
  refine Nat.add_le_add ?_ ?_
  · refine card_le_card_of_injOn (fun p => (p.1 - lo, p.2)) ?_ ?_
    · rintro ⟨t, z⟩ hp
      simp only [coe_filter, Set.mem_ofPred_eq] at hp
      obtain ⟨h₁, h₂⟩ := hmem t z hp.1
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq]
      rw [Nat.add_sub_cancel' h₁.1]
      exact ⟨⟨by omega, h₂⟩, hp.1⟩
    · rintro ⟨t, z⟩ hp ⟨t', z'⟩ hp' h
      simp only [coe_filter, Set.mem_ofPred_eq] at hp hp'
      have h₁ := hmem t z hp.1
      have h₂ := hmem t' z' hp'.1
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨by omega, h.2⟩
  · rw [← card_range K, ← card_product, card_range]
    refine card_le_card_of_injOn (fun p => (p.1 - (lo + K * (len / K)), p.2)) ?_ ?_
    · rintro ⟨t, z⟩ hp
      simp only [coe_filter, Set.mem_ofPred_eq, not_lt] at hp
      obtain ⟨h₁, h₂⟩ := hmem t z hp.1
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
      have h₃ := Nat.div_add_mod len K
      have h₄ := Nat.mod_lt len hK
      exact ⟨by omega, h₂⟩
    · rintro ⟨t, z⟩ hp ⟨t', z'⟩ hp' h
      simp only [coe_filter, Set.mem_ofPred_eq, not_lt] at hp hp'
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨by omega, h.2⟩

/-- A division of the interval of the leaf `e` into `2 ^ h` blocks of length `q`, where `2 ^ h` is
about `n ^ κ`, and a thick set `G n` of pairs `(x, z)`. Here `x` is the distance of a point from the
left endpoint of the interval of `e`, and `z` is a tuple for the other leaves. The point and `z`
give a tuple of the stage, and all quotients of the values of `v` by the width of `e` have the same
parity. In the application, `v n t z` is the value of the function `σ` of the splitting lemma. -/
structure Blocks (S : Stage) (e : ℕ) (v : ℕ → ℕ → (ℕ →₀ ℕ) → ℕ) (κ β : ℝ) where
  /-- The number of the blocks is `2 ^ h n`. -/
  h : ℕ → ℕ
  /-- The length of the blocks. -/
  q : ℕ → ℕ
  /-- Half of a lower bound for the density of `G n`. -/
  d : ℕ → ℝ
  /-- The set of pairs `(x, z)`. -/
  G : (n : ℕ) → Finset (ℕ × (ℕ →₀ ℕ))
  thick : Thick d
  h_pos : ∀ᶠ n in 𝒰, 0 < h n
  h_le : ∀ᶠ n in 𝒰, h n ≤ Nat.log 2 n
  le_pow : ∀ᶠ n : ℕ in 𝒰, (n : ℝ) ^ κ ≤ 2 * 2 ^ h n
  le_len : ∀ᶠ n in 𝒰, 2 ^ h n * q n ≤ S.len e n
  le_q : ∀ᶠ n : ℕ in 𝒰, (n : ℝ) ^ (β - κ) * S.W e n ≤ 2 * q n
  sub : ∀ᶠ n in 𝒰, G n ⊆ range (2 ^ h n * q n) ×ˢ S.Z e n
  mem : ∀ᶠ n in 𝒰, ∀ p ∈ G n, Finsupp.single e (S.lo e n + p.1) + p.2 ∈ S.Γ n
  parity : ∀ᶠ n in 𝒰, ∀ p ∈ G n, ∀ p' ∈ G n,
    v n (S.lo e n + p.1) p.2 / S.W e n % 2 = v n (S.lo e n + p'.1) p'.2 / S.W e n % 2
  card : ∀ᶠ n in 𝒰, 2 * d n * (2 ^ h n * q n) * #(S.Z e n) ≤ #(G n)
  d_le : ∀ᶠ n in 𝒰, d n ≤ 1
  Z_ne : ∀ᶠ n in 𝒰, (S.Z e n).Nonempty

/-- If the interval of `e` is longer than its width by a factor `n ^ β` with `β > κ`, then it can be
divided into about `n ^ κ` blocks. -/
theorem exists_blocks (hS : S.Good) (he : e ∈ S.E) (v : ℕ → ℕ → (ℕ →₀ ℕ) → ℕ) {κ β : ℝ}
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hβ : κ < β)
    (hgap : ∀ᶠ n : ℕ in 𝒰, (n : ℝ) ^ β * S.W e n ≤ S.len e n) : Nonempty (Blocks S e v κ β) := by
  classical
  -- the same parity
  have hpar : ∀ n, ∃ k, #(S.pairs e n) ≤
      2 * #{p ∈ S.pairs e n | v n p.1 p.2 / S.W e n % 2 = k} := fun n =>
    exists_card_le_mul_card_fiber _ _ 2 two_pos fun _ _ => Nat.mod_lt _ two_pos
  choose k hk using hpar
  let P : (n : ℕ) → Finset (ℕ × (ℕ →₀ ℕ)) := fun n =>
    {p ∈ S.pairs e n | v n p.1 p.2 / S.W e n % 2 = k n}
  let h : ℕ → ℕ := fun n => Nat.log 2 ⌊(n : ℝ) ^ κ⌋₊
  let q : ℕ → ℕ := fun n => S.len e n / 2 ^ h n
  let D : ℕ → ℝ := fun n => (#(S.pairs e n) : ℝ) / (S.len e n * #(S.Z e n))
  have hD : Thick D := hS.thick_pairs he
  have hK : ∀ᶠ n : ℕ in 𝒰, (2 : ℝ) ^ h n ≤ (n : ℝ) ^ κ ∧ (n : ℝ) ^ κ ≤ 2 * 2 ^ h n := by
    filter_upwards [const_le_rpow hκ 1] with n hn
    have h₁ : ⌊(n : ℝ) ^ κ⌋₊ ≠ 0 := (Nat.floor_pos.2 hn).ne'
    constructor
    · calc (2 : ℝ) ^ h n = ((2 ^ h n : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ⌊(n : ℝ) ^ κ⌋₊ := Nat.cast_le.2 (Nat.pow_log_le_self 2 h₁)
        _ ≤ (n : ℝ) ^ κ := Nat.floor_le (by positivity)
    · have h₂ : ⌊(n : ℝ) ^ κ⌋₊ + 1 ≤ 2 ^ (h n + 1) := Nat.lt_pow_succ_log_self one_lt_two _
      have h₃ : ((⌊(n : ℝ) ^ κ⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (h n + 1) : ℕ) : ℝ) := Nat.cast_le.2 h₂
      push_cast at h₃
      rw [pow_succ, mul_comm] at h₃
      exact (Nat.lt_floor_add_one _).le.trans h₃
  have hPs : ∀ n, P n ⊆ Ico (S.lo e n) (S.lo e n + S.len e n) ×ˢ S.Z e n := fun n =>
    (filter_subset _ _).trans (filter_subset _ _)
  refine ⟨{
    h := h
    q := q
    d := fun n => D n / 8
    G := fun n => {p ∈ range (2 ^ h n * q n) ×ˢ S.Z e n | (S.lo e n + p.1, p.2) ∈ P n}
    thick := hD.div_const (by norm_num)
    h_pos := ?_
    h_le := ?_
    le_pow := hK.mono fun n hn => hn.2
    le_len := Eventually.of_forall fun n => Nat.mul_div_le _ _
    le_q := ?_
    sub := Eventually.of_forall fun n => filter_subset _ _
    mem := Eventually.of_forall fun n p hp =>
      (Stage.mem_pairs.1 (mem_filter.1 (mem_filter.1 hp).2).1).2.2
    parity := Eventually.of_forall fun n p hp p' hp' =>
      (mem_filter.1 (mem_filter.1 hp).2).2.trans (mem_filter.1 (mem_filter.1 hp').2).2.symm
    card := ?_
    d_le := ?_
    Z_ne := ?_ }⟩
  · filter_upwards [const_le_rpow hκ 2] with n hn
    exact Nat.log_pos one_lt_two (Nat.le_floor (by exact_mod_cast hn))
  · filter_upwards [eventually_ge 1] with n hn
    refine Nat.log_mono_right ?_
    calc ⌊(n : ℝ) ^ κ⌋₊ ≤ ⌊(n : ℝ) ^ (1 : ℝ)⌋₊ :=
          Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hκ1)
      _ = n := by simp
  · filter_upwards [hK, hgap, hS.pos e he, const_le_rpow (sub_pos.2 hβ) 2, eventually_ge 1]
      with n hK hgap hW h2 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hK0 : (0 : ℝ) < 2 ^ h n := by positivity
    have hW' : (1 : ℝ) ≤ S.W e n := by exact_mod_cast hW
    have h₁ : S.len e n < 2 ^ h n * (q n + 1) := Nat.lt_mul_div_succ _ (by positivity)
    have h₂ : (S.len e n : ℝ) < 2 ^ h n * (q n + 1) := by exact_mod_cast h₁
    have h₃ : (n : ℝ) ^ (β - κ) * S.W e n < q n + 1 := by
      refine lt_of_mul_lt_mul_left ?_ hK0.le
      calc (2 : ℝ) ^ h n * ((n : ℝ) ^ (β - κ) * S.W e n)
          ≤ (n : ℝ) ^ κ * ((n : ℝ) ^ (β - κ) * S.W e n) := by gcongr; exact hK.1
        _ = (n : ℝ) ^ β * S.W e n := by
            rw [← mul_assoc, ← Real.rpow_add hn0, add_sub_cancel]
        _ < 2 ^ h n * (q n + 1) := hgap.trans_lt h₂
    have h₄ : (2 : ℝ) ≤ (n : ℝ) ^ (β - κ) * S.W e n := by nlinarith
    linarith
  · filter_upwards [hK, hgap, hS.pos e he, hD.eventually_gt (sub_pos.2 hβ) 4, eventually_ge 1]
      with n hK hgap hW hDn hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hW' : (1 : ℝ) ≤ S.W e n := by exact_mod_cast hW
    have hD0 : 0 < D n := lt_of_le_of_lt (by positivity) hDn
    have hlen : (n : ℝ) ^ β ≤ S.len e n :=
      (le_mul_of_one_le_right (by positivity) hW').trans hgap
    have h₁ : (#(S.pairs e n) : ℝ) = D n * (S.len e n * #(S.Z e n)) := by
      have : (S.len e n * #(S.Z e n) : ℝ) ≠ 0 := by
        intro h0
        simp [D, h0] at hD0
      simp only [D]
      rw [div_mul_cancel₀ _ this]
    have h₂ : #(P n) ≤ #{p ∈ range (2 ^ h n * q n) ×ˢ S.Z e n | (S.lo e n + p.1, p.2) ∈ P n} +
        2 ^ h n * #(S.Z e n) := card_le_card_translate (by positivity) (hPs n)
    have h₃ : (#(S.pairs e n) : ℝ) ≤ 2 * #(P n) := by exact_mod_cast hk n
    have h₄ : (#(P n) : ℝ) ≤
        #{p ∈ range (2 ^ h n * q n) ×ˢ S.Z e n | (S.lo e n + p.1, p.2) ∈ P n} +
        2 ^ h n * #(S.Z e n) := by exact_mod_cast h₂
    have h₅ : 4 * (2 : ℝ) ^ h n ≤ D n * S.len e n := by
      calc 4 * (2 : ℝ) ^ h n ≤ 4 * (n : ℝ) ^ κ := by gcongr; exact hK.1
        _ = 4 * (n : ℝ) ^ (-(β - κ)) * (n : ℝ) ^ β := by
            rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; ring
        _ ≤ D n * S.len e n := by gcongr
    have h₆ : ((2 : ℝ) ^ h n * q n) ≤ S.len e n := by exact_mod_cast Nat.mul_div_le _ _
    have hz : (0 : ℝ) ≤ #(S.Z e n) := Nat.cast_nonneg _
    have h₇ : D n * ((2 : ℝ) ^ h n * q n) * #(S.Z e n) ≤ D n * S.len e n * #(S.Z e n) := by gcongr
    have h₈ : 4 * (2 : ℝ) ^ h n * #(S.Z e n) ≤ D n * S.len e n * #(S.Z e n) := by gcongr
    calc 2 * (D n / 8) * (2 ^ h n * q n) * #(S.Z e n)
        = D n * ((2 : ℝ) ^ h n * q n) * #(S.Z e n) / 4 := by ring
      _ ≤ _ := by linarith
  · refine Eventually.of_forall fun n => ?_
    have h₁ : D n ≤ 1 := by
      refine div_le_one_of_le₀ ?_ (by positivity)
      have : #(S.pairs e n) ≤ #(S.X e n ×ˢ S.Z e n) := card_le_card (filter_subset _ _)
      rw [card_product, Stage.card_X] at this
      exact_mod_cast this
    linarith
  · filter_upwards [hD.eventually_pos] with n hn
    refine ne_empty_iff_nonempty.1 fun h0 => ?_
    simp [D, h0] at hn

/-- The remainder of the value of `v` modulo the width of `e`. Here `x` is the distance from the
left endpoint of the interval of `e`. -/
def rem (S : Stage) (e : ℕ) (v : ℕ → ℕ → (ℕ →₀ ℕ) → ℕ) (n x : ℕ) (z : ℕ →₀ ℕ) : ℕ :=
  v n (S.lo e n + x) z % S.W e n

/-- The value of `σ` at the entry `t` for the leaf `e` and the entries `z (f l)` for the leaves
`f l`. -/
def val {m : ℕ} (σ : ℕ → ℕ → (Fin m → ℕ) → ℕ) (f : Fin m → ℕ) (n t : ℕ) (z : ℕ →₀ ℕ) : ℕ :=
  σ n t fun l => z (f l)

/-- The conclusion of the splitting lemma for the leaf `e` of `S`, the function `σ` and the leaves
`f l` for its other variables. -/
def CanSplit {m : ℕ} (S : Stage) (e : ℕ) (σ : ℕ → ℕ → (Fin m → ℕ) → ℕ) (f : Fin m → ℕ) : Prop :=
  ∃ (π : ℕ → ℕ) (S' : Stage), S'.Good ∧ Ext S π S' ∧ OnlyAt e π S' ∧
    (∃ c ∈ S'.E, ∃ c' ∈ S'.E, c ≠ c' ∧ π c = e ∧ π c' = e ∧
      S'.W c = S.W e ∧ S'.W c' = S.W e) ∧
    Splits S π S' e σ f

omit [Index] in
/-- Let `[u₁, v₁)` and `[u₂, v₂)` be two intervals contained in `[lo, hi)`, the first one to the
left of the second one, and let `φ` map `[lo, hi)` to an interval of length at most `W`. If `s₁` and
`s₂` lie between the images of the endpoints and their quotients by `W` have the same parity, then
`s₂ - s₁` is positive and equal to the difference of the remainders. -/
theorem mod_add_of_fit {φ : ℕ → ℕ} (hφ : Monotone φ) {lo hi W u₁ v₁ u₂ v₂ s₁ s₂ : ℕ}
    (hu : φ hi ≤ φ lo + W) (h₁ : lo ≤ u₁) (h₂ : v₁ ≤ u₂) (h₃ : v₂ ≤ hi)
    (hs₁ : φ u₁ ≤ s₁ ∧ s₁ < φ v₁) (hs₂ : φ u₂ ≤ s₂ ∧ s₂ < φ v₂)
    (hpar : s₁ / W % 2 = s₂ / W % 2) : s₂ % W + s₁ = s₁ % W + s₂ ∧ s₁ < s₂ := by
  have h₁' := hφ h₁
  have h₂' := hφ h₂
  have h₃' := hφ h₃
  exact ⟨mod_add_of_parity (by omega) (by omega) hpar, by omega⟩

variable {m : ℕ} {σ : ℕ → ℕ → (Fin m → ℕ) → ℕ} {f : Fin m → ℕ} {κ β : ℝ}

/-- The first case of the splitting lemma: there are many inversions between two neighbouring dyadic
intervals. The leaf `e` is replaced by these two intervals, and only the inversions are kept. -/
theorem canSplit_of_inversions (hS : S.Good) (he : e ∈ S.E) (hf : ∀ l, f l ∈ S.E ∧ f l ≠ e)
    (hβ : κ < β) (B : Blocks S e (val σ f) κ β) {i a : ℕ → ℕ}
    (hi : ∀ᶠ n in 𝒰, i n < B.h n) (ha : ∀ᶠ n in 𝒰, a n < 2 ^ (B.h n - 1 - i n))
    (hd : Thick fun n => (#(inversions (B.G n) (S.Z e n)
      (rem S e (val σ f) n) (2 ^ i n * B.q n) (a n)) : ℝ) /
        ((2 ^ i n * B.q n) ^ 2 * #(S.Z e n))) : CanSplit S e σ f := by
  classical
  let M : ℕ → ℕ := fun n => 2 ^ i n * B.q n
  let J : (n : ℕ) → Finset ((ℕ × ℕ) × (ℕ →₀ ℕ)) := fun n =>
    inversions (B.G n) (S.Z e n) (rem S e (val σ f) n) (M n) (a n)
  let ι : (n : ℕ) → (ℕ × ℕ) × (ℕ →₀ ℕ) → (Fin 2 → ℕ) × (ℕ →₀ ℕ) := fun n p =>
    (![S.lo e n + p.1.1, S.lo e n + p.1.2], p.2)
  have hι : ∀ n, Function.Injective (ι n) := by
    rintro n ⟨⟨x, x'⟩, z⟩ ⟨⟨y, y'⟩, z'⟩ h
    simp only [ι, Prod.mk.injEq] at h ⊢
    have h₀ := congrFun h.1 0
    have h₁ := congrFun h.1 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
    exact ⟨⟨by omega, by omega⟩, h.2⟩
  let A : Fin 2 → ℕ → ℕ := fun j n => S.lo e n + (2 * a n + j) * M n
  have hsub : ∀ j, ∀ᶠ n in 𝒰, S.lo e n ≤ A j n ∧ A j n + M n ≤ S.hi e n := by
    intro j
    filter_upwards [hi, ha, B.le_len] with n hi ha hlen
    refine ⟨Nat.le_add_right _ _, ?_⟩
    have h₁ : 2 * a n + j + 1 ≤ 2 * 2 ^ (B.h n - 1 - i n) := by omega
    have h₂ : 2 * 2 ^ (B.h n - 1 - i n) * M n = 2 ^ B.h n * B.q n := by
      simp only [M]
      rw [← mul_assoc, ← pow_succ', ← pow_add]
      congr 2
      omega
    have h₃ := (Nat.mul_le_mul_right (M n) h₁).trans (h₂.le.trans hlen)
    rw [add_one_mul] at h₃
    simp only [A, Stage.hi]
    omega
  have hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in 𝒰, (n : ℝ) ^ ε * S.W e n ≤ M n := by
    refine ⟨(β - κ) / 2, by linarith, ?_⟩
    filter_upwards [B.le_q, rpow_dominates (show (β - κ) / 2 < β - κ by linarith) 2] with n h₁ h₂
    have h₃ : B.q n ≤ M n := Nat.le_mul_of_pos_left _ (by positivity)
    have h₄ : (B.q n : ℝ) ≤ M n := by exact_mod_cast h₃
    have h₅ : 2 * (n : ℝ) ^ ((β - κ) / 2) * S.W e n ≤ (n : ℝ) ^ (β - κ) * S.W e n := by gcongr
    linarith
  have hT : ∀ᶠ n in 𝒰, ∀ p ∈ (J n).image (ι n), p.2 ∈ S.Z e n ∧
      ∀ j, p.1 j ∈ Ico (A j n) (A j n + M n) ∧ Finsupp.single e (p.1 j) + p.2 ∈ S.Γ n := by
    filter_upwards [B.mem] with n hG p hp
    obtain ⟨⟨⟨x, x'⟩, z⟩, hJ, rfl⟩ := mem_image.1 hp
    simp only [J, inversions, mem_filter, mem_product, mem_Ico] at hJ
    obtain ⟨⟨⟨hx, hx'⟩, hz⟩, hG₀, hG₁, -⟩ := hJ
    refine ⟨hz, Fin.forall_fin_two.2 ⟨⟨?_, hG _ hG₀⟩, ⟨?_, hG _ hG₁⟩⟩⟩
    · simp only [A, ι, mem_Ico, Matrix.cons_val_zero, Fin.val_zero, add_zero]
      rw [add_one_mul] at hx
      omega
    · simp only [A, ι, mem_Ico, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.val_one]
      simp only [add_mul] at hx' ⊢
      omega
  have hd' : Thick fun n => (#((J n).image (ι n)) : ℝ) /
      ((∏ _j : Fin 2, (M n : ℝ)) * #(S.Z e n)) := by
    refine hd.mono (Eventually.of_forall fun n => le_of_eq ?_)
    rw [card_image_of_injective _ (hι n), Fin.prod_univ_two, pow_two]
    simp only [M, J]
    push_cast
    rfl
  obtain ⟨π, S', c, hS', hx, hO, hc, hcE, -, hlast⟩ := hS.replace he A (fun _ => M)
    (fun _ => S.W e) hsub (fun _ => (hS.pos e he).and (hS.le e he)) (fun _ => hgap) ⟨0, rfl⟩ _
    hT hd'
  refine ⟨π, S', hS', hx, hO, ⟨c 0, (hcE 0).1, c 1, (hcE 1).1, hc.ne (by decide),
    (hcE 0).2.1, (hcE 1).2.1, (hcE 0).2.2.1, (hcE 1).2.2.1⟩, ?_⟩
  filter_upwards [hlast, B.parity, hx.usable (hcE 0).1 (hcE 0).2.1 (hcE 0).2.2.1,
    hx.usable (hcE 1).1 (hcE 1).2.1 (hcE 1).2.2.1, hx.hi_le _ (hcE 1).1]
    with n hlast hpar hu₀ hu₁ hhi φ hφ hu x hxΓ
  obtain ⟨⟨⟨x₀, x₁⟩, z⟩, hp, hpx⟩ := mem_image.1 (hlast x hxΓ)
  simp only [J, inversions, mem_filter, mem_product, mem_Ico] at hp
  obtain ⟨-, hG₀, hG₁, hinv⟩ := hp
  simp only [ι, Prod.mk.injEq] at hpx
  have h₀ : S.lo e n + x₀ = x (c 0) := by simpa using congrFun hpx.1 0
  have h₁ : S.lo e n + x₁ = x (c 1) := by simpa using congrFun hpx.1 1
  have hz : (fun l => z (f l)) = fun l => x (f l) := by
    ext l
    rw [hpx.2, Finsupp.indicator_of_mem (mem_erase.2 ⟨(hf l).2, (hf l).1⟩)]
  have hpar' := hpar _ hG₀ _ hG₁
  simp only [rem, val, h₀, h₁, hz] at hinv hpar'
  by_cases h₃ : φ (S'.lo (c 0) n) ≤ σ n (x (c 0)) (fun l => x (f l)) ∧
      σ n (x (c 0)) (fun l => x (f l)) < φ (S'.hi (c 0) n)
  · refine ⟨c 1, (hcE 1).1, (hcE 1).2.1, hu₁ φ hφ hu, fun h₄ => ?_⟩
    rw [(hcE 1).2.1] at hhi
    have h₅ := mod_add_of_fit hφ hu (by simp [A, (hcE 0).2.2.2.1]) (by
      simp only [Stage.hi, (hcE 0).2.2.2.1, (hcE 0).2.2.2.2, (hcE 1).2.2.2.1]
      simp [A, add_mul, add_assoc]) hhi h₃ h₄ hpar'
    omega
  · exact ⟨c 0, (hcE 0).1, (hcE 0).2.1, hu₀ φ hφ hu, h₃⟩

theorem thick_cutDensity {d : ℕ → ℝ} (hd : Thick d) : Thick fun n => cutDensity (d n) :=
  (((hd.pow 3).div_const (by norm_num)).pow 4).div_const (by norm_num)

/-- Either `e` can be split, because there are many inversions, or `e` can be replaced by three
leaves such that it remains to split the leaf in the middle, whose width is smaller by a factor
`n ^ (-(κ / 2))`. -/
theorem canSplit_or_exists_reduction (hS : S.Good) (he : e ∈ S.E) (hf : ∀ l, f l ∈ S.E ∧ f l ≠ e)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hβ : κ < β)
    (hgap : ∀ᶠ n : ℕ in 𝒰, (n : ℝ) ^ β * S.W e n ≤ S.len e n) :
    CanSplit S e σ f ∨ ∃ (S₁ : Stage) (e₁ : ℕ) (β₁ : ℝ), S₁.Good ∧ e₁ ∈ S₁.E ∧
      (∀ l, f l ∈ S₁.E ∧ f l ≠ e₁) ∧ κ < β₁ ∧
      (∀ᶠ n : ℕ in 𝒰, (n : ℝ) ^ β₁ * S₁.W e₁ n ≤ S₁.len e₁ n) ∧
      (∀ᶠ n : ℕ in 𝒰, (S₁.W e₁ n : ℝ) ≤ (n : ℝ) ^ (-(κ / 2)) * S.W e n) ∧
      (CanSplit S₁ e₁ σ f → CanSplit S e σ f) := by
  classical
  obtain ⟨B⟩ := exists_blocks hS he (val σ f) hκ hκ1 hβ hgap
  -- the pair of blocks with the largest number of inversions
  let r : ℕ → ℕ → ℕ → ℝ := fun n i a =>
    (#(inversions (B.G n) (S.Z e n) (rem S e (val σ f) n) (2 ^ i * B.q n) a) : ℝ) /
      ((2 ^ i * B.q n) ^ 2 * #(S.Z e n))
  have hmax : ∀ n, ∃ i a, 0 < B.h n → i < B.h n ∧ a < 2 ^ (B.h n - 1 - i) ∧
      ∀ i' < B.h n, ∀ a' < 2 ^ (B.h n - 1 - i'), r n i' a' ≤ r n i a := by
    intro n
    by_cases hn : 0 < B.h n
    · obtain ⟨⟨i, a⟩, hia, hm⟩ := exists_max_image
        ((range (B.h n)).sigma fun i => range (2 ^ (B.h n - 1 - i))) (fun p => r n p.1 p.2)
        ⟨⟨0, 0⟩, by simp [hn]⟩
      simp only [mem_sigma, mem_range] at hia hm
      exact ⟨i, a, fun _ => ⟨hia.1, hia.2, fun i' hi' a' ha' => hm ⟨i', a'⟩ ⟨hi', ha'⟩⟩⟩
    · exact ⟨0, 0, fun h => absurd h hn⟩
  choose i a hia using hmax
  by_cases hρ : Thick fun n => r n (i n) (a n)
  · exact .inl (canSplit_of_inversions hS he hf hβ B (B.h_pos.mono fun n hn => (hia n hn).1)
      (B.h_pos.mono fun n hn => (hia n hn).2.1) hρ)
  right
  obtain ⟨η₀, hη₀, hρ⟩ := not_thick_iff.1 hρ
  -- the exponents
  obtain ⟨η, hη, hηκ, hηβ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ κ / 4 ∧ η ≤ (β - κ) / 4 :=
    ⟨min (κ / 4) ((β - κ) / 4), lt_min (by linarith) (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  let T : ℕ → ℕ := fun n => ⌊(S.W e n : ℝ) * (n : ℝ) ^ η / 2 ^ B.h n⌋₊
  let δ : ℕ → ℝ := fun n => cutDensity (B.d n)
  have hδ : Thick δ := thick_cutDensity B.thick
  have hδq : ∀ θ : ℝ, 0 < θ → ∀ᶠ n : ℕ in 𝒰,
      (n : ℝ) ^ (β - κ - θ) * S.W e n ≤ δ n * B.q n := by
    intro θ hθ
    filter_upwards [hδ.eventually_gt hθ 2, B.le_q, eventually_ge 1] with n h₁ h₂ hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    calc (n : ℝ) ^ (β - κ - θ) * S.W e n
        = (n : ℝ) ^ (-θ) * ((n : ℝ) ^ (β - κ) * S.W e n) := by
          rw [← mul_assoc, ← Real.rpow_add hn0]; congr 2; ring
      _ ≤ (n : ℝ) ^ (-θ) * (2 * B.q n) := by gcongr
      _ = 2 * (n : ℝ) ^ (-θ) * B.q n := by ring
      _ ≤ δ n * B.q n := by gcongr
  have hTle : ∀ᶠ n : ℕ in 𝒰, (T n : ℝ) ≤ 2 * (n : ℝ) ^ (η - κ) * S.W e n := by
    filter_upwards [B.le_pow, eventually_ge 1] with n h₁ hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    calc (T n : ℝ) ≤ (S.W e n : ℝ) * (n : ℝ) ^ η / 2 ^ B.h n := Nat.floor_le (by positivity)
      _ ≤ 2 * (n : ℝ) ^ (η - κ) * S.W e n := by
          rw [div_le_iff₀ (by positivity)]
          calc (S.W e n : ℝ) * (n : ℝ) ^ η = (n : ℝ) ^ (η - κ) * S.W e n * (n : ℝ) ^ κ := by
                rw [mul_right_comm, ← Real.rpow_add hn0, sub_add_cancel, mul_comm]
            _ ≤ (n : ℝ) ^ (η - κ) * S.W e n * (2 * 2 ^ B.h n) := by gcongr
            _ = 2 * (n : ℝ) ^ (η - κ) * S.W e n * 2 ^ B.h n := by ring
  have hTκ : ∀ᶠ n : ℕ in 𝒰, (T n : ℝ) ≤ (n : ℝ) ^ (-(κ / 2)) * S.W e n := by
    filter_upwards [hTle, rpow_dominates (show η - κ < -(κ / 2) by linarith) 2] with n h₁ h₂
    exact h₁.trans (by gcongr)
  have hTW : ∀ᶠ n in 𝒰, T n ≤ S.W e n := by
    filter_upwards [hTκ, const_le_rpow (half_pos hκ) 1, eventually_ge 1] with n h₁ h₂ hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h₃ : (n : ℝ) ^ (-(κ / 2)) ≤ 1 := by
      rw [Real.rpow_neg hn0.le]
      exact inv_le_one_of_one_le₀ h₂
    exact_mod_cast h₁.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) h₃)
  -- the three intervals
  have h3 : ∀ᶠ n : ℕ in 𝒰, 0 < T n ∧
      ∃ (y : (Fin 4 → ℕ) × Finset ((Fin 3 → ℕ) × (ℕ →₀ ℕ))),
      (∀ j : Fin 3, (y.1 j.castSucc : ℝ) + δ n * B.q n ≤ y.1 j.succ ∧
        y.1 j.succ ≤ 2 ^ B.h n * B.q n) ∧
      (∀ p ∈ y.2, p.2 ∈ S.Z e n ∧
        (∀ j, p.1 j ∈ Ico (y.1 j.castSucc) (y.1 j.succ) ∧ (p.1 j, p.2) ∈ B.G n) ∧
        rem S e (val σ f) n (p.1 2) p.2 < rem S e (val σ f) n (p.1 0) p.2 + T n) ∧
      δ n * (∏ j : Fin 3, ((y.1 j.succ : ℝ) - y.1 j.castSucc)) * #(S.Z e n) ≤ #y.2 := by
    filter_upwards [B.h_pos, B.h_le, B.sub, B.card, B.d_le, B.Z_ne, B.thick.eventually_pos, hρ,
      B.le_q, hS.pos e he, eventually_ge 1, log_le (show 0 < η₀ / 4 by linarith),
      B.thick.eventually_gt (show 0 < η₀ / 4 by linarith) 2, B.thick.eventually_gt hη 2,
      hδq ((β - κ) / 2) (by linarith), const_le_rpow (show 0 < (β - κ) / 2 by linarith) 2]
      with n hh hhle hsub hcard hd1 hZ hd0 hρ hq hW hn hlog hd2 hd3 hδq h2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hW' : (1 : ℝ) ≤ S.W e n := by exact_mod_cast hW
    have hZ0 : (0 : ℝ) < #(S.Z e n) := by exact_mod_cast hZ.card_pos
    have hq0 : (0 : ℝ) < B.q n := by
      have : 0 < (n : ℝ) ^ (β - κ) * S.W e n := by positivity
      linarith
    have hinv : ∀ i' < B.h n, ∀ a' < 2 ^ (B.h n - 1 - i'),
        (#(inversions (B.G n) (S.Z e n) (rem S e (val σ f) n) (2 ^ i' * B.q n) a') : ℝ) ≤
          ((n : ℝ) ^ (-(η₀ / 2))) ^ 2 * (2 ^ i' * B.q n) ^ 2 * #(S.Z e n) := by
      intro i' hi' a' ha'
      have h₁ : r n i' a' ≤ (n : ℝ) ^ (-η₀) := ((hia n hh).2.2 i' hi' a' ha').trans hρ.le
      rw [div_le_iff₀ (by positivity)] at h₁
      refine h₁.trans (le_of_eq ?_)
      rw [← mul_assoc, pow_two ((n : ℝ) ^ (-(η₀ / 2))), ← Real.rpow_add hn0]
      congr 3
      ring
    have hTn : (S.W e n : ℝ) ≤ (n : ℝ) ^ (-η) * 2 ^ B.h n * (T n + 1) := by
      have h₁ : (S.W e n : ℝ) * (n : ℝ) ^ η / 2 ^ B.h n ≤ T n + 1 := (Nat.lt_floor_add_one _).le
      calc (S.W e n : ℝ)
          = (n : ℝ) ^ (-η) * 2 ^ B.h n * ((S.W e n : ℝ) * (n : ℝ) ^ η / 2 ^ B.h n) := by
            rw [Real.rpow_neg hn0.le]
            field_simp
        _ ≤ (n : ℝ) ^ (-η) * 2 ^ B.h n * (T n + 1) := by gcongr
    have hts : (B.h n : ℝ) * (n : ℝ) ^ (-(η₀ / 2)) + (n : ℝ) ^ (-η) ≤ B.d n := by
      have h₁ : (B.h n : ℝ) ≤ Nat.log 2 n := by exact_mod_cast hhle
      have h₂ : (B.h n : ℝ) * (n : ℝ) ^ (-(η₀ / 2)) ≤ (n : ℝ) ^ (-(η₀ / 4)) := by
        calc (B.h n : ℝ) * (n : ℝ) ^ (-(η₀ / 2)) ≤
              (n : ℝ) ^ (η₀ / 4) * (n : ℝ) ^ (-(η₀ / 2)) := by gcongr; linarith
          _ = (n : ℝ) ^ (-(η₀ / 4)) := by rw [← Real.rpow_add hn0]; congr 1; ring
      linarith
    have hq2 : 2 ≤ cutDensity (B.d n) * B.q n := by
      have h₁ : β - κ - (β - κ) / 2 = (β - κ) / 2 := by ring
      rw [h₁] at hδq
      exact le_trans (by nlinarith) hδq
    obtain ⟨h₁, v, Q, h₂, h₃, h₄⟩ := exists_three_blocks (g := rem S e (val σ f) n) (T := T n)
      hsub (fun p _ => Nat.mod_lt _ hW) (by positivity) hinv hTn hcard hd0 hd1 hts hq2 hZ
    exact ⟨h₁, (v, Q), h₂, h₃, h₄⟩
  obtain ⟨y, hy⟩ := (h3.mono fun n hn => hn.2).choice
  have hTpos : ∀ᶠ n in 𝒰, 0 < T n := h3.mono fun n hn => hn.1
  let A : Fin 3 → ℕ → ℕ := fun j n => S.lo e n + (y n).1 j.castSucc
  let b : Fin 3 → ℕ → ℕ := fun j n => (y n).1 j.succ - (y n).1 j.castSucc
  let w : Fin 3 → ℕ → ℕ := ![S.W e, T, S.W e]
  let ι : (n : ℕ) → (Fin 3 → ℕ) × (ℕ →₀ ℕ) → (Fin 3 → ℕ) × (ℕ →₀ ℕ) := fun n p =>
    (fun j => S.lo e n + p.1 j, p.2)
  have hι : ∀ n, Function.Injective (ι n) := by
    rintro n ⟨p, z⟩ ⟨p', z'⟩ h
    simp only [ι, Prod.mk.injEq] at h ⊢
    exact ⟨funext fun j => Nat.add_left_cancel (congrFun h.1 j), h.2⟩
  have hδ0 : ∀ᶠ n in 𝒰, 0 < δ n * B.q n := by
    filter_upwards [hδq 1 one_pos, hS.pos e he, eventually_ge 1] with n h₁ h₂ hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hW' : (0 : ℝ) < S.W e n := by exact_mod_cast h₂
    exact lt_of_lt_of_le (by positivity) h₁
  have hlen : ∀ᶠ n in 𝒰, ∀ j, (y n).1 j.castSucc ≤ (y n).1 j.succ ∧
      (b j n : ℝ) = (y n).1 j.succ - (y n).1 j.castSucc ∧ δ n * B.q n ≤ b j n := by
    filter_upwards [hy, hδ0] with n h₁ h₂ j
    have h₃ := (h₁.1 j).1
    have h₄ : (y n).1 j.castSucc ≤ (y n).1 j.succ := by
      have : ((y n).1 j.castSucc : ℝ) ≤ (y n).1 j.succ := by linarith
      exact_mod_cast this
    have h₅ : (b j n : ℝ) = (y n).1 j.succ - (y n).1 j.castSucc := Nat.cast_sub h₄
    exact ⟨h₄, h₅, by rw [h₅]; linarith⟩
  have hw : ∀ j, ∀ᶠ n in 𝒰, 1 ≤ w j n ∧ w j n ≤ S.W e n := by
    have h₁ : ∀ᶠ n in 𝒰, 1 ≤ S.W e n ∧ S.W e n ≤ S.W e n :=
      (hS.pos e he).mono fun n hn => ⟨hn, le_rfl⟩
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨h₁, hTpos.and hTW, h₁, trivial⟩
  have hsub : ∀ j, ∀ᶠ n in 𝒰, S.lo e n ≤ A j n ∧ A j n + b j n ≤ S.hi e n := by
    intro j
    filter_upwards [hy, hlen, B.le_len] with n h₁ h₂ h₃
    have h₄ := (h₁.1 j).2
    have h₅ := (h₂ j).1
    simp only [A, b, Stage.hi]
    omega
  have hgap' : ∀ j, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in 𝒰, (n : ℝ) ^ ε * w j n ≤ b j n := by
    intro j
    refine ⟨(β - κ) / 2, by linarith, ?_⟩
    filter_upwards [hlen, hw j, hδq ((β - κ) / 2) (by linarith)] with n h₁ h₂ h₃
    rw [show β - κ - (β - κ) / 2 = (β - κ) / 2 by ring] at h₃
    refine le_trans ?_ (h₃.trans (h₁ j).2.2)
    gcongr
    exact h₂.2
  have hT' : ∀ᶠ n in 𝒰, ∀ p ∈ (y n).2.image (ι n), p.2 ∈ S.Z e n ∧
      ∀ j, p.1 j ∈ Ico (A j n) (A j n + b j n) ∧ Finsupp.single e (p.1 j) + p.2 ∈ S.Γ n := by
    filter_upwards [hy, hlen, B.mem] with n h₁ h₂ h₃ p hp
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hp
    obtain ⟨h₄, h₅, -⟩ := h₁.2.1 p' hp'
    refine ⟨h₄, fun j => ⟨?_, h₃ _ (h₅ j).2⟩⟩
    have h₆ := mem_Ico.1 (h₅ j).1
    have h₇ := (h₂ j).1
    simp only [ι, A, b, mem_Ico]
    omega
  have hd' : Thick fun n => (#((y n).2.image (ι n)) : ℝ) /
      ((∏ j, (b j n : ℝ)) * #(S.Z e n)) := by
    refine hδ.mono ?_
    filter_upwards [hy, hlen, hδ0, B.Z_ne] with n h₁ h₂ h₃ h₄
    have h₅ : (0 : ℝ) < #(S.Z e n) := by exact_mod_cast h₄.card_pos
    have h₆ : 0 < ∏ j, (b j n : ℝ) := prod_pos fun j _ => lt_of_lt_of_le h₃ (h₂ j).2.2
    rw [card_image_of_injective _ (hι n), le_div_iff₀ (by positivity), ← mul_assoc]
    simp only [(h₂ _).2.1]
    exact h₁.2.2
  obtain ⟨π, S₁, c, hS₁, hx, hO, hc, hcE, -, hlast⟩ := hS.replace he A b w hsub
    (fun j => ((hw j).and (hS.le e he)).mono fun n hn => ⟨hn.1.1, hn.1.2.trans hn.2⟩) hgap'
    ⟨0, rfl⟩ _ hT' hd'
  have hf₁ : ∀ l, f l ∈ S₁.E ∧ f l ≠ c 1 := fun l => by
    obtain ⟨h₁, h₂, -⟩ := hO.mem hx (hf l).1 (hf l).2
    exact ⟨h₁, fun h => (hf l).2 (by rw [← h₂, h, (hcE 1).2.1])⟩
  refine ⟨S₁, c 1, β - 2 * η, hS₁, (hcE 1).1, hf₁, by linarith, ?_, ?_, ?_⟩
  · -- the interval of the middle leaf is long
    rw [(hcE 1).2.2.1, (hcE 1).2.2.2.2]
    filter_upwards [hlen, hTle, hδq (η / 2) (half_pos hη),
      rpow_dominates (show β - η - κ < β - κ - η / 2 by linarith) 2, eventually_ge 1]
      with n h₁ h₂ h₃ h₄ hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    calc (n : ℝ) ^ (β - 2 * η) * (T n : ℝ)
        ≤ (n : ℝ) ^ (β - 2 * η) * (2 * (n : ℝ) ^ (η - κ) * S.W e n) := by gcongr
      _ = 2 * (n : ℝ) ^ (β - η - κ) * S.W e n := by
          rw [show β - η - κ = (β - 2 * η) + (η - κ) by ring, Real.rpow_add hn0]; ring
      _ ≤ (n : ℝ) ^ (β - κ - η / 2) * S.W e n := by gcongr
      _ ≤ δ n * B.q n := h₃
      _ ≤ b 1 n := (h₁ 1).2.2
  · rw [(hcE 1).2.2.1]
    exact hTκ
  -- a splitting of the middle leaf gives a splitting of `e`
  rintro ⟨π', S₂, hS₂, hx', hO', -, hsp⟩
  have hxx := hx.trans hx'
  have h0 := hO'.mem hx' (hcE 0).1 (hc.ne (by decide : (0 : Fin 3) ≠ 1))
  have h2 := hO'.mem hx' (hcE 2).1 (hc.ne (by decide : (2 : Fin 3) ≠ 1))
  have hW0 : S₂.W (c 0) = S.W e := h0.2.2.trans (hcE 0).2.2.1
  have hW2 : S₂.W (c 2) = S.W e := h2.2.2.trans (hcE 2).2.2.1
  have hπ0 : (π ∘ π') (c 0) = e := by rw [Function.comp_apply, h0.2.1, (hcE 0).2.1]
  have hπ2 : (π ∘ π') (c 2) = e := by rw [Function.comp_apply, h2.2.1, (hcE 2).2.1]
  refine ⟨π ∘ π', S₂, hS₂, hxx, hO.trans hx' (hcE 1).2.1 hO',
    ⟨c 0, h0.1, c 2, h2.1, hc.ne (by decide), hπ0, hπ2, hW0, hW2⟩, ?_⟩
  obtain ⟨c₁, hc₁, hπc₁, -⟩ := hx'.wide (c 1) (hcE 1).1
  have hlo₀ := hxx.lo_le _ h0.1
  have hhi₀ := hx'.hi_le _ h0.1
  have hlo₂ := hx'.lo_le _ h2.1
  have hhi₂ := hxx.hi_le _ h2.1
  rw [hπ0] at hlo₀
  rw [h0.2.1] at hhi₀
  rw [h2.2.1] at hlo₂
  rw [hπ2] at hhi₂
  filter_upwards [hsp, hx'.sect, hlast, hy, hlen, B.parity, hxx.usable h0.1 hπ0 hW0,
    hxx.usable h2.1 hπ2 hW2, hlo₀, hhi₀, hlo₂, hhi₂]
    with n hsp hsect hlast hy hlen hpar hu₀ hu₂ hlo₀ hhi₀ hlo₂ hhi₂ φ hφ hu x hxΓ
  -- the three intervals follow each other
  have e₁ : S₁.hi (c 0) n = S₁.lo (c 1) n := by
    rw [Stage.hi, (hcE 0).2.2.2.1, (hcE 0).2.2.2.2, (hcE 1).2.2.2.1]
    have h₁ : (y n).1 0 ≤ (y n).1 1 := (hlen 0).1
    change S.lo e n + (y n).1 0 + ((y n).1 1 - (y n).1 0) = S.lo e n + (y n).1 1
    omega
  have e₂ : S₁.hi (c 1) n = S₁.lo (c 2) n := by
    rw [Stage.hi, (hcE 1).2.2.2.1, (hcE 1).2.2.2.2, (hcE 2).2.2.2.1]
    have h₁ : (y n).1 1 ≤ (y n).1 2 := (hlen 1).1
    change S.lo e n + (y n).1 1 + ((y n).1 2 - (y n).1 1) = S.lo e n + (y n).1 2
    omega
  -- the entries of `x` for the two outer leaves
  have hs := hsect x hxΓ (fun c' => if c' = c 1 then c₁ else c') fun c' hc' => by
    split_ifs with h
    · exact ⟨hc₁, hπc₁.trans h.symm⟩
    · exact ⟨(hO'.mem hx' hc' h).1, (hO'.mem hx' hc' h).2.1⟩
  have hval : ∀ c' ∈ S₁.E, c' ≠ c 1 →
      Finsupp.indicator S₁.E (fun c' _ => x (if c' = c 1 then c₁ else c')) c' = x c' :=
    fun c' h h' => by rw [Finsupp.indicator_of_mem h, ite_eq_right h']
  obtain ⟨p, hp, hpx⟩ := mem_image.1 (hlast _ hs)
  simp only [ι, Prod.mk.injEq] at hpx
  have hp0 : S.lo e n + p.1 0 = x (c 0) :=
    (congrFun hpx.1 0).trans (hval _ (hcE 0).1 (hc.ne (by decide)))
  have hp2 : S.lo e n + p.1 2 = x (c 2) :=
    (congrFun hpx.1 2).trans (hval _ (hcE 2).1 (hc.ne (by decide)))
  have hz : (fun l => p.2 (f l)) = fun l => x (f l) := by
    ext l
    rw [hpx.2, Finsupp.indicator_of_mem (mem_erase.2 ⟨(hf l).2, (hf l).1⟩),
      hval _ (hf₁ l).1 (hf₁ l).2]
  obtain ⟨-, hG, hrem⟩ := hy.2.1 p hp
  have hpar' := hpar _ (hG 0).2 _ (hG 2).2
  simp only [rem, val, hp0, hp2, hz] at hrem hpar'
  by_cases hmid : φ (S₁.hi (c 1) n) ≤ φ (S₁.lo (c 1) n) + S₁.W (c 1) n
  · obtain ⟨c', hc', hcc', h₁⟩ := hsp φ hφ hmid x hxΓ
    exact ⟨c', hc', by rw [Function.comp_apply, hcc', (hcE 1).2.1], h₁⟩
  by_cases h₃ : φ (S₂.lo (c 0) n) ≤ σ n (x (c 0)) (fun l => x (f l)) ∧
      σ n (x (c 0)) (fun l => x (f l)) < φ (S₂.hi (c 0) n)
  · refine ⟨c 2, h2.1, hπ2, hu₂ φ hφ hu, fun h₄ => hmid ?_⟩
    rw [e₁] at hhi₀
    rw [← e₂] at hlo₂
    have h₅ : S₁.lo (c 1) n ≤ S₁.hi (c 1) n := Nat.le_add_right _ _
    have h₆ := mod_add_of_fit hφ hu hlo₀ (hhi₀.trans (h₅.trans hlo₂)) hhi₂ h₃ h₄ hpar'
    have h₇ := hφ hhi₀
    have h₈ := hφ hlo₂
    have h₉ : S₁.W (c 1) n = T n := congrFun (hcE 1).2.2.1 n
    omega
  · exact ⟨c 0, h0.1, hπ0, hu₀ φ hφ hu, h₃⟩

/-- The splitting lemma for leaves of width at most `n ^ (N * (κ / 2))`, by induction on `N`. -/
theorem canSplit_of_width_le (hκ : 0 < κ) (hκ1 : κ ≤ 1) (N : ℕ) : ∀ (S : Stage) (e : ℕ) (β : ℝ),
    S.Good → e ∈ S.E → (∀ l, f l ∈ S.E ∧ f l ≠ e) → κ < β →
    (∀ᶠ n : ℕ in 𝒰, (n : ℝ) ^ β * S.W e n ≤ S.len e n) →
    (∀ᶠ n : ℕ in 𝒰, (S.W e n : ℝ) ≤ (n : ℝ) ^ (N * (κ / 2))) → CanSplit S e σ f := by
  induction N with
  | zero =>
    intro S e β hS he hf hβ hgap hW
    obtain h | ⟨S₁, e₁, β₁, hS₁, he₁, -, -, -, hW₁, -⟩ :=
      canSplit_or_exists_reduction (σ := σ) hS he hf hκ hκ1 hβ hgap
    · exact h
    -- the width of the leaf in the middle would be less than `1`
    · exfalso
      obtain ⟨n, h₁, h₂, h₃, h₄, hn⟩ := (hW.and (hW₁.and ((hS₁.pos e₁ he₁).and
        ((const_le_rpow (half_pos hκ) 2).and (eventually_ge 1))))).exists
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h₅ : (1 : ℝ) ≤ S₁.W e₁ n := by exact_mod_cast h₃
      have h₆ : (n : ℝ) ^ (-(κ / 2)) ≤ 2⁻¹ := by
        rw [Real.rpow_neg hn0.le]
        exact inv_anti₀ two_pos h₄
      simp only [Nat.cast_zero, zero_mul, Real.rpow_zero] at h₁
      have h₇ : (n : ℝ) ^ (-(κ / 2)) * S.W e n ≤ 2⁻¹ * 1 := by gcongr
      linarith
  | succ N ih =>
    intro S e β hS he hf hβ hgap hW
    obtain h | ⟨S₁, e₁, β₁, hS₁, he₁, hf₁, hβ₁, hgap₁, hW₁, h⟩ :=
      canSplit_or_exists_reduction (σ := σ) hS he hf hκ hκ1 hβ hgap
    · exact h
    · refine h (ih S₁ e₁ β₁ hS₁ he₁ hf₁ hβ₁ hgap₁ ?_)
      filter_upwards [hW, hW₁, eventually_ge 1] with n h₁ h₂ hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      calc (S₁.W e₁ n : ℝ) ≤ (n : ℝ) ^ (-(κ / 2)) * S.W e n := h₂
        _ ≤ (n : ℝ) ^ (-(κ / 2)) * (n : ℝ) ^ ((N + 1 : ℕ) * (κ / 2)) := by gcongr
        _ = (n : ℝ) ^ (N * (κ / 2)) := by
            rw [← Real.rpow_add hn0]
            congr 1
            push_cast
            ring

end Split

/-- **The splitting lemma.** Let `e` be a leaf of a good stage, let `σ` be a function, and let `f l`
be other leaves. Then the stage has a good extension that replaces `e` by finitely many leaves, does
not change the other leaves, and splits `e` by `σ` (with the leaves `f l` for the other variables of
`σ`). At least two of the new leaves have the same width as `e`. -/
theorem exists_split {S : Stage} (hS : S.Good) {e : ℕ} (he : e ∈ S.E) {m : ℕ}
    (σ : ℕ → ℕ → (Fin m → ℕ) → ℕ) (f : Fin m → ℕ) (hf : ∀ l, f l ∈ S.E ∧ f l ≠ e) :
    ∃ (π : ℕ → ℕ) (S' : Stage), S'.Good ∧ Ext S π S' ∧ OnlyAt e π S' ∧
      (∃ c ∈ S'.E, ∃ c' ∈ S'.E, c ≠ c' ∧ π c = e ∧ π c' = e ∧
        S'.W c = S.W e ∧ S'.W c' = S.W e) ∧
      Splits S π S' e σ f := by
  obtain ⟨ε, hε, hgap⟩ := hS.gap e he
  have hβ : 0 < min ε 1 := lt_min hε one_pos
  have hκ : 0 < min ε 1 / 2 := half_pos hβ
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / (min ε 1 / 2 / 2))
  rw [div_le_iff₀ (half_pos hκ)] at hN
  refine Split.canSplit_of_width_le hκ (by linarith [min_le_right ε 1]) N S e (min ε 1) hS he hf
    (half_lt_self hβ) ?_ ?_
  · filter_upwards [hgap, eventually_ge 1] with n h₁ hn
    refine le_trans ?_ h₁
    gcongr
    · exact_mod_cast hn
    · exact min_le_left _ _
  · filter_upwards [hS.le e he, eventually_ge 1] with n h₁ hn
    calc (S.W e n : ℝ) ≤ n := by exact_mod_cast h₁
      _ = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (N * (min ε 1 / 2 / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hN

end P0092
