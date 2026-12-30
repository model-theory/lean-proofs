module

public import Formalized.P0102.PropertyU.Reembed
public import Formalized.P0102.PropertyU.Degree
public import Formalized.P0102.PropertyU.Assembly

/-!
# The volume of a tuple

The volume `P0102.vol H a` is the upper limit of `N! h_a(n) / n ^ N`, where `h_a` is the
arithmetic Hilbert function. This file contains its properties. Write
`x_a(n) = N! h_a(n) / n ^ N`.

Elementary statements (no hypothesis on the field):

* `P0102.vol_nonneg`, `P0102.le_vol_of_frequently`, `P0102.frequently_le_of_lt_vol`: the volume
  as an upper limit, for a tuple with `h_a(n) ≤ C n ^ N`.
* `P0102.vol_tpow`: `vol (a ^ ⊗m) = m ^ N vol a`. Proof: `h_{a ^ ⊗m}(n) = h_a(m n)`, and `h_a` is
  nondecreasing, so the upper limit along the multiples of `m` is the upper limit
  (`P0102.limsup_comp_mul_div_pow`).
* `P0102.mul_Deg_le_vol_add`: the passage to the limit in an inequality between the Hilbert
  function of a tuple and the arithmetic Hilbert function of another tuple.
* `P0102.le_vol_tmul_const`: `N Deg a h(c) ≤ vol (a ⊗ c)` for a constant tuple `c`. Proof:
  `h_{a ⊗ c}(n) = h_a(n) + n r_a(n) h(c)` and `h_a ≥ 0`.
* `P0102.secHeight_zero`: `h_a(0) = 0`, because `1` is the only monomial of degree `0`.

Statements that use re-embedding, for a countable algebraically closed field with an element of
positive height and with condition (S):

* `P0102.le_of_frequently_le_secHeight`: if `v₀ ≤ x_a(n)` for infinitely many `n`, then
  `v₀ ≤ N ℓ(a) Deg a` (Corollary 5.11 of the paper). Proof: otherwise `P0102.reembed` with
  `ℓ(a) < s < v₀ / (N Deg a)` gives a tuple of negative height.
* `P0102.exists_secHeight_le`: so `h_a(n) ≤ C n ^ N` for an embedding tuple, and
  `P0102.vol_le`: `vol a ≤ N ℓ(a) Deg a`.
* `P0102.exists_point_le_vol`: for an embedding tuple `a`, a tuple `B` of nonzero elements of `R`
  and `g ≠ 0` there is a point `φ` over `K` outside `g = 0` with
  `N * Deg a * h(φ ∘ B) ≤ vol (a ⊗ B) + ε`. This is the limit of
  `P0102.exists_point_le_secHeight`.
-/

@[expose] public noncomputable section

open Filter

universe w

namespace P0102

section Elementary

variable {e : ℝ} {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] (H : GVFHeight e K)
  {ι κ : Type*} [Finite ι] [Finite κ]

theorem factorial_mul_secHeight_nonneg (a : ι → F) (n : ℕ) :
    0 ≤ (dimF K F + 1).factorial * secHeight H a n :=
  mul_nonneg (Nat.cast_nonneg _) (secHeight_nonneg H a n)

/-- The sequence whose upper limit is the volume is bounded, if the arithmetic Hilbert function
grows at most like `n ^ N`. -/
theorem isBoundedUnder_secHeight {a : ι → F}
    (hb : ∃ C : ℝ, ∀ n : ℕ, secHeight H a n ≤ C * (n : ℝ) ^ (dimF K F + 1)) :
    IsBoundedUnder (· ≤ ·) atTop fun n : ℕ =>
      (dimF K F + 1).factorial * secHeight H a n / (n : ℝ) ^ (dimF K F + 1) := by
  obtain ⟨C, hC⟩ := hb
  refine isBoundedUnder_of_eventually_le (a := (dimF K F + 1).factorial * C) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC n) (Nat.cast_nonneg _)

/-- The volume is not negative. -/
theorem vol_nonneg {a : ι → F}
    (hb : ∃ C : ℝ, ∀ n : ℕ, secHeight H a n ≤ C * (n : ℝ) ^ (dimF K F + 1)) : 0 ≤ vol H a :=
  limsup_div_pow_nonneg (factorial_mul_secHeight_nonneg H a) (isBoundedUnder_secHeight H hb)

/-- A number that is at most `N! h_a(n) / n ^ N` for infinitely many `n` is at most the volume. -/
theorem le_vol_of_frequently {a : ι → F}
    (hb : ∃ C : ℝ, ∀ n : ℕ, secHeight H a n ≤ C * (n : ℝ) ^ (dimF K F + 1)) {v : ℝ}
    (hv : ∃ᶠ n : ℕ in atTop,
      v ≤ (dimF K F + 1).factorial * secHeight H a n / (n : ℝ) ^ (dimF K F + 1)) :
    v ≤ vol H a :=
  le_limsup_of_frequently_le hv (isBoundedUnder_secHeight H hb)

/-- A number less than the volume is at most `N! h_a(n) / n ^ N` for infinitely many `n`. -/
theorem frequently_le_of_lt_vol {a : ι → F} {v : ℝ} (hv : v < vol H a) :
    ∃ᶠ n : ℕ in atTop,
      v ≤ (dimF K F + 1).factorial * secHeight H a n / (n : ℝ) ^ (dimF K F + 1) :=
  (frequently_lt_of_lt_limsup (isCoboundedUnder_div_pow (factorial_mul_secHeight_nonneg H a))
    hv).mono fun _ => le_of_lt

/-- The volume of the tuple of the products of `m` entries is `m ^ N vol a`. -/
theorem vol_tpow {a : ι → F} {i : ι} (hi : a i ≠ 0)
    (hb : ∃ C : ℝ, ∀ n : ℕ, secHeight H a n ≤ C * (n : ℝ) ^ (dimF K F + 1)) {m : ℕ}
    (hm : 0 < m) : vol H (tpow a m) = (m : ℝ) ^ (dimF K F + 1) * vol H a := by
  simp only [vol, secHeight_tpow]
  exact limsup_comp_mul_div_pow (factorial_mul_secHeight_nonneg H a)
    (fun n n' _ h => mul_le_mul_of_nonneg_left (secHeight_mono H hi h) (Nat.cast_nonneg _))
    (isBoundedUnder_secHeight H hb) hm

/-- The passage to the limit in an inequality between the Hilbert function of `a` and the
arithmetic Hilbert function of `b`. -/
theorem mul_Deg_le_vol_add (hF : Algebra.trdeg K F < Cardinal.aleph0) (a : ι → F) {b : κ → F}
    (hb : ∃ C : ℝ, ∀ n : ℕ, secHeight H b n ≤ C * (n : ℝ) ^ (dimF K F + 1)) {c ε : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ᶠ n : ℕ in atTop,
      c * ((dimF K F).factorial * (secRank K a n : ℝ) / (n : ℝ) ^ dimF K F) ≤
        (dimF K F + 1).factorial * secHeight H b n / (n : ℝ) ^ (dimF K F + 1) + ε) :
    c * Deg K a ≤ vol H b + ε := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hc1 : 0 < c + 1 := by linarith
  have h1 : c * (Deg K a - η / (c + 1)) - ε ≤ vol H b := by
    refine le_vol_of_frequently H hb ?_
    refine ((frequently_le_secRank hF a (div_pos hη hc1)).and_eventually h).mono fun n hn => ?_
    linarith [mul_le_mul_of_nonneg_left hn.1 hc]
  have h2 : c * (η / (c + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ hc1]
    nlinarith
  linarith [mul_sub c (Deg K a) (η / (c + 1))]

/-- The volume of the product with a constant tuple `c` is at least `N Deg a h(c)`. -/
theorem le_vol_tmul_const (hF : Algebra.trdeg K F < Cardinal.aleph0) (a : ι → F) {c : κ → K}
    (hc : c ≠ 0)
    (hb : ∃ C : ℝ, ∀ n : ℕ, secHeight H (tmul a (algebraMap K F ∘ c)) n ≤
      C * (n : ℝ) ^ (dimF K F + 1)) :
    (dimF K F + 1 : ℕ) * Deg K a * H.height c ≤ vol H (tmul a (algebraMap K F ∘ c)) := by
  have h0 := H.height_nonneg hc
  have h := mul_Deg_le_vol_add H hF a hb (c := (dimF K F + 1 : ℕ) * H.height c) (ε := 0)
    (by positivity) ?_
  · rwa [add_zero, mul_right_comm] at h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [add_zero, secHeight_tmul_const H a hc, Nat.factorial_succ, pow_succ, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_mul]
  have h1 := secHeight_nonneg H a n
  have h2 : 0 ≤ ((dimF K F + 1 : ℕ) : ℝ) * (dimF K F).factorial * secHeight H a n *
    (n : ℝ) ^ dimF K F := by positivity
  linarith

/-- The Plücker height of a subspace of a coordinate space with at most one coordinate is `0`. -/
theorem GVFHeight.subHeight_of_subsingleton [Subsingleton ι] (U : Submodule K (ι → K)) :
    H.subHeight U = 0 := by
  have h : minors (Matrix.of fun i (j : Fin (Module.finrank K U)) =>
      (Module.finBasis K U j : ι → K) i) ≠ 0 :=
    minors_ne_zero ((Module.finBasis K U).linearIndependent.map' U.subtype U.ker_subtype)
  obtain ⟨f, hf⟩ := Function.ne_iff.1 h
  let : Unique (Fin (Module.finrank K U) → ι) := ⟨⟨f⟩, fun _ => Subsingleton.elim _ _⟩
  exact H.height_of_unique hf

/-- The arithmetic Hilbert function is `0` in degree `0`: the only monomial is `1`. -/
theorem secHeight_zero (a : ι → F) : secHeight H a 0 = 0 := by
  have h : ∀ m : Bigraded.Mon ι Empty 0 0, m.1 = 0 := fun m => by
    have := Finsupp.nonTorsionWeight_of ℕ (w := fun _ : ι ⊕ Empty => 1) fun _ => one_ne_zero
    exact (Finsupp.weight_eq_zero_iff_eq_zero _).1 (Bigraded.degree_eq_of_weight_eq m.2)
  have : Subsingleton (Bigraded.Mon ι Empty 0 0) :=
    ⟨fun m m' => Subtype.ext ((h m).trans (h m').symm)⟩
  exact H.subHeight_of_subsingleton _

end Elementary

variable {e : ℝ} {K : Type w} [Field K] [Countable K] [IsAlgClosed K] (H : GVFHeight e K)
  (hpos : ∃ x, 0 < H.ht x) (hS : H.HasS) (R : Type w) [CommRing R] [IsDomain R] [Algebra K R]
  [Algebra.FiniteType K R] (ℓ : GVFHeight e (FractionRing R))
  (hℓ : ∀ {n : ℕ} (x : Fin n → K), ℓ.toFun (algebraMap K (FractionRing R) ∘ x) = H.toFun x)
  {ι κ : Type*} [Finite ι] [Finite κ]

include hpos hS hℓ

/-- Corollary 5.11 of the paper: a lower bound for the volume of an embedding tuple is at most
`N ℓ(a) Deg a`. -/
theorem le_of_frequently_le_secHeight {a : ι → FractionRing R} (ha : IsEmb K a) {v₀ : ℝ}
    (hv : ∃ᶠ n : ℕ in atTop, v₀ ≤ (dimF K (FractionRing R) + 1).factorial * secHeight H a n /
      (n : ℝ) ^ (dimF K (FractionRing R) + 1)) :
    v₀ ≤ (dimF K (FractionRing R) + 1 : ℕ) * ℓ.height a * Deg K a := by
  by_contra! hlt
  have hD : 0 < Deg K a := Deg_pos (trdeg_fractionRing_lt_aleph0 K R) ha
  have hN : (0 : ℝ) < (dimF K (FractionRing R) + 1 : ℕ) := by positivity
  have ha0 : 0 ≤ ℓ.height a := by
    obtain ⟨i⟩ := ha.1
    exact ℓ.height_nonneg fun h => ha.2.1 i (congrFun h i)
  -- a number `s` between `ℓ(a)` and `v₀ / (N Deg a)`
  obtain ⟨s, hs, hs'⟩ := exists_between
    (show ℓ.height a < v₀ / ((dimF K (FractionRing R) + 1 : ℕ) * Deg K a) by
      rw [lt_div_iff₀ (by positivity)]
      linarith)
  rw [lt_div_iff₀ (by positivity)] at hs'
  obtain ⟨m, p, k, -, hp, -, -, hle⟩ := reembed H hpos hS R ℓ hℓ ha (ha0.trans hs.le) hv
    (show 0 < v₀ - (dimF K (FractionRing R) + 1 : ℕ) * s * Deg K a by linarith)
    (δ := (s - ℓ.height a) / 2) (by linarith)
  have hp0 : 0 ≤ ℓ.height p := by
    obtain ⟨i⟩ := hp.1
    exact ℓ.height_nonneg fun h => hp.2.1 i (congrFun h i)
  linarith [div_nonneg hp0 (Nat.cast_nonneg (α := ℝ) k)]

/-- The arithmetic Hilbert function of an embedding tuple grows at most like `n ^ N`. -/
theorem exists_secHeight_le {a : ι → FractionRing R} (ha : IsEmb K a) :
    ∃ C : ℝ, ∀ n : ℕ, secHeight H a n ≤ C * (n : ℝ) ^ (dimF K (FractionRing R) + 1) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
      (dimF K (FractionRing R) + 1).factorial * secHeight H a n /
        (n : ℝ) ^ (dimF K (FractionRing R) + 1) < B := by
    refine ⟨(dimF K (FractionRing R) + 1 : ℕ) * ℓ.height a * Deg K a + 1, ?_⟩
    by_contra hcon
    have h := le_of_frequently_le_secHeight H hpos hS R ℓ hℓ ha
      ((not_eventually.1 hcon).mono fun n hn => not_lt.1 hn)
    linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hB
  -- the sum takes care of the degrees below `n₀`
  have hsum : 0 ≤ ∑ k ∈ Finset.range n₀, secHeight H a k :=
    Finset.sum_nonneg fun k _ => secHeight_nonneg H a k
  refine ⟨|B| + ∑ k ∈ Finset.range n₀, secHeight H a k, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [secHeight_zero]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (dimF K (FractionRing R) + 1) :=
    one_le_pow₀ (by exact_mod_cast hn)
  rcases lt_or_ge n n₀ with hlt | hge
  · calc secHeight H a n ≤ ∑ k ∈ Finset.range n₀, secHeight H a k :=
          Finset.single_le_sum (fun k _ => secHeight_nonneg H a k) (Finset.mem_range.2 hlt)
      _ ≤ (|B| + ∑ k ∈ Finset.range n₀, secHeight H a k) * 1 := by
          rw [mul_one]
          exact le_add_of_nonneg_left (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hn1 (by positivity)
  · have h2 := hn₀ n hge
    rw [div_lt_iff₀ (by positivity)] at h2
    have h3 : (1 : ℝ) ≤ (dimF K (FractionRing R) + 1).factorial := by
      exact_mod_cast Nat.factorial_pos _
    calc secHeight H a n ≤ (dimF K (FractionRing R) + 1).factorial * secHeight H a n :=
          le_mul_of_one_le_left (secHeight_nonneg H a n) h3
      _ ≤ B * (n : ℝ) ^ (dimF K (FractionRing R) + 1) := h2.le
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [le_abs_self B]

/-- The volume of an embedding tuple is at most `N ℓ(a) Deg a`. -/
theorem vol_le {a : ι → FractionRing R} (ha : IsEmb K a) :
    vol H a ≤ (dimF K (FractionRing R) + 1 : ℕ) * ℓ.height a * Deg K a :=
  le_of_forall_lt_imp_le_of_dense fun _ hv =>
    le_of_frequently_le_secHeight H hpos hS R ℓ hℓ ha (frequently_le_of_lt_vol H hv)

/-- A point whose height is bounded by a volume: for an embedding tuple `a`, a tuple `B` of
nonzero elements of `R` and `g ≠ 0` there is a point `φ` over `K` with `φ g ≠ 0`, `φ ∘ B ≠ 0` and
`N * Deg a * h(φ ∘ B) ≤ vol (a ⊗ B) + ε`. -/
theorem exists_point_le_vol [Nonempty κ] {a : ι → FractionRing R} (ha : IsEmb K a) (B : κ → R)
    (hB : ∀ j, B j ≠ 0) {g : R} (hg : g ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : R →ₐ[K] K, φ g ≠ 0 ∧ (∃ j, φ (B j) ≠ 0) ∧
      (dimF K (FractionRing R) + 1 : ℕ) * Deg K a * H.height (fun j => φ (B j)) ≤
        vol H (tmul a fun j => algebraMap R (FractionRing R) (B j)) + ε := by
  obtain ⟨φ, hφg, ⟨j, hj⟩, h⟩ := exists_point_le_secHeight H ha B hB hg hε
  refine ⟨φ, hφg, ⟨j, hj⟩, ?_⟩
  have h0 : 0 ≤ H.height fun j => φ (B j) := H.height_nonneg fun h => hj (congrFun h j)
  have hb := exists_secHeight_le H hpos hS R ℓ hℓ (ha.tmul fun j =>
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 (hB j))
  have h1 := mul_Deg_le_vol_add H (trdeg_fractionRing_lt_aleph0 K R) a hb
    (c := (dimF K (FractionRing R) + 1 : ℕ) * H.height fun j => φ (B j)) (ε := ε) (by positivity)
    (h.mono fun n hn => by rwa [mul_right_comm] at hn)
  rwa [mul_right_comm] at h1

end P0102
