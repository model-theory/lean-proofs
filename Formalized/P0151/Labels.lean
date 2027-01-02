module

public import Formalized.P0151.Cluster
public import Formalized.P0151.Fourier
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Ring

/-!
# Recovering the labels i(i + 1) from two runs of primes

First choose a modulus divisible by a prescribed positive integer. The translates of the
desired labels are coprime to the modulus, while a prime factor of the modulus rules out
every intervening nonlabel. The first step uses the observation of Fazekas and Manea
(Which Skolem Relations Can Be Added to Addition?, 2612.13159v1, Skolem.UnaryDense)
that the pronic polynomial misses a residue modulo each prime.

In the decoding step it suffices to select one prime from each run. Every pair, even
when its members come from different positions, gives the prescribed residue modulo q.
Only in the converse direction do we use the two entries at *the same* position.
-/

@[expose] public section

namespace P0151

/-- Parameters are the endpoints of two runs, their origins, the cyclic width N,
the translation c, the largest label and the modulus q. The three equalities account
for no wrap, a positive wrap and a negative wrap, all using addition on naturals. -/
def collected (v : Fin 10 → ℕ) (h : ℕ) : Prop :=
  h ≤ v 8 ∧ ∃ x y p : ℕ,
    (x.Prime ∧ v 0 ≤ x ∧ x ≤ v 1) ∧ (y.Prime ∧ v 2 ≤ y ∧ y ≤ v 3) ∧
    p.Prime ∧ v 9 < p ∧
    (p + x + v 5 = v 7 + h + y + v 4 ∨ p + x + v 5 + v 6 = v 7 + h + y + v 4 ∨
      p + x + v 5 = v 7 + h + y + v 4 + v 6)

/-- For every positive length, one tuple of ten parameters defines exactly
the corresponding finite initial segment of the pronic numbers. -/
def HasLabels : Prop :=
  ∀ k : ℕ, 0 < k → ∃ v : Fin 10 → ℕ, ∀ h, collected v h ↔ ∃ i ≤ k, i * (i + 1) = h

/-- The map t ↦ -t(t + 1) identifies 0 and -1 and hence misses a value. -/
private theorem missed (p : ℕ) : ∃ c : ℕ, p.Prime → ∀ i : ℕ, ¬p ∣ c + i * (i + 1) := by
  by_cases hp : p.Prime
  · let : Fact (1 < p) := ⟨hp.one_lt⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    let f : ZMod p → ZMod p := fun t => -(t * (t + 1))
    have hs : ¬Function.Surjective f := by
      intro s
      have eq : (-1 : ZMod p) = 0 :=
        (Finite.injective_iff_surjective.mpr s) (by simp [f])
      exact neg_ne_zero.mpr one_ne_zero eq
    obtain ⟨z, hz⟩ := not_forall.mp hs
    refine ⟨z.val, fun _ i hi => hz ⟨i, ?_⟩⟩
    have e := (ZMod.natCast_eq_zero_iff _ p).mpr hi
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at e
    exact (eq_neg_of_add_eq_zero_left e).symm
  · exact ⟨0, fun h => (hp h).elim⟩

/-- Handle all prime factors of the prescribed divisor simultaneously. -/
private theorem initialize_labels (D : ℕ) (hD : 0 < D) :
    ∃ c : ℕ, ∀ i : ℕ, Nat.Coprime (c + i * (i + 1)) D := by
  choose r hr using missed
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset r id D.primeFactors
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun _ h _ g ne =>
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors h)
        (Nat.prime_of_mem_primeFactors g)).mpr ne)
  refine ⟨c, fun i => Nat.Coprime.symm (Nat.coprime_of_dvd fun p hp hd => ?_)⟩
  have e : c ≡ r p [MOD p] := hc p (Nat.mem_primeFactors.mpr ⟨hp, hd, hD.ne'⟩)
  exact fun t => hr p hp i (((e.add_right _).dvd_iff (dvd_refl p)).mp t)

/-- Prescribe the residue of c modulo one fresh prime for each unwanted h.
Old congruences and coprimality conditions are retained at every step. -/
theorem prepare (k D : ℕ) (hD : 0 < D) :
    ∃ q c : ℕ, 0 < q ∧ D ∣ q ∧
      (∀ i ≤ k, Nat.Coprime (c + i * (i + 1)) q) ∧
      (∀ h ≤ k * (k + 1), (¬∃ i ≤ k, i * (i + 1) = h) →
        ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ p ∣ c + h) := by
  have aux (m : ℕ) : ∃ q c : ℕ, 0 < q ∧ D ∣ q ∧
      (∀ i ≤ k, Nat.Coprime (c + i * (i + 1)) q) ∧
      (∀ h < m, (¬∃ i ≤ k, i * (i + 1) = h) →
        ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ p ∣ c + h) := by
    induction m with
    | zero =>
      obtain ⟨c, hc⟩ := initialize_labels D hD
      exact ⟨D, c, hD, dvd_rfl, fun i _ => hc i, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      obtain ⟨q, c, hq, hd, cop, sieve⟩ := ih
      by_cases lab : ∃ i ≤ k, i * (i + 1) = m
      · refine ⟨q, c, hq, hd, cop, fun h hh nh => ?_⟩
        exact sieve h (lt_of_le_of_ne (Nat.le_of_lt_succ hh) (by rintro rfl; contradiction)) nh
      obtain ⟨p, big, hp⟩ := Nat.exists_infinite_primes (q + k * (k + 1) + m + 1)
      have co := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq (by omega : q < p))
      obtain ⟨z, old, new⟩ := Nat.chineseRemainder co.symm c (p-m)
      have dp : p ∣ z + m := by
        have e := new.add_right m
        rw [Nat.sub_add_cancel (by omega)] at e
        exact (e.dvd_iff dvd_rfl).mpr dvd_rfl
      refine ⟨q * p, z, Nat.mul_pos hq hp.pos, dvd_mul_of_dvd_left hd _,
        fun i hi => Nat.Coprime.mul_right ?_ ?_, fun h hh nh => ?_⟩
      · rw [Nat.coprime_iff_gcd_eq_one, (old.add_right _).gcd_eq]
        exact cop i hi
      · apply Nat.Coprime.symm
        apply hp.coprime_iff_not_dvd.mpr
        intro div
        have less : i * (i + 1) ≤ k * (k + 1) := Nat.mul_le_mul hi (Nat.succ_le_succ hi)
        have e := Nat.ModEq.add_left_cancel' z
          (div.modEq_zero_nat.trans dp.modEq_zero_nat.symm)
        exact lab ⟨i, hi, e.eq_of_lt_of_lt (by omega) (by omega)⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hh) with lt | rfl
        · obtain ⟨r, prime, dr, dc⟩ := sieve h lt nh
          exact ⟨r, prime, dvd_mul_of_dvd_left dr _, ((old.add_right _).dvd_iff dr).mpr dc⟩
        · exact ⟨p, hp, dvd_mul_left _ _, dp⟩
  obtain ⟨q, c, hq, hd, cop, sieve⟩ := aux (k * (k + 1) + 1)
  exact ⟨q, c, hq, hd, cop, fun h hh => sieve h (Nat.lt_succ_of_le hh)⟩

/-- When both sides are below twice the period, equality modulo the period
is one of three equalities involving addition alone. -/
private theorem unwrap {N u v : ℕ} (e : u ≡ v [MOD N]) (hu : u < N + N) (hv : v < N + N) :
    u = v ∨ u + N = v ∨ u = v + N := by
  have step {x y : ℕ} (a : x < y) (b : y < N + N) (eq : x ≡ y [MOD N]) : x + N = y := by
    have h : x + N ≡ y [MOD N] := Nat.add_modEq_right.trans eq
    exact le_antisymm (h.le_of_lt_add (by omega)) (h.symm.le_of_lt_add (by omega))
  rcases lt_trichotomy u v with lt | eq | gt
  · exact .inr (.inl (step lt hv e))
  · exact .inl eq
  · exact .inr (.inr (step gt hu e.symm).symm)

/-- A prime given by PrimeShift lifts to one of the equalities in the decoder.
The common position s and the two origins A, B cancel out. -/
private theorem same_position {q M r : ℕ} [NeZero M] (hq : 0 < q) (hr : r < q * M)
    (x y : ZMod M) (g : PrimeShift (q := q) (M := M) r (y - x).val)
    (s A B : ℕ) :
    let a := A + q * (s * M + x.val + 1)
    let b := B + q * (s * M + y.val + 1)
    ∃ p : ℕ, p.Prime ∧ q < p ∧
      (p + a + B = r + b + A ∨ p + a + B + q * M = r + b + A ∨ p + a + B = r + b + A + q * M) := by
  obtain ⟨p, hp, lo, hi, e⟩ := g
  have t : (y-x).val + x.val ≡ y.val [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_add_cancel]
  have f : p + q * x.val ≡ r + q * y.val [MOD q * M] := by
    apply (e.add_right _).trans
    rw [Nat.add_assoc, ← Nat.mul_add]
    exact (t.mul_left' q).add_left r
  have lx := Nat.mul_lt_mul_of_pos_left x.val_lt hq
  have ly := Nat.mul_lt_mul_of_pos_left y.val_lt hq
  have wrap := unwrap f (by omega) (by omega)
  dsimp only
  refine ⟨p, hp, lo, ?_⟩
  simp only [Nat.mul_add, Nat.mul_one]
  omega

/-- In the reverse direction, the two positions can be arbitrary. -/
private theorem any_positions {q M p r x y A B : ℕ}
    (hx : x ≡ A [MOD q]) (hy : y ≡ B [MOD q])
    (e : p + x + B = r + y + A ∨ p + x + B + q * M = r + y + A ∨ p + x + B = r + y + A + q * M) :
    p ≡ r [MOD q] := by
  have f : p + x + B ≡ r + y + A [MOD q] := by
    rcases e with eq | eq | eq
    · exact eq ▸ Nat.ModEq.rfl
    · rw [← eq]
      exact Nat.left_modEq_add_iff.mpr (dvd_mul_right _ _)
    · rw [eq]
      exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  rw [Nat.add_assoc p, Nat.add_assoc r] at f
  have u : x + B ≡ y + A [MOD q] := by
    rw [Nat.add_comm y]
    exact hx.add hy.symm
  exact Nat.ModEq.add_right_cancel u f

/-- Extract exactly the labels i(i + 1) for 0 ≤ i ≤ k. The parameters are
ordinary natural numbers of fixed arity, independent of k. -/
theorem collect_labels {k K q M c A B : ℕ} [NeZero M]
    {a b : ℕ → ℕ} {f : Fin (k + 1) → Fin K} {x y : Fin K → ZMod M}
    (hq : 0 < q) (hN : c + k * (k + 1) < q * M)
    (exclude : ∀ h ≤ k * (k + 1), (¬∃ i ≤ k, i * (i + 1) = h) →
        ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ p ∣ c + h)
    (ra : PrimeRun k a) (rb : PrimeRun k b)
    (ha : ∀ i : Fin (k + 1), a i.val = A + q * ((f i).val * M + (x (f i)).val + 1))
    (hb : ∀ i : Fin (k + 1), b i.val = B + q * ((f i).val * M + (y (f i)).val + 1))
    (good : ∀ i : Fin (k + 1),
      PrimeShift (q := q) (M := M) (c + i.val * (i.val + 1)) (y (f i) - x (f i)).val) :
    ∃ v : Fin 10 → ℕ, ∀ h, collected v h ↔ ∃ i ≤ k, i * (i + 1) = h := by
  refine ⟨![a 0, a k, b 0, b k, A, B, q * M, c, k * (k + 1), q], fun h => ?_⟩
  change (h ≤ k * (k + 1) ∧ ∃ u v p : ℕ,
    (u.Prime ∧ a 0 ≤ u ∧ u ≤ a k) ∧ (v.Prime ∧ b 0 ≤ v ∧ v ≤ b k) ∧
    p.Prime ∧ q < p ∧
    (p + u + B = c + h + v + A ∨ p + u + B + q * M = c + h + v + A ∨
      p + u + B = c + h + v + A + q * M)) ↔ _
  constructor
  · rintro ⟨hh, u, v, p, hu, hv, hp, lo, e⟩
    obtain ⟨i, hi, rfl⟩ := (ra.mem_iff u).mp hu
    obtain ⟨j, hj, rfl⟩ := (rb.mem_iff v).mp hv
    have ea : a i ≡ A [MOD q] := by
      rw [ha ⟨i, Nat.lt_succ_of_le hi⟩]
      exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
    have eb : b j ≡ B [MOD q] := by
      rw [hb ⟨j, Nat.lt_succ_of_le hj⟩]
      exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
    by_contra nonlabel
    obtain ⟨r, hr, dq, dc⟩ := exclude h hh nonlabel
    have dv := ((any_positions ea eb e).dvd_iff dq).mpr dc
    have eq := (hp.dvd_iff_eq hr.ne_one).mp dv
    exact lo.not_ge (eq.symm ▸ Nat.le_of_dvd hq dq)
  · rintro ⟨i, hi, rfl⟩
    have bound := Nat.mul_le_mul hi (Nat.succ_le_succ hi)
    let j : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have lt : c + j.val * (j.val + 1) < q * M := (Nat.add_le_add_left bound c).trans_lt hN
    refine ⟨bound, a j.val, b j.val, ?_⟩
    obtain ⟨p, hp, lo, e⟩ :=
      same_position hq lt (x (f j)) (y (f j)) (good j) (f j).val A B
    refine ⟨p, (ra.mem_iff _).mpr ⟨i, hi, rfl⟩, (rb.mem_iff _).mpr ⟨i, hi, rfl⟩, hp, lo, ?_⟩
    rw [ha, hb]
    exact e

end P0151
