module

public import Formalized.P0087.Elimination.Averaging
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Valuation.Algebraic

/-!
# Roots of automorphisms modulo automorphisms that preserve leading terms

Let `B` be a field with a valuation `v`, and let `B` be algebraic over a subfield `F`. Let `s` and
`t` be automorphisms of the valued field `B` over `F` that induce the map `x ↦ x ^ q` on the residue
field. Suppose that every value of an element of `F` is the `(q - 1)`-th power of such a value. (We
write values multiplicatively.) We show that there is an automorphism `e` of the valued field `B`
over `F` that acts trivially on the residue field and for which `(e x / x) ^ (q - 1)` and
`t (s⁻¹ x) / x` have the same residue, for all `x ≠ 0` (`P0087.exists_root_of_isFrobeniusLift`).

Let `d = t s⁻¹`, and let `r = q - 1`. The residue of `d x / x` is a root of unity. Its order is
prime to `r`, because the value of `x ^ n` is the value of an element of `F` for some number `n`
that is prime to `r`. If this order divides `j!`, then `r ^ j! ≡ 1` modulo this order. So for `e` we
can take a limit of the automorphisms `d ^ (r ^ (j! - 1))`. For `q = 2` one can take `e = d`.
-/

@[expose] public section

open HahnField Filter

namespace P0087

variable {F B : Type*} [Field F] [Field B] [Algebra F B] {V : ValuationSubring B}

/-- **Limits of automorphisms.** Let `B` be algebraic over `F`, let `g i` be automorphisms of `B`
over `F`, and let `D` be an ultrafilter on the set of indices. Then there is an automorphism `e`
over `F` such that for every `y` the elements `g i y` and `e y` are equal for almost all `i`. -/
theorem exists_algEquiv_eventually_apply_eq [Algebra.IsAlgebraic F B] {ι : Type*}
    (D : Ultrafilter ι) (g : ι → B ≃ₐ[F] B) :
    ∃ e : B ≃ₐ[F] B, ∀ y, ∀ᶠ i in (D : Filter ι), g i y = e y := by
  have hlim (y : B) : ∃ z, ∀ᶠ i in (D : Filter ι), g i y = z := by
    have h1 : ∀ᶠ i in (D : Filter ι), ∃ z ∈ (minpoly F y).rootSet B, g i y = z :=
      .of_forall fun i => ⟨_, by
        rw [Polynomial.mem_rootSet]
        refine ⟨minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic y).isIntegral, ?_⟩
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero], rfl⟩
    obtain ⟨z, -, hz⟩ :=
      (Ultrafilter.eventually_exists_mem_iff ((minpoly F y).rootSet_finite B)).1 h1
    exact ⟨z, hz⟩
  choose θ hθ using hlim
  let φ : B →ₐ[F] B :=
    { toFun := θ
      map_one' := by
        obtain ⟨i, hi⟩ := (hθ 1).exists
        rw [← hi, map_one]
      map_mul' := fun x y => by
        obtain ⟨i, ⟨hi, hi'⟩, hi''⟩ := (((hθ (x * y)).and (hθ x)).and (hθ y)).exists
        rw [← hi, ← hi', ← hi'', map_mul]
      map_zero' := by
        obtain ⟨i, hi⟩ := (hθ 0).exists
        rw [← hi, map_zero]
      map_add' := fun x y => by
        obtain ⟨i, ⟨hi, hi'⟩, hi''⟩ := (((hθ (x + y)).and (hθ x)).and (hθ y)).exists
        rw [← hi, ← hi', ← hi'', map_add]
      commutes' := fun a => by
        obtain ⟨i, hi⟩ := (hθ (algebraMap F B a)).exists
        rw [← hi, AlgEquiv.commutes] }
  exact ⟨AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ), hθ⟩

/-- If `s` and `t` induce the map `x ↦ x ^ q` on the residue field, then `t s⁻¹` acts trivially on
the residue field. -/
theorem isFrobeniusLift_mul_inv {q : ℕ} {s t : B ≃ₐ[F] B}
    (hs : IsFrobeniusLift q V (s : B ≃+* B)) (ht : IsFrobeniusLift q V (t : B ≃+* B)) :
    IsFrobeniusLift 1 V ((t * s⁻¹ : B ≃ₐ[F] B) : B ≃+* B) := by
  have h1 (x : B) : s (s⁻¹ x) = x := s.apply_symm_apply x
  have h2 (x : B) : s⁻¹ x ∈ V ↔ x ∈ V := by
    have h := hs.mem_iff (s⁻¹ x)
    rw [show (s : B ≃+* B) (s⁻¹ x) = x from h1 x] at h
    exact h.symm
  refine ⟨fun x => (ht.mem_iff (s⁻¹ x)).trans (h2 x), fun x hx => ?_⟩
  have h3 := ht.lt_one _ ((h2 x).2 hx)
  have h4 := hs.lt_one _ ((h2 x).2 hx)
  rw [show (s : B ≃+* B) (s⁻¹ x) = x from h1 x] at h4
  change V.valuation (t (s⁻¹ x) - x ^ 1) < 1
  rw [pow_one, show t (s⁻¹ x) - x = (t (s⁻¹ x) - s⁻¹ x ^ q) - (x - s⁻¹ x ^ q) by ring]
  exact V.valuation.map_sub_lt h3 h4

theorem isFrobeniusLift_one_pow {d : B ≃ₐ[F] B} (hd : IsFrobeniusLift 1 V (d : B ≃+* B)) (k : ℕ) :
    IsFrobeniusLift 1 V ((d ^ k : B ≃ₐ[F] B) : B ≃+* B) := by
  induction k with
  | zero => exact ⟨fun x => Iff.rfl, fun x _ => by simp⟩
  | succ k ih =>
    have h1 (x : B) : (d ^ (k + 1)) x = d ((d ^ k) x) := by rw [pow_succ']; rfl
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · change (d ^ (k + 1)) x ∈ V ↔ x ∈ V
      rw [h1]
      exact (hd.mem_iff _).trans (ih.mem_iff x)
    · change V.valuation ((d ^ (k + 1)) x - x ^ 1) < 1
      rw [h1, show d ((d ^ k) x) - x ^ 1 =
        (d ((d ^ k) x) - ((d ^ k) x) ^ 1) + ((d ^ k) x - x ^ 1) by ring]
      exact V.valuation.map_add_lt (hd.lt_one _ ((ih.mem_iff x).2 hx)) (ih.lt_one x hx)

/-- If the value of every element of `F` is the `r`-th power of the value of an element of `F`, then
every `x ≠ 0` in `B` has a power `x ^ n`, with a number `n` that is prime to `r`, whose value is the
value of an element of `F`. -/
theorem exists_coprime_valuation_pow_eq [Algebra.IsAlgebraic F B] {r : ℕ} (hr : r ≠ 0)
    (hroot : ∀ a : F, ∃ b : F,
      V.valuation (algebraMap F B a) = V.valuation (algebraMap F B b) ^ r) (x : B) :
    ∃ n, 0 < n ∧ n.Coprime r ∧ ∃ a : F, V.valuation x ^ n = V.valuation (algebraMap F B a) := by
  classical
  have h1 : ∃ n, 0 < n ∧ ∃ a : F, V.valuation x ^ n = V.valuation (algebraMap F B a) := by
    obtain ⟨n, a, hn, -, h⟩ :=
      V.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic (K := F)
        (Algebra.IsAlgebraic.isAlgebraic x)
    exact ⟨n, hn, a, h⟩
  obtain ⟨hn, a, ha⟩ := Nat.find_spec h1
  refine ⟨Nat.find h1, hn, ?_, a, ha⟩
  by_contra hcop
  obtain ⟨ℓ, hℓ, ⟨n', hn'⟩, r', rfl⟩ := Nat.Prime.not_coprime_iff_dvd.1 hcop
  obtain ⟨b, hb⟩ := hroot a
  have h2 : V.valuation x ^ n' = V.valuation (algebraMap F B (b ^ r')) := by
    refine (pow_left_inj₀ zero_le zero_le hℓ.ne_zero).1 ?_
    rw [← pow_mul, mul_comm, ← hn', ha, hb, map_pow, map_pow, ← pow_mul, mul_comm]
  have h3 : 0 < n' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn'; omega
  have h4 := Nat.find_min' h1 ⟨h3, _, h2⟩
  have h5 := hℓ.two_le
  rw [hn'] at h4
  nlinarith

/-- **Roots of automorphisms.** Let `s` and `t` be automorphisms of the valued field `B` over `F`
that induce the map `x ↦ x ^ q` on the residue field, where `q > 1`. Suppose that the value of every
element of `F` is the `(q - 1)`-th power of the value of an element of `F`. Then there is an
automorphism `e` of the valued field `B` over `F` that acts trivially on the residue field and for
which `(e x / x) ^ (q - 1)` and `t (s⁻¹ x) / x` have the same residue, for all `x ≠ 0`. -/
theorem exists_root_of_isFrobeniusLift [Algebra.IsAlgebraic F B] {q : ℕ} (hq : 1 < q)
    {s t : B ≃ₐ[F] B} (hs : IsFrobeniusLift q V (s : B ≃+* B))
    (ht : IsFrobeniusLift q V (t : B ≃+* B)) (hroot : ∀ a : F, ∃ b : F,
      V.valuation (algebraMap F B a) = V.valuation (algebraMap F B b) ^ (q - 1)) :
    ∃ e : B ≃ₐ[F] B, IsFrobeniusLift 1 V (e : B ≃+* B) ∧
      ∀ x, x ≠ 0 → V.valuation ((e x / x) ^ (q - 1) - t (s⁻¹ x) / x) < 1 := by
  set r := q - 1 with hr
  have hr0 : r ≠ 0 := by omega
  set d : B ≃ₐ[F] B := t * s⁻¹ with hd
  have hd1 : IsFrobeniusLift 1 V (d : B ≃+* B) := isFrobeniusLift_mul_inv hs ht
  have hdk := isFrobeniusLift_one_pow hd1
  have hdv := valuation_apply_of_isFrobeniusLift hd1
  have hdkv (k : ℕ) := valuation_apply_of_isFrobeniusLift (hdk k)
  obtain ⟨e, he⟩ := exists_algEquiv_eventually_apply_eq (hyperfilter ℕ)
    fun j => d ^ r ^ (j.factorial - 1)
  have he1 : IsFrobeniusLift 1 V (e : B ≃+* B) := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · obtain ⟨j, hj⟩ := (he x).exists
      have h1 := (hdk (r ^ (j.factorial - 1))).mem_iff x
      change _ ↔ _ at h1
      change e x ∈ V ↔ x ∈ V
      rw [← hj]
      exact h1
    · obtain ⟨j, hj⟩ := (he x).exists
      have h1 := (hdk (r ^ (j.factorial - 1))).lt_one x hx
      change V.valuation (e x - x ^ 1) < 1
      rw [← hj]
      exact h1
  refine ⟨e, he1, fun x hx => ?_⟩
  have hvx : V.valuation x ≠ 0 := V.valuation.ne_zero_iff.2 hx
  set a := d x / x with ha
  have hav : V.valuation a = 1 := by rw [ha, map_div₀, hdv, div_self hvx]
  -- the residue of `d ^ k x / x` is the `k`-th power of the residue of `a`
  have hpow (k : ℕ) : V.valuation ((d ^ k) x / x - a ^ k) < 1 := by
    induction k with
    | zero => simp [div_self hx]
    | succ k ih =>
      have hdx : d x ≠ 0 := by simpa using hx
      have h1 : (d ^ (k + 1)) x / x = (d ^ k) (d x) / d x * a := by
        rw [pow_succ, AlgEquiv.mul_apply, ha, div_mul_div_cancel₀ hdx]
      rw [h1, pow_succ]
      refine valuation_mul_sub_mul_lt_one ?_ hav.le ?_ (by simp)
      · rw [map_div₀, hdkv, div_self (V.valuation.ne_zero_iff.2 hdx)]
      · rw [show (d ^ k) (d x) / d x - a ^ k =
          ((d ^ k) (d x) / d x - (d ^ k) x / x) + ((d ^ k) x / x - a ^ k) by ring]
        exact V.valuation.map_add_lt
          (valuation_div_sub_div_lt_one (hdk k) (hdkv k) hx hdx (hdv x)) ih
  -- the order of the residue of `a` is prime to `r`
  obtain ⟨n, hn, hnr, b, hb⟩ := exists_coprime_valuation_pow_eq (V := V) hr0 hroot x
  have han : V.valuation (a ^ n - 1) < 1 := by
    have hb0 : algebraMap F B b ≠ 0 := by
      rw [← V.valuation.ne_zero_iff, ← hb]
      exact pow_ne_zero _ hvx
    have h1 := valuation_div_sub_div_lt_one hd1 hdv hb0 (pow_ne_zero n hx)
      (by rw [map_pow, hb])
    rwa [AlgEquiv.commutes, div_self hb0, map_pow, ← div_pow] at h1
  obtain ⟨j, hj, hnj⟩ := ((he x).and ((Nat.hyperfilter_le_atTop) (eventually_ge_atTop n))).exists
  have h1 : V.valuation (a ^ r ^ j.factorial - a) < 1 := by
    have h2 : r ^ j.factorial ≡ 1 [MOD n] := by
      obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.totient_pos.2 hn) ((Nat.totient_le n).trans hnj)
      rw [hm, pow_mul]
      simpa using (Nat.ModEq.pow_totient hnr.symm).pow m
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hr0))).1 h2.symm
    have h3 : r ^ j.factorial = n * m + 1 := by
      have := Nat.one_le_pow j.factorial r (Nat.pos_of_ne_zero hr0)
      omega
    have h4 := valuation_pow_sub_pow_lt_one (a := a ^ n) (a' := 1) (V := V)
      (by rw [map_pow, hav, one_pow]) (by simp) han m
    have h5 := valuation_mul_sub_mul_lt_one (V := V) (a := (a ^ n) ^ m) (a' := 1 ^ m) (b := a)
      (b' := a) (by rw [map_pow, map_pow, hav, one_pow, one_pow]) hav.le h4 (by simp)
    rwa [one_pow, one_mul, ← pow_mul, ← pow_succ, ← h3] at h5
  -- so the residue of `e x / x` is a root of the residue of `a`
  have h2 : r ^ (j.factorial - 1) * r = r ^ j.factorial := by
    rw [← pow_succ, Nat.sub_add_cancel j.factorial_pos]
  have h3 := valuation_pow_sub_pow_lt_one (V := V)
    (by rw [map_div₀, hdkv, div_self hvx]) (by rw [map_pow, hav, one_pow])
    (hpow (r ^ (j.factorial - 1))) r
  rw [← pow_mul, h2] at h3
  change V.valuation ((e x / x) ^ r - a) < 1
  rw [← hj, show ((d ^ r ^ (j.factorial - 1)) x / x) ^ r - a =
    (((d ^ r ^ (j.factorial - 1)) x / x) ^ r - a ^ r ^ j.factorial) +
      (a ^ r ^ j.factorial - a) by ring]
  exact V.valuation.map_add_lt h3 h1

end P0087
