module

public import Formalized.P0086.Tame.Elementary
public import Formalized.P0086.Tame.Subfield

/-!
# P0086: approximation by Hensel's lemma

Let `(A, V)` be a tame field, and let `K` be a relatively algebraically closed subfield of `A` that
is tame. Assume that the residue field of `A` is algebraic over the residue field of `K`, and that
the value group of `A` modulo the values of `K` is a torsion group. We show that `A` is an immediate
extension of `K` (`P0086.Tame.exists_mem_valuation_sub_lt`).
-/

@[expose] public section

open IsLocalRing Polynomial ValuationSubring

universe u

namespace P0086.Tame

/-- **Roots of units with residue one.** -/
theorem exists_pow_eq_of_residue_eq_one {A : Type*} [Field A] {V : ValuationSubring A}
    [HenselianLocalRing V] {m : ℕ} (hm : (m : ResidueField V) ≠ 0) {e : V}
    (he : residue V e = 1) : ∃ b : V, b ^ m = e ∧ residue V b = 1 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm Nat.cast_zero
  obtain ⟨b, hb, hb1⟩ := HenselianLocalRing.is_henselian (X ^ m - C e) (monic_X_pow_sub_C e hm0) 1
    (by
      rw [← residue_eq_zero_iff]
      simp [he])
    (by
      rw [← residue_ne_zero_iff_isUnit]
      simpa [derivative_X_pow] using hm)
  refine ⟨b, ?_, ?_⟩
  · simpa [sub_eq_zero] using hb
  · rw [← map_one (residue V), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact hb1

section

variable {A : Type u} [Field A] {V : ValuationSubring A} {K : Subfield A}

/-- **Lifting residues.** Every residue of `A` that is algebraic over the residue field of `K` is
the residue of an element of `K`. -/
theorem residueFieldMap_surjective_of_isIntegral [HenselianLocalRing V]
    (hK : ∀ y, IsAlgebraic K y → y ∈ K) {V₀ : ValuationSubring K}
    (hV₀ : V.comap (algebraMap K A) = V₀) [PerfectField (ResidueField V₀)]
    (hres : (residueFieldMap hV₀).IsIntegral) :
    Function.Surjective (residueFieldMap hV₀) := by
  intro ρ
  let _ : Algebra (ResidueField V₀) (ResidueField V) := (residueFieldMap hV₀).toAlgebra
  have hint : IsIntegral (ResidueField V₀) ρ := hres ρ
  let q := minpoly (ResidueField V₀) ρ
  have hqsep : q.Separable := PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  obtain ⟨p, hpq, -, hp⟩ := lifts_and_natDegree_eq_and_monic (f := residue V₀)
    ((lifts_iff_coeff_lifts q).2 fun k => residue_surjective (q.coeff k)) (minpoly.monic hint)
  obtain ⟨a₀, rfl⟩ := residue_surjective ρ
  let j := restrictAlgebraMap hV₀
  have hj : (residue V).comp j = (residueFieldMap hV₀).comp (residue V₀) :=
    RingHom.ext fun x => (residueFieldMap_residue hV₀ x).symm
  have h1 : (p.map j).eval a₀ ∈ maximalIdeal V := by
    rw [← residue_eq_zero_iff, eval_map, hom_eval₂, hj, ← eval₂_map, hpq]
    exact minpoly.aeval (ResidueField V₀) (residue V a₀)
  have h2 : residue V ((p.map j).derivative.eval a₀) ≠ 0 := by
    rw [derivative_map, eval_map, hom_eval₂, hj, ← eval₂_map, ← derivative_map, hpq]
    exact hqsep.aeval_derivative_ne_zero (minpoly.aeval (ResidueField V₀) (residue V a₀))
  obtain ⟨a, ha, haa⟩ := HenselianLocalRing.is_henselian (p.map j) (hp.map j) a₀ h1
    ((residue_ne_zero_iff_isUnit _).1 h2)
  -- the root lies in `K`
  have halg : IsAlgebraic K (a : A) := by
    refine ⟨p.map V₀.subtype, (hp.map _).ne_zero, ?_⟩
    have h3 := congrArg V.subtype ha
    rw [eval_map, hom_eval₂, map_zero] at h3
    rw [aeval_def, eval₂_map]
    exact h3
  have haV₀ : (⟨a, hK a halg⟩ : K) ∈ V₀ := by
    rw [← hV₀]
    exact a.2
  refine ⟨residue V₀ ⟨⟨a, hK a halg⟩, haV₀⟩, ?_⟩
  rw [residueFieldMap_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact haa

/-- **Divisibility of the values by the residue characteristic.** If the value of `y ^ n` is the
value of an element of `K`, for some `n ≠ 0`, then this is true for some `n` that is not divisible
by the residue characteristic. -/
theorem exists_natCast_ne_zero {V₀ : ValuationSubring K} (hV₀ : V.comap (algebraMap K A) = V₀)
    (hp : V₀.IsPerfectDivisible) {y : A} {n : ℕ} (hn : n ≠ 0) {k : K}
    (h : V.valuation (y ^ n) = V.valuation (k : A)) :
    ∃ m : ℕ, (m : ResidueField V) ≠ 0 ∧ ∃ k' : K, V.valuation (y ^ m) = V.valuation (k' : A) := by
  obtain ⟨p, hchar⟩ := CharP.exists (ResidueField V)
  rcases CharP.char_is_prime_or_zero (ResidueField V) p with hp' | rfl
  · obtain ⟨a, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp'.ne_one
    refine ⟨m, fun h0 => hpm ((CharP.cast_eq_zero_iff _ p m).1 h0), ?_⟩
    have hdiv := ((isPerfectDivisible_iff.1 hp) p hp' (by
      rw [← charP_residueField_iff hp']
      exact ((residueFieldMap hV₀).charP_iff (RingHom.injective _) p).2 hchar)).1
    -- roots of the value of `k`
    have key (b : ℕ) : ∃ k' : K, V.valuation (k' : A) ^ p ^ b = V.valuation (k : A) := by
      induction b with
      | zero => exact ⟨k, by rw [pow_zero, pow_one]⟩
      | succ b ih =>
        obtain ⟨k₁, hk₁⟩ := ih
        obtain ⟨k₂, hk₂⟩ := hdiv k₁
        refine ⟨k₂, ?_⟩
        rw [← valuation_algebraMap_eq_iff hV₀, map_pow, map_pow] at hk₂
        rw [pow_succ', pow_mul, ← hk₁]
        exact congrArg (· ^ p ^ b) hk₂
    obtain ⟨k', hk'⟩ := key a
    refine ⟨k', (pow_left_inj₀ zero_le zero_le (pow_ne_zero a hp'.ne_zero)).1 ?_⟩
    rw [hk', ← h, ← map_pow, ← pow_mul, mul_comm m]
  · have := CharP.charP_to_charZero (ResidueField V)
    exact ⟨n, Nat.cast_ne_zero.2 hn, k, h⟩

/-- **Approximation.** Let `K` be a tame and relatively algebraically closed subfield of the
henselian field `A`. Assume that the residue field of `A` is algebraic over the residue field of
`K`, and that some power of every element of `A` has the value of an element of `K`. Then `A` is an
immediate extension of `K`. -/
theorem exists_mem_valuation_sub_lt [HenselianLocalRing V] (hK : ∀ y, IsAlgebraic K y → y ∈ K)
    (hKT : (V.comap (algebraMap K A)).IsTame)
    (hres : (residueFieldMap (rfl : V.comap (algebraMap K A) = _)).IsIntegral)
    (hval : ∀ y : A, y ≠ 0 → ∃ n : ℕ, n ≠ 0 ∧ ∃ k : K, V.valuation (y ^ n) = V.valuation (k : A))
    (y : A) (hy : y ≠ 0) : ∃ k ∈ K, V.valuation (y - k) < V.valuation y := by
  obtain ⟨-, -, hp⟩ := isTame_iff.1 hKT
  have := hp.perfectField
  have hsurj := residueFieldMap_surjective_of_isIntegral hK rfl hres
  obtain ⟨n, hn, k, hk⟩ := hval y hy
  obtain ⟨m, hm, k₂, hk₂⟩ := exists_natCast_ne_zero rfl hp hn hk
  have hyV : V.valuation y ≠ 0 := V.valuation.ne_zero_iff.2 hy
  have hk₂V : V.valuation (k₂ : A) ≠ 0 := by
    rw [← hk₂, map_pow]
    exact pow_ne_zero m hyV
  have hk₂0 : (k₂ : A) ≠ 0 := V.valuation.ne_zero_iff.1 hk₂V
  -- the residue of the unit `y ^ m / k₂` is the residue of an element of `K`
  have he : V.valuation (y ^ m / k₂) = 1 := by rw [map_div₀, hk₂, div_self hk₂V]
  let e : V := ⟨y ^ m / k₂, (V.valuation_le_one_iff _).1 he.le⟩
  obtain ⟨ρ, hρ⟩ := hsurj (residue V e)
  obtain ⟨k₃, rfl⟩ := residue_surjective ρ
  rw [residueFieldMap_residue] at hρ
  have hk₃ : V.valuation ((k₃ : K) : A) = 1 := by
    have h1 : V.valuation (((k₃ : K) : A) - y ^ m / k₂) < 1 := (residue_eq_residue_iff _ e).1 hρ
    rw [← he] at h1 ⊢
    exact Valuation.map_eq_of_sub_lt _ h1
  have hk₃0 : ((k₃ : K) : A) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hk₃
    exact zero_ne_one hk₃
  have he' : V.valuation (y ^ m / k₂ / (k₃ : K)) = 1 := by rw [map_div₀, he, hk₃, div_one]
  let e' : V := ⟨y ^ m / k₂ / (k₃ : K), (V.valuation_le_one_iff _).1 he'.le⟩
  have hres' : residue V e' = 1 := by
    rw [← map_one (residue V), residue_eq_residue_iff]
    have h1 : V.valuation (y ^ m / k₂ - ((k₃ : K) : A)) < 1 := by
      rw [Valuation.map_sub_swap]
      exact (residue_eq_residue_iff _ e).1 hρ
    change V.valuation (y ^ m / k₂ / (k₃ : K) - 1) < 1
    rw [show y ^ m / k₂ / ((k₃ : K) : A) - 1 = (y ^ m / k₂ - (k₃ : K)) / (k₃ : K) by field_simp,
      map_div₀, hk₃, div_one]
    exact h1
  obtain ⟨b, hb, hb1⟩ := exists_pow_eq_of_residue_eq_one hm hres'
  -- so `y / b` is algebraic over `K`
  have hbv : V.valuation ((b : A) - 1) < 1 := by
    rw [← map_one (residue V), residue_eq_residue_iff] at hb1
    exact hb1
  have hb0 : (b : A) ≠ 0 := by
    intro h0
    rw [h0, zero_sub, Valuation.map_neg, map_one] at hbv
    exact lt_irrefl _ hbv
  have hbm : (b : A) ^ m = y ^ m / k₂ / (k₃ : K) := congrArg V.subtype hb
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm Nat.cast_zero
  have halg : IsAlgebraic K (y / b) := by
    refine IsAlgebraic.of_pow (Nat.pos_of_ne_zero hm0) ?_
    rw [div_pow, hbm, show y ^ m / (y ^ m / k₂ / ((k₃ : K) : A)) = k₂ * (k₃ : K) by
      have := pow_ne_zero m hy
      field_simp]
    exact isAlgebraic_algebraMap (k₂ * (k₃ : K))
  refine ⟨y / b, hK _ halg, ?_⟩
  have hvb : V.valuation (b : A) = 1 := by
    rw [← map_one V.valuation]
    exact Valuation.map_eq_of_sub_lt _ (by rwa [map_one])
  rw [show y - y / b = y / b * (b - 1) by field_simp, map_mul, map_div₀, hvb, div_one]
  exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 hyV) hbv

end

end P0086.Tame
