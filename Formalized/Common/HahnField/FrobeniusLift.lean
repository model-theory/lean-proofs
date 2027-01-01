module

public import Formalized.Common.GermValuation
public import Formalized.Common.ValuedExtension
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Frobenius lifts

Let `A` be a field with a valuation ring `V`, and let `q` be a power of the characteristic `p`. An
automorphism `σ` of `A` is a *`q`-Frobenius lift* if it preserves `V` and induces the map
`x ↦ x ^ q` on the residue field (`HahnField.IsFrobeniusLift`).

Let `F` be a finite field with `q` elements, and let `Γ` be a divisible ordered abelian group, for
example `ℚ`. Then the field `F⟦Γ⟧` of Hahn series is the fixed field of a `q`-Frobenius lift of the
algebraically closed field `k⟦Γ⟧`, where `k` is an algebraic closure of `F`. In the proof that the
theory of `F⟦Γ⟧` is NTP₂ (`Formalized.Common.HahnField.NTP2`), all valued fields that are
elementarily equivalent to `F⟦Γ⟧` are studied as subfields of fixed fields of Frobenius lifts.

## Main results

* `HahnField.orbitSum`: the trace `y + σ y + ⋯ + σ ^ (r - 1) y` of an element `y` with
  `σ ^ r y = y`.
* `HahnField.sum_mul_orbitSum`: such an element can be reconstructed from the traces of its products
  with elements of a finite field.
* `HahnField.ringEquiv_eq_of_fixed`: an automorphism with finite orbits is determined by its fixed
  field and by its action on the elements of finite fields.
* `HahnField.IsFrobeniusLift.exists_valuation_orbitSum_eq`: the *trace trick*. If `σ ^ r y = y`,
  then there is a product `ζ * y`, where `ζ` lies in a finite field, whose trace has the same value
  as `y`.
* `HahnField.IsFrobeniusLift.exists_forall_valuation_sub_le`: for every element `a` with a finite
  orbit there is a fixed point that is at least as close to all fixed points as `a`.
* `HahnField.IsFrobeniusLift.germ` and `HahnField.IsFrobeniusLift.comap`: a Frobenius lift induces
  Frobenius lifts of the ultrapowers and of the subfields that it maps to themselves.
-/

@[expose] public section

open Finset

namespace HahnField

/-- Let `V` be a valuation ring of the field `A`. An automorphism `σ` of `A` is a *`q`-Frobenius
lift* if it preserves `V` and induces the map `x ↦ x ^ q` on the residue field of `V`. -/
structure IsFrobeniusLift {A : Type*} [Field A] (q : ℕ) (V : ValuationSubring A) (σ : A ≃+* A) :
    Prop where
  /-- The automorphism preserves the valuation ring. -/
  mem_iff (x : A) : σ x ∈ V ↔ x ∈ V
  /-- The automorphism induces the map `x ↦ x ^ q` on the residue field. -/
  lt_one (x : A) : x ∈ V → V.valuation (σ x - x ^ q) < 1

/-! ### The trace of a finite orbit -/

section Trace

variable {A : Type*} [Field A]

/-- The *trace* `y + σ y + ⋯ + σ ^ (r - 1) y`. It is used for elements `y` with `σ ^ r y = y`. -/
def orbitSum (σ : A ≃+* A) (r : ℕ) (y : A) : A := ∑ i ∈ range r, σ^[i] y

/-- If `σ ^ r y = y`, then `σ` fixes the trace of `y`. -/
theorem apply_orbitSum {σ : A ≃+* A} {r : ℕ} {y : A} (hy : σ^[r] y = y) :
    σ (orbitSum σ r y) = orbitSum σ r y := by
  have h := sum_range_succ' (fun i => σ^[i] y) r
  rw [sum_range_succ, hy, Function.iterate_zero, id_eq, add_right_cancel_iff] at h
  rw [orbitSum, map_sum, h]
  exact sum_congr rfl fun i _ => (Function.iterate_succ_apply' σ i y).symm

/-- A subfield that is mapped to itself by `σ` contains the traces of its elements. -/
theorem orbitSum_mem {σ : A ≃+* A} {S : Subfield A} (hS : ∀ x ∈ S, σ x ∈ S) (r : ℕ) {y : A}
    (hy : y ∈ S) : orbitSum σ r y ∈ S := by
  have h (i : ℕ) : σ^[i] y ∈ S := by
    induction i with
    | zero => exact hy
    | succ i ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  exact sum_mem fun i _ => h i

variable [IsAlgClosed A] (p f : ℕ) [Fact p.Prime] [CharP A p]

/-- **Dual families in finite fields.** Let `q = p ^ f` with `f > 0`. For every `r > 0` there are
finite families `c` and `ζ` of roots of `X ^ q ^ r - X` such that `∑ j, c j * ζ j ^ q ^ i` is `1`
for `i = 0` and `0` for `0 < i < r`. -/
theorem exists_sum_mul_pow_eq_ite (hf : 0 < f) {r : ℕ} (hr : 0 < r) :
    ∃ (J : Type) (_ : Fintype J) (c ζ : J → A), (∀ j, c j ^ (p ^ f) ^ r = c j) ∧
      (∀ j, ζ j ^ (p ^ f) ^ r = ζ j) ∧
      ∀ i < r, ∑ j, c j * ζ j ^ (p ^ f) ^ i = if i = 0 then 1 else 0 := by
  classical
  let K := GaloisField p (f * r)
  have hfr : f * r ≠ 0 := (Nat.mul_pos hf hr).ne'
  have : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = (p ^ f) ^ r := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (f * r) hfr, pow_mul]
  let : Algebra (ZMod p) A := ZMod.algebra A p
  let ι : K →ₐ[ZMod p] A := IsAlgClosed.lift
  have hι (x : K) : ι x ^ (p ^ f) ^ r = ι x := by
    rw [← map_pow, ← hK, FiniteField.pow_card]
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
  have hQ : 1 < (p ^ f) ^ r := Nat.one_lt_pow hr.ne' hq
  refine ⟨Kˣ, inferInstance, fun x => ι (-((x : K) ^ ((p ^ f) ^ r - 2))), fun x => ι x,
    fun x => hι _, fun x => hι _, fun i hi => ?_⟩
  have hdvd : Fintype.card K - 1 ∣ (p ^ f) ^ r - 2 + (p ^ f) ^ i ↔ i = 0 := by
    rw [hK]
    have hlt : (p ^ f) ^ i < (p ^ f) ^ r := Nat.pow_lt_pow_right hq hi
    constructor
    · intro h
      by_contra hi0
      have h1i : 1 < (p ^ f) ^ i := Nat.one_lt_pow hi0 hq
      obtain ⟨c, hc⟩ := h
      have hc1 : 1 < c := by
        by_contra hc1
        have : ((p ^ f) ^ r - 1) * c ≤ ((p ^ f) ^ r - 1) * 1 := Nat.mul_le_mul_left _ (by omega)
        omega
      have : ((p ^ f) ^ r - 1) * 2 ≤ ((p ^ f) ^ r - 1) * c := Nat.mul_le_mul_left _ hc1
      omega
    · rintro rfl
      rw [pow_zero, show (p ^ f) ^ r - 2 + 1 = (p ^ f) ^ r - 1 by omega]
  calc ∑ x : Kˣ, ι (-((x : K) ^ ((p ^ f) ^ r - 2))) * ι x ^ (p ^ f) ^ i
      = ι (- ∑ x : Kˣ, (x : K) ^ ((p ^ f) ^ r - 2 + (p ^ f) ^ i)) := by
        rw [← sum_neg_distrib, map_sum]
        exact sum_congr rfl fun x _ => by rw [← map_pow, ← map_mul, neg_mul, ← pow_add]
    _ = if i = 0 then 1 else 0 := by
        rw [FiniteField.sum_pow_units]
        by_cases hi0 : i = 0
        · rw [ite_eq_left (hdvd.2 hi0), ite_eq_left hi0]; simp
        · rw [ite_eq_right (hdvd.not.2 hi0), ite_eq_right hi0]; simp

variable {p f}

omit [IsAlgClosed A] [Fact p.Prime] [CharP A p] in
/-- If `σ` maps `ζ` to `ζ ^ q`, then `σ ^ i` maps `ζ * y` to `ζ ^ q ^ i * σ ^ i y`. -/
theorem iterate_mul_eq {σ : A ≃+* A} {ζ : A} (hζ : σ ζ = ζ ^ p ^ f) (y : A) (i : ℕ) :
    σ^[i] (ζ * y) = ζ ^ (p ^ f) ^ i * σ^[i] y := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, map_pow, hζ, ← pow_mul, ← pow_succ',
      Function.iterate_succ_apply']

omit [IsAlgClosed A] [Fact p.Prime] [CharP A p] in
/-- **Reconstruction from traces.** Let `c` and `ζ` be as in `HahnField.exists_sum_mul_pow_eq_ite`,
and let `σ` be an automorphism that maps `ζ j` to `ζ j ^ q`. Then `y` is the sum of the products of
`c j` and the trace of `ζ j * y`. -/
theorem sum_mul_orbitSum {σ : A ≃+* A} {r : ℕ} (hr : 0 < r) {J : Type} [Fintype J] {c ζ : J → A}
    (hσ : ∀ j, σ (ζ j) = ζ j ^ p ^ f)
    (h : ∀ i < r, ∑ j, c j * ζ j ^ (p ^ f) ^ i = if i = 0 then 1 else 0) (y : A) :
    ∑ j, c j * orbitSum σ r (ζ j * y) = y := by
  simp only [orbitSum, mul_sum, fun j => iterate_mul_eq (hσ j) y]
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul]
  rw [sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]]
  simp [hr]

/-- **An automorphism is determined by its fixed field and its action on roots of unity.** Let `σ`
and `τ` be automorphisms of an algebraically closed field of characteristic `p` such that `τ` fixes
all fixed points of `σ`, and such that both map every `ζ` with `ζ ^ p ^ n = ζ`, `n > 0`, to `ζ ^ q`,
where `q = p ^ f`. If all orbits of `σ` are finite, then `σ = τ`. -/
theorem ringEquiv_eq_of_fixed (hf : 0 < f) {σ τ : A ≃+* A} (hσ : ∀ x, ∃ r, 0 < r ∧ σ^[r] x = x)
    (hfix : ∀ x, σ x = x → τ x = x)
    (hσq : ∀ (n : ℕ) (ζ : A), 0 < n → ζ ^ p ^ n = ζ → σ ζ = ζ ^ p ^ f)
    (hτq : ∀ (n : ℕ) (ζ : A), 0 < n → ζ ^ p ^ n = ζ → τ ζ = ζ ^ p ^ f) : σ = τ := by
  ext y
  obtain ⟨r, hr, hy⟩ := hσ y
  obtain ⟨J, _, c, ζ, hc, hζ, h⟩ := exists_sum_mul_pow_eq_ite (A := A) p f hf hr
  have hfr : 0 < f * r := Nat.mul_pos hf hr
  simp only [← pow_mul] at hc hζ
  have key := sum_mul_orbitSum hr (fun j => hσq _ _ hfr (hζ j)) h y
  have hfixed (j : J) : σ (orbitSum σ r (ζ j * y)) = orbitSum σ r (ζ j * y) := by
    refine apply_orbitSum ?_
    rw [iterate_mul_eq (hσq _ _ hfr (hζ j)), hy, ← pow_mul, hζ]
  rw [← key, map_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, hfixed, hfix _ (hfixed j), hσq _ _ hfr (hc j), hτq _ _ hfr (hc j)]

end Trace

/-! ### Frobenius lifts -/

namespace IsFrobeniusLift

variable {A : Type*} [Field A] {q : ℕ} {V : ValuationSubring A} {σ : A ≃+* A}

/-- A Frobenius lift preserves the order of the values. -/
theorem valuation_le_iff (h : IsFrobeniusLift q V σ) (x y : A) :
    V.valuation (σ x) ≤ V.valuation (σ y) ↔ V.valuation x ≤ V.valuation y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have key (a b : A) (hb : b ≠ 0) : V.valuation a ≤ V.valuation b ↔ a / b ∈ V := by
      rw [← V.valuation_le_one_iff, map_div₀,
        div_le_one₀ (pos_iff_ne_zero.2 ((V.valuation.ne_zero_iff).2 hb))]
    rw [key _ _ ((map_ne_zero σ).2 hy), key _ _ hy, ← map_div₀, h.mem_iff]

/-- A Frobenius lift preserves the value of every element with a finite orbit. -/
theorem valuation_apply (h : IsFrobeniusLift q V σ) {y : A} {r : ℕ} (hr : 0 < r)
    (hy : σ^[r] y = y) : V.valuation (σ y) = V.valuation y := by
  have mono {x z : A} (hxz : V.valuation x ≤ V.valuation z) (i : ℕ) :
      V.valuation (σ^[i] x) ≤ V.valuation (σ^[i] z) := by
    induction i with
    | zero => exact hxz
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h.valuation_le_iff]
      exact ih
  have up (hle : V.valuation y ≤ V.valuation (σ y)) (i : ℕ) :
      V.valuation y ≤ V.valuation (σ^[i] y) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      refine ih.trans ?_
      rw [Function.iterate_succ_apply]
      exact mono hle i
  have down (hle : V.valuation (σ y) ≤ V.valuation y) (i : ℕ) :
      V.valuation (σ^[i] y) ≤ V.valuation y := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      refine le_trans ?_ ih
      rw [Function.iterate_succ_apply]
      exact mono hle i
  obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hy' : σ^[r] (σ y) = y := by rw [← Function.iterate_succ_apply, hy]
  rcases le_total (V.valuation y) (V.valuation (σ y)) with hle | hle
  · refine le_antisymm ?_ hle
    have := up hle r
    have h2 := (h.valuation_le_iff y (σ^[r] y)).2 this
    rwa [← Function.iterate_succ_apply' σ r y, hy] at h2
  · refine le_antisymm hle ?_
    have h2 := (h.valuation_le_iff (σ^[r] y) y).2 (down hle r)
    rwa [← Function.iterate_succ_apply' σ r y, hy] at h2

theorem valuation_iterate (h : IsFrobeniusLift q V σ) {y : A} {r : ℕ} (hr : 0 < r)
    (hy : σ^[r] y = y) (i : ℕ) : V.valuation (σ^[i] y) = V.valuation y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', h.valuation_apply hr, ih]
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hy]

end IsFrobeniusLift

/-- A Frobenius lift of a valued field induces a Frobenius lift of every ultrapower. -/
theorem IsFrobeniusLift.germ {A : Type*} [Field A] {q : ℕ} {V : ValuationSubring A} {σ : A ≃+* A}
    (h : IsFrobeniusLift q V σ) {ι : Type*} (D : Ultrafilter ι) :
    IsFrobeniusLift q (V.germ D) (σ.mapGerm (D : Filter ι)) where
  mem_iff x := x.inductionOn fun g => by simp [h.mem_iff]
  lt_one x := x.inductionOn fun g hg => by
    rw [σ.mapGerm_coe, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_sub,
      ← map_one (V.germ D).valuation, ← Filter.Germ.coe_one, V.valuation_germ_lt_iff]
    filter_upwards [V.coe_mem_germ_iff.1 hg] with i hi
    simpa using h.lt_one _ hi

/-- A Frobenius lift of a valued field induces a Frobenius lift of every subfield that it maps to
itself. The subfield is given by an embedding `e` and the automorphism that is induced on it. -/
theorem IsFrobeniusLift.comap {A B : Type*} [Field A] [Field B] {q : ℕ} {V : ValuationSubring A}
    {σ : A ≃+* A} (h : IsFrobeniusLift q V σ) (e : B →+* A) (τ : B ≃+* B)
    (hτ : ∀ x, e (τ x) = σ (e x)) : IsFrobeniusLift q (V.comap e) τ where
  mem_iff x := by rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hτ, h.mem_iff]
  lt_one x hx := by
    rw [← map_one (V.comap e).valuation, V.valuation_comap_lt_iff, map_sub, map_pow, hτ, map_one,
      map_one]
    exact h.lt_one _ hx

/-- The roots of `X ^ n - X`, `n > 1`, lie in every valuation ring. -/
theorem valuation_le_one_of_pow_eq {A : Type*} [Field A] (V : ValuationSubring A) {ζ : A} {n : ℕ}
    (hn : 1 < n) (hζ : ζ ^ n = ζ) : V.valuation ζ ≤ 1 := by
  by_contra! h
  have h1 : V.valuation ζ ^ n = V.valuation ζ := by rw [← map_pow, hζ]
  exact (lt_self_pow₀ h hn).ne' h1

namespace IsFrobeniusLift

variable {A : Type*} [Field A] {p f : ℕ} [Fact p.Prime] [CharP A p] {V : ValuationSubring A}
  {σ : A ≃+* A}

/-- A `q`-Frobenius lift maps the roots `ζ` of `X ^ p ^ n - X` to `ζ ^ q`. -/
theorem apply_eq_pow (h : IsFrobeniusLift (p ^ f) V σ) {n : ℕ} (hn : 0 < n) {ζ : A}
    (hζ : ζ ^ p ^ n = ζ) : σ ζ = ζ ^ p ^ f := by
  have hn1 : 1 < p ^ n := Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt
  have hlt := h.lt_one ζ ((V.valuation_le_one_iff ζ).1 (valuation_le_one_of_pow_eq V hn1 hζ))
  have hd : (σ ζ - ζ ^ p ^ f) ^ p ^ n = σ ζ - ζ ^ p ^ f := by
    rw [sub_pow_char_pow, ← map_pow, hζ, ← pow_mul, mul_comm, pow_mul, hζ]
  by_contra hne
  have h0 : V.valuation (σ ζ - ζ ^ p ^ f) ≠ 0 := V.valuation.ne_zero_iff.2 (sub_ne_zero.2 hne)
  have h1 := congrArg V.valuation hd
  rw [map_pow] at h1
  exact (pow_lt_self_of_lt_one₀ (pos_iff_ne_zero.2 h0) hlt hn1).ne h1

variable [IsAlgClosed A]

/-- **The trace trick.** Let `σ` be a `q`-Frobenius lift of an algebraically closed field, and let
`y` be an element with `σ ^ r y = y`, `r > 0`. Then for some root `ζ` of `X ^ q ^ r - X` the trace
of `ζ * y` has the same value as `y`. -/
theorem exists_valuation_orbitSum_eq (h : IsFrobeniusLift (p ^ f) V σ) (hf : 0 < f) {r : ℕ}
    (hr : 0 < r) {y : A} (hy : σ^[r] y = y) :
    ∃ ζ : A, ζ ^ p ^ (f * r) = ζ ∧ σ^[r] (ζ * y) = ζ * y ∧
      V.valuation (orbitSum σ r (ζ * y)) = V.valuation y := by
  obtain ⟨J, _, c, ζ, hc, hζ, hsum⟩ := exists_sum_mul_pow_eq_ite (A := A) p f hf hr
  have hfr : 0 < f * r := Nat.mul_pos hf hr
  simp only [← pow_mul] at hc hζ
  have hn1 : 1 < p ^ (f * r) := Nat.one_lt_pow hfr.ne' (Fact.out : p.Prime).one_lt
  have hσ (j : J) : σ (ζ j) = ζ j ^ p ^ f := h.apply_eq_pow hfr (hζ j)
  have hfix (j : J) : σ^[r] (ζ j * y) = ζ j * y := by
    rw [iterate_mul_eq (hσ j), hy, ← pow_mul, hζ]
  have hle (j : J) : V.valuation (orbitSum σ r (ζ j * y)) ≤ V.valuation y := by
    refine V.valuation.map_sum_le fun i _ => ?_
    rw [h.valuation_iterate hr (hfix j), map_mul]
    exact mul_le_of_le_one_left' (valuation_le_one_of_pow_eq V hn1 (hζ j))
  by_contra! hne
  have hlt (j : J) : V.valuation (orbitSum σ r (ζ j * y)) < V.valuation y :=
    lt_of_le_of_ne (hle j) (hne _ (hζ j) (hfix j))
  rcases eq_or_ne y 0 with rfl | hy0
  · exact hne 0 (zero_pow (by omega)) (by simp) (by simp [orbitSum])
  · have key := sum_mul_orbitSum hr hσ hsum y
    have : V.valuation (∑ j, c j * orbitSum σ r (ζ j * y)) < V.valuation y := by
      refine V.valuation.map_sum_lt (V.valuation.ne_zero_iff.2 hy0) fun j _ => ?_
      rw [map_mul]
      exact (mul_le_of_le_one_left' (valuation_le_one_of_pow_eq V hn1 (hc j))).trans_lt (hlt j)
    rw [key] at this
    exact this.ne rfl

/-- **Approximation by fixed points.** Let `σ` be a `q`-Frobenius lift of an algebraically closed
field, and let `a` be an element with `σ ^ r a = a`, `r > 0`. Then there is a fixed point `n` of `σ`
that is at least as close to every fixed point `x` of `σ` as `a`. It lies in every subfield that is
mapped to itself by `σ` and contains `a` and the roots of `X ^ q ^ r - X`. -/
theorem exists_forall_valuation_sub_le (h : IsFrobeniusLift (p ^ f) V σ) (hf : 0 < f) {r : ℕ}
    (hr : 0 < r) {a : A} (ha : σ^[r] a = a) :
    ∃ n : A, σ n = n ∧ (∀ x, σ x = x → V.valuation (x - n) ≤ V.valuation (x - a)) ∧
      ∀ S : Subfield A, (∀ y ∈ S, σ y ∈ S) → a ∈ S → (∀ ζ : A, ζ ^ p ^ (f * r) = ζ → ζ ∈ S) →
        n ∈ S := by
  obtain ⟨ζ, hζ, hζ', hv⟩ := h.exists_valuation_orbitSum_eq hf hr (y := 1) (by simp)
  have hfr : 0 < f * r := Nat.mul_pos hf hr
  have hn1 : 1 < p ^ (f * r) := Nat.one_lt_pow hfr.ne' (Fact.out : p.Prime).one_lt
  have hσ := h.apply_eq_pow hfr hζ
  rw [mul_one] at hζ' hv
  rw [map_one] at hv
  set T := orbitSum σ r ζ with hT
  have hT0 : T ≠ 0 := V.valuation.ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
  have hζa : σ^[r] (ζ * a) = ζ * a := by rw [iterate_mul_eq hσ, ha, ← pow_mul, hζ]
  refine ⟨orbitSum σ r (ζ * a) / T, ?_, fun x hx => ?_, fun S hS haS hζS => ?_⟩
  · rw [map_div₀, apply_orbitSum hζa, hT, apply_orbitSum hζ']
  · have hxi (i : ℕ) : σ^[i] x = x := Function.iterate_fixed hx i
    have hζxa : σ^[r] (ζ * (x - a)) = ζ * (x - a) := by
      rw [iterate_mul_eq hσ, iterate_map_sub, hxi, ha, ← pow_mul, hζ]
    have hsub : orbitSum σ r (ζ * (x - a)) = T * x - orbitSum σ r (ζ * a) := by
      simp only [hT, orbitSum, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sub, iterate_map_sub, iterate_map_mul, hxi]
    rw [show x - orbitSum σ r (ζ * a) / T = orbitSum σ r (ζ * (x - a)) / T by
      rw [hsub]; field_simp, map_div₀, hv, div_one]
    refine V.valuation.map_sum_le fun i _ => ?_
    rw [h.valuation_iterate hr hζxa, map_mul]
    exact mul_le_of_le_one_left' (valuation_le_one_of_pow_eq V hn1 hζ)
  · exact S.div_mem (orbitSum_mem hS r (S.mul_mem (hζS ζ hζ) haS)) (orbitSum_mem hS r (hζS ζ hζ))

end IsFrobeniusLift

end HahnField
