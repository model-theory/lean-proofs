module

public import Formalized.Common.HahnField.RelClosed
public import Formalized.P0086.General.TameGenerator

/-!
# P0086: value maps

Let `K` and `K'` be subfields of the valued fields `(A, V)` and `(A', V')`. We do not want to speak
about embeddings of value groups. Instead we use maps `r` from `K` to `K'` that induce such
embeddings, that is, maps that preserve the comparison and the products of values
(`P0086.IsValueMap`).

An *extension problem* (`P0086.IsBase`) consists of a value map `r` and of a field `C` with
embeddings `i` into `K` and `g` into `K'` that are compatible with `r`, such that the image of `i`
is relatively algebraically closed in `K`. In the next files we extend `g` to larger subfields of
`K`.
-/

@[expose] public section

open HahnField Polynomial

universe u

namespace P0086

variable {A A' : Type*} [Field A] [Field A']

/-- The map `r` from the subfield `K` of `(A, V)` to the subfield `K'` of `(A', V')` induces an
embedding of the value groups. -/
structure IsValueMap (V : ValuationSubring A) (V' : ValuationSubring A') (K : Subfield A)
    (K' : Subfield A') (r : A → A') : Prop where
  /-- The map `r` maps `K` to `K'`. -/
  mem {x : A} : x ∈ K → r x ∈ K'
  /-- The map `r` preserves the comparison of values. -/
  le_iff {x y : A} : x ∈ K → y ∈ K →
    (V'.valuation (r x) ≤ V'.valuation (r y) ↔ V.valuation x ≤ V.valuation y)
  /-- The map `r` preserves the products of values. -/
  map_mul {x y : A} : x ∈ K → y ∈ K →
    V'.valuation (r (x * y)) = V'.valuation (r x) * V'.valuation (r y)

namespace IsValueMap

variable {V : ValuationSubring A} {V' : ValuationSubring A'} {K : Subfield A} {K' : Subfield A'}
  {r : A → A'} (hr : IsValueMap V V' K K' r) {x y : A}

include hr

theorem lt_iff (hx : x ∈ K) (hy : y ∈ K) :
    V'.valuation (r x) < V'.valuation (r y) ↔ V.valuation x < V.valuation y := by
  rw [← not_le, ← not_le, hr.le_iff hy hx]

theorem eq_iff (hx : x ∈ K) (hy : y ∈ K) :
    V'.valuation (r x) = V'.valuation (r y) ↔ V.valuation x = V.valuation y := by
  rw [le_antisymm_iff, le_antisymm_iff, hr.le_iff hx hy, hr.le_iff hy hx]

theorem map_zero_and_one : V'.valuation (r 0) = 0 ∧ V'.valuation (r 1) = 1 := by
  have h0 := hr.map_mul K.zero_mem K.zero_mem
  have h1 := hr.map_mul K.one_mem K.one_mem
  have h01 := (hr.lt_iff K.zero_mem K.one_mem).2 (by simp)
  rw [mul_zero] at h0
  rw [mul_one] at h1
  have h1' : V'.valuation (r 1) = 1 :=
    (mul_eq_left₀ (zero_le.trans_lt h01).ne').1 h1.symm
  refine ⟨?_, h1'⟩
  by_contra hne
  have h0' : V'.valuation (r 0) = 1 := (mul_eq_left₀ hne).1 h0.symm
  exact h01.ne (h0'.trans h1'.symm)

theorem map_zero : V'.valuation (r 0) = 0 := hr.map_zero_and_one.1

theorem map_one : V'.valuation (r 1) = 1 := hr.map_zero_and_one.2

theorem map_inv (hx : x ∈ K) : V'.valuation (r x⁻¹) = (V'.valuation (r x))⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · rw [inv_zero, hr.map_zero, inv_zero]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← hr.map_mul (K.inv_mem hx) hx, inv_mul_cancel₀ h0, hr.map_one]

theorem map_pow (hx : x ∈ K) (n : ℕ) : V'.valuation (r (x ^ n)) = V'.valuation (r x) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, hr.map_one]
  | succ n ih => rw [pow_succ, hr.map_mul (K.pow_mem hx n) hx, ih, pow_succ]

theorem map_zpow (hx : x ∈ K) (n : ℤ) : V'.valuation (r (x ^ n)) = V'.valuation (r x) ^ n := by
  cases n with
  | ofNat n => simpa using hr.map_pow hx n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, hr.map_inv (K.pow_mem hx _), hr.map_pow hx]

/-- A value map can be restricted to a subfield. -/
theorem mono {K₁ : Subfield A} (h : K₁ ≤ K) : IsValueMap V V' K₁ K' r where
  mem hx := hr.mem (h hx)
  le_iff hx hy := hr.le_iff (h hx) (h hy)
  map_mul hx hy := hr.map_mul (h hx) (h hy)

/-- A value map can be composed with a homomorphism. -/
theorem comp {B : Type*} [Field B] (e : B →+* A) :
    IsValueMap (V.comap e) V' (K.comap e) K' (r ∘ e) where
  mem hx := hr.mem hx
  le_iff hx hy := by
    rw [ValuationSubring.valuation_comap_le_iff]
    exact hr.le_iff hx hy
  map_mul {x y} hx hy := by
    rw [Function.comp_apply, _root_.map_mul]
    exact hr.map_mul hx hy

end IsValueMap

/-! ### Extension problems -/

/-- An element is algebraic over the image of a homomorphism if and only if it is a root of the
image of a nonzero polynomial. -/
theorem isAlgebraic_fieldRange_iff_exists {C : Type*} [Field C] (i : C →+* A) {y : A} :
    IsAlgebraic i.fieldRange y ↔ ∃ P : C[X], P ≠ 0 ∧ P.eval₂ i y = 0 := by
  let := i.toAlgebra
  have h := isAlgebraic_fieldRange_iff (K := C) (A := A) (x := y)
  exact h

/-- Algebraic elements and compositions of homomorphisms. -/
theorem isAlgebraic_fieldRange_comp_iff {B C : Type*} [Field B] [Field C] (i : C →+* B)
    (e : B →+* A) {y : B} :
    IsAlgebraic (e.comp i).fieldRange (e y) ↔ IsAlgebraic i.fieldRange y := by
  rw [isAlgebraic_fieldRange_iff_exists, isAlgebraic_fieldRange_iff_exists]
  simp only [← Polynomial.hom_eval₂, map_eq_zero]

/-- The data of an *extension problem*: a value map `r` from `K` to `K'` and a field `C` with
compatible embeddings `i` into `K` and `g` into `K'`, such that the image of `i` is relatively
algebraically closed in `K`. -/
structure IsBase (V : ValuationSubring A) (V' : ValuationSubring A') (K : Subfield A)
    (K' : Subfield A') (r : A → A') {C : Type*} [Field C] (i : C →+* A) (g : C →+* A') : Prop where
  /-- The map `r` induces an embedding of value groups. -/
  isValueMap : IsValueMap V V' K K' r
  /-- The image of `i` lies in `K`. -/
  left_mem (c : C) : i c ∈ K
  /-- The image of `g` lies in `K'`. -/
  right_mem (c : C) : g c ∈ K'
  /-- The image of `i` is relatively algebraically closed in `K`. -/
  mem_range {y : A} : y ∈ K → IsAlgebraic i.fieldRange y → y ∈ i.fieldRange
  /-- The embeddings are compatible with `r`. -/
  valuation_eq (c : C) : V'.valuation (g c) = V'.valuation (r (i c))

namespace IsBase

variable {V : ValuationSubring A} {V' : ValuationSubring A'} {K : Subfield A} {K' : Subfield A'}
  {r : A → A'} {C : Type*} [Field C] {i : C →+* A} {g : C →+* A'}

theorem fieldRange_le (h : IsBase V V' K K' r i g) : i.fieldRange ≤ K := by
  rintro _ ⟨c, rfl⟩
  exact h.left_mem c

theorem le_iff (h : IsBase V V' K K' r i g) (c d : C) :
    V.valuation (i c) ≤ V.valuation (i d) ↔ V'.valuation (g c) ≤ V'.valuation (g d) := by
  rw [h.valuation_eq, h.valuation_eq, h.isValueMap.le_iff (h.left_mem c) (h.left_mem d)]

end IsBase

/-- A *solution* of an extension problem for the set `T`: a field `L` with embeddings `j` into `K`
and `h` into `K'` that are compatible with `r`, such that `L` extends `C` and the image of `j`
contains `T`. -/
def IsBase.HasExtension {A : Type u} {A' : Type*} [Field A] [Field A'] {V : ValuationSubring A}
    {V' : ValuationSubring A'} {K : Subfield A} {K' : Subfield A'} {r : A → A'} {C : Type*}
    [Field C] {i : C →+* A} {g : C →+* A'} (_ : IsBase V V' K K' r i g) (T : Set A) : Prop :=
  ∃ (L : Type u) (_ : Field L) (j : L →+* A) (h : L →+* A'), (∀ y, j y ∈ K) ∧ (∀ y, h y ∈ K') ∧
    (∀ c, ∃ y, j y = i c ∧ h y = g c) ∧ (∀ w ∈ T, ∃ y, j y = w) ∧
    ∀ y, V'.valuation (h y) = V'.valuation (r (j y))

end P0086
