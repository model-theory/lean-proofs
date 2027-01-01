module

public import Formalized.P0021.Subsets.NearCalc
import Formalized.Common.ValuedFieldLift
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Lifting near a special point

Let `E ≤ E'` be algebraically closed subfields of the algebraically closed valued field `K`, and let
`x` be infinitely near over `E'` to an element `p` of `E`. The elements that are algebraic over `E`
and `x` behave like the values at `x` of algebraic functions with a limit at `p`.

* `P0021.exists_near_of_mem_fcl`: every such element in `coarse E'` is infinitely near to an element
  of `E`, its *standard part*.
* `P0021.exists_div_unit`: every nonzero element that is algebraic over `E'` and `x` is a unit of
  `coarse E'` times an element that is algebraic over `x - p`.
* `P0021.exists_affine_coordinate`: an algebraic function `A` that depends on a generic element `b`
  of `E'` can be normalized by an affine transformation over the field of `x` such that its standard
  part is not in `E`. So the first coefficient of the expansion of `A` at `p` that depends on `b`
  can be used without exponents and power series.

A point can be lifted over a field `k` that is not contained in `E'`, for example over the field of
`x`, if a coordinate `a` is replaced by an infinitely near one that behaves in the same way over
`k`:

* `P0021.exists_near_lift_of_residue`: if `a` is infinitely near to an element of `E'` that is
  generic over the residues of `k`;
* `P0021.exists_near_lift_of_near_zero`: if `k = E'`, and `a` is infinitely near to zero but not
  zero.
-/

@[expose] public section

open Set FirstOrder FieldClosure TauCeti
open Polynomial (aeval)

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] {E E' : Subfield K} {x y z x' y' : K}

/-! ### Elements that are algebraic over an element near a point of `E` -/

omit [ValuedField K] in
/-- An element that is algebraic over a subalgebra is algebraic over every subfield that contains
the subalgebra. -/
theorem isAlgebraic_of_subfield {A : Subalgebra E K} {k : Subfield K} (h : (A : Set K) ⊆ k)
    (hx : IsAlgebraic A x) : IsAlgebraic k x := by
  let f : A →+* k := (A.val : A →+* K).codRestrict k fun a => h a.2
  exact hx.ringHom_of_comp_eq f (RingHom.id K)
    (fun a b hab => Subtype.ext (congrArg (fun c : k => (c : K)) hab)) rfl

/-- Let `p` belong to the subfield `E` of `E'`. For a nonzero polynomial `H` over `E` there are an
exponent `n` and a nonzero element `e` of `E` such that for all `x` that are infinitely near to `p`
over `E'` the value of `H` at `x` is the `n`-th power of `x - p` times an element that is infinitely
near to `e`. -/
theorem exists_aeval_eq_pow_mul (hE : E ≤ E') {p : K} (hp : p ∈ E) {H : Polynomial E}
    (hH : H ≠ 0) : ∃ (n : ℕ) (e : K), e ∈ E ∧ e ≠ 0 ∧ ∀ x, Near E' x p →
      ∃ w, aeval x H = (x - p) ^ n * w ∧ Near E' w e := by
  obtain ⟨q, hq, hdvd⟩ := H.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hH ⟨p, hp⟩
  have h : aeval p q = ((q.eval ⟨p, hp⟩ : E) : K) :=
    Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (⟨p, hp⟩ : E) q
  refine ⟨H.rootMultiplicity ⟨p, hp⟩, aeval p q, h ▸ Subtype.prop _,
    fun h₀ => hdvd (Polynomial.dvd_iff_isRoot.2 (Subtype.ext (h.symm.trans h₀))),
    fun x hx => ⟨aeval x q, ?_, near_polynomial_aeval hE hx (mem_coarse_of_mem (hE hp)) q⟩⟩
  conv_lhs => rw [hq]
  rw [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  rfl

/-- A power of an element that is infinitely near to zero is infinitely near to zero. -/
theorem near_zero_pow {π : K} (hπ : Near E π 0) {m : ℕ} (hm : m ≠ 0) : Near E (π ^ m) 0 := by
  have h₁ := hπ.pow (coarse E).zero_mem m
  rwa [zero_pow hm] at h₁

/-- Let `π` be infinitely near to zero and let `w` and `w'` be infinitely near to nonzero elements
`e` and `e'` of `E`. If `π ^ n * w / (π ^ n' * w')` belongs to `coarse E`, then `n' ≤ n`. -/
theorem le_of_pow_mul_div_mem {π w w' e e' : K} (hπ₀ : π ≠ 0) (hπ : Near E π 0) {n n' : ℕ}
    (hw : Near E w e) (hw' : Near E w' e') (he : e ∈ E) (he' : e' ∈ E) (he₀ : e ≠ 0)
    (he₀' : e' ≠ 0) (h : π ^ n * w / (π ^ n' * w') ∈ coarse E) : n' ≤ n := by
  have hu' : w' / w ∈ coarse E := by
    have h₁ : Near E (w' / w) (e' / e) :=
      hw'.div hw (mem_coarse_of_mem he') (not_near_zero he he₀)
    exact h₁.mem_coarse (mem_coarse_of_mem (E.div_mem he' he))
  have hw₀ : w ≠ 0 := ne_zero_of_not_near (hw.not_near_zero (not_near_zero he he₀))
  have hw₀' : w' ≠ 0 := ne_zero_of_not_near (hw'.not_near_zero (not_near_zero he' he₀'))
  by_contra! hn
  -- the inverse is infinitely near to zero
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have h₁ := (((near_zero_pow hπ (Nat.succ_ne_zero m)).zero_mul hu').zero_mul h)
  have h₂ : π ^ (m + 1) * (w' / w) * (π ^ n * w / (π ^ (n + m + 1) * w')) = 1 := by
    field_simp
    ring
  rw [h₂] at h₁
  exact not_near_zero E.one_mem one_ne_zero h₁

/-- Let `π` be infinitely near to zero and let `w` and `w'` be infinitely near to nonzero elements
`e` and `e'` of `E`. If `n' ≤ n`, then `π ^ n * w / (π ^ n' * w')` is infinitely near to an element
that depends only on the exponents, on `e`, and on `e'`. -/
theorem near_pow_mul_div {π w w' e e' : K} (hπ₀ : π ≠ 0) (hπ : Near E π 0) {n n' : ℕ}
    (hn : n' ≤ n) (hw : Near E w e) (hw' : Near E w' e') (he : e ∈ E) (he' : e' ∈ E)
    (he₀' : e' ≠ 0) :
    Near E (π ^ n * w / (π ^ n' * w')) (if n' < n then 0 else e / e') := by
  have hu : Near E (w / w') (e / e') :=
    hw.div hw' (mem_coarse_of_mem he) (not_near_zero he' he₀')
  have hw₀' : w' ≠ 0 := ne_zero_of_not_near (hw'.not_near_zero (not_near_zero he' he₀'))
  rcases hn.eq_or_lt with rfl | hn
  · rw [ite_eq_right (lt_irrefl _), mul_div_mul_left _ _ (pow_ne_zero n' hπ₀)]
    exact hu
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have h₂ : π ^ (n' + m + 1) * w / (π ^ n' * w') = π ^ (m + 1) * (w / w') := by
      field_simp
      ring
    rw [ite_eq_left hn, h₂]
    exact (near_zero_pow hπ (Nat.succ_ne_zero m)).zero_mul
      (hu.mem_coarse (mem_coarse_of_mem (E.div_mem he he')))

/-- **Standard parts.** Let `x` be infinitely near over `E'` to the element `p` of the algebraically
closed subfield `E` of `E'`. Then every element of `coarse E'` that is algebraic over `E` and `x` is
infinitely near over `E'` to an element of `E`. -/
theorem exists_near_of_mem_fcl [IsAlgClosed E] (hE : E ≤ E') {p : K} (hp : p ∈ E)
    (hx : Near E' x p) {u : K} (hu : u ∈ fcl K (E ∪ {x})) (hu' : u ∈ coarse E') :
    ∃ e ∈ E, Near E' u e := by
  by_cases hxp : x = p
  · have h : (E ∪ {x} : Set K) = E := by
      rw [hxp, union_singleton]
      exact insert_eq_of_mem hp
    rw [h, fcl_eq_self] at hu
    exact ⟨u, hu, Near.refl u⟩
  -- the elements of the field that is generated by `x` over `E`
  let k : Subfield K := (IntermediateField.adjoin E {x}).toSubfield
  refine exists_near_of_isAlgebraic (k := k) hE (fun z hz hz' => ?_) ?_ hu'
  · obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff E _).1 hz
    by_cases hr : r = 0
    · refine ⟨0, E.zero_mem, ?_⟩
      rw [hr, map_zero, zero_div]
      exact Near.refl 0
    by_cases hs : s = 0
    · refine ⟨0, E.zero_mem, ?_⟩
      rw [hs, map_zero, div_zero]
      exact Near.refl 0
    obtain ⟨n, e, he, he₀, h₁⟩ := exists_aeval_eq_pow_mul hE hp hr
    obtain ⟨n', e', he', he₀', h₂⟩ := exists_aeval_eq_pow_mul hE hp hs
    obtain ⟨w, h₁, hw⟩ := h₁ x hx
    obtain ⟨w', h₂, hw'⟩ := h₂ x hx
    rw [h₁, h₂] at hz' ⊢
    have hπ := near_iff_sub.1 hx
    have hπ₀ := sub_ne_zero.2 hxp
    have hn := le_of_pow_mul_div_mem hπ₀ hπ hw hw' (hE he) (hE he') he₀ he₀' hz'
    refine ⟨_, ?_, near_pow_mul_div hπ₀ hπ hn hw hw' (hE he) (hE he') he₀'⟩
    split_ifs
    exacts [E.zero_mem, E.div_mem he he']
  · rw [mem_fcl_union_iff] at hu
    refine isAlgebraic_of_subfield ?_ hu
    intro z hz
    exact IntermediateField.algebra_adjoin_le_adjoin E _ hz

theorem valuation_eq_one_iff : (coarse E).valuation x = 1 ↔ x ∈ coarse E ∧ ¬ Near E x 0 := by
  rw [mem_coarse_iff, near_zero_iff, not_lt]
  exact le_antisymm_iff

/-- **Values of algebraic elements.** Let `x` be infinitely near over `E'` to the element `p` of
`E'`, and different from `p`. Let `k` be an algebraically closed subfield of `K` that contains
`x - p`. Every nonzero element that is algebraic over `E'` and `x` is the product of an element of
`k` and a unit of `coarse E'`. -/
theorem exists_div_unit {k : Subfield K} [IsAlgClosed k] {p : K} (hp : p ∈ E') (hx : Near E' x p)
    (hxp : x ≠ p) (hk : x - p ∈ k) {u : K} (hu : u ∈ fcl K (E' ∪ {x})) (hu₀ : u ≠ 0) :
    ∃ h ∈ k, h ≠ 0 ∧ u / h ∈ coarse E' ∧ ¬ Near E' (u / h) 0 := by
  let V := (coarse E').valuation
  have hπ : x - p ≠ 0 := sub_ne_zero.2 hxp
  obtain ⟨P, hP, hPu⟩ := (mem_fcl_union_iff E').1 hu
  -- the values of the coefficients of the equation
  have hcoeff (i) (hi : i ∈ P.support) : ∃ n : ℕ, V (P.coeff i : K) = V (x - p) ^ n := by
    obtain ⟨H, hH⟩ : ∃ H : Polynomial E', aeval x H = (P.coeff i : K) := by
      have h : (P.coeff i : K) ∈ (Polynomial.aeval (R := E') x).range :=
        (Algebra.adjoin_singleton_eq_range_aeval E' x).le (P.coeff i).2
      exact h
    have hH₀ : H ≠ 0 := by
      rintro rfl
      rw [map_zero] at hH
      exact Polynomial.mem_support_iff.1 hi (Subtype.ext hH.symm)
    obtain ⟨n, e, he, he₀, h₁⟩ := exists_aeval_eq_pow_mul le_rfl hp hH₀
    obtain ⟨w, h₁, hw⟩ := h₁ x hx
    refine ⟨n, ?_⟩
    have h₂ : V w = 1 := valuation_eq_one_iff.2 ⟨hw.mem_coarse (mem_coarse_of_mem he),
      hw.not_near_zero (not_near_zero he he₀)⟩
    rw [← hH, h₁, map_mul, map_pow, h₂, mul_one]
  -- two terms of the equation have the same value
  have hsum : ∑ i ∈ P.support, (P.coeff i : K) * u ^ i = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum] at hPu
    exact hPu
  obtain ⟨i, hi, hmax⟩ := P.support.exists_max_image (fun i => V ((P.coeff i : K) * u ^ i))
    (Polynomial.support_nonempty.2 hP)
  have hVi : V ((P.coeff i : K) * u ^ i) ≠ 0 := by
    rw [Ne, map_eq_zero]
    refine mul_ne_zero (fun h => ?_) (pow_ne_zero i hu₀)
    exact Polynomial.mem_support_iff.1 hi (Subtype.ext h)
  obtain ⟨j, hj, hij, hVj⟩ : ∃ j ∈ P.support, j ≠ i ∧
      V ((P.coeff j : K) * u ^ j) = V ((P.coeff i : K) * u ^ i) := by
    by_contra! h
    have h₁ : V (∑ j ∈ P.support.erase i, (P.coeff j : K) * u ^ j) <
        V ((P.coeff i : K) * u ^ i) := by
      refine V.map_sum_lt hVi fun j hj => ?_
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_erase.1 hj
      exact lt_of_le_of_ne (hmax j hj₂) (h j hj₂ hj₁)
    rw [← Finset.add_sum_erase _ _ hi, add_eq_zero_iff_eq_neg] at hsum
    rw [hsum, V.map_neg] at h₁
    exact lt_irrefl _ h₁
  obtain ⟨n, hn⟩ := hcoeff i hi
  obtain ⟨n', hn'⟩ := hcoeff j hj
  rw [map_mul, map_mul, map_pow, map_pow, hn, hn'] at hVj
  -- a root of a quotient of powers of `x - p`
  have key (i j n n' : ℕ) (hij : i < j)
      (hV : V (x - p) ^ n' * V u ^ j = V (x - p) ^ n * V u ^ i) :
      ∃ h ∈ k, h ≠ 0 ∧ u / h ∈ coarse E' ∧ ¬ Near E' (u / h) 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    obtain ⟨h, hh⟩ := IsAlgClosed.exists_pow_nat_eq
      ((⟨x - p, hk⟩ : k) ^ n / (⟨x - p, hk⟩ : k) ^ n') (Nat.succ_pos m)
    have hh' : (h : K) ^ (m + 1) = (x - p) ^ n / (x - p) ^ n' := congrArg Subtype.val hh
    have hh₀ : (h : K) ≠ 0 := by
      intro h₀
      rw [h₀, zero_pow (Nat.succ_ne_zero m), eq_comm] at hh'
      exact div_ne_zero (pow_ne_zero n hπ) (pow_ne_zero n' hπ) hh'
    refine ⟨h, h.2, hh₀, valuation_eq_one_iff.1 ?_⟩
    have hVu : V u ≠ 0 := (map_ne_zero V).2 hu₀
    have hVπ : V (x - p) ≠ 0 := (map_ne_zero V).2 hπ
    have h₁ : V u ^ (m + 1) = V (x - p) ^ n / V (x - p) ^ n' := by
      rw [eq_div_iff (pow_ne_zero _ hVπ)]
      refine mul_right_cancel₀ (pow_ne_zero i hVu) ?_
      rw [← hV, show i + m + 1 = (m + 1) + i by omega, pow_add _ (m + 1) i, ← mul_assoc,
        mul_comm (V (x - p) ^ n')]
    have h₂ : V (u / h) ^ (m + 1) = 1 := by
      rw [map_div₀, div_pow, h₁, ← map_pow V (h : K), hh', map_div₀, map_pow, map_pow, div_self]
      exact div_ne_zero (pow_ne_zero n hVπ) (pow_ne_zero n' hVπ)
    exact (pow_eq_one_iff.1 h₂).resolve_right (Nat.succ_ne_zero m)
  rcases lt_or_gt_of_ne hij with h | h
  · exact key j i n' n h hVj.symm
  · exact key i j n n' h hVj

/-- **A coordinate with a generic standard part.** Let `x` be infinitely near over `E'` to the
element `p` of `E'`, and different from `p`. Let `k` be an algebraically closed field that contains
`x - p`, and suppose that every element of `k` in `coarse E'` is infinitely near to an element of
the algebraically closed subfield `E` of `E'`. Let `A` be algebraic over `E'` and `x`, and suppose
that an element `b` of `E'` that does not belong to `E` is algebraic over `k` and `A`. Then there
are `g` and `h ≠ 0` in `k` such that `(A - g) / h` belongs to `coarse E'` and is not infinitely near
to an element of `E`.

Otherwise the factors `A - g` of the values at `A` of the polynomials over `k` would be infinitely
near, up to factors from `k`, to elements of `E`. So the same would be true for all elements of the
field that is generated by `k` and `A`, and `b` would belong to `E`. -/
theorem exists_affine_coordinate {k : Subfield K} [IsAlgClosed E] [IsAlgClosed k] (hE : E ≤ E')
    (hk : ∀ z ∈ k, z ∈ coarse E' → ∃ e ∈ E, Near E' z e) {p : K} (hp : p ∈ E')
    (hx : Near E' x p) (hxp : x ≠ p) (hxk : x - p ∈ k) (hkx : (k : Set K) ⊆ fcl K (E' ∪ {x}))
    {A b : K} (hA : A ∈ fcl K (E' ∪ {x})) (hb : b ∈ E') (hbE : b ∉ E)
    (hbA : b ∈ fcl K (k ∪ {A})) :
    ∃ g ∈ k, ∃ h ∈ k, h ≠ 0 ∧ (A - g) / h ∈ coarse E' ∧ ∀ e ∈ E, ¬ Near E' ((A - g) / h) e := by
  by_contra! H
  have hbc := mem_coarse_of_mem hb
  have hbn (e) (he : e ∈ E) : ¬ Near E' b e := fun h => hbE (h.eq hb (hE he) ▸ he)
  have hAk : A ∉ k := fun h => by
    have h₁ : (k ∪ {A} : Set K) = k := by
      rw [union_singleton]
      exact insert_eq_of_mem h
    rw [h₁, fcl_eq_self] at hbA
    obtain ⟨e, he, h₂⟩ := hk b hbA hbc
    exact hbn e he h₂
  -- the elements that are infinitely near to nonzero elements of `E`, up to factors from `k`
  let S (z : K) : Prop := ∃ h ∈ k, h ≠ 0 ∧ ∃ e ∈ E, e ≠ 0 ∧ Near E' (z / h) e
  have hlin (g) (hg : g ∈ k) : S (A - g) := by
    have h₁ : A - g ≠ 0 := sub_ne_zero.2 fun h => hAk (h ▸ hg)
    have h₂ : A - g ∈ fcl K (E' ∪ {x}) := (fclSubfield K (E' ∪ {x})).sub_mem hA (hkx hg)
    obtain ⟨h, hh, hh₀, h₃, h₄⟩ := exists_div_unit hp hx hxp hxk h₂ h₁
    obtain ⟨e, he, h₅⟩ := H g hg h hh hh₀ h₃
    refine ⟨h, hh, hh₀, e, he, ?_, h₅⟩
    rintro rfl
    exact h₄ h₅
  have hmul (y z : K) (hy : S y) (hz : S z) : S (y * z) := by
    obtain ⟨h, hh, hh₀, e, he, he₀, h₁⟩ := hy
    obtain ⟨h', hh', hh₀', e', he', he₀', h₁'⟩ := hz
    refine ⟨h * h', k.mul_mem hh hh', mul_ne_zero hh₀ hh₀', e * e', E.mul_mem he he',
      mul_ne_zero he₀ he₀', ?_⟩
    rw [mul_div_mul_comm]
    exact h₁.mul h₁' (mem_coarse_of_mem (hE he)) (mem_coarse_of_mem (hE he'))
  have hconst (z : K) (hz : z ∈ k) (hz₀ : z ≠ 0) : S z :=
    ⟨z, hz, hz₀, 1, E.one_mem, one_ne_zero, by rw [div_self hz₀]; exact Near.refl 1⟩
  have hpoly (q : Polynomial k) (hq : q ≠ 0) : S (aeval A q) := by
    have h₁ := (IsAlgClosed.splits q).eq_prod_roots
    rw [h₁, map_mul, Polynomial.aeval_C]
    refine hmul _ _ (hconst _ (Subtype.prop _) ?_) ?_
    · exact fun h => hq (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    · rw [map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_induction S _ hmul (hconst 1 k.one_mem one_ne_zero) fun z hz => ?_
      obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 hz
      rw [Function.comp_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      exact hlin g g.2
  -- the field that is generated by `A` over `k`
  let k' : Subfield K := (IntermediateField.adjoin k {A}).toSubfield
  have hk' (z) (hz : z ∈ k') (hz' : z ∈ coarse E') : ∃ e ∈ E, Near E' z e := by
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k _).1 hz
    by_cases hr : r = 0
    · refine ⟨0, E.zero_mem, ?_⟩
      rw [hr, map_zero, zero_div]
      exact Near.refl 0
    by_cases hs : s = 0
    · refine ⟨0, E.zero_mem, ?_⟩
      rw [hs, map_zero, div_zero]
      exact Near.refl 0
    obtain ⟨h₁, hh₁, hh₁₀, e₁, he₁, he₁₀, hn₁⟩ := hpoly r hr
    obtain ⟨h₂, hh₂, hh₂₀, e₂, he₂, he₂₀, hn₂⟩ := hpoly s hs
    have hu₁ := not_near_zero (hE he₁) he₁₀
    have hu₂ := not_near_zero (hE he₂) he₂₀
    have hr₀ : aeval A r ≠ 0 := fun h => ne_zero_of_not_near (hn₁.not_near_zero hu₁)
      (by rw [h, zero_div])
    have hs₀ : aeval A s ≠ 0 := fun h => ne_zero_of_not_near (hn₂.not_near_zero hu₂)
      (by rw [h, zero_div])
    have h₃ : h₁ / h₂ ∈ coarse E' := by
      have h₄ : h₁ / h₂ = aeval A r / aeval A s * ((aeval A s / h₂) / (aeval A r / h₁)) := by
        field_simp
      rw [h₄]
      exact mul_mem hz' ((hn₂.div hn₁ (mem_coarse_of_mem (hE he₂)) hu₁).mem_coarse
        (mem_coarse_of_mem (E'.div_mem (hE he₂) (hE he₁))))
    obtain ⟨e, he, h₄⟩ := hk _ (k.div_mem hh₁ hh₂) h₃
    refine ⟨e * (e₁ / e₂), E.mul_mem he (E.div_mem he₁ he₂), ?_⟩
    have h₅ : aeval A r / aeval A s = h₁ / h₂ * ((aeval A r / h₁) / (aeval A s / h₂)) := by
      field_simp
    rw [h₅]
    exact h₄.mul (hn₁.div hn₂ (mem_coarse_of_mem (hE he₁)) hu₂) (mem_coarse_of_mem (hE he))
      (mem_coarse_of_mem (E'.div_mem (hE he₁) (hE he₂)))
  obtain ⟨e, he, h₁⟩ := exists_near_of_isAlgebraic (k := k') hE hk' (by
    rw [mem_fcl_union_iff] at hbA
    exact isAlgebraic_of_subfield (fun z hz => IntermediateField.algebra_adjoin_le_adjoin k _ hz)
      hbA) hbc
  exact hbn e he h₁

/-! ### Lifting over a subfield that is not contained in `E'` -/

/-- Let `a` and `a'` be transcendental over the subfield `k`, and suppose that quotients of
polynomials over `k` have infinitely near values at `a` and `a'` if the value at `a` belongs to
`coarse E'`. Then for every point `b` with coordinates in `coarse E'` there is an infinitely near
point `b'` such that `(a', b')` satisfies all polynomial relations over `k` that hold for
`(a, b)`. -/
theorem exists_near_lift_of_polynomial [IsAlgClosed K] (hE' : coarse E' ≠ ⊤) {k : Subfield K}
    {a a' : K} (h₀ : ∀ H : Polynomial k, H ≠ 0 → aeval a H ≠ 0 ∧ aeval a' H ≠ 0)
    (h : ∀ H₁ H₂ : Polynomial k, H₁ ≠ 0 → H₂ ≠ 0 → aeval a H₁ / aeval a H₂ ∈ coarse E' →
      Near E' (aeval a' H₁ / aeval a' H₂) (aeval a H₁ / aeval a H₂)) {β : Type} [Finite β]
    {b : β → K} (hb : ∀ i, b i ∈ coarse E') :
    ∃ b' : β → K, (∀ i, Near E' (b' i) (b i)) ∧
      ideal k (Sum.elim (fun _ : Unit => a) b) ≤ ideal k (Sum.elim (fun _ : Unit => a') b') := by
  -- the two homomorphisms from the field of rational functions over `k`
  let F := FractionRing (Polynomial k)
  have hinj : Function.Injective ((aeval a : Polynomial k →ₐ[k] K) : Polynomial k →+* K) :=
    (injective_iff_map_eq_zero _).2 fun H hH => by
      by_contra hne
      exact (h₀ H hne).1 hH
  have hinj' : Function.Injective ((aeval a' : Polynomial k →ₐ[k] K) : Polynomial k →+* K) :=
    (injective_iff_map_eq_zero _).2 fun H hH => by
      by_contra hne
      exact (h₀ H hne).2 hH
  let g : F →+* K := IsFractionRing.lift hinj
  let g' : F →+* K := IsFractionRing.lift hinj'
  have hg (H : Polynomial k) : g (algebraMap _ F H) = aeval a H :=
    IsFractionRing.lift_algebraMap hinj H
  have hg' (H : Polynomial k) : g' (algebraMap _ F H) = aeval a' H :=
    IsFractionRing.lift_algebraMap hinj' H
  have hgg' (x) (hx : g x ∈ coarse E') : (coarse E').valuation (g' x - g x) < 1 := by
    obtain ⟨H₁, H₂, hH₂, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial k) x
    rw [← near_iff, map_div₀, map_div₀, hg, hg, hg', hg']
    rw [map_div₀, hg, hg] at hx
    by_cases hH₁ : H₁ = 0
    · rw [hH₁, map_zero, map_zero, zero_div, zero_div]
      exact Near.refl 0
    · exact h H₁ H₂ hH₁ (nonZeroDivisors.ne_zero hH₂) hx
  obtain ⟨z, hz, hzH⟩ := (coarse E').exists_eval₂_eq_zero_of_congr hE' g g' hgg' hb
  · refine ⟨z, fun i => near_iff.2 (hz i), fun H hH => ?_⟩
    -- regard `H` as a polynomial over the field `F`
    let ι : MvPolynomial (Unit ⊕ β) k →+* MvPolynomial β F := MvPolynomial.eval₂Hom
      (MvPolynomial.C.comp ((algebraMap (Polynomial k) F).comp Polynomial.C))
      (Sum.elim (fun _ => MvPolynomial.C (algebraMap (Polynomial k) F Polynomial.X))
        MvPolynomial.X)
    have h₁ (g₁ : F →+* K) (a₁ : K) (hg₁ : ∀ H : Polynomial k, g₁ (algebraMap _ F H) =
        aeval a₁ H) (b₁ : β → K) :
        (MvPolynomial.eval₂Hom g₁ b₁).comp ι =
          (MvPolynomial.aeval (R := k) (Sum.elim (fun _ : Unit => a₁) b₁)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun x => ?_) ?_
      · simp [ι, hg₁]
      · rintro (i | i)
        · simp [ι, hg₁]
        · simp [ι]
    have h₂ := DFunLike.congr_fun (h₁ g a hg b) H
    have h₃ := DFunLike.congr_fun (h₁ g' a' hg' z) H
    exact h₃.symm.trans (hzH (ι H) (h₂.trans hH))

/-- **Lifting at a residually generic element.** Let `k` be a subfield of `K` such that every
element of `k` in `coarse E'` is infinitely near to an element of the algebraically closed subfield
`E` of `E'`. Let `a` and `a'` be infinitely near to an element of `E'` that does not belong to `E`.
Then for every point `b` with coordinates in `coarse E'` there is an infinitely near point `b'` such
that `(a', b')` satisfies all polynomial relations over `k` that hold for `(a, b)`. -/
theorem exists_near_lift_of_residue [IsAlgClosed K] [IsAlgClosed E] (hE' : coarse E' ≠ ⊤)
    (hE : E ≤ E') {k : Subfield K} (hk : ∀ z ∈ k, z ∈ coarse E' → ∃ e ∈ E, Near E' z e)
    {c a a' : K} (hc : c ∈ E') (hcE : c ∉ E) (ha : Near E' a c) (ha' : Near E' a' c) {β : Type}
    [Finite β] {b : β → K} (hb : ∀ i, b i ∈ coarse E') :
    ∃ b' : β → K, (∀ i, Near E' (b' i) (b i)) ∧
      ideal k (Sum.elim (fun _ : Unit => a) b) ≤ ideal k (Sum.elim (fun _ : Unit => a') b') := by
  have hcc := mem_coarse_of_mem hc
  -- the values of a polynomial at `a` and at `a'`
  have key (H : Polynomial k) (hH : H ≠ 0) : ∃ d : K, d ≠ 0 ∧ ∃ e ∈ E', e ≠ 0 ∧
      Near E' (aeval a H / d) e ∧ Near E' (aeval a' H / d) e := by
    obtain ⟨d, -, hd, H₀, hH₀, h⟩ := exists_normalization hE hk hH
    have h₁ : aeval c H₀ ≠ 0 := fun h₀ => by
      refine hcE ?_
      have h₂ : c ∈ fcl K E := (mem_fcl_coe_iff E).2 ⟨H₀, hH₀, h₀⟩
      rwa [fcl_eq_self] at h₂
    have h₂ : aeval c H₀ ∈ E' := by
      rw [Polynomial.aeval_eq_sum_range]
      refine E'.sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      exact E'.mul_mem (hE (H₀.coeff i).2) (E'.pow_mem hc i)
    exact ⟨d, hd, _, h₂, h₁, (h a (ha.mem_coarse hcc)).trans (near_polynomial_aeval hE ha hcc H₀),
      (h a' (ha'.mem_coarse hcc)).trans (near_polynomial_aeval hE ha' hcc H₀)⟩
  refine exists_near_lift_of_polynomial hE' (fun H hH => ?_) (fun H₁ H₂ hH₁ hH₂ hq => ?_) hb
  · obtain ⟨d, hd, e, he, he₀, h₁, h₂⟩ := key H hH
    have h₃ := not_near_zero he he₀
    exact ⟨fun h => ne_zero_of_not_near (h₁.not_near_zero h₃) (by rw [h, zero_div]),
      fun h => ne_zero_of_not_near (h₂.not_near_zero h₃) (by rw [h, zero_div])⟩
  · obtain ⟨d₁, hd₁, e₁, he₁, he₁₀, h₁, h₁'⟩ := key H₁ hH₁
    obtain ⟨d₂, hd₂, e₂, he₂, he₂₀, h₂, h₂'⟩ := key H₂ hH₂
    have h₃ := not_near_zero he₂ he₂₀
    have h₄ (s t : K) : s / t = d₁ / d₂ * ((s / d₁) / (t / d₂)) := by
      field_simp
    -- the quotient of the constants belongs to `coarse E'`
    have h₅ : d₁ / d₂ ∈ coarse E' := by
      have h₆ : d₁ / d₂ = aeval a H₁ / aeval a H₂ * ((aeval a H₂ / d₂) / (aeval a H₁ / d₁)) := by
        have h₇ := ne_zero_of_not_near (h₁.not_near_zero (not_near_zero he₁ he₁₀))
        have h₈ := ne_zero_of_not_near (h₂.not_near_zero h₃)
        have h₉ : aeval a H₁ ≠ 0 := fun h => h₇ (by rw [h, zero_div])
        have h₁₀ : aeval a H₂ ≠ 0 := fun h => h₈ (by rw [h, zero_div])
        field_simp
      rw [h₆]
      exact mul_mem hq ((h₂.div h₁ (mem_coarse_of_mem he₂) (not_near_zero he₁ he₁₀)).mem_coarse
        (mem_coarse_of_mem (E'.div_mem he₂ he₁)))
    rw [h₄ (aeval a' H₁), h₄ (aeval a H₁)]
    have h₆ := h₁.div h₂ (mem_coarse_of_mem he₁) h₃
    have h₇ := h₁'.div h₂' (mem_coarse_of_mem he₁) h₃
    exact (Near.refl _).mul (h₇.trans h₆.symm) h₅
      (h₆.mem_coarse (mem_coarse_of_mem (E'.div_mem he₁ he₂)))

/-- **Lifting at an element that is infinitely near to zero.** Let `a` and `a'` be infinitely near
to zero over `E'` and different from zero. Then for every point `b` with coordinates in `coarse E'`
there is an infinitely near point `b'` such that `(a', b')` satisfies all polynomial relations over
`E'` that hold for `(a, b)`. -/
theorem exists_near_lift_of_near_zero [IsAlgClosed K] (hE' : coarse E' ≠ ⊤) {a a' : K}
    (ha : Near E' a 0) (ha₀ : a ≠ 0) (ha' : Near E' a' 0) (ha₀' : a' ≠ 0) {β : Type} [Finite β]
    {b : β → K} (hb : ∀ i, b i ∈ coarse E') :
    ∃ b' : β → K, (∀ i, Near E' (b' i) (b i)) ∧
      ideal E' (Sum.elim (fun _ : Unit => a) b) ≤ ideal E' (Sum.elim (fun _ : Unit => a') b') := by
  refine exists_near_lift_of_polynomial hE' (fun H hH => ?_) (fun H₁ H₂ hH₁ hH₂ hq => ?_) hb
  · obtain ⟨n, e, he, he₀, h⟩ := exists_aeval_eq_pow_mul le_rfl E'.zero_mem hH
    have h₀ := not_near_zero he he₀
    obtain ⟨w, h₁, h₂⟩ := h a ha
    obtain ⟨w', h₁', h₂'⟩ := h a' ha'
    rw [h₁, h₁', sub_zero, sub_zero]
    exact ⟨mul_ne_zero (pow_ne_zero n ha₀) (ne_zero_of_not_near (h₂.not_near_zero h₀)),
      mul_ne_zero (pow_ne_zero n ha₀') (ne_zero_of_not_near (h₂'.not_near_zero h₀))⟩
  · obtain ⟨n₁, e₁, he₁, he₁₀, h₁⟩ := exists_aeval_eq_pow_mul le_rfl E'.zero_mem hH₁
    obtain ⟨n₂, e₂, he₂, he₂₀, h₂⟩ := exists_aeval_eq_pow_mul le_rfl E'.zero_mem hH₂
    obtain ⟨w₁, h₃, h₄⟩ := h₁ a ha
    obtain ⟨w₂, h₅, h₆⟩ := h₂ a ha
    obtain ⟨w₁', h₃', h₄'⟩ := h₁ a' ha'
    obtain ⟨w₂', h₅', h₆'⟩ := h₂ a' ha'
    rw [sub_zero] at h₃ h₅ h₃' h₅'
    rw [h₃, h₅] at hq ⊢
    rw [h₃', h₅']
    have hn := le_of_pow_mul_div_mem ha₀ ha h₄ h₆ he₁ he₂ he₁₀ he₂₀ hq
    exact (near_pow_mul_div ha₀' ha' hn h₄' h₆' he₁ he₂ he₂₀).trans
      (near_pow_mul_div ha₀ ha hn h₄ h₆ he₁ he₂ he₂₀).symm

end P0021
