module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Formalized.P0089.Defs

/-!
# P0089: the valuation ring is the image of `z / (f(y) f(z))`

Let `O` be a henselian valuation ring of a field `K`, and let `f` be a polynomial with integer
coefficients and of degree at least `2` that satisfies the condition `P0089.Good` in the residue
field of `O`. Then `f` has no zero in `K`, and

`O = {z / (f(y) f(z)) : y, z ∈ K}`

(`P0089.range_eq`). So the formula `∃ y ∃ z, x f(y) f(z) = z` defines `O` in `K` (`P0089.mem_iff`).
There is no assumption on the characteristic or on the value group, and the trivial valuation
(`O = K`) is allowed. As in `P0088`, the valued field is given by `K` and `O : ValuationSubring K`,
and it is henselian if `O` is a henselian local ring.

The inclusion `⊇` holds for every valuation ring, henselian or not. We only use that `O` is
integrally closed in `K` and that it contains `y` or `y⁻¹` for all `y ∈ K`: the leading coefficient
of `f` is a unit of `O`, so if `f(y) = r(y)` for a polynomial `r` over `O` of smaller degree, then
`y ∈ O` (`P0089.mem_of_aeval_eq`). This shows `1 / f(y) ∈ O` and `z / f(z) ∈ O` for all `y, z ∈ K`.

For the inclusion `⊆`, let `x ∈ O`, and let `c` be its residue. The condition `P0089.Good` gives `a`
and `b` in the residue field such that `b` is a simple zero of the polynomial `c f(a) f(Z) - Z`. We
lift `a` to an element `y` of `O` and apply Hensel's lemma to `x f(y) f(Z) - Z`.

There are two differences from the paper on P0089. The paper applies Hensel's lemma to the other
variable, and so it treats the elements of the maximal ideal separately. And it takes a monic
polynomial `f`, while here the leading coefficient of `f` only has to be different from zero in the
residue field.
-/

@[expose] public section

open Polynomial IsLocalRing

namespace P0089

/-- The residue of `f(y)` is the value of `f` at the residue of `y`. -/
theorem residue_aeval {R : Type*} [CommRing R] [IsLocalRing R] (y : R) (f : ℤ[X]) :
    residue R (aeval y f) = aeval (residue R y) f :=
  (aeval_algebraMap_apply (ResidueField R) y f).symm

variable {K : Type*} [Field K] (O : ValuationSubring K) {f : ℤ[X]}

/-- For `y ∈ O` it does not matter whether `f(y)` is computed in `O` or in `K`. -/
theorem coe_aeval (y : O) (f : ℤ[X]) : ((aeval y f : O) : K) = aeval (y : K) f :=
  (aeval_algebraMap_apply K y f).symm

/-! ### Every quotient `z / (f(y) f(z))` lies in the valuation ring -/

/-- If the leading coefficient of a polynomial over `O` is a unit, then all its zeros in `K` lie in
`O`, because `O` is integrally closed. -/
theorem mem_of_aeval_eq_zero {h : O[X]} (hu : IsUnit h.leadingCoeff) {y : K}
    (hy : aeval y h = 0) : y ∈ O := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul h y hy)
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  rw [Algebra.smul_def] at hz
  have hy' : y = algebraMap O K (w * z) := by
    rw [map_mul, hz, ← mul_assoc, ← map_mul, hw, map_one, one_mul]
  exact hy' ▸ (w * z).2

/-- Suppose that the leading coefficient of `f` is not zero in the residue field. If `f(y) = r(y)`
for a polynomial `r` over `O` whose degree is smaller than that of `f`, then `y` lies in `O`. -/
theorem mem_of_aeval_eq (hf : (f.leadingCoeff : ResidueField O) ≠ 0) {r : O[X]}
    (hr : r.natDegree < f.natDegree) {y : K} (h : aeval y f = aeval y r) : y ∈ O := by
  have hu : IsUnit (Int.castRingHom O f.leadingCoeff) := by
    rw [← residue_ne_zero_iff_isUnit, eq_intCast, map_intCast]
    exact hf
  have hdeg : r.degree < (f.map (Int.castRingHom O)).degree :=
    degree_lt_degree (by rwa [natDegree_map_of_leadingCoeff_ne_zero _ hu.ne_zero])
  refine mem_of_aeval_eq_zero O (h := f.map (Int.castRingHom O) - r) ?_ ?_
  · rwa [leadingCoeff_sub_of_degree_lt hdeg, leadingCoeff_map_of_leadingCoeff_ne_zero _ hu.ne_zero]
  · have : aeval y (f.map (Int.castRingHom O)) = aeval y f := aeval_map_algebraMap O y f
    rw [map_sub, this, h, sub_self]

/-- If `f` has no zero in the residue field, then `f(y)` is a unit of `O` for all `y ∈ O`. -/
theorem isUnit_aeval (hf : ∀ c : ResidueField O, aeval c f ≠ 0) (y : O) : IsUnit (aeval y f) := by
  rw [← residue_ne_zero_iff_isUnit, residue_aeval]
  exact hf _

/-- The polynomial `f` has no zero in `K`, and `1 / f(y)` lies in `O` for all `y ∈ K`. Compare
Lemma 2.1 in A. Fehm, *Existential ∅-definability of henselian valuation rings*, J. Symb. Log. 80
(2015), 301–307. -/
theorem aeval_ne_zero_and_inv_mem (hd : 0 < f.natDegree) (hf : Good (ResidueField O) f) (y : K) :
    aeval y f ≠ 0 ∧ (aeval y f)⁻¹ ∈ O := by
  by_cases h : aeval y f ∈ O
  · have hy : y ∈ O := mem_of_aeval_eq O hf.lead (r := C ⟨aeval y f, h⟩) (by simpa using hd)
      (by rw [aeval_C]; rfl)
    lift y to O using hy
    obtain ⟨w, hw⟩ := (isUnit_aeval O hf.noZero y).exists_right_inv
    have hw' : aeval (y : K) f * (w : K) = 1 := by
      rw [← coe_aeval]
      exact_mod_cast congrArg Subtype.val hw
    exact ⟨left_ne_zero_of_mul_eq_one hw', inv_eq_of_mul_eq_one_right hw' ▸ w.2⟩
  · exact ⟨fun h0 => h (h0 ▸ O.zero_mem), (O.mem_or_inv_mem _).resolve_left h⟩

/-- The quotient `z / f(z)` lies in `O` for all `z ∈ K`. Otherwise its inverse `r` lies in `O`, and
`f(z) = r z` shows that `z` lies in `O`, because the degree of `f` is at least `2`. Since `1 / f(z)`
lies in `O` as well, so does `z / f(z)`. -/
theorem div_aeval_mem (hd : 2 ≤ f.natDegree) (hf : Good (ResidueField O) f) (z : K) :
    z / aeval z f ∈ O := by
  by_contra h
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact h (by simp)
  have hr : aeval z f / z ∈ O := by
    simpa using (O.mem_or_inv_mem (z / aeval z f)).resolve_left h
  have hz : z ∈ O := by
    refine mem_of_aeval_eq O hf.lead (r := C ⟨aeval z f / z, hr⟩ * X) ?_ ?_
    · calc _ ≤ (X : O[X]).natDegree := natDegree_C_mul_le _ _
        _ < f.natDegree := by rw [natDegree_X]; omega
    · rw [map_mul, aeval_C, aeval_X]
      exact (div_mul_cancel₀ _ hz0).symm
  exact h (div_eq_mul_inv z _ ▸ O.mul_mem _ _ hz (aeval_ne_zero_and_inv_mem O (by omega) hf z).2)

/-! ### Every element of the valuation ring has this form -/

/-- **Hensel's lemma** solves `x f(y) f(z) = z` for every `x ∈ O`. -/
theorem exists_mul_aeval_eq [HenselianLocalRing O] (hf : Good (ResidueField O) f) (x : O) :
    ∃ y z : O, x * aeval y f * aeval z f = z := by
  obtain ⟨a, b, h₁, h₂⟩ := hf.point (residue O x)
  obtain ⟨y, rfl⟩ := residue_surjective a
  obtain ⟨b', rfl⟩ := residue_surjective b
  let G : O[X] := C (x * aeval y f) * f.map (Int.castRingHom O) - X
  have hev (g : ℤ[X]) (t : O) : (g.map (Int.castRingHom O)).eval t = aeval t g :=
    eval_map_algebraMap g t
  have hG (t : O) : G.eval t = x * aeval y f * aeval t f - t := by simp [G, hev]
  have hG' (t : O) : (derivative G).eval t = x * aeval y f * aeval t (derivative f) - 1 := by
    simp [G, hev]
  obtain ⟨z, hz, -⟩ := HenselianLocalRing.exists_isRoot (f := G) (a₀ := b')
    (by
      rw [← residue_eq_zero_iff, hG]
      simp only [map_sub, map_mul, residue_aeval]
      exact sub_eq_zero.2 h₁)
    (by
      rw [← residue_ne_zero_iff_isUnit, hG']
      simp only [map_sub, map_mul, map_one, residue_aeval]
      exact sub_ne_zero.2 h₂)
  exact ⟨y, z, sub_eq_zero.1 ((hG z).symm.trans hz)⟩

/-- **Theorem.** Let `f` have degree at least `2`. The formula `∃ y ∃ z, x f(y) f(z) = z` defines
the valuation ring in every henselian valued field in whose residue field `f` satisfies the
condition `P0089.Good`. -/
theorem mem_iff {K : Type*} [Field K] (O : ValuationSubring K) [HenselianLocalRing O] {f : ℤ[X]}
    (hd : 2 ≤ f.natDegree) (hf : Good (ResidueField O) f) (x : K) :
    x ∈ O ↔ ∃ y z : K, x * aeval y f * aeval z f = z := by
  constructor
  · intro hx
    obtain ⟨y, z, h⟩ := exists_mul_aeval_eq O hf ⟨x, hx⟩
    exact ⟨y, z, by simpa [coe_aeval] using congrArg Subtype.val h⟩
  · rintro ⟨y, z, h⟩
    obtain ⟨hy, hy'⟩ := aeval_ne_zero_and_inv_mem O (by omega) hf y
    have hz := (aeval_ne_zero_and_inv_mem O (by omega) hf z).1
    have hx : x = (aeval y f)⁻¹ * (z / aeval z f) := by
      field_simp
      exact h
    exact hx ▸ O.mul_mem _ _ hy' (div_aeval_mem O hd hf z)

/-- **Theorem**, in the form of the paper on P0089. The polynomial `f` has no zero in `K`, and the
image of the rational function `z / (f(y) f(z))` is the valuation ring. -/
theorem range_eq [HenselianLocalRing O] (hd : 2 ≤ f.natDegree) (hf : Good (ResidueField O) f) :
    (∀ y : K, aeval y f ≠ 0) ∧
      Set.range (fun p : K × K => p.2 / (aeval p.1 f * aeval p.2 f)) = O := by
  have h0 (y : K) : aeval y f ≠ 0 := (aeval_ne_zero_and_inv_mem O (by omega) hf y).1
  refine ⟨h0, Set.ext fun x => ?_⟩
  rw [SetLike.mem_coe, mem_iff O hd hf, Set.mem_range, Prod.exists]
  refine exists₂_congr fun y z => ?_
  rw [div_eq_iff (mul_ne_zero (h0 y) (h0 z)), ← mul_assoc]
  exact eq_comm

end P0089
