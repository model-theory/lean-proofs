module

public import Formalized.P0096.Signs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.Kaehler.Transcendental

/-!
# P0096: partial derivatives on a field of functions

Let `F ≤ E` be subfields of a field `Ω` of characteristic zero, and let `t` be a transcendence basis
of `E` over `F` with `d` elements. Then there are partial derivatives `∂/∂(t i)` on `E`, and for
elements `u 0, …, u (d - 1)` of `E` there is the Jacobian determinant. It is the quotient of the
differential forms `du₀ ∧ … ∧ du_{d-1}` and `dt₀ ∧ … ∧ dt_{d-1}`. Derivations are written as
functions on `Ω` of which only the values on `E` matter.

## Main definitions

* `P0096.IsDer F E δ`: the function `δ` is a derivation on `E` over `F`.
* `P0096.Coord F E t δ`: the tuple `t` is a transcendence basis of `E` over `F`, and the functions
  `δ i` are the partial derivatives with respect to `t`.
* `P0096.jac δ u`: the Jacobian determinant.

## Main statements

* `P0096.IsDer.eq_zero`: a derivation that vanishes on a transcendence basis is zero.
* `P0096.exists_coord`: partial derivatives exist.
* `P0096.Coord.jac_chain`: the chain rule for Jacobian determinants.
-/

@[expose] public section

namespace P0096

open MvPolynomial

variable {Ω : Type} [Field Ω]

/-- The function `δ` is a derivation on the subfield `E`, and it vanishes on `F`. -/
structure IsDer (F E : Subfield Ω) (δ : Ω → Ω) : Prop where
  add : ∀ x ∈ E, ∀ y ∈ E, δ (x + y) = δ x + δ y
  mul : ∀ x ∈ E, ∀ y ∈ E, δ (x * y) = x * δ y + y * δ x
  const : ∀ x ∈ F, δ x = 0

namespace IsDer

variable {F E : Subfield Ω} {δ : Ω → Ω} (h : IsDer F E δ)

include h

theorem mono {F' E' : Subfield Ω} (hF : F' ≤ F) (hE : E' ≤ E) : IsDer F' E' δ :=
  ⟨fun x hx y hy ↦ h.add x (hE hx) y (hE hy), fun x hx y hy ↦ h.mul x (hE hx) y (hE hy),
    fun x hx ↦ h.const x (hF hx)⟩

theorem zero : δ 0 = 0 := h.const 0 F.zero_mem

theorem one : δ 1 = 0 := h.const 1 F.one_mem

theorem neg {x : Ω} (hx : x ∈ E) : δ (-x) = -δ x := by
  have h1 := h.add x hx (-x) (E.neg_mem hx)
  rw [add_neg_cancel, h.zero] at h1
  linear_combination -h1

theorem sub {x y : Ω} (hx : x ∈ E) (hy : y ∈ E) : δ (x - y) = δ x - δ y := by
  rw [sub_eq_add_neg, h.add x hx _ (E.neg_mem hy), h.neg hy, sub_eq_add_neg]

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Ω} (hf : ∀ i ∈ s, f i ∈ E) :
    δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h.add _ (hf i (Finset.mem_insert_self i s)) _
      (E.sum_mem fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

theorem pow {x : Ω} (hx : x ∈ E) (n : ℕ) : δ (x ^ n) = n * x ^ (n - 1) * δ x := by
  induction n with
  | zero => simpa using h.one
  | succ n ih =>
    rw [pow_succ, h.mul _ (E.pow_mem hx n) _ hx, ih]
    rcases n with _ | n
    · simp
    · push_cast
      ring

theorem inv {x : Ω} (hx : x ∈ E) (hx0 : x ≠ 0) : δ x⁻¹ = -(δ x / x ^ 2) := by
  have h1 := h.mul x hx x⁻¹ (E.inv_mem hx)
  rw [mul_inv_cancel₀ hx0, h.one] at h1
  field_simp at h1 ⊢
  linear_combination -h1

theorem div {x y : Ω} (hx : x ∈ E) (hy : y ∈ E) (hy0 : y ≠ 0) :
    δ (x / y) = (y * δ x - x * δ y) / y ^ 2 := by
  rw [div_eq_mul_inv, h.mul x hx _ (E.inv_mem hy), h.inv hy hy0]
  field_simp
  ring

/-- Linear combinations of derivations. -/
theorem smul (a : Ω) : IsDer F E fun x ↦ a * δ x :=
  ⟨fun x hx y hy ↦ by rw [h.add x hx y hy, mul_add],
    fun x hx y hy ↦ by rw [h.mul x hx y hy]; ring,
    fun x hx ↦ by rw [h.const x hx, mul_zero]⟩

theorem sub_der {δ' : Ω → Ω} (h' : IsDer F E δ') : IsDer F E fun x ↦ δ x - δ' x :=
  ⟨fun x hx y hy ↦ by rw [h.add x hx y hy, h'.add x hx y hy]; ring,
    fun x hx y hy ↦ by rw [h.mul x hx y hy, h'.mul x hx y hy]; ring,
    fun x hx ↦ by rw [h.const x hx, h'.const x hx, sub_zero]⟩

/-- The chain rule for a polynomial in one variable with coefficients in `E`. -/
theorem polynomial_eval {x : Ω} (hx : x ∈ E) {p : Polynomial Ω} (hp : ∀ k, p.coeff k ∈ E) :
    δ (p.eval x) = ∑ k ∈ p.support, δ (p.coeff k) * x ^ k + p.derivative.eval x * δ x := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def,
    h.sum _ fun k _ ↦ E.mul_mem (hp k) (E.pow_mem hx k), Polynomial.derivative_eval,
    Polynomial.sum_def, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h.mul _ (hp k) _ (E.pow_mem hx k), h.pow hx]
  ring

/-- The elements on which a derivation vanishes form a subfield. -/
theorem consts_mem {S : Set Ω} (hF : F ≤ E) (hS : S ⊆ E) (hS0 : ∀ x ∈ S, δ x = 0) {x : Ω}
    (hx : x ∈ F ⊔ Subfield.closure S) : x ∈ E ∧ δ x = 0 := by
  have h1 : F ⊔ Subfield.closure S = Subfield.closure ((F : Set Ω) ∪ S) := by
    rw [Subfield.closure_union, Subfield.closure_eq]
  rw [h1] at hx
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨hF hx, h.const x hx⟩
    · exact ⟨hS hx, hS0 x hx⟩
  | one => exact ⟨E.one_mem, h.one⟩
  | add x y _ _ hx hy =>
    exact ⟨E.add_mem hx.1 hy.1, by rw [h.add x hx.1 y hy.1, hx.2, hy.2, add_zero]⟩
  | neg x _ hx => exact ⟨E.neg_mem hx.1, by rw [h.neg hx.1, hx.2, neg_zero]⟩
  | inv x _ hx =>
    refine ⟨E.inv_mem hx.1, ?_⟩
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero, h.zero]
    · rw [h.inv hx.1 hx0, hx.2, zero_div, neg_zero]
  | mul x y _ _ hx hy =>
    exact ⟨E.mul_mem hx.1 hy.1, by rw [h.mul x hx.1 y hy.1, hx.2, hy.2, mul_zero, mul_zero,
      add_zero]⟩

/-- A derivation that maps generators of a field into the field maps the field into itself. -/
theorem maps_sup_closure {S : Set Ω} (hE : F ⊔ Subfield.closure S ≤ E)
    (hS : ∀ x ∈ S, δ x ∈ F ⊔ Subfield.closure S) :
    ∀ x ∈ F ⊔ Subfield.closure S, δ x ∈ F ⊔ Subfield.closure S := by
  let L := F ⊔ Subfield.closure S
  have h1 : L = Subfield.closure ((F : Set Ω) ∪ S) := by
    rw [Subfield.closure_union, Subfield.closure_eq]
  intro x hx
  change x ∈ L at hx
  change δ x ∈ L
  suffices h2 : x ∈ L ∧ δ x ∈ L from h2.2
  rw [h1] at hx
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨(le_sup_left : F ≤ L) hx, by rw [h.const x hx]; exact L.zero_mem⟩
    · exact ⟨(le_sup_right : Subfield.closure S ≤ L) (Subfield.subset_closure hx), hS x hx⟩
  | one => exact ⟨L.one_mem, by rw [h.one]; exact L.zero_mem⟩
  | add x y _ _ hx hy =>
    exact ⟨L.add_mem hx.1 hy.1, by
      rw [h.add x (hE hx.1) y (hE hy.1)]
      exact L.add_mem hx.2 hy.2⟩
  | neg x _ hx =>
    exact ⟨L.neg_mem hx.1, by rw [h.neg (hE hx.1)]; exact L.neg_mem hx.2⟩
  | inv x _ hx =>
    refine ⟨L.inv_mem hx.1, ?_⟩
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero, h.zero]
      exact L.zero_mem
    · rw [h.inv (hE hx.1) hx0]
      exact L.neg_mem (L.div_mem hx.2 (L.pow_mem hx.1 2))
  | mul x y _ _ hx hy =>
    exact ⟨L.mul_mem hx.1 hy.1, by
      rw [h.mul x (hE hx.1) y (hE hy.1)]
      exact L.add_mem (L.mul_mem hx.1 hy.2) (L.mul_mem hy.1 hx.2)⟩

/-- A derivation that vanishes on a subfield vanishes on the elements that are algebraic over this
subfield. -/
theorem eq_zero_of_isAlgebraic [CharZero Ω] {K : Subfield Ω} (hK : K ≤ E)
    (hK0 : ∀ x ∈ K, δ x = 0) {x : Ω} (hx : x ∈ E) (hxK : IsAlgebraic K x) : δ x = 0 := by
  have hint : IsIntegral K x := hxK.isIntegral
  let p : Polynomial Ω := (minpoly K x).map K.subtype
  have hpK : ∀ k, p.coeff k ∈ K := fun k ↦ by
    rw [Polynomial.coeff_map]
    exact ((minpoly K x).coeff k).2
  have h1 : p.eval x = 0 := by
    rw [Polynomial.eval_map]
    exact minpoly.aeval K x
  have h2 : p.derivative.eval x ≠ 0 := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    have h3 := (minpoly.irreducible hint).separable
    exact fun h4 ↦ h3.aeval_derivative_ne_zero (minpoly.aeval K x) h4
  have h3 := h.polynomial_eval hx fun k ↦ hK (hpK k)
  rw [h1, h.zero, Finset.sum_eq_zero fun k _ ↦ by rw [hK0 _ (hpK k), zero_mul], zero_add] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left h2

/-- A derivation that vanishes on a transcendence basis is zero. -/
theorem eq_zero [CharZero Ω] (hF : F ≤ E) {S : Set Ω} (hS : S ⊆ E) (hS0 : ∀ x ∈ S, δ x = 0)
    {x : Ω} (hx : x ∈ E) (hxS : IsAlgebraic ↥(F ⊔ Subfield.closure S) x) : δ x = 0 :=
  h.eq_zero_of_isAlgebraic (fun _ hy ↦ (h.consts_mem hF hS hS0 hy).1)
    (fun _ hy ↦ (h.consts_mem hF hS hS0 hy).2) hx hxS

end IsDer

theorem IsDer.sum_smul {F E : Subfield Ω} {ι : Type*} [Fintype ι] {δ : ι → Ω → Ω}
    (h : ∀ i, IsDer F E (δ i)) (a : ι → Ω) : IsDer F E fun x ↦ ∑ i, δ i x * a i :=
  ⟨fun x hx y hy ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [(h i).add x hx y hy]; ring,
    fun x hx y hy ↦ by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [(h i).mul x hx y hy]; ring,
    fun x hx ↦ Finset.sum_eq_zero fun i _ ↦ by rw [(h i).const x hx, zero_mul]⟩

/-! ### Coordinates -/

/-- The tuple `t` is a transcendence basis of `E` over `F`, and the functions `δ i` are the partial
derivatives on `E` with respect to `t`. -/
structure Coord (F E : Subfield Ω) {d : ℕ} (t : Fin d → Ω) (δ : Fin d → Ω → Ω) : Prop where
  le : F ≤ E
  mem : ∀ i, t i ∈ E
  alg : ∀ x ∈ E, IsAlgebraic ↥(F ⊔ Subfield.closure (Set.range t)) x
  der : ∀ i, IsDer F E (δ i)
  maps : ∀ i, ∀ x ∈ E, δ i x ∈ E
  dual : ∀ i j, δ i (t j) = if i = j then 1 else 0

/-- The Jacobian determinant. -/
def jac {d : ℕ} (δ : Fin d → Ω → Ω) (u : Fin d → Ω) : Ω := (Matrix.of fun i j ↦ δ i (u j)).det

theorem jac_mem {d : ℕ} {δ : Fin d → Ω → Ω} {u : Fin d → Ω} {V : Subring Ω}
    (h : ∀ i j, δ i (u j) ∈ V) : jac δ u ∈ V := by
  rw [jac, Matrix.det_apply]
  exact V.sum_mem fun σ _ ↦ V.zsmul_mem (V.prod_mem fun i _ ↦ h _ _) _

namespace Coord

variable {F E : Subfield Ω} {d : ℕ} {t : Fin d → Ω} {δ : Fin d → Ω → Ω}

theorem range_subset (h : Coord F E t δ) : Set.range t ⊆ E := by
  rintro _ ⟨i, rfl⟩
  exact h.mem i

/-- A derivation is a linear combination of the partial derivatives. -/
theorem chain [CharZero Ω] (h : Coord F E t δ) {D : Ω → Ω} (hD : IsDer F E D) {x : Ω}
    (hx : x ∈ E) : D x = ∑ i, δ i x * D (t i) := by
  have h1 := hD.sub_der (IsDer.sum_smul h.der fun i ↦ D (t i))
  have h2 := h1.eq_zero h.le h.range_subset (by
    rintro _ ⟨j, rfl⟩
    simp [h.dual]) hx (h.alg x hx)
  exact sub_eq_zero.1 h2

theorem jac_self (h : Coord F E t δ) : jac δ t = 1 := by
  have h1 : (Matrix.of fun i j ↦ δ i (t j)) = 1 := by
    ext i j
    rw [Matrix.of_apply, h.dual, Matrix.one_apply]
  rw [jac, h1, Matrix.det_one]

/-- The chain rule for Jacobian determinants. -/
theorem jac_chain [CharZero Ω] (h : Coord F E t δ) {D : Fin d → Ω → Ω}
    (hD : ∀ i, IsDer F E (D i)) {u : Fin d → Ω} (hu : ∀ j, u j ∈ E) :
    jac D u = jac D t * jac δ u := by
  have h1 : (Matrix.of fun i j ↦ D i (u j)) =
      (Matrix.of fun i l ↦ D i (t l)) * Matrix.of fun l j ↦ δ l (u j) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, h.chain (hD i) (hu j)]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  rw [jac, h1, Matrix.det_mul]
  rfl

theorem jac_mem (h : Coord F E t δ) {u : Fin d → Ω} (hu : ∀ j, u j ∈ E) : jac δ u ∈ E :=
  P0096.jac_mem (V := E.toSubring) fun i j ↦ h.maps i _ (hu j)

/-- Two systems of partial derivatives with the same coordinates agree, also for different
fields. -/
theorem eqOn [CharZero Ω] (h : Coord F E t δ) {F' E' : Subfield Ω} {δ' : Fin d → Ω → Ω}
    (h' : Coord F' E' t δ') (hF : F ≤ F') (hE : E ≤ E') (i : Fin d) {x : Ω} (hx : x ∈ E) :
    δ' i x = δ i x := by
  rw [h.chain ((h'.der i).mono hF hE) hx]
  simp [h'.dual]

theorem jac_eq [CharZero Ω] (h : Coord F E t δ) {F' E' : Subfield Ω} {δ' : Fin d → Ω → Ω}
    (h' : Coord F' E' t δ') (hF : F ≤ F') (hE : E ≤ E') {u : Fin d → Ω} (hu : ∀ j, u j ∈ E) :
    jac δ' u = jac δ u := by
  have h1 : (Matrix.of fun i j ↦ δ' i (u j)) = Matrix.of fun i j ↦ δ i (u j) := by
    ext i j
    exact h.eqOn h' hF hE i (hu j)
  rw [jac, h1, jac]

/-- The coordinates are algebraically independent. -/
theorem algebraicIndependent [CharZero Ω] (h : Coord F E t δ) : AlgebraicIndependent F t := by
  refine algebraicIndependent_of_transcendental fun s _ i hi h1 ↦ ?_
  have h2 := (h.der i).eq_zero h.le (S := t '' s) (by
    rintro _ ⟨j, -, rfl⟩
    exact h.mem j) (by
    rintro _ ⟨j, hj, rfl⟩
    rw [h.dual, ite_eq_right]
    rintro rfl
    exact hi hj) (h.mem i) h1
  rw [h.dual] at h2
  simp at h2

end Coord

/-- Partial derivatives exist for every transcendence basis. -/
theorem exists_coord [CharZero Ω] {F E : Subfield Ω} (hF : F ≤ E) {d : ℕ} {t : Fin d → Ω}
    (ht : ∀ i, t i ∈ E) (hind : AlgebraicIndependent F t)
    (halg : ∀ x ∈ E, IsAlgebraic ↥(F ⊔ Subfield.closure (Set.range t)) x) :
    ∃ δ, Coord F E t δ := by
  classical
  have key : ∀ i, ∃ D : Ω → Ω, IsDer F E D ∧ (∀ x ∈ E, D x ∈ E) ∧
      ∀ j, D (t j) = if i = j then 1 else 0 := by
    intro i
    let K := F ⊔ Subfield.closure (t '' {i}ᶜ)
    have hKE : K ≤ E := sup_closure_le.2 ⟨hF, by rintro _ ⟨j, -, rfl⟩; exact ht j⟩
    let _ : Algebra K E := (Subfield.inclusion hKE).toAlgebra
    have h1 : Transcendental K (⟨t i, ht i⟩ : E) := by
      have h2 := transcendental_of_algebraicIndependent hind (s := {i}ᶜ) (j := i) (by simp)
      intro h3
      refine h2 ?_
      obtain ⟨p, hp, hp0⟩ := h3
      refine ⟨p, hp, ?_⟩
      have h5 := Polynomial.hom_eval₂ p (algebraMap K E) E.subtype (⟨t i, ht i⟩ : E)
      have h6 : p.eval₂ (algebraMap K E) (⟨t i, ht i⟩ : E) = 0 := hp0
      rw [h6, map_zero] at h5
      exact h5.symm
    obtain ⟨D, hD⟩ := h1.exists_derivation_apply_eq_one
    refine ⟨fun x ↦ if hx : x ∈ E then (D ⟨x, hx⟩ : Ω) else 0, ?_, fun x hx ↦ ?_, fun j ↦ ?_⟩
    · have hval : ∀ (x : Ω) (hx : x ∈ E), (if hx : x ∈ E then (D ⟨x, hx⟩ : Ω) else 0) =
          D ⟨x, hx⟩ := fun x hx ↦ by simp only [hx, dite_true]
      refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
      · rw [hval x hx, hval y hy, hval _ (E.add_mem hx hy)]
        exact congrArg Subtype.val (D.map_add ⟨x, hx⟩ ⟨y, hy⟩)
      · rw [hval x hx, hval y hy, hval _ (E.mul_mem hx hy)]
        exact congrArg Subtype.val (D.leibniz ⟨x, hx⟩ ⟨y, hy⟩)
      · rw [hval x (hF hx)]
        have h2 : x ∈ K := (le_sup_left : F ≤ K) hx
        exact congrArg Subtype.val (D.map_algebraMap ⟨x, h2⟩)
    · simp only [hx, dite_true]
      exact Subtype.prop _
    · simp only [ht j, dite_true]
      by_cases hij : i = j
      · subst hij
        rw [hD]
        simp
      · have h2 : t j ∈ K := mem_sup_closure ⟨j, fun h ↦ hij h.symm, rfl⟩
        rw [ite_eq_right hij]
        exact congrArg Subtype.val (D.map_algebraMap ⟨t j, h2⟩)
  choose δ h1 h2 h3 using key
  exact ⟨δ, hF, ht, halg, h1, h2, h3⟩

end P0096
