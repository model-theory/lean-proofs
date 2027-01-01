module

public import Formalized.P0048.UnboundedTwist
public import Formalized.P0048.RealInvolution
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.Order.Ring.Ordering.Semireal
import TauCeti.FieldTheory.RealClosure.Basic

/-!
# P0048: the orders extend to the regular extension

Let `K`, `Ω`, `Λ` and `F` be as in `Formalized.P0048.UnboundedTwist`. Suppose that the polynomials
`q i` have no zeros in the real closed fields that are algebraic over `K`, and that one of the
constants, `c l`, is larger than the other ones by positive integers. Then every order of `K`
extends to `F`. This is the theorem `P0048.exists_real_embedding`. It is stated for a real closed
subfield `R` of `Ω` that contains `K`: there is an embedding of `F` in a real closed field that maps
the elements of `K` that are squares in `R` to squares.

**The proof.** Let `κ₁` be the involution of `Ω` with the fixed field `R`. It permutes the roots `α
i j` without fixed points. Let `z j` be the roots of `P - c l`. They are a transcendence basis of
`Λ` over `Ω`.

1. There is a real closed subfield `V` of `Λ` that contains `R` and a transcendence basis of `Λ`
   over `Ω` (`P0048.exists_realClosed_subfield`), because `-1` is not a sum of squares in a purely
   transcendental extension of `R` (`P0048.isSemireal_adjoin`). The involution of `Λ` with the fixed
   field `V` extends `κ₁`.
2. After a change of `V` by an automorphism over `Ω` this involution `κ` permutes the `z j` in the
   same way as `κ₁` permutes the roots `α l j` (`P0048.exists_involution_extend`).
3. Let `v` be an element that is fixed by `κ`. Then `P(v) - c l` is the product of the `v - z j`,
   and this is the square of an element that is fixed by `κ` (`P0048.exists_prod_eq_sq`). So `P(v) -
   c i`, for `i ≠ l`, is the sum of this square and a positive integer, and it is not zero.
   Therefore `κ` has no fixed points in any row.
4. Two involutions without fixed points of a finite set are conjugate (`P0048.exists_perm_conj`).
   Since all permutations of the rows are possible, a conjugate of `κ` over `Ω` permutes all roots
   `x i j` in the same way as `κ₁` permutes the `α i j`. So it fixes the elements of `F`.
-/

@[expose] public section

open Algebra Polynomial

namespace P0048

/-! ### Involutions without fixed points -/

section Involutions

variable {n : ℕ}

/-- An involution without fixed points of a finite set is the exchange of two copies of a set. -/
theorem exists_equiv_of_involutive {ρ : Fin n → Fin n} (h : Function.Involutive ρ)
    (hne : ∀ j, ρ j ≠ j) :
    ∃ (m : ℕ) (e : Fin n ≃ Fin m × Bool), ∀ j, e (ρ j) = ((e j).1, !(e j).2) := by
  let X := {j : Fin n // j < ρ j}
  have hX (j : Fin n) (hj : ¬ j < ρ j) : ρ j < ρ (ρ j) := by
    rw [h j]
    exact lt_of_le_of_ne (not_lt.1 hj) (hne j)
  let e₀ : Fin n ≃ X × Bool :=
    { toFun := fun j => if hj : j < ρ j then (⟨j, hj⟩, false) else (⟨ρ j, hX j hj⟩, true)
      invFun := fun p => cond p.2 (ρ p.1.1) p.1.1
      left_inv := fun j => by
        by_cases hj : j < ρ j
        · simp [hj]
        · simp [hj, h j]
      right_inv := by
        rintro ⟨⟨j, hj⟩, b⟩
        cases b
        · simp [hj]
        · have : ¬ ρ j < ρ (ρ j) := by rw [h j]; exact not_lt.2 hj.le
          simp [h j, not_lt.2 hj.le] }
  have he₀ (j : Fin n) : e₀ (ρ j) = ((e₀ j).1, !(e₀ j).2) := by
    by_cases hj : j < ρ j
    · have : ¬ ρ j < ρ (ρ j) := by rw [h j]; exact not_lt.2 hj.le
      simp [e₀, hj, h j, not_lt.2 hj.le]
    · simp [e₀, hj, hX j hj]
  let f := Fintype.equivFin X
  refine ⟨_, e₀.trans (f.prodCongr (.refl Bool)), fun j => ?_⟩
  simp [he₀]

/-- Two involutions without fixed points of a finite set are conjugate. -/
theorem exists_perm_conj {ρ σ : Fin n → Fin n} (hρ : Function.Involutive ρ) (hρ' : ∀ j, ρ j ≠ j)
    (hσ : Function.Involutive σ) (hσ' : ∀ j, σ j ≠ j) :
    ∃ π : Equiv.Perm (Fin n), ∀ j, π (σ j) = ρ (π j) := by
  obtain ⟨m, e, he⟩ := exists_equiv_of_involutive hρ hρ'
  obtain ⟨m', e', he'⟩ := exists_equiv_of_involutive hσ hσ'
  have hm : m = m' := by
    have h₁ := Fintype.card_congr e
    have h₂ := Fintype.card_congr e'
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at h₁ h₂
    lia
  subst hm
  refine ⟨e'.trans e.symm, fun j => ?_⟩
  refine e.injective ?_
  rw [he]
  simp [he']

end Involutions

/-! ### Real closed fields that contain a transcendence basis -/

section Semireal

/-- A homomorphism maps sums of squares to sums of squares. -/
theorem isSumSq_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {s : A}
    (hs : IsSumSq s) : IsSumSq (f s) := by
  induction hs using IsSumSq.rec' with
  | zero => rw [map_zero]; exact .zero
  | sq_add hx _ ih =>
    obtain ⟨y, rfl⟩ := hx
    rw [map_add, map_mul]
    exact .sq_add _ ih

/-- Let `R` be a field in which `-1` is not a sum of squares. Then this is also true in the field
that is generated over `R` by algebraically independent elements. -/
theorem isSemireal_adjoin {R L σ : Type*} [Field R] [IsSemireal R] [Field L] [Algebra R L]
    {a : σ → L} (ha : AlgebraicIndependent R a) :
    IsSemireal (IntermediateField.adjoin R (Set.range a)) := by
  refine .of_not_isSumSq_neg_one fun hneg => ?_
  -- clear the denominators of a sum of squares
  have key (s : IntermediateField.adjoin R (Set.range a)) (hs : IsSumSq s) :
      ∃ g h : MvPolynomial σ R, g ≠ 0 ∧ IsSumSq h ∧
        (s : L) * (MvPolynomial.aeval a g * MvPolynomial.aeval a g) = MvPolynomial.aeval a h := by
    induction hs using IsSumSq.rec' with
    | zero => exact ⟨1, 0, one_ne_zero, .zero, by simp⟩
    | sq_add hx _ ih =>
      obtain ⟨y, rfl⟩ := hx
      obtain ⟨g, h, hg, hh, hs⟩ := ih
      obtain ⟨r, t, hrt⟩ := (IntermediateField.mem_adjoin_range_iff R a _).1 y.2
      by_cases ht : MvPolynomial.aeval a t = 0
      · refine ⟨g, h, hg, hh, ?_⟩
        have hy : (y : L) = 0 := by rw [hrt, ht, div_zero]
        rw [← hs]
        push_cast
        rw [hy]
        ring
      · refine ⟨t * g, (r * g) * (r * g) + t * t * h, mul_ne_zero ?_ hg,
          .sq_add _ ((IsSumSq.mul_self t).mul hh), ?_⟩
        · rintro rfl
          exact ht (map_zero _)
        · have hy : (y : L) * MvPolynomial.aeval a t = MvPolynomial.aeval a r := by
            rw [hrt, div_mul_cancel₀ _ ht]
          push_cast
          rw [map_mul, map_add, map_mul, map_mul, map_mul, map_mul, ← hs, ← hy]
          ring
  obtain ⟨g, h, hg, hh, hs⟩ := key _ hneg
  have hzero : h + g * g = 0 := by
    refine (injective_iff_map_eq_zero _).1 ha _ ?_
    rw [map_add, map_mul, ← hs]
    push_cast
    ring
  -- evaluate at a point where `g` does not vanish
  have : CharZero R := inferInstance
  have : Infinite R := Infinite.of_injective ((↑) : ℕ → R) Nat.cast_injective
  obtain ⟨v, hv⟩ : ∃ v : σ → R, MvPolynomial.eval v g ≠ 0 := by
    by_contra! hno
    exact hg (MvPolynomial.funext fun v => by rw [hno, map_zero])
  have hev := congrArg (MvPolynomial.eval v) hzero
  rw [map_add, map_mul, map_zero] at hev
  refine IsSemireal.not_isSumSq_neg_one R ?_
  have h₁ : (-1 : R) = MvPolynomial.eval v h *
      ((MvPolynomial.eval v g)⁻¹ * (MvPolynomial.eval v g)⁻¹) := by
    rw [eq_neg_of_add_eq_zero_left hev]
    field_simp
  rw [h₁]
  exact (isSumSq_map (MvPolynomial.eval v) hh).mul (.mul_self _)

end Semireal

section RealClosed

variable {Ω Λ : Type*} [Field Ω] [Field Λ] [Algebra Ω Λ] [IsAlgClosed Λ] {n : ℕ}

/-- Let `R` be a real closed subfield of `Ω` over which `Ω` is algebraic, and let `z` be a
transcendence basis of `Λ` over `Ω`. Then there is a real closed subfield of `Λ` that contains `R`
and `z`, and `Λ` is algebraic over it. -/
theorem exists_realClosed_subfield (R : Subfield Ω) [IsRealClosed R] [Algebra.IsAlgebraic R Ω]
    {z : Fin n → Λ} (hz : IsTranscendenceBasis Ω z) :
    ∃ V : Subfield Λ, IsRealClosed V ∧ Algebra.IsAlgebraic V Λ ∧
      (∀ r ∈ R, algebraMap Ω Λ r ∈ V) ∧ ∀ j, z j ∈ V := by
  have hzR : AlgebraicIndependent R z := hz.1.restrictScalars (algebraMap R Ω).injective
  let E := IntermediateField.adjoin R (Set.range z)
  have : IsSemireal E := isSemireal_adjoin hzR
  obtain ⟨o, ho⟩ := IsSemireal.exists_linearOrder (K := E)
  obtain ⟨F, -, -, hF, -⟩ := TauCeti.RealClosure.exists_intermediateField_isRealClosed
    (K := E) (L := Λ)
  -- `Λ` is algebraic over `E`
  have halg : Algebra.IsAlgebraic E Λ := by
    have hΩ (a : Ω) : algebraMap Ω Λ a ∈ algebraicClosure E Λ := by
      refine mem_algebraicClosure_iff.2 ?_
      have : IsAlgebraic R (algebraMap Ω Λ a) := (Algebra.IsAlgebraic.isAlgebraic a).algebraMap
      exact this.tower_top E
    have hzE (j : Fin n) : z j ∈ algebraicClosure E Λ :=
      (algebraicClosure E Λ).algebraMap_mem ⟨z j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
    have hA (y : adjoin Ω (Set.range z)) : algebraMap _ Λ y ∈ algebraicClosure E Λ := by
      refine adjoin_induction (p := fun y _ => y ∈ algebraicClosure E Λ) ?_ hΩ
        (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) y.2
      rintro _ ⟨j, rfl⟩
      exact hzE j
    have := hz.isAlgebraic
    refine ⟨fun y => ?_⟩
    obtain ⟨p, hp, hpy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := adjoin Ω (Set.range z)) y
    let f : adjoin Ω (Set.range z) →+* algebraicClosure E Λ :=
      (algebraMap _ Λ).codRestrict (algebraicClosure E Λ) hA
    have hf : Function.Injective f := fun y y' h =>
      Subtype.ext (congrArg (fun w : algebraicClosure E Λ => (w : Λ)) h)
    have : IsAlgebraic (algebraicClosure E Λ) y := by
      refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
      rw [aeval_def, eval₂_map]
      exact hpy
    exact this.restrictScalars E
  refine ⟨F.toSubfield, hF, ?_, fun r hr => ?_, fun j => ?_⟩
  · have : Algebra.IsAlgebraic F Λ := .tower_top (K := E) F
    exact this
  · exact F.algebraMap_mem (algebraMap R E ⟨r, hr⟩)
  · exact F.algebraMap_mem ⟨z j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩

/-- In a real closed subfield there is no square root of `-1`. -/
theorem mul_self_ne_neg_one {F : Type*} [Field F] (S : Subfield F) [IsRealClosed S] {y : F}
    (hy : y ∈ S) : y * y ≠ -1 := fun h =>
  IsRealClosed.not_isSquare_neg_one (R := S) ⟨⟨y, hy⟩, Subtype.ext h.symm⟩

/-- An involution of a field whose fixed elements are not square roots of `-1` maps the square roots
of `-1` to their negatives. -/
theorem map_eq_neg_of_mul_self_eq {F : Type*} [Field F] {κ : F ≃+* F}
    (h : ∀ y, κ y = y → y * y ≠ -1) {i : F} (hi : i * i = -1) : κ i = -i := by
  have h₁ : κ i * κ i = i * i := by rw [← map_mul, hi, map_neg, map_one]
  exact (mul_self_eq_mul_self_iff.1 h₁).resolve_left fun h₂ => h i h₂ hi

/-- Let `R` be a real closed subfield of the algebraically closed field `Ω` such that `Ω` is
algebraic over `R`, let `ι` be the involution of `Ω` with fixed field `R`, and let `z` be a
transcendence basis of `Λ` over `Ω`. For every involution `ρ` of the index set there is an
involution `κ` of `Λ` that extends `ι` and maps `z j` to `z (ρ j)`, such that the fixed field of `κ`
is isomorphic to a real closed subfield `V` by an automorphism `θ` of `Λ` over `Ω`. -/
theorem exists_involution_extend [IsAlgClosed Ω] [CharZero Ω] (R : Subfield Ω) [IsRealClosed R]
    [Algebra.IsAlgebraic R Ω] {ι : Ω ≃+* Ω} (hι : ∀ a, ι a = a ↔ a ∈ R) (hι₂ : ∀ a, ι (ι a) = a)
    {z : Fin n → Λ} (hz : IsTranscendenceBasis Ω z) {ρ : Fin n → Fin n}
    (hρ : Function.Involutive ρ) :
    ∃ (V : Subfield Λ) (κ : Λ ≃+* Λ) (θ : Λ ≃ₐ[Ω] Λ), IsRealClosed V ∧
      (∀ r ∈ R, algebraMap Ω Λ r ∈ V) ∧ (∀ y, κ y = y ↔ θ y ∈ V) ∧ (∀ y, κ (κ y) = y) ∧
      (∀ a, κ (algebraMap Ω Λ a) = algebraMap Ω Λ (ι a)) ∧ ∀ j, κ (z j) = z (ρ j) := by
  obtain ⟨V, hV, halg, hRV, hzV⟩ := exists_realClosed_subfield R hz
  obtain ⟨κ₀, hκ₀, hκ₀₂⟩ := exists_involution V
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : Ω)
  let I := algebraMap Ω Λ i
  have hιi : ι i = -i :=
    map_eq_neg_of_mul_self_eq (fun y hy => mul_self_ne_neg_one R ((hι y).1 hy)) hi.symm
  have hI : I * I = -1 := by rw [← map_mul, ← hi, map_neg, map_one]
  have hκI : κ₀ I = -I :=
    map_eq_neg_of_mul_self_eq (κ := κ₀) (fun y hy => mul_self_ne_neg_one V ((hκ₀ y).1 hy)) hI
  have hchar : CharZero Λ := charZero_of_injective_algebraMap (algebraMap Ω Λ).injective
  -- `κ₀` extends `ι`
  have hκΩ (a : Ω) : κ₀ (algebraMap Ω Λ a) = algebraMap Ω Λ (ι a) := by
    have hu : κ₀ (algebraMap Ω Λ (a + ι a)) = algebraMap Ω Λ (a + ι a) :=
      (hκ₀ _).2 (hRV _ ((hι _).1 (by rw [map_add, hι₂, add_comm])))
    have hv : κ₀ (algebraMap Ω Λ ((a - ι a) * i)) = algebraMap Ω Λ ((a - ι a) * i) :=
      (hκ₀ _).2 (hRV _ ((hι _).1 (by rw [map_mul, map_sub, hι₂, hιi]; ring)))
    rw [map_add, map_add] at hu
    rw [map_mul, map_mul, map_sub, map_sub, hκI] at hv
    have hv' : κ₀ (algebraMap Ω Λ a) - κ₀ (algebraMap Ω Λ (ι a)) =
        algebraMap Ω Λ (ι a) - algebraMap Ω Λ a := by
      have hI0 : I ≠ 0 := by
        rintro h
        rw [h, mul_zero] at hI
        exact one_ne_zero (neg_eq_zero.1 hI.symm)
      refine mul_right_cancel₀ hI0 ?_
      linear_combination -hv
    have h2 : (2 : Λ) ≠ 0 := two_ne_zero
    refine mul_left_cancel₀ h2 ?_
    linear_combination hu + hv'
  have hκz (j : Fin n) : κ₀ (z j) = z j := (hκ₀ _).2 (hzV j)
  -- a transcendence basis that `κ₀` permutes in the given way
  let w (j : Fin n) : Λ := z j + z (ρ j) + I * (z j - z (ρ j))
  have hκw (j : Fin n) : κ₀ (w j) = w (ρ j) := by
    simp only [w, map_add, map_mul, map_sub, hκz, hκI, hρ j]
    ring
  have hw : IsTranscendenceBasis Ω w := by
    refine isTranscendenceBasis_of_forall_mem_adjoin hz fun j => ?_
    have h₁ (j : Fin n) : w j ∈ adjoin Ω (Set.range w) := subset_adjoin ⟨j, rfl⟩
    have h₂ : z j = algebraMap Ω Λ (1 / 4) * ((w j + w (ρ j)) - I * (w j - w (ρ j))) := by
      have h₃ : algebraMap Ω Λ (1 / 4) * 4 = 1 := by
        rw [← map_ofNat (algebraMap Ω Λ) 4, ← map_mul,
          one_div_mul_cancel (by norm_num : (4 : Ω) ≠ 0), map_one]
      simp only [w, hρ j]
      linear_combination (-z j) * h₃ + (algebraMap Ω Λ (1 / 4)) * 2 * (z j - z (ρ j)) * hI
    rw [h₂]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (sub_mem (add_mem (h₁ _) (h₁ _))
      (mul_mem (Subalgebra.algebraMap_mem _ _) (sub_mem (h₁ _) (h₁ _))))
  obtain ⟨θ', hθΩ, hθ⟩ := exists_ringEquiv_extend hz hw (.refl Ω)
  let θ : Λ ≃ₐ[Ω] Λ := .ofCommutes θ' hθΩ
  refine ⟨V, θ'.trans (κ₀.trans θ'.symm), θ, hV, hRV, fun y => ?_, fun y => ?_, fun a => ?_,
    fun j => ?_⟩
  · refine Iff.trans ?_ (hκ₀ (θ' y))
    exact θ'.symm_apply_eq
  · simp [hκ₀₂]
  · simp only [RingEquiv.trans_apply, hθΩ, RingEquiv.refl_apply, hκΩ]
    rw [RingEquiv.symm_apply_eq, hθΩ]
    rfl
  · simp only [RingEquiv.trans_apply, hθ, hκw]
    rw [RingEquiv.symm_apply_eq, hθ]

end RealClosed

/-! ### The orders extend -/

section Orders

/-- Let `κ` be an automorphism of `Λ`, and let `ρ` be an involution without fixed points such that
`κ` maps `z j` to `z (ρ j)`. If `κ` fixes `v`, then the product of the `v - z j` is the square of an
element that is fixed by `κ`. -/
theorem exists_prod_eq_sq {Λ : Type*} [Field Λ] [IsAlgClosed Λ] {n : ℕ} {κ : Λ ≃+* Λ}
    (hκ : ∀ y, κ (κ y) = y) {z : Fin n → Λ} {ρ : Fin n → Fin n} (hρ : Function.Involutive ρ)
    (hρ' : ∀ j, ρ j ≠ j) (hz : ∀ j, κ (z j) = z (ρ j)) {v : Λ} (hv : κ v = v) :
    ∃ s, κ s = s ∧ ∏ j, (v - z j) = s * s := by
  obtain ⟨m, e, he⟩ := exists_equiv_of_involutive hρ hρ'
  choose r hr using fun p : Fin m => IsAlgClosed.isSquare (v - z (e.symm (p, false)))
  have hflip (p : Fin m) : ρ (e.symm (p, false)) = e.symm (p, true) := by
    rw [Equiv.eq_symm_apply, he]
    simp
  refine ⟨∏ p, r p * κ (r p), ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_congr rfl fun p _ => by rw [map_mul, hκ, mul_comm]
  · rw [← Equiv.prod_comp e.symm, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have h₁ : v - z (e.symm (p, true)) = κ (r p) * κ (r p) := by
      rw [← map_mul, ← hr, map_sub, hv, hz, hflip]
    rw [Fintype.prod_bool, h₁, hr]
    ring

variable {K Ω Λ : Type*} [Field K] [Field Ω] [Field Λ] [Algebra K Ω] [Algebra Ω Λ] [Algebra K Λ]
  [IsScalarTower K Ω Λ] {n : ℕ} {ι : Type*} [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed Λ] [Finite ι]
  {P : Λ[X]} {c : ι → K} {x : ι → Fin n → Λ} {α : ι → Fin n → Ω} {q : ι → K[X]}

/-- **The orders extend.** Let `R` be a real closed subfield of `Ω` that contains `K`, but none of
the elements `α i j`, such that `Ω` is algebraic over `R`. Suppose that one of the constants, `c l`,
is larger than the others by positive integers. Then the fixed field of `P0048.twistSet` has an
embedding in a real closed field that preserves the order that `R` induces on `K`. -/
theorem exists_real_embedding (hn : (n : Ω) ≠ 0)
    (hx : IsRows P (fun i => algebraMap K Ω (c i)) x)
    (hP : IsTranscendenceBasis Ω fun k : Fin n => P.coeff k) (hc : Function.Injective c)
    (hα : ∀ i, Function.Injective (α i))
    (hq : ∀ i, (q i).map (algebraMap K Ω) = ∏ j, (X - C (α i j)))
    {l : ι} (hl : ∀ i, i ≠ l → ∃ k : ℕ, k ≠ 0 ∧ c l - c i = k)
    (R : Subfield Ω) [IsRealClosed R] [Algebra.IsAlgebraic R Ω]
    (hKR : ∀ a : K, algebraMap K Ω a ∈ R) (hαR : ∀ i j, α i j ∉ R) :
    ∃ (V : Subfield Λ) (_ : IsRealClosed V) (ε : fixedBy (twistSet K P x α) →+* V),
      ∀ a : K, (∃ r ∈ R, r * r = algebraMap K Ω a) → IsSquare (ε (algebraMap K _ a)) := by
  have hc' : Function.Injective fun i => algebraMap K Ω (c i) := (algebraMap K Ω).injective.comp hc
  obtain ⟨κ₁, hκ₁, hκ₁₂⟩ := exists_involution R
  have hκ₁K (a : K) : κ₁ (algebraMap K Ω a) = algebraMap K Ω a := (hκ₁ _).2 (hKR a)
  -- the involution permutes the `α i j` without fixed points
  have hmap (i : ι) : ((q i).map (algebraMap K Ω)).map ((κ₁ : Ω ≃+* Ω) : Ω →+* Ω) =
      (q i).map (algebraMap K Ω) := by
    rw [Polynomial.map_map]
    exact congrArg ((q i).map ·) (RingHom.ext hκ₁K)
  choose ρ hρ using fun i => exists_perm_of_map_eq (hq i) (hα i) (hmap i)
  have hρi (i : ι) : Function.Involutive (ρ i) := fun j => hα i (by rw [← hρ, ← hρ, hκ₁₂])
  have hρn (i : ι) (j : Fin n) : ρ i j ≠ j := fun h => hαR i j ((hκ₁ _).1 (by rw [hρ, h]))
  -- extend it to `Λ`
  have hz (i : ι) := hx.isTranscendenceBasis hP i
  obtain ⟨V, κ, θ, hV, hRV, hκV, hκ₂, hκΩ, hκz⟩ :=
    exists_involution_extend R hκ₁ hκ₁₂ (hz l) (hρi l)
  have hκc (i : ι) : κ (algebraMap Ω Λ (algebraMap K Ω (c i))) =
      algebraMap Ω Λ (algebraMap K Ω (c i)) := by rw [hκΩ, hκ₁K]
  have hκP : P.map (κ : Λ →+* Λ) = P := hx.map_eq κ (hκc l) (ρ l) hκz
  choose σ hσ using fun i => exists_perm_of_map_eq (hx i) (hz i).1.injective
    (map_sub_eq (hκc i) hκP)
  have hσi (i : ι) : Function.Involutive (σ i) := fun j =>
    (hz i).1.injective (by rw [← hσ, ← hσ, hκ₂])
  -- it permutes each row without fixed points
  have hσn (i : ι) (j : Fin n) : σ i j ≠ j := by
    intro hj
    rcases eq_or_ne i l with rfl | hi
    · exact hρn i j ((hz i).1.injective ((hκz j).symm.trans ((hσ i j).trans (by rw [hj]))))
    have hv : κ (x i j) = x i j := by rw [hσ, hj]
    obtain ⟨k, hk, hkc⟩ := hl i hi
    obtain ⟨s, hs, hprod⟩ := exists_prod_eq_sq hκ₂ (hρi l) (hρn l) hκz hv
    have h₁ : (P - C (algebraMap Ω Λ (algebraMap K Ω (c i)))).eval (x i j) = 0 := by
      rw [hx i, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have h₂ : (P - C (algebraMap Ω Λ (algebraMap K Ω (c l)))).eval (x i j) = s * s := by
      rw [hx l, eval_prod, ← hprod]
      simp
    have h₃ : s * s = -(k : Λ) := by
      have h₄ : algebraMap Ω Λ (algebraMap K Ω (c l)) - algebraMap Ω Λ (algebraMap K Ω (c i)) =
          (k : Λ) := by rw [← map_sub, ← map_sub, hkc, map_natCast, map_natCast]
      rw [eval_sub, eval_C] at h₁ h₂
      rw [← h₂, ← h₄]
      linear_combination h₁
    -- but `k` is the square of an element that is fixed by `κ`
    obtain ⟨t, ht⟩ : IsSquare ((k : ℕ) : V) := .of_isSumSq (.natCast k)
    have ht' : (k : Λ) = t * t := by
      have := congrArg (fun y : V => (y : Λ)) ht
      simpa using this
    have hchar : CharZero Λ := charZero_of_injective_algebraMap (algebraMap Ω Λ).injective
    have ht0 : (t : Λ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at ht'
      exact hk (by exact_mod_cast ht')
    have hsV : θ s ∈ V := (hκV s).1 hs
    have h₅ : θ s * θ s = -(t * t) := by rw [← map_mul, h₃, map_neg, map_natCast, ht']
    refine mul_self_ne_neg_one V (V.mul_mem hsV (V.inv_mem t.2)) ?_
    field_simp
    linear_combination h₅
  -- correct it by a permutation of the rows
  choose π hπ using fun i => exists_perm_conj (hρi i) (hρn i) (hσi i) (hσn i)
  obtain ⟨δ, hδ⟩ := hx.exists_permute hn hP hc' π
  let κ' : Λ ≃+* Λ := δ.symm.toRingEquiv.trans (κ.trans δ.toRingEquiv)
  have hκ' (y : Λ) : κ' y = δ (κ (δ.symm y)) := rfl
  have hκ'Ω (a : Ω) : κ' (algebraMap Ω Λ a) = algebraMap Ω Λ (κ₁ a) := by
    rw [hκ', δ.symm.commutes, hκΩ, δ.commutes]
  have hκ'x (i : ι) (j : Fin n) : κ' (x i j) = x i (ρ i j) := by
    obtain ⟨j, rfl⟩ := (π i).surjective j
    rw [hκ', ← hδ, δ.symm_apply_apply, hσ, hδ, hπ]
  have hκ'K (a : K) : κ' (algebraMap K Λ a) = algebraMap K Λ a := by
    rw [IsScalarTower.algebraMap_apply K Ω Λ, hκ'Ω, hκ₁K]
  let κ'' : Λ ≃ₐ[K] Λ := .ofCommutes κ' hκ'K
  have hmem : κ'' ∈ twistSet K P x α := by
    refine ⟨hx.map_eq κ' (l := l) ?_ (ρ l) (hκ'x l), fun i j j' h => ?_⟩
    · rw [hκ'Ω, hκ₁K]
    · have h₁ : algebraMap Ω Λ (α i (ρ i j)) = algebraMap Ω Λ (α i j') := by
        rw [← h, ← hρ]
        exact (hκ'Ω _).symm
      exact (hκ'x i j).trans (congrArg (x i) (hα i ((algebraMap Ω Λ).injective h₁)))
  -- so it fixes the elements of the field
  have hfix (y : fixedBy (twistSet K P x α)) : θ (δ.symm y) ∈ V := by
    refine (hκV _).1 (δ.injective ?_)
    rw [δ.apply_symm_apply]
    exact y.2 κ'' hmem
  let ε : fixedBy (twistSet K P x α) →+* V :=
    (((θ : Λ →+* Λ).comp (δ.symm : Λ →+* Λ)).comp (algebraMap _ Λ)).codRestrict V hfix
  refine ⟨V, hV, ε, ?_⟩
  rintro a ⟨r, hr, ha⟩
  refine ⟨⟨algebraMap Ω Λ r, hRV r hr⟩, Subtype.ext ?_⟩
  change θ (δ.symm (algebraMap K Λ a)) = algebraMap Ω Λ r * algebraMap Ω Λ r
  rw [IsScalarTower.algebraMap_apply K Ω Λ, δ.symm.commutes, θ.commutes, ← ha, map_mul]

end Orders

end P0048
