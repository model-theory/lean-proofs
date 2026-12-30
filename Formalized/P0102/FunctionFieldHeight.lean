module

public import Formalized.P0102.Standard
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc

/-!
# Heights of tuples in function fields

Let `F` be a function field of one variable over a field `k`. The height of a tuple `x ≠ 0` of
elements of `F` is the sum of `deg P · max_i (-ord_P xᵢ)` over all places `P` of `F` over `k`; see
`P0102.placeHeight`. We show that it is a global height without Archimedean error, and that it is
multiplied by the degree `[F' : F]` if `F` is replaced by a finite extension `F'`.

The numbers `max_i (-ord_P xᵢ)` are the coefficients of a divisor, and the height of `x` is the
degree of this divisor. So the results on the degrees of divisors in the library `TauCeti` become
results on heights.

## Main definitions

* `P0102.localHeight P x`: the number `max_i (-ord_P xᵢ)`, where `i` runs through the indices with
  `xᵢ ≠ 0`.
* `P0102.functionFieldHeight`: the height `P0102.placeHeight` as a global height on `F`.

## Main results

* `P0102.finsum_ord_mul_degree`: the product formula.
* `P0102.exists_divisor`, `P0102.placeHeight_eq_degree`: the divisor of a tuple.
* `P0102.placeHeight_algebraMap`: the height in a finite extension.
* `P0102.placeHeight_pair`: the height of a pair `(z, 1)` is the degree of the divisor of the poles
  of `z`.
* `P0102.placeHeight_X`: the height of the variable of the field of rational functions is `1`.
-/

@[expose] public section

open TauCeti Module

universe u v v'

namespace P0102

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F] {n m : ℕ}

/-! ### Places of function fields -/

/-- An element of a function field has only finitely many zeros and poles. -/
theorem finite_setOf_ord_ne_zero (hF : IsFunctionField k F) (x : F) :
    {P : Place k F | P.ord x ≠ 0}.Finite :=
  Place.finite_setOf_ord_ne_zero hF x

/-- The product formula: the sum of the orders of an element `x ≠ 0` at all places, multiplied by
the degrees of the places, is `0`. -/
theorem finsum_ord_mul_degree (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) :
    ∑ᶠ P : Place k F, (P.degree : ℝ) * -(P.ord x : ℝ) = 0 := by
  have h := (Int.castAddHom ℝ).map_finsum_of_injective Int.cast_injective
    fun P : Place k F => P.ord (Units.mk0 x hx : F) * P.degree
  rw [Divisor.finsum_ord_mul_degree hF, map_zero] at h
  rw [← neg_zero, h, ← finsum_neg_distrib]
  refine finsum_congr fun P => ?_
  rw [Int.coe_castAddHom, Int.cast_mul, Int.cast_natCast, Units.val_mk0]
  ring

/-! ### Local heights -/

/-- The contribution of the place `P` to the height of the tuple `x`: the maximum of the numbers
`-ord_P xᵢ` for the indices `i` with `xᵢ ≠ 0`. -/
noncomputable def localHeight (P : Place k F) (x : Fin n → F) : ℝ :=
  ⨆ i : {i // x i ≠ 0}, -(P.ord (x i) : ℝ)

theorem placeHeight_eq (x : Fin n → F) :
    placeHeight k F x = ∑ᶠ P : Place k F, P.degree * localHeight P x := rfl

section

variable (P : Place k F) {x : Fin n → F} {y : Fin m → F}

theorem neg_ord_le_localHeight {i : Fin n} (hi : x i ≠ 0) :
    -(P.ord (x i) : ℝ) ≤ localHeight P x :=
  le_ciSup (f := fun i : {i // x i ≠ 0} => -(P.ord (x i) : ℝ)) (Set.finite_range _).bddAbove ⟨i, hi⟩

theorem localHeight_le (hx : x ≠ 0) {c : ℝ} (h : ∀ i, x i ≠ 0 → -(P.ord (x i) : ℝ) ≤ c) :
    localHeight P x ≤ c := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have : Nonempty {i // x i ≠ 0} := ⟨⟨i, hi⟩⟩
  exact ciSup_le fun i => h i i.2

theorem exists_localHeight_eq (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 ∧ localHeight P x = -(P.ord (x i) : ℝ) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have : Nonempty {i // x i ≠ 0} := ⟨⟨i, hi⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i : {i // x i ≠ 0} => -(P.ord (x i) : ℝ))
  exact ⟨j, j.2, hj.symm⟩

theorem localHeight_segre (hx : x ≠ 0) (hy : y ≠ 0) :
    localHeight P (segre x y) = localHeight P x + localHeight P y := by
  have key (i : Fin n) (j : Fin m) (hi : x i ≠ 0) (hj : y j ≠ 0) :
      -(P.ord (x i * y j) : ℝ) = -(P.ord (x i) : ℝ) + -(P.ord (y j) : ℝ) := by
    rw [P.ord_mul hi hj, Int.cast_add, neg_add]
  obtain ⟨i, hi, hi'⟩ := exists_localHeight_eq P hx
  obtain ⟨j, hj, hj'⟩ := exists_localHeight_eq P hy
  have hij : segre x y (finProdFinEquiv (i, j)) = x i * y j := by simp [segre]
  refine le_antisymm (localHeight_le P (Function.ne_iff.2 ⟨finProdFinEquiv (i, j), ?_⟩)
    fun k hk => ?_) ?_
  · rw [hij]
    exact mul_ne_zero hi hj
  · have h1 := left_ne_zero_of_mul hk
    have h2 := right_ne_zero_of_mul hk
    exact (key _ _ h1 h2).trans_le
      (add_le_add (neg_ord_le_localHeight P h1) (neg_ord_le_localHeight P h2))
  · rw [hi', hj', ← key i j hi hj, ← hij]
    refine neg_ord_le_localHeight P ?_
    rw [hij]
    exact mul_ne_zero hi hj

end

variable {x : Fin n → F} {y : Fin m → F}

theorem finite_support_localHeight (hF : IsFunctionField k F) (hx : x ≠ 0) :
    (Function.support fun P : Place k F => (P.degree : ℝ) * localHeight P x).Finite := by
  refine (Set.finite_iUnion fun i => finite_setOf_ord_ne_zero hF (x i)).subset fun P hP => ?_
  obtain ⟨i, -, hi⟩ := exists_localHeight_eq P hx
  refine Set.mem_iUnion.2 ⟨i, fun h => hP ?_⟩
  simp only [hi, h, Int.cast_zero, neg_zero, mul_zero]

/-! ### The divisor of a tuple -/

/-- The local heights of a tuple `x ≠ 0` are the coefficients of a divisor. -/
theorem exists_divisor (hF : IsFunctionField k F) (hx : x ≠ 0) :
    ∃ D : Divisor k F, ∀ P : Place k F, (D.coeff P : ℝ) = localHeight P x := by
  choose i _ hi using fun P : Place k F => exists_localHeight_eq P hx
  have h : (Function.support fun P : Place k F => -P.ord (x (i P))).Finite :=
    (Set.finite_iUnion fun j => finite_setOf_ord_ne_zero hF (x j)).subset fun P hP =>
      Set.mem_iUnion.2 ⟨i P, fun h => hP (neg_eq_zero.2 h)⟩
  exact ⟨Finsupp.ofSupportFinite _ h, fun P => ((hi P).trans (Int.cast_neg _).symm).symm⟩

/-- The height of a tuple is the degree of the divisor whose coefficients are the local heights. -/
theorem placeHeight_eq_degree {D : Divisor k F}
    (h : ∀ P : Place k F, (D.coeff P : ℝ) = localHeight P x) :
    placeHeight k F x = Divisor.degree D := by
  have h1 := (Int.castAddHom ℝ).map_finsum_of_injective Int.cast_injective
    fun P : Place k F => D.coeff P * P.degree
  rw [← Divisor.degree_eq_finsum] at h1
  rw [placeHeight_eq, ← Int.coe_castAddHom, h1]
  refine finsum_congr fun P => ?_
  rw [Int.coe_castAddHom, Int.cast_mul, Int.cast_natCast, h, mul_comm]

/-- The height of a tuple in a finite extension of function fields. -/
theorem placeHeight_algebraMap (hF : IsFunctionField k F) (F' : Type v') [Field F'] [Algebra F F']
    [Algebra k F'] [IsScalarTower k F F'] [FiniteDimensional F F'] {x : Fin n → F} (hx : x ≠ 0) :
    placeHeight k F' (fun i => algebraMap F F' (x i)) = finrank F F' * placeHeight k F x := by
  obtain ⟨D, hD⟩ := exists_divisor hF hx
  have hx' : (fun i => algebraMap F F' (x i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact Function.ne_iff.2 ⟨i, (map_ne_zero _).2 hi⟩
  have h (P : Place k F') : ((Divisor.conorm k F' D).coeff P : ℝ) =
      localHeight P fun i => algebraMap F F' (x i) := by
    have h1 (a : F) : -(P.ord (algebraMap F F' a) : ℝ) =
        P.ramificationIdx F * -((P.restrict k F).ord a : ℝ) := by
      rw [P.ord_algebraMap_restrict k F, Int.cast_mul, Int.cast_natCast, mul_neg]
    rw [Divisor.coeff_conorm, Int.cast_mul, Int.cast_natCast, hD]
    refine le_antisymm ?_ (localHeight_le P hx' fun i hi => ?_)
    · obtain ⟨i, hi, hi'⟩ := exists_localHeight_eq (P.restrict k F) hx
      rw [hi', ← h1]
      exact neg_ord_le_localHeight P (x := fun i => algebraMap F F' (x i)) ((map_ne_zero _).2 hi)
    · rw [h1]
      exact mul_le_mul_of_nonneg_left (neg_ord_le_localHeight _ ((map_ne_zero _).1 hi))
        (Nat.cast_nonneg _)
  rw [placeHeight_eq_degree h, placeHeight_eq_degree hD,
    Divisor.degree_conorm_of_finrank_eq_one k F' hF (finrank_self k), Int.cast_mul,
    Int.cast_natCast]

/-- The height of a pair `(z, 1)` is the degree of the divisor of the poles of `z`. -/
theorem placeHeight_pair (hF : IsFunctionField k F) (z : Fˣ) :
    placeHeight k F ![(z : F), 1] = Divisor.degree (Divisor.poles hF z) := by
  refine placeHeight_eq_degree fun P => ?_
  have h0 : ![(z : F), 1] ≠ 0 := Function.ne_iff.2 ⟨1, by simp⟩
  rw [Divisor.coeff_poles, Int.cast_max, Int.cast_neg, Int.cast_zero]
  refine le_antisymm (max_le ?_ ?_) (localHeight_le P h0 fun i _ => ?_)
  · exact neg_ord_le_localHeight P (x := ![(z : F), 1]) (i := 0) z.ne_zero
  · have h1 := neg_ord_le_localHeight P (x := ![(z : F), 1]) (i := 1) (by simp)
    simpa using h1
  · fin_cases i
    · exact le_max_left _ _
    · simp

/-- The variable of the field of rational functions has the height `1`. -/
theorem placeHeight_X : placeHeight k (RatFunc k) ![RatFunc.X, 1] = 1 := by
  have h := placeHeight_pair (IsFunctionField.ratFunc k)
    (Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero)
  rw [Divisor.degree_poles_eq_max_natDegree] at h
  simpa using h

/-! ### The height as a global height -/

/-- If the local heights of `x` are at most those of `y`, then the height of `x` is at most the
height of `y`. -/
theorem placeHeight_le (hF : IsFunctionField k F) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ P : Place k F, localHeight P x ≤ localHeight P y) :
    placeHeight k F x ≤ placeHeight k F y :=
  finsum_le_finsum (finite_support_localHeight hF hx) (finite_support_localHeight hF hy)
    fun P => mul_le_mul_of_nonneg_left (h P) (Nat.cast_nonneg _)

theorem placeHeight_comp_le (hF : IsFunctionField k F) (f : Fin m → Fin n) (hx : x ∘ f ≠ 0) :
    placeHeight k F (x ∘ f) ≤ placeHeight k F x := by
  have hx' : x ≠ 0 := by
    rintro rfl
    exact hx rfl
  exact placeHeight_le hF hx hx' fun P => localHeight_le P hx fun i hi =>
    neg_ord_le_localHeight P (x := x) (i := f i) hi

theorem placeHeight_nonneg (hF : IsFunctionField k F) (hx : x ≠ 0) : 0 ≤ placeHeight k F x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  rw [← finsum_ord_mul_degree hF hi]
  refine finsum_le_finsum ((finite_setOf_ord_ne_zero hF (x i)).subset fun P hP h => hP ?_)
    (finite_support_localHeight hF hx) fun P =>
      mul_le_mul_of_nonneg_left (neg_ord_le_localHeight P hi) (Nat.cast_nonneg _)
  simp only [h, Int.cast_zero, neg_zero, mul_zero]

/-- A tuple of elements that are algebraic over `k` has the height `0`. -/
theorem placeHeight_eq_zero_of_isAlgebraic (hx : x ≠ 0) (h : ∀ i, IsAlgebraic k (x i)) :
    placeHeight k F x = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun P => ?_
  obtain ⟨i, -, hi⟩ := exists_localHeight_eq P hx
  refine mul_eq_zero_of_right _ (hi.trans ?_)
  rw [P.ord_eq_zero_of_isAlgebraic (h i), Int.cast_zero, neg_zero]

/-- The height of tuples in a function field, as a global height without Archimedean error. -/
noncomputable def functionFieldHeight (hF : IsFunctionField k F) : GVFHeight 0 F :=
  .ofNonzero (placeHeight k F) (fun x hx => placeHeight_nonneg hF hx)
    (placeHeight_eq_zero_of_isAlgebraic (Function.ne_iff.2 ⟨1, by simp⟩) fun i => by
      fin_cases i <;> exact isAlgebraic_one)
    (placeHeight_eq_zero_of_isAlgebraic (Function.ne_iff.2 ⟨1, by simp⟩) fun i => by
      fin_cases i
      exacts [isAlgebraic_one.add isAlgebraic_one, isAlgebraic_one]).le
    (fun σ x hx => by
      have hx' : x ∘ σ ≠ 0 := fun h => hx (funext fun i => by simpa using congrFun h (σ.symm i))
      refine le_antisymm (placeHeight_comp_le hF σ hx') ?_
      have h : (x ∘ σ) ∘ σ.symm = x := by
        rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      exact (congrArg _ h).symm.trans_le (placeHeight_comp_le hF σ.symm (h.symm ▸ hx)))
    (fun x y hx hy => by
      simp only [placeHeight_eq, localHeight_segre _ hx hy, mul_add]
      exact finsum_add_distrib (finite_support_localHeight hF hx)
        (finite_support_localHeight hF hy))
    (fun {n} x y hx => by
      have h : (Fin.snoc x y : Fin (n + 1) → F) ∘ Fin.castSucc = x := Fin.snoc_comp_castSucc
      exact (congrArg _ h).symm.trans_le (placeHeight_comp_le hF Fin.castSucc (h.symm ▸ hx)))
    (fun {n} x y hx hy h => by
      have h' : Fin.append x y ≠ 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
        exact Function.ne_iff.2 ⟨Fin.castAdd n i, by simpa using hi⟩
      rw [add_zero]
      refine placeHeight_le hF h h' fun P => localHeight_le P h fun i hi => ?_
      have hx1 (h1 : x i ≠ 0) : -(P.ord (x i) : ℝ) ≤ localHeight P (Fin.append x y) := by
        have h2 := neg_ord_le_localHeight P (x := Fin.append x y) (i := Fin.castAdd n i)
        rw [Fin.append_left] at h2
        exact h2 h1
      have hy1 (h1 : y i ≠ 0) : -(P.ord (y i) : ℝ) ≤ localHeight P (Fin.append x y) := by
        have h2 := neg_ord_le_localHeight P (x := Fin.append x y) (i := Fin.natAdd n i)
        rw [Fin.append_right] at h2
        exact h2 h1
      rw [Pi.add_apply] at hi ⊢
      by_cases h1 : x i = 0
      · rw [h1, zero_add] at hi ⊢
        exact hy1 hi
      by_cases h2 : y i = 0
      · rw [h2, add_zero] at hi ⊢
        exact hx1 hi
      rcases min_le_iff.1 (P.min_ord_le_ord_add hi) with h3 | h3
      · exact (neg_le_neg (Int.cast_le.2 h3)).trans (hx1 h1)
      · exact (neg_le_neg (Int.cast_le.2 h3)).trans (hy1 h2))
    (fun x hx => by
      rw [← finsum_ord_mul_degree hF hx]
      refine finsum_congr fun P => ?_
      obtain ⟨i, -, hi⟩ := exists_localHeight_eq P (x := ![x]) (Function.ne_iff.2 ⟨0, by simpa⟩)
      rw [Subsingleton.elim i 0] at hi
      exact congrArg _ hi)

theorem functionFieldHeight_toFun (hF : IsFunctionField k F) (hx : x ≠ 0) :
    (functionFieldHeight hF).toFun x = placeHeight k F x := ite_eq_right hx

end P0102
