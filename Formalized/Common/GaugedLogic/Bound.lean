module

public import Formalized.Common.GaugedLogic.Formula
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Unbounded continuous logic: the values of formulas are bounded in terms of the gauge

A formula takes bounded values on the tuples of bounded gauge, and the bound depends only on the
formula, on the bound for the gauge and on the moduli of the language, but not on the structure
[BDHS, Definition 11.5]; see `Formalized.Common.GaugedLogic.Basic` for the source. It follows that
the suprema in the values of the quantifiers are finite.

## Main results

* `GaugedLogic.IsGauged.gauge_termValue_le`: a bound for the gauge of the value of a term.
* `GaugedLogic.BoundedFormula.exists_bound`, `GaugedLogic.Formula.exists_bound`: a bound for the
  value of a formula.
* `GaugedLogic.Formula.le_value_sup`, `GaugedLogic.Formula.value_sup_le`,
  `GaugedLogic.Formula.exists_lt_of_lt_value_sup`: the value of a supremum is the least upper bound
  of `0` and of the numbers `f(ht y) · φ(x, y)`.
* `GaugedLogic.cutoff r ε`: the continuous function with the value `1` on `[-r, r]` and the value
  `0` outside of `[-(r + ε), r + ε]`.
-/

@[expose] public section

open FirstOrder
open scoped CompactlySupported

universe u v w w' w''

namespace GaugedLogic

variable {L : Language.{u, v}} {Δ : Moduli L} {M : Type w} [Structure L M] {α : Type w'}
  {β : Type w''}

/-! ### The gauge of a tuple -/

section TupleGauge

variable {ι : Type*} {x : ι → M} {r : ℝ}

theorem gauge_le_tupleGauge [Finite ι] (x : ι → M) (i : ι) : gauge L (x i) ≤ tupleGauge L x :=
  le_ciSup (Set.finite_range fun i => gauge L (x i)).bddAbove i

theorem tupleGauge_le (hr : 0 ≤ r) (h : ∀ i, gauge L (x i) ≤ r) : tupleGauge L x ≤ r :=
  Real.iSup_le h hr

theorem tupleGauge_le_iff [Finite ι] (hr : 0 ≤ r) :
    tupleGauge L x ≤ r ↔ ∀ i, gauge L (x i) ≤ r :=
  ⟨fun h i => (gauge_le_tupleGauge x i).trans h, tupleGauge_le hr⟩

theorem IsGauged.tupleGauge_nonneg (hM : IsGauged Δ M) (x : ι → M) : 0 ≤ tupleGauge L x :=
  Real.iSup_nonneg fun i => hM.gauge_nonneg (x i)

theorem tupleGauge_of_isEmpty [IsEmpty ι] (x : ι → M) : tupleGauge L x = 0 :=
  Real.iSup_of_isEmpty _

theorem tupleGauge_of_unique [Unique ι] (x : ι → M) : tupleGauge L x = gauge L (x default) :=
  ciSup_unique

end TupleGauge

/-! ### Terms -/

/-- A bound for the gauge of the value of a term, in terms of bounds for the gauges of the
arguments. -/
noncomputable def termBound (Δ : Moduli L) (r : α → ℝ) : L.Term α → ℝ
  | .var a => r a
  | .func f t => Δ.func f (1 + ∑ i, |termBound Δ r (t i)|)

theorem IsGauged.gauge_termValue_le (hM : IsGauged Δ M) (t : L.Term α) {v : α → M} {r : α → ℝ}
    (hv : ∀ a, gauge L (v a) ≤ r a) : gauge L (termValue v t) ≤ termBound Δ r t := by
  induction t with
  | var a => exact hv a
  | func f t ih =>
    have h0 : 0 ≤ ∑ i, |termBound Δ r (t i)| := Finset.sum_nonneg fun i _ => abs_nonneg _
    refine hM.gauge_funMap_le f _ (by linarith) _ fun i => ?_
    have h1 : |termBound Δ r (t i)| ≤ ∑ i, |termBound Δ r (t i)| :=
      Finset.single_le_sum (f := fun i => |termBound Δ r (t i)|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
    linarith [ih i, le_abs_self (termBound Δ r (t i))]

theorem IsGauged.abs_relMap_termValue_le (hM : IsGauged Δ M) {k : ℕ} (R : L.Relations k)
    (t : Fin k → L.Term α) {v : α → M} {r : α → ℝ} (hv : ∀ a, gauge L (v a) ≤ r a) :
    |relMap R fun i => termValue v (t i)| ≤ Δ.rel R (1 + ∑ i, |termBound Δ r (t i)|) := by
  have h0 : 0 ≤ ∑ i, |termBound Δ r (t i)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine hM.abs_relMap_le R _ (by linarith) _ fun i => ?_
  have h1 : |termBound Δ r (t i)| ≤ ∑ i, |termBound Δ r (t i)| :=
    Finset.single_le_sum (f := fun i => |termBound Δ r (t i)|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
  linarith [hM.gauge_termValue_le (t i) hv, le_abs_self (termBound Δ r (t i))]

/-! ### Functions with compact support -/

theorem exists_abs_le_of_ne_zero (f : C_c(ℝ, ℝ)) : ∃ R : ℝ, 0 ≤ R ∧ ∀ t, f t ≠ 0 → |t| ≤ R := by
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.exists_norm_le
  exact ⟨max R 0, le_max_right _ _, fun t ht =>
    (hR t (subset_tsupport _ ht)).trans (le_max_left _ _)⟩

theorem exists_abs_apply_le (f : C_c(ℝ, ℝ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |f t| ≤ C := by
  obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  exact ⟨C, (abs_nonneg _).trans (hC 0), hC⟩

/-- The continuous function on `ℝ` with the value `1` on `[-r, r]` and the value `0` outside of
`[-(r + ε), r + ε]` that is linear in between. -/
noncomputable def cutoff (r ε : ℝ) (hε : 0 < ε) : C_c(ℝ, ℝ) where
  toFun t := max 0 (min 1 ((r + ε - |t|) / ε))
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(r + ε)) (b := r + ε)) fun t ht => ?_
    have h : r + ε < |t| := by
      rw [Set.mem_Icc, ← abs_le, not_le] at ht
      exact ht
    exact max_eq_left
      ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))

section Cutoff

variable {r ε t : ℝ} (hε : 0 < ε)

theorem cutoff_apply : cutoff r ε hε t = max 0 (min 1 ((r + ε - |t|) / ε)) := rfl

theorem cutoff_nonneg : 0 ≤ cutoff r ε hε t := le_max_left _ _

theorem cutoff_le_one : cutoff r ε hε t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cutoff_eq_one (h : |t| ≤ r) : cutoff r ε hε t = 1 := by
  have : 1 ≤ (r + ε - |t|) / ε := by
    rw [le_div_iff₀ hε]
    linarith
  rw [cutoff_apply, min_eq_left this]
  exact max_eq_right zero_le_one

theorem cutoff_eq_zero (h : r + ε ≤ |t|) : cutoff r ε hε t = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))

theorem abs_lt_of_cutoff_ne_zero (h : cutoff r ε hε t ≠ 0) : |t| < r + ε :=
  not_le.1 fun h' => h (cutoff_eq_zero hε h')

end Cutoff

/-! ### Formulas -/

/-- The values of a formula on the tuples of bounded gauge are bounded, by a number that does not
depend on the structure. -/
theorem BoundedFormula.exists_bound (Δ : Moduli L) {n : ℕ} (φ : BoundedFormula L α n) (r : α → ℝ)
    (r' : Fin n → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Type w) [Structure L M], IsGauged Δ M → ∀ (v : α → M) (x : Fin n → M),
      (∀ a, gauge L (v a) ≤ r a) → (∀ i, gauge L (x i) ≤ r' i) → |φ.value v x| ≤ C := by
  have elim {n : ℕ} {r' : Fin n → ℝ} {M : Type w} [Structure L M] {v : α → M} {x : Fin n → M}
      (hv : ∀ a, gauge L (v a) ≤ r a) (hx : ∀ i, gauge L (x i) ≤ r' i) (z : α ⊕ Fin n) :
      gauge L (Sum.elim v x z) ≤ Sum.elim r r' z := by
    rcases z with z | z
    · exact hv z
    · exact hx z
  induction φ with
  | eq s t =>
    refine ⟨1, zero_le_one, fun M _ _ v x _ _ => ?_⟩
    rw [value, abs_of_nonneg (eqValue_nonneg _ _)]
    exact eqValue_le_one _ _
  | rel R t =>
    exact ⟨max 0 _, le_max_left _ _, fun M _ hM v x hv hx =>
      (hM.abs_relMap_termValue_le R t (elim hv hx)).trans (le_max_right _ _)⟩
  | ht t =>
    refine ⟨max 0 (termBound Δ (Sum.elim r r') t), le_max_left _ _, fun M _ hM v x hv hx => ?_⟩
    rw [value, abs_of_nonneg (hM.gauge_nonneg _)]
    exact (hM.gauge_termValue_le t (elim hv hx)).trans (le_max_right _ _)
  | conn u φ ih =>
    choose C hC0 hC using fun i => ih i r'
    obtain ⟨B, hB⟩ := (isCompact_univ_pi fun i =>
      isCompact_Icc (a := -C i) (b := C i)).exists_bound_of_continuousOn u.continuous.continuousOn
    refine ⟨max 0 B, le_max_left _ _, fun M _ hM v x hv hx =>
      (hB _ fun i _ => ?_).trans (le_max_right _ _)⟩
    exact abs_le.1 (hC i M hM v x hv hx)
  | @sup n m f φ ih =>
    obtain ⟨R, hR0, hR⟩ := exists_abs_le_of_ne_zero f
    obtain ⟨A, hA0, hA⟩ := exists_abs_apply_le f
    obtain ⟨C, hC0, hC⟩ := ih (Fin.append r' fun _ => R)
    refine ⟨A * C, mul_nonneg hA0 hC0, fun M _ hM v x hv hx => ?_⟩
    rw [value, abs_of_nonneg (le_max_left _ _)]
    refine max_le (mul_nonneg hA0 hC0) (Real.iSup_le (fun y => ?_) (mul_nonneg hA0 hC0))
    by_cases hy : f (tupleGauge L y) = 0
    · rw [hy, zero_mul]
      exact mul_nonneg hA0 hC0
    · refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul (hA _) (hC M hM v _ hv fun i => ?_) (abs_nonneg _) hA0
      induction i using Fin.addCases with
      | left i => simpa only [Fin.append_left] using hx i
      | right i =>
        simpa only [Fin.append_right] using
          (gauge_le_tupleGauge y i).trans ((le_abs_self _).trans (hR _ hy))

theorem bddAbove_range_mul {Y : Type*} {g : Y → ℝ} (f : C_c(ℝ, ℝ)) (φ : Y → ℝ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ y, f (g y) ≠ 0 → |φ y| ≤ C) :
    BddAbove (Set.range fun y => f (g y) * φ y) := by
  obtain ⟨A, hA0, hA⟩ := exists_abs_apply_le f
  refine ⟨A * C, ?_⟩
  rintro _ ⟨y, rfl⟩
  by_cases hy : f (g y) = 0
  · simp only [hy, zero_mul]
    exact mul_nonneg hA0 hC0
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (hA _) (hC y hy) (abs_nonneg _) hA0

theorem BoundedFormula.bddAbove_range_mul_value (hM : IsGauged Δ M) {n m : ℕ} (f : C_c(ℝ, ℝ))
    (φ : BoundedFormula L α (n + m)) (v : α → M) (x : Fin n → M) :
    BddAbove (Set.range fun y : Fin m → M =>
      f (tupleGauge L y) * φ.value v (Fin.append x y)) := by
  obtain ⟨R, hR0, hR⟩ := exists_abs_le_of_ne_zero f
  obtain ⟨C, hC0, hC⟩ := exists_bound.{u, v, w} Δ φ (fun a => gauge L (v a))
    (Fin.append (fun j => gauge L (x j)) fun _ => R)
  refine bddAbove_range_mul f (fun y => φ.value v (Fin.append x y)) hC0 fun y hy =>
    hC M hM v _ (fun _ => le_rfl) fun i => ?_
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left, le_refl]
  | right i =>
    simpa only [Fin.append_right] using
      (gauge_le_tupleGauge y i).trans ((le_abs_self _).trans (hR _ hy))

namespace Formula

/-- The values of a formula on the tuples of bounded gauge are bounded, by a number that does not
depend on the structure. -/
theorem exists_bound (Δ : Moduli L) (φ : Formula L α) (r : α → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Type w) [Structure L M], IsGauged Δ M → ∀ v : α → M,
      (∀ a, gauge L (v a) ≤ r a) → |φ.value v| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := BoundedFormula.exists_bound.{u, v, w} Δ φ r Fin.elim0
  exact ⟨C, hC0, fun M _ hM v hv => hC M hM v _ hv fun i => i.elim0⟩

variable [Finite β] (f : C_c(ℝ, ℝ)) (φ : Formula L (α ⊕ β)) (v : α → M)

theorem bddAbove_range_mul_value (hM : IsGauged Δ M) :
    BddAbove (Set.range fun y : β → M => f (tupleGauge L y) * φ.value (Sum.elim v y)) := by
  obtain ⟨R, hR0, hR⟩ := exists_abs_le_of_ne_zero f
  obtain ⟨C, hC0, hC⟩ :=
    exists_bound.{u, v, w} Δ φ (Sum.elim (fun a => gauge L (v a)) fun _ => R)
  refine bddAbove_range_mul f (fun y => φ.value (Sum.elim v y)) hC0 fun y hy =>
    hC M hM _ fun z => ?_
  rcases z with z | z
  · exact le_rfl
  · exact (gauge_le_tupleGauge y z).trans ((le_abs_self _).trans (hR _ hy))

theorem value_sup_nonneg : 0 ≤ (sup f φ).value v := by
  rw [value_sup]
  exact le_max_left _ _

theorem le_value_sup (hM : IsGauged Δ M) (y : β → M) :
    f (tupleGauge L y) * φ.value (Sum.elim v y) ≤ (sup f φ).value v := by
  rw [value_sup]
  exact (le_ciSup (bddAbove_range_mul_value f φ v hM) y).trans (le_max_right _ _)

variable {f φ v}

theorem value_sup_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : β → M, f (tupleGauge L y) * φ.value (Sum.elim v y) ≤ c) :
    (sup f φ).value v ≤ c := by
  rw [value_sup]
  exact max_le hc (Real.iSup_le h hc)

theorem value_sup_le_iff (hM : IsGauged Δ M) {c : ℝ} (hc : 0 ≤ c) :
    (sup f φ).value v ≤ c ↔ ∀ y : β → M, f (tupleGauge L y) * φ.value (Sum.elim v y) ≤ c :=
  ⟨fun h y => (le_value_sup f φ v hM y).trans h, value_sup_le hc⟩

theorem value_sup_eq_zero_iff (hM : IsGauged Δ M) :
    (sup f φ).value v = 0 ↔ ∀ y : β → M, f (tupleGauge L y) * φ.value (Sum.elim v y) ≤ 0 := by
  rw [← value_sup_le_iff hM le_rfl]
  exact ⟨fun h => h.le, fun h => h.antisymm (value_sup_nonneg f φ v)⟩

theorem exists_lt_of_lt_value_sup {c : ℝ} (hc : 0 ≤ c) (h : c < (sup f φ).value v) :
    ∃ y : β → M, c < f (tupleGauge L y) * φ.value (Sum.elim v y) := by
  by_contra! h'
  exact h.not_ge (value_sup_le hc h')

theorem value_inf_nonpos : (inf f φ).value v ≤ 0 := by
  rw [value_inf]
  exact min_le_left _ _

theorem value_inf_le (hM : IsGauged Δ M) (y : β → M) :
    (inf f φ).value v ≤ f (tupleGauge L y) * φ.value (Sum.elim v y) := by
  have h := le_value_sup f (-φ) v hM y
  rw [value_neg, mul_neg] at h
  rw [inf, value_neg]
  linarith

theorem le_value_inf {c : ℝ} (hc : c ≤ 0)
    (h : ∀ y : β → M, c ≤ f (tupleGauge L y) * φ.value (Sum.elim v y)) :
    c ≤ (inf f φ).value v := by
  have h' : (sup f (-φ)).value v ≤ -c := value_sup_le (neg_nonneg.2 hc) fun y => by
    rw [value_neg, mul_neg]
    exact neg_le_neg (h y)
  rw [inf, value_neg]
  linarith

theorem exists_lt_of_value_inf_lt {c : ℝ} (hc : c ≤ 0) (h : (inf f φ).value v < c) :
    ∃ y : β → M, f (tupleGauge L y) * φ.value (Sum.elim v y) < c := by
  by_contra! h'
  exact h.not_ge (le_value_inf hc h')

end Formula

theorem Formula.valueIn_supAll_eq_zero_iff [Finite β] (hM : IsGauged Δ M) {f : C_c(ℝ, ℝ)}
    {φ : Formula L β} :
    (φ.supAll f).valueIn M = 0 ↔ ∀ x : β → M, f (tupleGauge L x) * φ.value x ≤ 0 := by
  rw [Sentence.valueIn, supAll, value_sup_eq_zero_iff hM]
  simp only [value_relabel, Sum.elim_comp_inr]

end GaugedLogic
