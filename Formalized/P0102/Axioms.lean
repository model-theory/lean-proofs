module

public import Formalized.P0102.Field
public import Formalized.Common.GaugedLogic.Axioms

/-!
# The theory of globally valued fields

This file contains the theory `GVF_e` of globally valued fields with Archimedean error `e` as a set
of conditions `φ = 0` of unbounded continuous logic [BDHS, Definition 11.8]; see
`Formalized.P0102.Language` for the source. The axioms are translated into conditions as in
[BDHS, Example 11.7].

## Main definitions

* `P0102.Axiom`: the list of the axioms, and `P0102.Axiom.theory e a`: the set of conditions that
  expresses the axiom `a`.
* `P0102.GVFAx e`: the theory of globally valued fields with Archimedean error `e`.

## Main results

* `P0102.models_GVFAx_iff`, `P0102.modelClass_GVFAx_iff`: the models of `GVFAx e` are the structures
  that satisfy the axioms in the naive sense, that is, the structures `M` with `IsGVF e M`.
* `P0102.GVFHeight.models_GVFAx`: every field with a height with Archimedean error `e` is a model of
  `GVFAx e`.

## Implementation notes

The axiom "the height of `x` is `-1` if and only if `x = 0`" is not a condition in the sense of
[BDHS, Example 11.7] as it stands, because the set of the real numbers that are different from `-1`
is not closed. We use the two conditions "the height of `0` is `-1`" and "the height of `x` is not
negative if `x ≠ 0`". The second one follows from the other axioms, see
`P0102.GVFHeight.height_nonneg`.
-/

@[expose] public section

open FirstOrder GaugedLogic

universe w

namespace P0102

/-! ### Terms -/

section Terms

variable {α : Type*} {M : Type w} [Structure gvf M] (x : α → M)

instance : Zero (gvf.Term α) := ⟨.func Func.zero ![]⟩
instance : One (gvf.Term α) := ⟨.func Func.one ![]⟩
instance : Add (gvf.Term α) := ⟨fun s t => .func Func.add ![s, t]⟩
instance : Mul (gvf.Term α) := ⟨fun s t => .func Func.mul ![s, t]⟩

/-- A variable as a term. -/
abbrev var (a : α) : gvf.Term α := .var a

@[simp]
theorem termValue_zero : termValue x (0 : gvf.Term α) = 0 :=
  congrArg (funMap (L := gvf) Func.zero) (Subsingleton.elim _ _)

@[simp]
theorem termValue_one : termValue x (1 : gvf.Term α) = 1 :=
  congrArg (funMap (L := gvf) Func.one) (Subsingleton.elim _ _)

@[simp]
theorem termValue_add (s t : gvf.Term α) :
    termValue x (s + t) = termValue x s + termValue x t := by
  refine congrArg (funMap (L := gvf) Func.add) (funext fun i => ?_)
  fin_cases i <;> rfl

@[simp]
theorem termValue_mul (s t : gvf.Term α) :
    termValue x (s * t) = termValue x s * termValue x t := by
  refine congrArg (funMap (L := gvf) Func.mul) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The atomic formula for the height of a tuple of terms. -/
abbrev heightF {n : ℕ} [NeZero n] (t : Fin n → gvf.Term α) : Formula gvf α := .rel (Pred.height n) t

@[simp]
theorem value_heightF {n : ℕ} [NeZero n] (t : Fin n → gvf.Term α) :
    (heightF t).value x = height fun i => termValue x (t i) := Formula.value_rel _ _ _

/-- A formula whose value is `0` if all entries of the tuple `t` are `0`, and at least `1` if one of
the entries is not `0`. -/
noncomputable def neZero {n : ℕ} (t : Fin n → gvf.Term α) : Formula gvf α :=
  .sum fun i => .eq (t i) 0

theorem value_neZero_eq_zero_iff {n : ℕ} (t : Fin n → gvf.Term α) :
    (neZero t).value x = 0 ↔ (fun i => termValue x (t i)) = 0 := by
  rw [neZero, Formula.value_sum, Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
    rw [Formula.value_eq]
    exact eqValue_nonneg _ _]
  simp [funext_iff]

end Terms

/-! ### The axioms -/

/-- The list of the axioms of globally valued fields; compare `P0102.IsGVF`. -/
inductive Axiom : Type
  | add_assoc | add_comm | zero_add | exists_neg
  | mul_assoc | mul_comm | one_mul | exists_inv
  | left_distrib | zero_ne_one
  | height_zero (n : ℕ) [NeZero n]
  | height_nonneg (n : ℕ) [NeZero n]
  | height_one_one
  | height_two_one_le
  | height_comp_perm (n : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n))
  | height_segre (n m : ℕ) [NeZero n] [NeZero m]
  | height_le_snoc (n : ℕ) [NeZero n]
  | height_add_le (n : ℕ) [NeZero n]
  | height_single
  | ht_eq

/-- The set of conditions that expresses an axiom. For instance, the associativity of the addition
is expressed by the conditions `sup_{x, y, z} fₖ(ht (x, y, z)) · |φ(x, y, z)| = 0` for all `k`,
where `φ(x, y, z)` is the formula `x + y + z = x + (y + z)` and where `fₖ` is the cut-off between
`k` and `k + 1`. -/
noncomputable def Axiom.theory (e : ℝ) : Axiom → Theory gvf
  | add_assoc => forallTheory (α := Fin 3)
      (.eq (var 0 + var 1 + var 2) (var 0 + (var 1 + var 2)))
  | add_comm => forallTheory (α := Fin 2) (.eq (var 0 + var 1) (var 1 + var 0))
  | zero_add => forallTheory (α := Fin 1) (.eq (0 + var 0) (var 0))
  | exists_neg => forallExistsTheory (α := Fin 1) (β := Fin 1) id
      (.eq (var (Sum.inl 0) + var (Sum.inr 0)) 0)
  | mul_assoc => forallTheory (α := Fin 3)
      (.eq (var 0 * var 1 * var 2) (var 0 * (var 1 * var 2)))
  | mul_comm => forallTheory (α := Fin 2) (.eq (var 0 * var 1) (var 1 * var 0))
  | one_mul => forallTheory (α := Fin 1) (.eq (1 * var 0) (var 0))
  | exists_inv => forallExistsTheory (α := Fin 1) (β := Fin 1) id
      (min (.eq (var (Sum.inl 0)) 0) (.eq (var (Sum.inl 0) * var (Sum.inr 0)) 1))
  | left_distrib => forallTheory (α := Fin 3)
      (.eq (var 0 * (var 1 + var 2)) (var 0 * var 1 + var 0 * var 2))
  | zero_ne_one => forallTheory (α := Fin 0) (1 - .eq 0 1)
  | height_zero n => forallTheory (α := Fin 0) (heightF (fun _ : Fin n => 0) + 1)
  | height_nonneg n => forallTheory (α := Fin n) (neZero var * max 0 (-heightF var))
  | height_one_one => forallTheory (α := Fin 0) (heightF ![1, 1])
  | height_two_one_le => forallTheory (α := Fin 0) (max 0 (heightF ![1 + 1, 1] - .const e))
  | height_comp_perm n σ => forallTheory (α := Fin n) (heightF (fun i => var (σ i)) - heightF var)
  | height_segre n m => forallTheory (α := Fin n ⊕ Fin m)
      (neZero (var ∘ Sum.inl) * neZero (var ∘ Sum.inr) *
        (heightF (segre (var ∘ Sum.inl) (var ∘ Sum.inr)) -
          (heightF (var ∘ Sum.inl) + heightF (var ∘ Sum.inr))))
  | height_le_snoc n => forallTheory (α := Fin (n + 1))
      (max 0 (heightF (fun i : Fin n => var i.castSucc) - heightF var))
  | height_add_le n => forallTheory (α := Fin n ⊕ Fin n)
      (neZero (var ∘ Sum.inl) * neZero (var ∘ Sum.inr) *
        max 0 (heightF (fun i => var (Sum.inl i) + var (Sum.inr i)) -
          (heightF (Fin.append (var ∘ Sum.inl) (var ∘ Sum.inr)) + .const e)))
  | height_single => forallTheory (α := Fin 1) (neZero var * heightF var)
  | ht_eq => forallTheory (α := Fin 1) (neZero var * (.ht (var 0) - heightF ![var 0, 1]))

/-- The theory `GVF_e` of globally valued fields with Archimedean error `e`
[BDHS, Definition 11.8]. -/
noncomputable def GVFAx (e : ℝ) : Theory gvf := ⋃ a : Axiom, a.theory e

/-- In a model of the theory `GVF_e` the axioms of globally valued fields hold in the naive sense.
-/
theorem isGVF_of_models_GVFAx {e : ℝ} {M : Type w} [Structure gvf M] (hM : IsGauged (moduli e) M)
    (h : Models M (GVFAx e)) : IsGVF e M := by
  rw [GVFAx, models_iUnion] at h
  have h0 {n : ℕ} [NeZero n] {x : Fin n → M} (hx : x ≠ 0) : 0 ≤ height x := by
    have h1 := (models_forallTheory hM _).1 (h (.height_nonneg n)) x
    rw [Formula.value_mul, mul_eq_zero, value_neZero_eq_zero_iff] at h1
    simpa using h1.resolve_left hx
  have h1 (n : ℕ) [NeZero n] : height (0 : Fin n → M) = -1 := by
    have h1 := (models_forallTheory hM _).1 (h (.height_zero n)) ![]
    simp only [Formula.value_add, value_heightF, termValue_zero, Formula.value_one] at h1
    exact eq_neg_of_add_eq_zero_left h1
  exact {
    add_assoc := fun x y z => by
      simpa using (models_forallTheory hM _).1 (h .add_assoc) ![x, y, z]
    add_comm := fun x y => by simpa using (models_forallTheory hM _).1 (h .add_comm) ![x, y]
    zero_add := fun x => by simpa using (models_forallTheory hM _).1 (h .zero_add) ![x]
    exists_neg := fun x => by
      obtain ⟨y, hy⟩ := exists_of_models_forallExistsTheory hM (h .exists_neg)
        (fun x y => by simpa using eqValue_eq_zero_or_one _ _) ![x]
      exact ⟨y 0, by simpa using hy⟩
    mul_assoc := fun x y z => by
      simpa using (models_forallTheory hM _).1 (h .mul_assoc) ![x, y, z]
    mul_comm := fun x y => by simpa using (models_forallTheory hM _).1 (h .mul_comm) ![x, y]
    one_mul := fun x => by simpa using (models_forallTheory hM _).1 (h .one_mul) ![x]
    exists_inv := fun x hx => by
      obtain ⟨y, hy⟩ := exists_of_models_forallExistsTheory hM (h .exists_inv) (fun x y => by
        simp only [Formula.value_min, Formula.value_eq, termValue_var, termValue_mul,
          termValue_zero, termValue_one, Sum.elim_inl, Sum.elim_inr]
        rcases eqValue_eq_zero_or_one (x 0) 0 with h | h <;>
        rcases eqValue_eq_zero_or_one (x 0 * y 0) 1 with h' | h' <;> simp [h, h']) ![x]
      simp only [Formula.value_min, Formula.value_eq, termValue_var, termValue_mul,
        termValue_zero, termValue_one, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        eqValue_of_ne hx] at hy
      exact ⟨y 0, eq_of_eqValue_lt_one
        ((min_lt_iff.1 (hy.trans_lt one_pos)).resolve_left (lt_irrefl _))⟩
    left_distrib := fun x y z => by
      simpa using (models_forallTheory hM _).1 (h .left_distrib) ![x, y, z]
    zero_ne_one := fun h2 => by simpa [h2] using (models_forallTheory hM _).1 (h .zero_ne_one) ![]
    height_eq_neg_one_iff := fun x => by
      refine ⟨fun h2 => ?_, fun h2 => by rw [h2, h1]⟩
      by_contra h3
      linarith [h0 h3]
    height_one_one := by
      have h2 := (models_forallTheory hM _).1 (h .height_one_one) ![]
      rw [value_heightF] at h2
      refine Eq.trans (congrArg height (funext fun i => ?_)) h2
      fin_cases i <;> simp
    height_two_one_le := by
      have h2 := (models_forallTheory hM _).1 (h .height_two_one_le) ![]
      simp only [Formula.value_max, Formula.value_zero, Formula.value_sub, value_heightF,
        Formula.value_const, max_eq_left_iff, tsub_le_iff_right, _root_.zero_add] at h2
      refine le_of_eq_of_le (congrArg height (funext fun i => ?_)) h2
      fin_cases i <;> simp
    height_comp_perm := fun {n} _ σ x => by
      have h2 := (models_forallTheory hM _).1 (h (.height_comp_perm n σ)) x
      exact sub_eq_zero.1 (by simpa [Function.comp_def] using h2)
    height_segre := fun {n m} _ _ x y hx hy => by
      have h2 := (models_forallTheory hM _).1 (h (.height_segre n m)) (Sum.elim x y)
      rw [Formula.value_mul, Formula.value_mul, mul_eq_zero, mul_eq_zero, value_neZero_eq_zero_iff,
        value_neZero_eq_zero_iff] at h2
      have h3 := h2.resolve_left (not_or.2 ⟨hx, hy⟩)
      simp only [Formula.value_sub, Formula.value_add, value_heightF, segre, termValue_mul] at h3
      exact sub_eq_zero.1 h3
    height_le_snoc := fun {n} _ x y => by
      have h2 := (models_forallTheory hM _).1 (h (.height_le_snoc n)) (Fin.snoc x y)
      simpa using h2
    height_add_le := fun {n} _ x y hx hy => by
      have h2 := (models_forallTheory hM _).1 (h (.height_add_le n)) (Sum.elim x y)
      rw [Formula.value_mul, Formula.value_mul, mul_eq_zero, mul_eq_zero, value_neZero_eq_zero_iff,
        value_neZero_eq_zero_iff] at h2
      have h3 := h2.resolve_left (not_or.2 ⟨hx, hy⟩)
      simp only [Formula.value_max, Formula.value_zero, Formula.value_sub, Formula.value_add,
        value_heightF, termValue_add, Formula.value_const, max_eq_left_iff, tsub_le_iff_right,
        _root_.zero_add] at h3
      refine h3.trans (le_of_eq (congrArg (fun z => height z + e) (funext fun i => ?_)))
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]
        rfl
      · simp only [Fin.append_right]
        rfl
    height_single := fun x hx => by
      have h2 := (models_forallTheory hM _).1 (h .height_single) ![x]
      rw [Formula.value_mul, mul_eq_zero, value_neZero_eq_zero_iff] at h2
      exact h2.resolve_left fun h3 => hx (congrFun h3 0)
    ht_eq := fun x hx => by
      have h2 := (models_forallTheory hM _).1 (h .ht_eq) ![x]
      rw [Formula.value_mul, mul_eq_zero, value_neZero_eq_zero_iff] at h2
      have h3 := h2.resolve_left fun h3 => hx (congrFun h3 0)
      rw [Formula.value_sub, Formula.value_ht, value_heightF] at h3
      refine (sub_eq_zero.1 h3).trans (congrArg height (funext fun i => ?_))
      fin_cases i <;> simp }

/-- If the axioms of globally valued fields hold in the naive sense, then the structure is a model
of the theory `GVF_e`. -/
theorem models_GVFAx {e : ℝ} {M : Type w} [Structure gvf M] (hM : IsGauged (moduli e) M)
    (h : IsGVF e M) : Models M (GVFAx e) := by
  rw [GVFAx, models_iUnion]
  let _ := h.field
  have h0 (x : M) : gauge gvf x = h.gvfHeight.ht x := (h.gvfHeight_ht hM x).symm
  have h1 {n : ℕ} [NeZero n] (x : Fin n → M) : height x = h.gvfHeight.height x := by
    rw [GVFHeight.height_fin]
    exact (h.gvfHeight_toFun x).symm
  intro a
  cases a with
  | add_assoc => exact (models_forallTheory hM _).2 fun x => by simpa using h.add_assoc _ _ _
  | add_comm => exact (models_forallTheory hM _).2 fun x => by simpa using h.add_comm _ _
  | zero_add => exact (models_forallTheory hM _).2 fun x => by simp
  | exists_neg =>
    refine models_forallExistsTheory_of_forall hM monotone_id fun x => ⟨![-x 0], ?_, ?_⟩
    · simp
    · rw [tupleGauge_of_unique, tupleGauge_of_unique, h0, h0]
      exact (h.gvfHeight.ht_neg _).le
  | mul_assoc => exact (models_forallTheory hM _).2 fun x => by simpa using h.mul_assoc _ _ _
  | mul_comm => exact (models_forallTheory hM _).2 fun x => by simpa using h.mul_comm _ _
  | one_mul => exact (models_forallTheory hM _).2 fun x => by simp
  | exists_inv =>
    refine models_forallExistsTheory_of_forall hM monotone_id fun x => ⟨![(x 0)⁻¹], ?_, ?_⟩
    · simp only [Formula.value_min, Formula.value_eq, termValue_var, termValue_mul,
        termValue_zero, termValue_one, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
      by_cases hx : x 0 = 0
      · rw [eqValue_eq_zero_iff.2 hx]
        exact min_eq_left (eqValue_nonneg _ _)
      · rw [eqValue_eq_zero_iff.2 (mul_inv_cancel₀ (G₀ := M) hx)]
        exact min_eq_right (eqValue_nonneg _ _)
    · rw [tupleGauge_of_unique, tupleGauge_of_unique, h0, h0]
      exact (h.gvfHeight.ht_inv _).le
  | left_distrib => exact (models_forallTheory hM _).2 fun x => by simpa using h.left_distrib _ _ _
  | zero_ne_one =>
    exact (models_forallTheory hM _).2 fun x => by simp [eqValue_of_ne h.zero_ne_one]
  | height_zero n =>
    refine (models_forallTheory hM _).2 fun x => ?_
    rw [Formula.value_add, value_heightF, Formula.value_one, (h.height_eq_neg_one_iff _).2,
      neg_add_cancel]
    exact funext fun i => termValue_zero x
  | height_nonneg n =>
    refine (models_forallTheory hM _).2 fun x => ?_
    rw [Formula.value_mul, mul_eq_zero, value_neZero_eq_zero_iff, or_iff_not_imp_left]
    intro hx
    rw [Formula.value_max, Formula.value_neg, value_heightF, h1]
    exact max_eq_left (neg_nonpos.2 (h.gvfHeight.height_nonneg hx))
  | height_one_one =>
    refine (models_forallTheory hM _).2 fun x => ?_
    rw [value_heightF, ← h.height_one_one]
    refine congrArg height (funext fun i => ?_)
    fin_cases i <;> simp
  | height_two_one_le =>
    refine (models_forallTheory hM _).2 fun x => ?_
    rw [Formula.value_max, Formula.value_sub, value_heightF, Formula.value_const]
    refine max_eq_left (sub_nonpos.2 (le_of_eq_of_le ?_ h.height_two_one_le))
    refine congrArg height (funext fun i => ?_)
    fin_cases i <;> simp
  | height_comp_perm n σ =>
    refine (models_forallTheory hM _).2 fun x => ?_
    rw [Formula.value_sub, value_heightF, value_heightF]
    exact sub_eq_zero.2 (h.height_comp_perm σ x)
  | height_segre n m =>
    refine (models_forallTheory hM _).2 fun x => ?_
    rw [Formula.value_mul, Formula.value_mul, mul_eq_zero, mul_eq_zero, value_neZero_eq_zero_iff,
      value_neZero_eq_zero_iff, or_iff_not_imp_left, not_or]
    rintro ⟨hx, hy⟩
    simp only [Formula.value_sub, Formula.value_add, value_heightF, segre, termValue_mul]
    exact sub_eq_zero.2 (h.height_segre _ _ hx hy)
  | height_le_snoc n =>
    refine (models_forallTheory hM _).2 fun x => ?_
    rw [Formula.value_max, Formula.value_sub, value_heightF, value_heightF]
    refine max_eq_left (sub_nonpos.2 ((h.height_le_snoc _ (x (Fin.last n))).trans (le_of_eq ?_)))
    exact congrArg height (Fin.snoc_init_self x)
  | height_add_le n =>
    refine (models_forallTheory hM _).2 fun x => ?_
    rw [Formula.value_mul, Formula.value_mul, mul_eq_zero, mul_eq_zero, value_neZero_eq_zero_iff,
      value_neZero_eq_zero_iff, or_iff_not_imp_left, not_or]
    rintro ⟨hx, hy⟩
    simp only [Formula.value_max, Formula.value_zero, Formula.value_sub, Formula.value_add,
      value_heightF, termValue_add, Formula.value_const]
    refine max_eq_left (sub_nonpos.2 ((h.height_add_le _ _ hx hy).trans (le_of_eq ?_)))
    refine congrArg (fun z => height z + e) (funext fun i => ?_)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  | height_single =>
    refine (models_forallTheory hM _).2 fun x => ?_
    rw [Formula.value_mul, mul_eq_zero, value_neZero_eq_zero_iff, or_iff_not_imp_left]
    intro hx
    rw [value_heightF, ← h.height_single (x 0) fun h => hx (funext fun i => ?_)]
    · refine congrArg height (funext fun i => ?_)
      fin_cases i
      rfl
    · fin_cases i
      exact h
  | ht_eq =>
    refine (models_forallTheory hM _).2 fun x => ?_
    rw [Formula.value_mul, mul_eq_zero, value_neZero_eq_zero_iff, or_iff_not_imp_left]
    intro hx
    rw [Formula.value_sub, Formula.value_ht, value_heightF, sub_eq_zero]
    refine (h.ht_eq (x 0) fun h => hx (funext fun i => ?_)).trans
      (congrArg height (funext fun i => ?_))
    · fin_cases i
      exact h
    · fin_cases i <;> simp

/-- The models of the theory `GVF_e` are the structures that satisfy the axioms of globally valued
fields in the naive sense. -/
theorem models_GVFAx_iff {e : ℝ} {M : Type w} [Structure gvf M] (hM : IsGauged (moduli e) M) :
    Models M (GVFAx e) ↔ IsGVF e M :=
  ⟨isGVF_of_models_GVFAx hM, models_GVFAx hM⟩

/-- The class of models of the theory `GVF_e` is the class of the structures that satisfy the axioms
of globally valued fields in the naive sense. -/
theorem modelClass_GVFAx_iff {e : ℝ} (M : Str.{0, 0, w} (moduli e)) :
    Models M (GVFAx e) ↔ IsGVF e M := models_GVFAx_iff M.isGauged

/-- A field with a global height with Archimedean error `e` is a model of the theory `GVF_e`. -/
theorem GVFHeight.models_GVFAx {e : ℝ} {K : Type w} [Field K] (H : GVFHeight e K) :
    Models H.toStr (GVFAx e) := (modelClass_GVFAx_iff H.toStr).2 H.isGVF

end P0102
