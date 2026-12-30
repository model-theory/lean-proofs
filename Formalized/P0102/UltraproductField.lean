module

public import Formalized.P0102.Axioms
public import Formalized.P0102.Polynomial
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Bounded ultraproducts of globally valued fields

The bounded ultraproduct of a family of fields `K i` with global heights is again a field with a
global height. Its elements are the classes of the sequences `(a i)` of bounded height.

## Main definitions

* `P0102.GVFHeight.ultraproduct H D`: the global height on the bounded ultraproduct of the fields
  `K i` with the heights `H i`.

## Main results

* `P0102.isGVF_ultraproduct`: a bounded ultraproduct of globally valued fields is a globally valued
  field.
* `P0102.GVFHeight.tendsto_toFun_mk`, `P0102.GVFHeight.tendsto_ht_mk`: the height of a tuple of
  classes is the limit of the heights.
* `P0102.GVFHeight.exists_mk_eq_aeval`: the value of a polynomial with integer coefficients at a
  tuple of classes is the class of the values; see also `P0102.GVFHeight.aeval_mk_eq_zero_iff` and
  `P0102.GVFHeight.tendsto_toFun_aeval_mk`.
* `P0102.GVFHeight.isAlgClosed_ultraproduct`: a bounded ultraproduct of algebraically closed fields
  is algebraically closed.
-/

@[expose] public section

open FirstOrder GaugedLogic MvPolynomial Filter Topology

universe u w w'

namespace P0102

/-! ### Polynomials with integer coefficients -/

section IntPolynomial

variable {σ : Type u}

/-- The polynomial with integer coefficients that is given by a term. The variable `none` stands for
the number `-1`. -/
noncomputable def intPolyOfTerm : gvf.Term (Option σ) → MvPolynomial σ ℤ
  | .var none => -1
  | .var (some i) => X i
  | .func Func.zero _ => 0
  | .func Func.one _ => 1
  | .func Func.add t => intPolyOfTerm (t 0) + intPolyOfTerm (t 1)
  | .func Func.mul t => intPolyOfTerm (t 0) * intPolyOfTerm (t 1)

theorem intPolyOfTerm_surjective :
    Function.Surjective (intPolyOfTerm : gvf.Term (Option σ) → MvPolynomial σ ℤ) := by
  have add (p q : MvPolynomial σ ℤ) (hp : ∃ t, intPolyOfTerm t = p)
      (hq : ∃ t, intPolyOfTerm t = q) : ∃ t, intPolyOfTerm t = p + q := by
    obtain ⟨s, rfl⟩ := hp
    obtain ⟨t, rfl⟩ := hq
    exact ⟨.func Func.add ![s, t], rfl⟩
  have one : ∃ t : gvf.Term (Option σ), intPolyOfTerm t = 1 := ⟨.func Func.one ![], rfl⟩
  have neg : ∃ t : gvf.Term (Option σ), intPolyOfTerm t = -1 := ⟨.var none, rfl⟩
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    induction a using Int.induction_on with
    | zero => exact ⟨.func Func.zero ![], (map_zero C).symm⟩
    | succ i ih =>
      rw [map_add, map_one]
      exact add _ _ ih one
    | pred i ih =>
      rw [map_sub, map_one, sub_eq_add_neg]
      exact add _ _ ih neg
  | add p q hp hq => exact add p q hp hq
  | mul_X p i hp =>
    obtain ⟨s, rfl⟩ := hp
    exact ⟨.func Func.mul ![s, .var (some i)], rfl⟩

/-- The value of a term, where the variable `none` has the value `-1`, is the value of the
polynomial that is given by the term. -/
theorem termValue_eq_aeval {K : Type w} [Field K] (h : ∀ {n : ℕ}, (Fin n → K) → ℝ) (v : σ → K)
    (t : gvf.Term (Option σ)) :
    @termValue gvf K (fieldStructure K h) _ (fun o => o.elim (-1) v) t =
      aeval v (intPolyOfTerm t) := by
  let _ := fieldStructure K h
  induction t with
  | var z => rcases z with _ | i <;> simp [intPolyOfTerm]
  | @func n F t ih =>
    match n, F with
    | _, .zero => exact (map_zero (aeval v)).symm
    | _, .one => exact (map_one (aeval v)).symm
    | _, .add =>
      rw [intPolyOfTerm, map_add, ← ih, ← ih]
      rfl
    | _, .mul =>
      rw [intPolyOfTerm, map_mul, ← ih, ← ih]
      rfl

end IntPolynomial

/-! ### The field and its height -/

/-- A bounded ultraproduct of globally valued fields is a globally valued field. -/
theorem isGVF_ultraproduct {e : ℝ} {I : Type w'} {S : I → Str.{0, 0, w} (moduli e)}
    (D : Ultrafilter I) (hS : ∀ i, IsGVF e (S i)) : IsGVF e (ultraproduct S D) :=
  (modelClass_GVFAx_iff _).1 (models_ultraproduct fun i => (modelClass_GVFAx_iff _).2 (hS i))

namespace GVFHeight

variable {e : ℝ} {I : Type w'} {K : I → Type w} [∀ i, Field (K i)] (H : ∀ i, GVFHeight e (K i))
  (D : Ultrafilter I)

/-- The field operations on the bounded ultraproduct of a family of fields with global heights. -/
noncomputable instance : Field (Ultraproduct (fun i => (H i).toStr) D) :=
  (isGVF_ultraproduct D fun i => (H i).isGVF).field

/-- The global height on the bounded ultraproduct of a family of fields with global heights. -/
noncomputable def ultraproduct : GVFHeight e (Ultraproduct (fun i => (H i).toStr) D) :=
  (isGVF_ultraproduct D fun i => (H i).isGVF).gvfHeight

/-- The bounded ultraproduct as a structure is given by its field and its height. -/
theorem toStr_ultraproduct :
    (ultraproduct H D).toStr = GaugedLogic.ultraproduct (fun i => (H i).toStr) D :=
  IsGVF.toStr_gvfHeight _ _

theorem toStructure_ultraproduct : (ultraproduct H D).toStructure =
    (inferInstance : Structure gvf (Ultraproduct (fun i => (H i).toStr) D)) :=
  IsGVF.toStructure_gvfHeight _ Ultraproduct.isGauged

variable {H D}

/-- The height of a tuple of classes is the limit of the heights. -/
theorem tendsto_toFun_mk {n : ℕ} (a : Fin n → BddSeq (fun i => (H i).toStr) D) :
    Tendsto (fun i => (H i).toFun fun j => (a j).eval i) D
      (𝓝 ((ultraproduct H D).toFun fun j => Ultraproduct.mk (a j))) := by
  obtain _ | n := n
  · rw [Subsingleton.elim (fun j => Ultraproduct.mk (a j)) 0, toFun_zero]
    refine tendsto_const_nhds.congr fun i => ?_
    rw [← (H i).toFun_zero 0]
    exact congrArg _ (Subsingleton.elim _ _)
  · have h1 := Ultraproduct.tendsto_relMap (L := gvf) (Pred.height (n + 1)) a
    have h2 := (isGVF_ultraproduct D fun i => (H i).isGVF).gvfHeight_toFun
      (fun j => Ultraproduct.mk (a j))
    exact h2 ▸ h1

/-- The height of the class of a sequence is the limit of the heights. -/
theorem tendsto_ht_mk (a : BddSeq (fun i => (H i).toStr) D) :
    Tendsto (fun i => (H i).ht (a.eval i)) D (𝓝 ((ultraproduct H D).ht (Ultraproduct.mk a))) := by
  have h1 := Ultraproduct.tendsto_gauge (L := gvf) a
  have h2 := (isGVF_ultraproduct D fun i => (H i).isGVF).gvfHeight_ht Ultraproduct.isGauged
    (Ultraproduct.mk a)
  exact h2 ▸ h1

theorem mk_eq_zero_iff (a : BddSeq (fun i => (H i).toStr) D) :
    Ultraproduct.mk a = 0 ↔ ∀ᶠ i in D, (a.eval i : K i) = 0 := by
  have h := Ultraproduct.funMap_mk (M := fun i => (H i).toStr) (D := D) Func.zero ![]
  rw [Subsingleton.elim (fun j => Ultraproduct.mk (![] j)) ![] ] at h
  change Ultraproduct.mk a = funMap (L := gvf) Func.zero ![] ↔ _
  rw [h, Ultraproduct.mk_eq_mk]
  rfl

private noncomputable def negOne : BddSeq (fun i => (H i).toStr) D :=
  ⟨fun i => (-1 : K i), 0, .of_forall fun i => by
    change (H i).ht (-1) ≤ 0
    rw [ht_neg, ht_one]⟩

private theorem mk_negOne : Ultraproduct.mk (negOne (H := H) (D := D)) = -1 := by
  let one : BddSeq (fun i => (H i).toStr) D := BddSeq.funMap (L := gvf) Func.one ![]
  have h1 : Ultraproduct.mk one = 1 := by
    have h := Ultraproduct.funMap_mk (M := fun i => (H i).toStr) (D := D) Func.one ![]
    rw [Subsingleton.elim (fun j => Ultraproduct.mk (![] j)) ![] ] at h
    exact h.symm
  refine eq_neg_of_add_eq_zero_right ?_
  rw [← h1]
  have h := Ultraproduct.funMap_mk (M := fun i => (H i).toStr) (D := D) Func.add ![one, negOne]
  rw [show (fun j => Ultraproduct.mk ((![one, negOne] : Fin 2 → _) j)) =
    ![Ultraproduct.mk one, Ultraproduct.mk negOne] from
      funext fun j => by fin_cases j <;> rfl] at h
  refine h.trans ((mk_eq_zero_iff _).2 (.of_forall fun i => ?_))
  exact add_neg_cancel (1 : K i)

/-- The value of a polynomial with integer coefficients at a tuple of classes is the class of the
values. -/
theorem exists_mk_eq_aeval {σ : Type u} (a : σ → BddSeq (fun i => (H i).toStr) D)
    (p : MvPolynomial σ ℤ) : ∃ b : BddSeq (fun i => (H i).toStr) D,
      Ultraproduct.mk b = aeval (fun s => Ultraproduct.mk (a s)) p ∧
        ∀ i, b.eval i = aeval (S₁ := K i) (fun s => (a s).eval i) p := by
  obtain ⟨t, rfl⟩ := intPolyOfTerm_surjective p
  let a' : Option σ → BddSeq (fun i => (H i).toStr) D := fun o => o.elim negOne a
  obtain ⟨b, hb, hb'⟩ := Ultraproduct.exists_mk_eq_termValue a' t
  refine ⟨b, hb.trans ?_, fun i => (hb' i).trans ?_⟩
  · have h1 := termValue_eq_aeval (ultraproduct H D).toFun (fun s => Ultraproduct.mk (a s)) t
    change @termValue gvf _ (ultraproduct H D).toStructure _ _ t = _ at h1
    rw [toStructure_ultraproduct] at h1
    refine Eq.trans (congrArg (termValue · t) (funext fun o => ?_)) h1
    cases o
    exacts [mk_negOne, rfl]
  · have h1 := termValue_eq_aeval (H i).toFun (fun s => (a s).eval i) t
    refine Eq.trans (congrArg (termValue · t) (funext fun o => ?_)) h1
    cases o <;> rfl

/-- A polynomial with integer coefficients vanishes at a tuple of classes if and only if it vanishes
at the tuples of representatives for almost all indices. -/
theorem aeval_mk_eq_zero_iff {σ : Type u} (a : σ → BddSeq (fun i => (H i).toStr) D)
    (p : MvPolynomial σ ℤ) : aeval (fun s => Ultraproduct.mk (a s)) p = 0 ↔
      ∀ᶠ i in D, aeval (S₁ := K i) (fun s => (a s).eval i) p = 0 := by
  obtain ⟨b, hb, hb'⟩ := exists_mk_eq_aeval a p
  rw [← hb, mk_eq_zero_iff]
  simp only [hb']
  rfl

/-- The height of a tuple of values of polynomials with integer coefficients at a tuple of classes
is the limit of the heights. -/
theorem tendsto_toFun_aeval_mk {σ : Type u} (a : σ → BddSeq (fun i => (H i).toStr) D) {n : ℕ}
    (p : Fin n → MvPolynomial σ ℤ) :
    Tendsto (fun i => (H i).toFun fun j => aeval (S₁ := K i) (fun s => (a s).eval i) (p j)) D
      (𝓝 ((ultraproduct H D).toFun fun j => aeval (fun s => Ultraproduct.mk (a s)) (p j))) := by
  choose b hb hb' using fun j => exists_mk_eq_aeval a (p j)
  simp only [← hb, ← hb']
  exact tendsto_toFun_mk b

private theorem exists_root_of_ne_zero {F : Type*} [Field F] [IsAlgClosed F] {n : ℕ} (hn : n ≠ 0)
    (c : Fin n → F) : ∃ z : F, z ^ n + ∑ j, c j * z ^ (j : ℕ) = 0 := by
  have h1 := Polynomial.degree_sum_fin_lt c
  have h2 := (Polynomial.degree_add_eq_left_of_degree_lt
    (h1.trans_eq (Polynomial.degree_X_pow (R := F) n).symm)).trans (Polynomial.degree_X_pow n)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ (h2.trans_ne (Nat.cast_ne_zero.2 hn))
  exact ⟨z, by simpa [Polynomial.IsRoot, Polynomial.eval_finsetSum] using hz⟩

/-- A bounded ultraproduct of algebraically closed fields is algebraically closed. -/
theorem isAlgClosed_ultraproduct [∀ i, IsAlgClosed (K i)] :
    IsAlgClosed (Ultraproduct (fun i => (H i).toStr) D) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hp' => ?_
  obtain ⟨n, hn⟩ : ∃ n, p.natDegree = n := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := hn ▸ hp'.natDegree_pos.ne'
  choose c hc using fun j : Fin n => Ultraproduct.mk_surjective (p.coeff j)
  -- the polynomials with the coefficients `c j` have roots in the factors
  let c' (i : I) (j : Fin n) : K i := (c j).eval i
  choose z hz using fun i => exists_root_of_ne_zero hn0 (c' i)
  -- the heights of these roots are bounded
  obtain ⟨C, hC⟩ := BddSeq.eventually_le c
  let z' : BddSeq (fun i => (H i).toStr) D := ⟨z, n * C + Real.logb 2 n * e, hC.mono fun i hi => by
    refine ((H i).ht_le_of_root _ (hz i)).trans (add_le_add_left ?_ _)
    refine ((H i).height_option_le_sum_ht _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ C fun j _ => hi j).trans (le_of_eq ?_)
    simp⟩
  refine ⟨Ultraproduct.mk z', ?_⟩
  have h2 := (aeval_mk_eq_zero_iff (fun o : Option (Fin n) => o.elim z' c)
    (X none ^ n + ∑ j : Fin n, X (some j) * X none ^ (j : ℕ))).2 (.of_forall fun i => ?_)
  · rw [hp.as_sum, hn, Finset.sum_range]
    simpa [Polynomial.eval_finsetSum, hc] using h2
  · let v : Option (Fin n) → K i := fun s => (s.elim z' c).eval i
    change aeval v (X none ^ n + ∑ j : Fin n, X (some j) * X none ^ (j : ℕ)) = 0
    simp only [map_add, map_pow, map_sum, map_mul, aeval_X]
    exact hz i

end GVFHeight

end P0102
