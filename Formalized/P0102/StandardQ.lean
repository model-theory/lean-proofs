module

public import Formalized.P0102.NumberFieldHeight
public import Formalized.P0102.Standard

/-!
# The field of algebraic numbers with the Weil height is a globally valued field

## Main definitions

* `P0102.weilHeight`: the absolute logarithmic Weil height on the field `ℚ^alg`, as a global height
  with Archimedean error `log 2`.
* `P0102.heightStdQ`: the height of the field `ℚ^alg[a]`, for `a > 0` and `a log 2 ≤ e`, as a global
  height with Archimedean error `e`.
* `P0102.stdQ`: the globally valued field `ℚ^alg[a]` as a structure for the language with the moduli
  `P0102.moduli e`.

## Main results

* `P0102.absLogHeight_eq`: the absolute height of a tuple can be computed in every number field that
  contains the entries.
* `P0102.toStructure_heightStdQ`: the structure `P0102.StdQ a` is given by the field `ℚ^alg` and the
  height `P0102.heightStdQ`.
-/

@[expose] public section

open FirstOrder GaugedLogic Height Module

namespace P0102

instance (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F] : NumberField F where

variable {n m : ℕ}

/-- The absolute height of a tuple can be computed in every number field that contains the
entries. -/
theorem absLogHeight_eq (F : IntermediateField ℚ Qbar) [FiniteDimensional ℚ F] (y : Fin n → F) :
    absLogHeight (fun i => (y i : Qbar)) = logHeight y / finrank ℚ F := by
  have h : tupleField (fun i => (y i : Qbar)) ≤ F := by
    rw [tupleField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (y i).2
  let _ : Algebra (tupleField fun i => (y i : Qbar)) F :=
    (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower ℚ (tupleField fun i => (y i : Qbar)) F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 := logHeight_algebraMap (L := F) (fun i => (⟨y i, IntermediateField.subset_adjoin ℚ _
    ⟨i, rfl⟩⟩ : tupleField fun i => (y i : Qbar)))
  have h2 : (fun i => algebraMap (tupleField fun i => (y i : Qbar)) F
      ⟨y i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩) = y := rfl
  rw [h2] at h1
  have h3 : (finrank (tupleField fun i => (y i : Qbar)) F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [absLogHeight, h1, ← finrank_mul_finrank ℚ (tupleField fun i => (y i : Qbar)) F, Nat.cast_mul,
    mul_comm (finrank ℚ _ : ℝ), mul_div_mul_left _ _ h3]

/-- Finitely many algebraic numbers are contained in a number field. -/
theorem exists_numberField {ι : Type*} [Finite ι] (x : ι → Qbar) :
    ∃ (F : IntermediateField ℚ Qbar) (_ : FiniteDimensional ℚ F) (y : ι → F),
      x = fun i => (y i : Qbar) :=
  ⟨IntermediateField.adjoin ℚ (Set.range x),
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y,
    fun i => ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩, rfl⟩

/-- The number `2` has the absolute logarithmic height `log 2`. -/
theorem absLogHeight_two : absLogHeight ![(1 + 1 : Qbar), 1] = Real.log 2 := by
  have h1 : ![(1 + 1 : Qbar), 1] = fun i => ((algebraMap ℚ (⊥ : IntermediateField ℚ Qbar)
      (![2, 1] i) : (⊥ : IntermediateField ℚ Qbar)) : Qbar) := by
    funext i
    fin_cases i
    · exact one_add_one_eq_two
    · simp
  rw [h1, absLogHeight_eq, logHeight_algebraMap, IntermediateField.finrank_bot, Nat.cast_one,
    one_mul, div_one, ← logHeight₁_eq_logHeight]
  exact_mod_cast Rat.logHeight₁_natCast 2

/-- The absolute logarithmic Weil height, as a global height on the field `ℚ^alg` with Archimedean
error `log 2`. -/
noncomputable def weilHeight : GVFHeight (Real.log 2) Qbar :=
  .ofNonzero absLogHeight
    (fun x _ => div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _))
    (by
      have h1 : ![(1 : Qbar), 1] = fun i => (((1 : Fin 2 → (⊥ : IntermediateField ℚ Qbar)) i :
          (⊥ : IntermediateField ℚ Qbar)) : Qbar) := by
        funext i
        fin_cases i <;> simp
      rw [h1, absLogHeight_eq, logHeight_one, zero_div])
    absLogHeight_two.le
    (fun σ x _ => by
      obtain ⟨F, _, x, rfl⟩ := exists_numberField x
      exact (absLogHeight_eq F (x ∘ σ)).trans ((congrArg (· / _) (logHeight_comp_equiv σ x)).trans
        (absLogHeight_eq F x).symm))
    (fun {n m} x y hx hy => by
      obtain ⟨F, _, z, hz⟩ := exists_numberField (Sum.elim x y)
      obtain rfl : x = fun i => (z (.inl i) : Qbar) := funext fun i => congrFun hz (.inl i)
      obtain rfl : y = fun i => (z (.inr i) : Qbar) := funext fun i => congrFun hz (.inr i)
      have hx' : (fun i => z (.inl i)) ≠ 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
        exact Function.ne_iff.2 ⟨i, by simpa using hi⟩
      have hy' : (fun i => z (.inr i)) ≠ 0 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
        exact Function.ne_iff.2 ⟨i, by simpa using hi⟩
      refine (absLogHeight_eq F (fun k => z (.inl (finProdFinEquiv.symm k).1) *
        z (.inr (finProdFinEquiv.symm k).2))).trans ?_
      rw [absLogHeight_eq, absLogHeight_eq, ← add_div, ← logHeight_fun_mul_eq hx' hy',
        ← logHeight_comp_equiv finProdFinEquiv.symm]
      rfl)
    (fun {n} x y _ => by
      obtain ⟨F, _, z, hz⟩ := exists_numberField (Fin.snoc x y : Fin (n + 1) → Qbar)
      obtain rfl : x = fun i => (z i.castSucc : Qbar) := funext fun i => by
        rw [← congrFun hz, Fin.snoc_castSucc]
      rw [hz, absLogHeight_eq, absLogHeight_eq]
      gcongr
      exact logHeight_comp_le Fin.castSucc z)
    (fun {n} x y _ _ _ => by
      obtain ⟨F, _, z, hz⟩ := exists_numberField (Sum.elim x y)
      obtain rfl : x = fun i => (z (.inl i) : Qbar) := funext fun i => congrFun hz (.inl i)
      obtain rfl : y = fun i => (z (.inr i) : Qbar) := funext fun i => congrFun hz (.inr i)
      have h1 : Fin.append (fun i => (z (.inl i) : Qbar)) (fun i => (z (.inr i) : Qbar)) =
          fun k => (z (finSumFinEquiv.symm k) : Qbar) := by
        funext k
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · rw [Fin.append_left, finSumFinEquiv_symm_apply_castAdd]
        · rw [Fin.append_right, finSumFinEquiv_symm_apply_natAdd]
      have h2 := logHeight_add_le (fun i => z (.inl i)) (fun i => z (.inr i))
      have h3 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
      refine ((absLogHeight_eq F (fun i => z (.inl i) + z (.inr i))).trans_le ?_).trans_eq
        (congrArg (· + _) ((congrArg absLogHeight h1).trans (absLogHeight_eq F _)).symm)
      rw [div_add' _ _ _ h3.ne', div_le_div_iff_of_pos_right h3]
      refine h2.trans (le_of_eq ?_)
      rw [← logHeight_comp_equiv finSumFinEquiv.symm, add_comm, mul_comm,
        show Sum.elim (fun i => z (.inl i)) (fun i => z (.inr i)) = z from Sum.elim_comp_inl_inr z]
      rfl)
    (fun x _ => by
      obtain ⟨F, _, z, hz⟩ := exists_numberField ![x]
      rw [hz, absLogHeight_eq, logHeight_eq_zero_of_subsingleton, zero_div])

theorem weilHeight_toFun {x : Fin n → Qbar} (hx : x ≠ 0) : weilHeight.toFun x = absLogHeight x :=
  ite_eq_right hx

/-- The number `2` has the height `log 2`. -/
theorem weilHeight_ht_two : weilHeight.ht 2 = Real.log 2 := by
  have h : (2 : Qbar) = 1 + 1 := one_add_one_eq_two.symm
  rw [GVFHeight.ht, weilHeight_toFun (Function.ne_iff.2 ⟨1, by simp⟩), h, absLogHeight_two]

variable {a e : ℝ}

/-- The height of the field `ℚ^alg[a]`: the Weil height multiplied by `a > 0`. If `a log 2 ≤ e`,
this is a global height with Archimedean error `e`. -/
noncomputable def heightStdQ (ha : 0 < a) (h : a * Real.log 2 ≤ e) : GVFHeight e Qbar :=
  (weilHeight.smul ha).ofLE h

theorem heightStdQ_ht (ha : 0 < a) (h : a * Real.log 2 ≤ e) (x : Qbar) :
    (heightStdQ ha h).ht x = a * weilHeight.ht x := weilHeight.smul_ht ha x

/-- The globally valued field `ℚ^alg[a]` as a structure for the language with the moduli
`P0102.moduli e`, where `a > 0` and `a log 2 ≤ e`. -/
noncomputable def stdQ (ha : 0 < a) (h : a * Real.log 2 ≤ e) : Str.{0, 0, 0} (moduli e) :=
  (heightStdQ ha h).toStr

/-- The structure `P0102.StdQ a` is given by the field `ℚ^alg` with the Weil height multiplied by
`a`. -/
theorem toStructure_heightStdQ (ha : 0 < a) (h : a * Real.log 2 ≤ e) :
    (heightStdQ ha h).toStructure = (inferInstance : Structure gvf (StdQ a)) := by
  have h1 {n : ℕ} (x : Fin n → Qbar) : (heightStdQ ha h).toFun x =
      open Classical in if x = 0 then -1 else a * absLogHeight x := by
    by_cases hx : x = 0
    · rw [ite_eq_left hx, hx, GVFHeight.toFun_zero]
    · rw [ite_eq_right hx, ← weilHeight_toFun hx]
      exact weilHeight.smul_toFun ha hx
  exact Structure.ext rfl (funext fun _ => funext fun _ => funext h1) (funext fun _ => h1 _)

/-- The values of sentences in `P0102.stdQ` are the values in `P0102.StdQ`. -/
theorem valueIn_stdQ (ha : 0 < a) (h : a * Real.log 2 ≤ e) (φ : Sentence gvf) :
    φ.valueIn (stdQ ha h) = φ.valueIn (StdQ a) :=
  congrArg (fun S : Structure gvf Qbar => @Sentence.valueIn gvf φ Qbar S)
    (toStructure_heightStdQ ha h)

end P0102
