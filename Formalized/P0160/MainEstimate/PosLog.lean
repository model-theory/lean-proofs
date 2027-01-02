module

public import Formalized.P0160.MainEstimate.HeightSet
public import Mathlib.Logic.Function.DependsOn

/-!
# The largest absolute value of `1` and of the elements of a tuple

For a finite tuple `c` of elements of a field and an absolute value `v` let `P0160.posLog c v` be
the logarithm of the largest one of the numbers `1` and `v (c i)`. This is a height function that is
nonnegative, and it is `0` if the elements of the tuple are integral. A function of absolute values
that involves only the elements of a set `E` takes the same value for two embeddings that agree on
`E` (`DependsOn.comp_eq`).
-/

@[expose] public section

open P0102 MeasureTheory

universe w

namespace P0160

section Basic

variable {L : Type*} [Field L] {α β : Type*}

/-- The logarithm of the largest one of the absolute values of `1` and of the elements of a finite
tuple. -/
noncomputable def posLog (c : α → L) (v : L → ℝ) : ℝ :=
  Real.log (⨆ i : Option α, v (i.elim 1 c))

theorem posLog_comp (c : α → L) (τ : L →+* L) (v : L → ℝ) :
    posLog c (fun x => v (τ x)) = posLog (fun i => τ (c i)) v := by
  refine congrArg Real.log (iSup_congr fun i => ?_)
  cases i <;> simp

section Finite

variable [Finite α] (v : AbsoluteValue L ℝ) (c : α → L)

theorem one_le_iSup_option : 1 ≤ ⨆ i : Option α, v (i.elim 1 c) :=
  (map_one v).symm.le.trans (le_iSup_of_finite (fun i : Option α => v (i.elim 1 c)) none)

theorem posLog_nonneg : 0 ≤ posLog c v := Real.log_nonneg (one_le_iSup_option v c)

theorem exp_posLog : Real.exp (posLog c v) = ⨆ i : Option α, v (i.elim 1 c) :=
  Real.exp_log (zero_lt_one.trans_le (one_le_iSup_option v c))

theorem abv_le_exp_posLog (i : α) : v (c i) ≤ Real.exp (posLog c v) := by
  rw [exp_posLog]
  exact le_iSup_of_finite (fun i : Option α => v (i.elim 1 c)) (some i)

variable {c} in
theorem posLog_le {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, v (c i) ≤ Real.exp M) : posLog c v ≤ M := by
  rw [← Real.exp_le_exp, exp_posLog]
  refine ciSup_le fun i => ?_
  cases i with
  | none => exact (map_one v).le.trans (Real.one_le_exp hM)
  | some i => exact h i

variable {c} in
theorem posLog_eq_zero (h : ∀ i, v (c i) ≤ 1) : posLog c v = 0 :=
  le_antisymm (posLog_le v le_rfl fun i => (h i).trans_eq Real.exp_zero.symm) (posLog_nonneg v c)

variable {c} in
theorem abv_le_one_of_posLog (h : posLog c v = 0) (i : α) : v (c i) ≤ 1 := by
  have h1 := abv_le_exp_posLog v c i
  rwa [h, Real.exp_zero] at h1

end Finite

theorem isTupleFn_posLog {T : Subfield L} {α : Type} [Finite α] {c : α → L} (hc : ∀ i, c i ∈ T) :
    IsTupleFn T (posLog c) :=
  IsTupleFn.log_iSup (c := fun i : Option α => i.elim 1 c)
    (Function.ne_iff.2 ⟨none, one_ne_zero⟩) fun i => by
      cases i
      exacts [one_mem T, hc _]

theorem isTupleFn_archLog (T : Subfield L) (N : ℕ) : IsTupleFn T (archLog N) :=
  IsTupleFn.log_iSup (c := (![1, (N : L)] : Fin 2 → L)) (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
    fun i => by fin_cases i; exacts [one_mem T, natCast_mem T N]

/-! ### The elements that occur in a function -/

theorem dependsOn_posLog {E : Subfield L} {c : α → L} (hc : ∀ i, c i ∈ E) :
    DependsOn (posLog c) (E : Set L) := fun _ _ h => by
  refine congrArg Real.log (iSup_congr fun i => ?_)
  cases i
  exacts [h _ (one_mem E), h _ (hc _)]

theorem dependsOn_log_iSup {E : Subfield L} {c : α → L} (hc : ∀ i, c i ∈ E) :
    DependsOn (fun v : L → ℝ => Real.log (⨆ i, v (c i))) (E : Set L) := fun _ _ h =>
  congrArg Real.log (iSup_congr fun i => h _ (hc i))

theorem dependsOn_archLog (E : Subfield L) (N : ℕ) :
    DependsOn (archLog N : (L → ℝ) → ℝ) (E : Set L) :=
  dependsOn_log_iSup fun i => by fin_cases i; exacts [one_mem E, natCast_mem E N]

omit [Field L] in
/-- A function that depends only on the elements of `E` takes the same value for embeddings that
agree on `E`. -/
theorem _root_.DependsOn.comp_eq {f : (L → ℝ) → ℝ} {E : Set L} (hf : DependsOn f E) {τ τ' : L → L}
    (h : ∀ c ∈ E, τ c = τ' c) (v : L → ℝ) : f (fun c => v (τ c)) = f fun c => v (τ' c) :=
  hf fun c hc => congrArg v (h c hc)

theorem archLog_comp (N : ℕ) (τ : L →+* L) (v : L → ℝ) :
    archLog N (fun c => v (τ c)) = archLog N v := by
  refine congrArg Real.log (iSup_congr fun i => ?_)
  fin_cases i <;> simp

end Basic

section Height

variable {e : ℝ} {L : Type w} [Field L] {H : GVFHeight e L} {R : H.Repr}

theorem isHeightFn_posLog {α : Type*} [Finite α] (c : α → L) : IsHeightFn R (posLog c) :=
  IsHeightFn.log_iSup _

theorem archLog_mono {N M : ℕ} (hN : 0 < N) (h : N ≤ M) (w : R.Ω) :
    archLog N (R.abv w) ≤ archLog M (R.abv w) := by
  rw [← Real.exp_le_exp, exp_archLog R w hN, exp_archLog R w (hN.trans_le h)]
  exact archFactor_mono h

theorem log_archFactor (w : R.Ω) {N : ℕ} (hN : 0 < N) :
    Real.log (archFactor (R.abv w) N) = archLog N (R.abv w) := by
  rw [← exp_archLog R w hN, Real.log_exp]

/-- Places at which the number `2` is integral are not Archimedean. -/
theorem isNonarchimedean_of_two_le (w : R.Ω) (h : R.abv w 2 ≤ 1) :
    IsNonarchimedean (R.abv w) := by
  by_contra hw
  obtain ⟨σ, hσ⟩ := R.exists_ringHom w hw
  rw [hσ, map_ofNat] at h
  norm_num at h

theorem archLog_eq_zero (w : R.Ω) (h : IsNonarchimedean (R.abv w)) {N : ℕ} (hN : 0 < N) :
    archLog N (R.abv w) = 0 := by
  rw [← log_archFactor w hN, archFactor_of_isNonarchimedean h, Real.log_one]

end Height

end P0160
