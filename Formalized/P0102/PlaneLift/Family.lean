module

public import Formalized.P0102.SetHeight
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Heights from families of absolute values

Let `F` be a field and let `N ω : F → ℝ`, for `ω` in a measure space, be functions that behave like
absolute values: they are multiplicative, positive outside `0`, and `N ω (a + b)` is at most
`C * max (N ω a) (N ω b)`. For a finite subset `S` of `F` we integrate the logarithm of the largest
value of `N ω` on `S`. This file proves the properties of this integral that make a sum of such
integrals a subadditive height (`P0102.IsSubadditiveHeight`): it is monotone, additive on products
of sets, and it grows by at most `log C` times the measure of the space under `S ↦ S + S`.

Sets without an element different from `0` are exceptional, because the logarithm of `0` is `0`
by convention. The last theorem, `isSubadditiveHeight_of_parts`, takes care of them.
-/

@[expose] public section

open MeasureTheory
open scoped Pointwise

namespace P0102.PlaneLift

variable {F : Type*} [Field F] [DecidableEq F] {Ω : Type*} [MeasurableSpace Ω]

/-- The logarithm of the largest value of `N` on the finite set `S`. -/
noncomputable def logSup (N : F → ℝ) (S : Finset F) : ℝ := Real.log (⨆ s : S, N s)

/-- The function `N` is multiplicative, positive outside `0`, and satisfies
`N (a + b) ≤ C * max (N a) (N b)`. For `C = 1` these are the non-Archimedean absolute values, and
every absolute value has this property with `C = 2`. -/
structure IsAbsLike (C : ℝ) (N : F → ℝ) : Prop where
  map_zero : N 0 = 0
  pos : ∀ a, a ≠ 0 → 0 < N a
  map_mul : ∀ a b, N (a * b) = N a * N b
  add_le : ∀ a b, N (a + b) ≤ C * max (N a) (N b)

omit [DecidableEq F] in
theorem IsAbsLike.map_one {C : ℝ} {N : F → ℝ} (h : IsAbsLike C N) : N 1 = 1 := by
  have h1 := h.map_mul 1 1
  rw [mul_one] at h1
  have h2 := h.pos 1 one_ne_zero
  nlinarith

omit [DecidableEq F] in
theorem IsAbsLike.map_inv {C : ℝ} {N : F → ℝ} (h : IsAbsLike C N) {a : F} (ha : a ≠ 0) :
    N a⁻¹ = (N a)⁻¹ := by
  have h1 := h.map_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, h.map_one] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

omit [DecidableEq F] in
/-- Every absolute value has the property `IsAbsLike 2`. -/
theorem isAbsLike_two (v : AbsoluteValue F ℝ) : IsAbsLike 2 v :=
  ⟨map_zero v, fun _ ha => v.pos ha, map_mul v, fun a b => by
    have := v.add_le a b
    linarith [le_max_left (v a) (v b), le_max_right (v a) (v b)]⟩

omit [DecidableEq F] in
/-- A non-Archimedean absolute value has the property `IsAbsLike 1`. -/
theorem isAbsLike_one {v : AbsoluteValue F ℝ} (hv : IsNonarchimedean v) : IsAbsLike 1 v :=
  ⟨map_zero v, fun _ ha => v.pos ha, map_mul v, fun a b => by
    rw [one_mul]
    exact hv a b⟩

section Pointwise

variable {C : ℝ} {N : F → ℝ} {S T : Finset F}

omit [DecidableEq F] in
theorem IsAbsLike.nonneg (h : IsAbsLike C N) (a : F) : 0 ≤ N a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [h.map_zero]
  · exact (h.pos a ha).le

omit [Field F] [DecidableEq F] in
theorem bddAbove_range (N : F → ℝ) (S : Finset F) : BddAbove (Set.range fun s : S => N s) :=
  (Set.finite_range _).bddAbove

omit [Field F] [DecidableEq F] in
theorem le_iSup_finset (N : F → ℝ) {a : F} (ha : a ∈ S) : N a ≤ ⨆ s : S, N s :=
  le_ciSup (bddAbove_range N S) ⟨a, ha⟩

omit [Field F] [DecidableEq F] in
theorem iSup_finset_le (N : F → ℝ) {B : ℝ} (hB : ∀ s ∈ S, N s ≤ B) (hB0 : 0 ≤ B) :
    ⨆ s : S, N s ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hB0
  · have : Nonempty S := hS.to_subtype
    exact ciSup_le fun s => hB s s.2

omit [DecidableEq F] in
theorem iSup_finset_nonneg (h : IsAbsLike C N) (S : Finset F) : 0 ≤ ⨆ s : S, N s :=
  Real.iSup_nonneg fun s => h.nonneg s

omit [DecidableEq F] in
theorem iSup_finset_pos (h : IsAbsLike C N) (hS : ∃ a ∈ S, a ≠ 0) : 0 < ⨆ s : S, N s := by
  obtain ⟨a, ha, ha0⟩ := hS
  exact (h.pos a ha0).trans_le (le_iSup_finset N ha)

omit [Field F] [DecidableEq F] in
theorem logSup_singleton (N : F → ℝ) (a : F) : logSup N {a} = Real.log (N a) := by
  have : Nonempty ({a} : Finset F) := ⟨⟨a, Finset.mem_singleton_self a⟩⟩
  have h : ⨆ s : ({a} : Finset F), N s = N a :=
    le_antisymm (ciSup_le fun s => by rw [Finset.mem_singleton.1 s.2])
      (le_iSup_finset N (Finset.mem_singleton_self a))
  rw [logSup, h]

omit [DecidableEq F] in
theorem logSup_mono (h : IsAbsLike C N) (hS : ∃ a ∈ S, a ≠ 0) (hST : S ⊆ T) :
    logSup N S ≤ logSup N T :=
  Real.log_le_log (iSup_finset_pos h hS)
    (iSup_finset_le N (fun _ hs => le_iSup_finset N (hST hs)) (iSup_finset_nonneg h T))

theorem logSup_mul (h : IsAbsLike C N) (hS : ∃ a ∈ S, a ≠ 0) (hT : ∃ a ∈ T, a ≠ 0) :
    logSup N (S * T) = logSup N S + logSup N T := by
  have pS := iSup_finset_pos h hS
  have pT := iSup_finset_pos h hT
  have : Nonempty S := let ⟨a, ha, _⟩ := hS; ⟨⟨a, ha⟩⟩
  have : Nonempty T := let ⟨a, ha, _⟩ := hT; ⟨⟨a, ha⟩⟩
  have e : ⨆ x : (S * T : Finset F), N x = (⨆ s : S, N s) * ⨆ t : T, N t := by
    refine le_antisymm (iSup_finset_le N (fun x hx => ?_) (mul_pos pS pT).le) ?_
    · obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_mul.1 hx
      rw [h.map_mul]
      exact mul_le_mul (le_iSup_finset N hs) (le_iSup_finset N ht) (h.nonneg t) pS.le
    · obtain ⟨s, hs⟩ := exists_eq_ciSup_of_finite (f := fun s : S => N s)
      obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite (f := fun t : T => N t)
      rw [← hs, ← ht, ← h.map_mul]
      exact le_iSup_finset N (Finset.mul_mem_mul s.2 t.2)
  rw [logSup, e, Real.log_mul pS.ne' pT.ne']
  rfl

theorem logSup_add_self_le (h : IsAbsLike C N) (hS : ∃ a ∈ S + S, a ≠ 0) :
    logSup N (S + S) ≤ logSup N S + Real.log C := by
  obtain ⟨a, ha, ha0⟩ := hS
  obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.1 ha
  have hS' : ∃ a ∈ S, a ≠ 0 := by
    by_contra h0
    push Not at h0
    exact ha0 (by rw [h0 s hs, h0 t ht, add_zero])
  have pS := iSup_finset_pos h hS'
  have hC : 0 < C := by
    have h1 := (h.pos _ ha0).trans_le (h.add_le s t)
    have h2 : 0 ≤ max (N s) (N t) := le_max_of_le_left (h.nonneg s)
    by_contra h3
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h3)) h2]
  have e : ⨆ x : (S + S : Finset F), N x ≤ C * ⨆ s : S, N s := by
    refine iSup_finset_le N (fun x hx => ?_) (mul_pos hC pS).le
    obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.1 hx
    exact (h.add_le s t).trans (mul_le_mul_of_nonneg_left
      (max_le (le_iSup_finset N hs) (le_iSup_finset N ht)) hC.le)
  have h4 := Real.log_le_log (iSup_finset_pos h ⟨_, ha, ha0⟩) e
  rw [Real.log_mul hC.ne' pS.ne'] at h4
  unfold logSup
  linarith

omit [DecidableEq F] in
theorem logSup_le (h : IsAbsLike C N) (hS : ∃ a ∈ S, a ≠ 0) {B : ℝ} (hB : ∀ s ∈ S, N s ≤ B) :
    logSup N S ≤ Real.log B := by
  obtain ⟨a, ha, ha0⟩ := hS
  exact Real.log_le_log (iSup_finset_pos h ⟨a, ha, ha0⟩)
    (iSup_finset_le N hB ((h.nonneg a).trans (hB a ha)))

omit [Field F] in
theorem logSup_image {E : Type*} (f : E → F) {N' : E → ℝ}
    {S : Finset E} (h : ∀ s ∈ S, N (f s) = N' s) : logSup N (S.image f) = logSup N' S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [logSup]
  have : Nonempty S := hS.to_subtype
  have : Nonempty (S.image f) := (hS.image f).to_subtype
  unfold logSup
  congr 1
  refine le_antisymm (ciSup_le fun x => ?_) (ciSup_le fun s => ?_)
  · obtain ⟨s, hs, hx⟩ := Finset.mem_image.1 x.2
    rw [← hx, h s hs]
    exact le_ciSup (bddAbove_range N' S) ⟨s, hs⟩
  · rw [← h s s.2]
    exact le_ciSup (bddAbove_range N (S.image f)) ⟨f s, Finset.mem_image_of_mem f s.2⟩

theorem logSup_insert (h : IsAbsLike C N) (a : F) (S : Finset F) :
    logSup N (insert a S) = Real.log (max (N a) (⨆ s : S, N s)) := by
  have : Nonempty (insert a S : Finset F) := ⟨⟨a, Finset.mem_insert_self a S⟩⟩
  unfold logSup
  congr 1
  refine le_antisymm (ciSup_le fun x => ?_) (max_le (le_iSup_finset N (Finset.mem_insert_self a S))
    (iSup_finset_le N (fun s hs => le_iSup_finset N (Finset.mem_insert_of_mem hs))
      (iSup_finset_nonneg h _)))
  rcases Finset.mem_insert.1 x.2 with hx | hx
  · rw [hx]
    exact le_max_left _ _
  · exact le_max_of_le_right (le_iSup_finset N hx)

end Pointwise

/-- A family of functions that behave like absolute values almost everywhere, such that the
logarithm of the value of every element different from `0` is integrable. -/
structure IsAbsFamily (ν : Measure Ω) (C : ℝ) (N : Ω → F → ℝ) : Prop where
  ae : ∀ᵐ ω ∂ν, IsAbsLike C (N ω)
  integrable : ∀ a, a ≠ 0 → Integrable (fun ω => Real.log (N ω a)) ν

/-- The height of a finite set with respect to a family: the integral of the logarithm of the
largest value on the set. -/
noncomputable def famHeight (ν : Measure Ω) (N : Ω → F → ℝ) (S : Finset F) : ℝ :=
  ∫ ω, logSup (N ω) S ∂ν

section Family

variable {ν : Measure Ω} {C : ℝ} {N : Ω → F → ℝ} {S T : Finset F}

theorem IsAbsFamily.integrable_logSup (h : IsAbsFamily ν C N) (hS : ∃ a ∈ S, a ≠ 0) :
    Integrable (fun ω => logSup (N ω) S) ν := by
  induction S using Finset.induction_on with
  | empty => simp at hS
  | insert a S _ ih =>
    by_cases hS' : ∃ b ∈ S, b ≠ 0
    · rcases eq_or_ne a 0 with rfl | ha
      · refine (ih hS').congr ?_
        filter_upwards [h.ae] with ω hω
        rw [logSup_insert hω, hω.map_zero, max_eq_right (iSup_finset_nonneg hω S)]
        rfl
      · refine ((h.integrable a ha).sup (ih hS')).congr ?_
        filter_upwards [h.ae] with ω hω
        have p1 := hω.pos a ha
        have p2 := iSup_finset_pos hω hS'
        rw [logSup_insert hω, Pi.sup_apply]
        rcases le_total (N ω a) (⨆ s : S, N ω s) with h1 | h1
        · rw [max_eq_right h1]
          exact max_eq_right (Real.log_le_log p1 h1)
        · rw [max_eq_left h1]
          exact max_eq_left (Real.log_le_log p2 h1)
    · push Not at hS'
      have ha : a ≠ 0 := by
        obtain ⟨b, hb, hb0⟩ := hS
        rcases Finset.mem_insert.1 hb with rfl | hb'
        · exact hb0
        · exact absurd (hS' b hb') hb0
      refine (h.integrable a ha).congr ?_
      filter_upwards [h.ae] with ω hω
      have h0 : ⨆ s : S, N ω s = 0 := by
        have h1 : (fun s : S => N ω s) = fun _ => 0 :=
          funext fun s => by rw [hS' s s.2, hω.map_zero]
        rw [h1, Real.iSup_const_zero]
      rw [logSup_insert hω, h0, max_eq_left (hω.nonneg a)]

omit [Field F] [DecidableEq F] in
theorem famHeight_singleton (ν : Measure Ω) (N : Ω → F → ℝ) (a : F) :
    famHeight ν N {a} = ∫ ω, Real.log (N ω a) ∂ν := by
  simp [famHeight, logSup_singleton]

omit [DecidableEq F] in
theorem famHeight_of_forall_eq_zero (h : IsAbsFamily ν C N) (hS : ∀ a ∈ S, a = 0) :
    famHeight ν N S = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h.ae] with ω hω
  have h1 : (fun s : S => N ω s) = fun _ => 0 :=
    funext fun s => by rw [hS s s.2, hω.map_zero]
  simp [logSup, h1]

theorem famHeight_mono (h : IsAbsFamily ν C N) (hS : ∃ a ∈ S, a ≠ 0) (hST : S ⊆ T) :
    famHeight ν N S ≤ famHeight ν N T := by
  have hT : ∃ a ∈ T, a ≠ 0 := let ⟨a, ha, ha0⟩ := hS; ⟨a, hST ha, ha0⟩
  refine integral_mono_ae (h.integrable_logSup hS) (h.integrable_logSup hT) ?_
  filter_upwards [h.ae] with ω hω
  exact logSup_mono hω hS hST

theorem famHeight_mul (h : IsAbsFamily ν C N) (hS : ∃ a ∈ S, a ≠ 0) (hT : ∃ a ∈ T, a ≠ 0) :
    famHeight ν N (S * T) = famHeight ν N S + famHeight ν N T := by
  unfold famHeight
  rw [← integral_add (h.integrable_logSup hS) (h.integrable_logSup hT)]
  refine integral_congr_ae ?_
  filter_upwards [h.ae] with ω hω
  exact logSup_mul hω hS hT

theorem exists_ne_zero_of_add (hS : ∃ a ∈ S + S, a ≠ 0) : ∃ a ∈ S, a ≠ 0 := by
  obtain ⟨a, ha, ha0⟩ := hS
  obtain ⟨s, hs, t, ht, rfl⟩ := Finset.mem_add.1 ha
  by_contra h0
  push Not at h0
  exact ha0 (by rw [h0 s hs, h0 t ht, add_zero])

theorem famHeight_add_self_le_of_one (h : IsAbsFamily ν 1 N) (hS : ∃ a ∈ S + S, a ≠ 0) :
    famHeight ν N (S + S) ≤ famHeight ν N S := by
  have hS' := exists_ne_zero_of_add hS
  refine integral_mono_ae (h.integrable_logSup hS) (h.integrable_logSup hS') ?_
  filter_upwards [h.ae] with ω hω
  simpa using logSup_add_self_le hω hS

theorem famHeight_add_self_le [IsFiniteMeasure ν] (h : IsAbsFamily ν C N)
    (hS : ∃ a ∈ S + S, a ≠ 0) :
    famHeight ν N (S + S) ≤ famHeight ν N S + Real.log C * ν.real Set.univ := by
  have hS' := exists_ne_zero_of_add hS
  have hi := h.integrable_logSup hS'
  have h1 : ∫ ω, (logSup (N ω) S + Real.log C) ∂ν =
      famHeight ν N S + Real.log C * ν.real Set.univ := by
    rw [integral_add hi (integrable_const _), integral_const, smul_eq_mul, mul_comm]
    rfl
  rw [← h1]
  refine integral_mono_ae (h.integrable_logSup hS) (hi.add (integrable_const _)) ?_
  filter_upwards [h.ae] with ω hω
  exact logSup_add_self_le hω hS

/-- A bound for the height of a set by a bound for the values of its elements. -/
theorem famHeight_le (h : IsAbsFamily ν C N) (hS : ∃ a ∈ S, a ≠ 0) {B : Ω → ℝ}
    (hB : ∀ᵐ ω ∂ν, ∀ s ∈ S, N ω s ≤ B ω) (hBi : Integrable (fun ω => Real.log (B ω)) ν) :
    famHeight ν N S ≤ ∫ ω, Real.log (B ω) ∂ν := by
  refine integral_mono_ae (h.integrable_logSup hS) hBi ?_
  filter_upwards [h.ae, hB] with ω hω hBω
  exact logSup_le hω hS hBω

omit [Field F] in
theorem famHeight_image {E : Type*} (f : E → F) {N' : Ω → E → ℝ}
    {S : Finset E} (h : ∀ᵐ ω ∂ν, ∀ s ∈ S, N ω (f s) = N' ω s) :
    famHeight ν N (S.image f) = famHeight ν N' S := by
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  exact logSup_image f hω

end Family

/-- A function on the finite subsets of a field is a subadditive height if it vanishes on the
sets without an element different from `0`, and has the properties of a subadditive height for the
other sets. -/
theorem isSubadditiveHeight_of_parts {e : ℝ} (he : 0 ≤ e) {p : Finset F → ℝ}
    (zero : ∀ S : Finset F, (∀ a ∈ S, a = 0) → p S = 0)
    (mono : ∀ S T : Finset F, (∃ a ∈ S, a ≠ 0) → S ⊆ T → p S ≤ p T)
    (mul : ∀ S T : Finset F, (∃ a ∈ S, a ≠ 0) → (∃ a ∈ T, a ≠ 0) → p (S * T) ≤ p S + p T)
    (add : ∀ S : Finset F, (∃ a ∈ S + S, a ≠ 0) → p (S + S) ≤ p S + e)
    (singleton : ∀ a : F, a ≠ 0 → p {a} = 0) : IsSubadditiveHeight e p := by
  have nonneg : ∀ S : Finset F, 0 ≤ p S := by
    intro S
    by_cases hS : ∃ a ∈ S, a ≠ 0
    · obtain ⟨a, ha, ha0⟩ := hS
      rw [← singleton a ha0]
      exact mono {a} S ⟨a, Finset.mem_singleton_self a, ha0⟩ (Finset.singleton_subset_iff.2 ha)
    · push Not at hS
      rw [zero S hS]
  refine ⟨nonneg, fun {S T} hST => ?_, fun S T => ?_, fun S => ?_, fun c => ?_⟩
  · by_cases hS : ∃ a ∈ S, a ≠ 0
    · exact mono S T hS hST
    · push Not at hS
      rw [zero S hS]
      exact nonneg T
  · by_cases hS : ∃ a ∈ S, a ≠ 0
    · by_cases hT : ∃ a ∈ T, a ≠ 0
      · exact mul S T hS hT
      · push Not at hT
        rw [zero (S * T) fun a ha => by
          obtain ⟨s, _, t, ht, rfl⟩ := Finset.mem_mul.1 ha
          rw [hT t ht, mul_zero]]
        exact add_nonneg (nonneg S) (nonneg T)
    · push Not at hS
      rw [zero (S * T) fun a ha => by
        obtain ⟨s, hs, t, _, rfl⟩ := Finset.mem_mul.1 ha
        rw [hS s hs, zero_mul]]
      exact add_nonneg (nonneg S) (nonneg T)
  · by_cases hS : ∃ a ∈ S + S, a ≠ 0
    · exact add S hS
    · push Not at hS
      rw [zero (S + S) hS]
      exact add_nonneg (nonneg S) he
  · rcases eq_or_ne c 0 with rfl | hc
    · exact zero {0} fun a ha => Finset.mem_singleton.1 ha
    · exact singleton c hc

end P0102.PlaneLift
