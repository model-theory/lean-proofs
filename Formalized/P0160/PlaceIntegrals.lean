module

public import Formalized.P0160.SystemPlaces

/-!
# Integrals over the places

* `P0160.integral_law_abv`: the integral of a homogeneous function of absolute values does not
  change under embeddings that preserve the height.
* `P0160.integrable_log_iSup` and `P0160.integral_log_iSup_map`: the logarithm of the largest
  absolute value of finitely many elements.
* `P0160.HasInt`: integrable functions with a given integral.
-/

@[expose] public section

open P0102 MeasureTheory Function ConeLaw

universe w

namespace P0160

/-! ### The invariance of integrals in terms of absolute values -/

section Law

variable {e : ℝ} {L : Type w} [Field L] [Countable L] {H : GVFHeight e L} (R : H.Repr)

/-- The integral of a homogeneous function of absolute values does not change under embeddings that
preserve the height. The number of variables may be infinite. -/
theorem integral_law_abv {τ : L →+* L} (hτ : Preserves H τ) {X : Type*} (z : X → L)
    {Ψ : (X → ℝ) → ℝ} (hΨ : Measurable Ψ)
    (hhom : ∀ (s : ℝ) (v : X → ℝ), 0 < s → (∀ i, 0 ≤ v i) → Ψ (fun i => v i ^ s) = s * Ψ v)
    (h1 : Integrable (fun w => Ψ fun i => R.abv w (τ (z i))) R.ν)
    (h2 : Integrable (fun w => Ψ fun i => R.abv w (z i)) R.ν) :
    ∫ w, Ψ (fun i => R.abv w (τ (z i))) ∂R.ν = ∫ w, Ψ (fun i => R.abv w (z i)) ∂R.ν := by
  classical
  have := sigmaFinite R
  let Φ (u : X → ℝ) : ℝ := Ψ fun i => if z i = 0 then 0 else Real.exp (u i)
  have hΦ : Measurable Φ := by
    refine hΨ.comp (Measurable.of_eval fun i => ?_)
    by_cases hi : z i = 0
    · simp only [hi, ite_true]
      exact measurable_const
    · simp only [hi, ite_false]
      exact Real.measurable_exp.comp (measurable_pi_apply i)
  have hΦh : IsHomogeneous Φ := fun s u hs => by
    have h3 := hhom s (fun i => if z i = 0 then 0 else Real.exp (u i)) hs fun i => by positivity
    rw [← h3]
    refine congrArg Ψ (funext fun i => ?_)
    by_cases hi : z i = 0
    · simp [hi, Real.zero_rpow hs.ne']
    · simp only [hi, ite_false, Pi.smul_apply, smul_eq_mul]
      rw [← Real.exp_mul, mul_comm]
  have h3 (σ : L →+* L) (w : R.Ω) :
      Φ (fun i => lg R w (σ (z i))) = Ψ fun i => R.abv w (σ (z i)) := by
    refine congrArg Ψ (funext fun i => ?_)
    by_cases hi : z i = 0
    · simp [hi]
    · simp only [hi, ite_false]
      exact exp_lg R w ((map_ne_zero σ).2 hi)
  have h4 := integral_eq_of_cone_eq (ν := R.ν) (ν' := R.ν)
    (f := fun w i => lg R w (τ (z i))) (g := fun w i => lg R w (z i))
    (Measurable.of_eval fun i => measurable_lg R _) (Measurable.of_eval fun i => measurable_lg R _)
    hΦ hΦh ((integrable_congr (.of_forall (h3 τ))).2 h1)
    ((integrable_congr (.of_forall (h3 (RingHom.id L)))).2 h2) fun A hA h0 => law R hτ z hA h0
  exact ((integral_congr_ae (.of_forall (h3 τ))).symm.trans h4).trans
    (integral_congr_ae (.of_forall (h3 (RingHom.id L))))

omit [Countable L] in
/-- The largest absolute value of a finite tuple is one of the absolute values. -/
theorem exists_iSup_eq {ι : Type*} [Finite ι] [Nonempty ι] (v : ι → ℝ) : ∃ i, ⨆ i, v i = v i := by
  obtain ⟨i, hi⟩ := Finite.exists_max v
  exact ⟨i, le_antisymm (ciSup_le hi) (le_ciSup (Set.finite_range v).bddAbove i)⟩

omit [Countable L] in
theorem integrable_log_iSup {ι : Type*} [Finite ι] (x : ι → L) :
    Integrable (fun w => Real.log (⨆ i, R.abv w (x i))) R.ν := by
  have := Fintype.ofFinite ι
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ => (integrable_lg R (x i)).abs)
    (Real.measurable_log.comp (Measurable.iSup fun _ => R.measurable_abv _)).aestronglyMeasurable
    (.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · obtain ⟨i, hi⟩ := exists_iSup_eq fun i => R.abv w (x i)
    rw [hi]
    exact Finset.single_le_sum (f := fun i => |lg R w (x i)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)

theorem log_rpow_of_nonneg {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    Real.log (x ^ s) = s * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [Real.zero_rpow hs.ne', Real.log_zero, mul_zero]
  · exact Real.log_rpow hx s

theorem log_iSup_rpow {ι : Type*} [Finite ι] {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) {s : ℝ}
    (hs : 0 < s) : Real.log (⨆ i, v i ^ s) = s * Real.log (⨆ i, v i) := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  · obtain ⟨i, hi⟩ := Finite.exists_max v
    have h1 : ⨆ i, v i = v i :=
      le_antisymm (ciSup_le hi) (le_ciSup (Set.finite_range v).bddAbove i)
    have h2 : ⨆ i, v i ^ s = v i ^ s :=
      le_antisymm (ciSup_le fun j => Real.rpow_le_rpow (hv j) (hi j) hs.le)
        (le_ciSup (f := fun i => v i ^ s) (Set.finite_range _).bddAbove i)
    rw [h1, h2, log_rpow_of_nonneg (hv i) hs]

/-- The integral of a homogeneous function of the logarithm of the largest absolute value of a tuple
does not change under embeddings that preserve the height. -/
theorem integral_log_iSup_map {τ : L →+* L} (hτ : Preserves H τ) {ι : Type*} [Finite ι]
    (x : ι → L) {g : ℝ → ℝ} (hg : Measurable g) (hgs : ∀ s > 0, ∀ u, g (s * u) = s * g u)
    (hgi : ∀ x : ι → L, Integrable (fun w => g (Real.log (⨆ i, R.abv w (x i)))) R.ν) :
    ∫ w, g (Real.log (⨆ i, R.abv w (τ (x i)))) ∂R.ν =
      ∫ w, g (Real.log (⨆ i, R.abv w (x i))) ∂R.ν :=
  integral_law_abv R hτ x (Ψ := fun v => g (Real.log (⨆ i, v i)))
    (hg.comp (Real.measurable_log.comp (Measurable.iSup fun i => measurable_pi_apply i)))
    (fun s v hs hv => by rw [log_iSup_rpow hv hs, hgs s hs]) (hgi fun i => τ (x i)) (hgi x)

theorem log_eq_zero_rpow_iff {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    Real.log (x ^ s) = 0 ↔ Real.log x = 0 := by
  rw [log_rpow_of_nonneg hx hs, mul_eq_zero, or_iff_right hs.ne']

/-- The function `r ∑ |log |c i||`, where the sum is over `i < r`. -/
noncomputable def outerSum (c : ℕ → L) (r : ℕ) (w : R.Ω) : ℝ :=
  r * ∑ i ∈ Finset.range r, |lg R w (c i)|

omit [Countable L] in
theorem outerSum_nonneg (c : ℕ → L) (r : ℕ) (w : R.Ω) : 0 ≤ outerSum R c r w :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

omit [Countable L] in
theorem integrable_outerSum (c : ℕ → L) (r : ℕ) : Integrable (outerSum R c r) R.ν :=
  (integrable_finsetSum _ fun _ _ => (integrable_lg R _).abs).const_mul _

end Law

/-! ### Integrable functions with a given integral -/

/-- The function `f` is integrable and has the integral `c`. -/
def HasInt {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (f : Ω → ℝ) (c : ℝ) : Prop :=
  Integrable f ν ∧ ∫ x, f x ∂ν = c

namespace HasInt

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f f' : Ω → ℝ} {c c' : ℝ}

theorem add (h : HasInt ν f c) (h' : HasInt ν f' c') : HasInt ν (fun x => f x + f' x) (c + c') :=
  ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2]⟩

theorem sub (h : HasInt ν f c) (h' : HasInt ν f' c') : HasInt ν (fun x => f x - f' x) (c - c') :=
  ⟨h.1.sub h'.1, by rw [integral_sub h.1 h'.1, h.2, h'.2]⟩

theorem const_mul (h : HasInt ν f c) (r : ℝ) : HasInt ν (fun x => r * f x) (r * c) :=
  ⟨h.1.const_mul r, by rw [integral_const_mul, h.2]⟩

theorem div_const (h : HasInt ν f c) (r : ℝ) : HasInt ν (fun x => f x / r) (c / r) :=
  ⟨h.1.div_const r, by rw [integral_div, h.2]⟩

theorem zero : HasInt ν (fun _ => 0) 0 := ⟨integrable_zero _ _ _, integral_zero _ _⟩

theorem finsetSum {α : Type*} [Fintype α] {f : α → Ω → ℝ} {c : α → ℝ}
    (h : ∀ i, HasInt ν (f i) (c i)) : HasInt ν (fun x => ∑ i, f i x) (∑ i, c i) :=
  ⟨integrable_finsetSum _ fun i _ => (h i).1, by
    rw [integral_finsetSum _ fun i _ => (h i).1]
    exact Finset.sum_congr rfl fun i _ => (h i).2⟩

end HasInt

end P0160
