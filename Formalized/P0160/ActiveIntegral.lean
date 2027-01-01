module

public import Formalized.P0160.ActivePlaces
public import Formalized.P0160.Intervals
public import Formalized.P0160.OneVariable
public import Formalized.P0160.PlaceIntegrals
public import Formalized.P0160.SystemPlaces
public import Formalized.P0160.TrivialPlaces

/-!
# The integral over the active places is symmetric

Let `x k` and `ψ i k` be elements of a system with support in `{0}` and outside of an interval, and
let `σ` be a shift that fixes the positions outside of the interval and moves `0` to another
position `σ 0` in the interval. We consider the sums `z i = ∑ k, x k * σ (ψ i k)`. We show that the
integral of `g * log (max i, |z i|)` over the places at which the field of `0` or the field of `σ 0`
is not trivial does not change if `σ` is replaced by a shift that moves `0` to the other side. Here
`g` is a bounded function of the absolute values of finitely many elements with the position `0`
that does not change if all logarithms are multiplied with a positive number
(`P0160.System.integral_active_eq`).

For the proof `log (max i, |z i|)` is the limit of a decreasing sequence of functions in which the
absolute values of elements with the position `0` and of elements with the position `σ 0` appear
separately (`P0160.System.ae_exists_change_upper_le`), and for such functions the symmetry was
proved in `Formalized.P0160.SystemPlaces`.
-/

@[expose] public section

open P0102 MeasureTheory Function Filter Topology ConeLaw

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {r k : ℕ} {x : Fin r → S.L}
  {ψ : Fin k → Fin r → S.L}

variable (a b x ψ) in
/-- The data of the upper bounds: an admissible change and a number. -/
abbrev Bounds : Type w := {q : Change (S.sector a b ∅) r × ℕ // q.1.Good x ψ}

/-- The upper bound for the sums in which the coefficients are shifted. -/
noncomputable def shiftUpper (R : S.H.Repr) (ρ : ℚ ↪o ℚ) (q : Bounds a b x ψ) (w : R.Ω) : ℝ :=
  q.1.1.upper R x (fun i j => S.shift ρ (ψ i j)) q.1.2 w

/-- The minimum of the first upper bounds of a sequence. -/
noncomputable def infShiftUpper (R : S.H.Repr) (ρ : ℚ ↪o ℚ) (q : ℕ → Bounds a b x ψ) (n : ℕ)
    (w : R.Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin (n + 1) => shiftUpper R ρ (q i) w

theorem shift_right {ρ : ℚ ↪o ℚ} (hρ : ∀ y, y < a ∨ b < y → ρ y = y)
    (c : Change (S.sector a b ∅) r) (u : Fin r → S.L) (j : Fin (c.n + 1)) :
    c.right (fun l => S.shift ρ (u l)) j = S.shift ρ (c.right u j) := by
  simp only [Change.right, map_sum, map_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [shift_eq_self_of_mem_sector (J := ∅) (by simp) hρ (c.B l j).2]

section Form

variable {ι₀ : Type}

open Classical in
/-- The indices of the families of coefficients that are not zero. -/
noncomputable def suppSet (q : Bounds a b x ψ) (j : Fin (q.1.1.n + 1)) : Finset (Fin k) :=
  Finset.univ.filter fun i => q.1.1.right (ψ i) j ≠ 0

theorem suppSet_nonempty (q : Bounds a b x ψ) (j : Fin (q.1.1.n + 1)) :
    (suppSet q j).Nonempty := by
  obtain ⟨i, hi⟩ := q.2.right_ne j
  exact ⟨i, by simp [suppSet, hi]⟩

/-- The minimum of the upper bounds as a function of logarithms of absolute values. -/
noncomputable def upperForm (q : ℕ → Bounds a b x ψ) (n : ℕ)
    (v : (ι₀ ⊕ Unit ⊕ Σ i : Fin (n + 1), Fin ((q i).1.1.n + 1)) ⊕
      (Σ i : Fin (n + 1), Fin k × Fin ((q i).1.1.n + 1)) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin (n + 1) =>
    Finset.univ.sup' Finset.univ_nonempty fun j : Fin ((q i).1.1.n + 1) =>
      v (.inl (.inr (.inr ⟨i, j⟩))) +
        (suppSet (q i) j).sup' (suppSet_nonempty _ _) (fun l => v (.inr ⟨i, (l, j)⟩)) +
          Change.coef (q i).1.1.n (q i).1.2 j * max (v (.inl (.inr (.inl ())))) 0

theorem isHomogeneous_upperForm (q : ℕ → Bounds a b x ψ) (n : ℕ) :
    IsHomogeneous (upperForm (ι₀ := ι₀) q n) :=
  .finsetInf' _ fun _ _ => .finsetSup' _ fun _ _ =>
    ((isHomogeneous_apply _).add (.finsetSup' _ fun _ _ => isHomogeneous_apply _)).add
      (((isHomogeneous_apply _).sup isHomogeneous_zero).const_mul _)

theorem continuous_upperForm (q : ℕ → Bounds a b x ψ) (n : ℕ) :
    Continuous (upperForm (ι₀ := ι₀) q n) := by
  refine Continuous.finset_inf'_apply _ fun i _ => Continuous.finset_sup'_apply _ fun j _ => ?_
  have h1 : Continuous fun v : (ι₀ ⊕ Unit ⊕ Σ i : Fin (n + 1), Fin ((q i).1.1.n + 1)) ⊕
      (Σ i : Fin (n + 1), Fin k × Fin ((q i).1.1.n + 1)) → ℝ =>
        (suppSet (q i) j).sup' (suppSet_nonempty _ _) fun l => v (.inr ⟨i, (l, j)⟩) :=
    Continuous.finset_sup'_apply _ fun l _ => continuous_apply _
  fun_prop

/-- The elements with the position `0` that appear in the bounds. -/
def fixedPart (d : ι₀ → S.L) (q : ℕ → Bounds a b x ψ) (n : ℕ) :
    ι₀ ⊕ Unit ⊕ (Σ i : Fin (n + 1), Fin ((q i).1.1.n + 1)) → S.L :=
  Sum.elim d (Sum.elim (fun _ => 2) fun p => (q p.1).1.1.left x p.2)

/-- The elements that are shifted. -/
def shiftedPart (q : ℕ → Bounds a b x ψ) (n : ℕ) :
    (Σ i : Fin (n + 1), Fin k × Fin ((q i).1.1.n + 1)) → S.L :=
  fun p => (q p.1).1.1.right (ψ p.2.1) p.2.2

theorem infShiftUpper_eq (R : S.H.Repr) {ρ : ℚ ↪o ℚ} (hρ : ∀ y, y < a ∨ b < y → ρ y = y)
    (d : ι₀ → S.L) (q : ℕ → Bounds a b x ψ) (n : ℕ) (w : R.Ω) :
    infShiftUpper R ρ q n w = upperForm q n fun i =>
      lg R w (Sum.elim (fixedPart d q n) (fun p => S.shift ρ (shiftedPart q n p)) i) := by
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun i _ =>
    Finset.sup'_congr Finset.univ_nonempty rfl fun j _ => ?_
  have h1 : Real.log (⨆ l, R.abv w ((q i).1.1.right (fun m => S.shift ρ (ψ l m)) j)) =
      (suppSet (q i) j).sup' (suppSet_nonempty _ _)
        fun l => lg R w (S.shift ρ ((q i).1.1.right (ψ l) j)) := by
    simp only [shift_right hρ]
    exact log_iSup_eq_sup'_filter R w (suppSet_nonempty _ _) fun l => by
      rw [Ne, map_eq_zero]
      simp [suppSet]
  rw [h1]
  rfl

end Form

variable [Countable S.L] (R : S.H.Repr) {ι₀ : Type} [Finite ι₀] {d : ι₀ → S.L}
  {g : (ι₀ → ℝ) → ℝ} {C : ℝ}

omit [Countable S.L] in
theorem integrable_infShiftUpper [Countable S.L] {ρ : ℚ ↪o ℚ}
    (hρ : ∀ y, y < a ∨ b < y → ρ y = y) (q : ℕ → Bounds a b x ψ) (n : ℕ) :
    Integrable (infShiftUpper R ρ q n) R.ν := by
  have h1 : infShiftUpper R ρ q n = fun w => upperForm q n fun i => lg R w (Sum.elim
      (fixedPart (Empty.elim : Empty → S.L) q n) (fun p => S.shift ρ (shiftedPart q n p)) i) :=
    funext fun w => infShiftUpper_eq R hρ _ q n w
  rw [h1]
  exact (isHomogeneous_upperForm q n).integrable_comp (continuous_upperForm q n)
    fun i => integrable_lg R _

/-- The symmetry for the minimum of finitely many upper bounds. -/
theorem integral_infShiftUpper_eq {σ τ : ℚ ↪o ℚ} (hσ : ∀ y, y < a ∨ b < y → σ y = y)
    (hτ : ∀ y, y < a ∨ b < y → τ y = y) (hσ0 : 0 < σ 0) (hτ0 : τ 0 < 0)
    (hx : ∀ l, x l ∈ S.sector a b {0}) (hψ : ∀ i l, ψ i l ∈ S.sector a b {0})
    (hd : ∀ i, d i ∈ S.sector a b {0}) (hg : Measurable g)
    (hgs : ∀ (s : ℝ) (v : ι₀ → ℝ), 0 < s → g (s • v) = g v) (hgC : ∀ v, |g v| ≤ C)
    (q : ℕ → Bounds a b x ψ) (n : ℕ) :
    ∫ w, g (fun i => lg R w (d i)) * infShiftUpper R σ q n w ∂R.ν =
      ∫ w, g (fun i => lg R w (d i)) * infShiftUpper R τ q n w ∂R.ν := by
  have hK {c : S.L} (hc : c ∈ S.sector a b ∅) : c ∈ S.sector a b {0} :=
    sector_mono (Finset.empty_subset _) hc
  have := Fintype.ofFinite ι₀
  obtain ⟨F₁, hF₁, h1⟩ := exists_forall_mem_sector Finset.univ (J := {0})
    (c := fixedPart d q n) fun i _ => by
      rcases i with i | i | i
      · exact hd i
      · exact ofNat_mem _ 2
      · exact add_mem (sum_mem fun l _ => mul_mem (hK (Subtype.coe_prop _)) (hx l))
          (hK (Subtype.coe_prop _))
  obtain ⟨F₂, hF₂, h2⟩ := exists_forall_mem_sector Finset.univ (J := {0})
    (a := a) (b := b) (c := shiftedPart q n) fun p _ => by
      change ∑ l, ψ p.2.1 l * ((q p.1).1.1.B l p.2.2 : S.L) ∈ _
      exact sum_mem fun l _ => mul_mem (hψ p.2.1 l) (hK ((q p.1).1.1.B l p.2.2).2)
  have hsub {F : Finset ℚ} (hF : F ⊆ F₁ ∪ F₂) : {0} ∪ F ⊆ insert 0 (F₁ ∪ F₂) := by
    rw [Finset.insert_eq]
    exact Finset.union_subset_union_right hF
  have hhom : IsHomogeneous fun v : (ι₀ ⊕ Unit ⊕ (Σ i : Fin (n + 1), Fin ((q i).1.1.n + 1))) ⊕
      (Σ i : Fin (n + 1), Fin k × Fin ((q i).1.1.n + 1)) → ℝ =>
        g (fun i => v (.inl (.inl i))) * upperForm q n v := fun s v hs => by
    change g (s • fun i => v (.inl (.inl i))) * upperForm q n (s • v) = _
    rw [hgs s _ hs, isHomogeneous_upperForm q n s v hs]
    ring
  have hmeas : Measurable fun v : (ι₀ ⊕ Unit ⊕ (Σ i : Fin (n + 1), Fin ((q i).1.1.n + 1))) ⊕
      (Σ i : Fin (n + 1), Fin k × Fin ((q i).1.1.n + 1)) → ℝ =>
        g (fun i => v (.inl (.inl i))) * upperForm q n v :=
    (hg.comp (Measurable.of_eval fun i => measurable_pi_apply _)).mul
      (continuous_upperForm q n).measurable
  have h3 := integral_symm R (F := F₁ ∪ F₂) (σ := σ) (τ := τ)
    (fun f hf => hσ f ((hF₁.union hF₂) f hf)) (fun f hf => hτ f ((hF₁.union hF₂) f hf)) hσ0 hτ0
    (c := fixedPart d q n) (d := shiftedPart q n)
    (fun i => mem_supp_of_subset (hsub Finset.subset_union_left) (h1 i (Finset.mem_univ _)))
    (fun i => mem_supp_of_subset (hsub Finset.subset_union_right) (h2 i (Finset.mem_univ _)))
    hmeas hhom fun ρ => by
      refine Integrable.bdd_mul (c := C) ((isHomogeneous_upperForm q n).integrable_comp
        (continuous_upperForm q n) fun i => integrable_lg R _) ?_ (.of_forall fun w => hgC _)
      exact (hg.comp (Measurable.of_eval fun i => measurable_lg R _)).aestronglyMeasurable
  simp only [infShiftUpper_eq R hσ d, infShiftUpper_eq R hτ d]
  exact h3

/-! ### The limit -/

omit [Countable S.L] in
theorem infShiftUpper_le (ρ : ℚ ↪o ℚ) (q : ℕ → Bounds a b x ψ) {i n : ℕ} (hi : i ≤ n) (w : R.Ω) :
    infShiftUpper R ρ q n w ≤ shiftUpper R ρ (q i) w :=
  Finset.inf'_le (f := fun i : Fin (n + 1) => shiftUpper R ρ (q i) w)
    (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n + 1)))

omit [Countable S.L] in
/-- An admissible change for the coefficients is admissible for the shifted coefficients, and
conversely. -/
theorem good_shift_iff {ρ : ℚ ↪o ℚ} (hρ : ∀ y, y < a ∨ b < y → ρ y = y)
    (c : Change (S.sector a b ∅) r) :
    c.Good x (fun i l => S.shift ρ (ψ i l)) ↔ c.Good x ψ := by
  have h1 (i j) : c.right (fun l => S.shift ρ (ψ i l)) j ≠ 0 ↔ c.right (ψ i) j ≠ 0 := by
    rw [shift_right hρ, Ne, map_eq_zero]
  exact ⟨fun h => ⟨h.1, h.2, fun j => (h.3 j).imp fun i => (h1 i j).1⟩,
    fun h => ⟨h.1, h.2, fun j => (h.3 j).imp fun i => (h1 i j).2⟩⟩

omit [Countable S.L] in
theorem le_infShiftUpper {ρ : ℚ ↪o ℚ} (hρ : ∀ y, y < a ∨ b < y → ρ y = y)
    (hz : ∃ i, ∑ l, x l * S.shift ρ (ψ i l) ≠ 0) (q : ℕ → Bounds a b x ψ) (n : ℕ) (w : R.Ω) :
    Real.log (⨆ i, R.abv w (∑ l, x l * S.shift ρ (ψ i l))) ≤ infShiftUpper R ρ q n w :=
  Finset.le_inf' _ _ fun i _ =>
    Change.log_iSup_le_upper ((good_shift_iff hρ _).2 (q i).2) hz _ w

omit [Countable S.L] in
/-- At the places that are trivial on both fields the bounds are `0`. -/
theorem shiftUpper_eq_zero {ρ : ℚ ↪o ℚ} (hρ : ∀ y, y < a ∨ b < y → ρ y = y)
    (hx : ∀ l, x l ∈ S.sector a b {0}) (hψ : ∀ i l, S.shift ρ (ψ i l) ∈ S.sector a b {ρ 0})
    (q : Bounds a b x ψ) {w : R.Ω} (h1 : IsTrivial R a b {0} w) (h2 : IsTrivial R a b {ρ 0} w) :
    shiftUpper R ρ q w = 0 := by
  have hK {J : Finset ℚ} {c : S.L} (hc : c ∈ S.sector a b ∅) : c ∈ S.sector a b J :=
    sector_mono (Finset.empty_subset _) hc
  refine (Finset.sup'_congr Finset.univ_nonempty rfl fun j _ => ?_).trans (Finset.sup'_const _ 0)
  obtain ⟨i, hi⟩ := ((good_shift_iff hρ _).2 q.2).right_ne j
  have : Nonempty (Fin k) := ⟨i⟩
  have h3 (i) : q.1.1.right (fun l => S.shift ρ (ψ i l)) j ∈ S.sector a b {ρ 0} := by
    change ∑ l, S.shift ρ (ψ i l) * (q.1.1.B l j : S.L) ∈ _
    exact sum_mem fun l _ => mul_mem (hψ i l) (hK (q.1.1.B l j).2)
  have h4 : ⨆ i, R.abv w (q.1.1.right (fun l => S.shift ρ (ψ i l)) j) = 1 := by
    refine le_antisymm (ciSup_le fun i => h2.abv_le_one (h3 i)) ?_
    rw [← h2.abv_eq_one (h3 i) hi]
    exact le_ciSup (f := fun i => R.abv w (q.1.1.right (fun l => S.shift ρ (ψ i l)) j))
      (Set.finite_range _).bddAbove i
  have h5 : lg R w (q.1.1.left x j) = 0 := h1 _ (by
    change ∑ l, (q.1.1.A j l : S.L) * x l + q.1.1.α j ∈ _
    exact add_mem (sum_mem fun l _ => mul_mem (hK (q.1.1.A j l).2) (hx l)) (hK (q.1.1.α j).2))
  rw [h4, h5, two_of_isNonarchimedean R h1.isNonarchimedean, Real.log_one]
  simp

omit [Finite ι₀] in
open Classical in
/-- The integral of the minima of the bounds tends to the integral of the logarithm of the largest
absolute value over the active places. -/
theorem tendsto_integral_infShiftUpper (hS : S.IsClosed) (h0 : a < 0 ∧ 0 < b) {ρ : ℚ ↪o ℚ}
    (hρ : ∀ y, y < a ∨ b < y → ρ y = y) (hρ0 : (a < ρ 0 ∧ ρ 0 < b) ∧ ρ 0 ≠ 0)
    (hx : ∀ l, x l ∈ S.sector a b {0}) (hψ : ∀ i l, S.shift ρ (ψ i l) ∈ S.sector a b {ρ 0})
    (hxli : ∀ c : Fin r → S.sector a b ∅, ∑ l, (c l : S.L) * x l = 0 → c = 0)
    (hψli : ∀ c : Fin r → S.sector a b ∅, (∀ i, ∑ l, (c l : S.L) * ψ i l = 0) → c = 0)
    (hz : ∃ i, ∑ l, x l * S.shift ρ (ψ i l) ≠ 0) (hg : Measurable g) (hgC : ∀ v, |g v| ≤ C)
    {q : ℕ → Bounds a b x ψ} (hq : Surjective q) :
    Tendsto (fun n => ∫ w, g (fun i => lg R w (d i)) * infShiftUpper R ρ q n w ∂R.ν) atTop
      (𝓝 (∫ w, if IsTrivial R a b {0} w ∧ IsTrivial R a b {ρ 0} w then 0 else
        g (fun i => lg R w (d i)) *
          Real.log (⨆ i, R.abv w (∑ l, x l * S.shift ρ (ψ i l))) ∂R.ν)) := by
  have hg' : Measurable fun w => g fun i => lg R w (d i) :=
    hg.comp (Measurable.of_eval fun i => measurable_lg R _)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hgC 0)
  have hi1 := integrable_infShiftUpper R hρ q 0
  have hi2 : Integrable (fun w => Real.log (⨆ i, R.abv w (∑ l, x l * S.shift ρ (ψ i l)))) R.ν :=
    integrable_log_iSup R _
  refine tendsto_integral_of_dominated_convergence
    (fun w => C * (|Real.log (⨆ i, R.abv w (∑ l, x l * S.shift ρ (ψ i l)))| +
      |infShiftUpper R ρ q 0 w|))
    (fun n => (hg'.aestronglyMeasurable).mul (integrable_infShiftUpper R hρ q n).1)
    ((hi2.abs.add hi1.abs).const_mul C) (fun n => .of_forall fun w => ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hgC _) ?_ (abs_nonneg _) hC
    have h1 := le_infShiftUpper R hρ hz q n w
    have h2 : infShiftUpper R ρ q n w ≤ infShiftUpper R ρ q 0 w :=
      Finset.le_inf' _ _ fun i _ => by
        have : (i : ℕ) = 0 := by omega
        rw [this]
        exact infShiftUpper_le R ρ q (Nat.zero_le n) w
    exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log (⨆ i, R.abv w
      (∑ l, x l * S.shift ρ (ψ i l)))), abs_nonneg (infShiftUpper R ρ q 0 w)],
      by linarith [le_abs_self (infShiftUpper R ρ q 0 w), abs_nonneg (Real.log (⨆ i, R.abv w
        (∑ l, x l * S.shift ρ (ψ i l))))]⟩
  · filter_upwards [ae_exists_change_upper_le R hS h0 hρ0] with w hw
    by_cases hact : IsTrivial R a b {0} w ∧ IsTrivial R a b {ρ 0} w
    · rw [ite_eq_left hact]
      refine tendsto_const_nhds.congr fun n => ?_
      have h1 : infShiftUpper R ρ q n w = 0 :=
        (Finset.inf'_congr (s := (Finset.univ : Finset (Fin (n + 1)))) Finset.univ_nonempty rfl
          fun i _ => shiftUpper_eq_zero R hρ hx hψ (q i) hact.1 hact.2).trans
            (Finset.inf'_const _ 0)
      rw [h1, mul_zero]
    · rw [ite_eq_right hact]
      refine Tendsto.const_mul _ (Metric.tendsto_atTop.2 fun ε hε => ?_)
      obtain ⟨c, hc, N, hcN⟩ := hw (not_and_or.1 hact) hx hψ hxli (fun c hc => hψli c fun i => by
        have h1 := hc i
        have h2 : ∑ l, (c l : S.L) * S.shift ρ (ψ i l) = S.shift ρ (∑ l, (c l : S.L) * ψ i l) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul, shift_eq_self_of_mem_sector (J := ∅) (by simp) hρ (c l).2]
        rw [h2] at h1
        exact (map_eq_zero _).1 h1) hz (ε / 2) (half_pos hε)
      obtain ⟨m, hm⟩ := hq ⟨(c, N), (good_shift_iff hρ c).1 hc⟩
      refine ⟨m, fun n hn => ?_⟩
      have h1 := le_infShiftUpper R hρ hz q n w
      have h2 := infShiftUpper_le R ρ q hn w
      rw [hm] at h2
      have h3 := h2.trans hcN
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith

omit [Countable S.L] in
theorem nonempty_bounds (hr : r ≠ 0)
    (hxli : ∀ c : Fin r → S.sector a b ∅, ∑ l, (c l : S.L) * x l = 0 → c = 0)
    (hψli : ∀ c : Fin r → S.sector a b ∅, (∀ i, ∑ l, (c l : S.L) * ψ i l = 0) → c = 0) :
    Nonempty (Bounds a b x ψ) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  let I : Matrix (Fin (n + 1)) (Fin (n + 1)) (S.sector a b ∅) := 1
  refine ⟨⟨(matrixChange I I, 0), matrixChange_valid (one_mul _), fun j h => ?_, fun j => ?_⟩⟩
  · change Fin (n + 1) at j
    have h1 := congrFun (hxli _ ((matrixChange_left I I x j).symm.trans h)) j
    exact one_ne_zero ((Matrix.one_apply_eq (α := S.sector a b ∅) (n := Fin (n + 1)) j).symm.trans
      h1)
  · change Fin (n + 1) at j
    by_contra hcon
    push Not at hcon
    have h1 := congrFun (hψli (fun l => I l j) fun i => by
      rw [← hcon i]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _) j
    exact one_ne_zero ((Matrix.one_apply_eq (α := S.sector a b ∅) (n := Fin (n + 1)) j).symm.trans
      h1)

omit [Countable S.L] in
theorem shift_mem_sector_zero {ρ : ℚ ↪o ℚ} (hρ : ∀ y, y < a ∨ b < y → ρ y = y) {c : S.L}
    (hc : c ∈ S.sector a b {0}) : S.shift ρ c ∈ S.sector a b {ρ 0} := by
  obtain ⟨F, hF, h1⟩ := hc
  refine ⟨F, hF, mem_supp_of_subset (fun f hf => ?_) (S.shift_mem_supp ρ h1)⟩
  obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hf
  rcases Finset.mem_union.1 hg with hg | hg
  · rw [Finset.mem_singleton.1 hg]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  · refine Finset.mem_union_right _ ?_
    rwa [show ρ.toEmbedding g = g from hρ g (hF g hg)]

omit [Countable S.L] in
/-- The sums of products do not all vanish, if the entries on both sides are linearly
independent. -/
theorem exists_sum_ne_zero (h0 : a < 0 ∧ 0 < b) {ρ : ℚ ↪o ℚ}
    (hρ : ∀ y, y < a ∨ b < y → ρ y = y) (hρ0 : (a < ρ 0 ∧ ρ 0 < b) ∧ ρ 0 ≠ 0) (hr : r ≠ 0)
    (hx : ∀ l, x l ∈ S.sector a b {0}) (hψ : ∀ i l, ψ i l ∈ S.sector a b {0})
    (hxli : ∀ c : Fin r → S.sector a b ∅, ∑ l, (c l : S.L) * x l = 0 → c = 0)
    (hψli : ∀ c : Fin r → S.sector a b ∅, (∀ i, ∑ l, (c l : S.L) * ψ i l = 0) → c = 0) :
    ∃ i, ∑ l, x l * S.shift ρ (ψ i l) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨F, hF, h1⟩ := exists_forall_mem_sector (Finset.univ : Finset (Fin k × Fin r))
    (c := fun y => S.shift ρ (ψ y.1 y.2)) fun y _ => shift_mem_sector_zero hρ (hψ y.1 y.2)
  have h2 : LinearIndependent (S.sector a b ∅) x := Fintype.linearIndependent_iff.2
    fun c hc => congrFun (hxli c hc)
  have h3 := linearIndependent_supp h0 hx h2 (H := {ρ 0} ∪ F) (by
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨hρ0.2.symm, hF.notMem ⟨h0.1.le, h0.2.le⟩⟩)
  have h4 (i l) : ψ i l = 0 := by
    have h5 := Fintype.linearIndependent_iff.1 h3
      (fun l => ⟨_, h1 (i, l) (Finset.mem_univ _)⟩) (by
        rw [← hcon i]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _) l
    exact (map_eq_zero (S.shift ρ)).1 (congrArg Subtype.val h5)
  have h5 := congrFun (hψli 1 fun i => by simp [h4]) ⟨0, Nat.pos_of_ne_zero hr⟩
  exact one_ne_zero h5

open Classical in
/-- **Symmetry of the integral over the active places.** -/
theorem integral_active_eq (hS : S.IsClosed) {σ τ : ℚ ↪o ℚ} (h0 : a < 0 ∧ 0 < b)
    (hσ : ∀ y, y < a ∨ b < y → σ y = y) (hτ : ∀ y, y < a ∨ b < y → τ y = y)
    (hσ0 : 0 < σ 0 ∧ σ 0 < b) (hτ0 : a < τ 0 ∧ τ 0 < 0) (hx : ∀ l, x l ∈ S.sector a b {0})
    (hψ : ∀ i l, ψ i l ∈ S.sector a b {0})
    (hxli : ∀ c : Fin r → S.sector a b ∅, ∑ l, (c l : S.L) * x l = 0 → c = 0)
    (hψli : ∀ c : Fin r → S.sector a b ∅, (∀ i, ∑ l, (c l : S.L) * ψ i l = 0) → c = 0)
    (hd : ∀ i, d i ∈ S.sector a b {0}) (hg : Measurable g)
    (hgs : ∀ (s : ℝ) (v : ι₀ → ℝ), 0 < s → g (s • v) = g v) (hgC : ∀ v, |g v| ≤ C) :
    ∫ w, (if IsTrivial R a b {0} w ∧ IsTrivial R a b {σ 0} w then 0 else
      g (fun i => lg R w (d i)) *
        Real.log (⨆ i, R.abv w (∑ l, x l * S.shift σ (ψ i l)))) ∂R.ν =
      ∫ w, (if IsTrivial R a b {0} w ∧ IsTrivial R a b {τ 0} w then 0 else
        g (fun i => lg R w (d i)) *
          Real.log (⨆ i, R.abv w (∑ l, x l * S.shift τ (ψ i l)))) ∂R.ν := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  have hσ0' : (a < σ 0 ∧ σ 0 < b) ∧ σ 0 ≠ 0 := ⟨⟨h0.1.trans hσ0.1, hσ0.2⟩, hσ0.1.ne'⟩
  have hτ0' : (a < τ 0 ∧ τ 0 < b) ∧ τ 0 ≠ 0 := ⟨⟨hτ0.1, hτ0.2.trans h0.2⟩, hτ0.2.ne⟩
  have := nonempty_bounds hr hxli hψli
  have : Countable (Bounds a b x ψ) := inferInstance
  obtain ⟨q, hq⟩ := exists_surjective_nat (Bounds a b x ψ)
  have h1 := tendsto_integral_infShiftUpper R (d := d) hS h0 hσ hσ0' hx
    (fun i l => shift_mem_sector_zero hσ (hψ i l)) hxli hψli
    (exists_sum_ne_zero h0 hσ hσ0' hr hx hψ hxli hψli) hg hgC hq
  have h2 := tendsto_integral_infShiftUpper R (d := d) hS h0 hτ hτ0' hx
    (fun i l => shift_mem_sector_zero hτ (hψ i l)) hxli hψli
    (exists_sum_ne_zero h0 hτ hτ0' hr hx hψ hxli hψli) hg hgC hq
  simp only [integral_infShiftUpper_eq R hσ hτ hσ0.1 hτ0.2 hx hψ hd hg hgs hgC q] at h1
  exact tendsto_nhds_unique h1 h2

end P0160.System
