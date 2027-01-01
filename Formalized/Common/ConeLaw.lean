module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Measures on the additive characters of a group that are determined by integrals of maxima

Let `G` be a countable commutative group, and let `(χ_w)` be a measurable family of additive
characters `χ_w : G → ℝ`, for `w` in a measure space `(Ω, ν)`, such that `w ↦ χ_w(g)` is integrable
for every `g`. In the main example `G` is the multiplicative group of a field with a family of
absolute values, and `χ_w(g) = log |g|_w`. We show that the numbers

`∫ max_{a ∈ A} χ_w(a) dν(w)`, for the finite nonempty subsets `A` of `G`,

determine the integrals of all measurable functions of `χ_w` that are homogeneous of degree `1`.
This is stated by means of the measure `ν × du` on `Ω × (0, ∞)` and of the map `(w, u) ↦ χ_w / u`
into the set of all functions `G → ℝ`: the measure of the preimage of a measurable set of functions
that does not contain `0` is determined. For a homogeneous function `Φ` the integral of its positive
part is the measure of the set where `Φ(χ_w / u) ≥ 1` (`ConeLaw.cone_setOf_one_le_div`).

## Main definitions and results

* `ConeLaw.cone ν`: the measure `ν × du` on `Ω × ℝ`, concentrated on `Ω × (0, ∞)`.
* `ConeLaw.cone_setOf_one_le_div`: the formula above.
* `ConeLaw.cone_preimage_eq`: the theorem.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace ConeLaw

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The measure `ν × du` on `Ω × (0, ∞)`, as a measure on `Ω × ℝ`. -/
noncomputable def cone (ν : Measure Ω) : Measure (Ω × ℝ) := ν.prod (volume.restrict (Ioi 0))

instance (ν : Measure Ω) [SFinite ν] : SFinite (cone ν) := by
  unfold cone
  infer_instance

/-- The set where `f / u` is at least `1` has the measure `∫ f⁺`. -/
theorem cone_setOf_one_le_div (ν : Measure Ω) [SFinite ν] {f : Ω → ℝ} (hf : Measurable f) :
    cone ν {p | 1 ≤ f p.1 / p.2} = ∫⁻ w, ENNReal.ofReal (f w) ∂ν := by
  have hm : MeasurableSet {p : Ω × ℝ | 1 ≤ f p.1 / p.2} :=
    measurableSet_le measurable_const ((hf.comp measurable_fst).div measurable_snd)
  rw [cone, Measure.prod_apply hm]
  refine lintegral_congr fun w => ?_
  rw [Measure.restrict_apply (measurable_prodMk_left hm)]
  have : Prod.mk w ⁻¹' {p : Ω × ℝ | 1 ≤ f p.1 / p.2} ∩ Ioi 0 = Ioc 0 (f w) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioi, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by rwa [le_div_iff₀ h2, one_mul] at h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [le_div_iff₀ h1, one_mul], h1⟩
  rw [this, Real.volume_Ioc, sub_zero]

/-- A property of the points of `Ω` that holds almost everywhere on `Ω × (0, ∞)` holds almost
everywhere on `Ω`. -/
theorem ae_of_ae_cone {ν : Measure Ω} [SFinite ν] {P : Ω → Prop} (h : ∀ᵐ p ∂cone ν, P p.1) :
    ∀ᵐ w ∂ν, P w := by
  refine (Measure.ae_ae_of_ae_prod h).mono fun w hw => ?_
  by_contra hP
  simp only [hP, Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hw
  simp at hw

theorem ae_cone_pos (ν : Measure Ω) [SFinite ν] : ∀ᵐ p ∂cone ν, 0 < p.2 := by
  have h : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 < u := ae_restrict_mem measurableSet_Ioi
  exact Measure.quasiMeasurePreserving_snd.ae h

/-- The set where `|f / u|` is at least `δ > 0` has finite measure if `f` is integrable. -/
theorem cone_setOf_le_abs_div_ne_top {ν : Measure Ω} [SFinite ν] {f : Ω → ℝ} (hf : Measurable f)
    (hf' : Integrable f ν) {δ : ℝ} (hδ : 0 < δ) : cone ν {p | δ ≤ |f p.1 / p.2|} ≠ ∞ := by
  have h1 : cone ν {p | δ ≤ |f p.1 / p.2|} = cone ν {p | 1 ≤ (δ⁻¹ * |f p.1|) / p.2} := by
    refine measure_congr ((ae_cone_pos ν).mono fun p hp => ?_)
    change δ ≤ |f p.1 / p.2| ↔ 1 ≤ δ⁻¹ * |f p.1| / p.2
    rw [abs_div, abs_of_pos hp, mul_div_assoc, inv_mul_eq_div, one_le_div hδ]
  rw [h1, cone_setOf_one_le_div ν (f := fun w => δ⁻¹ * |f w|) (measurable_const.mul hf.norm)]
  exact ((lintegral_mono fun w => Real.ofReal_le_eNorm _).trans_lt
    (hf'.norm.const_mul δ⁻¹).hasFiniteIntegral).ne

/-! ### Homogeneous functions -/

section Homogeneous

variable {ι : Type*}

/-- A function on `ι → ℝ` that is homogeneous of degree `1`. -/
def IsHomogeneous (Φ : (ι → ℝ) → ℝ) : Prop := ∀ (u : ℝ) (v : ι → ℝ), 0 < u → Φ (u • v) = u * Φ v

theorem IsHomogeneous.map_zero {Φ : (ι → ℝ) → ℝ} (h : IsHomogeneous Φ) : Φ 0 = 0 := by
  have := h 2 0 two_pos
  rw [smul_zero] at this
  linarith

theorem IsHomogeneous.neg {Φ : (ι → ℝ) → ℝ} (h : IsHomogeneous Φ) : IsHomogeneous fun v => -Φ v :=
  fun u v hu => (congrArg Neg.neg (h u v hu)).trans (mul_neg _ _).symm

theorem isHomogeneous_apply (i : ι) : IsHomogeneous fun v => v i := fun _ _ _ => rfl

theorem isHomogeneous_zero : IsHomogeneous fun _ : ι → ℝ => (0 : ℝ) :=
  fun _ _ _ => (mul_zero _).symm

theorem IsHomogeneous.add {Φ Ψ : (ι → ℝ) → ℝ} (h : IsHomogeneous Φ) (h' : IsHomogeneous Ψ) :
    IsHomogeneous fun v => Φ v + Ψ v := fun u v hu => by
  simp only [h u v hu, h' u v hu, mul_add]

theorem IsHomogeneous.const_mul {Φ : (ι → ℝ) → ℝ} (h : IsHomogeneous Φ) (c : ℝ) :
    IsHomogeneous fun v => c * Φ v := fun u v hu => by
  simp only [h u v hu, mul_left_comm]

theorem IsHomogeneous.sup {Φ Ψ : (ι → ℝ) → ℝ} (h : IsHomogeneous Φ) (h' : IsHomogeneous Ψ) :
    IsHomogeneous fun v => max (Φ v) (Ψ v) := fun u v hu => by
  simp only [h u v hu, h' u v hu, mul_max_of_nonneg _ _ hu.le]

theorem IsHomogeneous.finsetSum {κ : Type*} {s : Finset κ} {Φ : κ → (ι → ℝ) → ℝ}
    (h : ∀ k ∈ s, IsHomogeneous (Φ k)) : IsHomogeneous fun v => ∑ k ∈ s, Φ k v := fun u v hu => by
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => h k hk u v hu

theorem IsHomogeneous.finsetInf' {κ : Type*} {s : Finset κ} (hs : s.Nonempty) {Φ : κ → (ι → ℝ) → ℝ}
    (h : ∀ k ∈ s, IsHomogeneous (Φ k)) : IsHomogeneous fun v => s.inf' hs fun k => Φ k v :=
  fun u v hu => by
    have h1 (x : ℝ) : u * x = OrderIso.mulLeft₀ u hu x := rfl
    simp only
    rw [h1, map_finset_inf']
    exact Finset.inf'_congr _ rfl fun k hk => h k hk u v hu

theorem IsHomogeneous.finsetSup' {κ : Type*} {s : Finset κ} (hs : s.Nonempty)
    {Φ : κ → (ι → ℝ) → ℝ} (h : ∀ k ∈ s, IsHomogeneous (Φ k)) :
    IsHomogeneous fun v => s.sup' hs fun k => Φ k v := fun u v hu => by
  have h1 (x : ℝ) : u * x = OrderIso.mulLeft₀ u hu x := rfl
  simp only
  rw [h1, map_finset_sup']
  exact Finset.sup'_congr _ rfl fun k hk => h k hk u v hu

theorem IsHomogeneous.comp {κ : Type*} {Φ : (κ → ℝ) → ℝ} (h : IsHomogeneous Φ)
    {f : κ → (ι → ℝ) → ℝ} (hf : ∀ k, IsHomogeneous (f k)) :
    IsHomogeneous fun v => Φ fun k => f k v :=
  fun u v hu => by
    simp only
    rw [← h u _ hu]
    exact congrArg Φ (funext fun k => hf k u v hu)

/-- A continuous homogeneous function is bounded by a multiple of the sum of the absolute values of
the coordinates. -/
theorem IsHomogeneous.exists_bound [Fintype ι] {Φ : (ι → ℝ) → ℝ} (h : IsHomogeneous Φ)
    (hΦ : Continuous Φ) : ∃ C, 0 ≤ C ∧ ∀ v, |Φ v| ≤ C * ∑ i, |v i| := by
  have hc : IsCompact {v : ι → ℝ | ∑ i, |v i| = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset fun v hv => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [← show ∑ i, |v i| = 1 from hv]
    exact Finset.single_le_sum (f := fun i => |v i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hΦ.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun v => ?_⟩
  have hu : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rcases hu.eq_or_lt with h0 | h0
  · have hv : v = 0 := funext fun i => abs_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).1 h0.symm i (Finset.mem_univ i))
    rw [hv, h.map_zero]
    simp
  · obtain ⟨u, hu'⟩ : ∃ u, u = ∑ i, |v i| := ⟨_, rfl⟩
    rw [← hu'] at h0 ⊢
    have h1 : v = u • (u⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    have h2 : ∑ i, |(u⁻¹ • v) i| = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h0), ← Finset.mul_sum]
      rw [← hu', inv_mul_cancel₀ h0.ne']
    rw [h1, h _ _ h0, abs_mul, abs_of_pos h0, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC _ h2).trans (le_max_left _ _)) h0.le

/-- A continuous homogeneous function of integrable functions is integrable. -/
theorem IsHomogeneous.integrable_comp [Finite ι] {ν : Measure Ω} {Φ : (ι → ℝ) → ℝ}
    (h : IsHomogeneous Φ) (hΦ : Continuous Φ) {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) ν) :
    Integrable (fun w => Φ fun i => f i w) ν := by
  have := Fintype.ofFinite ι
  obtain ⟨C, -, hC⟩ := h.exists_bound hΦ
  refine ((integrable_finsetSum Finset.univ fun i _ => (hf i).abs).const_mul C).mono'
    (hΦ.comp_aestronglyMeasurable (AEMeasurable.aestronglyMeasurable
      (AEMeasurable.of_eval fun i => (hf i).aemeasurable))) (.of_forall fun w => ?_)
  exact hC _

/-- Two families of vectors whose cone laws agree outside `0` have the same integrals of homogeneous
functions. -/
theorem integral_eq_of_cone_eq {ν : Measure Ω} {ν' : Measure Ω'} [SFinite ν] [SFinite ν']
    {f : Ω → ι → ℝ} {g : Ω' → ι → ℝ} (hf : Measurable f) (hg : Measurable g) {Φ : (ι → ℝ) → ℝ}
    (hΦ : Measurable Φ) (hhom : IsHomogeneous Φ) (hfi : Integrable (fun w => Φ (f w)) ν)
    (hgi : Integrable (fun w => Φ (g w)) ν')
    (h : ∀ A : Set (ι → ℝ), MeasurableSet A → 0 ∉ A →
      cone ν {p | (fun i => f p.1 i / p.2) ∈ A} = cone ν' {p | (fun i => g p.1 i / p.2) ∈ A}) :
    ∫ w, Φ (f w) ∂ν = ∫ w, Φ (g w) ∂ν' := by
  have key {Ψ : (ι → ℝ) → ℝ} (hΨ : Measurable Ψ) (hhom : IsHomogeneous Ψ) :
      ∫⁻ w, ENNReal.ofReal (Ψ (f w)) ∂ν = ∫⁻ w, ENNReal.ofReal (Ψ (g w)) ∂ν' := by
    rw [← cone_setOf_one_le_div ν (f := fun w => Ψ (f w)) (hΨ.comp hf),
      ← cone_setOf_one_le_div ν' (f := fun w => Ψ (g w)) (hΨ.comp hg)]
    have h1 (u : ℝ) (v : ι → ℝ) (hu : 0 < u) : Ψ v / u = Ψ fun i => v i / u := by
      rw [div_eq_inv_mul, ← hhom _ _ (inv_pos.2 hu)]
      congr 1
      funext i
      rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    have h2 := h {v | 1 ≤ Ψ v} (measurableSet_le measurable_const hΨ) (by
      simp only [mem_ofPred_eq, hhom.map_zero]
      norm_num)
    refine Eq.trans ?_ (h2.trans ?_)
    · refine measure_congr ((ae_cone_pos ν).mono fun p hp => ?_)
      change 1 ≤ Ψ (f p.1) / p.2 ↔ 1 ≤ Ψ fun i => f p.1 i / p.2
      rw [h1 _ _ hp]
    · refine measure_congr ((ae_cone_pos ν').mono fun p hp => ?_)
      change 1 ≤ Ψ (fun i => g p.1 i / p.2) ↔ 1 ≤ Ψ (g p.1) / p.2
      rw [h1 _ _ hp]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hgi, key hΦ hhom,
    key (Ψ := fun v => -Φ v) hΦ.neg hhom.neg]

end Homogeneous

/-! ### Minima of positive parts as differences of maxima -/

section Lattice

variable {G : Type*} [CommGroup G]

/-- The functions `χ : G → ℝ` with `χ(xy) = χ(x) + χ(y)`. -/
def IsChar (χ : G → ℝ) : Prop := ∀ x y, χ (x * y) = χ x + χ y

theorem IsChar.map_one {χ : G → ℝ} (h : IsChar χ) : χ 1 = 0 := by
  have := h 1 1
  rw [mul_one] at this
  linarith

theorem IsChar.map_pow {χ : G → ℝ} (h : IsChar χ) (x : G) (n : ℕ) : χ (x ^ n) = n * χ x := by
  induction n with
  | zero => simp [h.map_one]
  | succ n ih =>
    rw [pow_succ, h, ih]
    push_cast
    ring

theorem IsChar.map_zpow {χ : G → ℝ} (h : IsChar χ) (x : G) (n : ℤ) : χ (x ^ n) = n * χ x := by
  have hinv (y : G) : χ y⁻¹ = -χ y := by
    have := h y⁻¹ y
    rw [inv_mul_cancel, h.map_one] at this
    linarith
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, h.map_pow]
    push_cast
    ring
  · rw [zpow_neg, zpow_natCast, hinv, h.map_pow]
    push_cast
    ring

variable [DecidableEq G]

theorem IsChar.sup'_mul {χ : G → ℝ} (h : IsChar χ) {A B : Finset G} (hA : A.Nonempty)
    (hB : B.Nonempty) : (A * B).sup' (hA.mul hB) χ = A.sup' hA χ + B.sup' hB χ := by
  refine le_antisymm (Finset.sup'_le _ _ fun c hc => ?_) ?_
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 hc
    rw [h]
    exact add_le_add (Finset.le_sup' χ ha) (Finset.le_sup' χ hb)
  · obtain ⟨a, ha, ha'⟩ := Finset.exists_mem_eq_sup' hA χ
    obtain ⟨b, hb, hb'⟩ := Finset.exists_mem_eq_sup' hB χ
    rw [ha', hb', ← h]
    exact Finset.le_sup' χ (Finset.mul_mem_mul ha hb)

/-- The minimum of the positive parts of `χ(z)`, for `z` in a finite set `Z`, is a difference of two
maxima of `χ` over finite sets that do not depend on `χ`. -/
theorem exists_inf'_max_eq_sub {Z : Finset G} (hZ : Z.Nonempty) :
    ∃ (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty), ∀ χ : G → ℝ, IsChar χ →
      Z.inf' hZ (fun z => max (χ z) 0) = A.sup' hA χ - B.sup' hB χ := by
  induction hZ using Finset.Nonempty.cons_induction with
  | singleton z =>
    refine ⟨{z, 1}, {1}, by simp, by simp, fun χ hχ => ?_⟩
    rw [Finset.inf'_singleton, Finset.sup'_singleton, hχ.map_one, sub_zero,
      Finset.sup'_insert (by simp), Finset.sup'_singleton, hχ.map_one]
  | cons z Z hz hZ ih =>
    obtain ⟨A, B, hA, hB, h⟩ := ih
    obtain ⟨C, hC⟩ : ∃ C : Finset G, C = {z, 1} := ⟨_, rfl⟩
    have hC' : C.Nonempty := by simp [hC]
    refine ⟨C * A, C * B ∪ A, hC'.mul hA, by simp [hA], fun χ hχ => ?_⟩
    have h1 : C.sup' hC' χ = max (χ z) 0 := by
      subst hC
      rw [Finset.sup'_insert (by simp), Finset.sup'_singleton, hχ.map_one]
    rw [Finset.inf'_cons hZ, h χ hχ, Finset.sup'_union (hC'.mul hB) hA, hχ.sup'_mul hC' hA,
      hχ.sup'_mul hC' hB, h1]
    generalize max (χ z) 0 = x
    rcases le_total x (A.sup' hA χ - B.sup' hB χ) with h2 | h2
    · rw [inf_eq_left.2 h2, sup_eq_right.2 (by linarith)]
      ring
    · rw [inf_eq_right.2 h2, sup_eq_left.2 (by linarith)]
      ring

end Lattice

/-! ### The theorem -/

section Uniqueness

variable {G : Type*} [CommGroup G]

/-- A finite intersection of half-spaces `{v | 1 ≤ q v(g)}` in the space of all functions on `G`,
where `q` is a rational number. -/
def halfSpaces (Y : Finset (G × ℚ)) : Set (G → ℝ) := {v | ∀ y ∈ Y, 1 ≤ (y.2 : ℝ) * v y.1}

variable (G) in
/-- The set of all nonempty finite intersections of half-spaces. -/
def halfSpaceSystem : Set (Set (G → ℝ)) := {s | ∃ Y : Finset (G × ℚ), Y.Nonempty ∧ halfSpaces Y = s}

omit [CommGroup G] in
theorem isPiSystem_halfSpaceSystem : IsPiSystem (halfSpaceSystem G) := by
  classical
  rintro _ ⟨Y, hY, rfl⟩ _ ⟨Z, -, rfl⟩ -
  refine ⟨Y ∪ Z, hY.mono Finset.subset_union_left, ?_⟩
  ext v
  simp only [halfSpaces, mem_ofPred_eq, mem_inter_iff, Finset.mem_union, or_imp, forall_and]

omit [CommGroup G] in
theorem measurableSet_halfSpaces (Y : Finset (G × ℚ)) : MeasurableSet (halfSpaces Y) := by
  have : halfSpaces Y = ⋂ y ∈ Y, {v : G → ℝ | 1 ≤ (y.2 : ℝ) * v y.1} := by
    ext v
    simp [halfSpaces]
  rw [this]
  exact Finset.measurableSet_biInter _ fun y _ =>
    measurableSet_le measurable_const (measurable_const.mul (measurable_pi_apply _))

omit [CommGroup G] in
theorem generateFrom_halfSpaceSystem :
    (MeasurableSpace.pi : MeasurableSpace (G → ℝ)) =
      MeasurableSpace.generateFrom (halfSpaceSystem G) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine iSup_le fun g => ?_
    rw [← measurable_iff_comap_le]
    let _ := MeasurableSpace.generateFrom (halfSpaceSystem G)
    have key (q : ℚ) : MeasurableSet {v : G → ℝ | 1 ≤ (q : ℝ) * v g} :=
      MeasurableSpace.measurableSet_generateFrom ⟨{(g, q)}, by simp, by ext v; simp [halfSpaces]⟩
    refine measurable_of_Ici fun a => ?_
    rcases lt_or_ge 0 a with ha | ha
    · have : (fun v : G → ℝ => v g) ⁻¹' Ici a =
          ⋂ q : ℚ, ⋂ _ : 0 < q ∧ (q : ℝ) < a, {v : G → ℝ | 1 ≤ ((q⁻¹ : ℚ) : ℝ) * v g} := by
        ext v
        simp only [mem_preimage, mem_Ici, mem_iInter, mem_ofPred_eq, and_imp, Rat.cast_inv]
        constructor
        · intro h q hq hqa
          have hq' : (0 : ℝ) < q := by exact_mod_cast hq
          rw [inv_mul_eq_div, le_div_iff₀ hq', one_mul]
          linarith
        · intro h
          by_contra! hv
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hv ha)
          have hq' : (0 : ℝ) < q := (le_max_right _ _).trans_lt hq1
          have h1 := h q (by exact_mod_cast hq') hq2
          rw [inv_mul_eq_div, le_div_iff₀ hq', one_mul] at h1
          linarith [le_max_left (v g) 0]
      rw [this]
      exact .iInter fun q => .iInter fun _ => key _
    · have : ((fun v : G → ℝ => v g) ⁻¹' Ici a)ᶜ =
          ⋃ q : ℚ, ⋃ _ : (q : ℝ) < a, {v : G → ℝ | 1 ≤ ((q⁻¹ : ℚ) : ℝ) * v g} := by
        ext v
        simp only [mem_compl_iff, mem_preimage, mem_Ici, not_le, mem_iUnion, mem_ofPred_eq,
          Rat.cast_inv, exists_prop]
        constructor
        · intro h
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
          refine ⟨q, hq2, ?_⟩
          rw [inv_mul_eq_div, one_le_div_of_neg (by linarith)]
          exact hq1.le
        · rintro ⟨q, hq, h⟩
          rw [inv_mul_eq_div, one_le_div_of_neg (by linarith)] at h
          linarith
      rw [← MeasurableSet.compl_iff, this]
      exact .iUnion fun q => .iUnion fun _ => key _
  · rintro _ ⟨Y, -, rfl⟩
    exact measurableSet_halfSpaces Y

/-- A family of additive characters that is measurable and integrable. -/
structure IsFamily (ν : Measure Ω) (χ : Ω → G → ℝ) : Prop where
  isChar : ∀ w, IsChar (χ w)
  measurable : ∀ g, Measurable fun w => χ w g
  integrable : ∀ g, Integrable (fun w => χ w g) ν

theorem IsFamily.integrable_sup' {ν : Measure Ω} {χ : Ω → G → ℝ} (h : IsFamily ν χ)
    {A : Finset G} (hA : A.Nonempty) : Integrable (fun w => A.sup' hA (χ w)) ν := by
  have := Finset.sup'_induction (s := A) hA (fun g w => χ w g) (p := fun f => Integrable f ν)
    (fun f hf g hg => hf.sup hg) fun g _ => h.integrable g
  refine this.congr (.of_forall fun w => ?_)
  exact Finset.sup'_apply hA _ w

/-- The maps into the space of functions whose laws are compared. -/
noncomputable def toFunctions (χ : Ω → G → ℝ) (p : Ω × ℝ) : G → ℝ := fun g => χ p.1 g / p.2

theorem IsFamily.measurable_toFunctions {ν : Measure Ω} {χ : Ω → G → ℝ} (h : IsFamily ν χ) :
    Measurable (toFunctions χ) :=
  Measurable.of_eval fun g => ((h.measurable g).comp measurable_fst).div measurable_snd

variable {ν : Measure Ω} {ν' : Measure Ω'} [SFinite ν] [SFinite ν'] {χ : Ω → G → ℝ}
  {χ' : Ω' → G → ℝ}

/-- The hypothesis of the theorem: the two families have the same integrals of maxima. -/
def SameMaxima (ν : Measure Ω) (ν' : Measure Ω') (χ : Ω → G → ℝ) (χ' : Ω' → G → ℝ) : Prop :=
  ∀ (A : Finset G) (hA : A.Nonempty), ∫ w, A.sup' hA (χ w) ∂ν = ∫ w, A.sup' hA (χ' w) ∂ν'

omit [SFinite ν] in
theorem lintegral_inf'_eq_ofReal (h : IsFamily ν χ) {Z A B : Finset G} (hZ : Z.Nonempty)
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : ∀ χ : G → ℝ, IsChar χ →
      Z.inf' hZ (fun z => max (χ z) 0) = A.sup' hA χ - B.sup' hB χ) :
    ∫⁻ w, ENNReal.ofReal (Z.inf' hZ (χ w)) ∂ν =
      ENNReal.ofReal (∫ w, A.sup' hA (χ w) ∂ν - ∫ w, B.sup' hB (χ w) ∂ν) := by
  have h1 (w : Ω) : ENNReal.ofReal (Z.inf' hZ (χ w)) =
      ENNReal.ofReal (A.sup' hA (χ w) - B.sup' hB (χ w)) := by
    rw [← hAB _ (h.isChar w), ← Finset.inf'_sup_distrib_right, ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_eq_left zero_le]
  have h2 (w : Ω) : 0 ≤ A.sup' hA (χ w) - B.sup' hB (χ w) := by
    rw [← hAB _ (h.isChar w)]
    exact Finset.le_inf' _ _ fun z _ => le_max_right _ _
  rw [lintegral_congr h1, ← integral_sub (h.integrable_sup' hA) (h.integrable_sup' hB)]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((h.integrable_sup' hA).sub (h.integrable_sup' hB)) (.of_forall h2)).symm

omit [SFinite ν] [SFinite ν'] in
theorem lintegral_inf'_eq (h : IsFamily ν χ) (h' : IsFamily ν' χ') (hs : SameMaxima ν ν' χ χ')
    {Z : Finset G} (hZ : Z.Nonempty) : ∫⁻ w, ENNReal.ofReal (Z.inf' hZ (χ w)) ∂ν =
      ∫⁻ w, ENNReal.ofReal (Z.inf' hZ (χ' w)) ∂ν' := by
  classical
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_inf'_max_eq_sub hZ
  rw [lintegral_inf'_eq_ofReal h hZ hA hB hAB, lintegral_inf'_eq_ofReal h' hZ hA hB hAB, hs A hA,
    hs B hB]

omit [CommGroup G] in
/-- Finitely many rational numbers have a common denominator. -/
theorem exists_common_denominator (Y : Finset (G × ℚ)) :
    ∃ N : ℕ, 0 < N ∧ ∀ y ∈ Y, ∃ n : ℤ, (y.2 : ℝ) = n / N := by
  refine ⟨∏ y ∈ Y, y.2.den, Finset.prod_pos fun y _ => y.2.den_pos, fun y hy => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun y : G × ℚ => y.2.den) hy
  have h1 : (y.2.den : ℝ) ≠ 0 := by exact_mod_cast y.2.den_ne_zero
  have h2 : (k : ℝ) ≠ 0 := by
    have : 0 < ∏ y ∈ Y, y.2.den := Finset.prod_pos fun y _ => y.2.den_pos
    rw [hk] at this
    exact_mod_cast (Nat.pos_of_mul_pos_left this).ne'
  refine ⟨y.2.num * k, ?_⟩
  rw [hk, Rat.cast_def]
  push_cast
  field_simp

theorem cone_preimage_halfSpaces [DecidableEq G] (h : IsFamily ν χ) {Y : Finset (G × ℚ)}
    (hY : Y.Nonempty) {N : ℕ} (hN : 0 < N) {n : G × ℚ → ℤ} (hn : ∀ y ∈ Y, (y.2 : ℝ) = n y / N) :
    cone ν (toFunctions χ ⁻¹' halfSpaces Y) = ENNReal.ofReal (N : ℝ)⁻¹ *
      ∫⁻ w, ENNReal.ofReal ((Y.image fun y => y.1 ^ n y).inf' (hY.image _) (χ w)) ∂ν := by
  let f (w : Ω) : ℝ := (N : ℝ)⁻¹ * (Y.image fun y => y.1 ^ n y).inf' (hY.image _) (χ w)
  have hf (w : Ω) : f w = Y.inf' hY fun y => (y.2 : ℝ) * χ w y.1 := by
    have h1 (x : ℝ) : (N : ℝ)⁻¹ * x = (OrderIso.mulLeft₀ (N : ℝ)⁻¹ (by positivity)) x := rfl
    change (N : ℝ)⁻¹ * _ = _
    rw [Finset.inf'_image, h1, map_finset_inf']
    refine Finset.inf'_congr _ rfl fun y hy => ?_
    change (N : ℝ)⁻¹ * χ w (y.1 ^ n y) = _
    rw [(h.isChar w).map_zpow, hn y hy]
    ring
  have hfm : Measurable f := by
    have h1 := Finset.inf'_induction (hY.image fun y => y.1 ^ n y) (fun g w => χ w g)
      (p := fun f => Measurable f) (fun f hf g hg => hf.inf hg) fun g _ => h.measurable g
    refine measurable_const.mul ?_
    convert h1 using 1
    exact funext fun w => (Finset.inf'_apply (hY.image _) (fun g w => χ w g) w).symm
  have h2 : cone ν (toFunctions χ ⁻¹' halfSpaces Y) = cone ν {p | 1 ≤ f p.1 / p.2} := by
    refine measure_congr ((ae_cone_pos ν).mono fun p hp => ?_)
    change (∀ y ∈ Y, 1 ≤ (y.2 : ℝ) * (χ p.1 y.1 / p.2)) ↔ 1 ≤ f p.1 / p.2
    rw [le_div_iff₀ hp, hf, Finset.le_inf'_iff]
    refine forall₂_congr fun y _ => ?_
    rw [← mul_div_assoc, le_div_iff₀ hp]
  rw [h2, cone_setOf_one_le_div ν hfm, ← lintegral_const_mul']
  · refine lintegral_congr fun w => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
  · exact ENNReal.ofReal_ne_top

theorem cone_preimage_halfSpaces_eq (h : IsFamily ν χ) (h' : IsFamily ν' χ')
    (hs : SameMaxima ν ν' χ χ') {Y : Finset (G × ℚ)} (hY : Y.Nonempty) :
    cone ν (toFunctions χ ⁻¹' halfSpaces Y) = cone ν' (toFunctions χ' ⁻¹' halfSpaces Y) := by
  classical
  obtain ⟨N, hN, hn⟩ := exists_common_denominator Y
  choose! n hn using hn
  rw [cone_preimage_halfSpaces h hY hN hn, cone_preimage_halfSpaces h' hY hN hn,
    lintegral_inf'_eq h h' hs]

omit [CommGroup G] in
/-- The half-spaces cover the complement of `0`. -/
theorem iUnion_halfSpaces_singleton :
    ⋃ y : G × ℚ, halfSpaces {y} = ({0}ᶜ : Set (G → ℝ)) := by
  ext v
  simp only [halfSpaces, Finset.mem_singleton, forall_eq, mem_iUnion, mem_ofPred_eq, mem_compl_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨y, hy⟩ rfl
    norm_num at hy
  · intro hv
    obtain ⟨g, hg⟩ := Function.ne_iff.1 hv
    rcases lt_or_gt_of_ne hg with h | h
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      refine ⟨(g, q⁻¹), ?_⟩
      have hq : (q : ℝ) < 0 := by simpa using hq2
      change 1 ≤ ((q⁻¹ : ℚ) : ℝ) * v g
      rw [Rat.cast_inv, inv_mul_eq_div, one_le_div_of_neg hq]
      exact hq1.le
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      refine ⟨(g, q⁻¹), ?_⟩
      have hq : 0 < (q : ℝ) := by simpa using hq1
      change 1 ≤ ((q⁻¹ : ℚ) : ℝ) * v g
      rw [Rat.cast_inv, inv_mul_eq_div, one_le_div hq]
      exact hq2.le

/-- **The uniqueness theorem.** Let two measurable and integrable families of additive characters of
a countable commutative group `G` have the same integrals of maxima over the finite subsets of `G`.
Then for every measurable set `A` of functions on `G` that does not contain `0`, the sets of all
`(w, u)` with `χ_w / u ∈ A` have the same measure for the two families. -/
theorem cone_preimage_eq [Countable G] (h : IsFamily ν χ) (h' : IsFamily ν' χ')
    (hs : SameMaxima ν ν' χ χ') {A : Set (G → ℝ)} (hA : MeasurableSet A) (h0 : 0 ∉ A) :
    cone ν (toFunctions χ ⁻¹' A) = cone ν' (toFunctions χ' ⁻¹' A) := by
  classical
  let μ := (cone ν).map (toFunctions χ)
  let μ' := (cone ν').map (toFunctions χ')
  have hμ {B : Set (G → ℝ)} (hB : MeasurableSet B) : μ B = cone ν (toFunctions χ ⁻¹' B) :=
    Measure.map_apply h.measurable_toFunctions hB
  have hμ' {B : Set (G → ℝ)} (hB : MeasurableSet B) : μ' B = cone ν' (toFunctions χ' ⁻¹' B) :=
    Measure.map_apply h'.measurable_toFunctions hB
  have hY {Y : Finset (G × ℚ)} (hY : Y.Nonempty) : μ (halfSpaces Y) = μ' (halfSpaces Y) := by
    rw [hμ (measurableSet_halfSpaces Y), hμ' (measurableSet_halfSpaces Y),
      cone_preimage_halfSpaces_eq h h' hs hY]
  have hfin (y : G × ℚ) : μ (halfSpaces {y}) ≠ ∞ := by
    obtain ⟨N, hN, hn⟩ := exists_common_denominator {y}
    choose! n hn using hn
    rw [hμ (measurableSet_halfSpaces _), cone_preimage_halfSpaces h (by simp) hN hn]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    simp only [Finset.image_singleton, Finset.inf'_singleton]
    exact ((lintegral_mono fun w => Real.ofReal_le_eNorm _).trans_lt
      (h.integrable (y.1 ^ n y)).hasFiniteIntegral).ne
  have hres (y : G × ℚ) : μ.restrict (halfSpaces {y}) = μ'.restrict (halfSpaces {y}) := by
    have : IsFiniteMeasure (μ.restrict (halfSpaces {y})) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (hfin y).lt_top⟩
    refine ext_of_generate_finite (halfSpaceSystem G) generateFrom_halfSpaceSystem
      isPiSystem_halfSpaceSystem ?_ ?_
    · rintro _ ⟨Y, -, rfl⟩
      rw [Measure.restrict_apply (measurableSet_halfSpaces Y),
        Measure.restrict_apply (measurableSet_halfSpaces Y)]
      have : halfSpaces Y ∩ halfSpaces {y} = halfSpaces (Y ∪ {y}) := by
        ext v
        simp only [halfSpaces, mem_ofPred_eq, mem_inter_iff, Finset.mem_union, or_imp, forall_and]
      rw [this, hY (by simp)]
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, hY (by simp)]
  have hall := (Measure.restrict_iUnion_congr (s := fun y : G × ℚ => halfSpaces {y})).2 hres
  rw [iUnion_halfSpaces_singleton] at hall
  have hA' : A ∩ {0}ᶜ = A := inter_eq_left.2 fun v hv h => h0 (h ▸ hv)
  have h1 := congrArg (fun m => m A) hall
  simp only [Measure.restrict_apply hA, hA'] at h1
  rw [← hμ hA, ← hμ' hA, h1]

end Uniqueness

end ConeLaw
