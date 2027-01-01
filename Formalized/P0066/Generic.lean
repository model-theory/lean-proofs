module

public import Formalized.Common.OMinimalReal
public import Formalized.P0066.Cocycle
public import Formalized.P0066.Dist
public import Formalized.P0066.Family
public import Formalized.P0066.Interpolation
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.ModelTheory.Encoding
public import Mathlib.Probability.ProductMeasure

/-!
# P0066: the choice of the coefficients

We choose the coefficients `a` at random, independently and uniformly in the unit interval. Let `g`
be a family of functions of weight `k` in one variable. We prove that, almost surely, `g a` is not
the distance to the point `T a` (`ae_ne_dst`). Indeed, the gradient of `T a` in the first `m`
coefficients is the vector `tau m`, which does not belong to `W k m` if `m` is large.

There are only countably many formulas. If each of them defines a set whose distance function has
some weight, then for almost all `a` no formula defines `{T a}`. So there is such a sequence `a`
(`exists_forall_sat_ne`).
-/

@[expose] public section

namespace P0066

open Set Filter Topology MeasureTheory Real.OMinimalStructure

/-! ### The product measure -/

/-- The product measure on the sequences of numbers in the unit interval. -/
noncomputable def seqMeasure : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ ↦ volume

instance : IsProbabilityMeasure seqMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ ↦ volume))

/-- The sequence that begins with `p` and continues with `ω`. -/
def mixI {m : ℕ} (ω : ℕ → unitInterval) (p : Fin m → unitInterval) : ℕ → unitInterval :=
  fun j ↦ if h : j < m then p ⟨j, h⟩ else ω j

theorem coe_mixI {m : ℕ} (ω : ℕ → unitInterval) (p : Fin m → unitInterval) :
    (fun j ↦ (mixI ω p j : ℝ)) = mix (fun i ↦ (p i : ℝ)) fun j ↦ (ω j : ℝ) := by
  ext j
  unfold mixI mix
  split_ifs <;> rfl

/-- If we choose a sequence and `m` numbers at random and replace the first `m` terms of the
sequence by these numbers, we get a random sequence. -/
theorem measurePreserving_mixI (m : ℕ) :
    MeasurePreserving (fun q : (ℕ → unitInterval) × (Fin m → unitInterval) ↦ mixI q.1 q.2)
      (seqMeasure.prod volume) seqMeasure := by
  classical
  have hm : Measurable fun q : (ℕ → unitInterval) × (Fin m → unitInterval) ↦ mixI q.1 q.2 := by
    refine measurable_pi_iff.2 fun j ↦ ?_
    by_cases h : j < m
    · simp only [mixI, h, dite_true]
      fun_prop
    · simp only [mixI, h, dite_false]
      fun_prop
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht ↦ ?_⟩
  have hpre : (fun q : (ℕ → unitInterval) × (Fin m → unitInterval) ↦ mixI q.1 q.2) ⁻¹' Set.pi s t =
      Set.pi (s.filter (m ≤ ·) : Finset ℕ) t ×ˢ
        Set.pi univ fun i : Fin m ↦ if (i : ℕ) ∈ s then t i else univ := by
    ext ⟨ω, p⟩
    constructor
    · intro h
      refine ⟨fun j hj ↦ ?_, fun i _ ↦ ?_⟩
      · obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
        simpa [mixI, not_lt.2 hj2] using h j hj1
      · by_cases hi : (i : ℕ) ∈ s
        · simpa [mixI, hi] using h i hi
        · simp [hi]
    · rintro ⟨h1, h2⟩ j hj
      by_cases hjm : j < m
      · simpa [mixI, hjm, Finset.mem_coe.1 hj] using h2 ⟨j, hjm⟩ trivial
      · simpa [mixI, hjm] using h1 j (Finset.mem_filter.2 ⟨hj, not_lt.1 hjm⟩)
  have hprod : ∏ i : Fin m, (volume : Measure unitInterval) (if (i : ℕ) ∈ s then t i else univ) =
      ∏ j ∈ s with ¬ m ≤ j, (volume : Measure unitInterval) (t j) := by
    have h1 : ∀ i : Fin m, (volume : Measure unitInterval) (if (i : ℕ) ∈ s then t i else univ) =
        if (i : ℕ) ∈ s then (volume : Measure unitInterval) (t i) else 1 := by
      intro i; split_ifs <;> simp
    simp_rw [h1]
    rw [Fin.prod_univ_eq_prod_range (fun j ↦ if j ∈ s then
      (volume : Measure unitInterval) (t j) else 1) m, ← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext j
    simp [and_comm]
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht), hpre, Measure.prod_prod,
    seqMeasure, Measure.infinitePi_pi _ fun i hi ↦ ht i (Finset.mem_filter.1 hi).1, volume_pi,
    Measure.pi_pi, hprod, Finset.prod_filter_mul_prod_filter_not]

theorem quasiMeasurePreserving_coe (m : ℕ) :
    QuasiMeasurePreserving (fun (p : Fin m → unitInterval) i ↦ (p i : ℝ)) volume volume := by
  have h := measurePreserving_pi (fun _ : Fin m ↦ (volume : Measure unitInterval))
    (fun _ ↦ volume.restrict unitInterval) fun _ ↦ unitInterval.measurePreserving_subtypeVal
  rw [← Measure.restrict_pi_pi] at h
  exact h.quasiMeasurePreserving.mono_right
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-! ### The distance to the point `T a` -/

section

variable {m : ℕ}

theorem splitLeft_snoc (p : Fin m → ℝ) (y : ℝ) :
    splitLeft (p := m) (n := 1) (Fin.snoc p y : Fin (m + 1) → ℝ) = p :=
  funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) y p i

theorem splitRight_snoc (p : Fin m → ℝ) (y : ℝ) :
    splitRight (p := m) (n := 1) (Fin.snoc p y : Fin (m + 1) → ℝ) = fun _ ↦ y := by
  ext i
  rw [Subsingleton.elim i 0]
  exact Fin.snoc_last (α := fun _ ↦ ℝ) y p

theorem dst_singleton_const (c y : ℝ) :
    dst {(fun _ ↦ c : Fin 1 → ℝ)} (fun _ ↦ y) = min |y - c| 1 := by
  rw [dst_singleton, dist_pi_const, Real.dist_eq]

theorem eq_dst_singleton_iff {g : (Fin 1 → ℝ) → ℝ} {c : ℝ} :
    g = dst {fun _ ↦ c} ↔ ∀ y : ℝ, g (fun _ ↦ y) = min |y - c| 1 := by
  constructor
  · rintro rfl y
    exact dst_singleton_const c y
  · intro h
    ext w
    have : w = fun _ ↦ w 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
    rw [this, h, dst_singleton_const]

variable {D : Real.OMinimalStructure}
  (hexp : D.IsDefinableFun univ fun x : Fin 1 → ℝ ↦ Real.exp (x 0))
  (han : ∀ c : Seq, Bdd c → D.IsDefinableFun {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}
    fun x ↦ ∑' j, c j * (4⁻¹ : ℝ) ^ j * x 0 ^ j)

include hexp han

/-- Let `g` have weight `k`, and suppose that `tau m` does not belong to `W k m`. If we fix all
coefficients but the first `m`, then `g a` is the distance to the point `T a` only for a null set of
the first `m` coefficients. -/
theorem volume_setOf_eq_dst_eq_zero {k : ℕ} (hm : tau m ∉ W k m) {g : Seq → (Fin 1 → ℝ) → ℝ}
    (hg : Wt D k g) {b : Seq} (hb : Bdd b) :
    volume {p : Fin m → ℝ | g (mix p b) = dst {fun _ ↦ T (mix p b)}} = 0 := by
  by_contra hne
  have hS : D.IsDefinable {p : Fin m → ℝ | g (mix p b) = dst {fun _ ↦ T (mix p b)}} := by
    have h1 := hg.udef m b hb
    have h2 : D.IsDefinableFun univ fun z : Fin (m + 1) → ℝ ↦ T (mix (splitLeft z) b) :=
      uDefFun_T hexp han (d := 1) m b hb
    have h3 : D.IsDefinableFun univ fun z : Fin (m + 1) → ℝ ↦
        min |z (Fin.last m) - T (mix (splitLeft z) b)| 1 :=
      ((isDefinableFun_apply D _).sub h2).abs.inf (isDefinableFun_const D _ 1)
    refine (isDefinable_setOf_eq h1 h3).forall_snoc.of_eq ?_
    ext p
    simp only [mem_ofPred_eq, eq_dst_singleton_iff, Fin.snoc_last, splitLeft_snoc, splitRight_snoc]
  obtain ⟨c, d, hcd, hsub⟩ := hS.exists_openBox_subset hne
  -- an open set on which `g` is the distance to `T a`, without absolute value and minimum
  have hTc : Continuous fun p : Fin m → ℝ ↦ T (mix p b) := by
    rw [funext fun p : Fin m → ℝ ↦ T_mix p hb]
    fun_prop
  let V : Set (Fin (m + 1) → ℝ) := {z | splitLeft (p := m) (n := 1) z ∈ Real.OpenBox c d ∧
    T (mix (splitLeft (p := m) (n := 1) z) b) < z (Fin.last m) ∧
      z (Fin.last m) < T (mix (splitLeft (p := m) (n := 1) z) b) + 1}
  have hl : Continuous fun z : Fin (m + 1) → ℝ ↦ splitLeft (p := m) (n := 1) z :=
    continuous_pi fun i ↦ continuous_apply _
  have hVo : IsOpen V := by
    refine ((Real.isOpen_openBox c d).preimage hl).inter ((isOpen_lt (hTc.comp hl) ?_).inter
      (isOpen_lt ?_ ((hTc.comp hl).add continuous_const)))
    all_goals exact continuous_apply _
  have hVne : V.Nonempty := by
    obtain ⟨p, hp⟩ := Real.openBox_nonempty_iff.2 hcd
    refine ⟨Fin.snoc p (T (mix p b) + 1 / 2), ?_⟩
    simp only [V, mem_ofPred_eq, splitLeft_snoc, Fin.snoc_last]
    exact ⟨hp, by linarith, by linarith⟩
  have hVg : ∀ z ∈ V, g (mix (splitLeft (p := m) (n := 1) z) b) (splitRight z) =
      z (Fin.last m) - T (mix (splitLeft (p := m) (n := 1) z) b) := by
    rintro z ⟨h1, h2, h3⟩
    have h4 := eq_dst_singleton_iff.1 (hsub h1) (z (Fin.last m))
    have h5 : (splitRight (p := m) (n := 1) z) = fun _ ↦ z (Fin.last m) := by
      ext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [h5, h4, abs_of_pos (by linarith), min_eq_left (by linarith)]
  obtain ⟨z, hzV, hzW⟩ : ∃ z ∈ V, pgrad m g b z ∈ W k m := by
    by_contra! hcon
    exact (hVo.measure_pos volume hVne).ne'
      (measure_mono_null (fun z hz ↦ hcon z hz) (ae_iff.1 (hg.wt m b hb)))
  -- the gradient of `g` at a point of `V` is `-tau m`
  have hgrad : pgrad m g b z = -tau m := by
    ext i
    have hc : Continuous fun t ↦ Function.update z (Fin.castAdd 1 i) t :=
      continuous_const.update _ continuous_id
    have h1 : ∀ᶠ t in 𝓝 (z (Fin.castAdd 1 i)), Function.update z (Fin.castAdd 1 i) t ∈ V :=
      hc.continuousAt.eventually_mem (hVo.mem_nhds (by simpa using hzV))
    have h2 : ∀ t, splitLeft (p := m) (n := 1) (Function.update z (Fin.castAdd 1 i) t) =
        Function.update (splitLeft z) i t := by
      intro t
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp [splitLeft]
      · have hj' : Fin.castAdd 1 j ≠ Fin.castAdd 1 i := fun h ↦ hj (Fin.castAdd_injective m 1 h)
        simp [splitLeft, hj, hj']
    have h3 : ∀ t, Function.update z (Fin.castAdd 1 i) t (Fin.last m) = z (Fin.last m) := fun t ↦
      Function.update_of_ne (Fin.castSucc_lt_last i).ne' _ _
    have h4 : HasDerivAt (fun t ↦ z (Fin.last m) - T (mix (Function.update (splitLeft z) i t) b))
        (-tau m i) (z (Fin.castAdd 1 i)) := by
      simpa using (hasDerivAt_T_mix (splitLeft z) hb i (z (Fin.castAdd 1 i))).const_sub
        (z (Fin.last m))
    refine HasDerivAt.deriv (h4.congr_of_eventuallyEq ?_)
    filter_upwards [h1] with t ht
    rw [hVg _ ht, h2, h3]
  rw [hgrad] at hzW
  exact hm (by simpa using neg_mem_W hzW)

/-- Let `g` be a family of functions of weight `k`. For almost all sequences `a` of numbers in the
unit interval, `g a` is not the distance to the point `T a`. -/
theorem ae_ne_dst {k : ℕ} {g : Seq → (Fin 1 → ℝ) → ℝ} (hg : Wt D k g) :
    ∀ᵐ ω ∂seqMeasure, g (fun j ↦ (ω j : ℝ)) ≠ dst {fun _ ↦ T fun j ↦ (ω j : ℝ)} := by
  obtain ⟨m, hm⟩ := exists_tau_notMem k
  let N : Set (ℕ → unitInterval) := {ω | ∀ q : ℚ, g (fun j ↦ (ω j : ℝ)) (fun _ ↦ (q : ℝ)) =
    min |(q : ℝ) - T fun j ↦ (ω j : ℝ)| 1}
  have hNm : MeasurableSet N := by
    have h1 : N = ⋂ q : ℚ, {ω | g (fun j ↦ (ω j : ℝ)) (fun _ ↦ (q : ℝ)) =
        min |(q : ℝ) - T fun j ↦ (ω j : ℝ)| 1} := by ext ω; simp [N]
    rw [h1]
    refine MeasurableSet.iInter fun q ↦ measurableSet_eq_fun (hg.meas _) ?_
    exact ((measurable_T.const_sub _).norm).min measurable_const
  have hN : ∀ ω, ω ∈ N ↔ g (fun j ↦ (ω j : ℝ)) = dst {fun _ ↦ T fun j ↦ (ω j : ℝ)} := by
    intro ω
    rw [eq_dst_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h q ↦ h q⟩
    have h1 : Continuous fun y : ℝ ↦ g (fun j ↦ (ω j : ℝ)) (fun _ ↦ y) :=
      (hg.cont _ (bdd_unitInterval ω)).comp (by fun_prop)
    have h2 : Continuous fun y : ℝ ↦ min |y - T fun j ↦ (ω j : ℝ)| 1 := by fun_prop
    exact congrFun (Rat.denseRange_cast.equalizer h1 h2 (funext h))
  have h0 : seqMeasure N = 0 := by
    rw [← (measurePreserving_mixI m).measure_preimage hNm.nullMeasurableSet,
      Measure.measure_prod_null ((measurePreserving_mixI m).measurable hNm)]
    refine Eventually.of_forall fun ω ↦ ?_
    refine measure_mono_null (fun p hp ↦ ?_) ((quasiMeasurePreserving_coe m).preimage_null
      (volume_setOf_eq_dst_eq_zero hexp han hm hg (bdd_unitInterval ω)))
    have h1 := (hN _).1 hp
    simp only [coe_mixI] at h1
    exact h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω h using hω ((hN ω).2 h)

/-- **The choice of the coefficients.** Suppose that, for every formula `φ` in one variable, the
distances to the sets defined by `φ` form a family of some weight. Then there is a bounded sequence
`a` such that no formula without parameters defines the number `T a` in the structure `str a`. -/
theorem exists_forall_sat_ne
    (h : ∀ φ : Lc.BoundedFormula Empty 1, ∃ k, Wt D k fun a ↦ dst (Sat a φ)) :
    ∃ a : Seq, Bdd a ∧ ∀ φ : Lc.BoundedFormula Empty 1, Sat a φ ≠ {w | w 0 = T a} := by
  have hc : Countable (Lc.BoundedFormula Empty 1) :=
    Function.Injective.countable (β := Σ n, Lc.BoundedFormula Empty n)
      (f := fun φ ↦ ⟨1, φ⟩) sigma_mk_injective
  have h1 : ∀ᵐ ω ∂seqMeasure, ∀ φ : Lc.BoundedFormula Empty 1,
      dst (Sat (fun j ↦ (ω j : ℝ)) φ) ≠ dst {fun _ ↦ T fun j ↦ (ω j : ℝ)} :=
    ae_all_iff.2 fun φ ↦ by
      obtain ⟨k, hk⟩ := h φ
      exact ae_ne_dst hexp han hk
  obtain ⟨ω, hω⟩ := h1.exists
  refine ⟨fun j ↦ (ω j : ℝ), bdd_unitInterval ω, fun φ hφ ↦ hω φ ?_⟩
  rw [hφ]
  congr 1
  ext w
  rw [mem_ofPred_eq, mem_singleton_iff, funext_iff]
  exact ⟨fun h i ↦ by rw [Subsingleton.elim i 0]; exact h, fun h ↦ h 0⟩

end

end P0066
