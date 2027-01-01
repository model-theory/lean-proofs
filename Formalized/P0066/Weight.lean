module

public import Formalized.Common.OMinimalDefinableFun
public import Formalized.P0066.Dist
public import Formalized.P0066.Family
public import Formalized.P0066.LimMin

/-!
# P0066: rules for families of weight `k`

A family of functions `h a` has weight `k` if almost all its gradients in the first `m` coefficients
are in the cone `W k m`, for every `m` (`P0066.Wt`). A family of closed sets `X a` has weight `k` if
the functions `dst (X a)` have weight `k` (`P0066.CFam`). In this file we show that many operations
lead from families of some weight to families of some weight. The new weight depends on the old
weights and on the number of the variables, but not on `m`. Its exact value is not important.

## Functions

* `Wt.const`: a continuous definable function that does not depend on the coefficients.
* `Wt.add`, `Wt.sub`, `Wt.const_mul`, `Wt.sq`, `Wt.max`, `Wt.min`: sums, multiples, squares, and the
  maximum and the minimum of two functions.
* `Wt.comp_injective`: the substitution of different variables. It is not allowed to substitute the
  same variable twice, because the definition of the weight says nothing about the gradients at the
  points of a null set such as the diagonal.
* `Wt.of_tendsto`: limits for `t → 0`, if the functions are definable also as functions of `t`.
* `Wt.of_isLeast_snoc`, `Wt.of_isLeast_append`: the minimum over the last variable and over the last
  `n` variables. The weight is multiplied by `2` for each variable.

## Closed sets

* `CFam.of_zero`: the zero sets of functions `h a ≥ 0`. The distance to such a set is the limit of
  the functions `min_{w'} (|w' - w| + h a w' / t)` for `t → 0`.
* `CFam.const`, `CFam.union`, `CFam.inter`, `CFam.superlevel`: a set that does not depend on the
  coefficients, unions and intersections of two sets, and the set of all points whose distance to
  `X a` is at least `c`.
* `CFam.image_init`: the projection along a bounded coordinate.
* `CFam.closure_iUnion`, `CFam.iInter`: the closure of an increasing union, and the intersection of
  a decreasing family of sets `X t a`, for `t → 0`.
-/

@[expose] public section

namespace P0066

open Set Filter Topology MeasureTheory Real.OMinimalStructure

variable {D : Real.OMinimalStructure} {d k k' m n M : ℕ}

/-! ### Uniformly definable families -/

/-- In a uniformly definable family of sets we may substitute definable functions for the first
coefficients and for the variables. -/
theorem UDef.subst {X : Seq → Set (Fin d → ℝ)} (hX : UDef D X) {b : Seq} (hb : Bdd b)
    {P : (Fin M → ℝ) → Fin m → ℝ} (hP : ∀ i, D.IsDefinableFun univ fun y ↦ P y i)
    {Q : (Fin M → ℝ) → Fin d → ℝ} (hQ : ∀ i, D.IsDefinableFun univ fun y ↦ Q y i) :
    D.IsDefinable {y | Q y ∈ X (mix (P y) b)} := by
  simpa only [mem_ofPred_eq, splitLeft_append, splitRight_append] using
    isDefinable_preimage (hX m b hb) (isDefinableFun_append hP hQ)

/-- In a uniformly definable family of functions we may substitute definable functions for the first
coefficients and for the variables. -/
theorem UDefFun.subst {h : Seq → (Fin d → ℝ) → ℝ} (hh : UDefFun D h) {b : Seq} (hb : Bdd b)
    {P : (Fin M → ℝ) → Fin m → ℝ} (hP : ∀ i, D.IsDefinableFun univ fun y ↦ P y i)
    {Q : (Fin M → ℝ) → Fin d → ℝ} (hQ : ∀ i, D.IsDefinableFun univ fun y ↦ Q y i) :
    D.IsDefinableFun univ fun y ↦ h (mix (P y) b) (Q y) := by
  simpa only [splitLeft_append, splitRight_append] using
    (hh m b hb).comp_univ (isDefinableFun_append hP hQ)

/-- For a nonempty set, `dst X` is the usual distance, cut off at `1`. -/
theorem dst_eq_min_infDist {X : Set (Fin d → ℝ)} (hX : X.Nonempty) (w : Fin d → ℝ) :
    dst X w = min (Metric.infDist w X) 1 := by
  rw [dst, Metric.infDist, ← ENNReal.toReal_one, ENNReal.toReal_min
    (Metric.infEDist_ne_top hX) ENNReal.one_ne_top]

/-- The distances to the sets of a definable family form a definable function. -/
theorem isDefinableFun_dst {S : (Fin M → ℝ) → Set (Fin d → ℝ)}
    (hS : D.IsDefinable {z : Fin (M + d) → ℝ | splitRight z ∈ S (splitLeft z)})
    {Q : (Fin M → ℝ) → Fin d → ℝ} (hQ : ∀ i, D.IsDefinableFun univ fun y ↦ Q y i) :
    D.IsDefinableFun univ fun y ↦ dst (S y) (Q y) := by
  classical
  have h1 := (IsDefinableFun.infDist_fiber hS).inf
    (.const (IsDefinableFun.infDist_fiber hS).definable_domain 1)
  have h2 := (isDefinableFun_ite h1 (isDefinableFun_const D _ 1)).comp_univ
    (isDefinableFun_append (fun i ↦ isDefinableFun_apply D i) hQ)
  refine h2.congr fun y _ ↦ ?_
  simp only [mem_ofPred_eq, splitLeft_append, splitRight_append]
  split_ifs with h
  · exact (dst_eq_min_infDist h _).symm
  · have h : S y = ∅ := not_nonempty_iff_eq_empty.1 h
    rw [h, dst_empty]

/-- Let `X t a` be sets that are uniformly definable, with `t > 0` as an additional variable. Then
the distances to these sets are uniformly definable in the same sense. -/
theorem UDef.uDefFun_dst {X : ℝ → Seq → Set (Fin d → ℝ)}
    (hj : UDef D fun a ↦
      {y : Fin (d + 1) → ℝ | 0 < y (Fin.last d) ∧ Fin.init y ∈ X (y (Fin.last d)) a}) :
    UDefFun D fun a (y : Fin (d + 1) → ℝ) ↦
      if 0 < y (Fin.last d) then dst (X (y (Fin.last d)) a) (Fin.init y) else 0 := by
  intro m b hb
  have hpos : D.IsDefinable {z : Fin (m + (d + 1)) → ℝ | 0 < splitRight z (Fin.last d)} :=
    IsDefinable.const_lt_coord D 0 _
  have h1 : D.IsDefinableFun univ fun z : Fin (m + (d + 1)) → ℝ ↦
      dst {w | 0 < splitRight z (Fin.last d) ∧
        w ∈ X (splitRight z (Fin.last d)) (mix (splitLeft z) b)} (Fin.init (splitRight z)) := by
    refine isDefinableFun_dst ?_ fun i ↦ isDefinableFun_apply D _
    have h2 := hj.subst hb (M := m + (d + 1) + d) (P := fun u ↦ splitLeft (splitLeft u))
      (Q := fun u ↦ Fin.snoc (splitRight u) (splitRight (splitLeft u) (Fin.last d)))
      (fun i ↦ isDefinableFun_apply D _)
      (isDefinableFun_snoc (fun i ↦ isDefinableFun_apply D _) (isDefinableFun_apply D _))
    simpa only [mem_ofPred_eq, Fin.snoc_last, Fin.init_snoc] using h2
  refine (isDefinableFun_ite (h1.mono hpos (subset_univ _))
    (isDefinableFun_const D _ 0)).congr fun z _ ↦ ?_
  simp only
  split_ifs with h
  · simp only [h, true_and, ofPred_mem_eq]
  · rfl

/-! ### The gradient -/

/-- The gradient at `(p, w)` consists of the derivatives of `t ↦ h (p, b) w`, where `t` replaces the
coordinate `i` of `p`. -/
theorem pgrad_apply (h : Seq → (Fin d → ℝ) → ℝ) (b : Seq) (z : Fin (m + d) → ℝ) (i : Fin m) :
    pgrad m h b z i = deriv (fun t ↦ h (mix (Function.update (splitLeft z) i t) b) (splitRight z))
      (splitLeft z i) := by
  simp only [pgrad, partialDeriv, splitLeft_update, splitRight_update]
  rfl

/-- At almost every point a uniformly definable family of functions is differentiable in each of the
first `m` coefficients. -/
theorem UDefFun.ae_differentiableAt {h : Seq → (Fin d → ℝ) → ℝ} (hh : UDefFun D h) (m : ℕ)
    {b : Seq} (hb : Bdd b) : ∀ᵐ z : Fin (m + d) → ℝ, ∀ i : Fin m, DifferentiableAt ℝ
      (fun t ↦ h (mix (Function.update (splitLeft z) i t) b) (splitRight z)) (splitLeft z i) := by
  filter_upwards [Real.OMinimalStructure.ae_differentiableAt (hh m b hb)] with z hz i
  have h1 : DifferentiableAt ℝ (Function.update z (Fin.castAdd d i)) (z (Fin.castAdd d i)) :=
    (hasDerivAt_update z (Fin.castAdd d i) _).differentiableAt
  have h2 := DifferentiableAt.comp (z (Fin.castAdd d i))
    (g := fun z : Fin (m + d) → ℝ ↦ h (mix (splitLeft z) b) (splitRight z))
    (by rwa [Function.update_eq_self]) h1
  simp only [Function.comp_def, splitLeft_update, splitRight_update] at h2
  exact h2

/-- If `g ≤ h`, then the gradients of `g` and `h` agree at almost every point where `g` and `h` have
the same value: `h - g` has a minimum there. -/
theorem ae_pgrad_eq {g h : Seq → (Fin d → ℝ) → ℝ} (hg : UDefFun D g) (hh : UDefFun D h)
    (hgh : ∀ a, Bdd a → ∀ w, g a w ≤ h a w) (m : ℕ) {b : Seq} (hb : Bdd b) :
    ∀ᵐ z : Fin (m + d) → ℝ, g (mix (splitLeft z) b) (splitRight z) =
      h (mix (splitLeft z) b) (splitRight z) → pgrad m g b z = pgrad m h b z := by
  filter_upwards [hg.ae_differentiableAt m hb, hh.ae_differentiableAt m hb] with z h1 h2 h3
  ext i
  rw [pgrad_apply, pgrad_apply, ← sub_eq_zero, ← neg_eq_zero, neg_sub,
    ← deriv_fun_sub (h2 i) (h1 i)]
  refine IsLocalMin.deriv_eq_zero (.of_forall fun t ↦ ?_)
  simp only [Function.update_eq_self, h3, sub_self, sub_nonneg]
  exact hgh _ (hb.mix _) _

/-! ### Least values -/

/-- A continuous function on the line has a least value if every value is at least as large as some
value on `[-R, R]`. -/
theorem exists_isLeast_range {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ}
    (hR : ∀ x, ∃ x', |x'| ≤ R ∧ f x' ≤ f x) : ∃ c, IsLeast (range f) c := by
  obtain ⟨x₁, hx₁, -⟩ := hR 0
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hx₁
  obtain ⟨x₀, -, hmin⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
    ⟨0, by constructor <;> linarith⟩ hf.continuousOn
  refine ⟨f x₀, ⟨x₀, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨x', hx', hle⟩ := hR x
  exact (hmin (abs_le.1 hx')).trans hle

/-- The infimum of `w' ↦ |w' - w| + f w'` is attained if `f ≥ 0` is continuous. -/
theorem exists_isLeast_dist_add {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (h0 : ∀ w, 0 ≤ f w)
    (w : Fin d → ℝ) : ∃ c, IsLeast (range fun w' ↦ dist w w' + f w') c := by
  have hc : Continuous fun w' ↦ dist w w' + f w' := (continuous_const.dist continuous_id).add hf
  have hw : w ∈ Metric.closedBall w (f w) := Metric.mem_closedBall_self (h0 w)
  obtain ⟨x, -, hmin⟩ := (isCompact_closedBall w (f w)).exists_isMinOn ⟨w, hw⟩ hc.continuousOn
  refine ⟨_, ⟨x, rfl⟩, ?_⟩
  rintro _ ⟨w', rfl⟩
  rcases le_or_gt (dist w w') (f w) with h | h
  · exact hmin (by rwa [Metric.mem_closedBall, dist_comm])
  · refine (hmin hw).trans ?_
    simp only [dist_self, zero_add]
    exact h.le.trans (le_add_of_nonneg_right (h0 w'))

/-! ### Rules for functions -/

namespace Wt

variable {g h : Seq → (Fin d → ℝ) → ℝ}

/-- Only the functions for bounded sequences of coefficients matter. -/
protected theorem congr (hh : Wt D k h) (H : ∀ a, Bdd a → h a = g a) : Wt D k g where
  cont a ha := H a ha ▸ hh.cont a ha
  meas w := by simpa only [H _ (bdd_unitInterval _)] using hh.meas w
  udef m b hb := by simpa only [H _ (hb.mix _)] using hh.udef m b hb
  wt m b hb := by
    filter_upwards [hh.wt m b hb] with z hz
    convert hz using 1
    ext i
    simp only [pgrad_apply, H _ (hb.mix _)]

/-- A family of weight `k` has weight `k'` for every `k' ≥ k`. -/
protected theorem mono (hh : Wt D k h) (hk : k ≤ k') : Wt D k' h where
  cont := hh.cont
  meas := hh.meas
  udef := hh.udef
  wt m b hb := (hh.wt m b hb).mono fun _ hz ↦ W_subset_W hk m hz

/-- A continuous definable function that does not depend on the coefficients has weight `k` for
every `k`, because its gradient is `0`. -/
protected theorem const {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hd : D.IsDefinableFun univ f)
    (k : ℕ) : Wt D k fun _ ↦ f where
  cont _ _ := hf
  meas _ := measurable_const
  udef m b _ := hd.comp_univ fun i ↦ isDefinableFun_apply D (Fin.natAdd m i)
  wt m b _ := by
    refine .of_forall fun z ↦ ?_
    have : pgrad m (fun _ ↦ f) b z = 0 := by ext i; simp [pgrad_apply]
    exact this ▸ zero_mem_W k m

/-- The set `W k m` is closed under multiplication by numbers, so the weight does not change. -/
protected theorem const_mul (c : ℝ) (hh : Wt D k h) : Wt D k fun a w ↦ c * h a w where
  cont a ha := (hh.cont a ha).const_mul c
  meas w := (hh.meas w).const_mul c
  udef m b hb := (isDefinableFun_const D _ c).mul (hh.udef m b hb)
  wt m b hb := by
    filter_upwards [hh.wt m b hb] with z hz
    have : pgrad m (fun a w ↦ c * h a w) b z = c • pgrad m h b z := by
      ext i
      simp only [pgrad_apply, deriv_const_mul_field, Pi.smul_apply, smul_eq_mul]
    exact this ▸ smul_mem_W c hz

/-- The sum of two functions: the sum of a vector in `W k m` and a vector in `W k' m` is in
`W (k + k') m`. -/
protected theorem add (hg : Wt D k g) (hh : Wt D k' h) :
    Wt D (k + k') fun a w ↦ g a w + h a w where
  cont a ha := (hg.cont a ha).add (hh.cont a ha)
  meas w := (hg.meas w).add (hh.meas w)
  udef m b hb := (hg.udef m b hb).add (hh.udef m b hb)
  wt m b hb := by
    filter_upwards [hg.wt m b hb, hh.wt m b hb, hg.udef.ae_differentiableAt m hb,
      hh.udef.ae_differentiableAt m hb] with z h1 h2 h3 h4
    have : pgrad m (fun a w ↦ g a w + h a w) b z = pgrad m g b z + pgrad m h b z := by
      ext i
      simp only [pgrad_apply, Pi.add_apply]
      exact deriv_fun_add (h3 i) (h4 i)
    exact this ▸ add_mem_W h1 h2

protected theorem sub (hg : Wt D k g) (hh : Wt D k' h) :
    Wt D (k + k') fun a w ↦ g a w - h a w := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hg.add (hh.const_mul (-1))

/-- The square of a function: its gradient is a multiple of the gradient of the function, so the
weight does not change. -/
protected theorem sq (hh : Wt D k h) : Wt D k fun a w ↦ h a w ^ 2 where
  cont a ha := (hh.cont a ha).pow 2
  meas w := (hh.meas w).pow_const 2
  udef m b hb := by simpa only [pow_two] using (hh.udef m b hb).mul (hh.udef m b hb)
  wt m b hb := by
    filter_upwards [hh.wt m b hb, hh.udef.ae_differentiableAt m hb] with z h1 h2
    have : pgrad m (fun a w ↦ h a w ^ 2) b z =
        (2 * h (mix (splitLeft z) b) (splitRight z)) • pgrad m h b z := by
      ext i
      simp only [pgrad_apply, Pi.smul_apply, smul_eq_mul]
      rw [((h2 i).hasDerivAt.fun_pow 2).deriv]
      simp
    exact this ▸ smul_mem_W _ h1

/-- The maximum of two functions. At almost every point its gradient is the gradient of one of the
two functions. -/
protected theorem max (hg : Wt D k g) (hh : Wt D k' h) :
    Wt D (k + k') fun a w ↦ max (g a w) (h a w) := by
  have hd : UDefFun D fun a w ↦ max (g a w) (h a w) := fun m b hb ↦
    (hg.udef m b hb).sup (hh.udef m b hb)
  refine ⟨fun a ha ↦ (hg.cont a ha).max (hh.cont a ha), fun w ↦ (hg.meas w).max (hh.meas w), hd,
    fun m b hb ↦ ?_⟩
  filter_upwards [hg.wt m b hb, hh.wt m b hb,
    ae_pgrad_eq hg.udef hd (fun a _ w ↦ le_max_left _ _) m hb,
    ae_pgrad_eq hh.udef hd (fun a _ w ↦ le_max_right _ _) m hb] with z h1 h2 h3 h4
  rcases le_total (h (mix (splitLeft z) b) (splitRight z))
    (g (mix (splitLeft z) b) (splitRight z)) with h5 | h5
  · rw [← h3 (max_eq_left h5).symm]
    exact W_subset_W (Nat.le_add_right k k') m h1
  · rw [← h4 (max_eq_right h5).symm]
    exact W_subset_W (Nat.le_add_left k' k) m h2

protected theorem min (hg : Wt D k g) (hh : Wt D k' h) :
    Wt D (k + k') fun a w ↦ min (g a w) (h a w) := by
  simpa only [neg_one_mul, max_neg_neg, neg_neg] using
    ((hg.const_mul (-1)).max (hh.const_mul (-1))).const_mul (-1)

/-- Substitution of different variables, and addition of variables that do not occur. -/
theorem comp_injective {r : Fin d → Fin n} (hr : Function.Injective r) (hh : Wt D k h) :
    Wt D k fun a w ↦ h a (w ∘ r) where
  cont a ha := (hh.cont a ha).comp (by fun_prop)
  meas w := hh.meas (w ∘ r)
  udef m b hb := hh.udef.subst hb (fun i ↦ isDefinableFun_apply D _)
    fun i ↦ isDefinableFun_apply D _
  wt m b hb := by
    let ρ : Fin (m + d) → Fin (m + n) := Fin.append (Fin.castAdd n) (Fin.natAdd m ∘ r)
    have h1 (z : Fin (m + n) → ℝ) : splitLeft (z ∘ ρ) = splitLeft z := by
      ext i; simp [splitLeft, ρ]
    have h2 (z : Fin (m + n) → ℝ) : splitRight (z ∘ ρ) = splitRight z ∘ r := by
      ext i; simp [splitRight, ρ]
    have hρ : Function.Injective ρ := by
      refine Fin.append_injective_iff.2 ⟨Fin.castAdd_injective m n,
        (Fin.natAdd_injective n m).comp hr, fun i j h ↦ ?_⟩
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Function.comp_apply, Fin.val_natAdd] at this
      omega
    filter_upwards [(quasiMeasurePreserving_comp ρ hρ).ae (hh.wt m b hb)] with z hz
    have : pgrad m (fun a w ↦ h a (w ∘ r)) b z = pgrad m h b (z ∘ ρ) := by
      ext i
      simp only [pgrad_apply, h1, h2]
    exact this ▸ hz

/-- **Limits.** Let `H t`, for `t > 0`, be families of the same weight `k` that are uniformly
definable with `t` as an additional variable, and let `H t a w → h a w` for `t → 0`. If the
functions `h a` are continuous, then they have weight `k`. -/
theorem of_tendsto {H : ℝ → Seq → (Fin d → ℝ) → ℝ} (hH : ∀ t > 0, Wt D k (H t))
    (hdef : UDefFun D fun a (y : Fin (d + 1) → ℝ) ↦
      if 0 < y (Fin.last d) then H (y (Fin.last d)) a (Fin.init y) else 0)
    (hlim : ∀ a, Bdd a → ∀ w, Tendsto (fun t ↦ H t a w) (𝓝[>] 0) (𝓝 (h a w)))
    (hcont : ∀ a, Bdd a → Continuous (h a)) : Wt D k h := by
  have hpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hseq : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hpos⟩
  have hsnoc (m : ℕ) (b : Seq) (z : Fin (m + d) → ℝ) {t : ℝ} (ht : 0 < t) :
      (fun (a : Seq) (y : Fin (d + 1) → ℝ) ↦
        if 0 < y (Fin.last d) then H (y (Fin.last d)) a (Fin.init y) else 0)
          (mix (splitLeft (p := m) (n := d + 1) (Fin.snoc z t : Fin (m + d + 1) → ℝ)) b)
          (splitRight (p := m) (n := d + 1) (Fin.snoc z t : Fin (m + d + 1) → ℝ)) =
        H t (mix (splitLeft z) b) (splitRight z) := by
    simp only [splitLeft_snoc_succ, splitRight_snoc_succ, Fin.snoc_last, Fin.init_snoc, ht,
      ite_true]
  have hlim' (m : ℕ) {b : Seq} (hb : Bdd b) (z : Fin (m + d) → ℝ) :=
    (hlim _ (hb.mix (splitLeft z)) (splitRight z)).congr'
      (eventually_mem_nhdsWithin.mono fun t ht ↦ (hsnoc m b z ht).symm)
  refine ⟨hcont, fun w ↦ ?_, fun m b hb ↦ ?_, fun m b hb ↦ ?_⟩
  · exact measurable_of_tendsto_metrizable (fun n ↦ (hH _ (hpos n)).meas w)
      (tendsto_pi_nhds.2 fun ω ↦ (hlim _ (bdd_unitInterval ω) w).comp hseq)
  · exact isDefinableFun_of_tendsto (hdef m b hb) (hlim' m hb)
  · -- for almost every point, all gradients of `H (1 / (n + 1))` are in the closed set `W k m`
    have h1 := ae_all_iff.2 fun n : ℕ ↦ (hH _ (hpos n)).wt m b hb
    have h2 := ae_all_iff.2 fun i : Fin m ↦
      ae_tendsto_partialDeriv (hdef m b hb) (hlim' m hb) (Fin.castAdd d i)
    filter_upwards [h1, h2] with z hz1 hz2
    refine (isClosed_W k m).mem_of_tendsto (tendsto_pi_nhds.2 fun i ↦ (hz2 i).comp hseq)
      (.of_forall fun n ↦ ?_)
    convert hz1 n using 1
    ext i
    rw [Function.comp_apply, partialDeriv_castSucc_snoc]
    simp only [hsnoc _ _ _ (hpos n)]
    rfl

/-- **The minimum over the last variable.** Let `h` be a family of weight `k`, and let `g a w` be
the least value of the function `x ↦ h a (w, x)`. If we find the least value in an interval
`[-R w, R w]`, where `R` is continuous, then `g` has weight `2 * k`. -/
theorem of_isLeast_snoc {h : Seq → (Fin (d + 1) → ℝ) → ℝ} (hh : Wt D k h)
    (hg : ∀ a, Bdd a → ∀ w, IsLeast (range fun x ↦ h a (Fin.snoc w x)) (g a w))
    (hR : ∀ a, Bdd a → ∃ R : (Fin d → ℝ) → ℝ, Continuous R ∧
      ∀ w x, ∃ x', |x'| ≤ R w ∧ h a (Fin.snoc w x') ≤ h a (Fin.snoc w x)) :
    Wt D (2 * k) g := by
  have hc (a : Seq) (ha : Bdd a) (w : Fin d → ℝ) : Continuous fun x ↦ h a (Fin.snoc w x) :=
    (hh.cont a ha).comp (continuous_snoc_right w)
  have hg' (m : ℕ) {b : Seq} (hb : Bdd b) (z : Fin (m + d) → ℝ) :
      IsLeast (range fun x ↦ (fun z : Fin (m + (d + 1)) → ℝ ↦
        h (mix (splitLeft z) b) (splitRight z)) (Fin.snoc z x : Fin (m + d + 1) → ℝ))
        (g (mix (splitLeft z) b) (splitRight z)) := by
    simp only [splitLeft_snoc_succ, splitRight_snoc_succ]
    exact hg _ (hb.mix _) _
  refine ⟨fun a ha ↦ ?_, fun w ↦ ?_, fun m b hb ↦ ?_, fun m b hb ↦ ?_⟩
  · -- `g a` is the infimum of a continuous family of functions over a compact interval
    obtain ⟨R, hRc, hR⟩ := hR a ha
    have h1 : g a = fun w ↦ sInf ((fun s : ℝ ↦ h a (Fin.snoc w (R w * s))) '' Icc (-1) 1) := by
      ext w
      refine (IsLeast.csInf_eq ⟨?_, ?_⟩).symm
      · obtain ⟨x, hx⟩ := (hg a ha w).1
        obtain ⟨x', hx', hle⟩ := hR w x
        have hR0 : 0 ≤ R w := (abs_nonneg _).trans hx'
        refine ⟨x' / R w, abs_le.1 ?_, ?_⟩
        · rw [abs_div, abs_of_nonneg hR0]
          exact div_le_one_of_le₀ hx' hR0
        · have h2 : R w * (x' / R w) = x' := by
            rcases hR0.eq_or_lt with h0 | h0
            · rw [← h0, abs_nonpos_iff] at hx'
              simp [hx']
            · exact mul_div_cancel₀ x' h0.ne'
          simp only [h2]
          exact le_antisymm (hle.trans_eq hx) ((hg a ha w).2 ⟨x', rfl⟩)
      · rintro _ ⟨s, -, rfl⟩
        exact (hg a ha w).2 ⟨_, rfl⟩
    rw [h1]
    refine isCompact_Icc.continuous_sInf ?_
    exact (hh.cont a ha).comp (Continuous.finSnoc continuous_fst
      ((hRc.comp continuous_fst).mul continuous_snd))
  · -- it is enough to look at rational numbers `x`
    refine measurable_of_Iio fun c ↦ ?_
    have h1 : (fun ω : ℕ → unitInterval ↦ g (fun j ↦ (ω j : ℝ)) w) ⁻¹' Iio c =
        ⋃ q : ℚ, (fun ω : ℕ → unitInterval ↦ h (fun j ↦ (ω j : ℝ)) (Fin.snoc w q)) ⁻¹' Iio c := by
      ext ω
      simp only [mem_preimage, mem_Iio, mem_iUnion]
      constructor
      · intro hlt
        obtain ⟨x, hx⟩ := (hg _ (bdd_unitInterval ω) w).1
        exact Rat.denseRange_cast.exists_mem_open
          (isOpen_lt (hc _ (bdd_unitInterval ω) w) continuous_const) ⟨x, hx.trans_lt hlt⟩
      · rintro ⟨q, hq⟩
        exact ((hg _ (bdd_unitInterval ω) w).2 ⟨_, rfl⟩).trans_lt hq
    rw [h1]
    exact .iUnion fun q ↦ hh.meas _ measurableSet_Iio
  · refine isDefinableFun_of_isLeast (N := m + d) (n := 1) (hh.udef m b hb) fun z ↦ ?_
    simp only [Fin.append_right_eq_snoc]
    have h1 := (Equiv.funUnique (Fin 1) ℝ).surjective.range_comp fun x ↦
      (fun z : Fin (m + (d + 1)) → ℝ ↦
        h (mix (splitLeft z) b) (splitRight z)) (Fin.snoc z x : Fin (m + d + 1) → ℝ)
    exact h1 ▸ hg' m hb z
  · exact ae_mem_of_isLeast (hh.udef m b hb)
      (fun z ↦ by
        simp only [splitLeft_snoc_succ, splitRight_snoc_succ]
        exact hc _ (hb.mix _) _)
      (hg' m hb) (Fin.castAdd d) (isClosed_W _ _)
      (fun v hv v' hv' α β _ _ ↦ smul_add_smul_mem_W hv hv' α β) (hh.wt m b hb)

/-- **The minimum over several variables.** Let `G` be a family of weight `k` such that
`|w' i| ≤ ‖w‖ + G a (w, w')` for all `i`, and let `g a w` be the least value of the function
`w' ↦ G a (w, w')` on `ℝ ^ n`. Then `g` has weight `2 ^ n * k`. -/
theorem of_isLeast_append {G : Seq → (Fin (d + n) → ℝ) → ℝ} (hG : Wt D k G)
    (hb : ∀ a, Bdd a → ∀ z i, |splitRight z i| ≤ ‖splitLeft z‖ + G a z)
    (hg : ∀ a, Bdd a → ∀ w, IsLeast (range fun w' ↦ G a (Fin.append w w')) (g a w)) :
    Wt D (2 ^ n * k) g := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero, one_mul]
    refine hG.congr fun a ha ↦ funext fun w ↦ ?_
    obtain ⟨w', hw'⟩ := (hg a ha w).1
    refine Eq.trans ?_ hw'
    exact congrArg (G a) (funext fun i ↦ (Fin.append_left w w' i).symm)
  | succ n ih =>
    -- first we take the minimum `G'` over the last variable
    have hbd (a : Seq) (ha : Bdd a) (z : Fin (d + n) → ℝ) (x : ℝ) :
        ∃ x', |x'| ≤ ‖splitLeft z‖ + G a (Fin.snoc z 0) ∧
          G a (Fin.snoc z x') ≤ G a (Fin.snoc z x) := by
      have h (x : ℝ) : |x| ≤ ‖splitLeft z‖ + G a (Fin.snoc z x) := by
        simpa only [splitLeft_snoc_succ, splitRight_snoc_succ, Fin.snoc_last] using
          hb a ha (Fin.snoc z x : Fin (d + n + 1) → ℝ) (Fin.last n)
      rcases le_total (G a (Fin.snoc z 0)) (G a (Fin.snoc z x)) with h' | h'
      · exact ⟨0, h 0, h'⟩
      · exact ⟨x, (h x).trans (by gcongr), le_rfl⟩
    let G' : Seq → (Fin (d + n) → ℝ) → ℝ := fun a z ↦ sInf (range fun x ↦ G a (Fin.snoc z x))
    have hG' (a : Seq) (ha : Bdd a) (z : Fin (d + n) → ℝ) :
        IsLeast (range fun x ↦ G a (Fin.snoc z x)) (G' a z) := by
      obtain ⟨c, hc⟩ := exists_isLeast_range ((hG.cont a ha).comp (continuous_snoc_right z))
        (hbd a ha z)
      exact (show G' a z = c from hc.csInf_eq) ▸ hc
    have h1 : Wt D (2 * k) G' := hG.of_isLeast_snoc hG' fun a ha ↦
      ⟨_, (Continuous.norm (by unfold splitLeft; fun_prop)).add
        ((hG.cont a ha).comp (continuous_snoc_left 0)), hbd a ha⟩
    -- then we use the induction hypothesis for `G'`
    have h2 := ih h1 (fun a ha z i ↦ ?_) fun a ha w ↦ ⟨?_, ?_⟩
    · rwa [← mul_assoc, ← pow_succ] at h2
    · obtain ⟨x, hx⟩ := (hG' a ha z).1
      rw [← hx]
      simpa only [splitLeft_snoc_succ, splitRight_snoc_succ, Fin.snoc_castSucc] using
        hb a ha (Fin.snoc z x : Fin (d + n + 1) → ℝ) i.castSucc
    · obtain ⟨w', hw'⟩ := (hg a ha w).1
      refine ⟨Fin.init w', le_antisymm ?_ ?_⟩
      · refine ((hG' a ha _).2 ⟨w' (Fin.last n), rfl⟩).trans_eq (Eq.trans ?_ hw')
        refine congrArg (G a) ((Fin.append_snoc w (Fin.init w') (w' (Fin.last n))).symm.trans ?_)
        rw [Fin.snoc_init_self]
      · obtain ⟨x, hx⟩ := (hG' a ha (Fin.append w (Fin.init w'))).1
        exact ((hg a ha w).2 ⟨Fin.snoc (Fin.init w') x, rfl⟩).trans_eq
          ((congrArg (G a) (Fin.append_snoc w (Fin.init w') x)).trans hx)
    · rintro _ ⟨w', rfl⟩
      obtain ⟨x, hx⟩ := (hG' a ha (Fin.append w w')).1
      exact ((hg a ha w).2 ⟨Fin.snoc w' x, rfl⟩).trans_eq
        ((congrArg (G a) (Fin.append_snoc w w' x)).trans hx)

/-- If `h ≥ 0` has weight `k`, then the least values of `w' ↦ |w' - w| + h a w'` have weight
`2 ^ d * k`. -/
theorem of_isLeast_dist_add (hh : Wt D k h) (h0 : ∀ a, Bdd a → ∀ w, 0 ≤ h a w)
    (hg : ∀ a, Bdd a → ∀ w, IsLeast (range fun w' ↦ dist w w' + h a w') (g a w)) :
    Wt D (2 ^ d * k) g := by
  have h1 : Wt D 0 fun _ (z : Fin (d + d) → ℝ) ↦ dist (splitLeft z) (splitRight z) :=
    .const (by fun_prop) (isDefinableFun_dist (fun i ↦ isDefinableFun_apply D _)
      fun i ↦ isDefinableFun_apply D _) 0
  have h2 : Wt D k fun a (z : Fin (d + d) → ℝ) ↦
      dist (splitLeft z) (splitRight z) + h a (splitRight z) := by
    have h := h1.add (hh.comp_injective (Fin.natAdd_injective d d))
    rw [zero_add] at h
    exact h
  refine h2.of_isLeast_append (fun a ha z i ↦ ?_) fun a ha w ↦ ?_
  · have h3 : ‖splitRight z‖ ≤ ‖splitLeft z‖ + dist (splitLeft z) (splitRight z) := by
      rw [dist_comm, dist_eq_norm]
      exact norm_le_norm_add_norm_sub' _ _
    have h4 := norm_le_pi_norm (splitRight z) i
    rw [Real.norm_eq_abs] at h4
    linarith [h0 a ha (splitRight z)]
  · simpa only [splitLeft_append, splitRight_append] using hg a ha w

end Wt

/-! ### Rules for closed sets -/

/-- The least values of `w' ↦ |w' - w| + h a w' / t` are uniformly definable, with `t > 0` as an
additional variable. -/
theorem UDefFun.of_isLeast_dist_add_div {h : Seq → (Fin d → ℝ) → ℝ} (hh : UDefFun D h)
    {g : ℝ → Seq → (Fin d → ℝ) → ℝ} (hg : ∀ t > 0, ∀ a, Bdd a → ∀ w,
      IsLeast (range fun w' ↦ dist w w' + h a w' / t) (g t a w)) :
    UDefFun D fun a (y : Fin (d + 1) → ℝ) ↦
      if 0 < y (Fin.last d) then g (y (Fin.last d)) a (Fin.init y) else 0 := by
  intro m b hb
  -- the last `d` coordinates are the variables `w'`
  have hpos : D.IsDefinable {u : Fin (m + (d + 1) + d) → ℝ |
      0 < splitRight (splitLeft u) (Fin.last d)} := IsDefinable.const_lt_coord D 0 _
  have h1 : D.IsDefinableFun univ fun u : Fin (m + (d + 1) + d) → ℝ ↦
      if 0 < splitRight (splitLeft u) (Fin.last d) then
        dist (Fin.init (splitRight (splitLeft u))) (splitRight u) +
          h (mix (splitLeft (splitLeft u)) b) (splitRight u) /
            splitRight (splitLeft u) (Fin.last d) else 0 := by
    refine isDefinableFun_ite (.add ?_ (.div ?_ ?_ fun u hu ↦ ne_of_gt hu))
      (isDefinableFun_const D _ 0)
    · exact (isDefinableFun_dist (fun i ↦ isDefinableFun_apply D _)
        fun i ↦ isDefinableFun_apply D _).mono hpos (subset_univ _)
    · exact (hh.subst hb (fun i ↦ isDefinableFun_apply D _)
        fun i ↦ isDefinableFun_apply D _).mono hpos (subset_univ _)
    · exact (isDefinableFun_apply D _).mono hpos (subset_univ _)
  refine isDefinableFun_of_isLeast h1 fun z ↦ ?_
  simp only [splitLeft_append, splitRight_append]
  split_ifs with ht
  · exact hg _ ht _ (hb.mix _) _
  · simp

namespace CFam

variable {X Y : Seq → Set (Fin d → ℝ)}

/-- Only the sets for bounded sequences of coefficients matter. -/
protected theorem congr (hX : CFam D k X) (H : ∀ a, Bdd a → X a = Y a) : CFam D k Y where
  closed a ha := H a ha ▸ hX.closed a ha
  wt := hX.wt.congr fun a ha ↦ by rw [H a ha]

/-- A closed family of weight `k` has weight `k'` for every `k' ≥ k`. -/
protected theorem mono (hX : CFam D k X) (hk : k ≤ k') : CFam D k' X :=
  ⟨hX.closed, hX.wt.mono hk⟩

/-- The sets of a closed family are uniformly definable. -/
theorem udef (hX : CFam D k X) : UDef D X := fun m b hb ↦ by
  refine (isDefinable_setOf_eq (hX.wt.udef m b hb) (isDefinableFun_const D _ 0)).of_eq ?_
  ext z
  exact dst_eq_zero_iff (hX.closed _ (hb.mix _))

/-- A closed definable set that does not depend on the coefficients. -/
protected theorem const {C : Set (Fin d → ℝ)} (hC : IsClosed C) (hd : D.IsDefinable C) (k : ℕ) :
    CFam D k fun _ ↦ C where
  closed _ _ := hC
  wt := .const (continuous_dst C) (isDefinableFun_dst (S := fun _ ↦ C) hd.preimage_splitRight
    fun i ↦ isDefinableFun_apply D i) k

/-- **Zero sets.** If the functions `h a ≥ 0` have weight `k`, then their zero sets form a closed
family of weight `2 ^ d * k`. -/
theorem of_zero {h : Seq → (Fin d → ℝ) → ℝ} (hh : Wt D k h) (h0 : ∀ a, Bdd a → ∀ w, 0 ≤ h a w) :
    CFam D (2 ^ d * k) fun a ↦ {w | h a w = 0} where
  closed a ha := isClosed_eq (hh.cont a ha) continuous_const
  wt := by
    let g : ℝ → Seq → (Fin d → ℝ) → ℝ := fun t a w ↦
      sInf (range fun w' ↦ dist w w' + h a w' / t)
    have hg (t : ℝ) (ht : 0 < t) (a : Seq) (ha : Bdd a) (w : Fin d → ℝ) :
        IsLeast (range fun w' ↦ dist w w' + h a w' / t) (g t a w) := by
      obtain ⟨c, hc⟩ := exists_isLeast_dist_add ((hh.cont a ha).div_const t)
        (fun w ↦ div_nonneg (h0 a ha w) ht.le) w
      exact (show g t a w = c from hc.csInf_eq) ▸ hc
    have hgt (t : ℝ) (ht : 0 < t) : Wt D (2 ^ d * k) (g t) := by
      have h1 : Wt D k fun a w ↦ h a w / t := by
        simpa only [div_eq_inv_mul] using hh.const_mul t⁻¹
      exact h1.of_isLeast_dist_add (fun a ha w ↦ div_nonneg (h0 a ha w) ht.le) (hg t ht)
    refine Wt.of_tendsto (H := fun t a w ↦ min (g t a w) 1)
      (fun t ht ↦ (hgt t ht).min (.const continuous_const (isDefinableFun_const D d 1) 0))
      (fun m b hb ↦ ?_)
      (fun a ha w ↦ tendsto_dst_zero (hh.cont a ha) (h0 a ha) w fun t ht ↦ hg t ht a ha w)
      fun _ _ ↦ continuous_dst _
    refine ((UDefFun.of_isLeast_dist_add_div hh.udef hg m b hb).inf
      (isDefinableFun_const D _ 1)).congr fun z _ ↦ ?_
    simp only
    split_ifs
    · rfl
    · simp

/-- The union of two closed families: the distance to the union is the minimum of the two
distances. -/
protected theorem union (hX : CFam D k X) (hY : CFam D k' Y) :
    CFam D (k + k') fun a ↦ X a ∪ Y a where
  closed a ha := (hX.closed a ha).union (hY.closed a ha)
  wt := by
    have := hX.wt.min hY.wt
    simp only [← dst_union] at this
    exact this

/-- The intersection of two closed families: the zero set of the sum of the distances. -/
protected theorem inter (hX : CFam D k X) (hY : CFam D k' Y) :
    CFam D (2 ^ d * (k + k')) fun a ↦ X a ∩ Y a := by
  refine (of_zero (hX.wt.add hY.wt) fun a _ w ↦
    add_nonneg (dst_nonneg _ _) (dst_nonneg _ _)).congr fun a ha ↦ ?_
  ext w
  rw [mem_ofPred_eq, add_eq_zero_iff_of_nonneg (dst_nonneg _ _) (dst_nonneg _ _),
    dst_eq_zero_iff (hX.closed a ha), dst_eq_zero_iff (hY.closed a ha), mem_inter_iff]

/-- The set of all points whose distance to `X a` is at least `c`. -/
theorem superlevel (hX : CFam D k X) (c : ℝ) :
    CFam D (2 ^ d * k) fun a ↦ {w | c ≤ dst (X a) w} := by
  have h1 := ((Wt.const (D := D) (d := d) continuous_const (isDefinableFun_const D d c) 0).sub
    hX.wt).max (.const continuous_const (isDefinableFun_const D d 0) 0)
  rw [zero_add, add_zero] at h1
  refine (of_zero h1 fun a _ w ↦ le_max_right _ _).congr fun a _ ↦ ?_
  ext w
  simp

/-- **Projections.** If the last coordinate is bounded on the sets `X a`, with a bound that does not
depend on `a`, then the projections of these sets form a closed family. -/
theorem image_init {X : Seq → Set (Fin (d + 1) → ℝ)} (hX : CFam D k X) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (H : ∀ a, Bdd a → ∀ w ∈ X a, |w (Fin.last d)| ≤ ρ) :
    CFam D (2 * k) fun a ↦ Fin.init '' X a where
  closed a ha := by
    have h1 : Fin.init '' X a = {w | dst (Fin.init '' X a) w = 0} := by
      ext w
      refine ⟨fun hw ↦ le_antisymm (by simpa using dst_le_dist (w := w) hw) (dst_nonneg _ _),
        fun hw ↦ ?_⟩
      obtain ⟨x, hx⟩ := (isLeast_dst_image_init hρ (H a ha) w).1
      exact ⟨_, (dst_eq_zero_iff (hX.closed a ha)).1 (hx.trans hw), Fin.init_snoc _ _⟩
    rw [h1]
    exact isClosed_eq (continuous_dst _) continuous_const
  wt := hX.wt.of_isLeast_snoc (fun a ha w ↦ isLeast_dst_image_init hρ (H a ha) w)
    fun a ha ↦ ⟨fun _ ↦ ρ + 1, continuous_const, exists_dst_snoc_le hρ (H a ha)⟩

/-- **Increasing unions.** Let `X t`, for `t > 0`, be closed families of the same weight `k` that
are uniformly definable with `t` as an additional variable. If the sets `X t a` increase as `t`
decreases to `0`, then the closures of their unions form a closed family of weight `k`. -/
theorem closure_iUnion {X : ℝ → Seq → Set (Fin d → ℝ)} (hX : ∀ t > 0, CFam D k (X t))
    (hmono : ∀ a, Bdd a → ∀ s t, 0 < s → s ≤ t → X t a ⊆ X s a)
    (hj : UDef D fun a ↦
      {y : Fin (d + 1) → ℝ | 0 < y (Fin.last d) ∧ Fin.init y ∈ X (y (Fin.last d)) a}) :
    CFam D k fun a ↦ closure (⋃ t ∈ Ioi (0 : ℝ), X t a) where
  closed _ _ := isClosed_closure
  wt := .of_tendsto (fun t ht ↦ (hX t ht).wt) hj.uDefFun_dst
    (fun a ha w ↦ by rw [dst_closure]; exact tendsto_dst_iUnion (hmono a ha) w)
    fun _ _ ↦ continuous_dst _

/-- **Decreasing intersections.** Let `X t`, for `t > 0`, be closed families of the same weight `k`
that are uniformly definable with `t` as an additional variable. If the sets `X t a` decrease as `t`
decreases to `0`, then their intersections form a closed family of weight `k`. -/
protected theorem iInter {X : ℝ → Seq → Set (Fin d → ℝ)} (hX : ∀ t > 0, CFam D k (X t))
    (hmono : ∀ a, Bdd a → ∀ s t, 0 < s → s ≤ t → X s a ⊆ X t a)
    (hj : UDef D fun a ↦
      {y : Fin (d + 1) → ℝ | 0 < y (Fin.last d) ∧ Fin.init y ∈ X (y (Fin.last d)) a}) :
    CFam D k fun a ↦ ⋂ t ∈ Ioi (0 : ℝ), X t a where
  closed a ha := isClosed_biInter fun t ht ↦ (hX t ht).closed a ha
  wt := .of_tendsto (fun t ht ↦ (hX t ht).wt) hj.uDefFun_dst
    (fun a ha w ↦ tendsto_dst_iInter (fun t ht ↦ (hX t ht).closed a ha) (hmono a ha) w)
    fun _ _ ↦ continuous_dst _

end CFam

end P0066
