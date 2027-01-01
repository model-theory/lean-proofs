module

public import Formalized.P0069.Full.Main
public import PaperLib.Analysis.AnalyticOMinimality.CellGeometry
public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Pfaffian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.AnalyticOMinimality.SmoothCell

/-!
# Integrals with a variable end point

Let `P` be an o-minimal structure on the real numbers that is closed under the addition of Rolle
leaves, for example the Pfaffian closure of an o-minimal structure `D`. If a continuous function on
`[0, 1]` is definable in `P`, then so are its antiderivative
(`P0069.isDefinable_integral_of_isPfaffianClosed`) and its fractional integrals of all positive
integral orders (`P0069.definable_fracIntegral`).

For the proof let `g` be a continuous definable function on `[0, 1]`. Outside of a finite set it is
continuously differentiable. We map the real line onto each of the remaining intervals by a
semialgebraic smooth map. So we obtain continuously differentiable functions on the whole line, and
the graphs of their antiderivatives are Rolle leaves.
-/

@[expose] public section

open MeasureTheory Set Topology Real.OMinimalStructure
open scoped ContDiff

namespace P0069

/-- The function `g` is definable on the subset `S` of the real line. -/
abbrev IsDefinableOn (P : Real.OMinimalStructure) (S : Set ℝ) (g : ℝ → ℝ) : Prop :=
  P.IsDefinableFun {x : Fin 1 → ℝ | x 0 ∈ S} fun x => g (x 0)

variable {P : Real.OMinimalStructure}

theorem isDefinable_Ioo (p q : ℝ) : P.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ Ioo p q} :=
  (IsDefinable.const_lt_coord P p 0).inter (IsDefinable.coord_lt_const P 0 q)

theorem isDefinable_singleton (p : ℝ) : P.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ ({p} : Set ℝ)} :=
  ((IsDefinable.const_le_coord P p 0).inter (IsDefinable.coord_le_const P 0 p)).of_eq
    (by ext x; simp [le_antisymm_iff, and_comm])

/-- The composition of definable functions of one variable. -/
theorem IsDefinableOn.comp {S T : Set ℝ} {f g : ℝ → ℝ} (hg : IsDefinableOn P T g)
    (hf : IsDefinableOn P S f) (h : MapsTo f S T) : IsDefinableOn P S fun x => g (f x) :=
  IsDefinableFun.comp_map (f := fun x _ => f (x 0)) hg ⟨hf.definable_domain, fun _ => hf⟩
    fun _ hx => h hx

/-- The inverse of the square root of `1 + u ^ 2` is a definable function. -/
theorem isDefinable_inv_sqrt : IsDefinableOn P univ fun u => (√(1 + u ^ 2))⁻¹ := by
  have h1 : P.IsDefinable {z : Fin 2 → ℝ | z 1 ^ 2 * (1 + z 0 ^ 2) = 1} :=
    (IsDefinable.poly_zero P
      (MvPolynomial.X 1 ^ 2 * (1 + MvPolynomial.X 0 ^ 2) - 1)).of_eq (by
      ext z; simp [sub_eq_zero])
  refine ((IsDefinable.const_lt_coord P 0 (1 : Fin 2)).inter h1).of_eq (Set.ext fun z => ?_)
  change (0 < z 1 ∧ z 1 ^ 2 * (1 + z 0 ^ 2) = 1) ↔ True ∧ z 1 = (√(1 + z 0 ^ 2))⁻¹
  have h2 : 0 < 1 + z 0 ^ 2 := by positivity
  have h3 := Real.sqrt_pos.2 h2
  have h4 := Real.sq_sqrt h2.le
  rw [true_and]
  constructor
  · rintro ⟨h5, h6⟩
    refine (pow_left_inj₀ h5.le (inv_nonneg.2 h3.le) two_ne_zero).1 ?_
    rw [inv_pow, h4]
    exact eq_inv_of_mul_eq_one_left h6
  · intro h5
    rw [h5, inv_pow, h4]
    exact ⟨by positivity, inv_mul_cancel₀ h2.ne'⟩

/-- The derivative of `squash`. -/
theorem hasDerivAt_squash (u : ℝ) : HasDerivAt squash ((√(1 + u ^ 2))⁻¹ ^ 3) u := by
  have h2 : 0 < 1 + u ^ 2 := by positivity
  have h3 := Real.sqrt_pos.2 h2
  have h4 := Real.sq_sqrt h2.le
  have h5 := (hasDerivAt_id u).div ((((hasDerivAt_id u).pow 2).const_add 1).sqrt h2.ne') h3.ne'
  refine h5.congr_deriv ?_
  simp only [id, Pi.pow_apply]
  set w := √(1 + u ^ 2)
  field_simp
  rw [h4]
  ring

section Integral

variable (hP : P.IsPfaffianClosed) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
  (hgd : IsDefinableOn P (Icc 0 1) g)

include hP hg hgd

/-- The antiderivative is definable on an interval on which `g` is continuously differentiable. -/
theorem isDefinableOn_integral_of_contDiffOn {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    (hgc : ContDiffOn ℝ 1 g (Ioo p q)) :
    IsDefinableOn P (Ioo p q) fun x => ∫ t in (0 : ℝ)..x, g t := by
  -- a diffeomorphism of the real line and the interval
  let s : ℝ → ℝ := fun u => (p + q) / 2 + (q - p) / 2 * squash u
  have hs (u : ℝ) : s u ∈ Ioo p q := by
    obtain ⟨h1, h2⟩ := squash_mem_Ioo u
    change p < (p + q) / 2 + (q - p) / 2 * squash u ∧ (p + q) / 2 + (q - p) / 2 * squash u < q
    constructor <;> nlinarith
  have hsc : ContDiff ℝ 1 s := contDiff_const.add
    (contDiff_const.mul (contDiff_squash.of_le (by exact_mod_cast le_top)))
  have hs01 (u : ℝ) : s u ∈ Ioo (0 : ℝ) 1 := ⟨hp.trans_lt (hs u).1, (hs u).2.trans_le hq⟩
  have hsd : IsDefinableOn P univ s :=
    (IsDefinableFun.const (IsDefinable.univ P 1) _).add
      ((IsDefinableFun.const (IsDefinable.univ P 1) _).mul (IsDefinableFun.squash_unary P))
  have hsderiv (u : ℝ) : HasDerivAt s ((q - p) / 2 * (√(1 + u ^ 2))⁻¹ ^ 3) u :=
    ((hasDerivAt_squash u).const_mul _).const_add _
  have h1 : P.IsDefinableFun univ fun x : Fin 1 → ℝ => ∫ t in (0 : ℝ)..s (x 0), g t := by
    refine isDefinableFun_of_isPfaffianClosed_of_hasDerivAt hP
      (a := fun u => g (s u) * ((q - p) / 2 * (√(1 + u ^ 2))⁻¹ ^ 3))
      (g := fun u => ∫ t in (0 : ℝ)..s u, g t) ?_ ?_ fun u => ?_
    · refine (hgc.comp_contDiff hsc hs).mul (contDiff_const.mul (ContDiff.pow (.inv ?_ ?_) 3))
      · exact ContDiff.sqrt (contDiff_const.add (contDiff_id.pow 2)) fun u => by positivity
      · intro u
        positivity
    · have h2 : IsDefinableOn P univ fun u => (√(1 + u ^ 2))⁻¹ := isDefinable_inv_sqrt
      have h3 : IsDefinableOn P univ fun u => g (s u) := hgd.comp hsd fun u _ =>
        Ioo_subset_Icc_self (hs01 u)
      refine (h3.mul ((IsDefinableFun.const (IsDefinable.univ P 1) ((q - p) / 2)).mul
        ((h2.mul h2).mul h2))).congr fun x _ => ?_
      simp only
      ring
    · have h2 : ContinuousAt g (s u) := hg.continuousAt (Icc_mem_nhds (hs01 u).1 (hs01 u).2)
      have h3 : IntervalIntegrable g volume 0 (s u) := by
        refine ContinuousOn.intervalIntegrable (hg.mono ?_)
        rw [uIcc_of_le (hs01 u).1.le]
        exact Icc_subset_Icc_right (hs01 u).2.le
      have h4 : StronglyMeasurableAtFilter g (𝓝 (s u)) :=
        (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ (hs01 u)
      exact (intervalIntegral.integral_hasDerivAt_right h3 h4 h2).comp u (hsderiv u)
  -- the inverse of the diffeomorphism
  let r : ℝ → ℝ := fun x => unsquash ((x - (p + q) / 2) / ((q - p) / 2))
  have hmem {x : ℝ} (hx : x ∈ Ioo p q) : (x - (p + q) / 2) / ((q - p) / 2) ∈ Ioo (-1 : ℝ) 1 := by
    have h2 : 0 < (q - p) / 2 := by linarith
    constructor
    · rw [lt_div_iff₀ h2]
      linarith [hx.1]
    · rw [div_lt_iff₀ h2]
      linarith [hx.2]
  have hrd : IsDefinableOn P (Ioo p q) r := by
    have h2 : IsDefinableOn P (Ioo (-1) 1) unsquash := IsDefinableFun.unsquash_unary P
    refine h2.comp (f := fun x => (x - (p + q) / 2) / ((q - p) / 2)) ?_ fun x hx => hmem hx
    exact ((IsDefinableFun.proj (isDefinable_Ioo p q) 0).sub
      (IsDefinableFun.const (isDefinable_Ioo p q) _)).div
      (IsDefinableFun.const (isDefinable_Ioo p q) _) fun _ _ => by
        have : 0 < (q - p) / 2 := by linarith
        exact this.ne'
  have hsr {x : ℝ} (hx : x ∈ Ioo p q) : s (r x) = x := by
    change (p + q) / 2 + (q - p) / 2 * squash (unsquash _) = x
    rw [squash_unsquash (hmem hx)]
    have : q - p ≠ 0 := by linarith
    field_simp
    ring
  have h2 : IsDefinableOn P univ fun u => ∫ t in (0 : ℝ)..s u, g t := by
    simpa only [IsDefinableOn, mem_univ, ofPred_true] using h1
  exact (h2.comp hrd fun _ _ => mem_univ _).congr fun x hx => by
    simp only [hsr (show x 0 ∈ Ioo p q from hx)]

/-- The antiderivative is definable on an interval on which `g` is continuously differentiable
outside of a finite set. -/
theorem isDefinableOn_integral_of_finset (F : Finset ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1)
    (hgc : ∀ x ∈ Ioo p q, x ∉ F → ContDiffAt ℝ 1 g x) :
    IsDefinableOn P (Ioo p q) fun x => ∫ t in (0 : ℝ)..x, g t := by
  classical
  induction F using Finset.induction_on generalizing p q with
  | empty =>
    rcases lt_or_ge p q with hpq | hpq
    · exact isDefinableOn_integral_of_contDiffOn hP hg hgd hp hpq hq fun x hx =>
        (hgc x hx (Finset.notMem_empty x)).contDiffWithinAt
    · rw [IsDefinableOn, Ioo_eq_empty hpq.not_gt]
      simpa using IsDefinableFun.const (IsDefinable.empty P 1) 0
  | insert a F ha ih =>
    by_cases hapq : a ∈ Ioo p q
    · have h1 : IsDefinableOn P (Ioo p a) fun x => ∫ t in (0 : ℝ)..x, g t :=
        ih hp (hapq.2.le.trans hq) fun x hx hxF => hgc x ⟨hx.1, hx.2.trans hapq.2⟩
          (by simp [hxF, hx.2.ne])
      have h2 : IsDefinableOn P (Ioo a q) fun x => ∫ t in (0 : ℝ)..x, g t :=
        ih (hp.trans hapq.1.le) hq fun x hx hxF => hgc x ⟨hapq.1.trans hx.1, hx.2⟩
          (by simp [hxF, hx.1.ne'])
      have h3 : IsDefinableOn P {a} fun x => ∫ t in (0 : ℝ)..x, g t :=
        (IsDefinableFun.const (isDefinable_singleton a) _).congr fun x hx => by
          rw [show x 0 = a from hx]
      have h4 := (h1.glue h3 (fun _ _ => rfl) fun _ _ => rfl).glue h2 (fun _ _ => rfl)
        fun _ _ => rfl
      refine Eq.mp (congrArg (fun S => P.IsDefinableFun S _) (Set.ext fun x => ?_)) h4
      change (x 0 ∈ Ioo p a ∨ x 0 = a) ∨ x 0 ∈ Ioo a q ↔ x 0 ∈ Ioo p q
      constructor
      · rintro ((h | h) | h)
        exacts [⟨h.1, h.2.trans hapq.2⟩, h ▸ hapq, ⟨hapq.1.trans h.1, h.2⟩]
      · intro h
        rcases lt_trichotomy (x 0) a with h5 | h5 | h5
        exacts [.inl (.inl ⟨h.1, h5⟩), .inl (.inr h5), .inr ⟨h5, h.2⟩]
    · refine ih hp hq fun x hx hxF => hgc x hx ?_
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => hapq (h ▸ hx), hxF⟩

/-- **The antiderivative of a definable function is definable** in every o-minimal structure that is
closed under the addition of Rolle leaves. -/
theorem isDefinable_integral_of_isPfaffianClosed :
    IsDefinableOn P (Icc 0 1) fun x => ∫ t in (0 : ℝ)..x, g t := by
  -- `g` is continuously differentiable outside of a finite set
  have hV : IsOpen {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} :=
    isOpen_Ioo.preimage (continuous_apply 0)
  obtain ⟨W, hWo, hWd, hWV, hWc, hWi⟩ := exists_open_dense_contDiffOn (k := 1) hV
    (hgd.mono (isDefinable_Ioo 0 1) fun _ hx => Ioo_subset_Icc_self hx) one_le_two
  have hfin : {t : ℝ | ![t] ∈ {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} \ W}.Finite := by
    by_contra hinf
    obtain ⟨a, b, hab, hsub⟩ := ((isDefinable_Ioo 0 1).sdiff
      hWd).isFiniteUnionOfPointsAndIntervals_fin_one.infinite_iff_exists_Ioo_subset.1 hinf
    obtain ⟨c, hc⟩ := nonempty_Ioo.2 hab
    have h1 : {x : Fin 1 → ℝ | x 0 ∈ Ioo a b} ⊆ {x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} \ W :=
      fun x hx => by
        have h2 : ![x 0] = x := funext fun i => by rw [Subsingleton.elim i 0]; rfl
        exact h2 ▸ hsub (show x 0 ∈ Ioo a b from hx)
    have h2 : ![c] ∈ interior ({x : Fin 1 → ℝ | x 0 ∈ Ioo (0 : ℝ) 1} \ W) :=
      interior_maximal h1 (isOpen_Ioo.preimage (continuous_apply 0)) hc
    rw [hWi] at h2
    exact h2
  have hgc : ∀ x ∈ Ioo (0 : ℝ) 1, x ∉ hfin.toFinset → ContDiffAt ℝ 1 g x := fun x hx hxF => by
    have h1 : ![x] ∈ W := by
      by_contra h1
      exact hxF (hfin.mem_toFinset.2 ⟨hx, h1⟩)
    have h2 : ContDiffAt ℝ 1 (fun t : ℝ => (![t] : Fin 1 → ℝ)) x :=
      contDiffAt_pi.2 fun i => by
        rw [Subsingleton.elim i 0]
        exact contDiffAt_id
    exact ContDiffAt.comp (g := fun y : Fin 1 → ℝ => g (y 0)) (f := fun t : ℝ => ![t]) x
      (by exact_mod_cast hWc.contDiffAt (hWo.mem_nhds h1)) h2
  have h1 := isDefinableOn_integral_of_finset hP hg hgd hfin.toFinset le_rfl le_rfl hgc
  have h2 (a : ℝ) : IsDefinableOn P {a} fun x => ∫ t in (0 : ℝ)..x, g t :=
    (IsDefinableFun.const (isDefinable_singleton a) _).congr fun x hx => by
      rw [show x 0 = a from hx]
  have h3 := (h1.glue (h2 0) (fun _ _ => rfl) fun _ _ => rfl).glue (h2 1) (fun _ _ => rfl)
    fun _ _ => rfl
  refine Eq.mp (congrArg (fun S => P.IsDefinableFun S _) (Set.ext fun x => ?_)) h3
  change (x 0 ∈ Ioo 0 1 ∨ x 0 = 0) ∨ x 0 = 1 ↔ x 0 ∈ Icc 0 1
  constructor
  · rintro ((h | h) | h)
    exacts [Ioo_subset_Icc_self h, by simp [h], by simp [h]]
  · intro h
    rcases h.1.eq_or_lt with h4 | h4
    · exact .inl (.inr h4.symm)
    · rcases h.2.eq_or_lt with h5 | h5
      exacts [.inr h5, .inl (.inl ⟨h4, h5⟩)]

end Integral

/-- **Theorem 1.4, first part.** Let `D` be an o-minimal structure on the real numbers, let `P` be
its Pfaffian closure, and let `f` be a continuous function on `[0, 1]` that is definable in `D`.
Then for every integer `k ≥ 1` the fractional integral of order `k` of `f` is definable in `P`. -/
theorem definable_fracIntegral (D P : Real.OMinimalStructure) (hP : D.IsPfaffianClosureOf P)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hD : D.IsDefinableFun {x : Fin 1 → ℝ | x 0 ∈ Icc (0 : ℝ) 1} fun x => f (x 0)) {k : ℕ}
    (hk : 1 ≤ k) : P.IsDefinableFun {x : Fin 1 → ℝ | x 0 ∈ Icc (0 : ℝ) 1} fun x =>
      fracIntegral k f (x 0) := by
  have h0 (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      ∫ t in (0 : ℝ)..x, g t = riemannLiouvilleIntegral 1 0 g x := by
    rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hx.1,
      integral_Ioc_eq_integral_Ioo]
  suffices h : IsDefinableOn P (Icc 0 1) (riemannLiouvilleIntegral k 0 f) from
    h.congr fun x hx => (fracIntegral_eq_fracInt k f hx.1).symm
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 := isDefinable_integral_of_isPfaffianClosed hP.1.2 hf (hP.1.1 _ hD)
    refine h1.congr fun x hx => (h0 f hx).trans ?_
    rw [Nat.cast_one]
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 := isDefinable_integral_of_isPfaffianClosed hP.1.2
      (continuousOn_riemannLiouvilleIntegral hk0 zero_le_one hf) ih
    refine h1.congr fun x hx => (h0 _ hx).trans ?_
    rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos hk0 hf hx]
    push_cast
    rw [add_comm]

end P0069
