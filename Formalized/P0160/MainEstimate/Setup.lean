module

public import Formalized.P0160.MainEstimate.ClassTwo
public import Formalized.P0160.MainEstimate.KernelConditions
public import Formalized.P0160.MainEstimate.LocalCost

/-!
# The choices that do not depend on the number of copies

Let `M` be a matrix over the function field of a curve that satisfies the conditions
`P0160.System.GoodMatrix`. For the construction of a block of copies of `M` we choose

* a common denominator `D₀` and finitely many elements `x k` with the position `0` such that
  the entries of `D₀ • M.val` are linear combinations of the `x k` with coefficients that have
  positions in `P`;
* a finite tuple `θ` of elements with support outside of the interval, which contains the number
  `2`, and a number `C`. At the places where the height function `g` of `θ` is positive, `C * g`
  bounds the deviation `u` of `M`, up to a small error;
* a number `N₀`, where `1 / N₀` is the error `ε` in the inequality of Hoeffding;
* finitely many bases `μ t`, one of which is adapted to `M` at almost all places that are trivial on
  the elements with support outside of the interval, but not on the elements with the position `0`.

These data form the structure `P0160.System.Setup`. The function `P0160.System.Setup.err` is the
error for one copy, and its mean can be made arbitrarily small (`P0160.System.exists_setup`).
-/

@[expose] public section

open P0102 MeasureTheory Matrix Filter Topology Polynomial

universe w

namespace P0160

section Atoms

variable {L : Type*} [Field L] {m r K₀ : ℕ}

/-- The logarithm of the largest minor of `Y`. -/
noncomputable def lgMinor (Y : Matrix (Fin m) (Fin r) L) (v : L → ℝ) : ℝ :=
  Real.log (⨆ f : Fin r → Fin m, v (Y.submatrix f id).det)

/-- The logarithm of the largest one of the absolute values of `1` and of the entries of `Y`. -/
noncomputable def lgEntry (Y : Matrix (Fin m) (Fin r) L) : (L → ℝ) → ℝ :=
  posLog fun p : Fin m × Fin r => Y p.1 p.2

/-- A bound for the deviation of the values of an adapted basis from their mean, and for the
difference of the absolute values of products of an entry of `Y` and an element `x k` and this
mean. -/
noncomputable def devFn (Y : Matrix (Fin m) (Fin r) L) (x : Fin K₀ → L) (v : L → ℝ) : ℝ :=
  max 0 (max (r * (lgEntry Y v + archLog (r ^ 3) v) - lgMinor Y v + archLog r.factorial v)
    (lgEntry Y v + posLog x v - lgMinor Y v / r))

theorem devFn_nonneg (Y : Matrix (Fin m) (Fin r) L) (x : Fin K₀ → L) (v : L → ℝ) :
    0 ≤ devFn Y x v := le_max_left _ _

theorem lgEntry_nonneg (v : AbsoluteValue L ℝ) (Y : Matrix (Fin m) (Fin r) L) : 0 ≤ lgEntry Y v :=
  posLog_nonneg v _

theorem abv_le_exp_lgEntry (v : AbsoluteValue L ℝ) (Y : Matrix (Fin m) (Fin r) L) (s i) :
    v (Y s i) ≤ Real.exp (lgEntry Y v) :=
  abv_le_exp_posLog v (fun p : Fin m × Fin r => Y p.1 p.2) (s, i)

theorem exp_lgMinor (v : AbsoluteValue L ℝ) {Y : Matrix (Fin m) (Fin r) L}
    (hY : ∃ f : Fin r → Fin m, (Y.submatrix f id).det ≠ 0) :
    Real.exp (lgMinor Y v) = ⨆ f : Fin r → Fin m, v (Y.submatrix f id).det := by
  obtain ⟨f, hf⟩ := hY
  exact Real.exp_log ((v.pos hf).trans_le
    (le_iSup_of_finite (fun f : Fin r → Fin m => v (Y.submatrix f id).det) f))

theorem abv_minor_le (v : AbsoluteValue L ℝ) {Y : Matrix (Fin m) (Fin r) L}
    (hY : ∃ f : Fin r → Fin m, (Y.submatrix f id).det ≠ 0) (f : Fin r → Fin m) :
    v (Y.submatrix f id).det ≤ Real.exp (lgMinor Y v) := by
  rw [exp_lgMinor v hY]
  exact le_iSup_of_finite (fun f : Fin r → Fin m => v (Y.submatrix f id).det) f

theorem exists_abv_minor_eq (v : AbsoluteValue L ℝ) {Y : Matrix (Fin m) (Fin r) L}
    (hY : ∃ f : Fin r → Fin m, (Y.submatrix f id).det ≠ 0) :
    ∃ f : Fin r → Fin m, v (Y.submatrix f id).det = Real.exp (lgMinor Y v) := by
  rw [exp_lgMinor v hY]
  have : Nonempty (Fin r → Fin m) := ⟨hY.choose⟩
  obtain ⟨f, hf⟩ := exists_iSup_eq fun f : Fin r → Fin m => v (Y.submatrix f id).det
  exact ⟨f, hf.symm⟩

theorem lgMinor_comp (Y : Matrix (Fin m) (Fin r) L) (τ : L →+* L) (v : L → ℝ) :
    lgMinor Y (fun c => v (τ c)) = lgMinor (Y.map τ) v := by
  exact congrArg Real.log (iSup_congr fun f => congrArg v (τ.map_det (Y.submatrix f id)))

theorem lgEntry_comp (Y : Matrix (Fin m) (Fin r) L) (τ : L →+* L) (v : L → ℝ) :
    lgEntry Y (fun c => v (τ c)) = lgEntry (Y.map τ) v := posLog_comp _ τ v

/-- The minors of a matrix with integral entries are integral. -/
theorem lgMinor_eq_of_integral {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {Y : Matrix (Fin m) (Fin r) L} (h : ∀ s i, v (Y s i) ≤ 1) : lgMinor Y v ≤ 0 := by
  refine Real.log_nonpos (Real.iSup_nonneg fun f => v.nonneg _) (Real.iSup_le (fun f => ?_)
    zero_le_one)
  exact (IntMat.submatrix (v := v) (A := Y) h f id).det_le hv

end Atoms

section AtomsHeight

variable {e : ℝ} {L : Type w} [Field L] {H : GVFHeight e L} {R : H.Repr} {m r K₀ : ℕ}

theorem isHeightFn_lgMinor (Y : Matrix (Fin m) (Fin r) L) : IsHeightFn R (lgMinor Y) :=
  IsHeightFn.log_iSup _

theorem isHeightFn_lgEntry (Y : Matrix (Fin m) (Fin r) L) : IsHeightFn R (lgEntry Y) :=
  isHeightFn_posLog _

theorem isHeightFn_devFn (Y : Matrix (Fin m) (Fin r) L) (x : Fin K₀ → L) :
    IsHeightFn R (devFn Y x) := by
  refine IsHeightFn.zero.max (IsHeightFn.max ?_ ?_)
  · exact ((((isHeightFn_lgEntry Y).add (isHeightFn_archLog _)).const_mul _).sub
      (isHeightFn_lgMinor Y)).add (isHeightFn_archLog _)
  · have h1 : IsHeightFn R fun v => (1 / r : ℝ) * lgMinor Y v := (isHeightFn_lgMinor Y).const_mul _
    have h2 := ((isHeightFn_lgEntry Y).add (isHeightFn_posLog (R := R) x)).sub h1
    simpa only [one_div, inv_mul_eq_div] using h2

/-- The function `P0160.devFn` is a bound for the deviation. -/
theorem dev_le_devFn (w : R.Ω) (hr : 0 < r) (Y : Matrix (Fin m) (Fin r) L) (x : Fin K₀ → L)
    (τ : L →+* L) : dev (R.abv w) r (lgEntry Y fun c => R.abv w (τ c))
      (lgMinor Y fun c => R.abv w (τ c)) ≤ devFn Y x fun c => R.abv w (τ c) := by
  rw [dev, log_archFactor w (pow_pos hr 3), log_archFactor w (Nat.factorial_pos r)]
  refine le_trans (le_of_eq ?_) ((le_max_left _ _).trans (le_max_right _ _))
  rw [archLog_comp, archLog_comp]

/-- The sum of the logarithms of an entry and of an element `x k`. -/
theorem entry_add_le_devFn (Y : Matrix (Fin m) (Fin r) L) (x : Fin K₀ → L) (v : L → ℝ) :
    lgEntry Y v + posLog x v ≤ lgMinor Y v / r + devFn Y x v := by
  have h1 : lgEntry Y v + posLog x v - lgMinor Y v / r ≤ devFn Y x v :=
    (le_max_right _ _).trans (le_max_right _ _)
  linarith

end AtomsHeight

namespace System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T : Subfield S.L} {Γ : CurvePoint S a b T}
  {R : S.H.Repr} {P : Finset ℚ} {m r : ℕ}

/-- The value of a polynomial with coefficients in a subring at a point with coordinates in the
subring. -/
theorem aevalAeval_mem {L : Type*} [Field L] {V : Subring L} {t z : L} (ht : t ∈ V) (hz : z ∈ V)
    {p : Polynomial (Polynomial L)} (hp : p ∈ polyRing V) : aevalAeval t z p ∈ V := by
  rw [aevalAeval_eq_eval₂_of_commRing, Polynomial.eval₂_eq_sum_range]
  refine sum_mem fun j _ => mul_mem ?_ (pow_mem hz j)
  change Polynomial.aeval t (p.coeff j) ∈ V
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [smul_eq_mul]
  exact mul_mem (hp i j) (pow_mem ht i)

theorem GoodMatrix.val_mem (M : GoodMatrix Γ R P m r) (hT : T ≤ S.sector a b {0}) (s i) :
    M.val s i ∈ S.sector a b {0} ⊔ S.sector a b P := by
  have h : S.sector a b {0} ≤ S.sector a b {0} ⊔ S.sector a b P := le_sup_left
  refine aevalAeval_mem (V := (S.sector a b {0} ⊔ S.sector a b P).toSubring)
    (h Γ.t_mem) (h Γ.z_mem) fun k l => ?_
  exact (sup_le_sup_right hT (S.sector a b P)) (M.mem s i k l)

/-- Clearing denominators gives a finite expansion without rescaling the norm of the matrix. -/
theorem GoodMatrix.exists_denom (M : GoodMatrix Γ R P m r) (hT : T ≤ S.sector a b {0}) :
    ∃ D₀ ∈ S.sector a b {0} ⊔ S.sector a b P, D₀ ≠ 0 ∧ ∀ s i,
      D₀ * M.val s i ∈ Subring.closure ((S.sector a b {0} : Set S.L) ∪ S.sector a b P) := by
  let c (p : Option (Fin m × Fin r)) := p.elim 1 fun q => M.val q.1 q.2
  have hc (p) : c p ∈ S.sector a b {0} ⊔ S.sector a b P := by
    cases p with
    | none => exact one_mem _
    | some q => exact M.val_mem hT q.1 q.2
  obtain ⟨D₀, hD₀, h⟩ := exists_common_denom hc
  refine ⟨D₀, ?_, hD₀, fun s i => h (some (s, i))⟩
  have h' := GoodMatrix.closure_le (T := S.sector a b {0}) P (h none)
  change D₀ * 1 ∈ S.sector a b {0} ⊔ S.sector a b P at h'
  rwa [mul_one] at h'

theorem GoodMatrix.val_det (M : GoodMatrix Γ R P m r) :
    ∃ f : Fin r → Fin m, (M.val.submatrix f id).det ≠ 0 := M.det

/-- The size of the matrix. -/
noncomputable def GoodMatrix.size (M : GoodMatrix Γ R P m r) (v : S.L → ℝ) : ℝ :=
  lgEntry M.val v + (1 / r : ℝ) * |lgMinor M.val v|

/-- A bound for the values of an adapted basis from below. -/
noncomputable def GoodMatrix.low (M : GoodMatrix Γ R P m r) (v : S.L → ℝ) : ℝ :=
  max 0 (r * lgEntry M.val v - lgMinor M.val v)

theorem GoodMatrix.isHeightFn_size (M : GoodMatrix Γ R P m r) : IsHeightFn R M.size :=
  (isHeightFn_lgEntry M.val).add ((isHeightFn_lgMinor M.val).abs.const_mul _)

theorem GoodMatrix.size_nonneg (M : GoodMatrix Γ R P m r) (v : AbsoluteValue S.L ℝ) :
    0 ≤ M.size v := add_nonneg (lgEntry_nonneg v _) (by positivity)

theorem GoodMatrix.isHeightFn_low (M : GoodMatrix Γ R P m r) : IsHeightFn R M.low :=
  IsHeightFn.zero.max (((isHeightFn_lgEntry _).const_mul _).sub (isHeightFn_lgMinor _))

theorem GoodMatrix.low_nonneg (M : GoodMatrix Γ R P m r) (v : S.L → ℝ) : 0 ≤ M.low v :=
  le_max_left _ _

/-- **The choices that do not depend on the number of copies**, see the explanation at the head of
the file. -/
structure Setup (M : GoodMatrix Γ R P m r) where
  /-- The common denominator of the entries. -/
  D₀ : S.L
  D₀_mem : D₀ ∈ S.sector a b {0} ⊔ S.sector a b P
  D₀_ne : D₀ ≠ 0
  /-- The number of the elements `x k`. -/
  K₀ : ℕ
  /-- The elements with the position `0`. -/
  x : Fin K₀ → S.L
  /-- The coefficients of the entries. -/
  φ : Fin K₀ → Matrix (Fin m) (Fin r) S.L
  x_mem : ∀ k, x k ∈ S.sector a b {0}
  φ_mem : ∀ k s i, φ k s i ∈ S.sector a b P
  val_eq : ∀ s i, D₀ * M.val s i = ∑ k, x k * φ k s i
  /-- The length of the tuple `θ`. -/
  cK : ℕ
  /-- The tuple of elements with support outside of the interval. -/
  θ : Fin cK → S.L
  θ_mem : ∀ i, θ i ∈ S.sector a b ∅
  two : ∃ i, θ i = 2
  /-- The multiple of the height function of `θ`. -/
  C : ℕ
  /-- The inverse of the error in the inequality of Hoeffding. -/
  N₀ : ℕ
  N₀_pos : 0 < N₀
  /-- The number of the bases. -/
  Nμ : ℕ
  /-- The bases. -/
  μ : Fin Nμ → Matrix (Fin r) (Fin r) S.L
  /-- The inverse matrices. -/
  μ' : Fin Nμ → Matrix (Fin r) (Fin r) S.L
  μ_mul : ∀ t, μ t * μ' t = 1
  μ_mem : ∀ t i j, μ t i j ∈ S.sector a b {0} ⊔ S.sector a b P
  μ'_mem : ∀ t i j, μ' t i j ∈ S.sector a b {0} ⊔ S.sector a b P

namespace Setup

variable {M : GoodMatrix Γ R P m r} (U : Setup M)

/-- The height function of the tuple `θ`. -/
noncomputable def g : (S.L → ℝ) → ℝ := posLog U.θ

/-- The bound for the deviation. -/
noncomputable def u : (S.L → ℝ) → ℝ := devFn M.val (fun k => U.x k / U.D₀)

/-- The absolute values to which one of the bases is adapted. -/
def good : Set (S.L → ℝ) := ⋃ t, {v | (∀ i j, v (U.μ t i j) ≤ 1) ∧ (∀ i j, v (U.μ' t i j) ≤ 1) ∧
  ∑ i, Real.log (⨆ s, v ((M.val * U.μ t) s i)) ≤ lgMinor M.val v}

/-- The absolute values that are trivial on the tuple `θ` and for which we have only the trivial
estimate. -/
def bad : Set (S.L → ℝ) := ({v | U.g v ≤ 0} ∩ {v | TrivOn v (S.sector a b {0})}ᶜ) ∩
  ({v | TrivOn v (S.sector a b ∅)} ∩ U.good)ᶜ

/-- The error for one copy. -/
noncomputable def err (v : S.L → ℝ) : ℝ :=
  {v | 0 < U.g v}.indicator (fun v => 2 * max 0 (U.u v - U.C * U.g v)) v +
    (1 / U.N₀ : ℝ) * (|lgMinor M.val v| + r * M.low v) + U.bad.indicator M.size v

theorem isHeightFn_g : IsHeightFn R U.g := isHeightFn_posLog _

theorem isHeightFn_u : IsHeightFn R U.u := isHeightFn_devFn _ _

theorem isHeightSet_trivOn [Countable S.L] (E : Subfield S.L) :
    IsHeightSet {v : S.L → ℝ | TrivOn v E} := IsHeightSet.trivial E

theorem isHeightSet_good : IsHeightSet U.good := by
  refine IsHeightSet.iUnion fun t => ?_
  have h1 (A : Matrix (Fin r) (Fin r) S.L) : IsHeightSet {v : S.L → ℝ | ∀ i j, v (A i j) ≤ 1} := by
    have h2 : {v : S.L → ℝ | ∀ i j, v (A i j) ≤ 1} = ⋂ i, ⋂ j, {v | v (A i j) ≤ 1} := by
      ext v
      simp
    rw [h2]
    exact IsHeightSet.iInter fun i => IsHeightSet.iInter fun j => IsHeightSet.abv_le_one _
  exact (h1 _).inter ((h1 _).inter (IsHeightSet.le (R := R)
    (IsHeightFn.sum _ fun i _ => IsHeightFn.log_iSup _) (isHeightFn_lgMinor _)))

theorem isHeightSet_bad [Countable S.L] : IsHeightSet U.bad :=
  ((IsHeightSet.le U.isHeightFn_g IsHeightFn.zero).inter (isHeightSet_trivOn _).compl).inter
    ((isHeightSet_trivOn _).inter U.isHeightSet_good).compl

theorem isHeightFn_err [Countable S.L] : IsHeightFn R U.err :=
  (((IsHeightFn.zero.max (U.isHeightFn_u.sub (U.isHeightFn_g.const_mul _))).const_mul 2).indicator'
    (IsHeightSet.pos U.isHeightFn_g)).add (((isHeightFn_lgMinor _).abs.add
      (M.isHeightFn_low.const_mul _)).const_mul _) |>.add
        (M.isHeightFn_size.indicator' U.isHeightSet_bad)

end Setup

/-! ### The existence -/

section Existence

variable [Countable S.L]

/-- **The places that are not trivial on a field.** Let `u` and `f` be height functions that are
not negative. There are a finite tuple `θ` of elements of the field `E`, which contains the number
`2`, and a number `C` such that the mean of `max 0 (u - C * posLog θ)` over the places where
`posLog θ` is positive is small, and also the mean of `f` over the other places that are not trivial
on `E`. -/
theorem exists_small_tuple (R : S.H.Repr) {u f : (S.L → ℝ) → ℝ} (hu : IsHeightFn R u)
    (hf : IsHeightFn R f) (hu0 : ∀ w, 0 ≤ u (R.abv w)) (hf0 : ∀ w, 0 ≤ f (R.abv w))
    (E : Subfield S.L) {η : ℝ} (hη : 0 < η) :
    ∃ (c : ℕ) (θ : Fin c → S.L) (C : ℕ), (∀ i, θ i ∈ E) ∧ (∃ i, θ i = 2) ∧
      mean R (fun v => {v | 0 < posLog θ v}.indicator (fun v => max 0 (u v - C * posLog θ v)) v +
        ({v | posLog θ v ≤ 0} ∩ {v | TrivOn v E}ᶜ).indicator f v) ≤ η := by
  obtain ⟨q, hq⟩ := exists_surjective_nat E
  let θ (N : ℕ) : Fin (N + 1) → S.L := Fin.cons 2 fun i => (q i : S.L)
  have hθE (N) (i) : θ N i ∈ E := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ofNat_mem E 2
    · exact (q i).2
  let F (N : ℕ) (v : S.L → ℝ) : ℝ :=
    {v | 0 < posLog (θ N) v}.indicator (fun v => max 0 (u v - N * posLog (θ N) v)) v +
      ({v | posLog (θ N) v ≤ 0} ∩ {v | TrivOn v E}ᶜ).indicator f v
  have hF (N) : IsHeightFn R (F N) := by
    refine IsHeightFn.add ?_ ?_
    · exact (IsHeightFn.zero.max (hu.sub ((isHeightFn_posLog _).const_mul _))).indicator'
        (IsHeightSet.pos (R := R) (isHeightFn_posLog _))
    · exact hf.indicator' ((IsHeightSet.le (isHeightFn_posLog (R := R) _) IsHeightFn.zero).inter
        (Setup.isHeightSet_trivOn _).compl)
  have h0 (N w) : 0 ≤ F N (R.abv w) := by
    refine add_nonneg (Set.indicator_apply_nonneg fun _ => le_max_left _ _)
      (Set.indicator_apply_nonneg fun _ => hf0 w)
  have hlim := tendsto_mean_zero hF (hu.add hf) (fun N => .of_forall fun w => ?_)
    (.of_forall fun w => ?_)
  · obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
    exact ⟨N + 1, θ N, N, hθE N, ⟨0, rfl⟩, hN.le⟩
  · rw [abs_of_nonneg (h0 N w)]
    refine add_le_add ((Set.indicator_le_self' (fun _ _ => le_max_left _ _) _).trans ?_)
      (Set.indicator_le_self' (fun _ _ => hf0 w) _)
    exact max_le (hu0 w) (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (posLog_nonneg _ _)))
  · refine tendsto_const_nhds.congr' ?_
    by_cases hw : TrivOn (R.abv w) E
    · refine .of_forall fun N => ?_
      have h1 : posLog (θ N) (R.abv w) = 0 := posLog_eq_zero _ fun i => hw.abv_le_one (hθE N i)
      have h2 : (R.abv w : S.L → ℝ) ∉ {v | 0 < posLog (θ N) v} := fun h => h.ne' h1
      have h3 : (R.abv w : S.L → ℝ) ∉ {v | posLog (θ N) v ≤ 0} ∩ {v | TrivOn v E}ᶜ :=
        fun h => h.2 hw
      simp only [F, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3, add_zero]
    · obtain ⟨c, hcE, hc⟩ : ∃ c ∈ E, 0 < Real.log (R.abv w c) := by
        simp only [TrivOn, not_forall] at hw
        obtain ⟨c, hcE, hc⟩ := hw
        rcases lt_or_gt_of_ne hc with h | h
        · refine ⟨c⁻¹, inv_mem hcE, ?_⟩
          rw [map_inv₀, Real.log_inv]
          linarith
        · exact ⟨c, hcE, h⟩
      obtain ⟨N₁, hN₁⟩ := hq ⟨c, hcE⟩
      obtain ⟨N₂, hN₂⟩ := exists_nat_ge (u (R.abv w) / Real.log (R.abv w c))
      filter_upwards [eventually_ge_atTop (N₁ + 1), eventually_ge_atTop N₂] with N h1 h2
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [map_zero, Real.log_zero] at hc
        exact hc.false
      have h3 : Real.log (R.abv w c) ≤ posLog (θ N) (R.abv w) := by
        rw [Real.log_le_iff_le_exp ((R.abv w).pos hc0)]
        have h4 := abv_le_exp_posLog (R.abv w) (θ N) (Fin.succ ⟨N₁, by omega⟩)
        have h5 : θ N (Fin.succ ⟨N₁, by omega⟩) = c := by
          change ((q N₁ : E) : S.L) = c
          rw [hN₁]
        rwa [h5] at h4
      have h4 : 0 < posLog (θ N) (R.abv w) := hc.trans_le h3
      have h5 : (R.abv w : S.L → ℝ) ∉ {v | posLog (θ N) v ≤ 0} ∩ {v | TrivOn v E}ᶜ :=
        fun h => h4.not_ge h.1
      have h6 : u (R.abv w) - N * posLog (θ N) (R.abv w) ≤ 0 := by
        rw [div_le_iff₀ hc] at hN₂
        have h7 : (N₂ : ℝ) * Real.log (R.abv w c) ≤ N * posLog (θ N) (R.abv w) :=
          mul_le_mul (by exact_mod_cast h2) h3 hc.le (Nat.cast_nonneg _)
        linarith
      simp only [F, Set.indicator_of_notMem h5, add_zero]
      rw [Set.indicator_of_mem (by exact h4), max_eq_left h6]

/-- **The existence of the choices that do not depend on the number of copies**, with a small error
for one copy. -/
theorem exists_setup (hT : T ≤ S.sector a b {0}) (M : GoodMatrix Γ R P m r) {η : ℝ} (hη : 0 < η) :
    ∃ U : Setup M, mean R U.err ≤ η ∧ 2 * (2 * U.C + 1) * mean R U.g ≤ U.N₀ * η := by
  classical
  obtain ⟨D₀, hD₀, hD₀ne, hval₀⟩ := M.exists_denom hT
  obtain ⟨K₀, x, φ, hx, hφ, hval⟩ := exists_expansion_of_closure
    (c := fun p : Fin m × Fin r => D₀ * M.val p.1 p.2) fun p => hval₀ p.1 p.2
  let u := devFn M.val fun k => x k / D₀
  have hu : IsHeightFn R u := isHeightFn_devFn _ _
  obtain ⟨cK, θ, C, hθ, h2, hmean⟩ := exists_small_tuple R hu M.isHeightFn_size
    (fun w => devFn_nonneg _ _ _) (fun w => M.size_nonneg _) (S.sector a b ∅)
    (by positivity : 0 < η / 6)
  -- the number `N₀`
  let l (v : S.L → ℝ) : ℝ := |lgMinor M.val v| + r * M.low v
  have hl : IsHeightFn R l := (isHeightFn_lgMinor _).abs.add (M.isHeightFn_low.const_mul _)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (max (mean R l / (η / 3))
    (2 * (2 * C + 1) * mean R (posLog θ) / η))
  have hN₁' : max (mean R l / (η / 3)) (2 * (2 * C + 1) * mean R (posLog θ) / η) ≤ (N₁ + 1 : ℕ) :=
    hN₁.trans (by exact_mod_cast N₁.le_succ)
  have hN₂ : mean R l ≤ (N₁ + 1 : ℕ) * (η / 3) :=
    (div_le_iff₀ (by positivity)).1 ((le_max_left _ _).trans hN₁')
  have hN₃ : 2 * (2 * C + 1) * mean R (posLog θ) ≤ (N₁ + 1 : ℕ) * η :=
    (div_le_iff₀ hη).1 ((le_max_right _ _).trans hN₁')
  -- the list of the bases
  have hV : MeasurableSet {w : R.Ω | IsTrivial R a b ∅ w ∧ ¬ IsTrivial R a b {0} w} :=
    (measurableSet_isTrivial R ∅).inter (measurableSet_isTrivial R {0}).compl
  obtain ⟨Nμ, μ, μ', h3, h4, h5⟩ := exists_adapted_list R (M.val_mem hT) M.val_det hV
    (fun w hw => hw.1.isNonarchimedean) M.isHeightFn_size.integrable_abv
    (by positivity : 0 < η / 3)
  let U : Setup M := {
    D₀ := D₀
    D₀_mem := hD₀
    D₀_ne := hD₀ne
    K₀ := K₀
    x := x
    φ := fun k => Matrix.of fun s i => φ k (s, i)
    x_mem := hx
    φ_mem := fun k s i => hφ k (s, i)
    val_eq := fun s i => hval (s, i)
    cK := cK
    θ := θ
    θ_mem := hθ
    two := h2
    C := C
    N₀ := N₁ + 1
    N₀_pos := N₁.succ_pos
    Nμ := Nμ
    μ := μ
    μ' := μ'
    μ_mul := h3
    μ_mem := fun t i j => (h4 t i j).1
    μ'_mem := fun t i j => (h4 t i j).2 }
  refine ⟨U, ?_, hN₃⟩
  -- the three parts of the error
  let f₁ (v : S.L → ℝ) : ℝ :=
    {v | 0 < posLog θ v}.indicator (fun v => max 0 (u v - C * posLog θ v)) v +
      ({v | posLog θ v ≤ 0} ∩ {v | TrivOn v (S.sector a b ∅)}ᶜ).indicator M.size v
  let B : Set (S.L → ℝ) := {v | TrivOn v (S.sector a b ∅)} ∩ {v | TrivOn v (S.sector a b {0})}ᶜ ∩
    U.goodᶜ
  have hB : IsHeightSet B := ((Setup.isHeightSet_trivOn _).inter
    (Setup.isHeightSet_trivOn _).compl).inter U.isHeightSet_good.compl
  have hf₁ : IsHeightFn R f₁ := by
    refine IsHeightFn.add ?_ ?_
    · exact (IsHeightFn.zero.max (hu.sub ((isHeightFn_posLog _).const_mul _))).indicator'
        (IsHeightSet.pos (R := R) (isHeightFn_posLog _))
    · exact M.isHeightFn_size.indicator' ((IsHeightSet.le (isHeightFn_posLog (R := R) _)
        IsHeightFn.zero).inter (Setup.isHeightSet_trivOn _).compl)
  have hB' := M.isHeightFn_size.indicator' hB
  have h6 : mean R U.err ≤ mean R fun v => 2 * f₁ v + (1 / (N₁ + 1 : ℕ) : ℝ) * l v +
      B.indicator M.size v := by
    refine mean_mono U.isHeightFn_err (((hf₁.const_mul _).add (hl.const_mul _)).add hB')
      (.of_forall fun w => ?_)
    have h7 := M.size_nonneg (R.abv w)
    have h8 : U.bad.indicator M.size (R.abv w) ≤
        2 * ({v | posLog θ v ≤ 0} ∩ {v | TrivOn v (S.sector a b ∅)}ᶜ).indicator M.size
          (R.abv w) + B.indicator M.size (R.abv w) := by
      have h9 : 0 ≤ ({v | posLog θ v ≤ 0} ∩ {v | TrivOn v (S.sector a b ∅)}ᶜ).indicator M.size
          (R.abv w) := Set.indicator_apply_nonneg fun _ => h7
      have h10 : 0 ≤ B.indicator M.size (R.abv w) := Set.indicator_apply_nonneg fun _ => h7
      by_cases hw : (R.abv w : S.L → ℝ) ∈ U.bad
      · rw [Set.indicator_of_mem hw]
        by_cases hK : TrivOn (R.abv w) (S.sector a b ∅)
        · have h11 : (R.abv w : S.L → ℝ) ∈ B := ⟨⟨hK, hw.1.2⟩, fun h => hw.2 ⟨hK, h⟩⟩
          rw [Set.indicator_of_mem h11]
          linarith
        · rw [Set.indicator_of_mem (s := {v | posLog θ v ≤ 0} ∩ _) ⟨hw.1.1, hK⟩]
          linarith
      · rw [Set.indicator_of_notMem hw]
        positivity
    have h9 : {v | 0 < U.g v}.indicator (fun v => 2 * max 0 (U.u v - U.C * U.g v)) (R.abv w) =
        2 * {v | 0 < posLog θ v}.indicator (fun v => max 0 (u v - C * posLog θ v))
          (R.abv w) := Set.indicator_const_mul _ _ _ _
    change _ + _ + _ ≤ 2 * (_ + _) + _ + _
    rw [h9]
    change _ + (1 / (N₁ + 1 : ℕ) : ℝ) * l (R.abv w) + _ ≤ _
    linarith
  refine h6.trans ?_
  rw [mean_add ((hf₁.const_mul _).add (hl.const_mul _)) hB', mean_add (hf₁.const_mul _)
    (hl.const_mul _), mean_const_mul, mean_const_mul]
  have h7 : (1 / (N₁ + 1 : ℕ) : ℝ) * mean R l ≤ η / 3 := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact hN₂
  have h8 : mean R (B.indicator M.size) ≤ η / 3 := by
    refine le_trans ?_ h5
    have h9 : MeasurableSet {w : R.Ω | (R.abv w : S.L → ℝ) ∈ B} :=
      (Measurable.of_eval fun c => R.measurable_abv c) hB.measurable
    have h10 : mean R (B.indicator M.size) =
        ∫ w in {w | (R.abv w : S.L → ℝ) ∈ B}, |M.size (R.abv w)| ∂R.ν := by
      rw [← integral_indicator h9]
      refine integral_congr_ae (.of_forall fun w => ?_)
      by_cases hw : (R.abv w : S.L → ℝ) ∈ B
      · beta_reduce
        rw [Set.indicator_of_mem hw, Set.indicator_of_mem (by exact hw),
          abs_of_nonneg (M.size_nonneg _)]
      · beta_reduce
        rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (by exact hw)]
    rw [h10]
    refine setIntegral_mono_set M.isHeightFn_size.integrable_abv.abs.integrableOn
      (.of_forall fun w => abs_nonneg _) (Filter.EventuallySubset.of_subset ?_)
    rintro w ⟨hw, hw'⟩
    refine ⟨hw, fun t ht => hw' (Set.mem_iUnion.2 ⟨t, ht.1, ht.2.1, ?_⟩)⟩
    obtain ⟨f, hf⟩ := M.val_det
    have hμ : (μ t).det ≠ 0 := left_ne_zero_of_mul_eq_one
      (by rw [← det_mul, h3, det_one] : (μ t).det * (μ' t).det = 1)
    have h11 (i) : 0 < ⨆ s, R.abv w ((M.val * μ t) s i) := by
      obtain ⟨s, hs⟩ := exists_ne_zero_of_minor hf hμ i
      exact ((R.abv w).pos hs).trans_le (le_iSup_of_finite
        (fun s => R.abv w ((M.val * μ t) s i)) s)
    have h12 := Real.log_le_log (Finset.prod_pos fun i _ => h11 i) ht.2.2
    rwa [Real.log_prod fun i _ => (h11 i).ne'] at h12
  linarith

end Existence

end System

end P0160
