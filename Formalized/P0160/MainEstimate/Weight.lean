module

public import Formalized.P0160.MainEstimate.Setup

/-!
# The weight of a node

Let `Y j`, for `j < n`, be matrices with `r` columns, let `x j` be tuples, and let `θ` be a tuple
whose height function `g` is positive at all Archimedean places. The weight `P0160.wFn` is the mean
of the logarithms of the largest minors of the `Y j` over `r`, plus a term that is positive only if
the deviations of the `Y j` from their means are large in comparison with `g`. With this weight the
tensor product of the `Y j` and the monomials in the `x j` are bounded by a multiple of `n * g`
(`P0160.sum_entry_sub_wFn_le`), and by a small multiple of `n * g` on the vectors that satisfy few
linear conditions (`P0160.sum_excess_sub_wFn_le`). The weight is only slightly larger than the mean
(`P0160.wFn_le`).
-/

@[expose] public section

open P0102 Matrix

universe w

namespace P0160

section Basic

variable {L : Type*} [Field L] {n m r K₀ cK : ℕ}

/-- The weight of a node, see the explanation at the head of the file. -/
noncomputable def wFn (Y : Fin n → Matrix (Fin m) (Fin r) L) (x : Fin n → Fin K₀ → L)
    (θ : Fin cK → L) (C N₀ : ℕ) (v : L → ℝ) : ℝ :=
  ∑ j, lgMinor (Y j) v / r +
    max 0 (2 * ∑ j, max 0 (devFn (Y j) (x j) v - C * posLog θ v) - n * posLog θ v / N₀)

variable {Y : Fin n → Matrix (Fin m) (Fin r) L} {x : Fin n → Fin K₀ → L} {θ : Fin cK → L}
  {C N₀ : ℕ}

theorem devFn_comp (Y : Matrix (Fin m) (Fin r) L) (x : Fin K₀ → L) (τ : L →+* L) (v : L → ℝ) :
    devFn Y x (fun c => v (τ c)) = devFn (Y.map τ) (fun i => τ (x i)) v := by
  simp only [devFn, lgEntry_comp, lgMinor_comp, archLog_comp, posLog_comp]

theorem wFn_comp (τ : L →+* L) (v : L → ℝ) : wFn Y x θ C N₀ (fun c => v (τ c)) =
    wFn (fun j => (Y j).map τ) (fun j i => τ (x j i)) (fun i => τ (θ i)) C N₀ v := by
  simp only [wFn, devFn_comp, lgMinor_comp, posLog_comp]

/-- The determinant of a matrix with entries in a subfield. -/
theorem det_mem_subfield {κ : Type*} [Fintype κ] [DecidableEq κ] {F : Subfield L}
    {A : Matrix κ κ L} (hA : ∀ i j, A i j ∈ F) : A.det ∈ F := by
  rw [det_apply]
  refine sum_mem fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact mul_mem (intCast_mem F _) (prod_mem fun i _ => hA _ _)

theorem isTupleFn_lgMinor {F : Subfield L} {Y : Matrix (Fin m) (Fin r) L} (hY : ∀ s i, Y s i ∈ F)
    (hdet : ∃ f : Fin r → Fin m, (Y.submatrix f id).det ≠ 0) : IsTupleFn F (lgMinor Y) :=
  IsTupleFn.log_iSup (Function.ne_iff.2 hdet) fun _ => det_mem_subfield fun _ _ => hY _ _

theorem isTupleFn_devFn {F : Subfield L} [IsAlgClosed F] (hr : 0 < r)
    {Y : Matrix (Fin m) (Fin r) L} (hY : ∀ s i, Y s i ∈ F)
    (hdet : ∃ f : Fin r → Fin m, (Y.submatrix f id).det ≠ 0) {x : Fin K₀ → L}
    (hx : ∀ i, x i ∈ F) : IsTupleFn F (devFn Y x) := by
  have h1 : IsTupleFn F (lgEntry Y) := isTupleFn_posLog fun p => hY _ _
  have h2 := isTupleFn_lgMinor hY hdet
  exact IsTupleFn.zero.max ((((h1.add (isTupleFn_archLog F _)).nsmul r).sub h2 |>.add
    (isTupleFn_archLog F _)).max ((h1.add (isTupleFn_posLog hx)).sub (h2.div_natCast hr)))

/-- The weight is given by tuples over every algebraically closed field that contains all entries
of the matrices and tuples. -/
theorem isTupleFn_wFn {F : Subfield L} [IsAlgClosed F] (hr : 0 < r) (hN₀ : 0 < N₀)
    (hY : ∀ j s i, Y j s i ∈ F) (hdet : ∀ j, ∃ f : Fin r → Fin m, ((Y j).submatrix f id).det ≠ 0)
    (hx : ∀ j i, x j i ∈ F) (hθ : ∀ i, θ i ∈ F) : IsTupleFn F (wFn Y x θ C N₀) := by
  have h1 : IsTupleFn F (posLog θ) := isTupleFn_posLog hθ
  refine (IsTupleFn.sum _ fun j _ => (isTupleFn_lgMinor (hY j) (hdet j)).div_natCast hr).add
    (IsTupleFn.zero.max (IsTupleFn.sub ?_ ((h1.nsmul n).div_natCast hN₀)))
  exact (IsTupleFn.sum _ fun j _ => IsTupleFn.zero.max
    ((isTupleFn_devFn hr (hY j) (hdet j) (hx j)).sub (h1.nsmul C))).nsmul 2

theorem dependsOn_lgMinor {E : Subfield L} {Y : Matrix (Fin m) (Fin r) L} (hY : ∀ s i, Y s i ∈ E) :
    DependsOn (lgMinor Y) (E : Set L) :=
  dependsOn_log_iSup fun _ => det_mem_subfield fun _ _ => hY _ _

/-- The weight depends only on the absolute values of the elements of every subfield that contains
all entries of the matrices and tuples. -/
theorem dependsOn_wFn {E : Subfield L} (hY : ∀ j s i, Y j s i ∈ E) (hx : ∀ j i, x j i ∈ E)
    (hθ : ∀ i, θ i ∈ E) : DependsOn (wFn Y x θ C N₀) (E : Set L) := fun v v' h => by
  have h1 (j) : lgMinor (Y j) v = lgMinor (Y j) v' := dependsOn_lgMinor (hY j) h
  have h2 (j) : lgEntry (Y j) v = lgEntry (Y j) v' :=
    dependsOn_posLog (c := fun p : Fin m × Fin r => Y j p.1 p.2) (fun p => hY j _ _) h
  have h3 (j) : posLog (x j) v = posLog (x j) v' := dependsOn_posLog (hx j) h
  have h4 : posLog θ v = posLog θ v' := dependsOn_posLog hθ h
  have h5 (N : ℕ) : archLog N v = archLog N v' := dependsOn_archLog E N h
  simp only [wFn, devFn, h1, h2, h3, h4, h5]

end Basic

section Height

variable {e : ℝ} {L : Type w} [Field L] {H : GVFHeight e L} {R : H.Repr} {n m r K₀ cK : ℕ}
  {Y : Fin n → Matrix (Fin m) (Fin r) L} {x : Fin n → Fin K₀ → L} {θ : Fin cK → L} {C N₀ : ℕ}

theorem isHeightFn_wFn : IsHeightFn R (wFn Y x θ C N₀) := by
  have h1 : IsHeightFn R (posLog θ) := isHeightFn_posLog _
  have h2 : IsHeightFn R fun v => ∑ j, (1 / r : ℝ) * lgMinor (Y j) v +
      max 0 (2 * ∑ j, max 0 (devFn (Y j) (x j) v - C * posLog θ v) -
        (n / N₀ : ℝ) * posLog θ v) := by
    refine (IsHeightFn.sum _ fun j _ => (isHeightFn_lgMinor _).const_mul _).add
      (IsHeightFn.zero.max (IsHeightFn.sub ?_ (h1.const_mul _)))
    exact (IsHeightFn.sum _ fun j _ => IsHeightFn.zero.max
      ((isHeightFn_devFn _ _).sub (h1.const_mul _))).const_mul _
  refine (funext fun v => ?_ : (fun v => _) = wFn Y x θ C N₀) ▸ h2
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => by ring) (congrArg (max 0) ?_)
  ring

/-- The excess of the deviation. -/
theorem excess_le {t u c : ℝ} (h : t ≤ u) : excess (2 * c) t ≤ 2 * max 0 (u - c) := by
  have h1 := le_max_left 0 (u - c)
  have h2 := le_max_right 0 (u - c)
  unfold excess
  split_ifs with h3
  · linarith
  · linarith

variable (Y x θ C N₀)

/-- The weight compensates the excess of the deviations. -/
theorem sum_excess_sub_wFn_le (w : R.Ω) (hr : 0 < r) (τ : L →+* L) :
    ∑ j, lgMinor (Y j) (fun c => R.abv w (τ c)) / r +
      (1 / N₀ : ℝ) * n * (2 * (C * posLog θ fun c => R.abv w (τ c))) +
        ∑ j, excess (2 * (C * posLog θ fun c => R.abv w (τ c))) (dev (R.abv w) r
          (lgEntry (Y j) fun c => R.abv w (τ c)) (lgMinor (Y j) fun c => R.abv w (τ c))) -
            wFn Y x θ C N₀ (fun c => R.abv w (τ c)) ≤
              (1 / N₀ : ℝ) * n * ((2 * C + 1) * posLog θ fun c => R.abv w (τ c)) := by
  have hg : 0 ≤ posLog θ fun c => R.abv w (τ c) :=
    posLog_nonneg ((R.abv w).comp τ.injective) θ
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    excess_le (c := C * posLog θ fun c => R.abv w (τ c)) (dev_le_devFn w hr (Y j) (x j) τ)
  rw [← Finset.mul_sum] at h1
  have h2 := le_max_right 0 (2 * ∑ j, max 0 (devFn (Y j) (x j) (fun c => R.abv w (τ c)) -
    C * posLog θ fun c => R.abv w (τ c)) - n * (posLog θ fun c => R.abv w (τ c)) / N₀)
  have h3 : n * (posLog θ fun c => R.abv w (τ c)) / N₀ =
      (1 / N₀ : ℝ) * n * posLog θ fun c => R.abv w (τ c) := by ring
  rw [wFn]
  rw [h3] at h2 ⊢
  linarith

/-- The entries of the tensor product and the monomials, divided by the weight. -/
theorem sum_entry_sub_wFn_le (hN₀ : 0 < N₀) (v : AbsoluteValue L ℝ) :
    ∑ j, (lgEntry (Y j) v + posLog (x j) v) - wFn Y x θ C N₀ v ≤ n * ((C + 1) * posLog θ v) := by
  have hg : 0 ≤ posLog θ v := posLog_nonneg v θ
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    (entry_add_le_devFn (Y j) (x j) v).trans (add_le_add_right
      (sub_le_iff_le_add'.1 (le_max_right 0 (devFn (Y j) (x j) v - C * posLog θ v))) _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  have h2 := le_max_right 0 (2 * ∑ j, max 0 (devFn (Y j) (x j) v - C * posLog θ v) -
    n * posLog θ v / N₀)
  have h3 : 0 ≤ ∑ j, max 0 (devFn (Y j) (x j) v - C * posLog θ v) :=
    Finset.sum_nonneg fun j _ => le_max_left _ _
  have h4 : n * posLog θ v / N₀ ≤ n * posLog θ v :=
    div_le_self (mul_nonneg n.cast_nonneg hg) (by exact_mod_cast hN₀)
  rw [wFn, Finset.sum_add_distrib]
  linarith

/-- The weight is only slightly larger than the mean. -/
theorem wFn_le (v : AbsoluteValue L ℝ) : wFn Y x θ C N₀ v ≤ ∑ j, lgMinor (Y j) v / r +
    2 * ∑ j, max 0 (devFn (Y j) (x j) v - C * posLog θ v) := by
  have h1 : 0 ≤ n * posLog θ v / N₀ :=
    div_nonneg (mul_nonneg n.cast_nonneg (posLog_nonneg v θ)) N₀.cast_nonneg
  have h3 : 0 ≤ ∑ j, max 0 (devFn (Y j) (x j) v - C * posLog θ v) :=
    Finset.sum_nonneg fun j _ => le_max_left _ _
  exact add_le_add le_rfl (max_le (by linarith) (by linarith))

end Height

end P0160
