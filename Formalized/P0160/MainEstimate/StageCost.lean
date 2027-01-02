module

public import Formalized.P0160.MainEstimate.StageDom

/-!
# The volume for a given number of copies

Let `B` be the data for `n` copies (`P0160.System.Stage`), and let `s` be the number of the columns
of the matrix `Z * A` of the block. We estimate `log (wminor (Z * A)) / s + c` at almost every
place, where `c` is the function in the comparison of the norms. The result is the function
`P0160.System.Stage.total`, which is the sum over the copies `j` of the logarithms of the largest
minors, divided by `r`, and of several error terms (`P0160.System.Stage.ae_cost`).

* At all places the minors of `Z * A` are bounded by the minors of `Z` and the columns of `f`
  (`P0160.System.Stage.log_wminor_mul_le`).
* At the places that are not trivial on the elements with the position `0` we use the conditions
  that belong to the nodes (`P0160.System.Stage.log_wminor_Z_le`).
* At the places that are trivial on the elements with the position `0`, but not on the field of the
  coefficients, only one copy is active (`P0160.System.Stage.ae_log_wminor_active`).
* At the other places everything is integral, and we use the isometry property of the matrix.
-/

@[expose] public section

open P0102 MeasureTheory Matrix Polynomial

universe w

namespace P0160.System.Stage

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T : Subfield S.L} {Γ : CurvePoint S a b T}
  {R : S.H.Repr} {P : Finset ℚ} {m r : ℕ} {M : GoodMatrix Γ R P m r} {U : Setup M}
  {ζ : PowerSeries S.L} (B : Stage U ζ)

/-- The weights of the rows of `Z` without the common summand `lT`. -/
noncomputable def ω' (s : B.Row) (v : S.L → ℝ) : ℝ := B.ω s v - B.lT v

/-- The sum of the logarithms of the largest entries of the columns of `f`. -/
noncomputable def hsum (v : S.L → ℝ) : ℝ := ∑ c, Real.log (⨆ i, v (B.f i c))

theorem isHeightFn_ω' (s) : IsHeightFn R (B.ω' s) := (B.isHeightFn_ω s).sub B.isHeightFn_lT

theorem isHeightFn_hsum : IsHeightFn R B.hsum := IsHeightFn.sum _ fun _ _ => IsHeightFn.log_iSup _

theorem f_ne_zero (c) : (fun i => B.f i c) ≠ 0 := by
  obtain ⟨g, hg⟩ := B.f_det
  obtain ⟨i, hi⟩ : ∃ i, B.f (g i) c ≠ 0 := by
    by_contra! h
    exact hg (det_eq_zero_of_column_eq_zero c h)
  exact Function.ne_iff.2 ⟨g i, hi⟩

theorem ω'_inl (q) (v : S.L → ℝ) : B.ω' (.inl q) v = 0 := sub_self _

theorem one_le_wminor (v : AbsoluteValue S.L ℝ) : 1 ≤ wminor v B.Z B.ω' := by
  have h1 := le_wminor v B.Z B.ω' Sum.inl
  have h2 : B.Z.submatrix Sum.inl id = 1 := by
    ext i j
    change (Pi.single i 1 : B.KD × (Fin B.n → Fin r) → S.L) j = _
    rw [Pi.single_apply, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  have h3 : ∑ i, B.ω' (.inl i) v = 0 := Finset.sum_eq_zero fun i _ => B.ω'_inl i v
  rwa [h2, det_one, map_one, h3, Real.exp_zero, mul_one] at h1

/-- **The minors of the product** `Z * A`. -/
theorem log_wminor_mul_le (w : R.Ω) :
    Real.log (wminor (R.abv w) (B.Z * B.A) B.ω) / Fintype.card (B.KD × Fin B.k) ≤
      B.lT (R.abv w) + archLog (Fintype.card (B.KD × (Fin B.n → Fin r))) (R.abv w) +
        (1 / B.k : ℝ) * B.hsum (R.abv w) +
          (1 / Fintype.card (B.KD × Fin B.k) : ℝ) * Real.log (wminor (R.abv w) B.Z B.ω') := by
  classical
  have hδ : 0 < Fintype.card B.KD := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_pos B.D_pos Γ.natDegree_pos
  have hkd : (0 : ℝ) < Fintype.card B.KD := by exact_mod_cast hδ
  have hk : (0 : ℝ) < B.k := by exact_mod_cast B.k_pos
  have hs : (Fintype.card (B.KD × Fin B.k) : ℝ) = Fintype.card B.KD * B.k := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  set v := R.abv w with hv
  -- the common summand of the weights
  have h1 : wminor v (B.Z * B.A) B.ω =
      Real.exp (Fintype.card (B.KD × Fin B.k) * B.lT v) * wminor v (B.Z * B.A) B.ω' := by
    rw [wminor, wminor, Real.mul_iSup_of_nonneg (Real.exp_pos _).le]
    refine iSup_congr fun f => ?_
    have h2 : ∑ i, B.ω (f i) v = Fintype.card (B.KD × Fin B.k) * B.lT v + ∑ i, B.ω' (f i) v := by
      simp only [ω', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [h2, Real.exp_add]
    ring
  have hM := B.one_le_wminor v
  let α (c : B.KD × Fin B.k) : ℝ := ⨆ i, v (B.f i c.2)
  have hα (c) : 0 < α c := iSup_abv_pos v (B.f_ne_zero c.2)
  have h2 := wminor_mul_le_columns (v := v) (Z := B.Z) (ω := B.ω') (A := B.A) (α := α)
    (fun c => (hα c).le) (fun p c => by
      change v (if p.1 = c.1 then B.f p.2 c.2 else 0) ≤ _
      split_ifs
      · exact le_iSup_of_finite (fun i => v (B.f i c.2)) p.2
      · rw [map_zero]
        exact (hα c).le) (zero_le_one.trans hM) fun f g => sub_minor_le (v := v) (fun k =>
          ⟨.inl k, rfl, (B.ω'_inl k v).ge⟩) f g
  obtain ⟨g, hg⟩ := B.det_ne_zero
  have h3 : 0 < wminor v (B.Z * B.A) B.ω' := wminor_pos v hg
  have hRk : 0 < Fintype.card (B.KD × (Fin B.n → Fin r)) := by
    obtain ⟨g, hg⟩ := B.f_det
    have h4 : Nonempty (Fin B.n → Fin r) := ⟨g ⟨0, B.k_pos⟩⟩
    rw [Fintype.card_prod]
    exact Nat.mul_pos hδ Fintype.card_pos
  have h4 := Real.log_le_log h3 h2
  have h5 : 0 < archFactor v (Fintype.card (B.KD × (Fin B.n → Fin r))) := archFactor_pos hRk
  have h6 : ∑ c, Real.log (α c) = Fintype.card B.KD * B.hsum v := by
    rw [Fintype.sum_prod_type]
    simp only [α, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [archFactor_pow, Real.log_mul (pow_pos h5 _).ne' (mul_pos (Finset.prod_pos fun c _ => hα c)
    (zero_lt_one.trans_le hM)).ne', Real.log_mul (Finset.prod_pos fun c _ => hα c).ne'
      (zero_lt_one.trans_le hM).ne', Real.log_pow, Real.log_prod fun c _ => (hα c).ne', h6,
        log_archFactor w hRk] at h4
  rw [h1, Real.log_mul (Real.exp_pos _).ne' h3.ne', Real.log_exp, hs, div_le_iff₀ (by positivity)]
  rw [hs] at h4
  refine (add_le_add_right h4 _).trans_eq ?_
  field_simp
  ring

/-! ### The minors of `Z` -/

/-- The error that belongs to the matrix of the multiplication. -/
noncomputable def errT (v : S.L → ℝ) : ℝ :=
  max 0 (posLog (fun p : ((Fin B.n → Fin m) × (Fin B.D'' × Fin Γ.G.natDegree)) ×
    (B.KD × (Fin B.n → Fin r)) => B.vert p.1 p.2) v - B.lT v)

/-- The bound for the logarithm of the largest minor of `Z`, for an error function `f`. -/
noncomputable def bound (f : (S.L → ℝ) → ℝ) (v : S.L → ℝ) : ℝ :=
  archLog (Fintype.card (B.KD × (Fin B.n → Fin r))).factorial v +
    Fintype.card (B.KD × (Fin B.n → Fin r)) *
      (archLog (r ^ B.n * r ^ B.n * r ^ B.n) v + archLog (r ^ B.n) v) +
        (Fintype.card (B.KD × (Fin B.n → Fin r)) *
          ((1 / U.N₀ : ℝ) * B.n * ((2 * U.C + 1) * U.g v) + f v) + Fintype.card B.KD *
            (B.kn * ((r : ℝ) ^ B.n * Real.exp (-((1 / U.N₀ : ℝ) ^ 2 * B.n / 4)))) *
              (B.n * ((U.C + 1) * U.g v) + f v))

theorem isHeightFn_errT : IsHeightFn R B.errT :=
  IsHeightFn.zero.max ((isHeightFn_posLog _).sub B.isHeightFn_lT)

theorem isHeightFn_bound {f : (S.L → ℝ) → ℝ} (h2 : IsHeightFn R f) :
    IsHeightFn R (B.bound f) := by
  have h1 := U.isHeightFn_g
  exact ((isHeightFn_archLog _).add (((isHeightFn_archLog _).add
    (isHeightFn_archLog _)).const_mul _)).add ((((h1.const_mul _).const_mul _).add h2).const_mul _
      |>.add ((((h1.const_mul _).const_mul _).add h2).const_mul _))

theorem g_comp_ρ (l) (v : S.L → ℝ) : U.g (fun c => v (S.shift (B.ρ l) c)) = U.g v := by
  rw [Setup.g, posLog_comp]
  congr 1
  funext i
  exact B.ρ_θ l i

theorem g_nonneg (v : AbsoluteValue S.L ℝ) : 0 ≤ U.g v := posLog_nonneg v _

theorem errT_nonneg (v : S.L → ℝ) : 0 ≤ B.errT v := le_max_left _ _

theorem ω'_node (t) (v : S.L → ℝ) :
    B.ω' (.inr (.inl t)) v = -B.W fun c => v (S.shift (B.ρ t.1) c) := by
  change (B.lT v - _) - B.lT v = _
  ring

theorem ω'_vert (t) (v : S.L → ℝ) : B.ω' (.inr (.inr t)) v = -B.lT v := zero_sub _

theorem val_minor (j) : ∃ f : Fin r → Fin m, ((B.val j).submatrix f id).det ≠ 0 :=
  exists_minor_copyMatrix M.val_det B.σ j

/-- **The minors of** `Z` at an arbitrary place. -/
theorem log_wminor_Z_le (w : R.Ω) (hr : 0 < r) :
    Real.log (wminor (R.abv w) B.Z B.ω') ≤ B.bound B.errT (R.abv w) := by
  classical
  have hN₀ : (1 : ℝ) ≤ U.N₀ := by exact_mod_cast U.N₀_pos
  have hg := g_nonneg (U := U) (R.abv w)
  let v (l : Fin B.kn) : AbsoluteValue S.L ℝ := (R.abv w).comp (S.shift (B.ρ l)).injective
  have hvg (l) : posLog U.θ (fun c => R.abv w (S.shift (B.ρ l) c)) = U.g (R.abv w) :=
    B.g_comp_ρ l _
  have hdet (l j) (f : Fin r → Fin m) :
      R.abv w (((B.val j).map (S.shift (B.ρ l))).submatrix f id).det =
        v l ((B.val j).submatrix f id).det :=
    congrArg (R.abv w) ((S.shift (B.ρ l)).map_det ((B.val j).submatrix f id)).symm
  refine log_wminor_stack_le w hr (fun l j => (B.val j).map (S.shift (B.ρ l)))
    (S := fun l j => lgEntry (B.val j) (v l)) (N := fun l j => lgMinor (B.val j) (v l))
    (W := fun l => B.W (v l)) (G := 2 * (U.C * U.g (R.abv w)))
    (fun l j s i => abv_le_exp_lgEntry (v l) (B.val j) s i)
    (fun l j f => (hdet l j f).trans_le (abv_minor_le (v l) (B.val_minor j) f)) (fun l j => ?_)
    (by positivity) (by positivity) ((div_le_one (by positivity)).2 hN₀) (by positivity)
    (by positivity) (B.errT_nonneg _) (fun l => ?_) (fun l => ?_) fun s => ?_
  · obtain ⟨f, hf⟩ := exists_abv_minor_eq (v l) (B.val_minor j)
    exact ⟨f, (hdet l j f).trans hf⟩
  · have h1 := sum_excess_sub_wFn_le B.val B.xDiv U.θ U.C U.N₀ w hr (S.shift (B.ρ l))
    rw [hvg] at h1
    exact h1
  · have h1 := sum_entry_sub_wFn_le B.val B.xDiv U.θ U.C U.N₀ U.N₀_pos (v l)
    have h2 : 0 ≤ ∑ j, posLog (B.xDiv j) (v l) :=
      Finset.sum_nonneg fun _ _ => posLog_nonneg _ _
    have h3 : posLog U.θ (v l) = U.g (R.abv w) := hvg l
    rw [Finset.sum_add_distrib, h3] at h1
    change _ - wFn B.val B.xDiv U.θ U.C U.N₀ (v l) ≤ _
    linarith
  · rcases s with q | t | t
    · refine .inr fun p => ?_
      rw [ω'_inl, Real.exp_zero, mul_one]
      refine le_trans ?_ (Real.one_le_exp (B.errT_nonneg _))
      change R.abv w ((Pi.single q 1 : B.KD × (Fin B.n → Fin r) → S.L) p) ≤ 1
      rw [Pi.single_apply]
      split_ifs
      · exact (map_one _).le
      · exact (map_zero _).le.trans zero_le_one
    · refine .inl ⟨t.1, t.2.1, t.2.2, fun p => ?_, B.ω'_node t _⟩
      change (if p.1 = t.2.1 then S.shift (B.ρ t.1) (tpow B.val t.2.2 p.2) else 0) = _
      rw [← tpow_map]
      rfl
    · refine .inr fun p => ?_
      have h1 := abv_le_exp_posLog (R.abv w) (fun p : ((Fin B.n → Fin m) ×
        (Fin B.D'' × Fin Γ.G.natDegree)) × (B.KD × (Fin B.n → Fin r)) => B.vert p.1 p.2) (t, p)
      refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ω'_vert]
      exact Real.exp_le_exp.2 (le_max_right _ _)

/-! ### The comparison function at the places that are not trivial on the position `0` -/

section Compare

theorem _root_.P0160.System.Setup.err_parts (U : Setup M) (v : AbsoluteValue S.L ℝ) :
    0 ≤ {v | 0 < U.g v}.indicator (fun v => 2 * max 0 (U.u v - U.C * U.g v)) v ∧
      0 ≤ (1 / U.N₀ : ℝ) * (|lgMinor M.val v| + r * M.low v) ∧ 0 ≤ U.bad.indicator M.size v := by
  have h1 := M.low_nonneg v
  refine ⟨Set.indicator_apply_nonneg fun _ => mul_nonneg zero_le_two (le_max_left _ _),
    by positivity, Set.indicator_apply_nonneg fun _ => M.size_nonneg v⟩

theorem _root_.P0160.System.Setup.err_nonneg (U : Setup M) (v : AbsoluteValue S.L ℝ) :
    0 ≤ U.err v := by
  obtain ⟨h1, h2, h3⟩ := U.err_parts v
  exact add_nonneg (add_nonneg h1 h2) h3

/-- The composition of a place with one of the shifts. -/
noncomputable abbrev cp (w : R.Ω) (j : Fin B.n) : AbsoluteValue S.L ℝ :=
  (R.abv w).comp (S.shift (B.σ j)).injective

theorem g_cp (ha : a < 0) (w : R.Ω) (j) : U.g (B.cp w j) = U.g (R.abv w) := by
  change posLog U.θ (fun c => R.abv w (S.shift (B.σ j) c)) = posLog U.θ (R.abv w)
  rw [posLog_comp]
  congr 1
  funext i
  exact shift_eq_self_of_mem_zero ha (B.copies.fix j)
    (sector_mono (Finset.empty_subset _) (U.θ_mem i))

theorem trivOn_cp (ha : a < 0) (w : R.Ω) (j) {E : Subfield S.L} (hE : E ≤ S.sector a b {0}) :
    TrivOn (B.cp w j) E ↔ TrivOn (R.abv w) E := by
  refine forall₂_congr fun c hc => ?_
  change Real.log (R.abv w (S.shift (B.σ j) c)) = 0 ↔ _
  rw [shift_eq_self_of_mem_zero ha (B.copies.fix j) (hE hc)]

variable [Countable S.L]

/-- **The comparison function** at the places that are not trivial on the elements with the position
`0`. -/
theorem ae_c₀_le (h0 : a < 0 ∧ 0 < b) (hT : T ≤ S.sector a b {0})
    (hP : ∀ p ∈ P, 0 < p ∧ p < b) : ∀ᵐ w ∂R.ν, ¬ IsTrivial R a b {0} w →
      B.c₀ (R.abv w) ≤ {v | 0 < U.g v}.indicator B.gain (R.abv w) +
        archLog (Fintype.card (Exponents U.K₀ B.n)) (R.abv w) +
          ∑ j, ((1 / r : ℝ) * lgMinor M.val (B.cp w j) + U.err (B.cp w j)) := by
  filter_upwards [ae_all_iff.2 fun j => ae_abv_shift_eq R h0 hP (B.copies.fix j)] with w h1 hA
  have hE0 : S.sector a b ∅ ≤ S.sector a b {0} := sector_mono (Finset.empty_subset _)
  have harch := archLog_nonneg R w (Fintype.card (Exponents U.K₀ B.n))
  by_cases hg : 0 < U.g (R.abv w)
  · -- the nodes
    have hg' : (R.abv w : S.L → ℝ) ∈ {v | 0 < U.g v} := hg
    rw [c₀, ite_eq_left hg', Set.indicator_of_mem hg']
    have h2 := wFn_le B.val B.xDiv U.θ U.C U.N₀ (R.abv w)
    have h3 (j) : lgMinor (B.val j) (R.abv w) / r +
        2 * max 0 (devFn (B.val j) (B.xDiv j) (R.abv w) - U.C * posLog U.θ (R.abv w)) ≤
          (1 / r : ℝ) * lgMinor M.val (B.cp w j) + U.err (B.cp w j) := by
      have h4 : lgMinor (B.val j) (R.abv w) = lgMinor M.val (B.cp w j) := (lgMinor_comp _ _ _).symm
      have h5 : devFn (B.val j) (B.xDiv j) (R.abv w) = U.u (B.cp w j) := by
        rw [B.xDiv_eq h0.1]
        exact (devFn_comp M.val (fun k => U.x k / U.D₀) (S.shift (B.σ j)) (R.abv w)).symm
      obtain ⟨-, h6, h7⟩ := U.err_parts (B.cp w j)
      have h8 : (B.cp w j : S.L → ℝ) ∈ {v | 0 < U.g v} := by
        change 0 < U.g (B.cp w j)
        rwa [B.g_cp h0.1]
      rw [Setup.err, Set.indicator_of_mem h8, h4, h5, B.g_cp h0.1]
      change _ + 2 * max 0 (_ - U.C * U.g (R.abv w)) ≤ _
      rw [one_div_mul_eq_div]
      linarith
    have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h3 j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
    have h5 := h2.trans h4
    change B.W (R.abv w) ≤ _ at h5
    linarith
  rw [c₀, ite_eq_right (show (R.abv w : S.L → ℝ) ∉ {v | 0 < U.g v} from hg),
    Set.indicator_of_notMem (show (R.abv w : S.L → ℝ) ∉ {v | 0 < U.g v} from hg), zero_add]
  refine le_trans ?_ (le_add_of_nonneg_left harch)
  -- the entries of the matrix have the same absolute values as their copies
  have hsame (hK : IsTrivial R a b ∅ w) (j) {c : S.L}
      (hc : c ∈ S.sector a b {0} ⊔ S.sector a b P) : B.cp w j c = R.abv w c := h1 j hK hA c hc
  have hminor (hK : IsTrivial R a b ∅ w) (j) : lgMinor M.val (B.cp w j) = lgMinor M.val (R.abv w) :=
    dependsOn_lgMinor (M.val_mem hT) fun c hc => hsame hK j hc
  split_ifs with hgood
  · -- the conditions for unbalanced words
    have hlow (j) : M.low (B.cp w j) = M.low (R.abv w) := by
      have h3 : lgEntry M.val (B.cp w j) = lgEntry M.val (R.abv w) :=
        dependsOn_posLog (c := fun p : Fin m × Fin r => M.val p.1 p.2) (fun p => M.val_mem hT _ _)
          fun c hc => hsame hgood.1 j hc
      rw [GoodMatrix.low, GoodMatrix.low, h3, hminor hgood.1]
    have h3 (j) : (1 / r : ℝ) * lgMinor M.val (R.abv w) +
        (1 / U.N₀ : ℝ) * (lgMinor M.val (R.abv w) + r * M.low (R.abv w)) ≤
          (1 / r : ℝ) * lgMinor M.val (B.cp w j) + U.err (B.cp w j) := by
      obtain ⟨h6, -, h7⟩ := U.err_parts (B.cp w j)
      have h8 : (1 / U.N₀ : ℝ) * (lgMinor M.val (R.abv w) + r * M.low (R.abv w)) ≤
          (1 / U.N₀ : ℝ) * (|lgMinor M.val (R.abv w)| + r * M.low (R.abv w)) := by
        gcongr
        exact le_abs_self _
      rw [Setup.err, hminor hgood.1, hlow]
      linarith
    have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h3 j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    refine le_trans (le_of_eq ?_) h4
    ring
  · -- the trivial estimate
    refine Finset.sum_le_sum fun j _ => ?_
    have hbad : (B.cp w j : S.L → ℝ) ∈ U.bad := by
      refine ⟨⟨?_, ?_⟩, fun h => hgood ?_⟩
      · change U.g (B.cp w j) ≤ 0
        rw [B.g_cp h0.1]
        exact not_lt.1 hg
      · exact fun h => hA ((B.trivOn_cp h0.1 w j le_rfl).1 h)
      · have hK : IsTrivial R a b ∅ w := (B.trivOn_cp h0.1 w j hE0).1 h.1
        refine ⟨hK, ?_⟩
        obtain ⟨t, h3, h4, h5⟩ := Set.mem_iUnion.1 h.2
        refine Set.mem_iUnion.2 ⟨t, fun i j' => ?_, fun i j' => ?_, ?_⟩
        · rw [← hsame hK j (U.μ_mem t i j')]
          exact h3 i j'
        · rw [← hsame hK j (U.μ'_mem t i j')]
          exact h4 i j'
        · rw [← hminor hK j]
          refine le_trans (le_of_eq ?_) h5
          refine Finset.sum_congr rfl fun i _ => congrArg Real.log (iSup_congr fun s => ?_)
          refine (hsame hK j ?_).symm
          rw [Matrix.mul_apply]
          exact sum_mem fun k _ => mul_mem (M.val_mem hT s k) (U.μ_mem t k i)
    obtain ⟨h6, h7, -⟩ := U.err_parts (B.cp w j)
    rw [Setup.err, Set.indicator_of_mem hbad, GoodMatrix.size]
    have h8 : (1 / r : ℝ) * -|lgMinor M.val (B.cp w j)| ≤ (1 / r : ℝ) * lgMinor M.val (B.cp w j) :=
      mul_le_mul_of_nonneg_left (neg_abs_le _) (by positivity)
    change lgEntry M.val (B.cp w j) ≤ _
    linarith

end Compare

end P0160.System.Stage
