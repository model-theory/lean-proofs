module

public import Formalized.P0160.MainEstimate.StageActive

/-!
# The bound for the volume and the comparison function

Let `B` be the data for `n` copies (`P0160.System.Stage`), let `s` be the number of the columns of
the matrix `Z * A` and `c` the comparison function. At almost every place the number
`log (wminor (Z * A)) / s + c` is at most `P0160.System.Stage.total`
(`P0160.System.Stage.ae_cost`).
-/

@[expose] public section

open P0102 MeasureTheory Matrix Polynomial

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T : Subfield S.L} {Γ : CurvePoint S a b T}
  {R : S.H.Repr} {P : Finset ℚ} {m r : ℕ}

/-- The isometry property at the places that are trivial on the coefficients, for the images under
shifts. -/
theorem GoodMatrix.ae_frame_minor [Countable S.L] (M : GoodMatrix Γ R P m r) (σ : ℚ ↪o ℚ) :
    ∀ᵐ w ∂R.ν, TrivOn (fun c => R.abv w (S.shift σ c)) (S.sector a b {0}) →
      TrivOn (fun c => R.abv w (S.shift σ c)) (T ⊔ S.sector a b P) →
        r * Real.log (R.abv w (S.shift σ M.d)) ≤ lgMinor M.val fun c => R.abv w (S.shift σ c) := by
  let A : Set (S.L → ℝ) := {v | TrivOn v (S.sector a b {0})}ᶜ ∪
    ({v | TrivOn v (T ⊔ S.sector a b P)}ᶜ ∪ {v | r * Real.log (v M.d) ≤ lgMinor M.val v})
  have hA : IsHeightSet A := (Setup.isHeightSet_trivOn _).compl.union
    ((Setup.isHeightSet_trivOn _).compl.union (IsHeightSet.le (R := R)
      ((IsHeightFn.log M.d).const_mul _) (isHeightFn_lgMinor _)))
  have h1 := ae_comp (R := R) hA.1 hA.2 (M.frame.mono fun w hw => by
    by_cases h2 : TrivOn (R.abv w) (S.sector a b {0})
    · by_cases h3 : TrivOn (R.abv w) (T ⊔ S.sector a b P)
      · refine .inr (.inr ?_)
        have h4 := Real.log_le_log (pow_pos ((R.abv w).pos M.d_ne) r) (hw h2 h3).2
        rw [Real.log_pow] at h4
        exact h4
      · exact .inr (.inl h3)
    · exact .inl h2) (preserves_shift σ)
  filter_upwards [h1] with w hw h2 h3
  by_cases hc : ∃ c, lg R w (S.shift σ c) ≠ 0
  · rcases hw hc with h | h | h
    exacts [absurd h2 h, absurd h3 h, h]
  · push Not at hc
    have h4 : TrivOn ((R.abv w).comp (S.shift σ).injective) ⊤ := fun c _ => hc c
    have h5 : lgMinor M.val ((R.abv w).comp (S.shift σ).injective) = 0 := by
      obtain ⟨f, hf⟩ := M.val_det
      rw [lgMinor, h4.iSup_eq_one (fun f => Subfield.mem_top _) (Function.ne_iff.2 ⟨f, hf⟩),
        Real.log_one]
    have h6 : Real.log (R.abv w (S.shift σ M.d)) = 0 := hc M.d
    rw [h6, mul_zero]
    exact h5.ge

/-- The values of the matrix belong to the function field of the curve. -/
theorem GoodMatrix.val_mem_function_field (M : GoodMatrix Γ R P m r) (s i) :
    M.val s i ∈ Subfield.closure
      (((T ⊔ S.sector a b P : Subfield S.L) : Set S.L) ∪ {Γ.t, Γ.z}) := by
  refine aevalAeval_mem (V := (Subfield.closure
    (((T ⊔ S.sector a b P : Subfield S.L) : Set S.L) ∪ {Γ.t, Γ.z})).toSubring)
      (Subfield.subset_closure (.inr (Set.mem_insert _ _)))
      (Subfield.subset_closure (.inr (Set.mem_insert_of_mem _ rfl))) fun k l =>
        Subfield.subset_closure (.inl (M.mem' s i k l))

namespace Stage

variable {M : GoodMatrix Γ R P m r} {U : Setup M} {ζ : PowerSeries S.L} (B : Stage U ζ)

/-- The error that belongs to the matrix of the multiplication, at the places that are not trivial
on the elements with the position `0`. -/
noncomputable def errT' : (S.L → ℝ) → ℝ := {v | TrivOn v (S.sector a b {0})}ᶜ.indicator B.errT

/-- The error for one copy at the places that are trivial on the elements with the position `0`. -/
noncomputable def err₃ (D' : ℕ) : (S.L → ℝ) → ℝ :=
  ({v | TrivOn v (S.sector a b {0})} ∩ {v | TrivOn v (T ⊔ S.sector a b P)}ᶜ).indicator fun v =>
    ((r : ℝ) ^ (B.n - 1) / Fintype.card (B.KD × Fin B.k)) * B.lgVert D' v -
      (1 / r : ℝ) * lgMinor M.val v

/-- The bound for the volume and the comparison function. -/
noncomputable def total (D' : ℕ) (v : S.L → ℝ) : ℝ :=
  archLog (Fintype.card (B.KD × (Fin B.n → Fin r))) v + (1 / B.k : ℝ) * B.hsum v +
    (1 / Fintype.card (B.KD × Fin B.k) : ℝ) * B.bound B.errT' v + B.psi v +
      {v | 0 < U.g v}.indicator B.gain v + archLog (Fintype.card (Exponents U.K₀ B.n)) v +
        ∑ j, ((1 / r : ℝ) * lgMinor M.val (fun c => v (S.shift (B.σ j) c)) +
          (U.err (fun c => v (S.shift (B.σ j) c)) + B.err₃ D' fun c => v (S.shift (B.σ j) c)))

theorem err₃_eq_zero {D' : ℕ} {v : S.L → ℝ}
    (h : TrivOn v (S.sector a b {0}) → TrivOn v (T ⊔ S.sector a b P)) : B.err₃ D' v = 0 := by
  have h1 : v ∉ {v | TrivOn v (S.sector a b {0})} ∩ {v | TrivOn v (T ⊔ S.sector a b P)}ᶜ :=
    fun h' => h'.2 (h h'.1)
  rw [err₃, Set.indicator_of_notMem h1]

theorem bound_nonneg {f : (S.L → ℝ) → ℝ} (w : R.Ω) (hf : 0 ≤ f (R.abv w)) :
    0 ≤ B.bound f (R.abv w) := by
  have h1 := archLog_nonneg R w
  have h2 := h1 (Fintype.card (B.KD × (Fin B.n → Fin r))).factorial
  have h3 := h1 (r ^ B.n * r ^ B.n * r ^ B.n)
  have h4 := h1 (r ^ B.n)
  have h5 := g_nonneg (U := U) (R.abv w)
  unfold bound
  positivity

theorem psi_nonneg (w : R.Ω) : 0 ≤ B.psi (R.abv w) :=
  add_nonneg (posLog_nonneg _ _) (archLog_nonneg R w _)

/-- The logarithm of the largest minor of a copy that is not active. -/
theorem lgMinor_eq_zero (h0 : a < 0 ∧ 0 < b) (hT : T ≤ S.sector a b {0}) (w : R.Ω)
    (hG : GaussPlace (R.abv w) (T ⊔ S.sector a b (copiesOf P B.σ)) Γ.t Γ.z Γ.G) (j)
    (hj : TrivOn (B.cp w j) (T ⊔ S.sector a b P)) : lgMinor M.val (B.cp w j) = 0 := by
  have hfix {c : S.L} (hc : c ∈ S.sector a b {0}) : S.shift (B.σ j) c = c :=
    shift_eq_self_of_mem_zero h0.1 (B.copies.fix j) hc
  have key {c : S.L} (hc : c ∈ Subfield.closure
      (((T ⊔ S.sector a b P : Subfield S.L) : Set S.L) ∪ {Γ.t, Γ.z})) (hc0 : c ≠ 0) :
      B.cp w j c = 1 := by
    refine abv_eq_one_of_mem_closure (Γ := Γ) (F₁ := (T ⊔ S.sector a b P).map (S.shift (B.σ j))) hG
      ?_ ?_ ?_ ?_ ((_root_.map_ne_zero (S.shift (B.σ j))).2 hc0)
    · rintro _ ⟨c, hc, rfl⟩
      exact shift_mem_sup h0.1 hT (B.copies.fix j) (fun p hp => B.mem_copiesOf j hp) hc
    · exact fun c hc => ⟨c, (le_sup_left : T ≤ _) hc, hfix (hT hc)⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact hj c hc
    · have h4 : Subfield.closure (((T ⊔ S.sector a b P : Subfield S.L) : Set S.L) ∪
          {Γ.t, Γ.z}) ≤ (Subfield.closure
            (((T ⊔ S.sector a b P).map (S.shift (B.σ j)) : Set S.L) ∪ {Γ.t, Γ.z})).comap
              (S.shift (B.σ j)) := by
        refine Subfield.closure_le.2 ?_
        rintro c (hc | hc)
        · exact Subfield.subset_closure (.inl ⟨c, hc, rfl⟩)
        · refine Subfield.subset_closure (.inr ?_)
          change S.shift (B.σ j) c ∈ _
          rcases hc with rfl | rfl
          · rw [hfix Γ.t_mem]
            exact Set.mem_insert _ _
          · rw [hfix Γ.z_mem]
            exact Set.mem_insert_of_mem _ rfl
      exact h4 hc
  have hmem (f : Fin r → Fin m) : (M.val.submatrix f id).det ∈ Subfield.closure
      (((T ⊔ S.sector a b P : Subfield S.L) : Set S.L) ∪ {Γ.t, Γ.z}) :=
    det_mem_subfield fun _ _ => M.val_mem_function_field _ _
  obtain ⟨f, hf⟩ := M.val_det
  have h1 : ⨆ f : Fin r → Fin m, B.cp w j (M.val.submatrix f id).det = 1 := by
    have : Nonempty (Fin r → Fin m) := ⟨f⟩
    refine le_antisymm (ciSup_le fun f => ?_) ?_
    · by_cases h2 : (M.val.submatrix f id).det = 0
      · rw [h2, map_zero]
        exact zero_le_one
      · exact (key (hmem f) h2).le
    · rw [← key (hmem f) hf]
      exact le_iSup_of_finite (fun f : Fin r → Fin m => B.cp w j (M.val.submatrix f id).det) f
  rw [lgMinor, h1, Real.log_one]

variable [Countable S.L]

/-- **The bound for the volume and the comparison function** at almost every place. -/
theorem ae_cost (hS : S.IsClosed) (hT : IsBase S a b T) (h0 : a < 0 ∧ 0 < b) (hr : 0 < r)
    (hP : ∀ p ∈ P, 0 < p ∧ p < b) {D' : ℕ}
    (hD' : ∀ s i (k : Fin B.D × Fin Γ.G.natDegree) l,
      ((M.Y s i * mono (↑k.1, ↑k.2) %ₘ Γ.G).coeff l).natDegree < D') :
    ∀ᵐ w ∂R.ν, Real.log (wminor (R.abv w) (B.Z * B.A) B.ω) / Fintype.card (B.KD × Fin B.k) +
      B.c (R.abv w) ≤ B.total D' (R.abv w) := by
  classical
  have hQ : ∀ p ∈ copiesOf P B.σ, 0 < p ∧ p < b := fun p hp => by
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hj
    have h1 := (B.σ j).strictMono (hP q hq).1
    have h2 := (B.σ j).strictMono (hP q hq).2
    rw [B.copies.fix j 0 (.inl le_rfl)] at h1
    rw [B.copies.fix j b (.inr le_rfl)] at h2
    exact ⟨h1, h2⟩
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs : (0 : ℝ) < Fintype.card (B.KD × Fin B.k) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast Nat.mul_pos (Nat.mul_pos B.D_pos Γ.natDegree_pos) B.k_pos
  have hE0 : S.sector a b ∅ ≤ S.sector a b {0} := sector_mono (Finset.empty_subset _)
  filter_upwards [B.ae_c₀_le h0 hT.le hP, B.ae_log_wminor_active h0 hT.le hP hD',
    Γ.ae_gaussPlace hT R h0 hQ, ae_all_iff.2 fun j => M.ae_frame_minor (B.σ j)] with w h1 h2 h3 h4
  have h5 := B.log_wminor_mul_le w
  have herr (j) := U.err_nonneg (B.cp w j)
  have hX := archLog_nonneg R w (Fintype.card (Exponents U.K₀ B.n))
  have hpsi := B.psi_nonneg w
  by_cases hA : IsTrivial R a b {0} w
  swap
  · -- places that are not trivial on the elements with the position `0`
    have hA' : (R.abv w : S.L → ℝ) ∈ {v | TrivOn v (S.sector a b {0})}ᶜ := hA
    have h6 := B.log_wminor_Z_le w hr
    have h7 : B.bound B.errT (R.abv w) = B.bound B.errT' (R.abv w) := by
      rw [bound, bound, errT', Set.indicator_of_mem hA']
    have h8 : B.c (R.abv w) = B.psi (R.abv w) + B.c₀ (R.abv w) - B.lT (R.abv w) := by
      rw [c, ite_eq_right (show (R.abv w : S.L → ℝ) ∉ {v | TrivOn v (S.sector a b {0})} from hA)]
    have h9 (j) : B.err₃ D' (B.cp w j) = 0 := B.err₃_eq_zero fun h =>
      absurd ((B.trivOn_cp h0.1 w j le_rfl).1 h) hA
    have h10 := mul_le_mul_of_nonneg_left (h6.trans_eq h7)
      (by positivity : 0 ≤ (1 / Fintype.card (B.KD × Fin B.k) : ℝ))
    have h11 := h1 hA
    have h12 : ∑ j, ((1 / r : ℝ) * lgMinor M.val (B.cp w j) +
        (U.err (B.cp w j) + B.err₃ D' (B.cp w j))) =
          ∑ j, ((1 / r : ℝ) * lgMinor M.val (B.cp w j) + U.err (B.cp w j)) :=
      Finset.sum_congr rfl fun j _ => by rw [h9, add_zero]
    rw [h8, total]
    change _ ≤ _ + ∑ j, ((1 / r : ℝ) * lgMinor M.val (B.cp w j) +
      (U.err (B.cp w j) + B.err₃ D' (B.cp w j)))
    rw [h12]
    linarith
  -- places that are trivial on the elements with the position `0`
  have hAv : TrivOn (R.abv w) (S.sector a b {0}) := hA
  have hlT : B.lT (R.abv w) = 0 := by
    rw [lT, posLog_eq_zero _ fun i => hAv.abv_le_one (hT.le (B.θT_mem i)), mul_zero]
  have hg : U.g (R.abv w) = 0 := posLog_eq_zero _ fun i => hAv.abv_le_one (hE0 (U.θ_mem i))
  have hgain : {v | 0 < U.g v}.indicator B.gain (R.abv w) = 0 :=
    Set.indicator_of_notMem (show ¬ 0 < U.g (R.abv w) from hg.not_gt) _
  have herrT : B.errT' (R.abv w) = 0 := by
    have h6 : (R.abv w : S.L → ℝ) ∉ {v | TrivOn v (S.sector a b {0})}ᶜ := fun h => h hAv
    rw [errT', Set.indicator_of_notMem h6]
  have hbound := mul_nonneg (by positivity : 0 ≤ (1 / Fintype.card (B.KD × Fin B.k) : ℝ))
    (B.bound_nonneg (f := B.errT') w herrT.ge)
  suffices hs : (1 / Fintype.card (B.KD × Fin B.k) : ℝ) * Real.log (wminor (R.abv w) B.Z B.ω') +
      B.c (R.abv w) ≤ ∑ j, ((1 / r : ℝ) * lgMinor M.val (B.cp w j) +
        (U.err (B.cp w j) + B.err₃ D' (B.cp w j))) by
    rw [total, hgain]
    change _ ≤ _ + ∑ j, ((1 / r : ℝ) * lgMinor M.val (B.cp w j) +
      (U.err (B.cp w j) + B.err₃ D' (B.cp w j)))
    rw [hlT] at h5
    linarith
  by_cases hTQ : TrivOn (R.abv w) (T ⊔ S.sector a b (copiesOf P B.σ))
  · -- places that are also trivial on the coefficients
    have hj (j) : TrivOn (B.cp w j) (T ⊔ S.sector a b P) := fun c hc =>
      hTQ _ (shift_mem_sup h0.1 hT.le (B.copies.fix j) (fun p hp => B.mem_copiesOf j hp) hc)
    have h6 : Real.log (wminor (R.abv w) B.Z B.ω') ≤ 0 := by
      refine Real.log_nonpos (wminor_nonneg _ _ _) (wminor_le_one hA.isNonarchimedean fun s p => ?_)
      rw [ω', hTQ.tupleFn_eq_zero (B.ω_tuple hS hr s), hlT, sub_zero, Real.exp_zero, mul_one]
      exact hTQ.abv_le_one (B.Z_mem h0.1 hT.le s p)
    have h7 := mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ (1 / Fintype.card (B.KD × Fin B.k) : ℝ)) h6
    rw [B.c_triv _ hAv hTQ]
    refine (add_le_add h7 le_rfl).trans ?_
    rw [zero_add]
    refine Finset.sum_le_sum fun j _ => ?_
    have h8 : B.err₃ D' (B.cp w j) = 0 := B.err₃_eq_zero fun _ => hj j
    have h9 := h4 j ((B.trivOn_cp h0.1 w j le_rfl).2 hAv) (hj j)
    rw [h8, add_zero]
    refine le_trans ?_ (le_add_of_nonneg_right (herr j))
    rw [one_div_mul_eq_div, le_div_iff₀ hr', mul_comm]
    exact h9
  · -- places at which one copy is active
    obtain ⟨j₀, hj₀, h6⟩ := h2 hA
    have hG := (h3 hA).resolve_left hTQ
    rw [B.c_zero _ hAv hTQ, add_zero]
    have hval (j) : (1 / r : ℝ) * lgMinor M.val (B.cp w j) + B.err₃ D' (B.cp w j) =
        if TrivOn (B.cp w j) (T ⊔ S.sector a b P) then 0 else
          ((r : ℝ) ^ (B.n - 1) / Fintype.card (B.KD × Fin B.k)) * B.lgVert D' (B.cp w j) := by
      split_ifs with h
      · rw [B.lgMinor_eq_zero h0 hT.le w hG j h, B.err₃_eq_zero fun _ => h, mul_zero, add_zero]
      · have h7 : (B.cp w j : S.L → ℝ) ∈ {v | TrivOn v (S.sector a b {0})} ∩
            {v | TrivOn v (T ⊔ S.sector a b P)}ᶜ := ⟨(B.trivOn_cp h0.1 w j le_rfl).2 hAv, h⟩
        rw [err₃, Set.indicator_of_mem h7]
        ring
    have hnn (j) : 0 ≤ (1 / r : ℝ) * lgMinor M.val (B.cp w j) +
        (U.err (B.cp w j) + B.err₃ D' (B.cp w j)) := by
      have h7 : 0 ≤ (1 / r : ℝ) * lgMinor M.val (B.cp w j) + B.err₃ D' (B.cp w j) := by
        rw [hval]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (B.lgVert_nonneg D' _)
      linarith [herr j]
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j₀))
    have h7 : (1 / Fintype.card (B.KD × Fin B.k) : ℝ) *
        Real.log (wminor (R.abv w) B.Z B.ω') ≤
          ((r : ℝ) ^ (B.n - 1) / Fintype.card (B.KD × Fin B.k)) * B.lgVert D' (B.cp w j₀) := by
      refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
      ring
    have h8 : ((r : ℝ) ^ (B.n - 1) / Fintype.card (B.KD × Fin B.k)) * B.lgVert D' (B.cp w j₀) ≤
        (1 / r : ℝ) * lgMinor M.val (B.cp w j₀) + B.err₃ D' (B.cp w j₀) := by
      rw [hval]
      split_ifs with h
      · refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos
          (Real.iSup_nonneg fun f => (B.cp w j₀).nonneg _)
            (Real.iSup_le (fun f => h.abv_le_one (v := B.cp w j₀) (det_mem_subfield fun i k => ?_))
              zero_le_one))
        change M.vertId B.D D' (f i) k ∈ T ⊔ S.sector a b P
        rcases f i with s | q
        · refine redCoeff_mem (R := (T ⊔ S.sector a b P).toSubring) Γ.monic (fun i j =>
            (le_sup_left : T ≤ T ⊔ S.sector a b P) (Γ.coeff_mem i j)) ?_ _
          exact mul_mem (M.mem' _ _) (mono_mem_polyRing _ _)
        · change (1 : Matrix (B.KD × Fin r) _ S.L) q k ∈ _
          rw [Matrix.one_apply]
          split_ifs
          exacts [one_mem _, zero_mem _]
      · exact le_rfl
    linarith [herr j₀]

end Stage

end P0160.System
