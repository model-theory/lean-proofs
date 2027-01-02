module

public import Formalized.P0160.MainEstimate.StageCost

/-!
# The places that are trivial on the position `0`

Let `B` be the data for `n` copies (`P0160.System.Stage`). We estimate the minors of the matrix `Z`
at the places that are trivial on the elements with the position `0`, but not on the coefficients.
At almost every such place only one copy is active, and the largest minor is at most a power of the
largest minor of the matrix of the multiplication by this copy
(`P0160.System.Stage.ae_log_wminor_active`). Together with the estimates of
`Formalized.P0160.MainEstimate.StageCost` this gives the bound `P0160.System.Stage.total` for the
volume and the comparison function at almost every place (`P0160.System.Stage.ae_cost`).
-/

@[expose] public section

open P0102 MeasureTheory Matrix Polynomial

universe w

namespace P0160.System.Stage

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T : Subfield S.L} {Γ : CurvePoint S a b T}
  {R : S.H.Repr} {P : Finset ℚ} {m r : ℕ} {M : GoodMatrix Γ R P m r} {U : Setup M}
  {ζ : PowerSeries S.L} (B : Stage U ζ)

/-- The logarithm of the largest minor of the matrix of the multiplication by one copy, together
with the identity matrix. -/
noncomputable def lgVert (D' : ℕ) (v : S.L → ℝ) : ℝ :=
  Real.log (⨆ f, v ((M.vertId B.D D').submatrix f id).det)

theorem isHeightFn_lgVert (D' : ℕ) : IsHeightFn R (B.lgVert D') := IsHeightFn.log_iSup _

theorem lgVert_nonneg (D' : ℕ) (v : AbsoluteValue S.L ℝ) : 0 ≤ B.lgVert D' v :=
  Real.log_nonneg (M.one_le_maxMinor_vertId B.D D' v)

/-- The matrix of the multiplication by a copy is the copy of the matrix of the multiplication. -/
theorem vertOne_copyPoly (ha : a < 0) (hT : T ≤ S.sector a b {0}) (j : Fin B.n) (D' : ℕ) :
    vertOne Γ.G (copyPoly M.Y B.σ j) B.D D' = (M.vertId B.D D').map (S.shift (B.σ j)) := by
  have hG : polyMap (S.shift (B.σ j)) Γ.G = Γ.G := polyMap_eq_self fun i k =>
    shift_eq_self_of_mem_zero ha (B.copies.fix j) (hT (Γ.coeff_mem i k))
  ext s p
  rcases s with s | q
  · change redCoeff Γ.G (polyMap (S.shift (B.σ j)) (M.Y s.1 p.2) * mono (↑p.1.1, ↑p.1.2)) _ =
      S.shift (B.σ j) (redCoeff Γ.G (M.Y s.1 p.2 * mono (↑p.1.1, ↑p.1.2)) _)
    rw [← redCoeff_polyMap _ Γ.monic, hG, map_mul, polyMap_mono]
  · change (1 : Matrix (B.KD × Fin r) _ S.L) q p = S.shift (B.σ j) ((1 : Matrix _ _ S.L) q p)
    rw [Matrix.one_apply]
    split_ifs
    exacts [(map_one _).symm, (map_zero _).symm]

theorem log_maxMinor_copy (ha : a < 0) (hT : T ≤ S.sector a b {0}) (w : R.Ω) (j : Fin B.n)
    (D' : ℕ) : Real.log (maxMinor (R.abv w) (vertOne Γ.G (copyPoly M.Y B.σ j) B.D D')) =
      B.lgVert D' (B.cp w j) := by
  rw [B.vertOne_copyPoly ha hT]
  exact congrArg Real.log (iSup_congr fun f => congrArg (R.abv w)
    ((S.shift (B.σ j)).map_det ((M.vertId B.D D').submatrix f id)).symm)

variable [Countable S.L]

/-- **The places see only one copy.** -/
theorem ae_exists_active (h0 : a < 0 ∧ 0 < b) (hT : T ≤ S.sector a b {0})
    (hP : ∀ p ∈ P, 0 < p ∧ p < b) : ∀ᵐ w ∂R.ν, IsTrivial R a b {0} w →
      ∃ j₀, ∀ j ≠ j₀, TrivOn (B.cp w j) (T ⊔ S.sector a b P) := by
  classical
  have hPj (j) : ∀ p ∈ P.map (B.σ j).toEmbedding, 0 < p ∧ p < b := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
    have h1 := (B.σ j).strictMono (hP q hq).1
    have h2 := (B.σ j).strictMono (hP q hq).2
    rw [B.copies.fix j 0 (.inl le_rfl)] at h1
    rw [B.copies.fix j b (.inr le_rfl)] at h2
    exact ⟨h1, h2⟩
  have key (i j : Fin B.n) (hij : i ≠ j) : ∀ᵐ w ∂R.ν, IsTrivial R a b {0} w →
      IsTrivial R a b (insert 0 (P.map (B.σ i).toEmbedding)) w ∨
        IsTrivial R a b (insert 0 (P.map (B.σ j).toEmbedding)) w := by
    refine ae_isTrivial_insert_or R h0 (fun p hp => ?_) (fun hp => ?_) ?_
    · rcases Finset.mem_union.1 hp with hp | hp
      exacts [⟨h0.1.trans (hPj i p hp).1, (hPj i p hp).2⟩,
        ⟨h0.1.trans (hPj j p hp).1, (hPj j p hp).2⟩]
    · rcases Finset.mem_union.1 hp with hp | hp
      exacts [(hPj i 0 hp).1.false, (hPj j 0 hp).1.false]
    · refine Finset.disjoint_left.2 fun p hp hp' => ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
      obtain ⟨q', hq', h1⟩ := Finset.mem_map.1 hp'
      rcases lt_or_gt_of_ne hij with h | h
      · exact (B.copies.lt i j h q hq q' hq').ne' h1
      · exact (B.copies.lt j i h q' hq' q hq).ne h1
  have h1 : ∀ᵐ w ∂R.ν, ∀ i j : Fin B.n, i ≠ j → IsTrivial R a b {0} w →
      IsTrivial R a b (insert 0 (P.map (B.σ i).toEmbedding)) w ∨
        IsTrivial R a b (insert 0 (P.map (B.σ j).toEmbedding)) w :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
      by_cases hij : i = j
      · exact .of_forall fun w h => absurd hij h
      · exact (key i j hij).mono fun w hw _ => hw
  filter_upwards [h1] with w hw h0'
  have hcopy (j) (h : IsTrivial R a b (insert 0 (P.map (B.σ j).toEmbedding)) w) :
      TrivOn (B.cp w j) (T ⊔ S.sector a b P) := fun c hc => by
    refine h _ ?_
    have h2 := shift_mem_sup (Q := P.map (B.σ j).toEmbedding) h0.1 hT (B.copies.fix j)
      (fun p hp => Finset.mem_map_of_mem _ hp) hc
    refine sup_le (hT.trans (sector_mono ?_)) (sector_mono (Finset.subset_insert _ _)) h2
    exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
  by_cases h2 : ∃ j₀, ¬ IsTrivial R a b (insert 0 (P.map (B.σ j₀).toEmbedding)) w
  · obtain ⟨j₀, hj₀⟩ := h2
    exact ⟨j₀, fun j hj => hcopy j ((hw j₀ j hj.symm h0').resolve_left hj₀)⟩
  · push Not at h2
    exact ⟨⟨0, B.n_pos⟩, fun j _ => hcopy j (h2 j)⟩

/-- **The minors of** `Z` at the places that are trivial on the elements with the position `0`. -/
theorem ae_log_wminor_active (h0 : a < 0 ∧ 0 < b) (hT : T ≤ S.sector a b {0})
    (hP : ∀ p ∈ P, 0 < p ∧ p < b) {D' : ℕ}
    (hD' : ∀ s i (k : Fin B.D × Fin Γ.G.natDegree) l,
      ((M.Y s i * mono (↑k.1, ↑k.2) %ₘ Γ.G).coeff l).natDegree < D') :
    ∀ᵐ w ∂R.ν, IsTrivial R a b {0} w →
      ∃ j₀, (∀ j ≠ j₀, TrivOn (B.cp w j) (T ⊔ S.sector a b P)) ∧
        Real.log (wminor (R.abv w) B.Z B.ω') ≤ (r : ℝ) ^ (B.n - 1) * B.lgVert D' (B.cp w j₀) := by
  filter_upwards [B.ae_exists_active h0 hT hP] with w hw hA
  obtain ⟨j₀, hj₀⟩ := hw hA
  refine ⟨j₀, hj₀, ?_⟩
  have hv := hA.isNonarchimedean
  have hE0 : S.sector a b ∅ ≤ S.sector a b {0} := sector_mono (Finset.empty_subset _)
  have hAv : TrivOn (R.abv w) (S.sector a b {0}) := hA
  have hlT : B.lT (R.abv w) = 0 := by
    rw [lT, posLog_eq_zero _ fun i => hAv.abv_le_one (hT (B.θT_mem i)), mul_zero]
  have hg : U.g (R.abv w) = 0 := posLog_eq_zero _ fun i => hAv.abv_le_one (hE0 (U.θ_mem i))
  have hGτ : polyMap (S.shift (B.σ j₀)) Γ.G = Γ.G := polyMap_eq_self fun i k =>
    shift_eq_self_of_mem_zero h0.1 (B.copies.fix j₀) (hT (Γ.coeff_mem i k))
  have h1 := wminor_le_of_active (v := R.abv w) hv Γ.monic
    (fun i j => hAv.abv_le_one (hT (Γ.coeff_mem i j))) (Y := copyPoly M.Y B.σ) (j₀ := j₀)
    (fun j hj s i k l => by
      change R.abv w (((polyMap (S.shift (B.σ j)) (M.Y s i)).coeff l).coeff k) ≤ 1
      rw [coeff_polyMap]
      exact (hj₀ j hj).abv_le_one (v := B.cp w j) (M.mem' s i k l)) (D := B.D) (D' := D')
    (D'' := B.D'') (fun s i k l => by
      change ((polyMap (S.shift (B.σ j₀)) (M.Y s i) * mono (↑k.1, ↑k.2) %ₘ Γ.G).coeff l).natDegree
        < D'
      have h2 : polyMap (S.shift (B.σ j₀)) (M.Y s i) * mono (↑k.1, ↑k.2) %ₘ Γ.G =
          polyMap (S.shift (B.σ j₀)) (M.Y s i * mono (↑k.1, ↑k.2) %ₘ Γ.G) := by
        have h3 := Polynomial.map_modByMonic (Polynomial.mapRingHom (S.shift (B.σ j₀))) Γ.monic
          (p := M.Y s i * mono (↑k.1, ↑k.2))
        refine Eq.trans ?_ h3.symm
        change _ = polyMap (S.shift (B.σ j₀)) _ %ₘ polyMap (S.shift (B.σ j₀)) Γ.G
        rw [hGτ, map_mul, polyMap_mono]
      rw [h2]
      have h3 (Q : Polynomial (Polynomial S.L)) : (polyMap (S.shift (B.σ j₀)) Q).coeff l =
          (Q.coeff l).map (S.shift (B.σ j₀)) := by simp [polyMap]
      rw [h3]
      exact Polynomial.natDegree_map_le.trans_lt (hD' s i k l)) (Z := B.Z) (ω := B.ω')
    fun s => by
      rcases s with q | t | t
      · refine .inr fun p => ?_
        rw [ω'_inl, Real.exp_zero, mul_one]
        change R.abv w ((Pi.single q 1 : B.KD × (Fin B.n → Fin r) → S.L) p) ≤ 1
        rw [Pi.single_apply]
        split_ifs
        · exact (map_one _).le
        · exact (map_zero _).le.trans zero_le_one
      · refine .inr fun p => ?_
        rw [ω'_node]
        change R.abv w (if p.1 = t.2.1 then S.shift (B.ρ t.1) (tpow B.val t.2.2 p.2) else 0) *
          _ ≤ 1
        split_ifs
        swap
        · rw [map_zero, zero_mul]
          exact zero_le_one
        let v : AbsoluteValue S.L ℝ := (R.abv w).comp (S.shift (B.ρ t.1)).injective
        have h2 := sum_entry_sub_wFn_le B.val B.xDiv U.θ U.C U.N₀ U.N₀_pos v
        have h3 : posLog U.θ v = 0 := (B.g_comp_ρ t.1 _).trans hg
        have h4 : 0 ≤ ∑ j, posLog (B.xDiv j) v := Finset.sum_nonneg fun _ _ =>
          posLog_nonneg _ _
        rw [Finset.sum_add_distrib, h3, mul_zero, mul_zero] at h2
        have h5 : v (tpow B.val t.2.2 p.2) ≤ Real.exp (∑ j, lgEntry (B.val j) v) := by
          rw [tpow_apply, map_prod, Real.exp_sum]
          exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ =>
            abv_le_exp_lgEntry v (B.val j) _ _
        refine (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_one_iff]
        change _ + -wFn B.val B.xDiv U.θ U.C U.N₀ v ≤ 0
        linarith
      · refine .inl ⟨t, rfl, ?_⟩
        rw [ω'_vert, hlT, neg_zero]
  have h2 := Real.log_le_log (zero_lt_one.trans_le (B.one_le_wminor _)) h1
  rw [Real.log_pow, B.log_maxMinor_copy h0.1 hT] at h2
  exact_mod_cast h2

end P0160.System.Stage
