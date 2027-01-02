module

public import Formalized.P0160.MainEstimate.LocalDom
public import Formalized.P0160.MainEstimate.Weight

/-!
# The nodes

Let `Y j`, for `j < n`, be matrices over the field of the elements with positions in `Q ∪ {0}`, for
a finite set `Q` of positions on the right of `0`. We move the position `0` to the left of the
interval, and we fix `Q`. So the matrices `Y j` become matrices over the field of the elements with
positions in `Q`. We choose finitely many shifts of this kind, one after the other, such that the
mean change of the largest minor in the interpolation is small (`P0160.System.exists_nodes`, see
`P0160.exists_small_gain`).
-/

@[expose] public section

open P0102 MeasureTheory Matrix

universe w

namespace P0160

/-- Shifts that move the position `0` to different positions on the left of the interval, one after
the other, and fix all positions that have been chosen before. -/
theorem exists_node_shifts {a b : ℚ} (h0 : a < 0 ∧ 0 < b) {F Q : Finset ℚ}
    (hF : System.IsOuter a b F) (hQ : ∀ q ∈ Q, 0 < q) : ∃ ρ : ℕ → ℚ ↪o ℚ, (∀ l, ρ l 0 < a) ∧
      (∀ l, ∀ f ∈ F, ρ l f = f) ∧ (∀ l, ∀ q ∈ Q, ρ l q = q) ∧
        ∀ l, ∀ l' < l, ρ l (ρ l' 0) = ρ l' 0 := by
  classical
  obtain ⟨v, hv, hvF⟩ := exists_left_gap F a
  obtain ⟨t, -, ht, htv⟩ := exists_strictMono_seq le_rfl hv
  have key (l : ℕ) : ∃ σ : ℚ ↪o ℚ,
      (∀ f ∈ F ∪ Q ∪ (Finset.range l).image fun l' => t (l' + 1), σ f = f) ∧ σ 0 = t (l + 1) := by
    have h1 := ((htv l).2.trans h0.1).le
    refine exists_shift_one (a := t (l + 1)) (b := 0) (fun f hf => ?_) ⟨h1, le_rfl⟩ ⟨le_rfl, h1⟩
    rcases Finset.mem_union.1 hf with hf | hf
    · rcases Finset.mem_union.1 hf with hf | hf
      · rcases hF f hf with h | h
        · exact .inl (((hvF f hf).resolve_left (not_le.2 h)).trans (htv l).1)
        · exact .inr (h0.2.trans h)
      · exact .inr (hQ f hf)
    · obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hf
      exact .inl (ht (Nat.succ_lt_succ (Finset.mem_range.1 hl')))
  choose ρ hρ hρ0 using key
  refine ⟨ρ, fun l => (hρ0 l).trans_lt (htv l).2, fun l f hf => hρ l f ?_, fun l q hq => hρ l q ?_,
    fun l l' hl' => ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hf)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)
  · rw [hρ0 l']
    exact hρ l _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨l', Finset.mem_range.2 hl', rfl⟩))

/-- The bound for the coefficients of the monomials in the tensor product. -/
noncomputable def gammaFn {L : Type*} [Field L] {n : ℕ} {κ : Type*} (ψ : Fin n → κ → L) (N : ℕ)
    (v : L → ℝ) : ℝ :=
  archLog N v + ∑ j, posLog (ψ j) v

/-- When the entries of copy `j` have been multiplied by `D j`, add the logarithm of the
absolute value of the product of the denominators to the weight used in interpolation. -/
noncomputable def denomWeight {L : Type*} {n : ℕ} (W : (L → ℝ) → ℝ) (D : Fin n → L)
    (v : L → ℝ) : ℝ :=
  W v + ∑ j, Real.log (v (D j))

/-- Each denominator gives a bound for all the `x k`. Use the smallest such bound for every
factor of a monomial of degree `n`. -/
theorem abv_monomialVal_div_le {L : Type*} [Field L] {n K : ℕ} (v : AbsoluteValue L ℝ)
    (x : Fin K → L) {D : Fin n → L} (hD : ∀ j, D j ≠ 0) (ν : Exponents K n) :
    v (monomialVal x ν) ≤ Real.exp ((∑ j, posLog (fun k => x k / D j) v) +
      ∑ j, Real.log (v (D j))) := by
  by_cases hn : n = 0
  · subst n
    simpa using abv_monomialVal_le v (abv_le_exp_posLog v x) ν
  let X (j) := posLog (fun k => x k / D j) v + Real.log (v (D j))
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image X ⟨⟨0, Nat.pos_of_ne_zero hn⟩,
    Finset.mem_univ _⟩
  have hx (k) : v (x k) ≤ Real.exp (X j) := by
    dsimp only [X]
    rw [Real.exp_add, Real.exp_log (v.pos (hD j)), ← div_le_iff₀ (v.pos (hD j)),
      ← map_div₀]
    exact abv_le_exp_posLog v (fun k => x k / D j) k
  refine (abv_monomialVal_le v hx ν).trans (Real.exp_le_exp.2 ?_)
  rw [← Finset.sum_add_distrib]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum hj

namespace System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} [Countable S.L]

/-- **The nodes.** See the explanation at the head of the file. -/
theorem exists_nodes (R : S.H.Repr) (h0 : a < 0 ∧ 0 < b) {Q : Finset ℚ} (hQ : ∀ q ∈ Q, 0 < q)
    {n m r K₀ cK C N₀ A : ℕ} (hN₀ : 0 < N₀) {Y : Fin n → Matrix (Fin m) (Fin r) S.L}
    {x : Fin K₀ → S.L} {θ : Fin cK → S.L} {κ : Type} [Fintype κ] {ψ : Fin n → κ → S.L}
    {D : Fin n → S.L} (hD : ∀ j, D j ∈ S.sector a b (insert 0 Q)) (hDne : ∀ j, D j ≠ 0)
    (hY : ∀ j s i, Y j s i ∈ S.sector a b (insert 0 Q)) (hx : ∀ i, x i ∈ S.sector a b {0})
    (hθ : ∀ i, θ i ∈ S.sector a b ∅) (hψ : ∀ j i, ψ j i ∈ S.sector a b Q) {N : ℕ} (hN : 0 < N) :
    ∃ kn < N, ∃ ρ : Fin kn → ℚ ↪o ℚ, (∀ l j i, S.shift (ρ l) (ψ j i) = ψ j i) ∧
      (∀ l i, S.shift (ρ l) (θ i) = θ i) ∧ (∀ l i, S.shift (ρ l) (x i) ∈ S.sector a b Q) ∧
        (∀ l j, S.shift (ρ l) (D j) ∈ S.sector a b Q) ∧
        (∀ l j s i, S.shift (ρ l) (Y j s i) ∈ S.sector a b Q) ∧
          mean R ({v | 0 < posLog θ v}.indicator (nodeGain (monomials x n) (gammaFn ψ A)
            (denomWeight (wFn Y (fun j k => x k / D j) θ C N₀) D) fun l => S.shift (ρ l))) ≤
              mean R ({v | 0 < posLog θ v}.indicator fun v =>
                Fintype.card (Exponents K₀ n) * gammaFn ψ A v +
                  Fintype.card (Exponents K₀ n) * (n * ((C + 1) * posLog θ v)) +
                    archLog (Fintype.card (Exponents K₀ n)).factorial v) / N := by
  classical
  -- the common support
  obtain ⟨F₁, hF₁, hF₁'⟩ := exists_forall_mem_sector (c := fun p : Fin n × Fin m × Fin r =>
    Y p.1 p.2.1 p.2.2) Finset.univ fun p _ => hY _ _ _
  obtain ⟨F₂, hF₂, hF₂'⟩ := exists_forall_mem_sector (c := x) Finset.univ fun i _ => hx i
  obtain ⟨F₃, hF₃, hF₃'⟩ := exists_forall_mem_sector (c := θ) Finset.univ fun i _ => hθ i
  obtain ⟨F₄, hF₄, hF₄'⟩ := exists_forall_mem_sector (c := fun p : Fin n × κ => ψ p.1 p.2)
    Finset.univ fun p _ => hψ _ _
  obtain ⟨F₅, hF₅, hF₅'⟩ := exists_forall_mem_sector (c := D) Finset.univ fun j _ => hD j
  let F := (F₁ ∪ F₂ ∪ F₅) ∪ (F₃ ∪ F₄)
  have hF : IsOuter a b F := ((hF₁.union hF₂).union hF₅).union (hF₃.union hF₄)
  have h12F : F₁ ∪ F₂ ⊆ F := Finset.subset_union_left.trans Finset.subset_union_left
  have h1F : F₁ ⊆ F := Finset.subset_union_left.trans h12F
  have h2F : F₂ ⊆ F := Finset.subset_union_right.trans h12F
  have h5F : F₅ ⊆ F := Finset.subset_union_right.trans Finset.subset_union_left
  have h3F : F₃ ⊆ F := Finset.subset_union_left.trans Finset.subset_union_right
  have h4F : F₄ ⊆ F := Finset.subset_union_right.trans Finset.subset_union_right
  let E₁ := S.supp (insert 0 Q ∪ F)
  let E₀ := S.supp (Q ∪ F)
  have hYE (j s i) : Y j s i ∈ E₁ := mem_supp_of_subset
    (Finset.union_subset_union_right h1F) (hF₁' (j, s, i) (Finset.mem_univ _))
  have hDE (j) : D j ∈ E₁ := mem_supp_of_subset
    (Finset.union_subset_union_right h5F) (hF₅' j (Finset.mem_univ _))
  have hxE (i) : x i ∈ S.supp ({0} ∪ F) := mem_supp_of_subset
    (Finset.union_subset_union_right h2F) (hF₂' i (Finset.mem_univ _))
  have hxE' (i) : x i ∈ E₁ := mem_supp_of_subset (Finset.union_subset_union_left
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))) (hxE i)
  have hθE (i) : θ i ∈ E₀ := mem_supp_of_subset
    (Finset.union_subset_union (Finset.empty_subset _) h3F) (hF₃' i (Finset.mem_univ _))
  have hE₀₁ : E₀ ≤ E₁ := S.supp_mono (Finset.union_subset_union_left (Finset.subset_insert _ _))
  have hψE (j i) : ψ j i ∈ E₀ := mem_supp_of_subset
    (Finset.union_subset_union_right h4F) (hF₄' (j, i) (Finset.mem_univ _))
  obtain ⟨ρ, hρ0, hρF, hρQ, hρρ⟩ := exists_node_shifts h0 hF hQ
  -- the images under the shifts
  have hfix (l) {c : S.L} (hc : c ∈ E₀) : S.shift (ρ l) c = c := shift_eq_self hc fun z hz => by
    rcases Finset.mem_union.1 hz with hz | hz
    exacts [hρQ l z hz, hρF l z hz]
  have hfix' (l l') (hl : l' < l) {c : S.L} (hc : c ∈ E₁) :
      S.shift (ρ l) (S.shift (ρ l') c) = S.shift (ρ l') c := shift_shift_eq hc fun z hz => by
    rcases Finset.mem_union.1 hz with hz | hz
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hρρ l l' hl
      · rw [hρQ l' z hz, hρQ l z hz]
    · rw [hρF l' z hz, hρF l z hz]
  have hmem (l) {c : S.L} (hc : c ∈ E₁) : S.shift (ρ l) c ∈ S.sector a b Q := by
    refine shift_mem_sector_of hc fun z hz => ?_
    rcases Finset.mem_union.1 hz with hz | hz
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · exact .inr (.inl (hρ0 l))
      · rw [hρQ l z hz]
        exact .inl hz
    · rw [hρF l z hz]
      exact .inr (hF z hz)
  -- the functions
  let Γ := gammaFn ψ A
  let W := wFn Y (fun j k => x k / D j) θ C N₀
  let W₀ := denomWeight W D
  have hΓ : IsHeightFn R Γ :=
    (isHeightFn_archLog A).add (IsHeightFn.sum _ fun j _ => isHeightFn_posLog _)
  have hW : IsHeightFn R W₀ :=
    isHeightFn_wFn.add (IsHeightFn.sum _ fun j _ => IsHeightFn.log (D j))
  have hg : IsHeightFn R (posLog θ) := isHeightFn_posLog _
  have hgcomp (l) (v : S.L → ℝ) : posLog θ (fun c => v (S.shift (ρ l) c)) = posLog θ v := by
    rw [posLog_comp]
    congr 1
    funext i
    exact hfix l (hθE i)
  have hΓcomp (l) (v : S.L → ℝ) : Γ (fun c => v (S.shift (ρ l) c)) = Γ v := by
    change archLog A _ + ∑ j, posLog (ψ j) _ = archLog A v + ∑ j, posLog (ψ j) v
    rw [archLog_comp]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [posLog_comp]
    congr 1
    funext i
    exact hfix l (hψE j i)
  have hWdep : DependsOn W₀ (E₁ : Set S.L) := fun _ _ h => by
    have hW' : DependsOn W (E₁ : Set S.L) :=
      dependsOn_wFn hYE (fun j i => div_mem (hxE' i) (hDE j)) fun i => hE₀₁ (hθE i)
    exact congrArg₂ (· + ·) (hW' h)
      (Finset.sum_congr rfl fun j _ => congrArg Real.log (h _ (hDE j)))
  have hmono (i) : monomials x n i ∈ E₁ := by
    rw [monomials, monomialVal]
    exact prod_mem fun k _ => pow_mem (hxE' k) _
  have h𝒢 : IsHeightSet {v : S.L → ℝ | 0 < posLog θ v} := IsHeightSet.pos hg
  obtain ⟨kn, hkn, hle⟩ := exists_small_gain (R := R) (Z := monomials x n) (Γ := Γ) (W := W₀)
    (τ := fun l => S.shift (ρ l)) (fun l => preserves_shift (ρ l)) hΓ hW h𝒢.measurable
    h𝒢.rpow_mem_iff (fun l => ⟨S.shift (ρ l), preserves_shift (ρ l), fun _ => rfl,
      fun l' hl' i => hfix' l l' hl' (hmono i), hΓcomp l, fun _ => rfl,
      fun l' hl' v => hWdep.comp_eq (fun c hc => hfix' l l' hl' hc) v, fun v => by
        change 0 < posLog θ _ ↔ 0 < posLog θ v
        rw [hgcomp]⟩)
    (M := fun v => n * ((C + 1) * posLog θ v)) ((hg.const_mul _).const_mul _) (fun w hw => by
      have hw' : 0 < posLog θ (R.abv w) := hw
      refine ⟨by positivity, add_nonneg (archLog_nonneg R w _) (Finset.sum_nonneg fun j _ =>
        posLog_nonneg _ _), fun l i => ?_⟩
      let v := (R.abv w).comp (S.shift (ρ l)).injective
      have h1 : v (monomials x n i) ≤ Real.exp ((∑ j, posLog (fun k => x k / D j) v) +
          ∑ j, Real.log (v (D j))) := abv_monomialVal_div_le v x hDne _
      have h2 := sum_entry_sub_wFn_le Y (fun j k => x k / D j) θ C N₀ hN₀ v
      have h3 : posLog θ v = posLog θ (R.abv w) := hgcomp l _
      have h4 : 0 ≤ ∑ j, lgEntry (Y j) v := Finset.sum_nonneg fun j _ => lgEntry_nonneg v _
      rw [Finset.sum_add_distrib, h3] at h2
      refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      change _ + -(wFn Y (fun j k => x k / D j) θ C N₀ v + ∑ j, Real.log (v (D j))) ≤ _
      linarith) hN
  refine ⟨kn, hkn, fun l => ρ l, fun l j i => hfix l (hψE j i), fun l i => hfix l (hθE i),
    fun l i => hmem l (hxE' i), fun l j => hmem l (hDE j), fun l j s i => hmem l (hYE j s i),
    hle⟩

end System

end P0160
