module

public import Formalized.P0160.MainEstimate.BlockSystem
public import Formalized.P0160.MainEstimate.Pivot
public import Formalized.P0160.Recurrence
public import Formalized.P0160.TensorNorm

/-!
# Places that are trivial on one of two fields

Let `Q` be a finite set of positions on the right of `0`, let `A` be the field of the elements with
the position `0`, and `M` the field of the elements with positions in `Q`. We consider places that
are trivial on the field `K` of the elements with support outside of the interval. Almost every
such place is trivial on `A` or on `M`. If it is not trivial on `A`, then the absolute value of a
sum `∑ k, x k * ψ k` with `x k ∈ A` and elements `ψ k ∈ M` that are linearly independent over `K`
is the maximum of the absolute values of the `x k` (`P0160.System.ae_abv_sum_left`). The same is
true with the roles of `A` and `M` exchanged (`P0160.System.ae_abv_sum_right`).
-/

@[expose] public section

open P0102 MeasureTheory Function Filter Topology

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ}

/-- The absolute value of a sum of products at a place at which the position `p` recurs and that is
trivial on the elements with the position `p`. -/
theorem abv_sum_eq_of_recurs (R : S.H.Repr) {p q : ℚ} {w : R.Ω} (hrec : Recurs R a b p q w)
    (hp : IsTrivial R a b {p} w) {r : ℕ} {x ψ : Fin r → S.L} (hx : ∀ k, x k ∈ S.sector a b {q})
    (hψ : ∀ k, ψ k ∈ S.sector a b {p}) (hli : LinearIndependent (S.sector a b ∅) ψ) :
    R.abv w (∑ k, x k * ψ k) = ⨆ k, R.abv w (x k) := by
  have hK : IsTrivial R a b ∅ w := hp.mono (Finset.empty_subset _)
  have hv : IsNonarchimedean (R.abv w) := hp.isNonarchimedean
  have hsup (k) : R.abv w (x k) ≤ ⨆ k, R.abv w (x k) :=
    le_ciSup (f := fun k => R.abv w (x k)) (Set.finite_range _).bddAbove k
  have hsup0 : 0 ≤ ⨆ k, R.abv w (x k) := Real.iSup_nonneg fun k => (R.abv w).nonneg _
  refine le_antisymm (sum_le_of_isNonarchimedean hv _ hsup0 fun k _ => ?_) ?_
  · rw [map_mul]
    exact (mul_le_mul (hsup k) (hp.abv_le_one (hψ k)) ((R.abv w).nonneg _) hsup0).trans_eq
      (mul_one _)
  rcases isEmpty_or_nonempty (Fin r) with h | h
  · simp
  refine ciSup_le fun k => ?_
  have key (ε : ℝ) (hε : 0 < ε) :
      R.abv w (x k) ≤ Real.exp ε * R.abv w (∑ k, x k * ψ k) := by
    obtain ⟨V, hV, h1, -⟩ := exists_matrix_of_active R hrec (x := fun _ : Unit => x)
      (fun _ => hx) (ψ := fun _ : Unit => ψ) (fun _ => hψ) (fun c hc => by
        refine funext (Fintype.linearIndependent_iff.1 hli c ?_)
        simpa [Subfield.smul_def] using hc ()) hε
    have h2 : x k = ∑ j, ((V⁻¹ k j : S.sector a b ∅) : S.L) * ∑ l, (V j l : S.L) * x l := by
      have h3 : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul _ hV.isUnit
      have h4 (l) : ∑ j, ((V⁻¹ k j : S.sector a b ∅) : S.L) * (V j l : S.L) =
          if k = l then 1 else 0 := by
        have h5 := congrArg Subtype.val (congrFun (congrFun h3 k) l)
        rw [Matrix.mul_apply, Matrix.one_apply] at h5
        push_cast at h5
        rw [h5]
        split_ifs <;> rfl
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← mul_assoc, ← Finset.sum_mul, h4, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    rw [h2]
    refine sum_le_of_isNonarchimedean hv _ (by positivity) fun j _ => ?_
    rw [map_mul]
    refine (mul_le_mul (hK.abv_le_one (V⁻¹ k j).2) (h1 () j) ((R.abv w).nonneg _)
      zero_le_one).trans_eq ?_
    simp
  have h1 : Tendsto (fun ε : ℝ => Real.exp ε * R.abv w (∑ k, x k * ψ k)) (𝓝[>] 0)
      (𝓝 (Real.exp 0 * R.abv w (∑ k, x k * ψ k))) :=
    ((Real.continuous_exp.tendsto 0).mul_const _).mono_left nhdsWithin_le_nhds
  rw [Real.exp_zero, one_mul] at h1
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

/-- There is a system of blocks in which `0` and the set `Q` belong to two different blocks. -/
theorem exists_blocks_of_finset (S : System.{w} e) (h0 : a < 0 ∧ 0 < b) {Q : Finset ℚ}
    (hQ : ∀ q ∈ Q, 0 < q ∧ q < b) : ∃ φ : BlockOrder ≃o ℚ,
      ((S.blocks φ).sector (-1) 2 ∅ : Subfield S.L) = S.sector a b ∅ ∧
        S.sector a b {0} ≤ (S.blocks φ).sector (-1) 2 {0} ∧
          S.sector a b Q ≤ (S.blocks φ).sector (-1) 2 {1} := by
  obtain ⟨c, d, hc, hcd, hd, hQcd⟩ := exists_interval_of_finset h0.2 hQ
  obtain ⟨φ, ha, hb, hφ0, -, -, hφ1⟩ := exists_blocks h0.1 hc hcd hd
  refine ⟨φ, blocks_sector_empty ha hb, sector_le_blocks_sector ha hb fun p hp => ?_,
    sector_le_blocks_sector ha hb fun p hp =>
      Finset.mem_singleton.2 (hφ1 p (hQcd p hp).1 (hQcd p hp).2)⟩
  rw [Finset.mem_singleton.1 hp, hφ0]
  exact Finset.mem_singleton_self _

/-- **Places that are not trivial on the elements with the position `0`**, but on those with support
outside of the interval. -/
theorem ae_abv_sum_left [Countable S.L] (R : S.H.Repr) (h0 : a < 0 ∧ 0 < b) {Q : Finset ℚ}
    (hQ : ∀ q ∈ Q, 0 < q ∧ q < b) :
    ∀ᵐ w ∂R.ν, IsTrivial R a b ∅ w → ¬ IsTrivial R a b {0} w → IsTrivial R a b Q w ∧
      ∀ (r : ℕ) (x ψ : Fin r → S.L), (∀ k, x k ∈ S.sector a b {0}) →
        (∀ k, ψ k ∈ S.sector a b Q) → LinearIndependent (S.sector a b ∅) ψ →
          R.abv w (∑ k, x k * ψ k) = ⨆ k, R.abv w (x k) := by
  obtain ⟨φ, hE, hφ0, hφQ⟩ := S.exists_blocks_of_finset h0 hQ
  have hcount : Countable (S.blocks φ).L := inferInstanceAs (Countable S.L)
  filter_upwards [ae_exists_shift_out (S := S.blocks φ) (a := -1) (b := 2) R (p := 1) (q := 0)
      (by norm_num) (by norm_num) (by norm_num),
    ae_isTrivial_or_isTrivial (S := S.blocks φ) (a := -1) (b := 2) R (J := {0}) (J' := {1})
      (by simp) (by simp)] with w h1 h2 hw hw0
  have h3 : ¬ IsTrivial (S := S.blocks φ) R (-1) 2 {0} w := fun h => hw0 fun c hc => h c (hφ0 hc)
  have h4 : IsTrivial (S := S.blocks φ) R (-1) 2 {1} w :=
    (h2 fun c hc => hw c (hE.le hc)).resolve_left h3
  refine ⟨fun c hc => h4 c (hφQ hc), fun r x ψ hx hψ hli => ?_⟩
  have hli' (K' : Subfield S.L) (h : K' = S.sector a b ∅) : LinearIndependent K' ψ := by
    subst h
    exact hli
  exact abv_sum_eq_of_recurs (S := S.blocks φ) R (h1 h3) h4 (fun k => hφ0 (hx k))
    (fun k => hφQ (hψ k)) (hli' _ hE)

/-- **Places that are not trivial on the elements with positions in `Q`**, but on those with support
outside of the interval. -/
theorem ae_abv_sum_right [Countable S.L] (R : S.H.Repr) (h0 : a < 0 ∧ 0 < b) {Q : Finset ℚ}
    (hQ : ∀ q ∈ Q, 0 < q ∧ q < b) :
    ∀ᵐ w ∂R.ν, IsTrivial R a b ∅ w → ¬ IsTrivial R a b Q w → IsTrivial R a b {0} w ∧
      ∀ (r : ℕ) (x ψ : Fin r → S.L), (∀ k, x k ∈ S.sector a b Q) →
        (∀ k, ψ k ∈ S.sector a b {0}) → LinearIndependent (S.sector a b ∅) ψ →
          R.abv w (∑ k, x k * ψ k) = ⨆ k, R.abv w (x k) := by
  obtain ⟨φ, hE, hφ0, hφQ⟩ := S.exists_blocks_of_finset h0 hQ
  have hcount : Countable (S.blocks φ).L := inferInstanceAs (Countable S.L)
  filter_upwards [ae_exists_shift_out (S := S.blocks φ) (a := -1) (b := 2) R (p := 0) (q := 1)
      (by norm_num) (by norm_num) (by norm_num),
    ae_isTrivial_or_isTrivial (S := S.blocks φ) (a := -1) (b := 2) R (J := {0}) (J' := {1})
      (by simp) (by simp)] with w h1 h2 hw hwQ
  have h3 : ¬ IsTrivial (S := S.blocks φ) R (-1) 2 {1} w := fun h => hwQ fun c hc => h c (hφQ hc)
  have h4 : IsTrivial (S := S.blocks φ) R (-1) 2 {0} w :=
    (h2 fun c hc => hw c (hE.le hc)).resolve_right h3
  refine ⟨fun c hc => h4 c (hφ0 hc), fun r x ψ hx hψ hli => ?_⟩
  have hli' (K' : Subfield S.L) (h : K' = S.sector a b ∅) : LinearIndependent K' ψ := by
    subst h
    exact hli
  exact abv_sum_eq_of_recurs (S := S.blocks φ) R (h1 h3) h4 (fun k => hφQ (hx k))
    (fun k => hφ0 (hψ k)) (hli' _ hE)

end P0160.System
