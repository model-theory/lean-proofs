module

public import Formalized.P0102.V4.Plucker
public import Formalized.P0160.MainEstimate.SmallVectors

/-!
# Small vectors over the elements with support outside of the interval

Let all subspaces over the fields of a system have small bases (`P0160.System.HasSmallBases`). Then
the property `P0160.System.SmallVectors` holds for the field `K` of the elements with support
outside of the interval, with one copy and with the constant `ρ`
(`P0160.System.smallVectors_base`).
-/

@[expose] public section

open P0102 MeasureTheory Matrix Function

universe w

namespace P0160

section Integral

variable {e : ℝ} {L : Type w} [Field L] {H : GVFHeight e L}

/-- The height of a tuple is an integral. -/
theorem height_eq_integral (R : H.Repr) {ι : Type*} [Finite ι] {x : ι → L} (hx : x ≠ 0) :
    H.height x = ∫ w, Real.log (⨆ i, R.abv w (x i)) ∂R.ν := by
  have hx' : x ∘ (Finite.equivFin ι).symm ≠ 0 := fun h => hx (funext fun i => by
    simpa using congrFun h (Finite.equivFin ι i))
  rw [GVFHeight.height, R.toFun_eq _ hx']
  refine integral_congr_ae (.of_forall fun w => ?_)
  exact congrArg Real.log ((Finite.equivFin ι).symm.iSup_comp (g := fun i => R.abv w (x i)))

theorem wminor_zero {ι κ : Type*} [Fintype κ] [DecidableEq κ] (v : L → ℝ) (Y : Matrix ι κ L) :
    wminor v Y (fun _ _ => 0) = ⨆ f : κ → ι, v (Y.submatrix f id).det := by
  simp [wminor]

theorem wnorm_zero {ι κ : Type*} [Fintype κ] (v : L → ℝ) (Y : Matrix ι κ L) (x : κ → L) :
    wnorm v Y (fun _ _ => 0) x = ⨆ s, v ((Y *ᵥ x) s) := by
  simp [wnorm]

theorem plucker_eq_integral (R : H.Repr) {ι : Type*} [Finite ι] {r : ℕ} {Y : Matrix ι (Fin r) L}
    (hY : ∃ f, (Y.submatrix f id).det ≠ 0) :
    H.plucker Y = ∫ w, Real.log (wminor (R.abv w) Y fun _ _ => 0) ∂R.ν := by
  have h1 : minors Y ≠ 0 := Function.ne_iff.2 hY
  rw [GVFHeight.plucker, height_eq_integral R h1]
  simp only [wminor_zero, minors]

end Integral

namespace System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ}

theorem shift_refl (c : S.L) : S.shift (RelEmbedding.refl _) c = c := by
  obtain ⟨F, hF⟩ := S.exists_mem_supp c
  exact shift_eq_self hF fun _ _ => rfl

/-- **Small vectors over the field of the elements with support outside of the interval.** -/
theorem smallVectors_base (hsb : S.HasSmallBases) (R : S.H.Repr) :
    SmallVectors R a b (S.sector a b ∅) S.H.rho := by
  classical
  intro P hP m r hr Y hY hdet η hη
  have hY' (s i) : Y s i ∈ S.sector a b P := sup_le (sector_mono (Finset.empty_subset _)) le_rfl
    (hY s i)
  obtain ⟨F, hF, hYF⟩ := exists_forall_mem_sector (Finset.univ : Finset (Fin m × Fin r))
    (c := fun p => Y p.1 p.2) fun p _ => hY' p.1 p.2
  let T := S.supp (P ∪ F)
  have hT : T ≤ S.sector a b P := fun c hc => ⟨F, hF, hc⟩
  let Y' : Matrix (Fin m) (Fin r) T := Matrix.of fun s i => ⟨Y s i, hYF (s, i) (Finset.mem_univ _)⟩
  have hYY' : Y'.map T.subtype = Y := rfl
  have hdet' : ∃ f, (Y'.submatrix f id).det ≠ 0 := by
    obtain ⟨f, hf⟩ := hdet
    refine ⟨f, fun h => hf ?_⟩
    have h1 := congrArg T.subtype h
    rwa [RingHom.map_det, map_zero] at h1
  have hli : LinearIndependent T Y'.col := by
    obtain ⟨f, hf⟩ := hdet'
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h0 : c = 0 := by
      refine Matrix.eq_zero_of_mulVec_eq_zero hf ?_
      funext i
      have h1 := congrFun hc (f i)
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h1
    exact fun k => congrFun h0 k
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨C, hC, hle⟩ := hsb (P ∪ F) r hr m Y' hli (r * η) (by positivity)
  have hne : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  -- a column of small height
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset (Fin r)))
    (f := fun j => (S.H.comap T.subtype).height fun i => (Y' * C) i j)
    (g := fun _ => S.H.plucker Y / r + S.H.rho * Real.log r + η) Finset.univ_nonempty (by
      refine hle.trans_eq ?_
      have h1 : (S.H.comap T.subtype).plucker Y' = S.H.plucker Y := by
        change S.H.height (T.subtype ∘ minors Y') = S.H.height (minors Y)
        congr 1
        funext f
        exact RingHom.map_det _ _
      rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp)
  let x₀ : Fin r → S.L := fun k => (C k j : S.L)
  have hx₀ : x₀ ≠ 0 := fun h => hC (det_eq_zero_of_column_eq_zero j fun k =>
    Subtype.ext (congrFun h k))
  have hYx : Y *ᵥ x₀ ≠ 0 := by
    obtain ⟨f, hf⟩ := hdet
    exact mulVec_ne_zero hf hx₀
  refine ⟨1, fun _ => RelEmbedding.refl _, fun i => x₀ (i 0), one_pos, ⟨fun _ _ _ => rfl,
    fun i j hij => absurd hij (by simp [Subsingleton.elim i j])⟩, ?_, fun i => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 hx₀
    exact Function.ne_iff.2 ⟨fun _ => k, hk⟩
  · refine (le_sup_right : S.sector a b _ ≤ _) ?_
    have h1 : P ⊆ copiesOf P fun _ : Fin 1 => RelEmbedding.refl (· ≤ · : ℚ → ℚ → Prop) :=
      fun p hp => Finset.mem_biUnion.2 ⟨0, Finset.mem_univ _, Finset.mem_map.2 ⟨p, hp, rfl⟩⟩
    exact sector_mono h1 (hT (C _ _).2)
  · have h1 (w : R.Ω) : wnorm (R.abv w) (tpow (S.copyMatrix Y fun _ : Fin 1 => RelEmbedding.refl _))
        (S.copyWeight (fun _ _ => 0) fun _ : Fin 1 => RelEmbedding.refl _) (fun i => x₀ (i 0)) =
          ⨆ s, R.abv w ((Y *ᵥ x₀) s) := by
      refine (Equiv.funUnique (Fin 1) (Fin m)).iSup_congr fun s => ?_
      simp only [copyWeight, Finset.sum_const_zero, Real.exp_zero, mul_one]
      refine congrArg (R.abv w) (Eq.symm ?_)
      refine ((Equiv.funUnique (Fin 1) (Fin r)).symm.sum_comp _).symm.trans ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [tpow_apply, copyMatrix, shift_refl]
    simp only [h1, Nat.cast_one, one_mul, Fintype.card_fin]
    rw [← height_eq_integral R hYx, ← plucker_eq_integral R hdet]
    refine le_trans (le_of_eq ?_) hj
    change _ = S.H.height (T.subtype ∘ fun i => (Y' * C) i j)
    congr 1
    funext s
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, x₀, Y']

end System

end P0160
