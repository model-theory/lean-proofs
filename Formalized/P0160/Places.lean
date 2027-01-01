module

public import Formalized.Common.ConeLaw
public import Formalized.Common.ExchangeableEvents
public import Formalized.P0102.Places.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Laws of tuples of absolute values

Let `H` be a global height on a countable field `L`, and let `(|·|_w)` be a representation of `H` by
absolute values, for `w` in a measure space `(Ω, ν)`. We collect the facts on the functions
`w ↦ log |c|_w` that are used in the paper on P0160.

The main one is Section 2.2 of the paper: the integral of a homogeneous function of
`(log |c₁|, …, log |cₙ|)` is determined by the heights, so it does not change if an embedding `τ` of
`L` into itself that preserves the height is applied to the `cᵢ` (`P0160.law`). Here the statement
is about the measure `ν × du` on `Ω × (0, ∞)` and about the numbers `log |c|_w / u`.

## Main definitions and results

* `P0160.lg R w c`: the number `log |c|_w`, which is `0` for `c = 0`.
* `P0160.sigmaFinite`: the measure `ν` is `σ`-finite.
* `P0160.ell R p c`: the number `log |c|_w / u` for `p = (w, u)`.
* `P0160.law`: the invariance under height preserving embeddings.
-/

@[expose] public section

open P0102 MeasureTheory Set ConeLaw
open scoped ENNReal

universe w

namespace P0160

variable {e : ℝ} {L : Type w} [Field L] {H : GVFHeight e L} (R : H.Repr)

/-- The logarithm of the absolute value `|c|_w`. It is `0` for `c = 0`. -/
noncomputable def lg (w : R.Ω) (c : L) : ℝ := Real.log (R.abv w c)

theorem lg_zero (w : R.Ω) : lg R w 0 = 0 := by rw [lg, map_zero, Real.log_zero]

theorem lg_one (w : R.Ω) : lg R w 1 = 0 := by rw [lg, map_one, Real.log_one]

theorem lg_mul (w : R.Ω) {c d : L} (hc : c ≠ 0) (hd : d ≠ 0) :
    lg R w (c * d) = lg R w c + lg R w d := by
  rw [lg, map_mul, Real.log_mul ((R.abv w).ne_zero hc) ((R.abv w).ne_zero hd), lg, lg]

theorem lg_neg (w : R.Ω) (c : L) : lg R w (-c) = lg R w c := by rw [lg, AbsoluteValue.map_neg, lg]

theorem lg_sub_comm (w : R.Ω) (c d : L) : lg R w (c - d) = lg R w (d - c) := by
  rw [← lg_neg, neg_sub]

theorem exp_lg (w : R.Ω) {c : L} (hc : c ≠ 0) : Real.exp (lg R w c) = R.abv w c :=
  Real.exp_log ((R.abv w).pos hc)

theorem measurable_lg (c : L) : Measurable fun w => lg R w c :=
  Real.measurable_log.comp (R.measurable_abv c)

theorem integrable_lg (c : L) : Integrable (fun w => lg R w c) R.ν := by
  by_cases hc : c = 0
  · simp only [hc, lg_zero]
    exact integrable_zero _ _ _
  · exact R.integrable_log c hc

theorem exists_lg_ne_zero (w : R.Ω) : ∃ c : L, lg R w c ≠ 0 := by
  obtain ⟨c, hc, h1⟩ := R.isNontrivial w
  refine ⟨c, fun h => ?_⟩
  rcases Real.log_eq_zero.1 h with h2 | h2 | h2
  · exact hc ((R.abv w).eq_zero.1 h2)
  · exact h1 h2
  · linarith [(R.abv w).nonneg c]

/-- The logarithm of the largest absolute value of a tuple of nonzero elements. -/
theorem log_iSup_eq_sup' (w : R.Ω) {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → L}
    (hx : ∀ i, x i ≠ 0) : Real.log (⨆ i, R.abv w (x i)) =
      Finset.univ.sup' Finset.univ_nonempty fun i => lg R w (x i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => lg R w (x i)
  have h1 : ⨆ i, R.abv w (x i) = R.abv w (x i) := by
    refine le_antisymm (ciSup_le fun j => ?_) 
      (le_ciSup (f := fun i => R.abv w (x i)) (Finite.bddAbove_range _) i)
    have h2 := Finset.le_sup' (fun i => lg R w (x i)) (Finset.mem_univ j)
    rw [hi] at h2
    exact (Real.log_le_log_iff ((R.abv w).pos (hx j)) ((R.abv w).pos (hx i))).1 h2
  rw [h1, hi, lg]

/-- The measure of a representation is `σ`-finite. -/
theorem sigmaFinite [Countable L] : SigmaFinite R.ν := by
  refine Measure.sigmaFinite_of_countable
    (countable_range fun q : L × ℕ => {w | 1 / ((q.2 : ℝ) + 1) ≤ ‖lg R w q.1‖}) ?_ ?_
  · rintro _ ⟨q, rfl⟩
    exact (integrable_lg R q.1).measure_norm_ge_lt_top (by positivity)
  · refine eq_univ_of_forall fun w => ?_
    obtain ⟨c, hc⟩ := exists_lg_ne_zero R w
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hc)
    exact ⟨_, ⟨(c, n), rfl⟩, hn.le⟩

/-- The number `log |c|_w / u` for a point `p = (w, u)` of `Ω × (0, ∞)`. -/
noncomputable def ell (p : R.Ω × ℝ) (c : L) : ℝ := lg R p.1 c / p.2

theorem measurable_ell (c : L) : Measurable fun p => ell R p c :=
  ((measurable_lg R c).comp measurable_fst).div measurable_snd

/-- A homomorphism `τ` of `L` into itself preserves the height. -/
def Preserves (H : GVFHeight e L) (τ : L →+* L) : Prop :=
  ∀ {n : ℕ} (x : Fin n → L), H.toFun (τ ∘ x) = H.toFun x

theorem isFamily (τ : L →+* L) :
    IsFamily R.ν fun w (g : Lˣ) => lg R w (τ g) where
  isChar w x y := by
    change lg R w (τ (x * y : Lˣ)) = lg R w (τ x) + lg R w (τ y)
    rw [Units.val_mul, map_mul, lg_mul R w (by simp) (by simp)]
  measurable g := measurable_lg R _
  integrable g := integrable_lg R _

theorem integral_sup'_lg (τ : L →+* L) {A : Finset Lˣ} (hA : A.Nonempty) :
    ∫ w, A.sup' hA (fun g => lg R w (τ g)) ∂R.ν =
      H.toFun fun i : Fin A.card => τ (A.equivFin.symm i : Lˣ) := by
  have hn : Nonempty (Fin A.card) := ⟨⟨0, hA.card_pos⟩⟩
  rw [R.toFun_eq _ fun h => ?_]
  · refine integral_congr_ae (.of_forall fun w => ?_)
    refine Eq.trans ?_ (log_iSup_eq_sup' R w (x := fun i : Fin A.card =>
      τ (A.equivFin.symm i : Lˣ)) fun i => by simp).symm
    refine le_antisymm (Finset.sup'_le _ _ fun g hg => ?_) (Finset.sup'_le _ _ fun i _ => ?_)
    · have := Finset.le_sup' (fun i : Fin A.card => lg R w (τ (A.equivFin.symm i : Lˣ)))
        (Finset.mem_univ (A.equivFin ⟨g, hg⟩))
      refine le_trans (le_of_eq ?_) this
      rw [Equiv.symm_apply_apply]
    · exact Finset.le_sup' (fun g : Lˣ => lg R w (τ g)) (A.equivFin.symm i).2
  · have := congrFun h hn.some
    simp at this

/-- **The law of a tuple of absolute values is determined by the height.** Let `τ` be an embedding
of `L` into itself that preserves the height, let `(z_i)` be a family of elements of `L`, and let
`A` be a measurable set of vectors that does not contain `0`. Then the vectors
`(log |z_i|_w / u)_i` and `(log |τ(z_i)|_w / u)_i` lie in `A` for sets of points `(w, u)` of the
same measure. -/
theorem law [Countable L] {τ : L →+* L} (hτ : Preserves H τ) {ι : Type*} (z : ι → L)
    {A : Set (ι → ℝ)} (hA : MeasurableSet A) (h0 : 0 ∉ A) :
    cone R.ν {p | (fun i => ell R p (τ (z i))) ∈ A} =
      cone R.ν {p | (fun i => ell R p (z i)) ∈ A} := by
  classical
  have := sigmaFinite R
  have : Countable Lˣ := Units.val_injective.countable
  -- the map that forgets all coordinates except the `z i`
  let f (v : Lˣ → ℝ) (i : ι) : ℝ := if h : z i = 0 then 0 else v (Units.mk0 (z i) h)
  have hf : Measurable f := Measurable.of_eval fun i => by
    by_cases h : z i = 0
    · simp only [f, h, dite_true]
      exact measurable_const
    · simp only [f, h, dite_false]
      exact measurable_pi_apply _
  have hf0 : f 0 = 0 := by
    funext i
    simp [f]
  have hs : SameMaxima R.ν R.ν (fun w (g : Lˣ) => lg R w (τ g))
      fun w (g : Lˣ) => lg R w (RingHom.id L g) := fun B hB => by
    rw [integral_sup'_lg R τ hB, integral_sup'_lg R (RingHom.id L) hB]
    exact hτ _
  have h1 := cone_preimage_eq (isFamily R τ) (isFamily R (RingHom.id L)) hs (hf hA)
    (by rwa [mem_preimage, hf0])
  have h2 (σ : L →+* L) : toFunctions (fun w (g : Lˣ) => lg R w (σ g)) ⁻¹' (f ⁻¹' A) =
      {p | (fun i => ell R p (σ (z i))) ∈ A} := by
    ext p
    simp only [mem_preimage, mem_ofPred_eq]
    rw [show f (toFunctions (fun w (g : Lˣ) => lg R w (σ g)) p) =
      fun i => ell R p (σ (z i)) from funext fun i => ?_]
    by_cases h : z i = 0
    · simp [f, h, ell, lg_zero]
    · simp [f, h, ell, toFunctions]
  rw [h2, h2] at h1
  exact h1

end P0160
