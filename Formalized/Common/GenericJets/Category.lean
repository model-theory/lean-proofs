module

public import Formalized.Common.GenericJets.SmallRank
public import Mathlib.Topology.Baire.LocallyCompactRegular
import Formalized.Common.GenericJets.Rank
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Existence of generic functions

We consider functions that depend on a sequence `c` of numbers in `[-1, 1]`
(`GenericJets.ParamFamily`). For every index `l` in a countable set there are a compact set `Z l` of
real numbers and functions `v c l 0, v c l 1, …` on `Z l`; in the applications these are the
derivatives of one function. If one changes finitely many members of the sequence, then the
functions change by a linear combination of given functions `e k l i`, one for every member `c k`.

The main result is `ParamFamily.eventually_residual`. For all sequences `c` outside of a meagre set
the following is true. Let `(l t, z t)` be `N` pairs with `z t ∈ Z (l t)`, and suppose that the
change of `c` can change the `N * h` values of the functions `v c (l t) i`, `i < h`, at the `z t`
independently of each other. Then the numbers `z t` and these values have together at least the
transcendence degree `N * h` over the rational numbers.

The proof uses the theorem of Baire. The numbers would lie in one of countably many compact sets of
dimension less than `N * h` (`exists_cover_of_rk_lt`). The members of the sequence can be computed
from the values by the rule of Cramer, so they would lie in the image of a set of this dimension
under a differentiable map, and such an image has no interior.
-/

@[expose] public section

open Filter Matrix Set Topology

namespace GenericJets

/-- Functions `v c l i` on compact sets `Z l` of real numbers that depend affinely on a sequence `c`
of numbers in `[-1, 1]`. The function `e k l i` is the derivative of `v c l i` with respect to the
member `c k`. -/
structure ParamFamily (Λ : Type) where
  /-- The domain of the functions with the index `l`. -/
  Z : Λ → Set ℝ
  isCompact : ∀ l, IsCompact (Z l)
  /-- The functions. -/
  v : (ℕ → ℝ) → Λ → ℕ → ℝ → ℝ
  /-- The directions in which the functions can be changed. -/
  e : ℕ → Λ → ℕ → ℝ → ℝ
  add : ∀ c, (∀ k, |c k| ≤ 1) → ∀ {κ : Type} [Fintype κ] (K : κ → ℕ) (u : κ → ℝ) (l : Λ) (i : ℕ),
    ∀ x ∈ Z l, v (fun k => c k + ∑ s, if K s = k then u s else 0) l i x =
      v c l i x + ∑ s, u s * e (K s) l i x
  continuousOn : ∀ l i, ContinuousOn
    (fun p : (ℕ → Icc (-1 : ℝ) 1) × ℝ => v (fun k => p.1 k) l i p.2) (univ ×ˢ Z l)
  differentiableOn_v : ∀ c, (∀ k, |c k| ≤ 1) → ∀ l i, DifferentiableOn ℝ (v c l i) (Z l)
  differentiableOn_e : ∀ k l i, DifferentiableOn ℝ (e k l i) (Z l)

theorem differentiableOn_det {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E → Matrix ι ι ℝ} {S : Set E}
    (hA : ∀ s s', DifferentiableOn ℝ (fun z => A z s s') S) :
    DifferentiableOn ℝ (fun z => (A z).det) S := by
  have hprod (σ : Equiv.Perm ι) (s : Finset ι) :
      DifferentiableOn ℝ (fun z => ∏ i ∈ s, A z (σ i) i) S := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using differentiableOn_const (1 : ℝ)
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hA _ _).mul ih
  simp only [Matrix.det_apply']
  exact DifferentiableOn.fun_sum fun σ _ => (differentiableOn_const _).mul (hprod σ _)

namespace ParamFamily

variable {Λ : Type} (V : ParamFamily Λ)

/-- The coordinates with numbers at most `h` of the `N` points `(l t, z t)` for the sequence
`c`. -/
def coords {N : ℕ} (h : ℕ) (l : Fin N → Λ) (c : ℕ → ℝ) (z : Fin N → ℝ) :
    Fin N × Fin (h + 1) → ℝ :=
  fun s => crd (V.v c) (l s.1) (z s.1) s.2

/-- This matrix describes how the coordinates with the numbers `1, …, h` of the points `(l t, z t)`
change with the members `c (K s)` of the sequence. -/
def jetMatrix {N h : ℕ} (l : Fin N → Λ) (K : Fin N × Fin h → ℕ) (z : Fin N → ℝ) :
    Matrix (Fin N × Fin h) (Fin N × Fin h) ℝ :=
  Matrix.of fun s s' => V.e (K s') (l s.1) s.2 (z s.1)

/-- Let `T` be a set of dimension less than `N * h`. Then every nonempty open subset of
`ℝ ^ (N * h)` contains a `u` with this property: if `u s` is added to the number `c (K s)` for every
`s`, then there are no `N` points with an invertible matrix whose coordinates are in `T`.

Indeed, `u` is determined by the coordinates of such points, by the rule of Cramer, and it is a
differentiable function of them. So the `u` without this property form a set of dimension less than
`N * h`. -/
theorem exists_forall_coords_notMem {N h : ℕ} (l : Fin N → Λ) (K : Fin N × Fin h → ℕ) {c : ℕ → ℝ}
    (hc : ∀ k, |c k| ≤ 1) {T : Set (Fin N × Fin (h + 1) → ℝ)} (hT : dimH T < (N * h : ℕ))
    {U : Set (Fin N × Fin h → ℝ)} (hU : IsOpen U) (hU' : U.Nonempty) :
    ∃ u ∈ U, ∀ z, (∀ t, z t ∈ V.Z (l t)) → (V.jetMatrix l K z).det ≠ 0 →
      V.coords h l (fun k => c k + ∑ s, if K s = k then u s else 0) z ∉ T := by
  -- the matrix, the right side of the linear equation for `u`, and its solution
  let A : (Fin N × Fin (h + 1) → ℝ) → Matrix (Fin N × Fin h) (Fin N × Fin h) ℝ := fun q =>
    V.jetMatrix l K fun t => q (t, 0)
  let b : (Fin N × Fin (h + 1) → ℝ) → Fin N × Fin h → ℝ := fun q s =>
    q (s.1, s.2.succ) - V.v c (l s.1) s.2 (q (s.1, 0))
  let G : (Fin N × Fin (h + 1) → ℝ) → Fin N × Fin h → ℝ := fun q s =>
    (A q).det⁻¹ * ((A q).updateCol s (b q)).det
  let S : Set (Fin N × Fin (h + 1) → ℝ) := {q | (∀ t, q (t, 0) ∈ V.Z (l t)) ∧ (A q).det ≠ 0}
  have hcomp {f : ℝ → ℝ} {t : Fin N} (hf : DifferentiableOn ℝ f (V.Z (l t))) :
      DifferentiableOn ℝ (fun q : Fin N × Fin (h + 1) → ℝ => f (q (t, 0))) S :=
    hf.fun_comp (differentiable_apply (t, (0 : Fin (h + 1)))).differentiableOn fun q hq => hq.1 t
  have hA (s s') : DifferentiableOn ℝ (fun q => A q s s') S :=
    hcomp (V.differentiableOn_e (K s') (l s.1) s.2)
  have hb (s) : DifferentiableOn ℝ (fun q => b q s) S :=
    (differentiable_apply (s.1, s.2.succ)).differentiableOn.sub
      (hcomp (V.differentiableOn_v c hc (l s.1) s.2))
  have hG : DifferentiableOn ℝ G (T ∩ S) := by
    refine (differentiableOn_pi.2 fun s => ?_ : DifferentiableOn ℝ G S).mono inter_subset_right
    refine ((differentiableOn_det hA).inv fun q hq => hq.2).mul
      (differentiableOn_det fun t t' => ?_)
    by_cases h' : t' = s
    · subst h'
      simpa only [Matrix.updateCol_self] using hb t
    · simpa only [Matrix.updateCol_ne h'] using hA t t'
  have hdim : dimH (T ∩ S) < Module.finrank ℝ (Fin N × Fin h → ℝ) :=
    (dimH_mono inter_subset_left).trans_lt (by simpa using hT)
  obtain ⟨u, huU, hu⟩ :=
    (hG.dense_compl_image_of_dimH_lt_finrank hdim).inter_open_nonempty U hU hU'
  refine ⟨u, huU, fun z hzZ hz hzT => hu ⟨_, ⟨hzT, hzZ, hz⟩, funext fun s => ?_⟩⟩
  set q := V.coords h l (fun k => c k + ∑ s, if K s = k then u s else 0) z
  have h1 : (A q).det ≠ 0 := hz
  have h2 : A q *ᵥ u = b q := by
    funext t
    change ∑ s, V.e (K s) (l t.1) t.2 (z t.1) * u s =
      V.v (fun k => c k + ∑ s, if K s = k then u s else 0) (l t.1) t.2 (z t.1) -
        V.v c (l t.1) t.2 (z t.1)
    rw [V.add c hc K u _ _ _ (hzZ t.1), add_sub_cancel_left]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  change (A q).det⁻¹ * ((A q).updateCol s (b q)).det = u s
  rw [← Matrix.cramer_apply, ← h2, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    inv_mul_cancel_left₀ h1]

/-! ### The closed sets of sequences -/

/-- The set of all sequences `c` for which there are points `(l t, z t)` such that the coordinates
of these points are in `T` and the determinant of the matrix has at least the absolute value
`1 / (n + 1)`. -/
def bad {N h : ℕ} (l : Fin N → Λ) (K : Fin N × Fin h → ℕ) (n : ℕ)
    (T : Set (Fin N × Fin (h + 1) → ℝ)) : Set (ℕ → Icc (-1 : ℝ) 1) :=
  {c | ∃ z, (∀ t, z t ∈ V.Z (l t)) ∧ 1 / ((n : ℝ) + 1) ≤ |(V.jetMatrix l K z).det| ∧
    V.coords h l (fun k => c k) z ∈ T}

/-- The set `bad l K n T` is closed if `T` is closed: it is a projection of a compact set. -/
theorem isClosed_bad {N h : ℕ} (l : Fin N → Λ) (K : Fin N × Fin h → ℕ) (n : ℕ)
    {T : Set (Fin N × Fin (h + 1) → ℝ)} (hT : IsClosed T) : IsClosed (V.bad l K n T) := by
  let Z : Set ((ℕ → Icc (-1 : ℝ) 1) × (Fin N → ℝ)) := univ ×ˢ univ.pi fun t => V.Z (l t)
  have hZ : IsCompact Z := isCompact_univ.prod (isCompact_univ_pi fun t => V.isCompact (l t))
  have h1 : ContinuousOn (fun p : (ℕ → Icc (-1 : ℝ) 1) × (Fin N → ℝ) =>
      V.coords h l (fun k => p.1 k) p.2) Z := by
    refine continuousOn_pi.2 fun ⟨t, i⟩ => ?_
    cases i using Fin.cases with
    | zero => exact ((continuous_apply t).comp continuous_snd).continuousOn
    | succ i =>
      exact ContinuousOn.comp (V.continuousOn (l t) i) (s := Z) (f := fun p => (p.1, p.2 t))
        (by fun_prop) fun p hp => ⟨mem_univ _, hp.2 t (mem_univ t)⟩
  have h2 : ContinuousOn (fun p : (ℕ → Icc (-1 : ℝ) 1) × (Fin N → ℝ) =>
      |(V.jetMatrix l K p.2).det|) Z := by
    refine ContinuousOn.abs ((differentiableOn_det (S := univ.pi fun t => V.Z (l t))
      (A := V.jetMatrix l K) fun s s' => ?_).continuousOn.comp continuous_snd.continuousOn
        fun p hp => hp.2)
    exact (V.differentiableOn_e (K s') (l s.1) s.2).fun_comp
      (differentiable_apply s.1).differentiableOn fun z hz => hz s.1 (mem_univ _)
  have h3 : IsCompact (Z ∩ (fun p : (ℕ → Icc (-1 : ℝ) 1) × (Fin N → ℝ) =>
      (|(V.jetMatrix l K p.2).det|, V.coords h l (fun k => p.1 k) p.2)) ⁻¹'
        (Ici (1 / ((n : ℝ) + 1)) ×ˢ T)) :=
    hZ.of_isClosed_subset ((h2.prodMk h1).preimage_isClosed_of_isClosed hZ.isClosed
      (isClosed_Ici.prod hT)) inter_subset_left
  convert (h3.image continuous_fst).isClosed using 1
  ext c
  simp [bad, Z]

/-- The set `bad l K n T` has no interior if the dimension of `T` is less than `N * h`. -/
theorem interior_bad {N h : ℕ} (l : Fin N → Λ) (K : Fin N × Fin h → ℕ) (n : ℕ)
    {T : Set (Fin N × Fin (h + 1) → ℝ)} (hT : dimH T < (N * h : ℕ)) :
    interior (V.bad l K n T) = ∅ := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  refine eq_empty_iff_forall_notMem.2 fun c₀ hc₀ => ?_
  -- a sequence `t * c₀` in the interior, with `t < 1`
  let Θ : ℝ → ℕ → Icc (-1 : ℝ) 1 := fun t k => projIcc (-1) 1 hle (t * c₀ k)
  have h1 : Continuous Θ :=
    continuous_pi fun k => continuous_projIcc.comp (continuous_id.mul continuous_const)
  have h2 : Θ 1 = c₀ := funext fun k => by simp only [Θ, one_mul, projIcc_val]
  obtain ⟨t, ht, ht0, ht1⟩ : ∃ t, Θ t ∈ interior (V.bad l K n T) ∧ 0 < t ∧ t < 1 := by
    have h3 : ∀ᶠ t in nhdsWithin (1 : ℝ) (Iio 1), Θ t ∈ interior (V.bad l K n T) :=
      nhdsWithin_le_nhds ((isOpen_interior.preimage h1).mem_nhds (by rwa [mem_preimage, h2]))
    exact (h3.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have hc (k : ℕ) : |t * c₀ k| ≤ t := by
    rw [abs_mul, abs_of_pos ht0]
    exact mul_le_of_le_one_right ht0.le (abs_le.2 (c₀ k).2)
  -- small changes of the members with the numbers `K s`
  let Ψ : (Fin N × Fin h → ℝ) → ℕ → Icc (-1 : ℝ) 1 := fun u k =>
    projIcc (-1) 1 hle (t * c₀ k + ∑ s, if K s = k then u s else 0)
  have hΨ : Continuous Ψ := by
    refine continuous_pi fun k => continuous_projIcc.comp (continuous_const.add
      (continuous_finsetSum _ fun s _ => ?_))
    split_ifs
    exacts [continuous_apply s, continuous_const]
  have hV : IsOpen (Ψ ⁻¹' interior (V.bad l K n T) ∩ {u | ∑ s, |u s| < 1 - t}) :=
    (isOpen_interior.preimage hΨ).inter (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := V.exists_forall_coords_notMem l K (fun k => (hc k).trans ht1.le)
    hT hV ⟨0, by simpa [Ψ, Θ] using ht, by simpa using ht1⟩
  obtain ⟨z, hz, hz1, hz2⟩ := interior_subset hu1
  refine hu z hz (abs_pos.1 (lt_of_lt_of_le (by positivity) hz1)) ?_
  convert hz2 using 2
  funext k
  refine (congrArg Subtype.val (projIcc_of_mem hle (abs_le.1 ?_))).symm
  calc |t * c₀ k + ∑ s, if K s = k then u s else 0|
      ≤ t + ∑ s, |u s| := by
        refine (abs_add_le _ _).trans (add_le_add (hc k) ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun s _ => ?_)))
        split_ifs <;> simp
    _ ≤ 1 := by linarith [show ∑ s, |u s| < 1 - t from hu2]

/-- **Generic sequences.** For all sequences `c` outside of a meagre set the following is true. Let
`(l t, z t)` be `N` pairs with `z t ∈ Z (l t)`, and suppose that for `N * h` members of the sequence
the matrix is invertible that describes the change of the values of `v c (l t) i`, `i < h`, at the
`z t`. Then the numbers `z t` and these values have together at least the transcendence degree
`N * h` over the rational numbers. -/
theorem eventually_residual [Countable Λ] : ∀ᶠ c in residual (ℕ → Icc (-1 : ℝ) 1),
    ∀ (N h : ℕ) (l : Fin N → Λ) (z : Fin N → ℝ), (∀ t, z t ∈ V.Z (l t)) →
      (∃ K : Fin N × Fin h → ℕ, (V.jetMatrix l K z).det ≠ 0) →
        N * h ≤ (acl ℝ).rk ∅ (range (V.coords h l (fun k => c k) z)) := by
  choose S hS1 hS2 hS3 using fun (N h : ℕ) (hM : 0 < N * h) =>
    exists_cover_of_rk_lt (Fin N × Fin (h + 1)) hM
  have hmeagre : IsMeagre (⋃ (N : ℕ) (h : ℕ) (hM : 0 < N * h) (l : Fin N → Λ)
      (K : Fin N × Fin h → ℕ) (n : ℕ) (m : ℕ), V.bad l K n (S N h hM m)) :=
    isMeagre_iUnion fun N => isMeagre_iUnion fun h => isMeagre_iUnion fun hM =>
      isMeagre_iUnion fun l => isMeagre_iUnion fun K => isMeagre_iUnion fun n =>
        isMeagre_iUnion fun m => IsNowhereDense.isMeagre
          ((V.isClosed_bad l K n (hS1 N h hM m).isClosed).isNowhereDense_iff.2
            (V.interior_bad l K n (hS2 N h hM m)))
  filter_upwards [hmeagre] with c hc N h l z hz ⟨K, hK⟩
  by_contra! hlt
  have hM : 0 < N * h := (Nat.zero_le _).trans_lt hlt
  obtain ⟨m, hm⟩ := hS3 N h hM _ hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hK)
  refine hc ?_
  simp only [mem_iUnion]
  exact ⟨N, h, hM, l, K, n, m, z, hz, hn.le, hm⟩

end ParamFamily

end GenericJets
