module

public import Formalized.Common.GenericJets.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Formalized.Common.GenericJets.Rank
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Data.Finsupp.Encodable
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Real points of small transcendence degree

All points of `ℝ ^ ι` whose coordinates have a transcendence degree less than `M` lie in countably
many compact sets of Hausdorff dimension less than `M` (`exists_cover_of_rk_lt`).

For such a point `p` let `I` be a maximal set of indices for which the coordinates `p i`, `i ∈ I`,
are algebraically independent. It has fewer than `M` elements. For every other index `m` there is a
polynomial `P m` with rational coefficients in the variables `x i`, `i ∈ I`, and `x m` such that
`P m p = 0` and `∂ (P m) / ∂ (x m) (p) ≠ 0` (`SmallRank.exists_simple_relations`). Consider the set
of all points `x` with these two properties for which the numbers `|x i|` and
`|∂ (P m) / ∂ (x m) (x)|⁻¹` are at most `s` (`SmallRank.simpleZeros`).

* This set is compact.
* The map that replaces the coordinates `x m`, `m ∉ I`, by `P m x` has an injective derivative at
  every point of the set. So it is locally injective, and its local inverses are Lipschitz maps. It
  maps the set into the space of all points whose coordinates outside of `I` are zero. So the
  dimension of the set is at most `#I` (`SmallRank.dimH_simpleZeros_le`).
* There are only countably many possibilities for `I`, the polynomials and the natural number `s`.
-/

@[expose] public section

open Set MvPolynomial

namespace GenericJets

namespace SmallRank

/-! ### Relations between the coordinates of a point -/

/-- If the numbers `p i`, `i ∈ I`, are algebraically independent, but not together with `p m`, then
there is a polynomial relation between these numbers whose partial derivative with respect to the
variable number `m` does not vanish at `p`. -/
theorem exists_simple_relation {ι K : Type*} [Field K] [CharZero K] {p : ι → K} {I : Set ι} {m : ι}
    (hI : AlgebraicIndepOn ℚ p I) (hm : ¬ AlgebraicIndepOn ℚ p (insert m I)) :
    ∃ P ∈ supported ℚ (insert m I), aeval p P = 0 ∧ aeval p (pderiv m P) ≠ 0 := by
  classical
  have key (s : Set ι) : AlgebraicIndepOn ℚ p s ↔
      ∀ P ∈ supported ℚ s, aeval p P = 0 → P = 0 := algebraicIndependent_comp_subtype
  rw [key] at hI hm
  push Not at hm
  obtain ⟨P, hP, hP0, hne⟩ := hm
  -- a relation of the least possible degree has this property
  induction hd : P.totalDegree using Nat.strong_induction_on generalizing P with
  | _ d ih =>
    by_cases h : aeval p (pderiv m P) = 0
    · have h1 : pderiv m P ≠ 0 := by
        -- otherwise the variable number `m` does not occur in `P`
        intro h0
        refine hne (hI P (mem_supported.2 fun i hi => ?_) hP0)
        refine (mem_supported.1 hP hi).resolve_left ?_
        rintro rfl
        obtain ⟨u, hu, hiu⟩ := (mem_vars_iff_mem_support i).1 hi
        have h2 := coeff_pderiv (i := i) P (u - Finsupp.single i 1)
        rw [h0, Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hiu)] at h2
        exact mul_ne_zero (mem_support_iff.1 hu) (by positivity) (h2.symm.trans (by simp))
      have h2 : (pderiv m P).totalDegree < d := by
        have h3 := totalDegree_pderiv_le m P
        have h4 : P.totalDegree ≠ 0 := fun h4 => h1 (by
          rw [totalDegree_eq_zero_iff_eq_C.1 h4, pderiv_C])
        omega
      exact ih _ h2 _ (mem_supported.2 ((Finset.coe_subset.2 (vars_pderiv_subset m P)).trans
        (mem_supported.1 hP))) h h1 rfl
    · exact ⟨P, hP, hP0, h⟩

/-- For every point `p` there is a set `I` of indices with at most as many elements as the
transcendence degree of the coordinates, such that every other coordinate `p m` is a simple zero of
a polynomial whose coefficients are polynomials in the numbers `p i`, `i ∈ I`. -/
theorem exists_simple_relations {ι K : Type*} [Finite ι] [Field K] [CharZero K] (p : ι → K) :
    ∃ I : Finset ι, I.card ≤ (acl K).rk ∅ (range p) ∧ ∃ P : ι → MvPolynomial ι ℚ, ∀ m ∉ I,
      P m ∈ supported ℚ (insert m (I : Set ι)) ∧ aeval p (P m) = 0 ∧
        aeval p (pderiv m (P m)) ≠ 0 := by
  classical
  obtain ⟨I, hI⟩ := (toFinite {I : Finset ι | AlgebraicIndepOn ℚ p (I : Set ι)}).exists_maximal
    ⟨∅, by
      have : IsEmpty ((∅ : Finset ι) : Set ι) := by simp
      exact algebraicIndependent_empty_type⟩
  have hI' : AlgebraicIndepOn ℚ p (I : Set ι) := hI.prop
  have h (m : ι) (hm : m ∉ I) := exists_simple_relation hI' (m := m) fun h => hm <|
    hI.le_of_ge (y := insert m I) (by simpa using h) (Finset.subset_insert m I)
      (Finset.mem_insert_self m I)
  choose! P hP using h
  exact ⟨I, by simpa using card_le_rk hI' (finite_range p) fun i =>
    (acl K).le_closure _ (mem_range_self i.1), P, hP⟩

/-! ### The dimension of a set with a locally injective map -/

/-- If `f` maps `S` into `T` and has an injective derivative (in the strict sense) at every point of
`S`, then the dimension of `S` is at most the dimension of `T`. -/
theorem dimH_le_of_hasStrictFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {S : Set E}
    {T : Set F} (hf : MapsTo f S T)
    (h : ∀ p ∈ S, ∃ A : E →L[ℝ] F, Function.Injective A ∧ HasStrictFDerivAt f A p) :
    dimH S ≤ dimH T := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  by_contra! hlt
  obtain ⟨p, hp, hpt⟩ := exists_mem_nhdsWithin_lt_dimH_of_lt_dimH hlt
  obtain ⟨A, hA, hfA⟩ := h p hp
  obtain ⟨K, hK0, hK⟩ := (A : E →ₗ[ℝ] F).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hA)
  have hK2 : K⁻¹ / 2 < K⁻¹ := NNReal.half_lt_self (inv_pos.2 hK0).ne'
  obtain ⟨U, hU, hfU⟩ := hfA.approximates_deriv_on_nhds (c := K⁻¹ / 2) (.inr (by positivity))
  -- in a neighbourhood `U` of `p` the map `f` has a Lipschitz inverse
  have h1 : AntilipschitzWith (K⁻¹ - K⁻¹ / 2)⁻¹ (U.domRestrict f) := by
    convert! (hK.domRestrict U).add_lipschitzWith hfU.lipschitzWith_sub hK2
    simp [domRestrict]
  refine (hpt _ (inter_mem_nhdsWithin S hU)).not_ge ?_
  calc dimH (S ∩ U) = dimH (((↑) : U → E) '' ((↑) ⁻¹' S)) := by
        rw [Subtype.image_preimage_coe, inter_comm]
    _ = dimH ((↑) ⁻¹' S : Set U) := isometry_subtypeVal.dimH_image _
    _ ≤ dimH (U.domRestrict f '' ((↑) ⁻¹' S)) := h1.le_dimH_image _
    _ ≤ dimH T := dimH_mono (by
        rintro _ ⟨x, hx, rfl⟩
        exact hf hx)

/-! ### Simple zeros of polynomials -/

variable {ι : Type*} [Fintype ι]

/-- The derivative of a polynomial function. -/
theorem hasStrictFDerivAt_aeval (P : MvPolynomial ι ℚ) (x : ι → ℝ) :
    HasStrictFDerivAt (fun y : ι → ℝ => aeval y P)
      (∑ j, aeval x (pderiv j P) • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    convert! hasStrictFDerivAt_const (𝕜 := ℝ) (algebraMap ℚ ℝ a) x using 1
    · simp
    · ext y
      simp
  | add P Q hP hQ =>
    convert! hP.add hQ using 1
    · ext y
      simp
    · ext y
      simp [Finset.sum_add_distrib, add_mul]
  | mul_X P i hP =>
    convert! hP.mul (hasStrictFDerivAt_apply i x) using 1
    · ext y
      simp
    · ext y
      simp [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Pi.single_apply, apply_ite, mul_comm,
        mul_left_comm]

/-- The set of all points `x` with `|x i| ≤ s` for all `i`, such that for every `m ∉ I` the
polynomial `P m` vanishes at `x` and its partial derivative with respect to the variable number `m`
does not vanish at `x`; more exactly, `s` times its absolute value is at least `1`. -/
def simpleZeros (I : Finset ι) (P : ι → MvPolynomial ι ℚ) (s : ℕ) : Set (ι → ℝ) :=
  {x | (∀ i, |x i| ≤ s) ∧ ∀ m ∉ I, aeval x (P m) = 0 ∧ 1 ≤ s * |aeval x (pderiv m (P m))|}

/-- The set `simpleZeros I P s` is closed and bounded. -/
theorem isCompact_simpleZeros (I : Finset ι) (P : ι → MvPolynomial ι ℚ) (s : ℕ) :
    IsCompact (simpleZeros I P s) := by
  have hc (Q : MvPolynomial ι ℚ) : Continuous fun x : ι → ℝ => aeval x Q :=
    continuous_iff_continuousAt.2 fun x => (hasStrictFDerivAt_aeval Q x).continuousAt
  refine (isCompact_closedBall (0 : ι → ℝ) s).of_isClosed_subset ?_ fun x hx => ?_
  · simp only [simpleZeros, ofPred_and, ofPred_forall]
    refine (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun m => isClosed_iInter fun _ => ?_)
    exact (isClosed_eq (hc _) continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul (hc _).abs))
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg s.cast_nonneg]
    exact hx.1

/-- If the polynomial `P m` contains only the variables with numbers in `I` and the variable number
`m`, for every `m ∉ I`, then the dimension of `simpleZeros I P s` is at most the number of elements
of `I`. -/
theorem dimH_simpleZeros_le {I : Finset ι} {P : ι → MvPolynomial ι ℚ} (s : ℕ)
    (hP : ∀ m ∉ I, P m ∈ supported ℚ (insert m (I : Set ι))) :
    dimH (simpleZeros I P s) ≤ I.card := by
  classical
  -- the range of `L` is the set of all points whose coordinates outside of `I` are zero
  let L (z : I → ℝ) (m : ι) : ℝ := if h : m ∈ I then z ⟨m, h⟩ else 0
  have hL : dimH (range L) ≤ I.card := by
    have h1 : Differentiable ℝ L := differentiable_pi.2 fun m => by
      by_cases h : m ∈ I
      · simp only [L, h, dite_true]
        fun_prop
      · simp only [L, h, dite_false]
        fun_prop
    simpa using h1.dimH_range_le
  -- the map `f` replaces the coordinates outside of `I` by the values of the polynomials
  let f (x : ι → ℝ) (m : ι) : ℝ := if m ∈ I then x m else aeval x (P m)
  refine (dimH_le_of_hasStrictFDerivAt (f := f) (T := range L) (fun x hx => ?_)
    fun p hp => ?_).trans hL
  · refine ⟨fun i => x i, funext fun m => ?_⟩
    by_cases h : m ∈ I
    · simp [L, f, h]
    · simp [L, f, h, (hx.2 m h).1]
  · let A (m : ι) : (ι → ℝ) →L[ℝ] ℝ := if m ∈ I then ContinuousLinearMap.proj m else
      ∑ j, aeval p (pderiv j (P m)) • ContinuousLinearMap.proj j
    refine ⟨ContinuousLinearMap.pi A, ?_, hasStrictFDerivAt_pi.2 fun m => ?_⟩
    · -- the derivative is injective
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hv' (m : ι) : A m v = 0 := congrFun hv m
      have h1 (m : ι) (hm : m ∈ I) : v m = 0 := by simpa [A, hm] using hv' m
      funext m
      by_cases hm : m ∈ I
      · exact h1 m hm
      · have h2 : ∑ j, aeval p (pderiv j (P m)) * v j = 0 := by simpa [A, hm] using hv' m
        rw [Finset.sum_eq_single m] at h2
        · refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
          have h4 := (hp.2 m hm).2
          rw [h3, abs_zero, mul_zero] at h4
          exact absurd h4 (by norm_num)
        · intro j _ hjm
          by_cases hj : j ∈ I
          · rw [h1 j hj, mul_zero]
          · rw [pderiv_eq_zero_of_notMem_vars, map_zero, zero_mul]
            exact fun h3 => (mem_supported.1 (hP m hm) h3).elim hjm hj
        · simp
    · by_cases hm : m ∈ I
      · simp only [A, hm, ite_true]
        exact hasStrictFDerivAt_apply m p
      · simp only [A, hm, ite_false]
        exact hasStrictFDerivAt_aeval (P m) p

end SmallRank

open Filter SmallRank

/-- The points with a transcendence degree less than `M` are contained in countably many compact
sets of dimension less than `M`. -/
theorem exists_cover_of_rk_lt (ι : Type) [Fintype ι] {M : ℕ} (hM : 0 < M) :
    ∃ S : ℕ → Set (ι → ℝ), (∀ m, IsCompact (S m)) ∧ (∀ m, dimH (S m) < M) ∧
      ∀ p : ι → ℝ, (acl ℝ).rk ∅ (range p) < M → ∃ m, p ∈ S m := by
  -- the countable set of all possible data `((I, P), s)`
  let D := {d : Finset ι × (ι → MvPolynomial ι ℚ) // d.1.card < M ∧
    ∀ m ∉ d.1, d.2 m ∈ supported ℚ (insert m (d.1 : Set ι))} × ℕ
  have : Nonempty D := ⟨⟨⟨∅, 0⟩, by simpa using hM, fun m _ => zero_mem _⟩, 0⟩
  obtain ⟨e, he⟩ := exists_surjective_nat D
  refine ⟨fun n => simpleZeros (e n).1.1.1 (e n).1.1.2 (e n).2,
    fun n => isCompact_simpleZeros _ _ _, fun n => ?_, fun p hp => ?_⟩
  · exact (dimH_simpleZeros_le _ (e n).1.2.2).trans_lt (by exact_mod_cast (e n).1.2.1)
  · obtain ⟨I, hI, P, hP⟩ := exists_simple_relations p
    -- a common bound for the coordinates and for the inverses of the derivatives
    obtain ⟨s, hs1, hs2⟩ := ((eventually_all.2 fun i =>
      tendsto_natCast_atTop_atTop.eventually_ge_atTop |p i|).and (eventually_all.2 fun m =>
        tendsto_natCast_atTop_atTop.eventually_ge_atTop |aeval p (pderiv m (P m))|⁻¹)).exists
    obtain ⟨n, hn⟩ := he ⟨⟨⟨I, P⟩, hI.trans_lt hp, fun m hm => (hP m hm).1⟩, s⟩
    refine ⟨n, ?_⟩
    simp only [hn]
    refine ⟨hs1, fun m hm => ⟨(hP m hm).2.1, ?_⟩⟩
    have h := abs_pos.2 (hP m hm).2.2
    rw [← inv_mul_cancel₀ h.ne']
    exact mul_le_mul_of_nonneg_right (hs2 m) h.le

end GenericJets
