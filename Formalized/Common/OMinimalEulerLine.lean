module

public import Formalized.Vendor.TauCeti.ModelTheory.OMinimal.OneVariable
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The Euler integral on a line

Let `R` be a dense linear order without endpoints, with an o-minimal structure. A definable subset
`A` of `R` is a finite union of points and open intervals. Its Euler characteristic is the number of
the points minus the number of the intervals in a partition of `A` of this kind. It extends to an
integral for functions `φ : R → ℤ` that are linear combinations of the characteristic functions
of definable sets.

We use a formula for this integral that shows that it is well defined and linear
(`TauCeti.lineIntegral`): it is the sum of the differences `φ a - φ (a+)` over all points `a`, minus
the value of `φ` near `-∞`. Here `φ (a+)` is the value of `φ` near `a` on the right. For an interval
`(a, b)` only the left endpoint counts, and it gives `-1`.

* `TauCeti.IsTameLine`: the functions for which the formula makes sense: they are constant near
  every point on the right and near `-∞`, and `φ a = φ (a+)` for all but finitely many `a`.
* `TauCeti.lineIntegral_add`, `TauCeti.lineIntegral_smul`: the integral is linear.
* `TauCeti.OMinimalStructure.Definable.isTameLine_indicator`: the characteristic functions of
  definable sets are of this kind.
* `TauCeti.lineIntegral_indicator_singleton`: a point has the Euler characteristic `1`.
* `TauCeti.OMinimalStructure.Definable.lineIntegral_indicator_of_isOpen`: a nonempty open definable
  interval has the Euler characteristic `-1`.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 4, §2.
-/

@[expose] public section

-- All statements are about dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open Filter Set
open scoped Topology

namespace TauCeti

variable {R : Type*} [LinearOrder R] [TopologicalSpace R]

/-- The Euler integral of a function on a line: the sum of the differences between the value at a
point and the value near the point on the right, minus the value near `-∞`. -/
noncomputable def lineIntegral (φ : R → ℤ) : ℤ :=
  (∑ᶠ a, (φ a - limUnder (𝓝[>] a) φ)) - limUnder atBot φ

/-- The functions on a line for which `TauCeti.lineIntegral` makes sense. -/
structure IsTameLine (φ : R → ℤ) : Prop where
  /-- The function is constant near every point on the right. -/
  right : ∀ a, ∃ c, Tendsto φ (𝓝[>] a) (𝓝 c)
  /-- The function is constant near `-∞`. -/
  bot : ∃ c, Tendsto φ atBot (𝓝 c)
  /-- For all but finitely many points, the function has the same value at the point and near the
  point on the right. -/
  finite : {a | φ a ≠ limUnder (𝓝[>] a) φ}.Finite

/-- A function with integer values that converges to `c` is eventually equal to `c`. -/
theorem tendsto_int_iff {α : Type*} {l : Filter α} {φ : α → ℤ} {c : ℤ} :
    Tendsto φ l (𝓝 c) ↔ ∀ᶠ t in l, φ t = c := by
  rw [nhds_discrete, tendsto_pure]

variable [OrderTopology R] [DenselyOrdered R] [NoMinOrder R] [NoMaxOrder R] [Nonempty R]
  {φ ψ : R → ℤ}

namespace IsTameLine

theorem tendsto_right (h : IsTameLine φ) (a : R) :
    Tendsto φ (𝓝[>] a) (𝓝 (limUnder (𝓝[>] a) φ)) := by
  obtain ⟨c, hc⟩ := h.right a
  rwa [hc.limUnder_eq]

theorem tendsto_bot (h : IsTameLine φ) : Tendsto φ atBot (𝓝 (limUnder atBot φ)) := by
  obtain ⟨c, hc⟩ := h.bot
  rwa [hc.limUnder_eq]

theorem limUnder_right_add (h : IsTameLine φ) (h' : IsTameLine ψ) (a : R) :
    limUnder (𝓝[>] a) (φ + ψ) = limUnder (𝓝[>] a) φ + limUnder (𝓝[>] a) ψ :=
  ((h.tendsto_right a).add (h'.tendsto_right a)).limUnder_eq

theorem limUnder_right_smul (h : IsTameLine φ) (c : ℤ) (a : R) :
    limUnder (𝓝[>] a) (c • φ) = c * limUnder (𝓝[>] a) φ :=
  ((h.tendsto_right a).const_mul c).limUnder_eq

theorem add (h : IsTameLine φ) (h' : IsTameLine ψ) : IsTameLine (φ + ψ) where
  right a := ⟨_, (h.tendsto_right a).add (h'.tendsto_right a)⟩
  bot := ⟨_, h.tendsto_bot.add h'.tendsto_bot⟩
  finite := by
    refine (h.finite.union h'.finite).subset fun a ha => ?_
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
    exact ha (by rw [h.limUnder_right_add h', Pi.add_apply, ← hn.1, ← hn.2])

theorem smul (h : IsTameLine φ) (c : ℤ) : IsTameLine (c • φ) where
  right a := ⟨_, (h.tendsto_right a).const_mul c⟩
  bot := ⟨_, h.tendsto_bot.const_mul c⟩
  finite := by
    refine h.finite.subset fun a ha hn => ha ?_
    rw [h.limUnder_right_smul, Pi.smul_apply, smul_eq_mul, ← hn]

theorem zero : IsTameLine (0 : R → ℤ) where
  right _ := ⟨0, tendsto_const_nhds⟩
  bot := ⟨0, tendsto_const_nhds⟩
  finite := by
    have h (a : R) : limUnder (𝓝[>] a) (0 : R → ℤ) = 0 :=
      (tendsto_const_nhds : Tendsto (fun _ : R => (0 : ℤ)) (𝓝[>] a) (𝓝 0)).limUnder_eq
    simp [h]

/-- The support of the sum in the definition of the integral is finite. -/
theorem finite_support (h : IsTameLine φ) :
    (Function.support fun a => φ a - limUnder (𝓝[>] a) φ).Finite :=
  h.finite.subset fun a ha => by simpa [sub_eq_zero] using ha

end IsTameLine

theorem lineIntegral_add (h : IsTameLine φ) (h' : IsTameLine ψ) :
    lineIntegral (φ + ψ) = lineIntegral φ + lineIntegral ψ := by
  have h₁ : ∑ᶠ a, ((φ + ψ) a - limUnder (𝓝[>] a) (φ + ψ)) =
      (∑ᶠ a, (φ a - limUnder (𝓝[>] a) φ)) + ∑ᶠ a, (ψ a - limUnder (𝓝[>] a) ψ) := by
    rw [← finsum_add_distrib h.finite_support h'.finite_support]
    refine finsum_congr fun a => ?_
    rw [h.limUnder_right_add h', Pi.add_apply]
    ring
  have h₂ : limUnder atBot (φ + ψ) = limUnder atBot φ + limUnder atBot ψ :=
    (h.tendsto_bot.add h'.tendsto_bot).limUnder_eq
  rw [lineIntegral, h₁, h₂, lineIntegral, lineIntegral]
  ring

theorem lineIntegral_smul (h : IsTameLine φ) (c : ℤ) :
    lineIntegral (c • φ) = c * lineIntegral φ := by
  have h₁ : ∑ᶠ a, ((c • φ) a - limUnder (𝓝[>] a) (c • φ)) =
      c * ∑ᶠ a, (φ a - limUnder (𝓝[>] a) φ) := by
    rw [mul_finsum]
    refine finsum_congr fun a => ?_
    rw [h.limUnder_right_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have h₂ : limUnder atBot (c • φ) = c * limUnder atBot φ :=
    (h.tendsto_bot.const_mul c).limUnder_eq
  rw [lineIntegral, h₁, h₂, lineIntegral]
  ring

theorem lineIntegral_zero : lineIntegral (0 : R → ℤ) = 0 := by
  simpa using lineIntegral_smul (φ := (0 : R → ℤ)) IsTameLine.zero 0

/-! ### Characteristic functions -/

/-- Near a point outside of the frontier the characteristic function is constant. -/
theorem eventually_indicator_eq_of_notMem_frontier {A : Set R} {a : R} (ha : a ∉ frontier A) :
    ∀ᶠ t in 𝓝 a, A.indicator (1 : R → ℤ) t = A.indicator 1 a := by
  by_cases h : a ∈ A
  · have h₁ : A ∈ 𝓝 a := by
      rw [mem_frontier_iff_notMem_interior h, not_not] at ha
      exact mem_interior_iff_mem_nhds.1 ha
    filter_upwards [h₁] with t ht
    simp [ht, h]
  · have h₁ : Aᶜ ∈ 𝓝 a := by
      rw [← frontier_compl, mem_frontier_iff_notMem_interior (mem_compl h), not_not] at ha
      exact mem_interior_iff_mem_nhds.1 ha
    filter_upwards [h₁] with t ht
    simp [show t ∉ A from ht, h]

/-- A definable set contains all points near `-∞` or none of them. -/
theorem OMinimalStructure.Definable.eventually_atBot_or {S : OMinimalStructure R} {A : Set R}
    (hA : S.Definable 1 {x | x 0 ∈ A}) :
    (∀ᶠ t in atBot, t ∈ A) ∨ ∀ᶠ t in atBot, t ∉ A := by
  obtain ⟨F, hF⟩ := hA.exists_finset_forall_subset_or_disjoint
  obtain ⟨b, hb⟩ : ∃ b, ∀ t ∈ F, b ≤ t := F.finite_toSet.bddBelow
  refine (hF (Iio b) ordConnected_Iio (disjoint_left.2 fun t ht htF => ?_)).imp (fun h => ?_)
    fun h => ?_
  · exact (hb t htF).not_gt ht
  · filter_upwards [Iio_mem_atBot b] with t ht using h ht
  · filter_upwards [Iio_mem_atBot b] with t ht using disjoint_left.1 h ht

/-- The characteristic function of a definable set can be integrated. -/
theorem OMinimalStructure.Definable.isTameLine_indicator {S : OMinimalStructure R} {A : Set R}
    (hA : S.Definable 1 {x | x 0 ∈ A}) : IsTameLine (A.indicator 1) where
  right a := by
    obtain h | h := hA.eventually_nhdsGT_or a
    · exact ⟨1, tendsto_int_iff.2 (h.mono fun t ht => by simp [ht])⟩
    · exact ⟨0, tendsto_int_iff.2 (h.mono fun t ht => by simp [ht])⟩
  bot := by
    obtain h | h := hA.eventually_atBot_or
    · exact ⟨1, tendsto_int_iff.2 (h.mono fun t ht => by simp [ht])⟩
    · exact ⟨0, tendsto_int_iff.2 (h.mono fun t ht => by simp [ht])⟩
  finite := by
    refine hA.finite_frontier.subset fun a ha => ?_
    by_contra hn
    refine ha (Tendsto.limUnder_eq (tendsto_int_iff.2 ?_)).symm
    exact (eventually_indicator_eq_of_notMem_frontier hn).filter_mono nhdsWithin_le_nhds

/-- The Euler characteristic of a point is `1`. -/
theorem lineIntegral_indicator_singleton (c : R) :
    lineIntegral (({c} : Set R).indicator 1) = 1 := by
  have h₁ (a : R) : limUnder (𝓝[>] a) (({c} : Set R).indicator (1 : R → ℤ)) = 0 := by
    refine Tendsto.limUnder_eq (tendsto_int_iff.2 ?_)
    have h : ∀ᶠ t in 𝓝[>] a, t ≠ c := by
      by_cases hac : a = c
      · subst hac
        filter_upwards [self_mem_nhdsWithin] with t ht using ne_of_gt ht
      · exact (eventually_ne_nhds hac).filter_mono nhdsWithin_le_nhds
    filter_upwards [h] with t ht
    simp [ht]
  have h₂ : limUnder atBot (({c} : Set R).indicator (1 : R → ℤ)) = 0 := by
    refine Tendsto.limUnder_eq (tendsto_int_iff.2 ?_)
    filter_upwards [Iio_mem_atBot c] with t ht
    simp [ne_of_lt ht]
  rw [lineIntegral, h₂, sub_zero, finsum_eq_single _ c]
  · rw [h₁, indicator_of_mem (mem_singleton c), Pi.one_apply, sub_zero]
  · intro a ha
    rw [h₁, indicator_of_notMem (by simpa using ha), sub_zero]

/-- The Euler characteristic of a nonempty open definable interval is `-1`. The interval may be
unbounded. -/
theorem OMinimalStructure.Definable.lineIntegral_indicator_of_isOpen {S : OMinimalStructure R}
    {K : Set R} (hK : S.Definable 1 {x | x 0 ∈ K}) (hKo : IsOpen K) (hKc : K.OrdConnected)
    (hne : K.Nonempty) : lineIntegral (K.indicator 1) = -1 := by
  obtain ⟨k, hk⟩ := hne
  have hin (a : R) (ha : a ∈ K) : limUnder (𝓝[>] a) (K.indicator (1 : R → ℤ)) = 1 := by
    refine Tendsto.limUnder_eq (tendsto_int_iff.2 ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hKo.mem_nhds ha)] with t ht
    simp [ht]
  by_cases hb : BddBelow K
  · obtain ⟨g, hg⟩ := hK.exists_isGLB ⟨k, hk⟩ hb
    have hgK : g ∉ K := fun h => by
      have := nhdsLT_neBot_of_exists_lt (exists_lt g)
      obtain ⟨t, ht, ht'⟩ := (Filter.Eventually.and (f := 𝓝[<] g)
        (mem_nhdsWithin_of_mem_nhds (hKo.mem_nhds h)) self_mem_nhdsWithin).exists
      exact (hg.1 ht).not_gt ht'
    have hgk : g < k := lt_of_le_of_ne (hg.1 hk) fun h => hgK (h ▸ hk)
    have hsub (t : R) (h₁ : g < t) (h₂ : t ≤ k) : t ∈ K := by
      obtain ⟨u, hu, -, hut⟩ := hg.exists_between h₁
      exact hKc.out hu hk ⟨hut.le, h₂⟩
    have hbot : limUnder atBot (K.indicator (1 : R → ℤ)) = 0 := by
      refine Tendsto.limUnder_eq (tendsto_int_iff.2 ?_)
      filter_upwards [Iio_mem_atBot g] with t ht
      simp [show t ∉ K from fun h => (hg.1 h).not_gt ht]
    have hgr : limUnder (𝓝[>] g) (K.indicator (1 : R → ℤ)) = 1 := by
      refine Tendsto.limUnder_eq (tendsto_int_iff.2 ?_)
      filter_upwards [Ioo_mem_nhdsGT hgk] with t ht
      simp [hsub t ht.1 ht.2.le]
    have hout (a : R) (ha : a ∉ K) (hag : a ≠ g) :
        limUnder (𝓝[>] a) (K.indicator (1 : R → ℤ)) = 0 := by
      refine Tendsto.limUnder_eq (tendsto_int_iff.2 ?_)
      obtain h | h := hag.lt_or_gt
      · filter_upwards [Ioo_mem_nhdsGT h] with t ht
        simp [show t ∉ K from fun h => (hg.1 h).not_gt ht.2]
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have h₁ : k < a := lt_of_not_ge fun h' => ha (hsub a h h')
        simp [show t ∉ K from fun h' => ha (hKc.out hk h' ⟨h₁.le, le_of_lt ht⟩)]
    rw [lineIntegral, hbot, sub_zero, finsum_eq_single _ g]
    · simp [hgr, hgK]
    · intro a ha
      by_cases haK : a ∈ K
      · simp [hin a haK, haK]
      · simp [hout a haK ha, haK]
  · have hsub (t : R) (h : t ≤ k) : t ∈ K := by
      obtain ⟨u, hu, hut⟩ := not_bddBelow_iff.1 hb t
      exact hKc.out hu hk ⟨hut.le, h⟩
    have hbot : limUnder atBot (K.indicator (1 : R → ℤ)) = 1 := by
      refine Tendsto.limUnder_eq (tendsto_int_iff.2 ?_)
      filter_upwards [Iio_mem_atBot k] with t ht
      simp [hsub t (le_of_lt ht)]
    have hout (a : R) (ha : a ∉ K) : limUnder (𝓝[>] a) (K.indicator (1 : R → ℤ)) = 0 := by
      refine Tendsto.limUnder_eq (tendsto_int_iff.2 ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h₁ : k < a := lt_of_not_ge fun h' => ha (hsub a h')
      simp [show t ∉ K from fun h' => ha (hKc.out hk h' ⟨h₁.le, le_of_lt ht⟩)]
    rw [lineIntegral, hbot, finsum_eq_zero_of_forall_eq_zero, zero_sub]
    intro a
    by_cases haK : a ∈ K
    · simp [hin a haK, haK]
    · simp [hout a haK, haK]

end TauCeti
