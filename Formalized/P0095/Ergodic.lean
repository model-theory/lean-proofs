module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Connected.TotallyDisconnected

import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Separation.Regular
import TauCeti.Dynamics.Ergodic.Action.Decomposition
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.Probability.Kernel.ConditionalExpectation

/-!
# P0095: from finite patterns to an ergodic system

Let `𝒟` be a family of finite subsets of a countable field `K`. The preimages of the members of `𝒟`
under fractional linear maps give colourings of finite subsets of `K` with two colours
(`P0095.Cuts`). Suppose that for every nonempty finite set one of these colourings separates `e`
from `e + 1` for more than a twentieth of its elements `e`. Then there are an ergodic action of the
additive group of `K` on a probability space and a set `E` in this space, neither null nor with a
null complement, such that every pattern that occurs with positive probability along the translates
of `E` is one of these colourings (`P0095.exists_system`). This is a form of the correspondence
principle of H. Furstenberg.

The space is the compact space of all functions from `K` to `Bool`, and `K` acts by translations of
the argument (`P0095.shift`). The two steps of the proof are stated for actions by homeomorphisms on
compact spaces:

* `P0095.exists_invariant`: a limit of uniform distributions on finite pieces of orbits is an
  invariant probability measure. The pieces are given by finite sets that are almost invariant under
  finitely many translations; there are such sets because commutative groups are amenable.
* `P0095.exists_ergodic`: some ergodic component of an invariant probability measure gives positive
  measure to a given set of positive measure, and measure zero to all members of a given family of
  open null sets.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal Pointwise symmDiff

universe u

namespace P0095

variable {K Y : Type*}

section Clopen

variable [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Two finite measures on a compact totally disconnected space with a countable basis are equal if
they agree on the sets that are open and closed. -/
theorem ext_clopen {μ ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ C, IsClopen C → μ C = ν C) : μ = ν :=
  ext_of_generate_finite {C | IsClopen C}
    ((BorelSpace.measurable_eq (α := Y)).trans isTopologicalBasis_isClopen.borel_eq_generateFrom)
    (fun _ hs _ ht _ => hs.inter ht) (fun C hC => h C hC) (h _ isClopen_univ)

end Clopen

/-! ### Averages over finite sets of translates -/

section Empirical

/-- The numbers of elements with a given property in two finite sets differ by at most the number of
elements of the symmetric difference. -/
theorem abs_card_filter_sub_le [DecidableEq K] (A B : Finset K) (P : K → Prop) [DecidablePred P] :
    |(#{t ∈ A | P t} : ℝ) - #{t ∈ B | P t}| ≤ #(A ∆ B) := by
  have h : ∀ A B : Finset K, (#{t ∈ A | P t} : ℝ) ≤ #{t ∈ B | P t} + #(A ∆ B) := by
    intro A B
    have h₁ : {t ∈ A | P t} ⊆ {t ∈ B | P t} ∪ A ∆ B := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_symmDiff]
      by_cases hB : t ∈ B
      · exact Or.inl ⟨hB, ht.2⟩
      · exact Or.inr (Or.inl ⟨ht.1, hB⟩)
    exact_mod_cast (Finset.card_le_card h₁).trans (Finset.card_union_le _ _)
  rw [abs_le]
  have h₂ := h B A
  rw [symmDiff_comm] at h₂
  exact ⟨by linarith, by linarith [h A B]⟩

variable [AddCommGroup K] [AddAction K Y] [MeasurableSpace Y]

/-- The uniform probability measure on the translates `t +ᵥ y` for `t` in the finite set `Φ`. -/
noncomputable def empirical (Φ : Finset K) (y : Y) : Measure Y :=
  (#Φ : ℝ≥0∞)⁻¹ • ∑ t ∈ Φ, Measure.dirac (t +ᵥ y)

open Classical in
/-- The measure of a set is the proportion of the translates that lie in this set. -/
theorem empirical_real {Φ : Finset K} {y : Y} {C : Set Y} (hC : MeasurableSet C) :
    (empirical Φ y).real C = (#{t ∈ Φ | t +ᵥ y ∈ C} : ℝ) / #Φ := by
  have h : (∑ t ∈ Φ, Measure.dirac (t +ᵥ y)) C = (#{t ∈ Φ | t +ᵥ y ∈ C} : ℝ≥0∞) := by
    rw [_root_.sum_apply, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Measure.dirac_apply' _ hC, Set.indicator_apply]
    simp
  rw [measureReal_def, empirical, _root_.smul_apply, h, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  simp [div_eq_inv_mul]

/-- The uniform distribution on a nonempty finite set of translates is a probability measure. -/
theorem isProbabilityMeasure_empirical {Φ : Finset K} (hΦ : Φ.Nonempty) (y : Y) :
    IsProbabilityMeasure (empirical Φ y) := by
  refine ⟨?_⟩
  have h : (#Φ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hΦ.card_pos.ne'
  rw [empirical, _root_.smul_apply, _root_.sum_apply]
  simp [ENNReal.inv_mul_cancel h]

end Empirical

/-! ### Invariant measures as limits of averages -/

section Invariant

variable [AddCommGroup K] [AddAction K Y] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [TotallyDisconnectedSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [ContinuousConstVAdd K Y]

/-- Let `K` be a commutative group that acts by homeomorphisms on a compact totally disconnected
space `Y` with a countable basis. Let `𝒩` be a family of open and closed sets and let `Δ` be one
more such set. Suppose that for every nonempty finite subset `Φ` of `K` and every finite subfamily
of `𝒩` some point `y` has the following property: no translate of `y` by an element of `Φ` lies in a
member of the subfamily, and the proportion of the translates in `Δ` is at least `δ`. Then there is
an invariant probability measure for which the members of `𝒩` are null sets and the measure of `Δ`
is at least `δ`. -/
theorem exists_invariant {𝒩 : Set (Set Y)} (h𝒩 : ∀ C ∈ 𝒩, IsClopen C) {Δ : Set Y}
    (hΔ : IsClopen Δ) {δ : ℝ}
    (h : ∀ (Φ : Finset K) (𝒩₀ : Finset (Set Y)), Φ.Nonempty → (𝒩₀ : Set (Set Y)) ⊆ 𝒩 →
      ∃ y : Y, (∀ t ∈ Φ, ∀ C ∈ 𝒩₀, t +ᵥ y ∉ C) ∧
        ∃ T ⊆ Φ, (∀ t ∈ T, t +ᵥ y ∈ Δ) ∧ δ * #Φ ≤ #T) :
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ VAddInvariantMeasure K Y ν ∧
      (∀ C ∈ 𝒩, ν C = 0) ∧ δ ≤ ν.real Δ := by
  classical
  let I := Finset K × Finset 𝒩 × ℕ
  -- almost invariant finite sets
  have hF : ∀ i : I, ∃ Φ : Finset K, Φ.Nonempty ∧
      ∀ t ∈ i.1, (#((t +ᵥ Φ) ∆ Φ) : ℝ) < 1 / ((i.2.2 : ℝ) + 1) * #Φ := fun i =>
    TauCeti.hasAddFoelnerSets_iff.1 (TauCeti.HasAddFoelnerSets.of_addCommGroup K) i.1 _
      (by positivity)
  choose Φ hΦ hΦ' using hF
  -- the points and their empirical measures
  have hy := fun i : I => h (Φ i) (i.2.1.map (Function.Embedding.subtype _)) (hΦ i) (by
    intro C hC
    obtain ⟨C, -, rfl⟩ := Finset.mem_map.1 hC
    exact C.2)
  choose y hy₁ T hT hTΔ hTc using hy
  let σ : I → ProbabilityMeasure Y := fun i =>
    ⟨empirical (Φ i) (y i), isProbabilityMeasure_empirical (hΦ i) (y i)⟩
  let U : Ultrafilter I := Ultrafilter.of atTop
  have hU : (U : Filter I) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ν, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map σ) (by simp)
  have hlim : ∀ C, IsClopen C →
      Tendsto (fun i => (empirical (Φ i) (y i)).real C) U (𝓝 ((ν : Measure Y).real C)) := by
    intro C hC
    have h₁ := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
      (μ := ν) (μs := σ) (L := (U : Filter I)) hν hC
    exact (NNReal.continuous_coe.tendsto _).comp h₁
  refine ⟨ν, inferInstance, ?_, ?_, ?_⟩
  · have hinv : ∀ (t : K) (C : Set Y), IsClopen C →
        (ν : Measure Y).real ((t +ᵥ ·) ⁻¹' C) = (ν : Measure Y).real C := by
      intro t C hC
      have hC' : IsClopen ((t +ᵥ ·) ⁻¹' C : Set Y) := hC.preimage (continuous_const_vadd t)
      have hle : ∀ n : ℕ, |(ν : Measure Y).real ((t +ᵥ ·) ⁻¹' C) - (ν : Measure Y).real C| ≤
          1 / ((n : ℝ) + 1) := by
        intro n
        refine le_of_tendsto ((hlim _ hC').sub (hlim C hC)).abs (hU ?_)
        filter_upwards [eventually_ge_atTop (({t}, ∅, n) : I)] with i hi
        have hpos : (0 : ℝ) < #(Φ i) := by exact_mod_cast (hΦ i).card_pos
        rw [empirical_real hC'.2.measurableSet, empirical_real hC.2.measurableSet, ← sub_div,
          abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        have h₁ : #{s ∈ Φ i | s +ᵥ y i ∈ (t +ᵥ ·) ⁻¹' C} = #{s ∈ t +ᵥ Φ i | s +ᵥ y i ∈ C} := by
          rw [← Finset.image_vadd, Finset.filter_image,
            Finset.card_image_of_injective _ fun _ _ h => by simpa using h]
          simp [vadd_vadd]
        rw [h₁]
        refine (abs_card_filter_sub_le _ _ _).trans
          ((hΦ' i t (hi.1 (Finset.mem_singleton_self t))).le.trans ?_)
        have hn : (n : ℝ) ≤ i.2.2 := by exact_mod_cast hi.2.2
        gcongr
      have h₂ := ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hle
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h₂)
    refine ⟨fun t s hs => ?_⟩
    have h₂ : (ν : Measure Y).map (t +ᵥ ·) = ν := by
      have := Measure.isFiniteMeasure_map (ν : Measure Y) (t +ᵥ ·)
      refine ext_clopen fun C hC => ?_
      rw [Measure.map_apply (measurable_const_vadd t) hC.2.measurableSet]
      exact (measureReal_eq_measureReal_iff).1 (hinv t C hC)
    rw [← Measure.map_apply (measurable_const_vadd t) hs, h₂]
  · intro C hC
    have h₁ : ∀ᶠ i in (U : Filter I), (empirical (Φ i) (y i)).real C = 0 := by
      refine hU ?_
      filter_upwards [eventually_ge_atTop ((∅, {⟨C, hC⟩}, 0) : I)] with i hi
      rw [empirical_real (h𝒩 C hC).2.measurableSet, Finset.filter_eq_empty_iff.2]
      · simp
      · intro t ht
        refine hy₁ i t ht C ?_
        exact Finset.mem_map.2 ⟨⟨C, hC⟩, hi.2.1 (Finset.mem_singleton_self _), rfl⟩
    have h₂ := tendsto_nhds_unique (hlim C (h𝒩 C hC))
      (tendsto_const_nhds.congr' (h₁.mono fun i hi => hi.symm))
    exact (measureReal_eq_zero_iff).1 h₂
  · refine ge_of_tendsto' (hlim Δ hΔ) fun i => ?_
    rw [empirical_real hΔ.2.measurableSet, le_div_iff₀ (by exact_mod_cast (hΦ i).card_pos)]
    refine (hTc i).trans ?_
    exact_mod_cast Finset.card_le_card fun t ht => Finset.mem_filter.2 ⟨hT i ht, hTΔ i t ht⟩

end Invariant

/-! ### Ergodic components -/

section Ergodic

variable [AddCommGroup K] [AddAction K Y] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [ContinuousConstVAdd K Y]

/-- Let a countable commutative group `K` act by homeomorphisms on a compact Hausdorff space `Y`
with a countable basis, and let `ν` be an invariant probability measure. Let `𝒩` be a family of open
null sets and `Δ` a measurable set of positive measure. Then there is an ergodic invariant
probability measure with the same properties, namely one of the ergodic components of `ν`. -/
theorem exists_ergodic [Countable K] {𝒩 : Set (Set Y)} (h𝒩 : ∀ C ∈ 𝒩, IsOpen C) {Δ : Set Y}
    (hΔ : MeasurableSet Δ) (ν : Measure Y) [IsProbabilityMeasure ν] [VAddInvariantMeasure K Y ν]
    (hν : ∀ C ∈ 𝒩, ν C = 0) (h₀ : ν Δ ≠ 0) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ ErgodicVAdd K Y μ ∧ (∀ C ∈ 𝒩, μ C = 0) ∧
      μ Δ ≠ 0 := by
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  have : PolishSpace Y := inferInstance
  have : StandardBorelSpace Y := inferInstance
  -- the union of the null sets
  have hN : ∀ᵐ y ∂ν, y ∉ ⋃₀ 𝒩 := by
    obtain ⟨T, hT, hT', hU⟩ := TopologicalSpace.isOpen_sUnion_countable 𝒩 h𝒩
    rw [← measure_eq_zero_iff_ae_notMem, ← hU, measure_sUnion_null_iff hT]
    exact fun C hC => hν C (hT' hC)
  -- the ergodic components
  have : Countable (Multiplicative K) := ‹Countable K›
  have : MeasurableConstSMul (Multiplicative K) Y := ⟨fun g => measurable_const_vadd g.toAdd⟩
  have : SMulInvariantMeasure (Multiplicative K) Y ν :=
    ⟨fun g _ hs => VAddInvariantMeasure.measure_preimage_vadd g.toAdd hs⟩
  have hle := TauCeti.aeSMulInvariants_le (M := Multiplicative K) (μ := ν)
  have h₁ := TauCeti.ae_ergodicSMul_actionComponentKernel (G := Multiplicative K) (μ := ν)
  have h₂ := TauCeti.Probability.ae_ae_condExpKernel hle hN
  have h₃ : ∃ᶠ y in ae ν, TauCeti.actionComponentKernel (Multiplicative K) ν y Δ ≠ 0 := by
    intro h
    refine h₀ ?_
    rw [TauCeti.measure_eq_lintegral_actionComponentKernel (M := Multiplicative K) hΔ,
      lintegral_congr_ae (h.mono fun y hy => not_not.1 hy)]
    exact lintegral_zero
  obtain ⟨y, hy₃, hy₁, hy₂⟩ := (h₃.and_eventually (h₁.and h₂)).exists
  have : VAddInvariantMeasure K Y (TauCeti.actionComponentKernel (Multiplicative K) ν y) :=
    ⟨fun c _ hs => hy₁.measure_preimage_smul (.ofAdd c) hs⟩
  refine ⟨TauCeti.actionComponentKernel (Multiplicative K) ν y, inferInstance,
    ⟨fun hs h => hy₁.aeconst_of_forall_preimage_smul_ae_eq hs fun g => h g.toAdd⟩,
    fun C hC => ?_, hy₃⟩
  exact measure_eq_zero_iff_ae_notMem.2 (hy₂.mono fun z hz h => hz (mem_sUnion_of_mem h hC))

end Ergodic

/-! ### The system -/

/-- The pattern `ε` on the finite set `W` is cut out by a member of `𝒟` and a fractional linear map
without pole in `W`: a point of `W` has the colour `true` if and only if its image under the map
lies in the member of `𝒟`. -/
def Cuts {K : Type u} [Field K] (𝒟 : Set (Finset K)) (W : Finset K) (ε : K → Bool) : Prop :=
  ∃ D ∈ 𝒟, ∃ a b c d : K, a * d - b * c ≠ 0 ∧ (∀ x ∈ W, c * x + d ≠ 0) ∧
    ∀ x ∈ W, (ε x = true ↔ (a * x + b) / (c * x + d) ∈ D)

/-- The action of a commutative group on its colourings with two colours: the translate of the
colouring `χ` by `t` is the colouring `x ↦ χ (x + t)`. -/
abbrev shift (K : Type u) [AddCommGroup K] : AddAction K (K → Bool) where
  vadd t χ := fun x => χ (x + t)
  zero_vadd χ := funext fun x => congrArg χ (add_zero x)
  add_vadd s t χ := funext fun x => congrArg χ (add_assoc x s t).symm

/-- Let `𝒟` be a family of finite subsets of a countable field `K`. Suppose that for all finite sets
`Z` and `s`, with `s` nonempty, there are a member of `𝒟` and a fractional linear map, without pole
in `Z` and at the points `e` and `e + 1` for `e` in `s`, such that the preimage of the member under
the map contains exactly one of the points `e` and `e + 1` for more than a twentieth of the elements
`e` of `s`. Then there are an ergodic action of the additive group of `K` on a probability space and
a measurable set `E`, neither null nor with a null complement, such that every pattern that occurs
with positive probability along the translates of `E` is cut out by `𝒟` in the sense of
`P0095.Cuts`. -/
theorem exists_system {K : Type u} [Field K] [Countable K] [DecidableEq K]
    (𝒟 : Set (Finset K))
    (hsep : ∀ Z s : Finset K, s.Nonempty → ∃ D ∈ 𝒟, ∃ a b c d : K, a * d - b * c ≠ 0 ∧
      (∀ z ∈ Z, c * z + d ≠ 0) ∧ (∀ e ∈ s, c * e + d ≠ 0 ∧ c * (e + 1) + d ≠ 0) ∧
      (#s : ℝ) / 20 < (#{e ∈ s | ¬ ((a * e + b) / (c * e + d) ∈ D ↔
        (a * (e + 1) + b) / (c * (e + 1) + d) ∈ D)} : ℝ)) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (_ : AddAction K X) (_ : MeasurableConstVAdd K X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : ErgodicVAdd K X μ) (E : Set X),
      MeasurableSet E ∧ μ E ≠ 0 ∧ μ Eᶜ ≠ 0 ∧ ∀ (W : Finset K) (ε : K → Bool),
        μ {x | ∀ w ∈ W, (w +ᵥ x ∈ E ↔ ε w = true)} ≠ 0 → Cuts 𝒟 W ε := by
  let := shift K
  have hvadd : ∀ (t : K) (χ : K → Bool) (x : K), (t +ᵥ χ) x = χ (x + t) := fun _ _ _ => rfl
  have : ContinuousConstVAdd K (K → Bool) :=
    ⟨fun t => continuous_pi fun x => continuous_apply (x + t)⟩
  -- the colourings with a given pattern on a finite set
  let cyl : Finset K → (K → Bool) → Set (K → Bool) := fun W ε => {χ | ∀ w ∈ W, χ w = ε w}
  have hcyl : ∀ W ε, IsClopen (cyl W ε) := fun W ε => by
    have h : cyl W ε = ⋂ w ∈ W, (fun χ : K → Bool => χ w) ⁻¹' {ε w} := by
      ext χ
      simp [cyl]
    rw [h]
    exact isClopen_biInter_finset fun w _ => (isClopen_discrete _).preimage (continuous_apply w)
  let 𝒩 : Set (Set (K → Bool)) := {C | ∃ W ε, ¬ Cuts 𝒟 W ε ∧ C = cyl W ε}
  have h𝒩 : ∀ C ∈ 𝒩, IsClopen C := by
    rintro _ ⟨W, ε, -, rfl⟩
    exact hcyl W ε
  let Δ : Set (K → Bool) := {χ | χ 0 ≠ χ 1}
  have hΔ : IsClopen Δ := by
    have h : Continuous fun χ : K → Bool => (χ 0, χ 1) :=
      (continuous_apply 0).prodMk (continuous_apply 1)
    exact (isClopen_discrete {p : Bool × Bool | p.1 ≠ p.2}).preimage h
  obtain ⟨ν, _, _, hν, hνΔ⟩ := exists_invariant (K := K) h𝒩 hΔ (δ := 1 / 20) fun Φ 𝒩₀ hΦ h𝒩₀ => by
    have h₁ : ∀ C ∈ 𝒩₀, ∃ W ε, ¬ Cuts 𝒟 W ε ∧ C = cyl W ε := fun C hC => h𝒩₀ hC
    choose! W ε hW hC using h₁
    obtain ⟨D, hD, a, b, c, d, hdet, hZ, -, hcard⟩ :=
      hsep (𝒩₀.biUnion fun C => Finset.image₂ (· + ·) (W C) Φ) Φ hΦ
    refine ⟨fun x => decide ((a * x + b) / (c * x + d) ∈ D), fun t ht C hC₀ hmem => ?_,
      _, Finset.filter_subset _ _, fun t ht => ?_, hcard.le.trans' (by linarith)⟩
    · rw [hC C hC₀] at hmem
      refine hW C hC₀ ⟨D, hD, a, a * t + b, c, c * t + d, ?_, fun w hw => ?_, fun w hw => ?_⟩
      · rwa [show a * (c * t + d) - (a * t + b) * c = a * d - b * c by ring]
      · rw [show c * w + (c * t + d) = c * (w + t) + d by ring]
        exact hZ _ (Finset.mem_biUnion.2 ⟨C, hC₀, Finset.mem_image₂_of_mem hw ht⟩)
      · rw [← hmem w hw, hvadd, decide_eq_true_iff,
          show c * w + (c * t + d) = c * (w + t) + d by ring,
          show a * w + (a * t + b) = a * (w + t) + b by ring]
    · have h₂ := (Finset.mem_filter.1 ht).2
      intro h₃
      rw [hvadd, hvadd, zero_add, add_comm 1 t, decide_eq_decide] at h₃
      exact h₂ h₃
  have h₀ : ν Δ ≠ 0 := fun h => by
    rw [measureReal_def, h] at hνΔ
    norm_num at hνΔ
  obtain ⟨μ, hμ, hμ', hμN, hμΔ⟩ :=
    exists_ergodic (K := K) (fun C hC => (h𝒩 C hC).2) hΔ.2.measurableSet ν hν h₀
  have hE : MeasurableSet {χ : K → Bool | χ 0 = true} :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  -- a null set and its translate cannot cover `Δ`
  have hne : ∀ E : Set (K → Bool), MeasurableSet E → (∀ χ ∈ Δ, χ ∈ E ∨ (1 : K) +ᵥ χ ∈ E) →
      μ E ≠ 0 := fun E hE hΔE h =>
    hμΔ (measure_mono_null (t := E ∪ (fun χ => (1 : K) +ᵥ χ) ⁻¹' E) hΔE (measure_union_null h
      ((measure_preimage_vadd (μ := μ) (1 : K) E).trans h)))
  have hone : ∀ χ : K → Bool, ((1 : K) +ᵥ χ) 0 = χ 1 := fun χ => congrArg χ (zero_add 1)
  refine ⟨K → Bool, inferInstance, shift K, inferInstance, μ, hμ, hμ', {χ | χ 0 = true}, hE,
    hne _ hE fun χ hχ => ?_, hne _ hE.compl fun χ hχ => ?_, fun W ε h => ?_⟩
  · have h₁ : χ 0 ≠ χ 1 := hχ
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hone]
    revert h₁
    cases χ 0 <;> cases χ 1 <;> simp
  · have h₁ : χ 0 ≠ χ 1 := hχ
    rw [Set.mem_compl_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hone]
    revert h₁
    cases χ 0 <;> cases χ 1 <;> simp
  · by_contra hcut
    refine h ?_
    rw [← hμN _ ⟨W, ε, hcut, rfl⟩]
    congr 1
    ext χ
    refine forall₂_congr fun w _ => ?_
    rw [Set.mem_ofPred_eq, hvadd, zero_add]
    exact Bool.eq_iff_iff.symm

end P0095
