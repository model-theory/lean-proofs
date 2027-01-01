module

public import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticTame
public import PaperLib.Analysis.AnalyticOMinimality.SmoothCell
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Lebesgue measure and limits in o-minimal structures on the real field

Let `D` be an o-minimal structure on the real field, in the sense of `Real.OMinimalStructure`. This
file collects facts that allow us to say "for almost every point" where one usually says "for a
generic point".

## Main results

* `IsDefinable.volume_eq_zero`: a definable set with empty interior is a null set; so a definable
  set that is not a null set contains an open box (`IsDefinable.exists_openBox_subset`).
* `ae_differentiableAt`: a definable function is differentiable almost everywhere.
* `IsDefinable.eventually_mem_or_eventually_notMem`: for small `t > 0` the points `(x, t)` are all
  in a given definable set, or all outside of it.
* `IsDefinable.ae_eventually_snoc`: if a definable set contains almost every point of `ℝ ^ (n + 1)`,
  then for almost every `x` it contains the points `(x, t)` for all small `t > 0`.
* `quasiMeasurePreserving_comp`: preimages of null sets under a choice of coordinates are null sets.
* `isDefinableFun_of_tendsto`: pointwise limits of definable functions are definable.
* `eq_mul_of_additive`, `addSubgroup_eq_bot_or_eq_top`: definable additive functions `ℝ → ℝ` are
  linear, and the only definable subgroups of `(ℝ, +)` are `{0}` and `ℝ`.
-/

@[expose] public section

namespace Real.OMinimalStructure

open Set Filter Topology MeasureTheory

variable {D : OMinimalStructure} {n : ℕ}

/-! ### One variable -/

/-- The map `t ↦ (x, t)` is continuous. -/
theorem continuous_snoc_right (x : Fin n → ℝ) :
    Continuous fun t : ℝ ↦ (Fin.snoc x t : Fin (n + 1) → ℝ) :=
  Continuous.finSnoc continuous_const continuous_id

theorem continuous_snoc_left (t : ℝ) :
    Continuous fun x : Fin n → ℝ ↦ (Fin.snoc x t : Fin (n + 1) → ℝ) :=
  Continuous.finSnoc continuous_id continuous_const

/-- The fibres of a definable subset of `ℝ ^ (n + 1)` over `ℝ ^ n` are finite unions of points and
open intervals. -/
theorem IsDefinable.fiber_snoc {S : Set (Fin (n + 1) → ℝ)} (hS : D.IsDefinable S)
    (x : Fin n → ℝ) :
    ({t : ℝ | (Fin.snoc x t : Fin (n + 1) → ℝ) ∈ S}).IsFiniteUnionOfPointsAndIntervals := by
  have hE : D.IsDefinable {z : Fin (1 + n) → ℝ |
      z ∘ (Fin.lastCases (Fin.castAdd n 0) (Fin.natAdd 1) : Fin (n + 1) → Fin (1 + n)) ∈ S} :=
    hS.preimage_coord _
  have hC : ∀ s : Finset (Fin n), D.IsDefinable
      {z : Fin (1 + n) → ℝ | ∀ i ∈ s, z (Fin.natAdd 1 i) = x i} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact (IsDefinable.univ D _).of_eq
        (Set.ext fun z ↦ ⟨fun _ i hi ↦ absurd hi (Finset.notMem_empty i), fun _ ↦ trivial⟩)
    | insert i s hi ih =>
      refine (((IsDefinable.coord_le_const D (Fin.natAdd 1 i) (x i)).inter
        (IsDefinable.const_le_coord D (x i) (Fin.natAdd 1 i))).inter ih).of_eq ?_
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp,
        ← le_antisymm_iff]
  have h1 := ((hE.inter (hC Finset.univ)).exists_append).isFiniteUnionOfPointsAndIntervals_fin_one
  convert h1 using 1
  ext t
  have key : ∀ y : Fin n → ℝ, (Fin.append ![t] y ∘
      (Fin.lastCases (Fin.castAdd n 0) (Fin.natAdd 1) : Fin (n + 1) → Fin (1 + n))) =
        Fin.snoc y t := by
    intro y
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  simp only [mem_ofPred_eq, mem_inter_iff, Finset.mem_univ, true_implies, key, Fin.append_right]
  constructor
  · exact fun h ↦ ⟨x, h, fun _ ↦ rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rwa [← funext hyx]

/-- The set of points with infinite fibre is definable. -/
theorem IsDefinable.infinite_fiber_snoc {S : Set (Fin (n + 1) → ℝ)} (hS : D.IsDefinable S) :
    D.IsDefinable {x : Fin n → ℝ | {t : ℝ | (Fin.snoc x t : Fin (n + 1) → ℝ) ∈ S}.Infinite} := by
  -- coordinates: `x`, `a`, `b`, `t`
  let σ : Fin (n + 1) → Fin (n + 1 + 1 + 1) :=
    Fin.lastCases (Fin.last _) fun i ↦ i.castSucc.castSucc.castSucc
  have h1 : D.IsDefinable {z : Fin (n + 1 + 1 + 1) → ℝ |
      z (Fin.last n).castSucc.castSucc < z (Fin.last _) ∧
        z (Fin.last _) < z (Fin.last (n + 1)).castSucc → z ∘ σ ∈ S} := by
    refine ((((IsDefinable.lt_coord D (Fin.last n).castSucc.castSucc (Fin.last _)).inter
      (IsDefinable.lt_coord D (Fin.last _) (Fin.last (n + 1)).castSucc)).compl).union
        (hS.preimage_coord σ)).of_eq ?_
    ext z; simp [imp_iff_not_or]
  refine ((IsDefinable.lt_coord D (Fin.last n).castSucc
    (Fin.last (n + 1))).inter h1.forall_snoc).exists_snoc.exists_snoc.of_eq ?_
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, (hS.fiber_snoc x).infinite_iff_exists_Ioo_subset]
  refine exists_congr fun a ↦ exists_congr fun b ↦ ?_
  have hσ : ∀ t : ℝ, (Fin.snoc (Fin.snoc (Fin.snoc x a : Fin (n + 1) → ℝ) b :
      Fin (n + 1 + 1) → ℝ) t : Fin (n + 1 + 1 + 1) → ℝ) ∘ σ = Fin.snoc x t := by
    intro t
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [σ]
    · simp [σ]
  simp only [mem_inter_iff, mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last, hσ]
  exact Iff.rfl

theorem eventually_mem_or_eventually_notMem_of_isFiniteUnion {A : Set ℝ}
    (hA : A.IsFiniteUnionOfPointsAndIntervals) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ A) ∨ ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∉ A := by
  have key : ∀ c : ℝ, (∀ᶠ t in 𝓝[>] (0 : ℝ), c < t) ∨ ∀ᶠ t in 𝓝[>] (0 : ℝ), t < c := by
    intro c
    rcases le_or_gt c 0 with h | h
    · left
      filter_upwards [self_mem_nhdsWithin] with t ht using h.trans_lt ht
    · right
      filter_upwards [Ioo_mem_nhdsGT h] with t ht using ht.2
  obtain ⟨P, I, hP, hI, hIo, rfl⟩ := hA
  by_cases hmem : ∃ J ∈ I, ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ J
  · obtain ⟨J, hJ, h⟩ := hmem
    left
    filter_upwards [h] with t ht using .inr ⟨J, hJ, ht⟩
  · right
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∉ P := by
      have h2 : (P \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
        (hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin] with t ht ht0 htP
      exact ht ⟨htP, (ne_of_gt ht0 : t ≠ 0)⟩
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ J ∈ I, t ∉ J := by
      refine (hI.eventually_all).2 fun J hJ ↦ ?_
      have hJn := fun h ↦ hmem ⟨J, hJ, h⟩
      rcases hIo J hJ with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      · simp
      · exact absurd (Eventually.of_forall fun t ↦ mem_univ t) hJn
      · rcases key b with h | h
        · filter_upwards [h] with t ht using not_lt.2 ht.le
        · exact absurd h hJn
      · rcases key a with h | h
        · exact absurd h hJn
        · filter_upwards [h] with t ht using not_lt.2 ht.le
      · rcases key a with h | h
        · rcases key b with h' | h'
          · filter_upwards [h'] with t ht using fun h2 ↦ absurd h2.2 (not_lt.2 ht.le)
          · exact absurd (h.and h') hJn
        · filter_upwards [h] with t ht using fun h2 ↦ absurd h2.1 (not_lt.2 ht.le)
    filter_upwards [h1, h3] with t ht1 ht3
    rintro (h | ⟨J, hJ, h⟩)
    exacts [ht1 h, ht3 J hJ h]

/-- **Dichotomy at `0`.** For small `t > 0` the points `(x, t)` are all in the definable set `S`, or
they are all outside of `S`. -/
theorem IsDefinable.eventually_mem_or_eventually_notMem {S : Set (Fin (n + 1) → ℝ)}
    (hS : D.IsDefinable S) (x : Fin n → ℝ) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), (Fin.snoc x t : Fin (n + 1) → ℝ) ∈ S) ∨
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (Fin.snoc x t : Fin (n + 1) → ℝ) ∉ S :=
  eventually_mem_or_eventually_notMem_of_isFiniteUnion (hS.fiber_snoc x)

/-- The condition "`(x, t) ∈ S` for all small `t > 0`" is definable. -/
theorem IsDefinable.eventually_snoc {S : Set (Fin (n + 1) → ℝ)} (hS : D.IsDefinable S) :
    D.IsDefinable {x : Fin n → ℝ | ∀ᶠ t in 𝓝[>] (0 : ℝ), (Fin.snoc x t : Fin (n + 1) → ℝ) ∈ S} := by
  -- coordinates: `x`, `ε`, `t`
  let σ : Fin (n + 1) → Fin (n + 1 + 1) := Fin.lastCases (Fin.last _) fun i ↦ i.castSucc.castSucc
  have h1 : D.IsDefinable {z : Fin (n + 1 + 1) → ℝ |
      0 < z (Fin.last _) ∧ z (Fin.last _) < z (Fin.last n).castSucc → z ∘ σ ∈ S} := by
    refine ((((IsDefinable.const_lt_coord D 0 (Fin.last _)).inter
      (IsDefinable.lt_coord D (Fin.last _) (Fin.last n).castSucc)).compl).union
        (hS.preimage_coord σ)).of_eq ?_
    ext z; simp [imp_iff_not_or]
  refine ((IsDefinable.const_lt_coord D 0 (Fin.last n)).inter h1.forall_snoc).exists_snoc.of_eq ?_
  ext x
  have hσ : ∀ ε t : ℝ, (Fin.snoc (Fin.snoc x ε : Fin (n + 1) → ℝ) t : Fin (n + 1 + 1) → ℝ) ∘ σ =
      Fin.snoc x t := by
    intro ε t
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [σ]
    · simp [σ]
  simp only [mem_inter_iff, mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last, hσ]
  exact (mem_nhdsGT_iff_exists_Ioo_subset (a := (0 : ℝ))
    (s := {t | (Fin.snoc x t : Fin (n + 1) → ℝ) ∈ S})).symm

/-! ### Null sets -/

/-- Almost everywhere in `ℝ ^ (n + 1)` implies almost everywhere on almost every vertical line. -/
theorem ae_ae_snoc {P : (Fin (n + 1) → ℝ) → Prop} (h : ∀ᵐ z, P z) :
    ∀ᵐ x : Fin n → ℝ, ∀ᵐ t : ℝ, P (Fin.snoc x t) := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
  have h2 : ∀ᵐ p : ℝ × (Fin n → ℝ),
      P ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm p) :=
    h1.quasiMeasurePreserving.ae h
  have h3 : ∀ᵐ p : (Fin n → ℝ) × ℝ, P (Fin.snoc p.1 p.2) := by
    have h4 := (Measure.measurePreserving_swap (μ := (volume : Measure (Fin n → ℝ)))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h2
    filter_upwards [h4] with p hp
    simpa [MeasurableEquiv.piFinSuccAbove, Fin.insertNth_last'] using hp
  exact Measure.ae_ae_of_ae_prod h3

/-- A measurable subset of `ℝ ^ (n + 1)` is a null set if almost all its fibres are null sets. -/
theorem volume_eq_zero_of_fiber {S : Set (Fin (n + 1) → ℝ)} (hS : MeasurableSet S)
    (h : ∀ᵐ x : Fin n → ℝ, volume {t : ℝ | (Fin.snoc x t : Fin (n + 1) → ℝ) ∈ S} = 0) :
    volume S = 0 := by
  have hm : Measurable fun p : (Fin n → ℝ) × ℝ ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ) :=
    (Continuous.finSnoc continuous_fst continuous_snd).measurable
  have h1 : (volume : Measure ((Fin n → ℝ) × ℝ))
      ((fun p : (Fin n → ℝ) × ℝ ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ)) ⁻¹' S) = 0 :=
    (Measure.measure_prod_null (hm hS)).2 h
  have h2 : MeasurePreserving (fun z : Fin (n + 1) → ℝ ↦ (Fin.init z, z (Fin.last n)))
      volume volume := by
    have h3 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin n → ℝ)))).comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n))
    convert h3 using 1
    ext z i
    · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.init]
    · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have h4 := h2.quasiMeasurePreserving.preimage_null h1
  convert h4 using 2
  ext z
  simp

/-- Closed definable sets with empty interior are null sets. -/
theorem IsDefinable.volume_eq_zero_of_isClosed {S : Set (Fin n → ℝ)} (hS : D.IsDefinable S)
    (hc : IsClosed S) (hi : _root_.interior S = ∅) : volume S = 0 := by
  induction n with
  | zero =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Subsingleton.eq_univ_of_nonempty hne, interior_univ] at hi
      exact absurd hi (univ_nonempty.ne_empty)
  | succ n ih =>
    -- the points `x` such that `(x, t) ∈ S` for all `t` in `[p, q]`
    let C : ℚ × ℚ → Set (Fin n → ℝ) := fun r ↦
      {x | ∀ t ∈ Icc (r.1 : ℝ) r.2, (Fin.snoc x t : Fin (n + 1) → ℝ) ∈ S}
    have hC0 : ∀ r : ℚ × ℚ, r.1 < r.2 → volume (C r) = 0 := by
      intro r hr
      refine ih ?_ ?_ ?_
      · have h1 : D.IsDefinable {z : Fin (n + 1) → ℝ |
            (r.1 : ℝ) ≤ z (Fin.last n) ∧ z (Fin.last n) ≤ r.2 → z ∈ S} := by
          refine ((((IsDefinable.const_le_coord D (r.1 : ℝ) (Fin.last n)).inter
            (IsDefinable.coord_le_const D (Fin.last n) (r.2 : ℝ))).compl).union hS).of_eq ?_
          ext z; simp [imp_iff_not_or]
        refine h1.forall_snoc.of_eq ?_
        ext x; simp [C]
      · have : C r = ⋂ t ∈ Icc (r.1 : ℝ) r.2, {x | (Fin.snoc x t : Fin (n + 1) → ℝ) ∈ S} := by
          ext x; simp [C]
        rw [this]
        exact isClosed_biInter fun t _ ↦ hc.preimage (continuous_snoc_left t)
      · rw [← not_nonempty_iff_eq_empty]
        rintro ⟨x, hx⟩
        have hr' : (r.1 : ℝ) < r.2 := by exact_mod_cast hr
        have h1 : IsOpen {z : Fin (n + 1) → ℝ |
            Fin.init z ∈ _root_.interior (C r) ∧ z (Fin.last n) ∈ Ioo (r.1 : ℝ) r.2} :=
          (isOpen_interior.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
        have h2 : {z : Fin (n + 1) → ℝ |
            Fin.init z ∈ _root_.interior (C r) ∧ z (Fin.last n) ∈ Ioo (r.1 : ℝ) r.2} ⊆
            _root_.interior S := by
          refine interior_maximal (fun z hz ↦ ?_) h1
          have := interior_subset hz.1 (z (Fin.last n)) (Ioo_subset_Icc_self hz.2)
          rwa [Fin.snoc_init_self] at this
        rw [hi] at h2
        refine h2 (show Fin.snoc x (((r.1 : ℝ) + r.2) / 2) ∈ _ from ?_)
        simp only [mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last]
        exact ⟨hx, by constructor <;> linarith⟩
    refine volume_eq_zero_of_fiber hc.measurableSet ?_
    have h1 : ∀ᵐ x : Fin n → ℝ, ∀ r : ℚ × ℚ, r.1 < r.2 → x ∉ C r := by
      refine ae_all_iff.2 fun r ↦ ?_
      by_cases hr : r.1 < r.2
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hC0 r hr)] with x hx _ using hx
      · exact Eventually.of_forall fun x h ↦ absurd h hr
    filter_upwards [h1] with x hx
    refine Set.Finite.measure_zero ?_ _
    by_contra hinf
    obtain ⟨a, b, hab, hsub⟩ := (hS.fiber_snoc x).infinite_iff_exists_Ioo_subset.1 hinf
    obtain ⟨p, hap, hpb⟩ := exists_rat_btwn hab
    obtain ⟨q, hpq, hqb⟩ := exists_rat_btwn hpb
    exact hx (p, q) (by exact_mod_cast hpq) fun t ht ↦
      hsub ⟨hap.trans_le ht.1, ht.2.trans_lt hqb⟩

/-- **Definable sets with empty interior are null sets.** -/
theorem IsDefinable.volume_eq_zero {S : Set (Fin n → ℝ)} (hS : D.IsDefinable S)
    (hi : _root_.interior S = ∅) : volume S = 0 := by
  refine measure_mono_null subset_closure
    (hS.closure.volume_eq_zero_of_isClosed isClosed_closure ?_)
  rw [closure_eq_self_union_frontier]
  exact empty_interior_union hS hS.frontier hi (empty_interior_frontier hS)

/-- A definable set that is not a null set contains an open box. -/
theorem IsDefinable.exists_openBox_subset {S : Set (Fin n → ℝ)} (hS : D.IsDefinable S)
    (h : volume S ≠ 0) : ∃ a b : Fin n → ℝ, (∀ i, a i < b i) ∧ OpenBox a b ⊆ S :=
  nonempty_interior_iff_exists_openBox.1 (ne_empty_iff_nonempty.1 fun h0 ↦ h (hS.volume_eq_zero h0))

/-- A definable set differs from its interior by a null set. -/
theorem IsDefinable.volume_sdiff_interior {S : Set (Fin n → ℝ)} (hS : D.IsDefinable S) :
    volume (S \ _root_.interior S) = 0 := by
  refine (hS.sdiff hS.interior).volume_eq_zero (subset_empty_iff.1 ?_)
  rw [← empty_interior_frontier hS]
  exact interior_mono (sdiff_subset_sdiff_left subset_closure)

/-- Definable sets are measurable up to null sets. -/
theorem IsDefinable.nullMeasurableSet {S : Set (Fin n → ℝ)} (hS : D.IsDefinable S) :
    NullMeasurableSet S := by
  rw [← union_sdiff_cancel (interior_subset (s := S))]
  exact isOpen_interior.measurableSet.nullMeasurableSet.union
    (NullMeasurableSet.of_null hS.volume_sdiff_interior)

/-- Choosing coordinates maps no set of positive measure to a null set. -/
theorem quasiMeasurePreserving_comp {n n' : ℕ} (ρ : Fin n → Fin n') (hρ : Function.Injective ρ) :
    QuasiMeasurePreserving (fun x : Fin n' → ℝ ↦ x ∘ ρ) volume volume := by
  classical
  have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n' ↦ ℝ) (fun i ↦ i ∈ range ρ)
  have h2 := (Measure.quasiMeasurePreserving_fst).comp h1.quasiMeasurePreserving
  have h3 : ∀ inst : Fintype (range ρ), QuasiMeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) (Equiv.ofInjective ρ hρ).symm)
      (@volume _ (@MeasureSpace.pi _ inst _ _)) volume := fun inst ↦
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ)
      (Equiv.ofInjective ρ hρ).symm).quasiMeasurePreserving
  convert (h3 _).comp h2 using 1
  ext x i
  obtain ⟨j, rfl⟩ := (Equiv.ofInjective ρ hρ).symm.surjective i
  simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [Equiv.apply_ofInjective_symm hρ]
  rfl

/-! ### Definable functions on the whole space -/

theorem IsDefinableFun.comp_univ {k : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun univ f)
    {g : (Fin k → ℝ) → Fin n → ℝ} (hg : ∀ i, D.IsDefinableFun univ fun x ↦ g x i) :
    D.IsDefinableFun univ fun x ↦ f (g x) :=
  hf.comp_map ⟨IsDefinable.univ D k, hg⟩ (mapsTo_univ _ _)

theorem isDefinableFun_apply (D : OMinimalStructure) (i : Fin n) :
    D.IsDefinableFun univ fun x : Fin n → ℝ ↦ x i := .proj (.univ D n) i

theorem isDefinableFun_const (D : OMinimalStructure) (n : ℕ) (c : ℝ) :
    D.IsDefinableFun univ fun _ : Fin n → ℝ ↦ c := .const (.univ D n) c

/-- A function is definable if its graph is definable. -/
theorem isDefinableFun_univ_iff {f : (Fin n → ℝ) → ℝ} : D.IsDefinableFun univ f ↔
    D.IsDefinable {z : Fin (n + 1) → ℝ | z (Fin.last n) = f (Fin.init z)} := by
  simp

theorem isDefinable_preimage {k : ℕ} {S : Set (Fin n → ℝ)} (hS : D.IsDefinable S)
    {g : (Fin k → ℝ) → Fin n → ℝ} (hg : ∀ i, D.IsDefinableFun univ fun x ↦ g x i) :
    D.IsDefinable {x | g x ∈ S} :=
  (IsDefinable.preimage_map ⟨IsDefinable.univ D k, hg⟩ hS).of_eq (by ext x; simp)

theorem isDefinable_setOf_lt {f g : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun univ f)
    (hg : D.IsDefinableFun univ g) : D.IsDefinable {x | f x < g x} :=
  (IsDefinable.lt_fun hf hg).of_eq (by ext x; simp)

theorem isDefinable_setOf_le {f g : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun univ f)
    (hg : D.IsDefinableFun univ g) : D.IsDefinable {x | f x ≤ g x} :=
  (IsDefinable.le_fun hf hg).of_eq (by ext x; simp)

theorem isDefinable_setOf_eq {f g : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun univ f)
    (hg : D.IsDefinableFun univ g) : D.IsDefinable {x | f x = g x} :=
  (IsDefinable.eq_fun hf hg).of_eq (by ext x; simp)

/-- The set where a partial derivative exists is definable. -/
theorem isDefinable_setOf_differentiableAt_update {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun univ f) (i : Fin n) :
    D.IsDefinable {x | DifferentiableAt ℝ (fun t ↦ f (Function.update x i t)) (x i)} :=
  (IsDefinable.differentiableAt_partial isOpen_univ hf i).of_eq (by ext x; simp)

/-- The partial derivatives of a definable function are definable, with the value `0` where they do
not exist. -/
theorem isDefinableFun_partialDeriv {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun univ f)
    (i : Fin n) : D.IsDefinableFun univ (partialDeriv i f) := by
  have h1 := (hf.partialDeriv isOpen_univ i).glue (isDefinableFun_const D n 0)
    (h := partialDeriv i f) (fun x _ ↦ rfl) fun x hx ↦
      deriv_zero_of_not_differentiableAt fun h ↦ hx.2 ⟨mem_univ x, h⟩
  rwa [union_univ] at h1

/-- A definable function on `ℝ ^ n` is differentiable almost everywhere. -/
theorem ae_differentiableAt {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun univ f) :
    ∀ᵐ x, DifferentiableAt ℝ f x := by
  obtain ⟨W, hWo, hWd, -, hWf, hWi⟩ :=
    exists_open_dense_contDiffOn isOpen_univ hf (k := 1) one_le_two
  have h1 : volume (univ \ W) = 0 :=
    IsDefinable.volume_eq_zero ((IsDefinable.univ D n).sdiff hWd) hWi
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx
  have hxW : x ∈ W := by simpa using hx
  exact (hWf.differentiableOn (by simp)).differentiableAt (hWo.mem_nhds hxW)

/-- If a definable set contains almost every point of `ℝ ^ (n + 1)`, then for almost every `x` it
contains the points `(x, t)` for all small `t > 0`. -/
theorem IsDefinable.ae_eventually_snoc {S : Set (Fin (n + 1) → ℝ)} (hS : D.IsDefinable S)
    (h : ∀ᵐ z, z ∈ S) :
    ∀ᵐ x : Fin n → ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), (Fin.snoc x t : Fin (n + 1) → ℝ) ∈ S := by
  filter_upwards [ae_ae_snoc h] with x hx
  refine (hS.eventually_mem_or_eventually_notMem x).resolve_right fun hn ↦ ?_
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hn
  have h1 : volume (Ioo (0 : ℝ) ε) = 0 :=
    measure_mono_null (fun t ht ↦ hsub ht) (measure_eq_zero_iff_ae_notMem.2
      (hx.mono fun t ht hn ↦ hn ht) : volume {t : ℝ | (Fin.snoc x t : Fin (n + 1) → ℝ) ∉ S} = 0)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_zero] at h1
  exact absurd h1 (not_le.2 hε)

/-- The pointwise limit of a definable function `H (x, t)` as `t → 0` is definable. -/
theorem isDefinableFun_of_tendsto {H : (Fin (n + 1) → ℝ) → ℝ} (hH : D.IsDefinableFun univ H)
    {h : (Fin n → ℝ) → ℝ}
    (hlim : ∀ x, Tendsto (fun t ↦ H (Fin.snoc x t)) (𝓝[>] 0) (𝓝 (h x))) :
    D.IsDefinableFun univ h := by
  rw [isDefinableFun_univ_iff]
  -- coordinates: `x`, `y`, `ε`, `t`
  let σ : Fin (n + 1) → Fin (n + 1 + 1 + 1) :=
    Fin.lastCases (Fin.last _) fun i ↦ i.castSucc.castSucc.castSucc
  have hHσ : D.IsDefinableFun univ fun z : Fin (n + 1 + 1 + 1) → ℝ ↦ H (z ∘ σ) :=
    hH.comp_univ fun i ↦ isDefinableFun_apply D (σ i)
  have h1 : D.IsDefinable {z : Fin (n + 1 + 1 + 1) → ℝ |
      |H (z ∘ σ) - z (Fin.last n).castSucc.castSucc| < z (Fin.last (n + 1)).castSucc} :=
    isDefinable_setOf_lt (hHσ.sub (isDefinableFun_apply D _)).abs (isDefinableFun_apply D _)
  have h2 : D.IsDefinable {z : Fin (n + 1 + 1) → ℝ | 0 < z (Fin.last (n + 1)) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), |H ((Fin.snoc z t : Fin (n + 1 + 1 + 1) → ℝ) ∘ σ) -
        z (Fin.last n).castSucc| < z (Fin.last (n + 1))} := by
    refine (((IsDefinable.const_lt_coord D 0 (Fin.last (n + 1))).compl).union
      h1.eventually_snoc).of_eq ?_
    ext z; simp [imp_iff_not_or]
  refine h2.forall_snoc.of_eq ?_
  ext z
  have hσ : ∀ ε t : ℝ, (Fin.snoc (Fin.snoc z ε : Fin (n + 1 + 1) → ℝ) t :
      Fin (n + 1 + 1 + 1) → ℝ) ∘ σ = Fin.snoc (Fin.init z) t := by
    intro ε t
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [σ]
    · simp [σ, Fin.init]
  simp only [mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last, hσ]
  constructor
  · intro hz
    refine tendsto_nhds_unique (Metric.tendsto_nhds.2 fun ε hε ↦ ?_) (hlim (Fin.init z))
    simpa [Real.dist_eq] using hz ε hε
  · intro hz ε hε
    have := Metric.tendsto_nhds.1 (hlim (Fin.init z)) ε hε
    simpa [Real.dist_eq, hz] using this

/-! ### Additive functions and subgroups -/

/-- A definable additive function `ℝ → ℝ` is linear. -/
theorem eq_mul_of_additive {f : ℝ → ℝ} (hf : D.IsDefinableFun univ fun x : Fin 1 → ℝ ↦ f (x 0))
    (hadd : ∀ x y, f (x + y) = f x + f y) (x : ℝ) : f x = f 1 * x := by
  have hfin := finite_not_continuousAt_of_isDefinableFun isOpen_univ hf
  obtain ⟨x₀, -, hx₀⟩ := (infinite_univ (α := ℝ)).exists_notMem_finite hfin
  have hx₀ : ContinuousAt f x₀ := by simpa using hx₀
  let F : ℝ →+ ℝ := AddMonoidHom.mk' f hadd
  have h0 : ContinuousAt F 0 := by
    have h1 : (F : ℝ → ℝ) = fun y ↦ f (y + x₀) - f x₀ := by
      ext y
      rw [hadd]
      simp [F]
    rw [h1]
    have h2 : ContinuousAt (fun y ↦ f (y + x₀)) 0 := by
      refine ContinuousAt.comp (g := f) (f := fun y : ℝ ↦ y + x₀) ?_ (by fun_prop)
      simpa using hx₀
    exact h2.sub continuousAt_const
  have hF : Continuous F := continuous_of_continuousAt_zero F h0
  have h1 : F.toRealLinearMap hF (x • 1) = x • F.toRealLinearMap hF 1 := map_smul _ x 1
  have h2 : f (x * 1) = x * f 1 := h1
  rw [mul_one] at h2
  rw [h2, mul_comm]

/-- A definable subgroup of `(ℝ, +)` is `{0}` or `ℝ`. -/
theorem addSubgroup_eq_bot_or_eq_top (G : AddSubgroup ℝ)
    (hG : D.IsDefinable {x : Fin 1 → ℝ | x 0 ∈ G}) : G = ⊥ ∨ G = ⊤ := by
  refine or_iff_not_imp_left.2 fun hne ↦ ?_
  obtain ⟨⟨x, hxG⟩, hx⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.1 hne
  have hx : x ≠ 0 := fun h ↦ hx (Subtype.ext h)
  have hinf : (G : Set ℝ).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k • x) (fun k l h ↦ ?_)
      fun k ↦ G.nsmul_mem hxG k
    simpa [hx] using h
  obtain ⟨a, b, hab, hsub⟩ :=
    (hG.isFiniteUnionOfPointsAndIntervals_fin_one.infinite_iff_exists_Ioo_subset).1
      (by simpa using hinf)
  have hopen : IsOpen (G : Set ℝ) := by
    refine AddSubgroup.isOpen_of_mem_nhds G (g := (a + b) / 2) ?_
    exact mem_of_superset (Ioo_mem_nhds (a := a) (b := b) (by linarith) (by linarith))
      fun t ht ↦ by simpa using hsub ht
  have hclopen : IsClopen (G : Set ℝ) := ⟨AddSubgroup.isClosed_of_isOpen G hopen, hopen⟩
  exact SetLike.coe_injective (by simpa using hclopen.eq_univ ⟨0, G.zero_mem⟩)

end Real.OMinimalStructure
