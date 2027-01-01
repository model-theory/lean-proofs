module

public import Formalized.Common.DefinableOver
public import PaperLib.ModelTheory.OMinimality.Basic
import Formalized.Common.DefinableChoice
import Formalized.Common.Generic.Nhds
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.DenselyOrdered
import PaperLib.ModelTheory.OMinimality.Monotonicity.Global

/-!
# Uniform finiteness for families with one parameter

Let `R` be an o-minimal expansion of an ordered field, and let `(P s)`, `s : R`, be a definable
family of subsets of `R`. Every `P s` is a union of finitely many points and open intervals. We
prove that the number of points and intervals is bounded independently of `s`
(`exists_hasIntervalComplexityLe`).

In general uniform finiteness is proved together with the theorem on cell decomposition, for
families with an arbitrary number of parameters. For an expansion of a field and one parameter there
is a direct proof. The number of points and intervals in `P s` is bounded in terms of the number of
boundary points of `P s` (`hasIntervalComplexityLe_of_encard_frontier_le`), so it is enough to bound
the number of elements of `A s`, where `(A s)` is a definable family of finite subsets of `R`; we
may assume that they are contained in `[-1, 1]`. Call a point `(s, y)` of the plane *normal* if
there are no points `(s', y')` with `y' ∈ A s'` near `(s, y)`, or if `y ∈ A s` and every `A s'` with
`s'` near `s` has exactly one element near `y`. Definable functions of one variable are continuous
outside of a finite set, by the monotonicity theorem. Hence there are only finitely many `s` for
which some `(s, y)` is not normal. Outside of these `s` the number of elements of `A s` is locally
constant, because bounded definable functions have one-sided limits. Hence it is constant on each of
finitely many intervals.

The general theorem is due to J. F. Knight, A. Pillay and C. Steinhorn, *Definable sets in ordered
structures II*, Trans. Amer. Math. Soc. 295 (1986), 593–605. The proof with normal points is
modelled on L. van den Dries, *Tame topology and o-minimal structures*, London Mathematical Society
Lecture Note Series 248, Cambridge University Press, 1998, chapter 3.
-/

@[expose] public section

open Set Filter Topology

universe u v w

namespace FirstOrder.Language

/-- The complement of a finite set of points of a line is a union of finitely many open intervals,
and the number of intervals is bounded in terms of the number of points. -/
theorem exists_sUnion_eq_compl_of_finite {M : Type*} [LinearOrder M] {F : Set M} (hF : F.Finite) :
    ∃ ℐ : Set (Set M), ℐ.encard ≤ 2 ^ F.ncard ∧ (∀ I ∈ ℐ, I.IsOpenIntervalOrRay) ∧
      ⋃₀ ℐ = Fᶜ := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨{Set.univ}, by simp, by simp, by simp⟩
  | @insert f F hf hF ih =>
    obtain ⟨ℐ, h₁, h₂, h₃⟩ := ih
    refine ⟨(· ∩ Iio f) '' ℐ ∪ (· ∩ Ioi f) '' ℐ, ?_, ?_, ?_⟩
    · rw [ncard_insert_of_notMem hf hF, pow_succ, mul_two]
      exact (encard_union_le _ _).trans
        (add_le_add ((encard_image_le _ _).trans h₁) ((encard_image_le _ _).trans h₁))
    · rintro _ (⟨I, hI, rfl⟩ | ⟨I, hI, rfl⟩)
      · exact (h₂ I hI).inter (.Iio f)
      · exact (h₂ I hI).inter (.Ioi f)
    · ext x
      have hx : x ∈ ⋃₀ ℐ ↔ x ∉ F := by rw [h₃]; rfl
      simp only [mem_sUnion] at hx
      simp only [mem_sUnion, mem_union, mem_image, mem_compl_iff, mem_insert_iff, not_or, ← hx]
      constructor
      · rintro ⟨_, ⟨I, hI, rfl⟩ | ⟨I, hI, rfl⟩, h, h'⟩
        · exact ⟨h'.ne, I, hI, h⟩
        · exact ⟨h'.ne', I, hI, h⟩
      · rintro ⟨hne, I, hI, h⟩
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact ⟨_, .inl ⟨I, hI, rfl⟩, h, h'⟩
        · exact ⟨_, .inr ⟨I, hI, rfl⟩, h, h'⟩

variable {L : Language.{u, v}}

/-- Outside of finitely many points a definable subset of the line is locally constant. -/
private theorem finite_not_eventually_iff {M : Type*} [LinearOrder M]
    [TopologicalSpace M] [OrderTopology M] [L.Structure M] [L.IsOMinimal M] {P : M → Prop}
    (hP : L.DefinableOver (univ : Set M) P) : {s | ¬ ∀ᶠ s' in 𝓝 s, (P s' ↔ P s)}.Finite := by
  refine (definableOver_iff_definable₁.1 hP).finite_frontier.subset fun s hs => ?_
  by_contra h
  rw [← mem_compl_iff, compl_frontier_eq_union_interior] at h
  refine hs ?_
  rcases h with h | h
  · filter_upwards [mem_interior_iff_mem_nhds.1 h] with s' hs'
    exact iff_of_true hs' (interior_subset h : s ∈ {x | P x})
  · filter_upwards [mem_interior_iff_mem_nhds.1 h] with s' hs'
    exact iff_of_false hs' (interior_subset h : s ∈ {x | P x}ᶜ)

variable {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [L.IsOrdered] [L.Structure R] [L.OrderedStructure R] [L.IsOMinimal R]

/-- A definable subset of the line with at most `n` boundary points is a union of a bounded number
of points and open intervals. -/
theorem hasIntervalComplexityLe_of_encard_frontier_le [TopologicalSpace R] [OrderTopology R]
    {S : Set R} (hS : (univ : Set R).Definable₁ L S) {n : ℕ} (h : (frontier S).encard ≤ n) :
    S.HasIntervalComplexityLe (2 ^ n) := by
  have hfin : (frontier S).Finite := finite_of_encard_le_coe h
  obtain ⟨ℐ, h₁, h₂, h₃⟩ := exists_sUnion_eq_compl_of_finite hfin
  have hn : (frontier S).ncard ≤ n := by
    rw [← hfin.cast_ncard_eq] at h
    exact_mod_cast h
  refine ⟨S ∩ frontier S, {I ∈ ℐ | I ⊆ S}, ?_, ?_, fun I hI => h₂ I hI.1, ?_⟩
  · refine (encard_le_encard inter_subset_right).trans (h.trans ?_)
    exact_mod_cast Nat.lt_two_pow_self.le
  · refine (encard_le_encard (sep_subset _ _)).trans (h₁.trans ?_)
    exact_mod_cast Nat.pow_le_pow_right two_pos hn
  · ext x
    constructor
    · intro hx
      by_cases hxF : x ∈ frontier S
      · exact .inl ⟨hx, hxF⟩
      · obtain ⟨I, hI, hxI⟩ : x ∈ ⋃₀ ℐ := by rw [h₃]; exact hxF
        have hd : Disjoint I (frontier S) := by
          rw [disjoint_left]
          intro y hy
          have : y ∈ ⋃₀ ℐ := ⟨I, hI, hy⟩
          rw [h₃] at this
          exact this
        rcases subset_or_disjoint_of_disjoint_frontier (L := L) (h₂ I hI) hS hd with h' | h'
        · exact .inr ⟨I, ⟨hI, h'⟩, hxI⟩
        · exact (disjoint_left.1 h' hxI hx).elim
    · rintro (hx | ⟨I, ⟨-, hI⟩, hx⟩)
      · exact hx.1
      · exact hI hx

variable [DefinableField L R]

/-- The point `(s, y)` of the plane is *normal* for the family `A` of subsets of the line if one of
two conditions holds. Either there are no points of `A` near `(s, y)`, or `y ∈ A s` and for all
`s'` near `s` there is exactly one element of `A s'` near `y`. -/
private def IsNormal (A : R → Set R) (s y : R) : Prop :=
  (∃ ε : R, 0 < ε ∧ ∀ s', |s' - s| < ε → ∀ y', y' ∈ A s' → ε ≤ |y' - y|) ∨
    (y ∈ A s ∧ ∃ ε₀ : R, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → ∃ η : R, 0 < η ∧ ∀ s', |s' - s| < η →
      ∃ y', (y' ∈ A s' ∧ |y' - y| < ε) ∧ ∀ y'', y'' ∈ A s' → |y'' - y| < ε → y'' = y')

/-- Let `A` be a definable family of finite sets. Then all points `(s, y)` are normal, except for
finitely many values of `s`. -/
private theorem finite_not_isNormal {A : R → Set R} (hA : L.DefinableOver (univ : Set R) A)
    (hfin : ∀ s, (A s).Finite) : {s | ∃ y, ¬ IsNormal A s y}.Finite := by
  let _ : TopologicalSpace R := Preorder.topology R
  have _ : OrderTopology R := ⟨rfl⟩
  -- choose a point `(s, β s)` that is not normal, if there is one
  obtain ⟨β, hβ, hβ'⟩ := exists_definableOver_forall (L := L) (P := fun s y => ¬ IsNormal A s y) (by
    unfold IsNormal; fun_prop)
  -- the only element of `A s` with a distance less than `δ s` from `β s` is `β s` itself
  obtain ⟨δ, hδ, hδ'⟩ := exists_definableOver_forall (L := L)
    (P := fun s d => 0 < d ∧ ∀ y, y ∈ A s → |y - β s| < d → y = β s) (by fun_prop)
  have hδ₀ (s : R) : 0 < δ s ∧ ∀ y, y ∈ A s → |y - β s| < δ s → y = β s := by
    refine hδ' s ?_
    have : (A s \ {β s})ᶜ ∈ 𝓝 (β s) :=
      ((hfin s).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨d, hd, h⟩ := (nhds_basis_abs_sub_lt (β s)).mem_iff.1 this
    refine ⟨d, hd, fun y hy hyd => ?_⟩
    by_contra hne
    exact h hyd ⟨hy, hne⟩
  -- the point `(s, β s)` is normal if `β` and `δ` are continuous at `s` and the condition
  -- `β s ∈ A s` is constant near `s`
  refine (((finite_not_continuousAt_of_definableFun (definableOver_iff_definableFun₁.1 hβ)).union
    (finite_not_continuousAt_of_definableFun (definableOver_iff_definableFun₁.1 hδ))).union
    (finite_not_eventually_iff (L := L) (P := fun s => β s ∈ A s) (by fun_prop))).subset
      fun s hs => by_contra fun h => hβ' s hs ?_
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  obtain ⟨hs₁, hs₂⟩ := hδ₀ s
  have h₂' : ∀ᶠ s' in 𝓝 s, δ s / 2 < δ s' := h₂.eventually_const_lt (by linarith)
  -- for `s'` near `s` the only possible element of `A s'` near `β s` is `β s'`
  have key {ε : R} (hε : 0 < ε) (hε' : ε ≤ δ s / 4) : ∀ᶠ s' in 𝓝 s, |β s' - β s| < ε ∧
      ∀ y, y ∈ A s' → |y - β s| < ε → y = β s' := by
    filter_upwards [h₂', h₁.eventually (eventually_abs_sub_lt (β s) hε)] with s' h h'
    refine ⟨h', fun y hy hy' => (hδ₀ s').2 y hy ?_⟩
    calc |y - β s'| ≤ |y - β s| + |β s - β s'| := abs_sub_le _ _ _
      _ < δ s' := by rw [abs_sub_comm (β s)]; linarith
  by_cases hsA : β s ∈ A s
  · refine .inr ⟨hsA, δ s / 4, by positivity, fun ε hε hε' => ?_⟩
    obtain ⟨η, hη, h⟩ := (nhds_basis_abs_sub_lt s).mem_iff.1 ((key hε hε'.le).and h₃)
    exact ⟨η, hη, fun s' hs' => ⟨β s', ⟨(h hs').2.2 hsA, (h hs').1.1⟩, (h hs').1.2⟩⟩
  · obtain ⟨η, hη, h⟩ := (nhds_basis_abs_sub_lt s).mem_iff.1
      ((key (ε := δ s / 4) (by positivity) le_rfl).and h₃)
    refine .inl ⟨min η (δ s / 4), by positivity, fun s' hs' y hy => ?_⟩
    by_contra! hlt
    have hs'' := h (hs'.trans_le (min_le_left _ _))
    have := hs''.1.2 y hy (hlt.trans_le (min_le_right _ _))
    exact hsA (hs''.2.1 (this ▸ hy))

/-- Let `A` be a definable family of finite subsets of `[-1, 1]`, and suppose that all points
`(s, y)` over `s` are normal. If `s'` is near `s`, then every element of `A s'` is near an element
of `A s`. -/
private theorem eventually_forall_exists_abs_sub_lt [TopologicalSpace R] [OrderTopology R]
    {A : R → Set R} (hA : L.DefinableOver (univ : Set R) A) (hbd : ∀ s, ∀ y ∈ A s, |y| ≤ 1) {s : R}
    (hs : ∀ y, IsNormal A s y) {ε : R} (hε : 0 < ε) :
    ∀ᶠ s' in 𝓝 s, ∀ y, y ∈ A s' → ∃ z, z ∈ A s ∧ |y - z| < ε := by
  have mem_dcl (a : R) : a ∈ L.dcl R (univ : Set R) := (L.dcl R).le_closure _ (mem_univ a)
  have hs₀ := mem_dcl s
  have hε₀ := mem_dcl ε
  -- consider points `s'` on one side of `s`
  have key (σ : R) : ∀ᶠ t in 𝓝[>] (0 : R), ∀ y, y ∈ A (s + σ * t) → ∃ z, z ∈ A s ∧ |y - z| < ε := by
    have hσ := mem_dcl σ
    refine (eventually_or_eventually_not (L := L)
      (by fun_prop (disch := assumption))).resolve_right fun h => ?_
    -- otherwise we can choose elements `g t` of `A (s + σ * t)` that are not near `A s`
    obtain ⟨g, hg, hg'⟩ := exists_definableOver_forall (L := L)
      (P := fun t y => y ∈ A (s + σ * t) ∧ ∀ z, z ∈ A s → ε ≤ |y - z|)
      (by fun_prop (disch := assumption))
    have h' : ∀ᶠ t in 𝓝[>] (0 : R), g t ∈ A (s + σ * t) ∧ ∀ z, z ∈ A s → ε ≤ |g t - z| := by
      filter_upwards [h] with t ht
      refine hg' t ?_
      push Not at ht
      exact ht
    -- they have a limit `l`, and `(s, l)` is not normal
    obtain ⟨l, hl⟩ := exists_tendsto_of_bounded hg (h'.mono fun t ht => hbd _ _ ht.1)
    have hlA : ∀ z ∈ A s, ε ≤ |l - z| := fun z hz =>
      ge_of_tendsto (hl.sub tendsto_const_nhds).abs (h'.mono fun t ht => ht.2 z hz)
    rcases hs l with ⟨ε', hε', H⟩ | ⟨hlA', -⟩
    · have h₁ : ∀ᶠ t in 𝓝[>] (0 : R), |s + σ * t - s| < ε' := by
        have : Tendsto (fun t => s + σ * t) (𝓝[>] (0 : R)) (𝓝 (s + σ * 0)) :=
          ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).mono_left
            nhdsWithin_le_nhds
        rw [mul_zero, add_zero] at this
        exact this.eventually (eventually_abs_sub_lt s hε')
      obtain ⟨t, ht₁, ht₂, ht₃⟩ :=
        (h₁.and (h'.and (hl.eventually (eventually_abs_sub_lt l hε')))).exists
      exact (H _ ht₁ _ ht₂.1).not_gt ht₃
    · have := hlA l hlA'
      rw [sub_self, abs_zero] at this
      exact this.not_gt hε
  have h := (key 1).and (key (-1))
  obtain ⟨δ, hδ, h⟩ := (nhdsGT_basis (0 : R)).eventually_iff.1 h
  filter_upwards [eventually_abs_sub_lt s hδ] with s' hs'
  rcases lt_trichotomy s' s with hlt | rfl | hlt
  · rw [abs_of_neg (sub_neg.2 hlt)] at hs'
    have := (h (x := s - s') ⟨sub_pos.2 hlt, by linarith⟩).2
    rwa [neg_one_mul, neg_sub, add_sub_cancel] at this
  · exact fun y hy => ⟨y, hy, by simpa⟩
  · rw [abs_of_pos (sub_pos.2 hlt)] at hs'
    have := (h (x := s' - s) ⟨sub_pos.2 hlt, hs'⟩).1
    rwa [one_mul, add_sub_cancel] at this

/-- Let `A` be a definable family of finite subsets of `[-1, 1]`, and suppose that all points
`(s, y)` over `s` are normal. Then the number of elements of `A s'` does not depend on `s'` for `s'`
near `s`. -/
private theorem eventually_encard_eq [TopologicalSpace R] [OrderTopology R] {A : R → Set R}
    (hA : L.DefinableOver (univ : Set R) A) (hfin : ∀ s, (A s).Finite)
    (hbd : ∀ s, ∀ y ∈ A s, |y| ≤ 1) {s : R} (hs : ∀ y, IsNormal A s y) :
    ∀ᶠ s' in 𝓝 s, (A s').encard = (A s).encard := by
  -- choose a small number `ε`: the elements of `A s` have a distance of at least `2 * ε` from each
  -- other, and near each of them there is exactly one element of `A s'`, for `s'` near `s`
  have h₁ : ∀ᶠ ε in 𝓝[>] (0 : R), ∀ z ∈ A s, ∀ᶠ s' in 𝓝 s, ∃ y', (y' ∈ A s' ∧ |y' - z| < ε) ∧
      ∀ y'', y'' ∈ A s' → |y'' - z| < ε → y'' = y' := by
    rw [eventually_all_finite (hfin s)]
    intro z hz
    rcases hs z with ⟨ε, hε, h⟩ | ⟨-, ε₀, hε₀, h⟩
    · have := h s (by simpa) z hz
      rw [sub_self, abs_zero] at this
      exact (this.not_gt hε).elim
    · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      obtain ⟨η, hη, h'⟩ := h ε hε.1 hε.2
      filter_upwards [eventually_abs_sub_lt s hη] with s' hs' using h' s' hs'
  have h₂ : ∀ᶠ ε in 𝓝[>] (0 : R), ∀ z ∈ A s, ∀ z' ∈ A s, z ≠ z' → 2 * ε ≤ |z - z'| := by
    rw [eventually_all_finite (hfin s)]
    intro z hz
    rw [eventually_all_finite (hfin s)]
    intro z' hz'
    by_cases h : z = z'
    · exact .of_forall fun ε hne => (hne h).elim
    · filter_upwards [Ioo_mem_nhdsGT (half_pos (abs_pos.2 (sub_ne_zero.2 h)))] with ε hε _
      linarith [hε.2]
  obtain ⟨ε, ⟨hε₁, hε₂⟩, hε : 0 < ε⟩ := ((h₁.and h₂).and self_mem_nhdsWithin).exists
  rw [← eventually_all_finite (hfin s)] at hε₁
  filter_upwards [hε₁, eventually_forall_exists_abs_sub_lt hA hbd hs hε] with s' h₃ h₄
  choose! f hf hf' using h₃
  choose! g hg hg' using h₄
  apply le_antisymm
  · refine encard_le_encard_of_injOn (f := g) hg fun y hy y' hy' h => ?_
    exact ((hf' _ (hg y hy) y hy (hg' y hy)).trans (congrArg f h)).trans
      (hf' _ (hg y' hy') y' hy' (hg' y' hy')).symm
  · refine encard_le_encard_of_injOn (f := f) (fun z hz => (hf z hz).1) fun z hz z' hz' h => ?_
    by_contra hne
    have := hε₂ z hz z' hz' hne
    have h₅ := (hf z hz).2
    have h₆ := (hf z' hz').2
    rw [← h] at h₆
    have := abs_sub_le z (f z) z'
    rw [abs_sub_comm z (f z)] at this
    linarith

/-- The number of elements of the members of a definable family of finite subsets of `[-1, 1]` is
bounded. -/
private theorem exists_encard_le_of_abs_le_one {A : R → Set R}
    (hA : L.DefinableOver (univ : Set R) A) (hfin : ∀ s, (A s).Finite)
    (hbd : ∀ s, ∀ y ∈ A s, |y| ≤ 1) : ∃ n : ℕ, ∀ s, (A s).encard ≤ n := by
  let _ : TopologicalSpace R := Preorder.topology R
  have _ : OrderTopology R := ⟨rfl⟩
  have hB := finite_not_isNormal hA hfin
  obtain ⟨ℐ, h₁, h₂, h₃⟩ := exists_sUnion_eq_compl_of_finite hB
  have hℐ : ℐ.Finite := finite_of_encard_le_coe (k := 2 ^ _) (by exact_mod_cast h₁)
  -- on an interval on which all points are normal the number of elements is constant
  have key : ∀ I ∈ ℐ, ∃ n : ℕ, ∀ s ∈ I, (A s).encard ≤ n := by
    intro I hI
    rcases I.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · exact ⟨0, by simp⟩
    -- the set of all `s` for which `A s` has at most as many elements as `A s₀` is definable
    have hset (s : R) : (¬ ∃ v : Fin ((A s₀).ncard + 1) → R, (∀ i, v i ∈ A s) ∧
        ∀ i j, v i = v j → i = j) ↔ (A s).encard ≤ (A s₀).ncard := by
      rw [← not_lt, not_iff_not, ← ENat.add_one_le_iff (ENat.natCast_ne_top _)]
      exact (le_encard_iff_exists_fin_injective (A s) ((A s₀).ncard + 1)).symm
    have hdef : L.DefinableOver (univ : Set R) fun s => (A s).encard ≤ (A s₀).ncard := by
      simp only [← hset]
      fun_prop
    refine ⟨(A s₀).ncard, ?_⟩
    refine ((subset_or_disjoint_of_disjoint_frontier (L := L) (h₂ I hI)
      (definableOver_iff_definable₁.1 hdef) (disjoint_left.2 fun s hs hsF => ?_)).resolve_right
        (not_disjoint_iff.2 ⟨s₀, hs₀, ((hfin s₀).cast_ncard_eq).ge⟩))
    -- the points of the interval are not boundary points of this set
    have hs' : ∀ y, IsNormal A s y := by
      have : s ∈ ⋃₀ ℐ := ⟨I, hI, hs⟩
      rw [h₃] at this
      simpa using this
    have h := eventually_encard_eq hA hfin hbd hs'
    rw [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_frequently,
      mem_closure_iff_frequently] at hsF
    obtain ⟨s₁, hs₁, hs₁'⟩ := (hsF.1.and_eventually h).exists
    obtain ⟨s₂, hs₂, hs₂'⟩ := (hsF.2.and_eventually h).exists
    refine hs₂ ?_
    change (A s₂).encard ≤ _
    rw [hs₂', ← hs₁']
    exact hs₁
  -- there are only finitely many intervals, and finitely many other points
  choose! n hn using key
  obtain ⟨N, hN⟩ := (hℐ.image n).bddAbove
  obtain ⟨N', hN'⟩ := (hB.image fun s => (A s).ncard).bddAbove
  refine ⟨max N N', fun s => ?_⟩
  by_cases hs : s ∈ ⋃₀ ℐ
  · obtain ⟨I, hI, hsI⟩ := hs
    refine (hn I hI s hsI).trans ?_
    exact_mod_cast (hN (mem_image_of_mem n hI)).trans (le_max_left _ _)
  · rw [h₃, notMem_compl_iff] at hs
    rw [← (hfin s).cast_ncard_eq]
    exact_mod_cast (hN' (mem_image_of_mem (fun s => (A s).ncard) hs)).trans (le_max_right _ _)

/-- The number of elements of the members of a definable family of finite subsets of the line is
bounded. -/
private theorem exists_encard_le {A : R → Set R} (hA : L.DefinableOver (univ : Set R) A)
    (hfin : ∀ s, (A s).Finite) : ∃ n : ℕ, ∀ s, (A s).encard ≤ n := by
  -- there is an injective definable map from the line to `[-1, 1]`
  let f : R → R := fun y => y / (1 + |y|)
  have hf₀ (y : R) : 0 < 1 + |y| := by positivity
  have hf : Function.Injective f := by
    intro y z h
    have h₁ : |f y| = |f z| := congrArg _ h
    simp only [f, abs_div, abs_of_pos (hf₀ _)] at h₁
    rw [div_eq_div_iff (hf₀ y).ne' (hf₀ z).ne'] at h₁
    have h₂ : |y| = |z| := by linarith
    have h₃ : y / (1 + |y|) = z / (1 + |z|) := h
    rw [h₂] at h₃
    exact (div_left_inj₀ (hf₀ z).ne').1 h₃
  obtain ⟨n, hn⟩ := exists_encard_le_of_abs_le_one (L := L) (A := fun s => {y | ∃ z, z ∈ A s ∧
    z / (1 + |z|) = y}) (by fun_prop) (fun s => (hfin s).image f) (by
      rintro s _ ⟨y, -, rfl⟩
      rw [abs_div, abs_of_pos (hf₀ y), div_le_one (hf₀ y)]
      linarith)
  exact ⟨n, fun s => (hf.encard_image (A s)).symm.trans_le (hn s)⟩

/-- In an o-minimal expansion of an ordered field the members of a definable family of subsets of
the line that depends on one parameter are unions of a bounded number of points and open
intervals. -/
theorem exists_hasIntervalComplexityLe {P : R → Set R} (hP : L.DefinableOver (univ : Set R) P) :
    ∃ k, ∀ s, (P s).HasIntervalComplexityLe k := by
  let _ : TopologicalSpace R := Preorder.topology R
  have _ : OrderTopology R := ⟨rfl⟩
  have hP' (s : R) : (univ : Set R).Definable₁ L (P s) :=
    isDefinableSetOver_iff_definable₁.1
      (hP.isDefinableSetOver (.const ((L.dcl R).le_closure _ (mem_univ s))))
  -- the boundary points of `P s` form a definable family of finite sets
  have hfr (s y : R) : y ∈ frontier (P s) ↔ (∀ ε : R, 0 < ε → ∃ z, z ∈ P s ∧ |z - y| < ε) ∧
      ∀ ε : R, 0 < ε → ∃ z, ¬ z ∈ P s ∧ |z - y| < ε := by
    rw [frontier_eq_closure_inter_closure, mem_inter_iff,
      mem_closure_iff_nhds_basis (nhds_basis_abs_sub_lt y),
      mem_closure_iff_nhds_basis (nhds_basis_abs_sub_lt y)]
    rfl
  obtain ⟨n, hn⟩ := exists_encard_le (L := L) (A := fun s => frontier (P s))
    (DefinableOver.set_iff.2 (by simp only [hfr]; fun_prop)) fun s => (hP' s).finite_frontier
  exact ⟨2 ^ n, fun s => hasIntervalComplexityLe_of_encard_frontier_le (hP' s) (hn s)⟩

end FirstOrder.Language
