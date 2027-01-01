module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import TauCeti.Topology.Baire.KuratowskiUlam
public import TauCeti.Topology.Baire.Mycielski

/-!
# Polish groups with weak amalgamation have the small index property

Let `G` be a Polish group. Then `G` acts on the space of `n`-tuples of its elements by conjugation.
We say that `G` has **weak amalgamation** (`WeakAmalgamation`) if for every `n` and every
neighbourhood `V` of `1`, every nonempty open set of `n`-tuples contains a nonempty open set `O'`
with the following property: for any two nonempty open subsets `O₁` and `O₂` of `O'` some element of
`V` conjugates some tuple in `O₁` to a tuple in `O₂`. We show that then every subgroup of index less
than the continuum is open (`WeakAmalgamation.isOpen_of_mk_quotient_lt`). This is the method of
generic automorphisms of Hodges, Hodkinson, Lascar and Shelah.

The two notions of this file are closely related to those of A. S. Kechris and C. Rosendal,
*Turbulence, amalgamation, and generic automorphisms of homogeneous structures*, Proc. London Math.
Soc. (3) 94 (2007), 302–350 (the numbers are those of arXiv:math/0409567v4): weak amalgamation is a
topological form of their Definition 3.3, and generic tuples are defined by the condition (iv) in
their Proposition 3.2.

A tuple `x` is **generic** (`IsGenericTuple`) if for every neighbourhood `V` of `1` the conjugates
of `x` by elements of `V` are dense in some neighbourhood of `x`.

1. Comeagre many tuples are generic (`WeakAmalgamation.eventually_isGenericTuple`).
2. Two generic tuples that are close to each other are conjugate by an element close to `1`
   (`IsGenericTuple.exists_conj`).
3. If `x` is generic, then `(x, y)` is generic for comeagre many `y`
   (`WeakAmalgamation.eventually_isGenericTuple_snoc`).
4. If a subgroup is not open and has small index, then a tree of generic tuples gives continuum many
   cosets.

We also show that a closed subgroup of index less than the continuum is open in every Polish group
(`Subgroup.isOpen_of_isClosed_of_mk_quotient_lt`).
-/

@[expose] public section

open Topology Set
open scoped Cardinal

variable {G : Type*} [Group G] {n : ℕ}

/-- The simultaneous conjugate of a tuple. -/
def conjTuple (h : G) (x : Fin n → G) : Fin n → G := fun i ↦ h * x i * h⁻¹

@[simp] theorem conjTuple_one (x : Fin n → G) : conjTuple 1 x = x := by
  funext i
  simp [conjTuple]

theorem conjTuple_mul (g h : G) (x : Fin n → G) :
    conjTuple (g * h) x = conjTuple g (conjTuple h x) := by
  funext i
  simp [conjTuple, mul_assoc]

variable [TopologicalSpace G]

/-- For any two nonempty open subsets `O₁` and `O₂` of `O` some element of `V` conjugates some tuple
in `O₁` to a tuple in `O₂`. -/
def ConjTransitive (V : Set G) (O : Set (Fin n → G)) : Prop :=
  ∀ O₁ O₂ : Set (Fin n → G), IsOpen O₁ → IsOpen O₂ → O₁ ⊆ O → O₂ ⊆ O → O₁.Nonempty →
    O₂.Nonempty → ∃ h ∈ V, ∃ x ∈ O₁, conjTuple h x ∈ O₂

variable (G) in
/-- **Weak amalgamation**: every nonempty open set of tuples contains a nonempty open set on which
conjugation by elements near `1` is topologically transitive. -/
def WeakAmalgamation : Prop :=
  ∀ (n : ℕ) (V : Set G), V ∈ 𝓝 1 → ∀ O : Set (Fin n → G), IsOpen O → O.Nonempty →
    ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧ ConjTransitive V O'

/-- A tuple is **generic** if for every neighbourhood `V` of `1` its conjugates by elements of `V`
are dense in a neighbourhood of the tuple. -/
def IsGenericTuple (x : Fin n → G) : Prop :=
  ∀ V ∈ 𝓝 (1 : G), x ∈ interior (closure ((conjTuple · x) '' V))

variable [IsTopologicalGroup G]

theorem continuous_conjTuple :
    Continuous fun p : G × (Fin n → G) ↦ conjTuple p.1 p.2 :=
  continuous_pi fun i ↦ by
    unfold conjTuple
    fun_prop

/-- Conjugation by `g` as a homeomorphism of the space of tuples. -/
def conjTupleHomeomorph (g : G) (n : ℕ) : (Fin n → G) ≃ₜ (Fin n → G) where
  toFun := conjTuple g
  invFun := conjTuple g⁻¹
  left_inv x := by rw [← conjTuple_mul, inv_mul_cancel, conjTuple_one]
  right_inv x := by rw [← conjTuple_mul, mul_inv_cancel, conjTuple_one]
  continuous_toFun := continuous_conjTuple.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_conjTuple.comp (continuous_const.prodMk continuous_id)

/-- Genericity is invariant under conjugation. -/
theorem IsGenericTuple.conj {x : Fin n → G} (hx : IsGenericTuple x) (g : G) :
    IsGenericTuple (conjTuple g x) := by
  intro V hV
  have hV' : {h | g * h * g⁻¹ ∈ V} ∈ 𝓝 (1 : G) := by
    refine ContinuousAt.preimage_mem_nhds (f := fun h ↦ g * h * g⁻¹) (by fun_prop) ?_
    simpa using hV
  have h₁ : conjTupleHomeomorph g n x ∈ conjTupleHomeomorph g n ''
      interior (closure ((conjTuple · x) '' {h | g * h * g⁻¹ ∈ V})) :=
    mem_image_of_mem _ (hx _ hV')
  rw [Homeomorph.image_interior, Homeomorph.image_closure] at h₁
  refine interior_mono (closure_mono ?_) h₁
  rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
  refine ⟨g * h * g⁻¹, hh, ?_⟩
  change conjTuple (g * h * g⁻¹) (conjTuple g x) = conjTuple g (conjTuple h x)
  rw [← conjTuple_mul, ← conjTuple_mul, inv_mul_cancel_right]

/-- One step of the back-and-forth argument for generic tuples. Suppose that `d y d⁻¹` is a limit of
the conjugates of `c x c⁻¹` by elements of `U`. Then we can move `c` by an element of `U` such that
the new conjugate of `x` is close to `d y d⁻¹`, and such that it is a limit of the conjugates of
`d y d⁻¹` by elements that move `d` only a little. -/
theorem IsGenericTuple.exists_step {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    {x y : Fin n → G} (hy : IsGenericTuple y) {c d : G} {U : Set G}
    (h : conjTuple d y ∈ closure ((conjTuple · (conjTuple c x)) '' U)) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) : ∃ u ∈ U, ∃ U' : Set G, (∀ v ∈ U', dist (v * d) d < δ) ∧
      dist (conjTuple (u * c) x) (conjTuple d y) < ε ∧
        conjTuple (u * c) x ∈ closure ((conjTuple · (conjTuple d y)) '' U') := by
  have hU' : {v : G | dist (v * d) d < δ} ∈ 𝓝 1 := by
    have h₁ : Continuous fun v : G ↦ dist (v * d) d := by fun_prop
    exact h₁.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
  have hO := (hy.conj d) _ hU'
  obtain ⟨_, ⟨h₁, h₂⟩, u, hu, rfl⟩ := mem_closure_iff.mp h _
    (isOpen_interior.inter Metric.isOpen_ball) ⟨hO, Metric.mem_ball_self hε⟩
  simp only [← conjTuple_mul u c] at h₁ h₂
  exact ⟨u, hu, _, fun v hv ↦ hv, h₂, interior_subset h₁⟩

section Polish

variable [PolishSpace G]

/-- **First step.** Comeagre many tuples are generic. -/
theorem WeakAmalgamation.eventually_isGenericTuple (hG : WeakAmalgamation G) (n : ℕ) :
    ∀ᵇ x : Fin n → G, IsGenericTuple x := by
  let 𝓑 := TopologicalSpace.countableBasis (Fin n → G)
  have h𝓑 : TopologicalSpace.IsTopologicalBasis 𝓑 := TopologicalSpace.isBasis_countableBasis _
  have h𝓑c : 𝓑.Countable := TopologicalSpace.countable_countableBasis _
  -- it is enough to treat one neighbourhood of `1`
  have key (V : Set G) (hV : V ∈ 𝓝 1) :
      ∀ᵇ x : Fin n → G, x ∈ interior (closure ((conjTuple · x) '' V)) := by
    let 𝓒 : Set (Set (Fin n → G)) := {B ∈ 𝓑 | ConjTransitive V B}
    have h𝓒c : 𝓒.Countable := h𝓑c.mono fun B hB ↦ hB.1
    -- almost every tuple belongs to a basic set on which conjugation is transitive
    have h₁ : ∀ᵇ x : Fin n → G, x ∈ ⋃₀ 𝓒 := by
      refine residual_of_dense_open (isOpen_sUnion fun B hB ↦ h𝓑.isOpen hB.1) ?_
      refine dense_iff_inter_open.mpr fun O hO hO' ↦ ?_
      obtain ⟨O', hO'O, hO'o, ⟨x, hx⟩, htr⟩ := hG n V hV O hO hO'
      obtain ⟨B, hB, hxB, hBO⟩ := h𝓑.exists_subset_of_mem_open hx hO'o
      exact ⟨x, hO'O hx, B, ⟨hB, fun O₁ O₂ h₁ h₂ h₃ h₄ ↦
        htr O₁ O₂ h₁ h₂ (h₃.trans hBO) (h₄.trans hBO)⟩, hxB⟩
    -- the conjugates of almost every tuple of such a set meet all its open parts
    have h₂ : ∀ᵇ x : Fin n → G, ∀ B₀ ∈ 𝓒, ∀ B ∈ 𝓑, B ⊆ B₀ → B.Nonempty → x ∈ B₀ →
        ∃ h ∈ V, conjTuple h x ∈ B := by
      refine (eventually_countable_ball h𝓒c).mpr fun B₀ hB₀ ↦
        (eventually_countable_ball h𝓑c).mpr fun B hB ↦ ?_
      by_cases hBB : B ⊆ B₀ ∧ B.Nonempty
      swap
      · exact .of_forall fun x h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hBB
      have hD : IsOpen {x : Fin n → G | ∃ h ∈ V, conjTuple h x ∈ B} := by
        have : {x : Fin n → G | ∃ h ∈ V, conjTuple h x ∈ B} =
            ⋃ h ∈ V, conjTupleHomeomorph h n ⁻¹' B := by
          ext x
          simp [conjTupleHomeomorph]
        rw [this]
        exact isOpen_biUnion fun h _ ↦
          (h𝓑.isOpen hB).preimage (conjTupleHomeomorph h n).continuous
      refine Filter.mem_of_superset (residual_of_dense_open
        (hD.union isClosed_closure.isOpen_compl : IsOpen (_ ∪ (closure B₀)ᶜ)) ?_) ?_
      · refine dense_iff_inter_open.mpr fun O hO ⟨x, hx⟩ ↦ ?_
        by_cases hOB : (O ∩ B₀).Nonempty
        · obtain ⟨h, hh, y, hy, hyB⟩ := hB₀.2 (O ∩ B₀) B (hO.inter (h𝓑.isOpen hB₀.1))
            (h𝓑.isOpen hB) inter_subset_right hBB.1 hOB hBB.2
          exact ⟨y, hy.1, .inl ⟨h, hh, hyB⟩⟩
        · refine ⟨x, hx, .inr fun hx' ↦ hOB ?_⟩
          exact mem_closure_iff.mp hx' O hO hx
      · rintro x (hx | hx) - - hxB
        exacts [hx, absurd (subset_closure hxB) hx]
    filter_upwards [h₁, h₂] with x ⟨B₀, hB₀, hxB₀⟩ hx
    refine interior_maximal (fun y hy ↦ mem_closure_iff.mpr fun O hO hyO ↦ ?_)
      (h𝓑.isOpen hB₀.1) hxB₀
    obtain ⟨B, hB, hyB, hBO⟩ := h𝓑.exists_subset_of_mem_open (⟨hyO, hy⟩ : y ∈ O ∩ B₀)
      (hO.inter (h𝓑.isOpen hB₀.1))
    obtain ⟨h, hh, hhx⟩ := hx B₀ hB₀ B hB (hBO.trans inter_subset_right) ⟨y, hyB⟩ hxB₀
    exact ⟨_, (hBO hhx).1, h, hh, rfl⟩
  obtain ⟨V, hV⟩ := (𝓝 (1 : G)).exists_antitone_basis
  filter_upwards [eventually_countable_forall.mpr fun k ↦ key (V k) (hV.1.mem_of_mem trivial)]
    with x hx W hW
  obtain ⟨k, -, hk⟩ := hV.1.mem_iff.mp hW
  exact interior_mono (closure_mono (image_mono hk)) (hx k)

/-- **Second step.** Generic tuples near `x` are conjugate to `x` by elements near `1`. -/
theorem IsGenericTuple.exists_conj {x : Fin n → G} (hx : IsGenericTuple x) {V : Set G}
    (hV : V ∈ 𝓝 1) : ∃ O : Set (Fin n → G), IsOpen O ∧ x ∈ O ∧
      ∀ y ∈ O, IsGenericTuple y → ∃ h ∈ V, conjTuple h x = y := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable G
  -- elements `a` and `b` with a distance of at most `C` from `1` have `b⁻¹ a ∈ V`
  obtain ⟨C, hC, hCV⟩ : ∃ C > 0, ∀ a b : G, dist 1 a ≤ C → dist 1 b ≤ C → b⁻¹ * a ∈ V := by
    have h₁ : (fun p : G × G ↦ p.2⁻¹ * p.1) ⁻¹' V ∈ 𝓝 ((1, 1) : G × G) := by
      refine ContinuousAt.preimage_mem_nhds (by fun_prop) ?_
      simpa using hV
    obtain ⟨C, hC, hCV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h₁
    refine ⟨C, hC, fun a b ha hb ↦ hCV (a := (a, b)) ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le (by rwa [dist_comm]) (by rwa [dist_comm])
  have hC' (k : ℕ) : 0 < C / 2 / 2 ^ k := by positivity
  let U₀ : Set G := {u | dist (u * 1) 1 < C / 2 / 2 ^ 0}
  have hU₀ : U₀ ∈ 𝓝 1 := by
    have h₁ : Continuous fun v : G ↦ dist (v * 1) 1 := by fun_prop
    exact h₁.continuousAt.eventually (gt_mem_nhds (by simpa using hC))
  refine ⟨_, isOpen_interior, hx _ hU₀, fun y hyO hy ↦ ?_⟩
  -- the states of the construction
  let State (k : ℕ) := {s : G × G × Set G // conjTuple s.2.1 y ∈
    closure ((conjTuple · (conjTuple s.1 x)) '' s.2.2) ∧
      ∀ u ∈ s.2.2, dist (u * s.1) s.1 < C / 2 / 2 ^ k}
  have step (k : ℕ) (s : State k) : ∃ s' : State (k + 1),
      dist s.1.1 s'.1.1 ≤ C / 2 / 2 ^ k ∧ dist s.1.2.1 s'.1.2.1 ≤ C / 2 / 2 ^ k ∧
        dist (conjTuple s'.1.1 x) (conjTuple s.1.2.1 y) ≤ (1 / 2) ^ k := by
    obtain ⟨⟨a, b, U⟩, h, hU⟩ := s
    obtain ⟨u, hu, U', hU', h₁, h₂⟩ := hy.exists_step h (hC' k)
      (pow_pos (one_half_pos (α := ℝ)) k)
    obtain ⟨v, hv, U'', hU'', -, h₃⟩ := hx.exists_step h₂ (hC' (k + 1)) one_pos
    refine ⟨⟨(u * a, v * b, U''), h₃, hU''⟩, ?_, ?_, h₁.le⟩
    · rw [dist_comm]
      exact (hU u hu).le
    · rw [dist_comm]
      exact (hU' v hv).le
  choose next hn₁ hn₂ hn₃ using step
  let s (k : ℕ) : State k := Nat.rec ⟨(1, 1, U₀), by
    simpa only [conjTuple_one] using interior_subset hyO, fun u hu ↦ hu⟩ next k
  have h₁ (k : ℕ) : dist (s k).1.1 (s (k + 1)).1.1 ≤ C / 2 / 2 ^ k := hn₁ k (s k)
  have h₂ (k : ℕ) : dist (s k).1.2.1 (s (k + 1)).1.2.1 ≤ C / 2 / 2 ^ k := hn₂ k (s k)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two h₁)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two h₂)
  -- in the limit the two conjugates are equal
  have hab : conjTuple a x = conjTuple b y := by
    have hcont (z : Fin n → G) : Continuous fun c : G ↦ conjTuple c z :=
      continuous_conjTuple.comp (continuous_id.prodMk continuous_const)
    have h₃ := (((hcont x).tendsto a).comp ((Filter.tendsto_add_atTop_iff_nat 1).mpr ha)).dist
      (((hcont y).tendsto b).comp hb)
    refine dist_le_zero.mp (le_of_tendsto_of_tendsto' h₃
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) fun k ↦ hn₃ k (s k))
  refine ⟨b⁻¹ * a, hCV a b (dist_le_of_le_geometric_two_of_tendsto₀ h₁ ha)
    (dist_le_of_le_geometric_two_of_tendsto₀ h₂ hb), ?_⟩
  rw [conjTuple_mul, hab, ← conjTuple_mul, inv_mul_cancel, conjTuple_one]

/-- **Third step.** A generic tuple can be extended by comeagre many elements. -/
theorem WeakAmalgamation.eventually_isGenericTuple_snoc (hG : WeakAmalgamation G)
    {x : Fin n → G} (hx : IsGenericTuple x) :
    ∀ᵇ y : G, IsGenericTuple (Fin.snoc x y : Fin (n + 1) → G) := by
  -- by the theorem of Kuratowski and Ulam this is true for comeagre many tuples
  let e : G × (Fin n → G) ≃ₜ (Fin (n + 1) → G) :=
    { toFun := fun p ↦ Fin.snoc p.2 p.1
      invFun := fun z ↦ (z (Fin.last n), fun i ↦ z i.castSucc)
      left_inv := fun p ↦ by simp
      right_inv := fun z ↦ Fin.snoc_init_self z
      continuous_toFun := continuous_pi fun i ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · simpa using continuous_fst
        · simp only [Fin.snoc_castSucc]
          fun_prop
      continuous_invFun := by fun_prop }
  have he (y : G) (x : Fin n → G) : e (y, x) = Fin.snoc x y := rfl
  have h₁ : ∀ᵇ p : G × (Fin n → G), IsGenericTuple (e p) :=
    tendsto_residual_of_isOpenMap e.continuous e.isOpenMap
      (hG.eventually_isGenericTuple (n + 1))
  have h₂ := TauCeti.eventually_eventually_right_of_mem_residual h₁
  -- one of them is a conjugate of `x`
  obtain ⟨O, hO, hxO, hconj⟩ := hx.exists_conj Filter.univ_mem
  obtain ⟨x', hx'O, hx', hx''⟩ := (dense_of_mem_residual
    (Filter.inter_mem (hG.eventually_isGenericTuple n) h₂)).inter_open_nonempty O hO ⟨x, hxO⟩
  obtain ⟨h, -, rfl⟩ := hconj x' hx'O hx'
  -- conjugation of the last element
  let c : G ≃ₜ G := (Homeomorph.mulLeft h).trans (Homeomorph.mulRight h⁻¹)
  have h₃ : ∀ᵇ y : G, IsGenericTuple (e (c y, conjTuple h x)) :=
    tendsto_residual_of_isOpenMap c.continuous c.isOpenMap hx''
  filter_upwards [h₃] with y hy
  have h₄ : (Fin.snoc x y : Fin (n + 1) → G) = conjTuple h⁻¹ (e (c y, conjTuple h x)) := by
    rw [he]
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · simp [conjTuple, c, mul_assoc]
    · simp [conjTuple, mul_assoc]
  rw [h₄]
  exact hy.conj h⁻¹

/-- A meagre subgroup has at least continuum many cosets. -/
theorem Subgroup.continuum_le_mk_quotient_of_isMeagre (H : Subgroup G)
    (hH : IsMeagre (H : Set G)) : 𝔠 ≤ #(G ⧸ H) := by
  have h₁ : IsMeagre {p : G × G | QuotientGroup.leftRel H p.1 p.2} := by
    have h₂ : {p : G × G | QuotientGroup.leftRel H p.1 p.2} =
        (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' H := by
      ext p
      exact QuotientGroup.leftRel_apply
    rw [h₂]
    refine hH.preimage_of_isOpenMap (by fun_prop) ?_
    -- the map `(g, h) ↦ g⁻¹ h` is open
    let e : G × G ≃ₜ G × G := (Homeomorph.shearMulRight G).symm
    exact isOpenMap_snd.comp e.isOpenMap
  obtain ⟨f, -, -, hf⟩ := Setoid.hasCantorAntichainOn_iff.mp
    (Setoid.hasCantorAntichainOn_univ_of_isMeagre (QuotientGroup.leftRel H) h₁)
  have h₃ : Function.Injective fun σ : ℕ → Bool ↦ (f σ : G ⧸ H) := fun σ τ h ↦ by
    by_contra hne
    exact hf σ τ hne (QuotientGroup.leftRel_apply.mpr (QuotientGroup.eq.mp h))
  have h₄ := Cardinal.lift_mk_le_lift_mk_of_injective h₃
  simpa using h₄

/-- A closed subgroup of index less than the continuum is open. -/
theorem Subgroup.isOpen_of_isClosed_of_mk_quotient_lt (H : Subgroup G)
    (hc : IsClosed (H : Set G)) (hH : #(G ⧸ H) < 𝔠) : IsOpen (H : Set G) := by
  by_cases h : (interior (H : Set G)).Nonempty
  · obtain ⟨g, hg⟩ := h
    exact H.isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.mp hg)
  · have h₁ : IsNowhereDense (H : Set G) :=
      hc.isNowhereDense_iff.mpr (Set.not_nonempty_iff_eq_empty.mp h)
    exact absurd hH (not_lt.mpr (H.continuum_le_mk_quotient_of_isMeagre h₁.isMeagre))

/-- A subgroup that contains a comeagre part of a nonempty open set is open. -/
theorem Subgroup.isOpen_of_residual_inter_subset (H : Subgroup G) {C O : Set G}
    (hC : C ∈ residual G) (hO : IsOpen O) (hO' : O.Nonempty) (h : C ∩ O ⊆ H) :
    IsOpen (H : Set G) := by
  obtain ⟨o, ho⟩ := hO'
  have h₁ : {u : G | u * o ∈ O} ∈ 𝓝 1 :=
    ContinuousAt.preimage_mem_nhds (f := fun u ↦ u * o) (by fun_prop)
      (hO.mem_nhds (by simpa using ho))
  refine H.isOpen_of_mem_nhds (Filter.mem_of_superset h₁ fun u hu ↦ ?_)
  -- the sets `C` and `u C` have a common element in `O ∩ u O`
  have h₂ : (fun p ↦ u⁻¹ * p) ⁻¹' C ∈ residual G :=
    tendsto_residual_of_isOpenMap (Homeomorph.mulLeft u⁻¹).continuous
      (Homeomorph.mulLeft u⁻¹).isOpenMap hC
  obtain ⟨p, ⟨hp₁, hp₂⟩, hp₃, hp₄⟩ := (dense_of_mem_residual
    (Filter.inter_mem hC h₂)).inter_open_nonempty (O ∩ (fun p ↦ u⁻¹ * p) ⁻¹' O)
      (hO.inter (hO.preimage (by fun_prop))) ⟨u * o, hu, by simpa using ho⟩
  have h₃ := H.mul_mem (h ⟨hp₃, hp₁⟩) (H.inv_mem (h ⟨hp₄, hp₂⟩))
  simpa using h₃

/-- **Fourth step.** A Polish group with weak amalgamation has the small index property. If `H` is
not open, then we construct a tree of generic tuples. A node of length `m` has a group element `h`
and a generic `m`-tuple, and the two next nodes have tuples with one more element that are
conjugate, but the new element belongs to `H` for exactly one of them. Every branch has a limit, and
the limits of different branches belong to different cosets of `H`. -/
theorem WeakAmalgamation.isOpen_of_mk_quotient_lt (hG : WeakAmalgamation G) (H : Subgroup G)
    (hH : #(G ⧸ H) < 𝔠) : IsOpen (H : Set G) := by
  by_contra hopen
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable G
  have hmeets {C : Set G} (hC : C ∈ residual G) : ∃ y ∈ C, y ∈ H := by
    by_contra hcon
    push Not at hcon
    have h₁ : IsMeagre (H : Set G) := Filter.mem_of_superset hC fun y hy hyH ↦ hcon y hy hyH
    exact absurd hH (not_lt.mpr (H.continuum_le_mk_quotient_of_isMeagre h₁))
  have hmisses {C O : Set G} (hC : C ∈ residual G) (hO : IsOpen O) (hO' : O.Nonempty) :
      ∃ z ∈ C ∩ O, z ∉ H := by
    by_contra hcon
    push Not at hcon
    exact hopen (H.isOpen_of_residual_inter_subset hC hO hO' hcon)
  -- the nodes of the tree and the two next nodes
  let State (m : ℕ) := {s : G × (Fin m → G) // IsGenericTuple s.2}
  have step (m : ℕ) (s : State m) : ∃ (f : G) (next : Bool → State (m + 1)), ∀ b,
      dist s.1.1 (next b).1.1 ≤ 1 / 2 / 2 ^ m ∧
      (∀ i : Fin m, (next b).1.2 i.castSucc = s.1.2 i) ∧
      (∀ i : Fin m, (next b).1.1 * s.1.2 i * (next b).1.1⁻¹ = s.1.1 * s.1.2 i * s.1.1⁻¹) ∧
      (next b).1.1 * (next b).1.2 (Fin.last m) * (next b).1.1⁻¹ = f ∧
      ((next b).1.2 (Fin.last m) ∈ H ↔ b = false) := by
    obtain ⟨⟨h, x⟩, hx⟩ := s
    have hC := hG.eventually_isGenericTuple_snoc hx
    obtain ⟨y, hy, hyH⟩ := hmeets hC
    have hV : {k : G | dist h (h * k⁻¹) < 1 / 2 / 2 ^ m} ∈ 𝓝 1 := by
      have h₁ : Continuous fun k : G ↦ dist h (h * k⁻¹) := by fun_prop
      refine h₁.continuousAt.eventually (gt_mem_nhds ?_)
      simp only [inv_one, mul_one, dist_self]
      positivity
    obtain ⟨O, hO, hyO, hconj⟩ := IsGenericTuple.exists_conj hy hV
    have hsnoc : Continuous fun z : G ↦ (Fin.snoc x z : Fin (m + 1) → G) :=
      continuous_pi fun i ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · simp only [Fin.snoc_last]
          exact continuous_id
        · simp only [Fin.snoc_castSucc]
          exact continuous_const
    obtain ⟨z, ⟨hz, hzO⟩, hzH⟩ := hmisses hC (hO.preimage hsnoc) ⟨y, hyO⟩
    obtain ⟨k, hk, hkz⟩ := hconj _ hzO hz
    have hkx (i : Fin m) : k * x i * k⁻¹ = x i := by
      simpa [conjTuple] using congrFun hkz i.castSucc
    have hky : k * y * k⁻¹ = z := by simpa [conjTuple] using congrFun hkz (Fin.last m)
    refine ⟨h * y * h⁻¹, fun b ↦ cond b ⟨(h * k⁻¹, Fin.snoc x z), hz⟩ ⟨(h, Fin.snoc x y), hy⟩,
      fun b ↦ ?_⟩
    cases b with
    | false =>
      refine ⟨?_, by simp, by simp, by simp, by simp [hyH]⟩
      change dist h h ≤ _
      rw [dist_self]
      positivity
    | true =>
      refine ⟨le_of_lt hk, by simp, fun i ↦ ?_, ?_, by simp [hzH]⟩
      · change h * k⁻¹ * x i * (h * k⁻¹)⁻¹ = h * x i * h⁻¹
        conv_lhs => rw [← hkx i]
        group
      · change h * k⁻¹ * (Fin.snoc x z : Fin (m + 1) → G) (Fin.last m) * (h * k⁻¹)⁻¹ = _
        rw [Fin.snoc_last, ← hky]
        group
  choose F next hnext using step
  obtain ⟨x₀, hx₀⟩ : ∃ x : Fin 0 → G, IsGenericTuple x :=
    (dense_of_mem_residual (hG.eventually_isGenericTuple 0)).nonempty
  -- the nodes of a branch, and their limit
  let st (σ : ℕ → Bool) (m : ℕ) : State m :=
    Nat.rec ⟨(1, x₀), hx₀⟩ (fun m s ↦ next m s (σ m)) m
  have hst (σ : ℕ → Bool) (m : ℕ) := hnext m (st σ m) (σ m)
  have hlim (σ : ℕ → Bool) : ∃ l : G, Filter.Tendsto (fun m ↦ (st σ m).1.1) Filter.atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two fun m ↦ (hst σ m).1)
  choose l hl using hlim
  let e (σ : ℕ → Bool) (i : ℕ) : G := (st σ (i + 1)).1.2 (Fin.last i)
  have key (σ : ℕ → Bool) (i m : ℕ) (hm : i + 1 ≤ m) : (st σ m).1.2 ⟨i, hm⟩ = e σ i ∧
      (st σ m).1.1 * e σ i * (st σ m).1.1⁻¹ = F i (st σ i) := by
    induction m, hm using Nat.le_induction with
    | base => exact ⟨rfl, (hst σ i).2.2.2.1⟩
    | succ m hm ih =>
      refine ⟨((hst σ m).2.1 ⟨i, hm⟩).trans ih.1, ?_⟩
      have h₁ := (hst σ m).2.2.1 ⟨i, hm⟩
      rw [ih.1] at h₁
      exact h₁.trans ih.2
  have hle (σ : ℕ → Bool) (i : ℕ) : l σ * e σ i * (l σ)⁻¹ = F i (st σ i) := by
    refine tendsto_nhds_unique (((hl σ).mul_const (e σ i)).mul (hl σ).inv) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (i + 1)] with m hm using (key σ i m hm).2.symm
  have hagree (σ τ : ℕ → Bool) (m : ℕ) (h : ∀ i < m, σ i = τ i) : st σ m = st τ m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change next m (st σ m) (σ m) = next m (st τ m) (τ m)
      rw [ih fun i hi ↦ h i (by omega), h m (by omega)]
  -- different branches give different cosets
  have hinj : Function.Injective fun σ : ℕ → Bool ↦ (l σ : G ⧸ H) := by
    intro σ τ h
    by_contra hne
    have hex : ∃ m, σ m ≠ τ m := Function.ne_iff.mp hne
    classical
    let m := Nat.find hex
    have h₁ : st σ m = st τ m :=
      hagree σ τ m fun i hi ↦ by simpa using Nat.find_min hex hi
    have h₂ : (l σ)⁻¹ * l τ ∈ H := QuotientGroup.eq.mp h
    have h₃ : e τ m = ((l σ)⁻¹ * l τ)⁻¹ * e σ m * ((l σ)⁻¹ * l τ) := by
      have h₄ := (hle σ m).trans ((congrArg (F m) h₁).trans (hle τ m).symm)
      calc e τ m = (l τ)⁻¹ * (l τ * e τ m * (l τ)⁻¹) * l τ := by group
        _ = _ := by rw [← h₄]; group
    have h₄ : e τ m ∈ H ↔ e σ m ∈ H := by
      rw [h₃, H.mul_mem_cancel_right h₂, H.mul_mem_cancel_left (H.inv_mem h₂)]
    have h₅ : τ m = false ↔ σ m = false :=
      (hst τ m).2.2.2.2.symm.trans (h₄.trans (hst σ m).2.2.2.2)
    refine Nat.find_spec hex ?_
    change σ m = τ m
    cases hσ : σ m <;> cases hτ : τ m <;> simp_all
  have h₁ := Cardinal.lift_mk_le_lift_mk_of_injective hinj
  exact absurd hH (not_lt.mpr (by simpa using h₁))

end Polish
