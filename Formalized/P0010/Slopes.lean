module

public import Formalized.P0010.Germ
import Formalized.Common.Generic.Nhds
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Order.DenselyOrdered
import PaperLib.ModelTheory.OMinimality.Closure.Pregeometry

/-!
# Every definable endomorphism has a slope

Let `V` be the strongly minimal group that is interpretable in `M` and contains an infinitesimal
neighbourhood of `0` in `K^d` by the homomorphism `γ` (`P0010.BigPair.GermGroup`). For every
endomorphism `ψ` of `V` that is definable in `M` there is exactly one matrix `A` with entries in `K`
such that `ψ (γ (s ξ)) = γ (s A ξ)` for every vector `ξ` and all sufficiently small `s > 0`
(`P0010.BigPair.GermGroup.exists_slope`).

The file also contains two facts on an o-minimal expansion `K` of an ordered field: a definable
function that is additive near `0` on the positive half line is linear near `0`
(`P0010.exists_eventually_eq_mul`), and a definable infinite subgroup of the additive group of `K`
is the whole group (`P0010.addSubgroup_eq_top`).

## The proof

Let `ξ` be a vector. The function `(s, n) ↦ ψ (γ (s ξ)) * γ n` depends on `d + 1` parameters from
`K`. An element of `V` is determined, up to finitely many possibilities, by an element of the sort
`Y` and so by the `d` coordinates of an element of `M`. So the function has an infinite fibre. Since
`γ` is injective, the fibre is the graph of a function `s ↦ n(s)`, and its domain is infinite and
definable, so it contains an interval. If `s` and `s + σ` belong to this interval, then
`ψ (γ (σ ξ)) = γ (n(s) - n(s + σ))`. Hence for all small `σ > 0` the element `ψ (γ (σ ξ))` is equal
to `γ (f σ)` for a definable additive function `f`, and `f` is linear.
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace

universe u v u' v' w

namespace P0010

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ} {BP : BigPair L K κ L' M d}

/-- A definable function `g` with `g (s + t) = g s + g t` for all positive `s`, `t` with `s + t < η`
is of the form `s ↦ c * s` for all sufficiently small `s > 0`. -/
theorem exists_eventually_eq_mul {g : K → K} (hg : L.DefinableOver (Set.univ : Set K) g) {η : K}
    (hη : 0 < η) (hadd : ∀ s, 0 < s → ∀ t, 0 < t → s + t < η → g (s + t) = g s + g t) :
    ∃ c, ∀ᶠ s in 𝓝[>] (0 : K), g s = c * s := by
  have hu : ∀ a : K, a ∈ L.dcl K Set.univ := fun a => (L.dcl K).le_closure _ (mem_univ a)
  -- the function `g` agrees with `s ↦ c * s` at `η / 2`, and so at the infinitely many points
  -- `η / 2 / 2 ^ j`; hence it agrees with this function on an interval
  obtain ⟨c, hc⟩ : ∃ c, g (η / 2) = c * (η / 2) := ⟨g (η / 2) / (η / 2), by field_simp⟩
  have hZ : L.DefinableOver (Set.univ : Set K) fun s : K => (0 < s ∧ s < η) ∧ g s = c * s := by
    have h₁ := hu η
    have h₂ := hu c
    fun_prop (disch := assumption)
  have hinf : {s : K | (0 < s ∧ s < η) ∧ g s = c * s}.Infinite := by
    refine infinite_of_injective_forall_mem (f := fun j : ℕ => η / 2 / 2 ^ j) ?_ fun j => ?_
    · intro i j h
      have h₁ : (2 : K) ^ j = 2 ^ i := mul_left_cancel₀ (half_pos hη).ne'
        ((div_eq_div_iff (by positivity) (by positivity)).1 h)
      exact (pow_right_injective₀ (by norm_num) (by norm_num) h₁).symm
    · induction j with
      | zero => exact ⟨⟨by positivity, by simpa using half_lt_self hη⟩, by simpa using hc⟩
      | succ j ih =>
        obtain ⟨⟨h₁, h₂⟩, h₃⟩ := ih
        have h₄ : η / 2 / 2 ^ (j + 1) + η / 2 / 2 ^ (j + 1) = η / 2 / 2 ^ j := by
          rw [pow_succ]; field_simp; norm_num
        have h₅ : 0 < η / 2 / 2 ^ (j + 1) := by positivity
        have h₆ := hadd _ h₅ _ h₅ (h₄ ▸ h₂)
        refine ⟨⟨h₅, by linarith⟩, ?_⟩
        rw [h₄, h₃, ← h₄] at h₆
        linarith
  obtain ⟨a, b, hab, hsub⟩ := (definableOver_iff_definable₁.1
    hZ).isFiniteUnionOfPointsAndIntervals.infinite_iff_exists_Ioo_subset.1 hinf
  -- a small `s` is the difference of two points of the interval
  refine ⟨c, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hab)] with s hs
  obtain ⟨t, ht₁, ht₂⟩ := exists_between (show a < b - s by linarith [hs.2])
  have h₁ := hsub (show t ∈ Ioo a b from ⟨ht₁, by linarith [hs.1]⟩)
  have h₂ := hsub (show t + s ∈ Ioo a b from ⟨by linarith [hs.1], by linarith⟩)
  have h₃ := hadd t h₁.1.1 s hs.1 h₂.1.2
  rw [h₁.2, h₂.2] at h₃
  linarith

omit [TopologicalSpace K] [OrderTopology K] in
/-- An infinite definable subgroup of the additive group of `K` is equal to `K`. -/
theorem addSubgroup_eq_top (H : AddSubgroup K)
    (hH : L.IsDefinableSetOver (Set.univ : Set K) (H : Set K)) (h : (H : Set K).Infinite) :
    H = ⊤ := by
  -- the group contains an interval, and hence a neighbourhood of `0`
  obtain ⟨a, b, hab, hsub⟩ := (isDefinableSetOver_iff_definable₁.1
    hH).isFiniteUnionOfPointsAndIntervals.infinite_iff_exists_Ioo_subset.1 h
  have hε : ∀ x, |x| < b - a → x ∈ H := fun x hx => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
    obtain ⟨t, ht₁, ht₂⟩ := exists_between (show max a (a - x) < min b (b - x) from
      max_lt (lt_min hab (by linarith)) (lt_min (by linarith) (by linarith)))
    rw [max_lt_iff] at ht₁
    rw [lt_min_iff] at ht₂
    have h₃ : t + x ∈ H := hsub ⟨by linarith, by linarith⟩
    simpa using H.sub_mem h₃ (hsub ⟨ht₁.1, ht₂.1⟩)
  -- it is enough to look at positive elements
  suffices key : ∀ x, 0 ≤ x → x ∈ H from (AddSubgroup.eq_top_iff' H).2 fun x =>
    (le_total 0 x).elim (key x) fun hx => by simpa using H.neg_mem (key (-x) (neg_nonneg.2 hx))
  by_contra! hne
  obtain ⟨x, hx, hxH⟩ := hne
  -- let `s` be the supremum of all `t` such that `H` contains the interval from `0` to `t`
  obtain ⟨s, hs⟩ := exists_isLUB_of_definable₁ (L := L)
    (S := {t : K | ∀ y : K, 0 ≤ y → y ≤ t → y ∈ (H : Set K)})
    (definableOver_iff_definable₁.1 (by fun_prop (disch := assumption)))
    ⟨0, fun y h₁ h₂ => le_antisymm h₂ h₁ ▸ H.zero_mem⟩
    ⟨x, fun t ht => le_of_not_ge fun h => hxH (ht x hx h)⟩
  obtain ⟨t, ht, hst⟩ := (lt_isLUB_iff hs).1 (show s - (b - a) / 2 < s by linarith)
  have h₁ : t + (b - a) / 2 ≤ s := hs.1 fun y h₁ h₂ => by
    rcases le_total y t with h₃ | h₃
    · exact ht y h₁ h₃
    · by_cases h₄ : 0 ≤ t
      · have h₅ : y - t ∈ H := hε _ (abs_lt.2 ⟨by linarith, by linarith⟩)
        simpa using H.add_mem h₅ (ht t h₄ le_rfl)
      · exact hε _ (abs_lt.2 ⟨by linarith, by linarith⟩)
  linarith

namespace BigPair

namespace GermGroup

variable {G : BP.LabelGroup} {F : Frame G} (Γ : GermGroup F)

/-- Let `ψ` be a definable endomorphism of `V`. The function `(s, n) ↦ ψ (γ (s ξ)) * γ n` on a small
box has an infinite fibre: it depends on `d + 1` parameters, and its values are determined by the
`d` coordinates of an element of `M`, up to finitely many possibilities. -/
private theorem exists_infinite_fibre {ψ : Γ.V →* Γ.V} (hψ : Γ.interp.DefinableHom ψ)
    (ξ : Fin d → K) {η δ : K} (hη : 0 < η) (hδ : 0 < δ)
    (h₁ : ∀ s, 0 < s → s < η → s • ξ ∈ mon L Γ.D₃ (0 : Fin d → K))
    (h₂ : ∀ n : Fin d → K, (∀ i, |n i| < δ) → n ∈ mon L Γ.D₃ (0 : Fin d → K)) :
    ∃ g, {z : K × (Fin d → K) | ((0 < z.1 ∧ z.1 < η) ∧ ∀ i, |z.2 i| < δ) ∧
      ψ (Γ.γ (z.1 • ξ)) * Γ.γ z.2 = g}.Infinite := by
  by_contra! H
  let W : Set (K × (Fin d → K)) := {z | (0 < z.1 ∧ z.1 < η) ∧ ∀ i, |z.2 i| < δ}
  let Φ : K × (Fin d → K) → Γ.V := fun z => ψ (Γ.γ (z.1 • ξ)) * Γ.γ z.2
  have hfib : ∀ S : Set Γ.V, S.Finite → {z ∈ W | Φ z ∈ S}.Finite := fun S hS =>
    (hS.biUnion fun g _ => H g).subset fun z hz => mem_biUnion hz.2 ⟨hz.1, rfl⟩
  -- choose more elements `y i` of `Y` than there are exceptions; so every `g` relates one of them
  -- to some element
  have _ : Infinite F.Y := F.stronglyMinimal.1
  obtain ⟨y, hy, hy'⟩ := (encard_gt_iff_exists_fin (k := Γ.k₀)).1 (by
    rw [(frequently_cofinite_iff_infinite.1 Γ.rel_finite.frequently).encard_eq]
    simp)
  have hrel : ∀ g, ∃ i y', Γ.rel g (y i) y' := fun g => by
    by_contra! h
    exact encard_gt_iff_exists_fin.2 ⟨y, hy, fun i => by simpa using h i⟩ (Γ.rel_total g)
  have hgfin : ∀ i y', {g | Γ.rel g (y i) y'}.Finite := fun i y' =>
    finite_of_encard_le_coe ((hy' i).2 y')
  -- only finitely many `g` relate one of the `y i` to an element that is not the class of an
  -- element of `X`
  let S₀ : Set Γ.V := {g | ∃ i, ∃ y' ∉ F.cls '' F.X, Γ.rel g (y i) y'}
  have hS₀ : S₀.Finite := by
    have h : {y' | ¬ y' ∈ F.cls '' F.X}.Finite := F.eventually_mem_image
    refine (finite_iUnion fun i => h.biUnion fun y' _ => hgfin i y').subset ?_
    rintro g ⟨i, y', hy', hg⟩
    exact mem_iUnion.2 ⟨i, mem_biUnion hy' hg⟩
  -- the other ones are determined by an element `m` of `M`, up to finitely many possibilities
  have hSm : ∀ m, {g | ∃ i, ∃ u : Fin 2 → M, (u ∈ F.X ∧ u 0 = m) ∧
      Γ.rel g (y i) (F.cls u)}.Finite := fun m => by
    refine (finite_iUnion fun i => (finite_of_encard_le_coe (F.fibre m)).biUnion fun u _ =>
      hgfin i (F.cls u)).subset ?_
    rintro g ⟨i, u, hu, hg⟩
    exact mem_iUnion.2 ⟨i, mem_biUnion hu hg⟩
  -- the condition on `(g, h)` that `ψ g * h` is one of these elements is definable over `m` and
  -- finitely many parameters that do not depend on `m`
  let π := Γ.interp.toSort Γ.isOver
  let _ := π.plotSpace
  let T : M → Set (Γ.V × Γ.V) := fun m => {p | ∃ i, ∃ u : Fin 2 → M, (u ∈ F.X ∧ u 0 = m) ∧
    Γ.rel (ψ p.1 * p.2) (y i) (F.cls u)}
  obtain ⟨A₀, hA₀, hT⟩ : ∃ A₀ : Set M, A₀.Finite ∧
      ∀ m, L'.IsDefinableSetOver (Γ.A₃ ∪ (A₀ ∪ {m})) (T m) := by
    let _ := F.sort.plotSpace
    choose w hw using fun i => F.sort.surjective (y i)
    obtain ⟨A₁, hA₁, hψ₁⟩ := π.exists_finite_isDefinableSetOver (E := {p | ψ p.1 = p.2})
      (π.definableOver_eq (((InterpGroup.definableHom_iff Γ.isOver).1 hψ).comp .fst) .snd)
    refine ⟨A₁ ∪ ⋃ i, range (w i), hA₁.union (finite_iUnion fun i => finite_range _), fun m => ?_⟩
    set A := Γ.A₃ ∪ ((A₁ ∪ ⋃ i, range (w i)) ∪ {m})
    have hle := (L'.dcl M).le_closure A
    have hA₃ : Γ.A₃ ⊆ A := subset_union_left
    have hA : F.A ⊆ A := Γ.A_subset.trans hA₃
    have hψ' : L'.DefinableOver A ψ := π.definableOver_of_graph hA₃ (DefinableOver.mono hψ₁
      (union_subset_union_right _ (subset_union_left.trans subset_union_left)))
    have hy : ∀ i, L'.DefinableOver A fun _ : (Γ.V × Γ.V) × (Fin 2 → M) => y i := fun i => by
      rw [← hw i]
      exact (F.sort.definableOver_proj hA).comp (.const_tuple fun k =>
        hle (.inr (.inl (.inr (mem_iUnion.2 ⟨i, k, rfl⟩)))))
    have hm : m ∈ L'.dcl M A := hle (.inr (.inr rfl))
    refine .exists_finite fun i => .exists_tuple (.and (.and
      ((F.definable_X.mono hA).comp .snd) (by fun_prop (disch := assumption))) ?_)
    exact (Γ.definableOver_rel.mono hA₃).comp
      (((hy i).prodMk ((F.definableOver_cls.mono hA).comp .snd)).prodMk
        ((Γ.isOver.definableOver_mul.mono hA₃).comp ((hψ'.comp (by fun_prop)).prodMk
          (by fun_prop))))
  -- choose a generic element `z = (s, n)` of the box
  let D' : Set K := Γ.D₃ ∪ BP.crds A₀ ∪ (crd ξ ∪ ({η, δ} ∪ ⋃ z ∈ {z ∈ W | Φ z ∈ S₀}, crd z))
  have hD' : #D' < κ := BP.big.mk_union_lt (BP.big.mk_union_lt Γ.small (BP.big.mk_lt_of_finite
    (finite_crds hA₀))) (BP.big.mk_lt_of_finite ((finite_crd ξ).union ((toFinite _).union
      ((hfib S₀ hS₀).biUnion fun z _ => finite_crd z))))
  have hWo : IsOpen W := by
    have h₃ : W = ({z | 0 < z.1} ∩ {z | z.1 < η}) ∩ ⋂ i, {z | |z.2 i| < δ} := by
      ext z; simp [W]
    rw [h₃]
    exact ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter (isOpen_iInter_of_finite fun i =>
        isOpen_lt ((continuous_apply i).comp continuous_snd).abs continuous_const)
  obtain ⟨z, hzW, hz⟩ := BP.big.exists_isGen hD' hWo
    ⟨(η / 2, 0), ⟨half_pos hη, half_lt_self hη⟩, fun i => by simpa using hδ⟩
  have hzS : Φ z ∉ S₀ := fun h => by
    refine isGen_self_iff.1 (isGen_prod_iff.1 hz).1 ((L.dcl K).le_closure _ (.inr (.inr (.inr
      (mem_biUnion (x := z) ⟨hzW, h⟩ ?_)))))
    exact mem_range_self (f := coord K z) (Sum.inl ())
  obtain ⟨i, y', hy'⟩ := hrel (Φ z)
  obtain ⟨u, hu, rfl⟩ : y' ∈ F.cls '' F.X := by
    by_contra h
    exact hzS ⟨i, y', h, hy'⟩
  -- the pair `(s, n)` belongs to a finite set that is definable over the coordinates of `m = u 0`
  have h₃ : crd z ⊆ L.dcl K (D' ∪ crd (BP.emb (u 0))) := by
    have hle := (L.dcl K).le_closure (D' ∪ crd (BP.emb (u 0)))
    have hD₃ : Γ.D₃ ∪ BP.crds A₀ ⊆ D' ∪ crd (BP.emb (u 0)) :=
      subset_union_left.trans subset_union_left
    obtain ⟨P, hP, hPT⟩ := Γ.exists_definableOver_γ (D := D' ∪ crd (BP.emb (u 0)))
      subset_union_left (by
        rw [crds_union, crds_union, crds_singleton]
        exact union_subset (Γ.crds_A₃.trans ((L.dcl K).monotone (subset_union_left.trans hD₃)))
          (union_subset ((subset_union_right.trans hD₃).trans hle) (subset_union_right.trans hle)))
      ((subset_union_left.trans hD₃).trans hle) (hT (u 0))
    refine crd_subset_of_finite (S := {z' | z' ∈ W ∧ P (z'.1 • ξ, z'.2)}) ?_
      ((hfib _ (hSm (u 0))).subset ?_) ⟨hzW, (hPT _ (h₁ _ hzW.1.1 hzW.1.2) _
        (h₂ _ hzW.2)).2 ⟨i, u, ⟨hu, rfl⟩, hy'⟩⟩
    · have h₄ : ∀ i, ξ i ∈ L.dcl K (D' ∪ crd (BP.emb (u 0))) := fun i =>
        hle (.inl (.inr (.inl (mem_range_self (f := coord K ξ) i))))
      have h₅ : η ∈ L.dcl K (D' ∪ crd (BP.emb (u 0))) :=
        hle (.inl (.inr (.inr (.inl (.inl rfl)))))
      have h₆ : δ ∈ L.dcl K (D' ∪ crd (BP.emb (u 0))) :=
        hle (.inl (.inr (.inr (.inl (.inr rfl)))))
      exact .and (by fun_prop (disch := assumption)) (hP.comp
        (g := fun z' : K × (Fin d → K) => (z'.1 • ξ, z'.2)) (by fun_prop (disch := assumption)))
    · rintro z' ⟨hz', h⟩
      exact ⟨hz', (hPT _ (h₁ _ hz'.1.1 hz'.1.2) _ (h₂ _ hz'.2)).1 h⟩
  -- this contradicts the dimensions
  have h₄ : dim L D' z ≤ dim L D' (BP.emb (u 0)) :=
    isPregeometry_dcl.rk_mono (finite_crd _) h₃
  have h₅ := dim_le_card (L := L) (D := D') (BP.emb (u 0))
  have h₆ := isGen_iff_dim.1 hz
  rw [show Fintype.card (Idx K (K × (Fin d → K))) = Fintype.card (Idx K K) +
    Fintype.card (Idx K (Fin d → K)) from Fintype.card_sum,
    show Fintype.card (Idx K K) = 1 from Fintype.card_unit] at h₆
  omega

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOMinimal K] [DefinableField L K] in
/-- For infinitesimal elements `n₁`, `n₂` the condition `ψ (γ n₁) * γ n₂ = g` is definable
in `K`. -/
private theorem exists_definableOver_mul_eq {ψ : Γ.V →* Γ.V} (hψ : Γ.interp.DefinableHom ψ)
    (g : Γ.V) : ∃ T : (Fin d → K) × (Fin d → K) → Prop, L.DefinableOver (Set.univ : Set K) T ∧
      ∀ n₁ ∈ mon L Γ.D₃ (0 : Fin d → K), ∀ n₂ ∈ mon L Γ.D₃ (0 : Fin d → K),
        T (n₁, n₂) ↔ ψ (Γ.γ n₁) * Γ.γ n₂ = g := by
  let π := Γ.interp.toSort Γ.isOver
  let _ := π.plotSpace
  have hu : ∀ D : Set K, D ⊆ L.dcl K Set.univ := fun D =>
    (subset_univ D).trans ((L.dcl K).le_closure _)
  exact Γ.exists_definableOver_γ (E := {p | ψ p.1 * p.2 = g}) (subset_univ _) (hu _) (hu _)
    (π.definableOver_eq ((Γ.isOver.definableOver_mul.mono (subset_univ _)).comp
      ((((InterpGroup.definableHom_iff Γ.isOver).1 hψ).comp .fst).prodMk .snd))
        (π.definableOver_const g))

/-- For every vector `ξ` there is a vector `ξ'` such that `ψ (γ (s ξ)) = γ (s ξ')` for all
sufficiently small `s > 0`. -/
private theorem exists_slope_vector {ψ : Γ.V →* Γ.V} (hψ : Γ.interp.DefinableHom ψ)
    (ξ : Fin d → K) :
    ∃ ξ' : Fin d → K, ∀ᶠ s in 𝓝[>] (0 : K), ψ (Γ.γ (s • ξ)) = Γ.γ (s • ξ') := by
  have hu : ∀ a : K, a ∈ L.dcl K Set.univ := fun a => (L.dcl K).le_closure _ (mem_univ a)
  -- choose an interval and a box in the infinitesimal neighbourhood
  obtain ⟨η, hη, h₁⟩ := eventually_nhdsGT_zero_iff.1 (Γ.eventually_smul_mem_mon ξ)
  obtain ⟨δ, hδ, h₂⟩ : ∃ δ > (0 : K), ∀ n : Fin d → K, (∀ i, |n i| < δ + δ) →
      n ∈ mon L Γ.D₃ (0 : Fin d → K) := by
    obtain ⟨δ, hδ, h⟩ := (mem_nhds_iff_exists_box (K := K)).1
      ((BP.big.isOpen_mon Γ.small 0).mem_nhds (mem_mon_self (0 : Fin d → K)))
    refine ⟨δ / 2, half_pos hδ, fun n hn => h n fun i => ?_⟩
    rw [sub_zero, ← add_halves δ]
    exact hn i
  have h₂' : ∀ n : Fin d → K, (∀ i, |n i| < δ) → n ∈ mon L Γ.D₃ (0 : Fin d → K) :=
    fun n hn => h₂ n fun i => (hn i).trans (by linarith)
  -- the projection of the infinite fibre contains an interval
  obtain ⟨g, hg⟩ := Γ.exists_infinite_fibre hψ ξ hη hδ h₁ h₂'
  obtain ⟨T, hT, hTg⟩ := Γ.exists_definableOver_mul_eq hψ g
  have hS : L.DefinableOver (Set.univ : Set K) fun s : K => (0 < s ∧ s < η) ∧
      ∃ n : Fin d → K, (∀ i, |n i| < δ) ∧ T (s • ξ, n) := by
    have h₃ := hu η
    have h₄ := hu δ
    have h₅ : ∀ i, ξ i ∈ L.dcl K Set.univ := fun i => hu _
    refine .and (by fun_prop (disch := assumption))
      (.exists_tuple (.and (by fun_prop (disch := assumption)) ?_))
    exact hT.comp (g := fun x : K × (Fin d → K) => (x.1 • ξ, x.2))
      (by fun_prop (disch := assumption))
  have hinf : {s : K | (0 < s ∧ s < η) ∧
      ∃ n : Fin d → K, (∀ i, |n i| < δ) ∧ T (s • ξ, n)}.Infinite := by
    refine (hg.image (f := Prod.fst) ?_).mono ?_
    · rintro ⟨s, n⟩ ⟨⟨hs, hn⟩, h⟩ ⟨s', n'⟩ ⟨⟨hs', hn'⟩, h'⟩ (rfl : s = s')
      exact Prod.ext rfl (Γ.γ_inj (h₂' n hn) (h₂' n' hn') (mul_left_cancel (h.trans h'.symm)))
    · rintro _ ⟨⟨s, n⟩, ⟨⟨hs, hn⟩, h⟩, rfl⟩
      exact ⟨hs, n, hn, (hTg _ (h₁ s hs.1 hs.2) _ (h₂' n hn)).2 h⟩
  obtain ⟨a, b, hab, hsub⟩ := (definableOver_iff_definable₁.1
    hS).isFiniteUnionOfPointsAndIntervals.infinite_iff_exists_Ioo_subset.1 hinf
  -- so `ψ (γ (σ ξ))` belongs to the image of `γ` for all small `σ`
  have hm : ∀ σ, 0 < σ ∧ σ < b - a → ∃ m : Fin d → K, (∀ i, |m i| < δ + δ) ∧ σ < η ∧
      ψ (Γ.γ (σ • ξ)) = Γ.γ m := by
    rintro σ ⟨h₃, h₄⟩
    obtain ⟨t, ht₁, ht₂⟩ := exists_between (show a < b - σ by linarith)
    obtain ⟨⟨ht₃, ht₄⟩, n, hn, hT₁⟩ := hsub (show t ∈ Ioo a b from ⟨ht₁, by linarith⟩)
    obtain ⟨⟨ht₅, ht₆⟩, n', hn', hT₂⟩ :=
      hsub (show t + σ ∈ Ioo a b from ⟨by linarith, by linarith⟩)
    have h₅ : σ < η := by linarith
    refine ⟨n - n', fun i => (abs_sub _ _).trans_lt (add_lt_add (hn i) (hn' i)), h₅, ?_⟩
    rw [hTg _ (h₁ t ht₃ ht₄) _ (h₂' n hn)] at hT₁
    rw [hTg _ (h₁ _ ht₅ ht₆) _ (h₂' n' hn'), add_smul,
      Γ.γ_add _ (h₁ t ht₃ ht₄) _ (h₁ σ h₃ h₅), map_mul] at hT₂
    rw [sub_eq_add_neg, Γ.γ_add _ (h₂' n hn) _ (neg_mem_mon (h₂' n' hn')),
      Γ.γ_neg (h₂' n' hn'), eq_mul_inv_iff_mul_eq]
    refine mul_left_cancel (a := ψ (Γ.γ (t • ξ))) ?_
    rw [← mul_assoc, hT₂, hT₁]
  choose! f hf₁ hf₂ hf₃ using hm
  -- the function `f` is definable
  obtain ⟨T₁, hT₁, hT₁'⟩ := Γ.exists_definableOver_mul_eq hψ 1
  have hfd : ∀ i, L.DefinableOver (Set.univ : Set K)
      fun σ => if 0 < σ ∧ σ < b - a then f σ i else 0 := fun i => by
    refine .of_graph ?_
    have h₃ : L.DefinableOver (Set.univ : Set K) fun p : K × K =>
        ((0 < p.1 ∧ p.1 < b - a) ∧ ∃ m : Fin d → K, ((∀ j, |m j| < δ + δ) ∧ m i = p.2) ∧
          T₁ (p.1 • ξ, -m)) ∨ (¬ (0 < p.1 ∧ p.1 < b - a) ∧ 0 = p.2) := by
      have h₄ := hu (b - a)
      have h₅ := hu (δ + δ)
      have h₆ : ∀ i, ξ i ∈ L.dcl K Set.univ := fun i => hu _
      refine .or (.and (by fun_prop (disch := assumption))
        (.exists_tuple (.and (by fun_prop (disch := assumption)) ?_)))
        (by fun_prop (disch := assumption))
      have h₇ : L.DefinableOver (Set.univ : Set K) fun x : (K × K) × (Fin d → K) => -x.2 :=
        .pi fun j => show L.DefinableOver _ fun x : (K × K) × (Fin d → K) => -x.2 j by fun_prop
      exact hT₁.comp (g := fun x : (K × K) × (Fin d → K) => (x.1.1 • ξ, -x.2))
        (.prodMk (by fun_prop (disch := assumption)) h₇)
    refine (congrArg (L.DefinableOver _) (funext fun p => propext ?_)).mp h₃
    by_cases hp : 0 < p.1 ∧ p.1 < b - a
    · have h₄ : ∀ m : Fin d → K, (∀ j, |m j| < δ + δ) → (T₁ (p.1 • ξ, -m) ↔ f p.1 = m) := by
        intro m hm
        rw [hT₁' _ (h₁ _ hp.1 (hf₂ _ hp)) _ (neg_mem_mon (h₂ m hm)), Γ.γ_neg (h₂ m hm),
          mul_inv_eq_one, hf₃ _ hp]
        exact ⟨fun h => Γ.γ_inj (h₂ _ (hf₁ _ hp)) (h₂ m hm) h, fun h => h ▸ rfl⟩
      simp only [hp, and_self, true_and, not_true_eq_false, false_and, or_false, ite_true]
      constructor
      · rintro ⟨m, ⟨hm, hmi⟩, hT₂⟩
        rw [(h₄ m hm).1 hT₂, hmi]
      · exact fun h => ⟨f p.1, ⟨hf₁ _ hp, h⟩, (h₄ _ (hf₁ _ hp)).2 rfl⟩
    · simp only [hp, false_and, not_false_eq_true, true_and, false_or, ite_false]
  -- the function `f` is additive, and so it is linear
  have hadd : ∀ i s, 0 < s → ∀ t, 0 < t → s + t < b - a →
      (if 0 < s + t ∧ s + t < b - a then f (s + t) i else 0) =
        (if 0 < s ∧ s < b - a then f s i else 0) + if 0 < t ∧ t < b - a then f t i else 0 := by
    intro i s hs t ht hst
    have hs' : 0 < s ∧ s < b - a := ⟨hs, by linarith⟩
    have ht' : 0 < t ∧ t < b - a := ⟨ht, by linarith⟩
    have hst' : 0 < s + t ∧ s + t < b - a := ⟨by linarith, hst⟩
    rw [ite_eq_left hs', ite_eq_left ht', ite_eq_left hst']
    have h₃ : f s + f t ∈ mon L Γ.D₃ (0 : Fin d → K) := by
      simpa using add_mem_mon (h₂ _ (hf₁ _ hs')) (h₂ _ (hf₁ _ ht'))
    refine congrFun (Γ.γ_inj (h₂ _ (hf₁ _ hst')) h₃ ?_) i
    rw [← hf₃ _ hst', add_smul, Γ.γ_add _ (h₁ s hs (hf₂ _ hs')) _ (h₁ t ht (hf₂ _ ht')), map_mul,
      hf₃ _ hs', hf₃ _ ht', Γ.γ_add _ (h₂ _ (hf₁ _ hs')) _ (h₂ _ (hf₁ _ ht'))]
  choose c hc using fun i => exists_eventually_eq_mul (hfd i) (sub_pos.2 hab) (hadd i)
  refine ⟨c, ?_⟩
  filter_upwards [eventually_all.2 hc, Ioo_mem_nhdsGT (sub_pos.2 hab)] with s hs hs'
  rw [hf₃ s hs']
  congr 1
  ext i
  have h₃ := hs i
  rw [ite_eq_left (show 0 < s ∧ s < b - a from hs')] at h₃
  rw [h₃, Pi.smul_apply, smul_eq_mul, mul_comm]

omit [L.IsOMinimal K] [DefinableField L K] in
/-- The slope of `ψ` along a vector is unique. -/
private theorem slope_unique {ψ : Γ.V →* Γ.V} {ξ ξ₁ ξ₂ : Fin d → K}
    (h₁ : ∀ᶠ s in 𝓝[>] (0 : K), ψ (Γ.γ (s • ξ)) = Γ.γ (s • ξ₁))
    (h₂ : ∀ᶠ s in 𝓝[>] (0 : K), ψ (Γ.γ (s • ξ)) = Γ.γ (s • ξ₂)) : ξ₁ = ξ₂ := by
  obtain ⟨s, ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, hs⟩ := ((((h₁.and h₂).and
    (Γ.eventually_smul_mem_mon ξ₁)).and (Γ.eventually_smul_mem_mon ξ₂)).and
      self_mem_nhdsWithin).exists
  exact smul_right_injective _ (ne_of_gt hs) (Γ.γ_inj h₃ h₄ (h₁.symm.trans h₂))

omit [L.IsOMinimal K] [DefinableField L K] in
/-- The slope of `ψ` is additive. -/
private theorem slope_add {ψ : Γ.V →* Γ.V} {ξ₁ ξ₂ ξ₁' ξ₂' : Fin d → K}
    (h₁ : ∀ᶠ s in 𝓝[>] (0 : K), ψ (Γ.γ (s • ξ₁)) = Γ.γ (s • ξ₁'))
    (h₂ : ∀ᶠ s in 𝓝[>] (0 : K), ψ (Γ.γ (s • ξ₂)) = Γ.γ (s • ξ₂')) :
    ∀ᶠ s in 𝓝[>] (0 : K), ψ (Γ.γ (s • (ξ₁ + ξ₂))) = Γ.γ (s • (ξ₁' + ξ₂')) := by
  filter_upwards [h₁, h₂, Γ.eventually_smul_mem_mon ξ₁, Γ.eventually_smul_mem_mon ξ₂,
    Γ.eventually_smul_mem_mon ξ₁', Γ.eventually_smul_mem_mon ξ₂'] with s h₁ h₂ h₃ h₄ h₅ h₆
  rw [smul_add, smul_add, Γ.γ_add _ h₃ _ h₄, Γ.γ_add _ h₅ _ h₆, map_mul, h₁, h₂]

omit [L.IsOMinimal K] [DefinableField L K] in
/-- The slope of `ψ` is homogeneous. -/
private theorem slope_smul {ψ : Γ.V →* Γ.V} {ξ ξ' : Fin d → K}
    (h : ∀ᶠ s in 𝓝[>] (0 : K), ψ (Γ.γ (s • ξ)) = Γ.γ (s • ξ')) (r : K) :
    ∀ᶠ s in 𝓝[>] (0 : K), ψ (Γ.γ (s • (r • ξ))) = Γ.γ (s • (r • ξ')) := by
  -- for `r > 0` replace `s` by `s * r`
  have hpos : ∀ r : K, 0 < r →
      ∀ᶠ s in 𝓝[>] (0 : K), ψ (Γ.γ (s • (r • ξ))) = Γ.γ (s • (r • ξ')) := fun r hr => by
    obtain ⟨η, hη, h₁⟩ := eventually_nhdsGT_zero_iff.1 h
    refine eventually_nhdsGT_zero_iff.2 ⟨η / r, div_pos hη hr, fun s hs hs' => ?_⟩
    simpa only [mul_smul] using h₁ (s * r) (mul_pos hs hr) ((lt_div_iff₀ hr).1 hs')
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · filter_upwards [hpos (-r) (neg_pos.2 hr), Γ.eventually_smul_mem_mon (-r • ξ),
      Γ.eventually_smul_mem_mon (-r • ξ')] with s h₁ h₂ h₃
    have h₄ : ∀ ζ : Fin d → K, s • (r • ζ) = -(s • (-r • ζ)) := fun ζ => by simp
    rw [h₄, h₄, Γ.γ_neg h₂, Γ.γ_neg h₃, map_inv, h₁]
  · simp [Γ.γ_zero]
  · exact hpos r hr

end GermGroup

end BigPair

/-- Every definable endomorphism `ψ` of the group `V` has a slope: there is exactly one matrix `A`
such that for every vector `ξ` we have `ψ (γ (s ξ)) = γ (s A ξ)` for all sufficiently small
`s > 0`. -/
theorem BigPair.GermGroup.exists_slope {G : BP.LabelGroup} {F : Frame G} (Γ : GermGroup F)
    {ψ : Γ.V →* Γ.V} (hψ : Γ.interp.DefinableHom ψ) :
    ∃! A : Matrix (Fin d) (Fin d) K, ∀ ξ : Fin d → K,
      ∀ᶠ s in 𝓝[>] (0 : K), ψ (Γ.γ (s • ξ)) = Γ.γ (s • A.mulVec ξ) := by
  choose φ hφ using fun ξ => Γ.exists_slope_vector hψ ξ
  let Λ : (Fin d → K) →ₗ[K] (Fin d → K) :=
    { toFun := φ
      map_add' := fun x y => Γ.slope_unique (hφ (x + y)) (Γ.slope_add (hφ x) (hφ y))
      map_smul' := fun r x => Γ.slope_unique (hφ (r • x)) (Γ.slope_smul (hφ x) r) }
  have hΛ : ∀ ξ, (LinearMap.toMatrix' Λ).mulVec ξ = φ ξ := fun ξ =>
    LinearMap.toMatrix'_mulVec Λ ξ
  refine ⟨LinearMap.toMatrix' Λ, fun ξ => ?_, fun A hA => ?_⟩
  · rw [hΛ]
    exact hφ ξ
  · refine Matrix.mulVec_injective (funext fun ξ => ?_)
    rw [hΛ]
    exact Γ.slope_unique (hA ξ) (hφ ξ)

end P0010
