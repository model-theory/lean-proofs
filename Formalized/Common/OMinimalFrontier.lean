module

public import Formalized.Common.OMinimalReal

/-!
# The frontier inequality in o-minimal structures on the real field

Let `D` be an o-minimal structure on the real field, in the sense of `Real.OMinimalStructure`. The
dimension of a set `X ⊆ ℝ ^ d` is described by the condition `Real.HasDimLe X e` of PaperLib: no
projection of `X` to `e + 1` coordinates has an interior point. We show the following facts on
definable sets.

* `hasDimLe_closure`: the closure of `X` has the same dimension as `X`.
* `hasDimLe_closure_sdiff` (the frontier inequality): the set `closure X \ X` has smaller dimension
  than `X`.
* `hasDimLe_iUnion`: the dimension of a countable union is the supremum of the dimensions.
* `interior_setOf_infinite_fiber`: if `X` has dimension at most `e + 1`, and if we project `X` to
  `e + 1` coordinates, then all fibres are finite outside of a set with empty interior.

The proof of the frontier inequality is short. Suppose that the projection `π` of `closure X \ X` to
`e + 1` coordinates contains a box `U`. The fibres of `X` are finite outside of a set with empty
interior, so on a smaller box all of them are finite. Then for every `u ∈ U` there is a box `O` with
rational corners that contains a point of `closure X` over `u`, but no point of `X` over `u`. There
are only countably many boxes `O`, so one of them has this property for all points `u` of a smaller
box `U'`. Hence the open set `O ∩ π⁻¹ U'` contains a point of `closure X`, but no point of `X`. This
is a contradiction.
-/

@[expose] public section

namespace Real.OMinimalStructure

open Set Topology

variable {D : OMinimalStructure} {d e : ℕ}

/-- The closure of a definable set has the same dimension as the set. -/
theorem hasDimLe_closure {X : Set (Fin d → ℝ)} (hX : D.IsDefinable X) (h : HasDimLe X e) :
    HasDimLe (_root_.closure X) e := by
  intro σ hσ
  have h1 := isDefinable_image_coord hX σ
  refine eq_empty_of_subset (interior_mono ((image_closure_subset_closure_image ?_).trans
    (closure_eq_self_union_frontier _).subset))
    (empty_interior_union h1 h1.frontier (h σ hσ) (empty_interior_frontier h1))
  fun_prop

/-- The dimension of a countable union of definable sets is the supremum of the dimensions. -/
theorem hasDimLe_iUnion {ι : Type*} [Countable ι] {X : ι → Set (Fin d → ℝ)}
    (hX : ∀ i, D.IsDefinable (X i)) (h : ∀ i, HasDimLe (X i) e) : HasDimLe (⋃ i, X i) e := by
  intro σ hσ
  rw [image_iUnion]
  exact empty_interior_iUnion_countable (fun i ↦ isDefinable_image_coord (hX i) σ) fun i ↦ h i σ hσ

/-- A fibre of `X` is infinite if and only if one of its coordinates takes infinitely many
values. -/
theorem setOf_infinite_fiber_eq (X : Set (Fin d → ℝ)) {k : ℕ} (σ : Fin k → Fin d) :
    {u : Fin k → ℝ | {x ∈ X | x ∘ σ = u}.Infinite} = ⋃ i : Fin d, {u : Fin k → ℝ |
      {t : ℝ | (Fin.snoc u t : Fin (k + 1) → ℝ) ∈
        (fun x : Fin d → ℝ ↦ x ∘ (Fin.snoc σ i : Fin (k + 1) → Fin d)) '' X}.Infinite} := by
  have key : ∀ (u : Fin k → ℝ) (i : Fin d), {t : ℝ | (Fin.snoc u t : Fin (k + 1) → ℝ) ∈
      (fun x : Fin d → ℝ ↦ x ∘ (Fin.snoc σ i : Fin (k + 1) → Fin d)) '' X} =
        (fun x : Fin d → ℝ ↦ x i) '' {x ∈ X | x ∘ σ = u} := by
    intro u i
    ext t
    simp only [mem_ofPred_eq, mem_image, Fin.comp_snoc, Fin.snoc_inj, and_assoc]
  ext u
  simp only [key, mem_iUnion, mem_ofPred_eq]
  refine ⟨fun hinf ↦ ?_, fun ⟨i, hi⟩ ↦ hi.of_image _⟩
  by_contra! hfin
  exact hinf ((Set.Finite.pi hfin).subset fun x hx i _ ↦ ⟨x, hx, rfl⟩)

/-- The set of the points with an infinite fibre is definable. -/
theorem isDefinable_setOf_infinite_fiber {X : Set (Fin d → ℝ)} (hX : D.IsDefinable X) {k : ℕ}
    (σ : Fin k → Fin d) : D.IsDefinable {u : Fin k → ℝ | {x ∈ X | x ∘ σ = u}.Infinite} := by
  rw [setOf_infinite_fiber_eq]
  exact .iUnion_fin fun i ↦ (isDefinable_image_coord hX _).infinite_fiber_snoc

/-- If a definable set `X` has dimension at most `e + 1`, and if we project `X` to `e + 1`
coordinates, then all fibres are finite outside of a set with empty interior. -/
theorem interior_setOf_infinite_fiber {X : Set (Fin d → ℝ)} (hX : D.IsDefinable X)
    (h : HasDimLe X (e + 1)) {σ : Fin (e + 1) → Fin d} (hσ : Function.Injective σ) :
    _root_.interior {u : Fin (e + 1) → ℝ | {x ∈ X | x ∘ σ = u}.Infinite} = ∅ := by
  rw [setOf_infinite_fiber_eq]
  refine empty_interior_iUnion_countable
    (fun i ↦ (isDefinable_image_coord hX _).infinite_fiber_snoc) fun i ↦ ?_
  by_cases hi : i ∈ range σ
  · -- the coordinate `i` is constant on the fibres
    obtain ⟨j, rfl⟩ := hi
    refine eq_empty_of_subset interior_subset (eq_empty_iff_forall_notMem.2 fun u hu ↦ hu ?_)
    refine (finite_singleton (u j)).subset ?_
    rintro t ⟨x, -, hx⟩
    have h1 := congrFun hx (Fin.last _)
    have h2 := congrFun hx j.castSucc
    simp only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc] at h1 h2
    rw [mem_singleton_iff, ← h1, h2]
  · have := hasDimLe_infinite_fibers (isDefinable_image_coord hX _)
      (h.image_proj (Fin.snoc_injective_iff.2 ⟨hσ, hi⟩)) (Fin.last (e + 1))
    simp only [Fin.insertNth_last'] at this
    exact hasDimLe_pred_iff_empty_interior.1 this

/-- **The frontier inequality.** If a definable set `X` has dimension at most `e + 1`, then the set
`closure X \ X` has dimension at most `e`. -/
theorem hasDimLe_closure_sdiff {X : Set (Fin d → ℝ)} (hX : D.IsDefinable X)
    (h : HasDimLe X (e + 1)) : HasDimLe (_root_.closure X \ X) e := by
  intro σ hσ
  by_contra hne
  obtain ⟨a, b, hab, hsub⟩ :=
    nonempty_interior_iff_exists_openBox.1 (ne_empty_iff_nonempty.1 hne)
  -- the boxes with rational corners
  let O : (Fin d → ℚ) × (Fin d → ℚ) → Set (Fin d → ℝ) :=
    fun r ↦ OpenBox (fun i ↦ (r.1 i : ℝ)) fun i ↦ (r.2 i : ℝ)
  -- the set of the points `u` such that `O r` contains a point of `closure X` over `u`, but no
  -- point of `X` over `u`; for `r = none` we take the set of the points with an infinite fibre
  let S : Option ((Fin d → ℚ) × (Fin d → ℚ)) → Set (Fin (e + 1) → ℝ)
    | none => {u | {x ∈ X | x ∘ σ = u}.Infinite}
    | some r => (fun x ↦ x ∘ σ) '' (_root_.closure X ∩ O r) \ (fun x ↦ x ∘ σ) '' (X ∩ O r)
  have hS : ∀ o, D.IsDefinable (S o) := by
    rintro (_ | r)
    · exact isDefinable_setOf_infinite_fiber hX σ
    · exact (isDefinable_image_coord (hX.closure.inter (isDefinable_openBox D _ _)) σ).sdiff
        (isDefinable_image_coord (hX.inter (isDefinable_openBox D _ _)) σ)
  have hcov : OpenBox a b ⊆ ⋃ o, S o := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ := hsub hu
    by_cases hinf : {y ∈ X | y ∘ σ = x ∘ σ}.Infinite
    · exact mem_iUnion.2 ⟨none, hinf⟩
    obtain ⟨p, q, -, hxpq, hpq⟩ := exists_openBox_subset_of_isOpen
      (not_infinite.1 hinf).isClosed.isOpen_compl fun h ↦ hx.2 h.1
    choose p' hp using fun i ↦ exists_rat_btwn (hxpq i).1
    choose q' hq using fun i ↦ exists_rat_btwn (hxpq i).2
    refine mem_iUnion.2 ⟨some (p', q'), ⟨x, ⟨hx.1, fun i ↦ ⟨(hp i).2, (hq i).1⟩⟩, rfl⟩, ?_⟩
    rintro ⟨y, ⟨hy, hy'⟩, hyx⟩
    exact hpq (openBox_subset_of_le (fun i ↦ (hp i).1.le) (fun i ↦ (hq i).2.le) hy') ⟨hy, hyx⟩
  obtain ⟨o, a', b', hab', -, hsub'⟩ := exists_openBox_subset_of_countable_cover hS hab hcov
  obtain _ | r := o
  · exact (nonempty_interior_iff_exists_openBox.2 ⟨a', b', hab', hsub'⟩).ne_empty
      (interior_setOf_infinite_fiber hX h hσ)
  · obtain ⟨u, hu⟩ := openBox_nonempty_iff.2 hab'
    obtain ⟨⟨x, ⟨hx, hxr⟩, rfl⟩, -⟩ := hsub' hu
    have hopen : IsOpen (O r ∩ (fun x : Fin d → ℝ ↦ x ∘ σ) ⁻¹' OpenBox a' b') :=
      (isOpen_openBox _ _).inter ((isOpen_openBox _ _).preimage (by fun_prop))
    obtain ⟨y, ⟨hyr, hy'⟩, hy⟩ := _root_.mem_closure_iff.1 hx _ hopen ⟨hxr, hu⟩
    exact (hsub' hy').2 ⟨y, ⟨hy, hyr⟩, rfl⟩

end Real.OMinimalStructure
