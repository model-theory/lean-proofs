module

public import Formalized.Common.GenericIsometry
public import Formalized.P0021.Subsets.Quads
import Formalized.Common.Trichotomy.StronglyMinimal

/-!
# A strongly minimal sort of points with translations

Let `M` be a strongly minimal structure with labels for the points and the translations of the open
unit ball of the valued field `K` (`P0021.BallLabels`). In this file we construct a strongly minimal
sort `Y` of `M` whose elements represent the points of the ball up to finitely many possibilities,
and on which the translations by the elements of the ball act (`P0021.PointSort`,
`P0021.BallLabels.nonempty_pointSort`). It has the following properties:

* there is a map `pt : K → Y` that is definable in `K`, such that a condition that is definable in
  `M` holds for `pt x` for almost all points `x` of the ball if and only if it holds for all but
  finitely many elements of `Y`;
* there is an invariant of pairs of elements of `Y` that is definable in `M`, and for every `t` in
  the ball there is a generic isometry `τ : Y → Y` with `τ (pt x) = pt (x + t)` for almost all `x`;
* the elements `pt x` and the labels `a x` are related by a relation with finite fibres that is
  definable in `M`.

The sort is the quotient of the locus of the pairs `(a x, a (x + f))` that is constructed in
`Formalized.Common.Trichotomy.FrameSort`. The translation by `t` is given by the locus of the
quadruples that consist of the pairs of `x` and `x + t`: an element of this locus, for which the
differences with almost all other elements of the locus are the same for the first pairs and for the
second pairs, gives an element of `Y` and its image. The image is determined by the element, because
the elements of `Y` are determined by their differences with almost all others.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language TauCeti

universe u u' v' w'

namespace P0021

/-- A strongly minimal sort `Y` of the structure `M` whose elements represent the points of the open
unit ball of `K`, with an invariant of pairs for which the translations by elements of the ball are
generic isometries. -/
structure PointSort {K : Type u} [Field K] [ValuedField K] {L' : Language.{u', v'}} {M : Type w'}
    [L'.Structure M] [PlotSpace valLang K M] (G : BallLabels K L' M) where
  /-- The set of parameters in `M`. -/
  A : Set M
  /-- The sort. -/
  Y : Type w'
  /-- The sort as a quotient of a power of `M`. -/
  sort : SortOver L' A Y
  stronglyMinimal : sort.IsStronglyMinimal
  /-- The type of the values of the invariant. -/
  Δ : Type w'
  /-- The invariant of pairs. -/
  inv : FiniteInvariant sort Δ
  /-- The sort as a sort of `K`. -/
  sortK : SortOver valLang (univ : Set K) Y
  def_proj : letI := sortK.plotSpace; Def[K] sort.proj
  /-- The element that represents a point. -/
  pt : K → Y
  def_pt : letI := sortK.plotSpace; Def[K] pt
  /-- Conditions that are definable in `M` hold for almost all points if and only if they hold for
  almost all elements of the sort. -/
  eventually_iff : ∀ P : Y → Prop, (letI := sort.plotSpace; L'.DefinableOver (univ : Set M) P) →
    ((∀ᶠ x in ballFilter K, P (pt x)) ↔ ∀ᶠ y in cofinite, P y)
  /-- A bound for the numbers of elements in the following sets. -/
  r : ℕ
  encard_pt_le : ∀ᶠ x in ballFilter K, {x' | v x' < 1 ∧ pt x' = pt x}.encard ≤ r
  /-- The relation between the elements of the sort and the labels of the points. -/
  lab : Set (Y × M)
  definable_lab : letI := sort.plotSpace; L'.IsDefinableSetOver (univ : Set M) lab
  encard_lab_fst : ∀ y, {m | (y, m) ∈ lab}.encard ≤ r
  encard_lab_snd : ∀ m, {y | (y, m) ∈ lab}.encard ≤ r
  pt_mem_lab : ∀ᶠ x in ballFilter K, (pt x, G.a x) ∈ lab
  /-- The translations. -/
  exists_translation : ∀ t, v t < 1 → ∃ τ : Y → Y, inv.IsIso τ ∧
    ∀ᶠ x in ballFilter K, τ (pt x) = pt (x + t)

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {L' : Language.{u', v'}}
  {M : Type w'} [L'.Structure M] [PlotSpace valLang K M] [IsInduced K L' M] [IsSort valLang K M]

/-- The sort of points exists. -/
theorem BallLabels.nonempty_pointSort (G : BallLabels K L' M) (hM : L'.IsStronglyMinimal M)
    (hacl : ∀ A : Set M, A.Finite → L'.acl M A ≠ Set.univ) : Nonempty (PointSort G) := by
  obtain ⟨f, hf, D, hD⟩ := G.exists_difference hM
  obtain ⟨A, Q, hQ, hX, hXN⟩ := G.exists_differenceSet hM hacl hf
  let π := Q.sort hM
  let _ := π.plotSpace
  have _ : IsSort L' M Q.Y := π.isSort'
  obtain ⟨π', hπ'⟩ := exists_sortK (K := K) π
  let _ := π'.plotSpace
  have _ : IsSort valLang K Q.Y := π'.isSort
  have hcls : L'.DefinableOver (univ : Set M) Q.cls := π.definableOver_proj (subset_univ A)
  have hclsK : Def[K] Q.cls := hπ'
  have hc (u : Fin 2 → M) (i : Fin 2) : u i ∈ L'.dcl M (univ : Set M) :=
    (L'.dcl M).le_closure _ (mem_univ _)
  have hXd := hX.definable
  -- almost all points are represented by elements of `X`
  have hae {P : (Fin 2 → M) → Prop} (h : ∀ᶠ u in Q.ae, P u) :
      ∀ᶠ x in ballFilter K, P (G.pair f x) := by
    filter_upwards [hX.eventually_mem, eventually_notMem_of_finite hX.injOn (Q.eventually_iff.1 h)]
      with x hx hx'
    by_contra hP
    exact hx' ⟨hx, hP⟩
  have hae' {P : (Fin 2 → M) → Prop} (hP : L'.DefinableOver (univ : Set M) P)
      (h : ∀ᶠ x in ballFilter K, P (G.pair f x)) : ∀ᶠ u in Q.ae, P u :=
    Q.eventually_iff.2 ((hX.eventually_iff (S := {u | P u}) hP).1 h)
  have hiff (P : Q.Y → Prop) (hP : L'.DefinableOver (univ : Set M) P) :
      (∀ᶠ x in ballFilter K, P (Q.cls (G.pair f x))) ↔ ∀ᶠ y in cofinite, P y := by
    rw [Q.eventually_cofinite_iff hM]
    exact ⟨hae' (P := fun u => P (Q.cls u)) (hP.comp hcls), hae⟩
  obtain ⟨r, hr⟩ := Q.exists_cls_le hM
  refine ⟨{
    A := A
    Y := Q.Y
    sort := π
    stronglyMinimal := Q.isStronglyMinimal_sort hM
    Δ := Set M × Set M
    inv := Q.inv hM
    sortK := π'
    def_proj := hπ'
    pt := fun x => Q.cls (G.pair f x)
    def_pt := hclsK.comp (G.def_pair f)
    eventually_iff := hiff
    r := r + G.N
    encard_pt_le := ?_
    lab := {p | ∃ u, u ∈ Q.X ∧ Q.cls u = p.1 ∧ u 0 = p.2}
    definable_lab := ?_
    encard_lab_fst := fun y => ?_
    encard_lab_snd := fun m => ?_
    pt_mem_lab := hX.eventually_mem.mono fun x hx => ⟨_, hx, rfl, rfl⟩
    exists_translation := fun t ht => ?_ }⟩
  · filter_upwards [hX.eventually_mem] with x hx
    refine ((encard_le_encard_of_injOn (f := G.pair f) (t := {u | Q.cls u = Q.cls (G.pair f x)})
      ?_ ((G.injOn_pair f).mono ?_)).trans (hr _ hx)).trans ?_
    · exact fun x' hx' => hx'.2
    · exact fun x' hx' => hx'.1
    · exact_mod_cast Nat.le_add_right _ _
  · refine .exists_tuple (.and (DefinableOver.comp hXd .snd) (.and ?_ (by fun_prop)))
    exact .eq_sort (hcls.comp .snd) (by fun_prop)
  · refine le_trans ?_ (by exact_mod_cast Nat.le_add_right _ _ : (r : ℕ∞) ≤ _)
    rcases eq_empty_or_nonempty {u ∈ Q.X | Q.cls u = y} with h | ⟨u, hu, rfl⟩
    · refine (encard_eq_zero.2 (eq_empty_iff_forall_notMem.2 ?_)).trans_le zero_le
      rintro m ⟨u, hu, hy, -⟩
      exact eq_empty_iff_forall_notMem.1 h u ⟨hu, hy⟩
    · refine (encard_le_encard ?_).trans ((encard_image_le (fun u : Fin 2 → M => u 0)
        {v | Q.cls v = Q.cls u}).trans (hr u hu))
      rintro m ⟨w, -, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
  · refine le_trans ?_ (by exact_mod_cast Nat.le_add_left _ _ : (G.N : ℕ∞) ≤ _)
    refine (encard_le_encard ?_).trans ((encard_image_le Q.cls _).trans (hXN m))
    rintro y ⟨u, hu, rfl, rfl⟩
    exact ⟨u, ⟨hu, rfl⟩, rfl⟩
  · -- the translation by `t`
    obtain ⟨W, hW⟩ := G.exists_isLocus_quad hM hf ht
    have hsame := G.eventually_quad_mem_same hM hf ht hD
    have hWd := hW.definable
    have hSd := G.definable_same
    have hu (u : Fin 4 → M) (i : Fin 4) : u i ∈ L'.dcl M (univ : Set M) :=
      (L'.dcl M).le_closure _ (mem_univ _)
    -- it is enough to consider the points of the curve
    have hWiff (w : Fin 4 → M) : (∀ᶠ x in ballFilter K, (G.quad f t x, w) ∈ G.same) ↔
        (W \ {u | (u, w) ∈ G.same}).Finite :=
      hW.eventually_iff (S := {u | (u, w) ∈ G.same}) (DefinableOver.comp hSd
        (g := fun u : Fin 4 → M => (u, w)) (.prodMk .id (.const_tuple (hu w))))
    let Θ : Q.Y × Q.Y → Prop := fun p => ∃ w : Fin 4 → M, w ∈ W ∧
      (fstPair w ∈ Q.X ∧ sndPair w ∈ Q.X) ∧
      (Q.cls (fstPair w) = p.1 ∧ Q.cls (sndPair w) = p.2) ∧
      ¬ (W \ {u | (u, w) ∈ G.same}).Infinite
    have h₁ : L'.DefinableOver (univ : Set M) fun u : Fin 4 → M => fstPair u := by
      unfold fstPair; fun_prop
    have h₂ : L'.DefinableOver (univ : Set M) fun u : Fin 4 → M => sndPair u := by
      unfold sndPair; fun_prop
    have hΘ : L'.DefinableOver (univ : Set M) Θ := by
      refine .exists_tuple (.and (DefinableOver.comp hWd .snd) (.and (.and ?_ ?_)
        (.and (.and ?_ ?_) (.not ?_))))
      · exact DefinableOver.comp hXd (h₁.comp .snd)
      · exact DefinableOver.comp hXd (h₂.comp .snd)
      · exact .eq_sort (hcls.comp (h₁.comp .snd)) (by fun_prop)
      · exact .eq_sort (hcls.comp (h₂.comp .snd)) (by fun_prop)
      · refine hM.definableOver_infinite (S := fun q : (Q.Y × Q.Y) × (Fin 4 → M) =>
          W \ {u | (u, q.2) ∈ G.same}) (.ofPred (.and ?_ (.not ?_)))
        · exact DefinableOver.comp hWd .snd
        · exact DefinableOver.comp hSd (g := fun q : ((Q.Y × Q.Y) × (Fin 4 → M)) × (Fin 4 → M) =>
            (q.2, q.1.2)) (by fun_prop)
    let τ (y : Q.Y) : Q.Y := SortOver.uniqueOr (fun y' => Θ (y, y')) y
    have hτ : L'.DefinableOver (univ : Set M) τ :=
      π.definableOver_uniqueOr (subset_univ A) (P := fun y y' => Θ (y, y')) hΘ .id
    have hτpt : ∀ᶠ x in ballFilter K, τ (Q.cls (G.pair f x)) = Q.cls (G.pair f (x + t)) := by
      filter_upwards [hW.eventually_mem, hX.eventually_mem,
        (eventually_ball_add_iff ht).2 hX.eventually_mem, hsame] with x hx₁ hx₂ hx₃ hx₄
      refine SortOver.uniqueOr_eq ⟨G.quad f t x, hx₁, ⟨hx₂, hx₃⟩, ⟨rfl, rfl⟩,
        not_infinite.2 ((hWiff _).1 hx₄)⟩ ?_
      rintro y' ⟨w, -, ⟨hw₁, hw₂⟩, ⟨hw₃, rfl⟩, hw₄⟩
      have h₃ := (hWiff w).2 (not_infinite.1 hw₄)
      have h₄ := hae ((Q.cls_eq_iff.1 hw₃).2 hw₁)
      refine Q.cls_eq_iff.2 ⟨iff_of_true hw₂ hx₃, fun _ => hae' ?_ ?_⟩
      · rw [hQ]
        exact .and (Trichotomy.DifferenceSet.definableOver_setEq
            (definable_diff .id (.const_tuple (hc _))) (definable_diff .id (.const_tuple (hc _))))
          (Trichotomy.DifferenceSet.definableOver_setEq (definable_diff (.const_tuple (hc _)) .id)
            (definable_diff (.const_tuple (hc _)) .id))
      · refine (eventually_ball_add_iff ht).1 ?_
        filter_upwards [h₃, h₄, hx₄] with x' h₃ h₄ h₅
        rw [hQ] at h₄ ⊢
        exact ⟨h₃.1.trans (h₄.1.trans h₅.1.symm), h₃.2.trans (h₄.2.trans h₅.2.symm)⟩
    refine ⟨τ, ⟨hτ, ?_⟩, hτpt⟩
    -- the translation is a generic isometry
    have hinv := (Q.inv hM).definable.mono (subset_univ A)
    have hP : L'.DefinableOver (univ : Set M) fun p : Q.Y × Q.Y =>
        (Q.inv hM).δ (τ p.1) (τ p.2) = (Q.inv hM).δ p.1 p.2 :=
      hinv.comp (.prodMk (.prodMk (hτ.comp .fst) (hτ.comp .snd)) .id)
    refine (hiff _ ((Q.isStronglyMinimal_sort hM).definableOver_eventually (subset_univ A)
      (P := fun y y' => (Q.inv hM).δ (τ y) (τ y') = (Q.inv hM).δ y y') hP)).1 ?_
    have hdist : ∀ᶠ x in ballFilter K, ∀ᶠ x' in ballFilter K,
        (Q.inv hM).δ (Q.cls (G.pair f x)) (Q.cls (G.pair f x')) =
          (G.diff (G.pair f x) (G.pair f x'), G.diff (G.pair f x') (G.pair f x)) := by
      refine (hae (Q.ae_ae_dist hM)).mono fun x hx => (hae hx).mono fun x' hx' => ?_
      rw [hQ] at hx'
      exact Prod.ext hx'.1 hx'.2
    have hdist' := ((eventually_ball_add_iff ht).2 hdist).mono fun x hx =>
      (eventually_ball_add_iff ht).2 hx
    filter_upwards [hτpt, hdist, hdist', hsame] with x hx h₃ h₄ h₅
    refine (hiff _ (hP.comp (.prodMk (.const_sort _) .id))).1 ?_
    filter_upwards [hτpt, h₃, h₄, h₅] with x' hx' h₃ h₄ h₅
    change (Q.inv hM).δ (τ (Q.cls (G.pair f x))) (τ (Q.cls (G.pair f x'))) =
      (Q.inv hM).δ (Q.cls (G.pair f x)) (Q.cls (G.pair f x'))
    rw [hx, hx', h₃, h₄]
    exact Prod.ext h₅.2 h₅.1

end P0021
