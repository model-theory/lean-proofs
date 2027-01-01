module

public import Formalized.Common.Trichotomy.Excellent
import Formalized.Common.SortOver
import Formalized.Common.Trichotomy.Pairs
import Formalized.Common.Trichotomy.StronglyMinimal
import Mathlib.Tactic.FinCases

/-!
# Relations that are given by the curves of an excellent family

Let `M` be a strongly minimal structure with an excellent family of plane curves
(`Trichotomy.ExcellentFamily`). This file collects lemmas on algebraic closure and rank for the
points and the parameters of these curves, and on three relations that are defined by means of the
curves. Only the structure `M` occurs here. The lemmas are used for structures in o-minimal fields
and for structures in valued fields.

* *Curves through two points.* If two points `P` and `Q` lie on a curve of the family and `Q` is not
  algebraic over `P`, then the parameters of the curve are algebraic over `P` and `Q`
  (`Trichotomy.ExcellentFamily.params_subset_acl`).
* *The points of a set on two curves* (`Trichotomy.ExcellentFamily.meet`). Let `X` be a subset of
  `M × M × M` that is definable over `A` and in which each of the last two components is algebraic
  over the other components and `A`. If a pair of parameters has rank four over `A`, then the number
  of the points of `X` on the two curves is finite and does not depend on the pair
  (`Trichotomy.ExcellentFamily.finite_meet`, `Trichotomy.ExcellentFamily.encard_meet_le`).
* *Calculations* (`Trichotomy.ExcellentFamily.calculation`). Two parameters of curves through a
  point are related if the values of these curves at a third element are related.
* *Addition* (`Trichotomy.ExcellentFamily.addition`). This relation is used for the sum of two
  labels.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language
open ClosureOperator (mem_closure_trans)

universe u v w

namespace Trichotomy

/-! ### Curves through two points -/

namespace ExcellentFamily

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] (E : ExcellentFamily L M)

/-- If the point `(f x).1` and the parameter `(f x).2` depend definably on `x`, then the condition
that the point lies on the curve with this parameter is definable. -/
theorem definableOver_mem {X : Type*} [PlotSpace L M X] {A : Set M} {f : X → (M × M) × (M × M)}
    (hf : L.DefinableOver A f) : L.DefinableOver A fun x => f x ∈ E.I :=
  DefinableOver.comp (E.definable.mono (empty_subset A)) hf

/-- If infinitely many curves contain both `P` and `Q`, then `Q` is algebraic over `P`. -/
theorem subset_acl_of_infinite (hM : L.IsStronglyMinimal M) {P Q : M × M}
    (h : {s | (P, s) ∈ E.I ∧ (Q, s) ∈ E.I}.Infinite) : {Q.1, Q.2} ⊆ L.acl M {P.1, P.2} := by
  refine subset_acl_of_finite (S := {Q | {s | (P, s) ∈ E.I ∧ (Q, s) ∈ E.I}.Infinite}) ?_
    (E.finite_points P) h
  have h₁ : P.1 ∈ L.dcl M {P.1, P.2} := (L.dcl M).le_closure _ (.inl rfl)
  have h₂ : P.2 ∈ L.dcl M {P.1, P.2} := (L.dcl M).le_closure _ (.inr rfl)
  refine definableOver_infinite_pair hM (S := fun Q => {s | (P, s) ∈ E.I ∧ (Q, s) ∈ E.I}) ?_
  refine DefinableOver.ofPred (.and ?_ ?_)
  · refine E.definableOver_mem ?_
    change L.DefinableOver _ fun p : (M × M) × (M × M) => ((P.1, P.2), p.2)
    fun_prop (disch := assumption)
  · exact E.definableOver_mem (by fun_prop)

/-- If only finitely many curves contain both `P` and `Q`, then their parameters are algebraic over
`P` and `Q`. -/
theorem params_subset_acl_of_finite {P Q s : M × M} (hP : (P, s) ∈ E.I) (hQ : (Q, s) ∈ E.I)
    (h : {s | (P, s) ∈ E.I ∧ (Q, s) ∈ E.I}.Finite) :
    {s.1, s.2} ⊆ L.acl M ({P.1, P.2} ∪ {Q.1, Q.2}) := by
  refine subset_acl_of_finite (S := {s | (P, s) ∈ E.I ∧ (Q, s) ∈ E.I}) ?_ h ⟨hP, hQ⟩
  have h₁ : ∀ x ∈ ({P.1, P.2} ∪ {Q.1, Q.2} : Set M), x ∈ L.dcl M ({P.1, P.2} ∪ {Q.1, Q.2}) :=
    fun x hx => (L.dcl M).le_closure _ hx
  have h₂ := h₁ P.1 (by simp)
  have h₃ := h₁ P.2 (by simp)
  have h₄ := h₁ Q.1 (by simp)
  have h₅ := h₁ Q.2 (by simp)
  change L.DefinableOver _ fun s : M × M => ((P.1, P.2), s) ∈ E.I ∧ ((Q.1, Q.2), s) ∈ E.I
  exact .and (E.definableOver_mem (by fun_prop (disch := assumption)))
    (E.definableOver_mem (by fun_prop (disch := assumption)))

/-- If `Q` is not algebraic over `P`, then the parameters of the curves through both points are
algebraic over them. -/
theorem params_subset_acl (hM : L.IsStronglyMinimal M) {P Q s : M × M} (hP : (P, s) ∈ E.I)
    (hQ : (Q, s) ∈ E.I) (h : ¬ {Q.1, Q.2} ⊆ L.acl M {P.1, P.2}) :
    {s.1, s.2} ⊆ L.acl M ({P.1, P.2} ∪ {Q.1, Q.2}) :=
  E.params_subset_acl_of_finite hP hQ
    (not_infinite.1 fun h' => h (E.subset_acl_of_infinite hM h'))

end ExcellentFamily

/-- Let `a = (a₁, a₂)` be a point on the curve with the parameter `u = (u₁, u₂)` of an excellent
family. If `a` is not algebraic over the small set `K₀` and `u` has rank one over `K₀` and `a`, then
`u` has rank two over `K₀`. -/
theorem ExcellentFamily.rk_eq_two {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (E : ExcellentFamily L M) (hM : L.IsStronglyMinimal M) {K₀ : Set M}
    (hK₀ : ∀ F : Set M, F.Finite → L.acl M (K₀ ∪ F) ≠ Set.univ) {a u : M × M} (h : (a, u) ∈ E.I)
    (h₁ : 1 ≤ (L.acl M).rk K₀ {a.1, a.2}) (h₂ : (L.acl M).rk (K₀ ∪ {a.1, a.2}) {u.1, u.2} = 1) :
    (L.acl M).rk K₀ {u.1, u.2} = 2 := by
  have hc := hM.isPregeometry_acl
  have hfa : ∀ a : M × M, ({a.1, a.2} : Set M).Finite := fun a => toFinite _
  -- the rank of `(a, u)` over `K₀`, computed in two ways
  have h₃ := hc.rk_add_rk_comm (A := K₀) (hfa a) (hfa u)
  have h₄ : (L.acl M).rk (K₀ ∪ {u.1, u.2}) {a.1, a.2} ≤ 1 := by
    refine hc.rk_pair_le_one ((L.acl M).monotone ?_ (E.y_mem_acl h))
    rintro x (rfl | rfl | rfl) <;> simp
  have h₅ := (L.acl M).rk_pair_le_two K₀ u.1 u.2
  by_contra h₆
  have h₇ : (L.acl M).rk K₀ {a.1, a.2} = 1 := by omega
  have h₈ : (L.acl M).rk K₀ {u.1, u.2} = 1 := by omega
  have h₉ : (L.acl M).rk (K₀ ∪ {u.1, u.2}) {a.1, a.2} = 1 := by omega
  -- a point `a'` of rank one on the same curve, independent of `a`
  obtain ⟨Y, hY, haY, hY'⟩ := exists_definable_rk_le_one hM h₇.le
  have hdef : L.IsDefinableSetOver (K₀ ∪ {u.1, u.2}) {P : M × M | (P, u) ∈ E.I ∧ P ∈ Y} := by
    have hY := hY.mono (subset_union_left (t := {u.1, u.2}))
    have hu₁ : u.1 ∈ L.dcl M (K₀ ∪ {u.1, u.2}) := (L.dcl M).le_closure _ (by simp)
    have hu₂ : u.2 ∈ L.dcl M (K₀ ∪ {u.1, u.2}) := (L.dcl M).le_closure _ (by simp)
    change L.DefinableOver _ fun P : M × M => (P, (u.1, u.2)) ∈ E.I ∧ P ∈ Y
    exact .and (E.definableOver_mem (by fun_prop (disch := assumption)))
      (by fun_prop (disch := assumption))
  have hinf : {P : M × M | (P, u) ∈ E.I ∧ P ∈ Y}.Infinite := fun hfin => by
    have := (hc.rk_eq_zero_iff (hfa a)).2 (subset_acl_of_finite hdef hfin ⟨h, haY⟩)
    omega
  obtain ⟨a', ⟨ha'u, ha'Y⟩, ha'⟩ := exists_not_subset_acl_pair hM
    (A := K₀ ∪ {u.1, u.2} ∪ {a.1, a.2}) (fun F hF => by
      rw [union_assoc, union_assoc]
      exact hK₀ _ (((hfa u).union ((hfa a).union hF)))) (hdef.mono (subset_univ _)) hinf
  -- the rank of `(a, a', u)` over `K₀` is at least three
  have h₁₀ := hc.one_le_rk (hfa a') ha'
  have h₁₁ := hc.rk_add_rk_comm (A := K₀) (hfa u) ((hfa a).union (hfa a'))
  rw [hc.rk_union (hfa a) (hfa a'), hc.rk_union (hfa a) (hfa a')] at h₁₁
  have h₁₂ := hY' a' ha'Y
  have h₁₃ := hc.rk_anti (hfa a') (A := K₀) (B := K₀ ∪ {a.1, a.2})
    (subset_union_left.trans ((L.acl M).le_closure _))
  -- so `u` is not algebraic over `a` and `a'`, against the finiteness of the set of all `a'`
  have h₁₄ : ¬ {u.1, u.2} ⊆ L.acl M (K₀ ∪ ({a.1, a.2} ∪ {a'.1, a'.2})) := fun h' => by
    have := (hc.rk_eq_zero_iff (hfa u)).2 h'
    omega
  refine h₁₄ ((E.params_subset_acl hM h ha'u fun h' => ha' ?_).trans
    ((L.acl M).monotone subset_union_right))
  exact h'.trans ((L.acl M).monotone subset_union_right)

/-! ### Points of `X` on two curves -/

namespace ExcellentFamily

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] (E : ExcellentFamily L M)

/-- The set of all points `(y₀, y₁, y₂)` of `X` such that `(y₀, y₁)` lies on the curve with the
parameter `u.1` and `(y₀, y₂)` lies on the curve with the parameter `u.2`. -/
def meet (X : Set (M × (M × M))) (u : (M × M) × (M × M)) : Set (M × (M × M)) :=
  {y | y ∈ X ∧ ((y.1, y.2.1), u.1) ∈ E.I ∧ ((y.1, y.2.2), u.2) ∈ E.I}

variable {E} {A : Set M} {X : Set (M × (M × M))} {u : (M × M) × (M × M)} {y : M × (M × M)}

/-- The set of the components of a pair is finite. -/
theorem finite_pair (a : M × M) : ({a.1, a.2} : Set M).Finite := toFinite _

/-- Suppose that for the points of `X` each of the last two components is algebraic over `A` and the
other two. Let the pair `u` of parameters have rank four over `A`. Then the points of `X` on the two
curves are algebraic over `A` and `u`, and they have rank two over `A`. -/
theorem of_mem_meet (hM : L.IsStronglyMinimal M)
    (hX : ∀ y₀ y₁ y₂, (y₀, (y₁, y₂)) ∈ X →
      y₂ ∈ L.acl M (A ∪ {y₀, y₁}) ∧ y₁ ∈ L.acl M (A ∪ {y₀, y₂}))
    (h₁ : (L.acl M).rk A {u.1.1, u.1.2} = 2)
    (h₂ : (L.acl M).rk (A ∪ {u.1.1, u.1.2}) {u.2.1, u.2.2} = 2) (hy : y ∈ E.meet X u) :
    {y.1, y.2.1, y.2.2} ⊆ L.acl M (A ∪ ({u.1.1, u.1.2} ∪ {u.2.1, u.2.2})) ∧
      (L.acl M).rk A {y.1, y.2.1} = 2 ∧ (L.acl M).rk A {y.1, y.2.2} = 2 := by
  have hc := hM.isPregeometry_acl
  obtain ⟨hyX, hy₁, hy₂⟩ := hy
  obtain ⟨hX₁, hX₂⟩ := hX _ _ _ hyX
  have hf : ({y.1, y.2.1} : Set M).Finite := toFinite _
  -- the rank of `(y, u)` over `A`, computed in two ways
  have h₃ := hc.rk_add_rk_comm (A := A) hf ((finite_pair u.1).union (finite_pair u.2))
  rw [hc.rk_union (finite_pair u.1) (finite_pair u.2),
    hc.rk_union (finite_pair u.1) (finite_pair u.2), h₁, h₂] at h₃
  have h₄ : (L.acl M).rk (A ∪ {y.1, y.2.1}) {u.1.1, u.1.2} ≤ 1 := by
    refine hc.rk_pair_le_one ((L.acl M).monotone ?_ (E.snd_mem_acl hy₁))
    rintro x (rfl | rfl | rfl) <;> simp
  have h₅ : (L.acl M).rk (A ∪ {y.1, y.2.1} ∪ {u.1.1, u.1.2}) {u.2.1, u.2.2} ≤ 1 := by
    refine hc.rk_pair_le_one (mem_closure_trans ?_ (E.snd_mem_acl hy₂))
    rintro x (rfl | rfl | rfl)
    · exact (L.acl M).le_closure _ (by simp)
    · refine (L.acl M).monotone ?_ hX₁
      exact subset_union_left.trans subset_union_left
    · exact (L.acl M).le_closure _ (by simp)
  have h₆ := (L.acl M).rk_pair_le_two A y.1 y.2.1
  have h₇ : {y.1, y.2.1} ⊆ L.acl M (A ∪ ({u.1.1, u.1.2} ∪ {u.2.1, u.2.2})) :=
    (hc.rk_eq_zero_iff hf).1 (by omega)
  have h₈ : (L.acl M).rk A {y.1, y.2.1} = 2 := by omega
  refine ⟨?_, h₈, le_antisymm ((L.acl M).rk_pair_le_two A _ _)
    (h₈.symm.le.trans (hc.rk_mono (toFinite _) ?_))⟩
  · rintro x (rfl | rfl | rfl)
    · exact h₇ (.inl rfl)
    · exact h₇ (.inr rfl)
    · refine mem_closure_trans ?_ hX₁
      exact union_subset (subset_union_left.trans ((L.acl M).le_closure _)) h₇
  · rintro x (rfl | rfl)
    · exact (L.acl M).le_closure _ (by simp)
    · exact hX₂

/-- The points of `X` on the two curves with the parameter `f z`, as a definable family. -/
theorem definableOver_meet {Z : Type*} [PlotSpace L M Z] {B : Set M}
    (hX : L.IsDefinableSetOver B X) {f : Z → (M × M) × (M × M)} (hf : L.DefinableOver B f)
    {g : Z → M × (M × M)} (hg : L.DefinableOver B g) :
    L.DefinableOver B fun z => g z ∈ E.meet X (f z) := by
  refine .and (DefinableOver.comp hX hg) (.and (E.definableOver_mem ?_) (E.definableOver_mem ?_))
  · fun_prop
  · fun_prop

/-- For a pair `u` of parameters of rank four over the small set `A` there are only finitely many
points of `X` on the two curves. -/
theorem finite_meet (hM : L.IsStronglyMinimal M)
    (hA : ∀ F : Set M, F.Finite → L.acl M (A ∪ F) ≠ Set.univ) (hXA : L.IsDefinableSetOver A X)
    (hX : ∀ y₀ y₁ y₂, (y₀, (y₁, y₂)) ∈ X →
      y₂ ∈ L.acl M (A ∪ {y₀, y₁}) ∧ y₁ ∈ L.acl M (A ∪ {y₀, y₂}))
    (h₁ : (L.acl M).rk A {u.1.1, u.1.2} = 2)
    (h₂ : (L.acl M).rk (A ∪ {u.1.1, u.1.2}) {u.2.1, u.2.2} = 2) : (E.meet X u).Finite := by
  by_contra hinf
  have hS : L.IsDefinableSetOver (Set.univ : Set M)
      {v : Fin 3 → M | (v 0, (v 1, v 2)) ∈ E.meet X u} := by
    have hu : ∀ x : M, x ∈ L.dcl M (Set.univ : Set M) := fun x =>
      (L.dcl M).le_closure _ (mem_univ x)
    have h₁ := hu u.1.1
    have h₂ := hu u.1.2
    have h₃ := hu u.2.1
    have h₄ := hu u.2.2
    refine definableOver_meet (Z := Fin 3 → M) (hXA.mono (subset_univ _))
      (f := fun _ => ((u.1.1, u.1.2), (u.2.1, u.2.2))) ?_ ?_
    · fun_prop (disch := assumption)
    · fun_prop
  obtain ⟨s, hs, hs'⟩ := hM.exists_not_subset_acl (A := A ∪ ({u.1.1, u.1.2} ∪ {u.2.1, u.2.2}))
    (fun F hF => by
      rw [union_assoc]
      exact hA _ (((finite_pair u.1).union (finite_pair u.2)).union hF)) hS fun hfin =>
        hinf ((hfin.image fun v => (v 0, (v 1, v 2))).subset fun s hs =>
          ⟨![s.1, s.2.1, s.2.2], hs, rfl⟩)
  refine hs' (Subset.trans ?_ (of_mem_meet hM hX h₁ h₂ hs).1)
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> simp

/-- For all pairs `u` of parameters of rank four over `A`, the number of the points of `X` on the
two curves is the same. -/
theorem encard_meet_le (hM : L.IsStronglyMinimal M) (hXA : L.IsDefinableSetOver A X)
    (h₁ : (L.acl M).rk A {u.1.1, u.1.2} = 2)
    (h₂ : (L.acl M).rk (A ∪ {u.1.1, u.1.2}) {u.2.1, u.2.2} = 2) {u' : (M × M) × (M × M)}
    (h₁' : (L.acl M).rk A {u'.1.1, u'.1.2} = 2)
    (h₂' : (L.acl M).rk (A ∪ {u'.1.1, u'.1.2}) {u'.2.1, u'.2.2} = 2) {N : ℕ}
    (h : (E.meet X u).encard ≤ N) : (E.meet X u').encard ≤ N := by
  have hc := hM.isPregeometry_acl
  have hS : L.IsDefinableSetOver A
      {v : Fin 4 → M | ¬ (E.meet X ((v 0, v 1), (v 2, v 3))).encard ≤ N} := by
    have h₃ : ∀ v : Fin 4 → M, ¬ (E.meet X ((v 0, v 1), (v 2, v 3))).encard ≤ N ↔
        ∃ y₀ y₁ y₂ : Fin (N + 1) → M,
          (∀ i j, i ≠ j → ¬ (y₀ i = y₀ j ∧ y₁ i = y₁ j ∧ y₂ i = y₂ j)) ∧
          ∀ i, (y₀ i, (y₁ i, y₂ i)) ∈ E.meet X ((v 0, v 1), (v 2, v 3)) := fun v => by
      rw [Set.encard_gt_iff_exists_fin]
      constructor
      · rintro ⟨y, hy, hy'⟩
        exact ⟨fun i => (y i).1, fun i => (y i).2.1, fun i => (y i).2.2, fun i j hij h =>
          hy i j hij (Prod.ext h.1 (Prod.ext h.2.1 h.2.2)), hy'⟩
      · rintro ⟨y₀, y₁, y₂, hy, hy'⟩
        refine ⟨fun i => (y₀ i, (y₁ i, y₂ i)), fun i j hij h => hy i j hij ?_, hy'⟩
        simpa [Prod.ext_iff] using h
    change L.DefinableOver A fun v : Fin 4 → M =>
      ¬ (E.meet X ((v 0, v 1), (v 2, v 3))).encard ≤ N
    simp only [h₃]
    refine .exists_tuple (.exists_tuple (.exists_tuple (.and ?_ (.forall_finite fun i => ?_))))
    · fun_prop
    · exact definableOver_meet hXA (by fun_prop) (by fun_prop)
  have hr : ∀ u : (M × M) × (M × M),
      range ![u.1.1, u.1.2, u.2.1, u.2.2] = {u.1.1, u.1.2} ∪ {u.2.1, u.2.2} := fun u => by
    ext x
    simp
    tauto
  by_contra h₄
  refine (hM.mem_iff_mem hS (a := ![u.1.1, u.1.2, u.2.1, u.2.2])
    (a' := ![u'.1.1, u'.1.2, u'.2.1, u'.2.2]) ?_ ?_).2 h₄ h
  · rw [hr, hc.rk_union (finite_pair u.1) (finite_pair u.2), h₁, h₂]
  · rw [hr, hc.rk_union (finite_pair u'.1) (finite_pair u'.2), h₁', h₂']

/-- A criterion for a pair of parameters to have rank four over `A`. -/
theorem rk_params (hM : L.IsStronglyMinimal M)
    (hA : ∀ F : Set M, F.Finite → L.acl M (A ∪ F) ≠ Set.univ) (hy₁ : ((y.1, y.2.1), u.1) ∈ E.I)
    (hy₂ : ((y.1, y.2.2), u.2) ∈ E.I) (h₁ : 1 ≤ (L.acl M).rk A {y.1, y.2.1})
    (h₂ : u.1.1 ∉ L.acl M (A ∪ {y.1, y.2.1, y.2.2}))
    (h₃ : u.2.1 ∉ L.acl M (A ∪ {y.1, y.2.1, y.2.2} ∪ {u.1.1}))
    (h₄ : 1 ≤ (L.acl M).rk (A ∪ {u.1.1, u.1.2}) {y.1, y.2.2}) :
    (L.acl M).rk A {u.1.1, u.1.2} = 2 ∧
      (L.acl M).rk (A ∪ {u.1.1, u.1.2}) {u.2.1, u.2.2} = 2 := by
  have hc := hM.isPregeometry_acl
  constructor
  · refine E.rk_eq_two hM hA hy₁ h₁ (hc.rk_pair_eq_one (fun h => h₂ ?_) ?_)
    · exact (L.acl M).monotone (union_subset_union_right _ (by
        rintro x (rfl | rfl) <;> simp)) h
    · refine (L.acl M).monotone ?_ (E.snd_mem_acl hy₁)
      rintro x (rfl | rfl | rfl) <;> simp
  · refine E.rk_eq_two hM (fun F hF => ?_) hy₂ h₄ (hc.rk_pair_eq_one (fun h => h₃ ?_) ?_)
    · rw [union_assoc]
      exact hA _ ((finite_pair u.1).union hF)
    · refine mem_closure_trans ?_ h
      rintro x ((hx | rfl | rfl) | rfl | rfl)
      · exact (L.acl M).le_closure _ (by simp [hx])
      · exact (L.acl M).le_closure _ (by simp)
      · refine (L.acl M).monotone ?_ (E.snd_mem_acl hy₁)
        rintro x (rfl | rfl | rfl) <;> simp
      · exact (L.acl M).le_closure _ (by simp)
      · exact (L.acl M).le_closure _ (by simp)
    · refine (L.acl M).monotone ?_ (E.snd_mem_acl hy₂)
      rintro x (rfl | rfl | rfl) <;> simp

end ExcellentFamily

/-! ### Triples of a point and two parameters -/

namespace ExcellentFamily

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] (E : ExcellentFamily L M)

/-- The set of all triples `(x, t, t')` for which the values `y` and `m` at `x` of two curves
through the point `P`, with parameters of the form `(t, ·)` and `(t', ·)`, satisfy `J(x, y, m)`.
Moreover, only finitely many curves of the family may contain `P` and `(x, y)`, and only finitely
many may contain `P` and `(x, m)`. -/
def calculation (P : M × M) (J : Set (M × (M × M))) : Set (M × (M × M)) :=
  {z | ∃ s s' y m : M, (P, (z.2.1, s)) ∈ E.I ∧ (P, (z.2.2, s')) ∈ E.I ∧
    ((z.1, y), (z.2.1, s)) ∈ E.I ∧ ((z.1, m), (z.2.2, s')) ∈ E.I ∧ (z.1, (y, m)) ∈ J ∧
    {r | (P, r) ∈ E.I ∧ ((z.1, y), r) ∈ E.I}.Finite ∧
    {r | (P, r) ∈ E.I ∧ ((z.1, m), r) ∈ E.I}.Finite}

variable {E} {A : Set M} {P : M × M} {J : Set (M × (M × M))}

/-- The set `calculation P J` is definable over every set that contains the components of `P` and
the parameters of `J`. -/
theorem isDefinableSetOver_calculation (hM : L.IsStronglyMinimal M) (hP₁ : P.1 ∈ A) (hP₂ : P.2 ∈ A)
    (hJ : L.IsDefinableSetOver A J) : L.IsDefinableSetOver A (E.calculation P J) := by
  have h₁ : P.1 ∈ L.dcl M A := (L.dcl M).le_closure _ hP₁
  have h₂ : P.2 ∈ L.dcl M A := (L.dcl M).le_closure _ hP₂
  -- the condition on the number of curves
  have key : ∀ {Z : Type w} [PlotSpace L M Z] {f : Z → M × M}, L.DefinableOver A f →
      L.DefinableOver A fun z => {r | (P, r) ∈ E.I ∧ (f z, r) ∈ E.I}.Finite := by
    intro Z _ f hf
    have h₃ := (definableOver_infinite_pair hM (A := A)
      (S := fun z => {r | (P, r) ∈ E.I ∧ (f z, r) ∈ E.I}) (.ofPred (.and ?_ ?_))).not
    · simpa only [not_infinite] using h₃
    · refine E.definableOver_mem ?_
      change L.DefinableOver _ fun p : Z × (M × M) => ((P.1, P.2), p.2)
      fun_prop (disch := assumption)
    · exact E.definableOver_mem (by fun_prop)
  refine .exists_elem (.exists_elem (.exists_elem (.exists_elem ?_)))
  refine .and (E.definableOver_mem ?_) (.and (E.definableOver_mem ?_) (.and (E.definableOver_mem ?_)
    (.and (E.definableOver_mem ?_) (.and ?_ (.and (key ?_) (key ?_))))))
  · change L.DefinableOver A fun x : ((((M × M × M) × M) × M) × M) × M =>
      ((P.1, P.2), (x.1.1.1.1.2.1, x.1.1.1.2))
    fun_prop (disch := assumption)
  · change L.DefinableOver A fun x : ((((M × M × M) × M) × M) × M) × M =>
      ((P.1, P.2), (x.1.1.1.1.2.2, x.1.1.2))
    fun_prop (disch := assumption)
  · fun_prop
  · fun_prop
  · fun_prop (disch := assumption)
  · fun_prop
  · fun_prop

/-- Suppose that for the points of `J` each of the last two components is algebraic over `A` and the
other two. Then the same is true for `calculation P J`, if `A` contains the components of `P`. -/
theorem mem_acl_of_mem_calculation (hP₁ : P.1 ∈ A) (hP₂ : P.2 ∈ A)
    (h : ∀ x y m, (x, (y, m)) ∈ J → m ∈ L.acl M (A ∪ {x, y}) ∧ y ∈ L.acl M (A ∪ {x, m}))
    {x t t' : M} (hz : (x, (t, t')) ∈ E.calculation P J) :
    t' ∈ L.acl M (A ∪ {x, t}) ∧ t ∈ L.acl M (A ∪ {x, t'}) := by
  -- one after the other, the parameter `(t, s)`, the values `y` and `m`, and `t'` are algebraic
  have key : ∀ {t t' s s' y m : M}, (P, (t, s)) ∈ E.I → (P, (t', s')) ∈ E.I →
      ((x, y), (t, s)) ∈ E.I → ((x, m), (t', s')) ∈ E.I → m ∈ L.acl M (A ∪ {x, y}) →
      {r | (P, r) ∈ E.I ∧ ((x, m), r) ∈ E.I}.Finite → t' ∈ L.acl M (A ∪ {x, t}) := by
    intro t t' s s' y m h₁ h₂ h₃ h₄ h₅ h₆
    have hle := (L.acl M).le_closure (A ∪ {x, t})
    have hs : s ∈ L.acl M (A ∪ {x, t}) := by
      refine (L.acl M).monotone ?_ (E.snd_mem_acl h₁)
      rintro z (rfl | rfl | rfl) <;> simp [*]
    have hy : y ∈ L.acl M (A ∪ {x, t}) := by
      refine mem_closure_trans ?_ (E.y_mem_acl h₃)
      rintro z (rfl | rfl | rfl)
      exacts [hle (by simp), hle (by simp), hs]
    have hm : m ∈ L.acl M (A ∪ {x, t}) := by
      refine mem_closure_trans ?_ h₅
      rintro z (hz | rfl | rfl)
      exacts [hle (.inl hz), hle (by simp), hy]
    refine mem_closure_trans ?_ (E.params_subset_acl_of_finite h₂ h₄ h₆ (.inl rfl))
    rintro z ((rfl | rfl) | rfl | rfl)
    exacts [hle (.inl hP₁), hle (.inl hP₂), hle (by simp), hm]
  obtain ⟨s, s', y, m, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hz
  exact ⟨key h₁ h₂ h₃ h₄ (h _ _ _ h₅).1 h₇, key h₂ h₁ h₄ h₃ (h _ _ _ h₅).2 h₆⟩

end ExcellentFamily

/-! ### The relation for the addition -/

namespace ExcellentFamily

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] (E : ExcellentFamily L M)

/-- The relation between `x`, `y` and `m` that is used for the label of a sum. Let `z` and `z'` be
the values at `x` of the curves with the parameters `(b₁, b₂)` and `(e₁, e₂)`. The values at the
point `p` of the curves with the parameters `(r, b₂)`, `(r', b₂)`, `(r', l)` and `(r, l)` are `y`,
`z`, `z'` and `m`. So `m` is approximately `y - z + z'`. -/
def addition (p b₁ b₂ e₁ e₂ : M) : Set (M × (M × M)) :=
  {u | ∃ z z' r r' l : M, ((u.1, z), (b₁, b₂)) ∈ E.I ∧ ((u.1, z'), (e₁, e₂)) ∈ E.I ∧
    ((p, u.2.1), (r, b₂)) ∈ E.I ∧ ((p, z), (r', b₂)) ∈ E.I ∧ ((p, z'), (r', l)) ∈ E.I ∧
    ((p, u.2.2), (r, l)) ∈ E.I}

variable {E} {A : Set M} {p b₁ b₂ e₁ e₂ : M}

/-- The relation for the addition is definable over its parameters. -/
theorem isDefinableSetOver_addition (hp : p ∈ A) (hb₁ : b₁ ∈ A)
    (hb₂ : b₂ ∈ A) (he₁ : e₁ ∈ A) (he₂ : e₂ ∈ A) :
    L.IsDefinableSetOver A (E.addition p b₁ b₂ e₁ e₂) := by
  have hle := (L.dcl M).le_closure A
  have hp := hle hp
  have hb₁ := hle hb₁
  have hb₂ := hle hb₂
  have he₁ := hle he₁
  have he₂ := hle he₂
  refine .exists_elem (.exists_elem (.exists_elem (.exists_elem (.exists_elem ?_))))
  exact .and (E.definableOver_mem (by fun_prop (disch := assumption))) <|
    .and (E.definableOver_mem (by fun_prop (disch := assumption))) <|
    .and (E.definableOver_mem (by fun_prop (disch := assumption))) <|
    .and (E.definableOver_mem (by fun_prop (disch := assumption))) <|
    .and (E.definableOver_mem (by fun_prop (disch := assumption)))
      (E.definableOver_mem (by fun_prop (disch := assumption)))

/-- If `(x, y, m)` satisfies the relation for the addition, then each of `y` and `m` is algebraic
over the parameters, `x` and the other one. -/
theorem mem_acl_of_mem_addition (hp : p ∈ A) (hb₁ : b₁ ∈ A)
    (hb₂ : b₂ ∈ A) (he₁ : e₁ ∈ A) (he₂ : e₂ ∈ A) {x y m : M}
    (h : (x, (y, m)) ∈ E.addition p b₁ b₂ e₁ e₂) :
    m ∈ L.acl M (A ∪ {x, y}) ∧ y ∈ L.acl M (A ∪ {x, m}) := by
  obtain ⟨z, z', r, r', l, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have key : ∀ {S : Set M} {a b c t : M}, t ∈ L.acl M {a, b, c} → a ∈ L.acl M S → b ∈ L.acl M S →
      c ∈ L.acl M S → t ∈ L.acl M S := fun h ha hb hc =>
    mem_closure_trans (by rintro _ (rfl | rfl | rfl) <;> assumption) h
  -- the element `l` is algebraic over the parameters and `x`
  have h₇ : ∀ {S : Set M}, A ∪ {x} ⊆ S → l ∈ L.acl M S := by
    intro S hS
    have hA : ∀ {a}, a ∈ A → a ∈ L.acl M S := fun ha => (L.acl M).le_closure _ (hS (.inl ha))
    have hx : x ∈ L.acl M S := (L.acl M).le_closure _ (hS (.inr rfl))
    have hr := key (E.fst_mem_acl h₄) (hA hp) (key (E.y_mem_acl h₁) hx (hA hb₁) (hA hb₂)) (hA hb₂)
    exact key (E.snd_mem_acl h₅) (hA hp) (key (E.y_mem_acl h₂) hx (hA he₁) (hA he₂)) hr
  constructor
  · have hle := (L.acl M).le_closure (A ∪ {x, y})
    have hl := h₇ (S := A ∪ {x, y}) (by grind)
    exact key (E.y_mem_acl h₆) (hle (.inl hp))
      (key (E.fst_mem_acl h₃) (hle (.inl hp)) (hle (by simp)) (hle (.inl hb₂))) hl
  · have hle := (L.acl M).le_closure (A ∪ {x, m})
    have hl := h₇ (S := A ∪ {x, m}) (by grind)
    exact key (E.y_mem_acl h₃) (hle (.inl hp))
      (key (E.fst_mem_acl h₆) (hle (.inl hp)) (hle (by simp)) hl) (hle (.inl hb₂))

end ExcellentFamily

end Trichotomy
