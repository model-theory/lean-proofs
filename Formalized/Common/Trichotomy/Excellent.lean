module

public import Formalized.Common.DefinableOver
public import Formalized.Common.PregeometryRank
import Formalized.Common.Trichotomy.Pairs
import Formalized.Common.Trichotomy.StronglyMinimal

/-!
# A family of plane curves with finite fibres and with a dual family

Let `M` be a strongly minimal structure. We consider definable sets `I` of pairs `(P, s)`, where
`P = (x, y)` and `s = (s₁, s₂)` belong to `M × M`, and regard `C_s = {P | (P, s) ∈ I}` as a plane
curve with the parameter `s`. The set `S_P = {s | (P, s) ∈ I}` of all curves through the point `P`
is a curve in the plane of the parameters. In an *excellent family* (`Trichotomy.ExcellentFamily`)

* the set `I` is definable without parameters, and each of the four elements `x`, `y`, `s₁`, `s₂`
  has at most `N` possible values if the other three are given;
* every curve `C_s` has an infinite intersection with only finitely many curves `C_{s'}`;
* for every point `P` there are only finitely many points `Q` such that infinitely many curves of
  the family contain both `P` and `Q`;
* the set `I` has a point of rank three.

The theorem `Trichotomy.exists_excellentFamily` says that a family of plane curves whose set of
parameters has rank two and in which every curve has an infinite intersection with only finitely
many others gives rise to an excellent family. The parameters are replaced by two of their
coordinates. The statement on the points `P` and `Q` follows from the one on the curves by a
computation of ranks: if `S_P ∩ S_Q` is infinite for infinitely many `Q`, take a generic `Q` of this
kind and two independent elements `s`, `s'` of `S_P ∩ S_Q`; then `Q` is not algebraic over `P`, `s`,
`s'`, so that `C_s ∩ C_{s'}` is infinite.

The last theorems of the file describe the curves through a point with independent coordinates.

A notion of this kind is used in B. Castle, *Zilber's restricted trichotomy in characteristic zero*,
J. Amer. Math. Soc. 37 (2024); there it is constructed with the help of canonical bases.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w

namespace Trichotomy

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

variable (L M) in
/-- An excellent family of plane curves: a set `I` that is definable without parameters, where
`(P, s) ∈ I` means that the point `P = (x, y)` lies on the curve with the parameter
`s = (s₁, s₂)`. -/
structure ExcellentFamily where
  /-- The point `P` lies on the curve with the parameter `s`. -/
  I : Set ((M × M) × (M × M))
  /-- The family is definable without parameters. -/
  definable : L.IsDefinableSetOver (∅ : Set M) I
  /-- The bound for the fibres in the next four conditions. -/
  N : ℕ
  /-- There are at most `N` points with a given second coordinate on a curve. -/
  encard_x_le : ∀ y s₁ s₂, {x | ((x, y), (s₁, s₂)) ∈ I}.encard ≤ N
  /-- There are at most `N` points with a given first coordinate on a curve. -/
  encard_y_le : ∀ x s₁ s₂, {y | ((x, y), (s₁, s₂)) ∈ I}.encard ≤ N
  /-- There are at most `N` curves through a point with a given second parameter. -/
  encard_fst_le : ∀ x y s₂, {s₁ | ((x, y), (s₁, s₂)) ∈ I}.encard ≤ N
  /-- There are at most `N` curves through a point with a given first parameter. -/
  encard_snd_le : ∀ x y s₁, {s₂ | ((x, y), (s₁, s₂)) ∈ I}.encard ≤ N
  /-- Every curve has an infinite intersection with only finitely many others. -/
  finite_curves : ∀ s, {s' | {P | (P, s) ∈ I ∧ (P, s') ∈ I}.Infinite}.Finite
  /-- For every point `P` there are only finitely many points `Q` such that infinitely many curves
  contain both `P` and `Q`. -/
  finite_points : ∀ P, {Q | {s | (P, s) ∈ I ∧ (Q, s) ∈ I}.Infinite}.Finite
  /-- The set `I` has a point of rank three. -/
  exists_rk_eq_three : ∃ x y s₁ s₂, ((x, y), (s₁, s₂)) ∈ I ∧ (L.acl M).rk ∅ {x, y, s₁, s₂} = 3

/-! ### Auxiliary lemmas on triples and quadruples -/

section Aux

/-- The set of the entries of a triple. -/
private theorem range_vec3 (x y z : M) : range ![x, y, z] = {x, y, z} := by
  ext u; simp [eq_comm]; tauto

/-- If four elements have rank three and the last one is algebraic over the others, then the first
three elements are independent. -/
private theorem rk_triple_of_rk_eq_three (hM : L.IsStronglyMinimal M) {x y s t : M}
    (h : (L.acl M).rk ∅ {x, y, s, t} = 3) (ht : t ∈ L.acl M {x, y, s}) :
    (L.acl M).rk ∅ {x, y, s} = 3 ∧ (L.acl M).rk ∅ {x, y} = 2 ∧ s ∉ L.acl M {x, y} := by
  have hc := hM.isPregeometry_acl
  have h₁ : (L.acl M).rk ∅ {x, y, s} = 3 := by
    have h₂ := hc.rk_union (A := ∅) (S := {x, y, s}) (T := {t}) (by simp) (by simp)
    have h₃ : ({x, y, s} ∪ {t} : Set M) = {x, y, s, t} := by ext a; simp; tauto
    have h₄ := (hc.rk_eq_zero_iff (A := ∅ ∪ {x, y, s}) (finite_singleton t)).2 (by simpa using ht)
    rw [h₃, h, h₄] at h₂
    omega
  have h₂ := hc.rk_union (A := ∅) (S := {x, y}) (T := {s}) (by simp) (by simp)
  have h₃ : ({x, y} ∪ {s} : Set M) = {x, y, s} := by ext a; simp; tauto
  rw [h₃, h₁, empty_union] at h₂
  have h₄ := (L.acl M).rk_pair_le_two ∅ x y
  have h₅ : (L.acl M).rk {x, y} {s} ≤ 1 := by
    simpa using ClosureOperator.rk_le_ncard (c := L.acl M) (A := {x, y}) (finite_singleton s)
  refine ⟨h₁, by omega, fun h₆ => ?_⟩
  have h₇ := (hc.rk_eq_zero_iff (A := {x, y}) (finite_singleton s)).2 (by simpa using h₆)
  omega

/-- Let `J` be a set of pairs of pairs that is definable without parameters. If it has a point
`(P₀, s₀)` such that the components of `P₀` are independent and `s₀` is not algebraic over `P₀`,
then for every `P` with independent components there are infinitely many `s` with `(P, s) ∈ J`. -/
private theorem infinite_fiber_of_rk_eq_two (hM : L.IsStronglyMinimal M)
    {J : Set ((M × M) × (M × M))} (hJ : L.IsDefinableSetOver (∅ : Set M) J) {P₀ s₀ : M × M}
    (h₀ : (P₀, s₀) ∈ J)
    (hP₀ : (L.acl M).rk ∅ {P₀.1, P₀.2} = 2) (hs₀ : ¬ {s₀.1, s₀.2} ⊆ L.acl M {P₀.1, P₀.2})
    {P : M × M} (hP : (L.acl M).rk ∅ {P.1, P.2} = 2) : {s | (P, s) ∈ J}.Infinite := by
  have hS : L.IsDefinableSetOver (∅ : Set M)
      {v : Fin 2 → M | {s | ((v 0, v 1), s) ∈ J}.Infinite} := by
    refine definableOver_infinite_pair hM (S := fun v : Fin 2 → M => {s | ((v 0, v 1), s) ∈ J}) ?_
    fun_prop (disch := assumption)
  refine (hM.mem_iff_mem hS (a := ![P₀.1, P₀.2]) (a' := ![P.1, P.2]) (by rwa [range_vecCons_pair])
    (by rwa [range_vecCons_pair])).1 fun hfin => hs₀ ?_
  have h₂ : L.IsDefinableSetOver ({P₀.1, P₀.2} : Set M) {s | (P₀, s) ∈ J} := by
    have hJ := hJ.mono (empty_subset {P₀.1, P₀.2})
    have hx : P₀.1 ∈ L.dcl M {P₀.1, P₀.2} := (L.dcl M).le_closure _ (by simp)
    have hy : P₀.2 ∈ L.dcl M {P₀.1, P₀.2} := (L.dcl M).le_closure _ (by simp)
    change L.DefinableOver _ fun s => ((P₀.1, P₀.2), s) ∈ J
    fun_prop (disch := assumption)
  exact subset_acl_of_finite h₂ hfin h₀

end Aux

/-! ### The existence of an excellent family -/

section Existence

variable (hM : L.IsStronglyMinimal M)

include hM

/-- Let `(C t)`, `t ∈ S`, be a family of sets of pairs that is definable without parameters, such
that every `C t` has an infinite intersection with only finitely many `C t'`. Let `D` be a set of
pairs that is definable over `A` and has only finitely many infinite vertical fibres. If the tuple
`t ∈ S` is not algebraic over `A`, then `C t ∩ D` is finite. -/
private theorem finite_inter_of_not_subset_acl {k : ℕ} {S : Set (Fin k → M)}
    {C : (Fin k → M) → Set (M × M)} (hS : L.IsDefinableSetOver (∅ : Set M) S)
    (hC : L.DefinableOver (∅ : Set M) C)
    (h : ∀ t ∈ S, {t' ∈ S | (C t ∩ C t').Infinite}.Finite) {A : Set M} {D : Set (M × M)}
    (hD : L.IsDefinableSetOver A D) (hD' : {x | {y | (x, y) ∈ D}.Infinite}.Finite)
    {t : Fin k → M} (ht : t ∈ S) (htA : ¬ range t ⊆ L.acl M A) : (C t ∩ D).Finite := by
  by_contra hinf
  have hS := hS.mono (empty_subset A)
  have hC := hC.mono (empty_subset A)
  -- infinitely many members of the family have an infinite intersection with `D`
  have hQ : L.IsDefinableSetOver A {t' | t' ∈ S ∧ (C t' ∩ D).Infinite} := by
    refine DefinableOver.and hS (definableOver_infinite_pair hM (S := fun t' => C t' ∩ D) ?_)
    change L.DefinableOver A fun t' => {P | P ∈ C t' ∧ P ∈ D}
    fun_prop (disch := assumption)
  have hQ' := infinite_of_not_subset_acl hQ ⟨ht, hinf⟩ htA
  obtain ⟨m, hm⟩ := hM.exists_bound_almost_disjoint (hD.mono (subset_univ _)) hD'
  -- choose infinitely many of them with pairwise finite intersections
  have _ : Std.Symm fun t₁ t₂ : Fin k → M => (C t₁ ∩ C t₂).Finite :=
    ⟨fun t₁ t₂ h' => by rwa [inter_comm]⟩
  obtain ⟨f, hf, hf'⟩ := exists_seq_of_forall_finset_exists'
    (fun t' => t' ∈ S ∧ (C t' ∩ D).Infinite) (fun t₁ t₂ => (C t₁ ∩ C t₂).Finite) (by
      intro s hs
      have h₁ : (⋃ t₁ ∈ (s : Set (Fin k → M)), {t' ∈ S | (C t₁ ∩ C t').Infinite}).Finite :=
        s.finite_toSet.biUnion fun t₁ ht₁ => h t₁ (hs t₁ ht₁).1
      obtain ⟨t', ht', h₂⟩ := (hQ'.sdiff h₁).nonempty
      refine ⟨t', ht', fun t₁ ht₁ => ?_⟩
      by_contra h₃
      exact h₂ (mem_biUnion ht₁ ⟨ht'.1, h₃⟩))
  refine hm ⟨fun i => C (f i) ∩ D, fun i => ⟨?_, inter_subset_right, (hf i).2⟩, fun i j hij => ?_⟩
  · have hC := hC.mono (subset_univ A)
    have hD := hD.mono (subset_univ A)
    have hfi : ∀ l, f i l ∈ L.dcl M (univ : Set M) := fun l => (L.dcl M).le_closure _ (mem_univ _)
    change L.DefinableOver _ fun P => P ∈ C (f i) ∧ P ∈ D
    fun_prop (disch := assumption)
  · exact (hf' fun h' => hij (Fin.ext h')).subset fun P hP => ⟨hP.1.1, hP.2.1⟩

/-- Let the set `I` of pairs `(P, s)` be definable without parameters, with finitely many `s₂` for
given `P` and `s₁`. If every curve `{P | (P, s) ∈ I}` has an infinite intersection with only
finitely many others, then for every `P` there are only finitely many `Q` such that infinitely many
curves contain both `P` and `Q`. -/
private theorem finite_points_of_finite_curves
    (hsmall : ∀ A : Set M, A.Finite → L.acl M A ≠ Set.univ)
    {I : Set ((M × M) × (M × M))} (hI : L.IsDefinableSetOver (∅ : Set M) I)
    (hb : ∀ x y s₁, {s₂ | ((x, y), (s₁, s₂)) ∈ I}.Finite)
    (h : ∀ s, {s' | {P | (P, s) ∈ I ∧ (P, s') ∈ I}.Infinite}.Finite) (P : M × M) :
    {Q | {s | (P, s) ∈ I ∧ (Q, s) ∈ I}.Infinite}.Finite := by
  by_contra hinf
  have hc := hM.isPregeometry_acl
  -- the points on two given curves, and the curves through two given points
  have hpair : ∀ (A : Set M) (P : M × M), {P.1, P.2} ⊆ A →
      L.DefinableOver A fun _ : M × M => P := by
    intro A P hP
    have h₁ : P.1 ∈ L.dcl M A := (L.dcl M).le_closure _ (hP (.inl rfl))
    have h₂ : P.2 ∈ L.dcl M A := (L.dcl M).le_closure _ (hP (.inr rfl))
    change L.DefinableOver A fun _ : M × M => (P.1, P.2)
    fun_prop (disch := assumption)
  have hcurves : ∀ P Q : M × M,
      L.IsDefinableSetOver (univ : Set M) {s | (P, s) ∈ I ∧ (Q, s) ∈ I} := by
    intro P Q
    have hI := hI.mono (empty_subset univ)
    have hP := hpair univ P (subset_univ _)
    have hQ := hpair univ Q (subset_univ _)
    change L.DefinableOver _ fun s => (P, s) ∈ I ∧ (Q, s) ∈ I
    fun_prop (disch := assumption)
  have hsm : ∀ A : Set M, A.Finite → ∀ F : Set M, F.Finite → L.acl M (A ∪ F) ≠ Set.univ :=
    fun A hA F hF => hsmall _ (hA.union hF)
  -- choose a generic point `Q` and two independent curves `s`, `s'` through `P` and `Q`
  obtain ⟨Q, hQ, hQ'⟩ := exists_not_subset_acl_pair hM (hsm {P.1, P.2} (toFinite _)) (by
    have hI := hI.mono (empty_subset univ)
    have hP := (hpair univ P (subset_univ _)).comp (DefinableOver.fst (X := M × M) (Y := M × M))
    refine definableOver_infinite_pair hM (S := fun Q => {s | (P, s) ∈ I ∧ (Q, s) ∈ I}) ?_
    fun_prop (disch := assumption)) hinf
  obtain ⟨s, hs, hs'⟩ := exists_not_subset_acl_pair hM
    (hsm ({P.1, P.2} ∪ {Q.1, Q.2}) (toFinite _)) (hcurves P Q) hQ
  obtain ⟨t, ht, ht'⟩ := exists_not_subset_acl_pair hM
    (hsm ({P.1, P.2} ∪ {Q.1, Q.2} ∪ {s.1, s.2}) (toFinite _)) (hcurves P Q) hQ
  -- `Q` is not algebraic over `P`, `s` and `s'`
  have h₂ : ∀ s : M × M, (P, s) ∈ I → (L.acl M).rk {P.1, P.2} {s.1, s.2} ≤ 1 := by
    intro s hs
    have hs₂ : s.2 ∈ L.acl M ({P.1, P.2} ∪ {s.1}) := by
      refine mem_acl_of_finite (S := {s₂ | (P, (s.1, s₂)) ∈ I}) ?_ (hb P.1 P.2 s.1) hs
      have hI := hI.mono (empty_subset ({P.1, P.2} ∪ {s.1}))
      have hP₁ : P.1 ∈ L.dcl M ({P.1, P.2} ∪ {s.1}) := (L.dcl M).le_closure _ (by simp)
      have hP₂ : P.2 ∈ L.dcl M ({P.1, P.2} ∪ {s.1}) := (L.dcl M).le_closure _ (by simp)
      have hs₁ : s.1 ∈ L.dcl M ({P.1, P.2} ∪ {s.1}) := (L.dcl M).le_closure _ (by simp)
      change L.DefinableOver _ fun s₂ => ((P.1, P.2), (s.1, s₂)) ∈ I
      fun_prop (disch := assumption)
    exact hc.rk_pair_le_one hs₂
  have h₃ : 1 ≤ (L.acl M).rk ({P.1, P.2} ∪ ({s.1, s.2} ∪ {t.1, t.2})) {Q.1, Q.2} := by
    have u₁ := hc.rk_union (A := {P.1, P.2}) (S := {Q.1, Q.2}) (T := {s.1, s.2} ∪ {t.1, t.2})
      (toFinite _) (toFinite _)
    have u₂ := hc.rk_union (A := {P.1, P.2} ∪ {Q.1, Q.2}) (S := {s.1, s.2}) (T := {t.1, t.2})
      (toFinite _) (toFinite _)
    have u₃ := hc.rk_union (A := {P.1, P.2}) (S := {s.1, s.2} ∪ {t.1, t.2}) (T := {Q.1, Q.2})
      (toFinite _) (toFinite _)
    have u₄ := hc.rk_union (A := {P.1, P.2}) (S := {s.1, s.2}) (T := {t.1, t.2})
      (toFinite _) (toFinite _)
    have u₅ : (L.acl M).rk ({P.1, P.2} ∪ {s.1, s.2}) {t.1, t.2} ≤
        (L.acl M).rk {P.1, P.2} {t.1, t.2} :=
      hc.rk_anti (toFinite _) (subset_union_left.trans ((L.acl M).le_closure _))
    rw [union_comm {Q.1, Q.2}] at u₁
    have := hc.one_le_rk (toFinite _) hQ'
    have := hc.one_le_rk (toFinite _) hs'
    have := hc.one_le_rk (toFinite _) ht'
    have := h₂ s hs.1
    have := h₂ t ht.1
    omega
  -- so the curves `s` and `s'` have infinitely many common points
  have h₄ : ¬ {Q.1, Q.2} ⊆ L.acl M ({s.1, s.2} ∪ {t.1, t.2}) := by
    intro h₅
    have h₆ := (hc.rk_eq_zero_iff (A := {P.1, P.2} ∪ ({s.1, s.2} ∪ {t.1, t.2}))
      (toFinite {Q.1, Q.2})).2 (h₅.trans ((L.acl M).monotone subset_union_right))
    omega
  have h₅ : {P | (P, s) ∈ I ∧ (P, t) ∈ I}.Infinite := by
    intro hfin
    refine h₄ (subset_acl_of_finite ?_ hfin (s := Q) ⟨hs.2, ht.2⟩)
    have hI := hI.mono (empty_subset ({s.1, s.2} ∪ {t.1, t.2}))
    have hs := hpair ({s.1, s.2} ∪ {t.1, t.2}) s subset_union_left
    have ht := hpair ({s.1, s.2} ∪ {t.1, t.2}) t subset_union_right
    change L.DefinableOver _ fun P => (P, s) ∈ I ∧ (P, t) ∈ I
    fun_prop (disch := assumption)
  -- hence `s'` is algebraic over `s`, a contradiction
  refine ht' ((subset_acl_of_finite (s := t) (A := {s.1, s.2}) ?_ (h s) h₅).trans
    ((L.acl M).monotone subset_union_right))
  have hI := hI.mono (empty_subset {s.1, s.2})
  have hs := (hpair {s.1, s.2} s subset_rfl).comp (DefinableOver.snd (X := M × M) (Y := M × M))
  refine definableOver_infinite_pair hM (S := fun s' => {P | (P, s) ∈ I ∧ (P, s') ∈ I}) ?_
  fun_prop (disch := assumption)

/-- If a tuple `t` has rank two, then two of its entries `t i`, `t j` are independent, and all other
entries are algebraic over them. -/
private theorem exists_pair_of_rk_eq_two {k : ℕ} {t : Fin k → M}
    (h : (L.acl M).rk ∅ (range t) = 2) :
    ∃ i j, (L.acl M).rk ∅ {t i, t j} = 2 ∧ range t ⊆ L.acl M {t i, t j} := by
  have hc := hM.isPregeometry_acl
  have hT := finite_range t
  obtain ⟨i, hi⟩ : ∃ i, t i ∉ L.acl M ∅ := by
    by_contra h₁
    push Not at h₁
    have := (hc.rk_eq_zero_iff hT).2 (range_subset_iff.2 h₁)
    omega
  have hi' := hc.rk_singleton_of_notMem hi
  obtain ⟨j, hj⟩ : ∃ j, t j ∉ L.acl M {t i} := by
    by_contra h₁
    push Not at h₁
    have := hc.rk_mono (A := ∅) (S := range t) (T := {t i}) (finite_singleton _)
      (by simpa using range_subset_iff.2 h₁)
    omega
  have hj' := hc.rk_singleton_of_notMem hj
  have h₁ := hc.rk_union (A := ∅) (S := {t i}) (T := {t j}) (toFinite _) (toFinite _)
  rw [singleton_union, empty_union] at h₁
  refine ⟨i, j, by omega, ?_⟩
  have h₂ := hc.rk_union (A := ∅) (S := {t i, t j}) (T := range t) (toFinite _) hT
  rw [union_eq_self_of_subset_left (s := {t i, t j}) (t := range t)
    (insert_subset (mem_range_self i) (singleton_subset_iff.2 (mem_range_self j))),
    empty_union] at h₂
  exact (hc.rk_eq_zero_iff hT).1 (by omega)

/-- In a family of curves as in `exists_excellentFamily` there are a tuple `t` with two entries
`a = t i`, `b = t j` over which all others are algebraic, and a point `(x, y)` on the curve `C t`
such that each of the elements `x`, `y`, `a`, `b` is algebraic over the other three, and these four
elements have rank three. -/
private theorem exists_generic_point_of_family
    (hsmall : ∀ A : Set M, A.Finite → L.acl M A ≠ Set.univ)
    {k : ℕ} {S : Set (Fin k → M)} {C : (Fin k → M) → Set (M × M)}
    (hS : L.IsDefinableSetOver (∅ : Set M) S) (hC : L.DefinableOver (∅ : Set M) C)
    (h₁ : ∀ t ∈ S, (C t).Infinite ∧ {x | {y | (x, y) ∈ C t}.Infinite}.Finite)
    (h₂ : ∀ t ∈ S, {t' ∈ S | (C t ∩ C t').Infinite}.Finite)
    (h₃ : ∃ t ∈ S, (L.acl M).rk ∅ (range t) = 2) :
    ∃ t ∈ S, ∃ i j x y, (x, y) ∈ C t ∧ range t ⊆ L.acl M {t i, t j} ∧
      x ∈ L.acl M {y, t i, t j} ∧ y ∈ L.acl M {x, t i, t j} ∧ t i ∈ L.acl M {x, y, t j} ∧
      t j ∈ L.acl M {x, y, t i} ∧ (L.acl M).rk ∅ {x, y, t i, t j} = 3 := by
  have hc := hM.isPregeometry_acl
  obtain ⟨t, ht, hrk⟩ := h₃
  obtain ⟨i, j, hij, htij⟩ := exists_pair_of_rk_eq_two hM hrk
  have hT := finite_range t
  have hti : t i ∈ range t := mem_range_self i
  have htj : t j ∈ range t := mem_range_self j
  -- the tuple `t` is not algebraic over one element
  have ht₁ : ∀ A : Set M, A.Finite → A.ncard ≤ 1 → ¬ range t ⊆ L.acl M A := by
    intro A hA hA' h
    have h₄ := hc.rk_mono (A := ∅) (S := range t) hA (by simpa using h)
    have h₅ := ClosureOperator.rk_le_ncard (c := L.acl M) (A := ∅) hA
    omega
  -- the curve `C t` is definable over every set that contains the entries of `t`
  have hCt : ∀ A : Set M, range t ⊆ A → L.IsDefinableSetOver A (C t) := by
    intro A hA
    have hC := hC.mono (empty_subset A)
    have ht : ∀ l, t l ∈ L.dcl M A := fun l => (L.dcl M).le_closure _ (hA (mem_range_self l))
    exact hC.isDefinableSetOver (by fun_prop (disch := assumption))
  -- choose a point `(x, y)` on the curve that is not algebraic over `t`
  obtain ⟨⟨x, y⟩, hP, hP'⟩ := exists_not_subset_acl_pair hM (A := range t)
    (fun F hF => hsmall _ (hT.union hF)) (hCt univ (subset_univ _)) (h₁ t ht).1
  have hy : y ∈ L.acl M (insert x (range t)) := by
    have hD : L.IsDefinableSetOver ({x} : Set M) {z : M × M | z.1 = x} := by
      have hx : x ∈ L.dcl M {x} := (L.dcl M).le_closure _ rfl
      change L.DefinableOver _ fun z : M × M => z.1 = x
      fun_prop (disch := assumption)
    have h₄ := finite_inter_of_not_subset_acl hM hS hC h₂ hD
      ((finite_singleton x).subset fun x' hx' => by
        by_contra h₅
        refine hx' (finite_empty.subset fun y' hy' => h₅ hy')) ht
      (ht₁ _ (finite_singleton x) (by simp))
    refine mem_acl_of_finite (S := {y' | (x, y') ∈ C t}) ?_
      ((h₄.image Prod.snd).subset fun y' hy' => ⟨(x, y'), ⟨hy', rfl⟩, rfl⟩) hP
    have hCt := hCt _ (subset_insert x (range t))
    have hx : x ∈ L.dcl M (insert x (range t)) := (L.dcl M).le_closure _ (mem_insert _ _)
    change L.DefinableOver _ fun y' => (x, y') ∈ C t
    fun_prop (disch := assumption)
  have hx : x ∈ L.acl M (insert y (range t)) := by
    have hD : L.IsDefinableSetOver ({y} : Set M) {z : M × M | z.2 = y} := by
      have hy : y ∈ L.dcl M {y} := (L.dcl M).le_closure _ rfl
      change L.DefinableOver _ fun z : M × M => z.2 = y
      fun_prop (disch := assumption)
    have h₄ := finite_inter_of_not_subset_acl hM hS hC h₂ hD
      (finite_empty.subset fun x' hx' => hx' (finite_singleton y)) ht
      (ht₁ _ (finite_singleton y) (by simp))
    refine mem_acl_of_finite (S := {x' | (x', y) ∈ C t}) ?_
      ((h₄.image Prod.fst).subset fun x' hx' => ⟨(x', y), ⟨hx', rfl⟩, rfl⟩) hP
    have hCt := hCt _ (subset_insert y (range t))
    have hy : y ∈ L.dcl M (insert y (range t)) := (L.dcl M).le_closure _ (mem_insert _ _)
    change L.DefinableOver _ fun x' => (x', y) ∈ C t
    fun_prop (disch := assumption)
  have hx' : x ∉ L.acl M (range t) := by
    intro h
    exact hP' (insert_subset h (singleton_subset_iff.2
      (ClosureOperator.mem_closure_trans (insert_subset h ((L.acl M).le_closure _)) hy)))
  -- `y` is not algebraic over `x` and a set `A` of entries of `t` that does not determine `t`
  have key : ∀ A ⊆ range t, A.ncard ≤ 1 → y ∉ L.acl M (insert x A) := by
    intro A hA hA' h
    obtain ⟨D, N, hD, hmem, hN⟩ := exists_definable_of_mem_acl (A := A) (x := ![x]) (y := y) (by
      rwa [show A ∪ range ![x] = insert x A by ext; simp])
    have hD' : L.IsDefinableSetOver A {z : M × M | (![z.1], z.2) ∈ D} := by
      change L.DefinableOver _ fun z : M × M => (![z.1], z.2) ∈ D
      fun_prop (disch := assumption)
    have h₄ := finite_inter_of_not_subset_acl hM hS hC h₂ hD' (finite_empty.subset fun x' hx' =>
      hx' (finite_of_encard_le_coe (hN ![x']))) ht (ht₁ _ (hT.subset hA) hA')
    exact hP' (subset_acl_of_finite (S := C t ∩ {z : M × M | (![z.1], z.2) ∈ D})
      (DefinableOver.and (hCt _ subset_rfl) (hD'.mono hA)) h₄ ⟨hP, hmem⟩)
  have hmono : ∀ z, insert z (range t) ⊆ L.acl M {z, t i, t j} := fun z =>
    insert_subset ((L.acl M).le_closure _ (by simp))
      (htij.trans ((L.acl M).monotone (subset_insert _ _)))
  have hx₁ : x ∈ L.acl M {y, t i, t j} := ClosureOperator.mem_closure_trans (hmono y) hx
  have hy₁ : y ∈ L.acl M {x, t i, t j} := ClosureOperator.mem_closure_trans (hmono x) hy
  refine ⟨t, ht, i, j, x, y, hP, htij, hx₁, hy₁, ?_, ?_, ?_⟩
  · have := hc.2 {x, t j} (x := y) (y := t i) ⟨by
      rwa [show ({x, t j} ∪ {t i} : Set M) = {x, t i, t j} by ext; simp; tauto],
      key {t j} (singleton_subset_iff.2 htj) (by simp)⟩
    rwa [show ({x, t j} ∪ {y} : Set M) = {x, y, t j} by ext; simp; tauto] at this
  · have := hc.2 {x, t i} (x := y) (y := t j) ⟨by
      rwa [show ({x, t i} ∪ {t j} : Set M) = {x, t i, t j} by ext; simp; tauto],
      key {t i} (singleton_subset_iff.2 hti) (by simp)⟩
    rwa [show ({x, t i} ∪ {y} : Set M) = {x, y, t i} by ext; simp; tauto] at this
  · have h₄ := hc.rk_union (A := ∅) (S := {t i, t j}) (T := {x}) (toFinite _) (toFinite _)
    have h₅ := hc.rk_union (A := ∅) (S := {t i, t j} ∪ {x}) (T := {y}) (toFinite _) (toFinite _)
    have h₆ : (L.acl M).rk (∅ ∪ {t i, t j}) {x} = 1 := by
      refine hc.rk_singleton_of_notMem fun h => hx' ((L.acl M).monotone ?_ h)
      simp [insert_subset_iff]
    have h₇ : (L.acl M).rk (∅ ∪ ({t i, t j} ∪ {x})) {y} = 0 := by
      refine (hc.rk_eq_zero_iff (toFinite _)).2 (singleton_subset_iff.2 ?_)
      rwa [show (∅ ∪ ({t i, t j} ∪ {x}) : Set M) = {x, t i, t j} by ext; simp]
    rw [show ({x, y, t i, t j} : Set M) = {t i, t j} ∪ {x} ∪ {y} by ext; simp; tauto]
    omega

end Existence

/-- Let `(C t)`, `t ∈ S`, be a family of plane curves that is definable without parameters. Suppose
that every `C t` is infinite and contains only finitely many vertical lines up to finite sets, that
every `C t` has an infinite intersection with only finitely many `C t'`, and that `S` has an element
of rank two. Then there is an excellent family. -/
theorem exists_excellentFamily (hM : L.IsStronglyMinimal M)
    (hsmall : ∀ A : Set M, A.Finite → L.acl M A ≠ Set.univ) {k : ℕ} {S : Set (Fin k → M)}
    {C : (Fin k → M) → Set (M × M)} (hS : L.IsDefinableSetOver (∅ : Set M) S)
    (hC : L.DefinableOver (∅ : Set M) C)
    (h₁ : ∀ t ∈ S, (C t).Infinite ∧ {x | {y | (x, y) ∈ C t}.Infinite}.Finite)
    (h₂ : ∀ t ∈ S, {t' ∈ S | (C t ∩ C t').Infinite}.Finite)
    (h₃ : ∃ t ∈ S, (L.acl M).rk ∅ (range t) = 2) : Nonempty (ExcellentFamily L M) := by
  obtain ⟨t, ht, i, j, x, y, hP, hcl, hx, hy, ha, hb, hrk⟩ :=
    exists_generic_point_of_family hM hsmall hS hC h₁ h₂ h₃
  -- sets with finite fibres that express the dependence between `x`, `y`, `t i`, `t j`
  obtain ⟨S₁, N₁, hS₁, hm₁, hb₁⟩ := exists_definable_of_mem_acl (A := (∅ : Set M))
    (x := ![y, t i, t j]) (by rwa [empty_union, range_vec3])
  obtain ⟨S₂, N₂, hS₂, hm₂, hb₂⟩ := exists_definable_of_mem_acl (A := (∅ : Set M))
    (x := ![x, t i, t j]) (by rwa [empty_union, range_vec3])
  obtain ⟨S₃, N₃, hS₃, hm₃, hb₃⟩ := exists_definable_of_mem_acl (A := (∅ : Set M))
    (x := ![x, y, t j]) (by rwa [empty_union, range_vec3])
  obtain ⟨S₄, N₄, hS₄, hm₄, hb₄⟩ := exists_definable_of_mem_acl (A := (∅ : Set M))
    (x := ![x, y, t i]) (by rwa [empty_union, range_vec3])
  -- sets with finite fibres that express that `t` is algebraic over `t i`, `t j`
  choose T n hT hmT hbT using fun l => exists_definable_of_mem_acl (A := (∅ : Set M))
    (x := ![t i, t j]) (y := t l) (by
      rw [empty_union, range_vecCons_pair]; exact hcl (mem_range_self l))
  let Θ : M × M → Set (Fin k → M) := fun s =>
    {t' | t' ∈ S ∧ (t' i = s.1 ∧ t' j = s.2) ∧ ∀ l, (![s.1, s.2], t' l) ∈ T l}
  have hΘ : ∀ s, (Θ s).Finite := fun s => (Finite.pi' fun l =>
    finite_of_encard_le_coe (hbT l ![s.1, s.2])).subset fun t' ht' l => ht'.2.2 l
  let I : Set ((M × M) × (M × M)) := {z | (∃ t' : Fin k → M, t' ∈ Θ z.2 ∧ z.1 ∈ C t') ∧
    (![z.1.2, z.2.1, z.2.2], z.1.1) ∈ S₁ ∧ (![z.1.1, z.2.1, z.2.2], z.1.2) ∈ S₂ ∧
    (![z.1.1, z.1.2, z.2.2], z.2.1) ∈ S₃ ∧ (![z.1.1, z.1.2, z.2.1], z.2.2) ∈ S₄}
  have hI : L.IsDefinableSetOver (∅ : Set M) I := by
    change L.DefinableOver _ fun z : (M × M) × (M × M) => (∃ t' : Fin k → M, (t' ∈ S ∧
      (t' i = z.2.1 ∧ t' j = z.2.2) ∧ ∀ l, (![z.2.1, z.2.2], t' l) ∈ T l) ∧ z.1 ∈ C t') ∧
      (![z.1.2, z.2.1, z.2.2], z.1.1) ∈ S₁ ∧ (![z.1.1, z.2.1, z.2.2], z.1.2) ∈ S₂ ∧
      (![z.1.1, z.1.2, z.2.2], z.2.1) ∈ S₃ ∧ (![z.1.1, z.1.2, z.2.1], z.2.2) ∈ S₄
    fun_prop (disch := first | assumption | exact hT _)
  -- the curve with the parameter `s` is contained in the union of the finitely many `C t₁`,
  -- `t₁ ∈ Θ s`
  have hcurves : ∀ s, {s' | {P | (P, s) ∈ I ∧ (P, s') ∈ I}.Infinite}.Finite := by
    intro s
    refine (((hΘ s).biUnion fun t₁ ht₁ => h₂ t₁ ht₁.1).image fun t₂ => (t₂ i, t₂ j)).subset ?_
    intro s' hs'
    by_contra h₄
    have h₅ : ∀ t₁ ∈ Θ s, ∀ t₂ ∈ Θ s', (C t₁ ∩ C t₂).Finite := by
      intro t₁ ht₁ t₂ ht₂
      by_contra h₆
      exact h₄ ⟨t₂, mem_biUnion ht₁ ⟨ht₂.1, h₆⟩, Prod.ext ht₂.2.1.1 ht₂.2.1.2⟩
    refine hs' (((hΘ s).biUnion fun t₁ ht₁ => (hΘ s').biUnion fun t₂ ht₂ =>
      h₅ t₁ ht₁ t₂ ht₂).subset ?_)
    rintro P ⟨⟨⟨t₁, ht₁, hP₁⟩, -⟩, ⟨⟨t₂, ht₂, hP₂⟩, -⟩⟩
    exact mem_biUnion ht₁ (mem_biUnion ht₂ ⟨hP₁, hP₂⟩)
  -- the bounds for the fibres
  have hle : ∀ {n : ℕ} {B : Set M}, B.encard ≤ n → n ≤ N₁ + N₂ + N₃ + N₄ →
      B.encard ≤ (N₁ + N₂ + N₃ + N₄ : ℕ) := fun h h' => h.trans (by exact_mod_cast h')
  have e₁ : ∀ y s₁ s₂, {x | ((x, y), (s₁, s₂)) ∈ I}.encard ≤ N₁ := fun y s₁ s₂ => by
    refine (encard_le_encard ?_).trans (hb₁ ![y, s₁, s₂])
    exact fun x h => h.2.1
  have e₂ : ∀ x s₁ s₂, {y | ((x, y), (s₁, s₂)) ∈ I}.encard ≤ N₂ := fun x s₁ s₂ => by
    refine (encard_le_encard ?_).trans (hb₂ ![x, s₁, s₂])
    exact fun y h => h.2.2.1
  have e₃ : ∀ x y s₂, {s₁ | ((x, y), (s₁, s₂)) ∈ I}.encard ≤ N₃ := fun x y s₂ => by
    refine (encard_le_encard ?_).trans (hb₃ ![x, y, s₂])
    exact fun s₁ h => h.2.2.2.1
  have e₄ : ∀ x y s₁, {s₂ | ((x, y), (s₁, s₂)) ∈ I}.encard ≤ N₄ := fun x y s₁ => by
    refine (encard_le_encard ?_).trans (hb₄ ![x, y, s₁])
    exact fun s₂ h => h.2.2.2.2
  exact ⟨{
    I := I
    definable := hI
    N := N₁ + N₂ + N₃ + N₄
    encard_x_le := fun y s₁ s₂ => hle (e₁ y s₁ s₂) (by omega)
    encard_y_le := fun x s₁ s₂ => hle (e₂ x s₁ s₂) (by omega)
    encard_fst_le := fun x y s₂ => hle (e₃ x y s₂) (by omega)
    encard_snd_le := fun x y s₁ => hle (e₄ x y s₁) (by omega)
    finite_curves := hcurves
    finite_points := finite_points_of_finite_curves hM hsmall hI
      (fun x y s₁ => finite_of_encard_le_coe (e₄ x y s₁)) hcurves
    exists_rk_eq_three := ⟨x, y, t i, t j, ⟨⟨t, ⟨ht, ⟨rfl, rfl⟩, hmT⟩, hP⟩, hm₁, hm₂, hm₃, hm₄⟩,
      hrk⟩ }⟩

/-! ### Points and curves -/

namespace ExcellentFamily

variable (E : ExcellentFamily L M)

/-- If `(x, y)` lies on the curve with the parameter `(s₁, s₂)`, then `x` is algebraic over the
other three elements. -/
theorem x_mem_acl {x y s₁ s₂ : M} (h : ((x, y), (s₁, s₂)) ∈ E.I) : x ∈ L.acl M {y, s₁, s₂} := by
  refine mem_acl_of_finite (S := {x | ((x, y), (s₁, s₂)) ∈ E.I}) ?_
    (finite_of_encard_le_coe (E.encard_x_le y s₁ s₂)) h
  have hI := E.definable.mono (empty_subset {y, s₁, s₂})
  have hy : y ∈ L.dcl M {y, s₁, s₂} := (L.dcl M).le_closure _ (by simp)
  have h₁ : s₁ ∈ L.dcl M {y, s₁, s₂} := (L.dcl M).le_closure _ (by simp)
  have h₂ : s₂ ∈ L.dcl M {y, s₁, s₂} := (L.dcl M).le_closure _ (by simp)
  change L.DefinableOver _ fun x => ((x, y), (s₁, s₂)) ∈ E.I
  fun_prop (disch := assumption)

/-- If `(x, y)` lies on the curve with the parameter `(s₁, s₂)`, then `y` is algebraic over the
other three elements. -/
theorem y_mem_acl {x y s₁ s₂ : M} (h : ((x, y), (s₁, s₂)) ∈ E.I) : y ∈ L.acl M {x, s₁, s₂} := by
  refine mem_acl_of_finite (S := {y | ((x, y), (s₁, s₂)) ∈ E.I}) ?_
    (finite_of_encard_le_coe (E.encard_y_le x s₁ s₂)) h
  have hI := E.definable.mono (empty_subset {x, s₁, s₂})
  have hy : x ∈ L.dcl M {x, s₁, s₂} := (L.dcl M).le_closure _ (by simp)
  have h₁ : s₁ ∈ L.dcl M {x, s₁, s₂} := (L.dcl M).le_closure _ (by simp)
  have h₂ : s₂ ∈ L.dcl M {x, s₁, s₂} := (L.dcl M).le_closure _ (by simp)
  change L.DefinableOver _ fun y => ((x, y), (s₁, s₂)) ∈ E.I
  fun_prop (disch := assumption)

/-- If `(x, y)` lies on the curve with the parameter `(s₁, s₂)`, then `s₁` is algebraic over the
other three elements. -/
theorem fst_mem_acl {x y s₁ s₂ : M} (h : ((x, y), (s₁, s₂)) ∈ E.I) : s₁ ∈ L.acl M {x, y, s₂} := by
  refine mem_acl_of_finite (S := {s₁ | ((x, y), (s₁, s₂)) ∈ E.I}) ?_
    (finite_of_encard_le_coe (E.encard_fst_le x y s₂)) h
  have hI := E.definable.mono (empty_subset {x, y, s₂})
  have hy : x ∈ L.dcl M {x, y, s₂} := (L.dcl M).le_closure _ (by simp)
  have h₁ : y ∈ L.dcl M {x, y, s₂} := (L.dcl M).le_closure _ (by simp)
  have h₂ : s₂ ∈ L.dcl M {x, y, s₂} := (L.dcl M).le_closure _ (by simp)
  change L.DefinableOver _ fun s₁ => ((x, y), (s₁, s₂)) ∈ E.I
  fun_prop (disch := assumption)

/-- If `(x, y)` lies on the curve with the parameter `(s₁, s₂)`, then `s₂` is algebraic over the
other three elements. -/
theorem snd_mem_acl {x y s₁ s₂ : M} (h : ((x, y), (s₁, s₂)) ∈ E.I) : s₂ ∈ L.acl M {x, y, s₁} := by
  refine mem_acl_of_finite (S := {s₂ | ((x, y), (s₁, s₂)) ∈ E.I}) ?_
    (finite_of_encard_le_coe (E.encard_snd_le x y s₁)) h
  have hI := E.definable.mono (empty_subset {x, y, s₁})
  have hy : x ∈ L.dcl M {x, y, s₁} := (L.dcl M).le_closure _ (by simp)
  have h₁ : y ∈ L.dcl M {x, y, s₁} := (L.dcl M).le_closure _ (by simp)
  have h₂ : s₁ ∈ L.dcl M {x, y, s₁} := (L.dcl M).le_closure _ (by simp)
  change L.DefinableOver _ fun s₂ => ((x, y), (s₁, s₂)) ∈ E.I
  fun_prop (disch := assumption)

variable (hM : L.IsStronglyMinimal M)

include hM

/-- If `x`, `y`, `s₁` are independent, then there is a curve through the point `(x, y)` whose
parameter has the first component `s₁`. -/
theorem exists_mem {x y s₁ : M} (h : (L.acl M).rk ∅ {x, y, s₁} = 3) :
    ∃ s₂, ((x, y), (s₁, s₂)) ∈ E.I := by
  obtain ⟨x', y', s₁', s₂', hI, h'⟩ := E.exists_rk_eq_three
  have hS : L.IsDefinableSetOver (∅ : Set M)
      {v : Fin 3 → M | ∃ s₂, ((v 0, v 1), (v 2, s₂)) ∈ E.I} := by
    have hE := E.definable
    change L.DefinableOver _ fun v : Fin 3 → M => ∃ s₂, ((v 0, v 1), (v 2, s₂)) ∈ E.I
    fun_prop (disch := assumption)
  have h₁ : (L.acl M).rk ∅ {x', y', s₁'} = 3 :=
    (rk_triple_of_rk_eq_three hM h' (E.snd_mem_acl hI)).1
  exact (hM.mem_iff_mem hS (a := ![x', y', s₁']) (a' := ![x, y, s₁]) (by rwa [range_vec3])
    (by rwa [range_vec3])).1 ⟨s₂', hI⟩

/-- There are infinitely many curves through a point `P` whose coordinates are independent. -/
theorem infinite_params {P : M × M} (h : (L.acl M).rk ∅ {P.1, P.2} = 2) :
    {s | (P, s) ∈ E.I}.Infinite := by
  obtain ⟨x, y, s₁, s₂, hI, h'⟩ := E.exists_rk_eq_three
  obtain ⟨-, h₂, h₃⟩ := rk_triple_of_rk_eq_three hM h' (E.snd_mem_acl hI)
  exact infinite_fiber_of_rk_eq_two hM E.definable (P₀ := (x, y)) (s₀ := (s₁, s₂)) hI h₂
    (fun h => h₃ (h (.inl rfl))) h

/-- If there are infinitely many curves through the point `P`, then all but finitely many elements
are the first component of the parameter of a curve through `P`. -/
theorem finite_compl_fst {P : M × M} (h : {s | (P, s) ∈ E.I}.Infinite) :
    {s₁ | ¬ ∃ s₂, (P, (s₁, s₂)) ∈ E.I}.Finite := by
  have h₁ : L.IsDefinableSetOver (univ : Set M) {s₁ | ∃ s₂, (P, (s₁, s₂)) ∈ E.I} := by
    have hE := E.definable.mono (empty_subset univ)
    have hP₁ : P.1 ∈ L.dcl M univ := (L.dcl M).le_closure _ (mem_univ _)
    have hP₂ : P.2 ∈ L.dcl M univ := (L.dcl M).le_closure _ (mem_univ _)
    change L.DefinableOver _ fun s₁ => ∃ s₂, ((P.1, P.2), (s₁, s₂)) ∈ E.I
    fun_prop (disch := assumption)
  refine (hM.isMinimal.2 _ (isDefinableSetOver_iff_definable₁.1 h₁)).resolve_left fun h₂ => h ?_
  refine (h₂.biUnion (t := fun s₁ => (fun s₂ => (s₁, s₂)) '' {s₂ | (P, (s₁, s₂)) ∈ E.I})
    fun s₁ _ => ?_).subset ?_
  · exact (finite_of_encard_le_coe (E.encard_snd_le P.1 P.2 s₁)).image _
  · rintro ⟨s₁, s₂⟩ hs
    exact mem_biUnion (x := s₁) ⟨s₂, hs⟩ ⟨s₂, hs, rfl⟩

end ExcellentFamily

end Trichotomy
