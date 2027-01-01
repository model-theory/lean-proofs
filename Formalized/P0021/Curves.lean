module

public import Formalized.Common.DefinableOver
public import Formalized.Common.Trichotomy.Defs
import Formalized.Common.DefinableRelations
import Formalized.Common.ElementaryDefinable
import Formalized.Common.ElementaryTransfer
import Formalized.Common.Monster
import Formalized.Common.Monster.Saturated
import Formalized.Common.SortOver
import Formalized.Common.Trichotomy.Excellent
import Formalized.Common.Trichotomy.Pairs
import Formalized.Common.Trichotomy.StronglyMinimal

/-!
# Families of plane curves

Let `M` be a strongly minimal structure that is not locally modular. This file constructs a
definable family of plane curves in `M` in which there is a curve through almost any two points of
the plane (`P0021.PlaneFamily`, `P0021.exists_planeFamily`). It is the only place where we use that
`M` is not locally modular, and the only place where we use ranks and generic points.

A curve is given by a parameter `t` in the plane `M × M`, and `((x, y), t) ∈ I` means that the point
`(x, y)` lies on the curve with the parameter `t`. Finitely many curves have an infinite
intersection with a given curve, and for a given point `P` there are only finitely many points `Q`
such that infinitely many curves contain `P` and `Q`.

For the proof we go to an elementary extension of `M` that has elements that are not algebraic over
finite sets. There `Trichotomy.exists_excellentFamily` gives a family of curves, and a computation
of ranks shows that there is a curve through any two points with four independent coordinates. The
family in `M` consists of the points in `M` of this family.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language Trichotomy

universe u v w w'

namespace P0021

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- A definable family of plane curves in the strongly minimal structure `M` such that there is a
curve through almost any two points. -/
structure PlaneFamily where
  /-- The point `P` lies on the curve with the parameter `t`. -/
  I : Set ((M × M) × (M × M))
  /-- The family is definable with parameters. -/
  definable : L.IsDefinableSetOver (univ : Set M) I
  /-- The bound for the finite sets in the following conditions. -/
  N : ℕ
  /-- There are at most `N` points with a given second coordinate on a curve. -/
  encard_x_le : ∀ y t, {x | ((x, y), t) ∈ I}.encard ≤ N
  /-- There are at most `N` points with a given first coordinate on a curve. -/
  encard_y_le : ∀ x t, {y | ((x, y), t) ∈ I}.encard ≤ N
  /-- There are at most `N` curves through a point with a given second parameter. -/
  encard_fst_le : ∀ P t₂, {t₁ | (P, (t₁, t₂)) ∈ I}.encard ≤ N
  /-- There are at most `N` curves through a point with a given first parameter. -/
  encard_snd_le : ∀ P t₁, {t₂ | (P, (t₁, t₂)) ∈ I}.encard ≤ N
  /-- A curve has an infinite intersection with at most `N` curves. -/
  encard_curves_le : ∀ t, {t' | {P | (P, t) ∈ I ∧ (P, t') ∈ I}.Infinite}.encard ≤ N
  /-- For a point `P` there are at most `N` points `Q` such that more than `N` curves contain `P`
  and `Q`. -/
  encard_points_le : ∀ P, {Q | ¬ {t | (P, t) ∈ I ∧ (Q, t) ∈ I}.encard ≤ N}.encard ≤ N
  /-- For given `P` and `x` the number of all `y` such that no curve contains `P` and `(x, y)` is
  infinite or at most `N`. -/
  infinite_or_encard_le : ∀ P x, {y | ∀ t, ¬ ((P, t) ∈ I ∧ ((x, y), t) ∈ I)}.Infinite ∨
    {y | ∀ t, ¬ ((P, t) ∈ I ∧ ((x, y), t) ∈ I)}.encard ≤ N
  /-- There is a curve through almost any two points: for almost all `v`, `u`, `x`, `y` a curve
  contains `(u, v)` and `(x, y)`. -/
  generic : {v | {u | {x | {y | ∀ t, ¬ (((u, v), t) ∈ I ∧ ((x, y), t) ∈ I)}.Infinite}.Infinite}
    |>.Infinite}.Finite

variable {L M}

/-! ### Elementary extensions -/

section Extension

/-- A set of rank one in the plane is infinite, and only finitely many vertical lines have an
infinite intersection with it. -/
private theorem infinite_and_finite_of_hasRank_one {M : Type*} {D : Set (Fin 2 → M)}
    (h : HasRank 1 D) :
    D.Infinite ∧ ¬ {x | {y | ![x, y] ∈ D}.Infinite}.Infinite := by
  constructor
  · obtain ⟨σ, hσ⟩ := h.1
    refine fun hfin => hσ (((hfin.image fun P : Fin 2 → M => P ∘ σ).image fun v => v 0).subset ?_)
    rintro a ⟨v, hv⟩
    exact ⟨_, hv, rfl⟩
  · intro hinf
    refine h.2 ⟨id, Set.Infinite.mono (fun x hx => ?_) hinf⟩
    exact Set.Infinite.mono (fun y hy => ⟨![], _, hy, rfl⟩) hx

variable {L : Language.{u, v}} {M : Type w'} [L.Structure M] {N : Type w} [L.Structure N]
  (j : M ↪ₑ[L] N)

/-- In a saturated structure no finite set has an algebraic closure that is the whole structure. -/
private theorem acl_ne_univ [Infinite N] {κ : Cardinal.{w}} (hN : L.IsSaturated κ N) (hκ : ℵ₀ ≤ κ)
    {A : Set N} (hA : A.Finite) : L.acl N A ≠ Set.univ := by
  intro h
  obtain ⟨x, hx⟩ := hN.sInter_nonempty hκ (hA.mk_lt_aleph0.trans_le hκ) (J := Fin 1)
    (lift_mk_lt_of_finite hκ) (𝓕 := {X | A.Definable L X ∧ Xᶜ.Finite}) (fun X hX => hX.1)
    fun s hs => by
      have h₁ : (⋂₀ (s : Set (Set (Fin 1 → N))))ᶜ.Finite := by
        rw [compl_sInter]
        exact (s.finite_toSet.image _).sUnion (by
          rintro _ ⟨X, hX, rfl⟩
          exact (hs hX).2)
      rw [← compl_compl (⋂₀ (s : Set (Set (Fin 1 → N))))]
      exact h₁.infinite_compl.nonempty
  obtain ⟨D, hD, hfin, hxD⟩ : x 0 ∈ L.acl N A := h ▸ mem_univ _
  refine hx {y | y 0 ∈ D}ᶜ ⟨hD.compl, ?_⟩ hxD
  rw [compl_compl]
  exact hfin.of_injOn (f := fun y => y 0) (fun y hy => hy) fun y _ y' _ h =>
    funext fun i => by rwa [Subsingleton.elim i 0]

/-- A strongly minimal structure is strongly minimal for the language of all definable relations. -/
private theorem isStronglyMinimal_definableRel (hM : L.IsStronglyMinimal M) :
    (definableRel L M).IsStronglyMinimal M := by
  refine ⟨hM.1, fun n φ => ?_⟩
  have hφ : L.IsDefinableSetOver (univ : Set M) {v : Fin n ⊕ Fin 1 → M | φ.Realize v} :=
    isDefinableSetOver_definableRel_iff.1
      (isDefinableSetOver_iff_definable.2 (empty_definable_iff.2 ⟨φ, rfl⟩))
  refine hM.exists_encard_le_or (S := fun u : Fin n → M =>
    {y | φ.Realize (Sum.elim u fun _ => y)}) ?_
  · change L.DefinableOver univ fun u : Fin n → M =>
      {y | (Sum.elim u fun _ : Fin 1 => y) ∈ {v | φ.Realize v}}
    fun_prop (disch := assumption)

variable (hN : L.IsStronglyMinimal N)

include hN

/-- An infinite definable subset of an elementary extension of `M` has infinitely many elements
in `M`. -/
private theorem infinite_preimage [Infinite M] {S : Set N}
    (hS : L.IsDefinableSetOver (univ : Set N) S) (h : S.Infinite) : (j ⁻¹' S).Infinite := by
  have h₁ : Sᶜ.Finite := (hN.isMinimal.2 _ (isDefinableSetOver_iff_definable₁.1 hS)).resolve_left h
  have h₂ : (j ⁻¹' Sᶜ).Finite := h₁.preimage j.injective.injOn
  rw [preimage_compl] at h₂
  exact fun h₃ => infinite_univ ((h₃.union h₂).subset (union_compl_self _).ge)

/-- An infinite set of tuples from `N` that is definable over `M` has infinitely many elements
in `M`. -/
private theorem infinite_comp [Infinite M] {k : ℕ} {S : Set (Fin k → N)}
    (hS : L.IsDefinableSetOver (Set.range j) S) (h : S.Infinite) :
    {v : Fin k → M | j ∘ v ∈ S}.Infinite := by
  -- one of the projections is infinite
  obtain ⟨i, hi⟩ : ∃ i, ((fun v : Fin k → N => v i) '' S).Infinite := by
    by_contra! h₁
    exact h ((Finite.pi' h₁).subset fun v hv i => ⟨v, hv, rfl⟩)
  have h₁ : L.IsDefinableSetOver (Set.range j) ((fun v : Fin k → N => v i) '' S) := by
    change L.DefinableOver _ fun x => ∃ v, v ∈ S ∧ v i = x
    fun_prop (disch := assumption)
  refine Infinite.of_image (fun v : Fin k → M => v i)
    ((infinite_preimage j hN (h₁.mono (subset_univ _)) hi).mono fun a ha => ?_)
  have ha' : j a ∈ L.dcl N (Set.range j) := (L.dcl N).le_closure _ (mem_range_self a)
  obtain ⟨v, hv, hv'⟩ := j.exists_comp_mem (S := {v : Fin k → N | v ∈ S ∧ v i = j a}) (by
    change L.DefinableOver _ fun v : Fin k → N => v ∈ S ∧ v i = j a
    fun_prop (disch := assumption)) ha
  exact ⟨v, hv, j.injective hv'⟩

omit hN in
/-- The rank of a set of tuples from `M` does not become smaller in an extension. -/
private theorem iteratedInfinite_map {m : ℕ} {Y : Set (Fin m → M)} {Y' : Set (Fin m → N)}
    (h : ∀ y ∈ Y, j ∘ y ∈ Y') (hY : IteratedInfinite Y) : IteratedInfinite Y' := by
  induction m with
  | zero => exact hY.elim fun y hy => ⟨_, h y hy⟩
  | succ m ih =>
    refine (Set.Infinite.image j.injective.injOn hY).mono ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ih (fun y hy => ?_) ha
    have h₁ := h _ hy
    rwa [Fin.comp_cons] at h₁

/-- The rank of a set of tuples from `N` that is definable over `M` does not become smaller if we
consider only the points in `M`. -/
private theorem iteratedInfinite_comp [Infinite M] {m : ℕ} {Y : Set (Fin m → N)}
    (hY : L.IsDefinableSetOver (Set.range j) Y) (h : IteratedInfinite Y) :
    IteratedInfinite {y : Fin m → M | j ∘ y ∈ Y} := by
  induction m with
  | zero => exact j.exists_comp_mem hY h
  | succ m ih =>
    have h₁ : L.IsDefinableSetOver (Set.range j)
        {a : N | IteratedInfinite {y | (Fin.cons a y : Fin _ → N) ∈ Y}} := by
      refine hN.definableOver_iteratedInfinite (Y := fun a : N => {y : Fin m → N |
        (Fin.cons a y : Fin (m + 1) → N) ∈ Y}) ?_
      fun_prop (disch := assumption)
    refine (infinite_preimage j hN (h₁.mono (subset_univ _)) h).mono fun a ha => ?_
    have ha' : j a ∈ L.dcl N (Set.range j) := (L.dcl N).le_closure _ (mem_range_self a)
    have h₂ := ih (Y := {y | (Fin.cons (j a) y : Fin _ → N) ∈ Y}) (by
      change L.DefinableOver _ fun y : Fin m → N => (Fin.cons (j a) y : Fin (m + 1) → N) ∈ Y
      fun_prop (disch := assumption)) ha
    change IteratedInfinite {y : Fin m → M | j ∘ (Fin.cons a y : Fin (m + 1) → M) ∈ Y}
    simp only [Fin.comp_cons]
    exact h₂

include j in
/-- If there is in `M` a family of plane curves as in the definition of local modularity that is
definable without parameters, then there is an excellent family in a saturated extension of `M`. -/
private theorem exists_excellentFamily_extension [Infinite M]
    (hsmall : ∀ A : Set N, A.Finite → L.acl N A ≠ Set.univ) {k : ℕ} {S : Set (Fin k → M)}
    {C : Set (Fin k ⊕ Fin 2 → M)} (hS : L.IsDefinableSetOver (∅ : Set M) S)
    (hC : L.IsDefinableSetOver (∅ : Set M) C) (h₁ : HasRank 2 S)
    (h₂ : ∀ s ∈ S, HasRank 1 {P : Fin 2 → M | Sum.elim s P ∈ C})
    (h₃ : ∀ s ∈ S, {s' ∈ S | {P : Fin 2 → M | Sum.elim s P ∈ C ∧
      Sum.elim s' P ∈ C}.Infinite}.Finite) : Nonempty (ExcellentFamily L N) := by
  obtain ⟨S', hS', hSS'⟩ := j.exists_isDefinableSetOver_comp hS
  obtain ⟨C', hC', hCC'⟩ := j.exists_isDefinableSetOver_comp hC
  rw [image_empty] at hS' hC'
  replace hCC' (s : Fin k → M) (P : Fin 2 → M) :
      Sum.elim (j ∘ s) (j ∘ P) ∈ C' ↔ Sum.elim s P ∈ C := by
    rw [← hCC', Sum.comp_elim]
  have hS'' := hS'.mono (empty_subset (Set.range j))
  have hC'' := hC'.mono (empty_subset (Set.range j))
  have hvec (x y : M) : j ∘ ![x, y] = ![j x, j y] := by
    ext i
    exact Fin.cases rfl (fun i => by rw [Subsingleton.elim i 0]; rfl) i
  have hinj {k : ℕ} : Function.Injective fun v : Fin k → M => j ∘ v := j.injective.comp_left
  let D (s : Fin k → N) : Set (N × N) := {p | Sum.elim s ![p.1, p.2] ∈ C'}
  have hD : L.DefinableOver (∅ : Set N) D := by
    refine .ofPred ?_
    exact hC'.comp (g := fun p : (Fin k → N) × N × N => Sum.elim p.1 ![p.2.1, p.2.2])
      (by fun_prop)
  have hDj := hD.mono (empty_subset (Set.range j))
  have hDinf {s s' : Fin k → N} : (D s ∩ D s').Infinite ↔
      {P : Fin 2 → N | Sum.elim s P ∈ C' ∧ Sum.elim s' P ∈ C'}.Infinite := by
    refine (not_congr finite_vecCons_pair_iff).symm.trans
      (iff_of_eq (congrArg Set.Infinite (Set.ext fun P => ?_)))
    have h : ![P 0, P 1] = P := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    simp only [D, mem_inter_iff, mem_ofPred_eq, h]
  have hu (x : N) : x ∈ L.dcl N (univ : Set N) := (L.dcl N).le_closure _ (mem_univ x)
  have hju (x : M) : j x ∈ L.dcl N (Set.range j) := (L.dcl N).le_closure _ (mem_range_self x)
  have hDu := hD.mono (empty_subset (univ : Set N))
  refine exists_excellentFamily hN hsmall hS' hD ?_ ?_ ?_
  · -- the curves have rank one
    refine fun s hs => and_congr_right' not_infinite |>.1 (j.forall_of_forall_comp
      (P := fun s => s ∈ S' → (D s).Infinite ∧ ¬ {x | {y | (x, y) ∈ D s}.Infinite}.Infinite)
      ?_ (fun s hs => ?_) s hs)
    · refine .imp hS'' (.and (definableOver_infinite_pair hN hDj) (.not ?_))
      refine hN.definableOver_infinite_elem (P := fun s x => {y | (x, y) ∈ D s}.Infinite) ?_
      refine hN.definableOver_infinite_elem (P := fun (p : (Fin k → N) × N) y =>
        (p.2, y) ∈ D p.1) ?_
      fun_prop
    · obtain ⟨h₄, h₅⟩ := infinite_and_finite_of_hasRank_one (h₂ s ((hSS' s).1 hs))
      constructor
      · rw [← inter_self (D _), hDinf]
        refine (h₄.image hinj.injOn).mono ?_
        rintro _ ⟨P, hP, rfl⟩
        exact ⟨(hCC' s P).2 hP, (hCC' s P).2 hP⟩
      · intro hinf
        refine h₅ ((infinite_preimage j hN ?_ hinf).mono fun x hx =>
          (infinite_preimage j hN ?_ hx).mono fun y hy => ?_)
        · refine hN.definableOver_infinite_elem (P := fun x y => (x, y) ∈ D (j ∘ s)) ?_
          fun_prop (disch := apply hu)
        · change L.DefinableOver univ fun y => (j x, y) ∈ D (j ∘ s)
          fun_prop (disch := apply hu)
        · refine (hCC' s ![x, y]).1 ?_
          rw [hvec]
          exact hy
  · -- a curve has an infinite intersection with only finitely many others
    have hE : L.DefinableOver (Set.range j) fun p : (Fin k → N) × (Fin k → N) =>
        {P : Fin 2 → N | Sum.elim p.1 P ∈ C' ∧ Sum.elim p.2 P ∈ C'} := by
      fun_prop (disch := assumption)
    refine fun s hs => not_infinite.1 (j.forall_of_forall_comp
      (P := fun s => s ∈ S' → ¬ {s' | s' ∈ S' ∧ (D s ∩ D s').Infinite}.Infinite)
      ?_ (fun s hs hinf => ?_) s hs)
    · simp only [hDinf]
      refine .imp hS'' (.not (hN.definableOver_infinite (.ofPred (.and (by
        fun_prop (disch := assumption)) ?_))))
      exact hN.definableOver_infinite hE
    · simp only [hDinf] at hinf
      refine infinite_comp j hN ?_ hinf ((h₃ s ((hSS' s).1 hs)).subset fun s' hs' => ?_)
      · refine .and (by fun_prop (disch := assumption)) ?_
        refine (hN.definableOver_infinite hE).comp (g := fun s' : Fin k → N => (j ∘ s, s')) ?_
        exact .prodMk (.const_tuple fun i => hju (s i)) .id
      · refine ⟨(hSS' s').1 hs'.1, (infinite_comp j hN ?_ hs'.2).mono fun P hP => ?_⟩
        · refine hE.isDefinableSetOver (x := (j ∘ s, j ∘ s')) ?_
          exact .prodMk (.const_tuple fun i => hju (s i)) (.const_tuple fun i => hju (s' i))
        · exact ⟨(hCC' s P).1 hP.1, (hCC' s' P).1 hP.2⟩
  · -- the set of parameters has rank two
    have hr := fun m => hN.rankGE_iff (A := ∅) (fun F hF => by
      rw [empty_union]; exact hsmall F hF) hS' m
    have h₄ (m : ℕ) (σ : Fin m → Fin k) :
        L.IsDefinableSetOver (Set.range j) ((fun x : Fin k → N => x ∘ σ) '' S') := by
      change L.DefinableOver _ fun y : Fin m → N => ∃ x, x ∈ S' ∧ (fun i => x (σ i)) = y
      fun_prop (disch := assumption)
    obtain ⟨s, hs, h₅⟩ := (hr 2).1 (by
      obtain ⟨σ, hσ⟩ := h₁.1
      refine ⟨σ, iteratedInfinite_map j ?_ hσ⟩
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨j ∘ x, (hSS' x).2 hx, rfl⟩)
    refine ⟨s, hs, le_antisymm ?_ h₅⟩
    by_contra h₆
    obtain ⟨σ, hσ⟩ := (hr 3).2 ⟨s, hs, not_le.1 h₆⟩
    refine h₁.2 ⟨σ, ?_⟩
    have h₇ := iteratedInfinite_comp j hN (h₄ 3 σ) hσ
    have h₈ : {y : Fin 3 → M | j ∘ y ∈ (fun x : Fin k → N => x ∘ σ) '' S'} =
        (fun x : Fin k → M => x ∘ σ) '' S := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, hxy⟩ := j.exists_comp_mem (S := {x | x ∈ S' ∧ x ∘ σ = j ∘ y}) (by
          change L.DefinableOver _ fun x : Fin k → N => x ∈ S' ∧
            (fun i => x (σ i)) = fun i => j (y i)
          fun_prop (disch := first | assumption | apply hju)) hy
        exact ⟨x, (hSS' x).1 hx, hinj hxy⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨j ∘ x, (hSS' x).2 hx, rfl⟩
    rwa [h₈] at h₇

end Extension

/-! ### A curve through two generic points -/

section Generic

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- In an excellent family there is a curve through any two points with four independent
coordinates. So the set of the quadruples `(v, u, x, y)` such that no curve contains the points
`(u, v)` and `(x, y)` has a rank smaller than four. -/
private theorem not_iteratedInfinite (hM : L.IsStronglyMinimal M)
    (hsmall : ∀ A : Set M, A.Finite → L.acl M A ≠ Set.univ) (E : ExcellentFamily L M) :
    ¬ IteratedInfinite {w : Fin 4 → M | ∀ s t : M,
      ¬ (((w 1, w 0), (s, t)) ∈ E.I ∧ ((w 2, w 3), (s, t)) ∈ E.I)} := by
  have hc := hM.isPregeometry_acl
  have hE := E.definable
  obtain ⟨u, v, s, t, h₁, h₂⟩ := E.exists_rk_eq_three
  -- a second generic point on the curve
  have hC : L.IsDefinableSetOver ({s, t} : Set M) {P : M × M | (P, (s, t)) ∈ E.I} := by
    have hs : s ∈ L.dcl M {s, t} := (L.dcl M).le_closure _ (by simp)
    have ht : t ∈ L.dcl M {s, t} := (L.dcl M).le_closure _ (by simp)
    have hE := E.definable.mono (empty_subset {s, t})
    change L.DefinableOver _ fun P : M × M => (P, (s, t)) ∈ E.I
    fun_prop (disch := assumption)
  have hCinf : {P : M × M | (P, (s, t)) ∈ E.I}.Infinite := by
    intro hfin
    have h₃ := subset_acl_of_finite hC hfin h₁
    have h₄ : (L.acl M).rk ∅ {u, v, s, t} ≤ (L.acl M).rk ∅ {s, t} := by
      refine hc.rk_mono (toFinite _) ?_
      rw [empty_union]
      exact insert_subset (h₃ (by simp)) (insert_subset (h₃ (by simp)) ((L.acl M).le_closure _))
    have h₅ := (L.acl M).rk_pair_le_two ∅ s t
    omega
  obtain ⟨⟨x, y⟩, h₃, h₄⟩ := exists_not_subset_acl_pair hM (A := {u, v, s, t})
    (fun F hF => hsmall _ ((toFinite _).union hF)) (hC.mono (subset_univ _)) hCinf
  -- the curve is algebraic over the two points
  have h₅ : {s, t} ⊆ L.acl M {u, v, x, y} := by
    by_contra h₅
    have hT : L.IsDefinableSetOver ({u, v, x, y} : Set M)
        {z : M × M | ((u, v), z) ∈ E.I ∧ ((x, y), z) ∈ E.I} := by
      have hu : u ∈ L.dcl M {u, v, x, y} := (L.dcl M).le_closure _ (by simp)
      have hv : v ∈ L.dcl M {u, v, x, y} := (L.dcl M).le_closure _ (by simp)
      have hx : x ∈ L.dcl M {u, v, x, y} := (L.dcl M).le_closure _ (by simp)
      have hy : y ∈ L.dcl M {u, v, x, y} := (L.dcl M).le_closure _ (by simp)
      have hE := E.definable.mono (empty_subset {u, v, x, y})
      change L.DefinableOver _ fun z : M × M => ((u, v), z) ∈ E.I ∧ ((x, y), z) ∈ E.I
      fun_prop (disch := assumption)
    have h₆ : {z : M × M | ((u, v), z) ∈ E.I ∧ ((x, y), z) ∈ E.I}.Infinite := fun hfin =>
      h₅ (subset_acl_of_finite hT hfin (s := (s, t)) ⟨h₁, h₃⟩)
    have hQ : L.IsDefinableSetOver ({u, v} : Set M)
        {Q : M × M | {z | ((u, v), z) ∈ E.I ∧ (Q, z) ∈ E.I}.Infinite} := by
      have hu : u ∈ L.dcl M {u, v} := (L.dcl M).le_closure _ (by simp)
      have hv : v ∈ L.dcl M {u, v} := (L.dcl M).le_closure _ (by simp)
      have hE := E.definable.mono (empty_subset {u, v})
      refine definableOver_infinite_pair hM (S := fun Q : M × M =>
        {z | ((u, v), z) ∈ E.I ∧ (Q, z) ∈ E.I}) ?_
      fun_prop (disch := assumption)
    refine h₄ ((subset_acl_of_finite hQ (E.finite_points (u, v)) (s := (x, y)) h₆).trans
      ((L.acl M).monotone ?_))
    exact insert_subset (by simp) (singleton_subset_iff.2 (by simp))
  -- so the coordinates of the two points are independent
  have hr : range ![v, u, x, y] = {u, v, x, y} := by
    ext a; simp [eq_comm]; tauto
  have h₆ : (L.acl M).rk ∅ (range ![v, u, x, y]) = (4 : ℕ) := by
    refine le_antisymm ?_ ?_
    · refine (ClosureOperator.rk_le_ncard (finite_range _)).trans ?_
      rw [← image_univ]
      exact (ncard_image_le).trans (by simp)
    · have h₇ := hc.rk_union (A := ∅) (S := {u, v, s, t}) (T := {x, y}) (toFinite _) (toFinite _)
      have h₈ : 1 ≤ (L.acl M).rk {u, v, s, t} {x, y} := hc.one_le_rk (toFinite _) h₄
      rw [h₂, empty_union] at h₇
      have h₉ : (L.acl M).rk ∅ ({u, v, s, t} ∪ {x, y}) ≤ (L.acl M).rk ∅ {u, v, x, y} := by
        refine hc.rk_mono (toFinite _) ?_
        rw [empty_union]
        have h := (L.acl M).le_closure {u, v, x, y}
        rintro a ((rfl | rfl | ha) | (rfl | rfl))
        · exact h (by simp)
        · exact h (by simp)
        · exact h₅ ha
        · exact h (by simp)
        · exact h (by simp)
      rw [hr]
      omega
  refine fun hinf => (hM.mem_iff_iteratedInfinite ?_ h₆).2 hinf s t ⟨h₁, h₃⟩
  change L.DefinableOver _ fun w : Fin 4 → M => ∀ s t : M,
    ¬ (((w 1, w 0), (s, t)) ∈ E.I ∧ ((w 2, w 3), (s, t)) ∈ E.I)
  fun_prop (disch := assumption)

end Generic

/-! ### The family in `M` -/

/-- A bound for the size of the members of a definable family of finite sets of pairs. -/
private theorem exists_encard_le_pair {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hM : L.IsStronglyMinimal M) {X : Type*} [PlotSpace L M X] {m : ℕ} {π : (Fin m → M) → X}
    (hπ : L.DefinableOver (univ : Set M) π) (hπ' : Function.Surjective π) {A : X → Set (M × M)}
    (hA : L.DefinableOver (univ : Set M) A) :
    ∃ N : ℕ, ∀ c, (A c).Infinite ∨ (A c).encard ≤ N := by
  obtain ⟨N, hN⟩ := hM.exists_infinite_or_encard_le
    (S := fun c => {v : Fin 2 → M | (v 0, v 1) ∈ A (π c)}) (by fun_prop)
  refine ⟨N, fun c => ?_⟩
  obtain ⟨c, rfl⟩ := hπ' c
  refine (hN c).imp finite_vecCons_pair_iff.not.1 fun h => le_trans (le_of_eq ?_) h
  have h₁ := (finTwoArrowEquiv M).injective.encard_image {v : Fin 2 → M | (v 0, v 1) ∈ A (π c)}
  rw [← h₁]
  congr 1
  ext p
  constructor
  · exact fun hp => ⟨![p.1, p.2], hp, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact hv

/-- **Families of plane curves.** In a strongly minimal structure that is not locally modular there
is a definable family of plane curves such that there is a curve through almost any two points. -/
theorem exists_planeFamily {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hM : L.IsStronglyMinimal M) (hlm : ¬ IsLocallyModular L M) : Nonempty (PlaneFamily L M) := by
  have : Infinite M := hM.1
  obtain ⟨k, S, C, hS, hC, h₁, h₂, h₃⟩ := not_not.1 hlm
  -- a saturated extension for the language of all definable relations
  obtain ⟨N, _, ⟨j⟩, hN⟩ := exists_isMonster.{0, w, w, w} (L := definableRel L M) M ℵ₀
  have hM' := isStronglyMinimal_definableRel hM
  have hN' := j.elementarilyEquivalent.isStronglyMinimal_iff.1 hM'
  have : Infinite N := hN'.1
  have hsmall := fun (A : Set N) (hA : A.Finite) => acl_ne_univ hN.isSaturated le_rfl hA
  obtain ⟨E⟩ := exists_excellentFamily_extension j hN' hsmall
    (isDefinableSetOver_definableRel_iff.2 (isDefinableSetOver_iff_definable.2 hS))
    (isDefinableSetOver_definableRel_iff.2 (isDefinableSetOver_iff_definable.2 hC)) h₁ h₂ h₃
  -- the points in `M` of the family
  let e : M × M → N × N := Prod.map j j
  have he : Function.Injective e := j.injective.prodMap j.injective
  let I : Set ((M × M) × (M × M)) := {z | (e z.1, e z.2) ∈ E.I}
  have hI : L.IsDefinableSetOver (univ : Set M) I := by
    have hE := E.definable
    have h₄ := isDefinableSetOver_definableRel_iff.1 (j.isDefinableSetOver_comp (A := ∅)
      (S := {w : Fin 4 → N | ((w 0, w 1), (w 2, w 3)) ∈ E.I}) (by
        rw [image_empty]
        change (definableRel L M).DefinableOver _ fun w : Fin 4 → N =>
          ((w 0, w 1), (w 2, w 3)) ∈ E.I
        fun_prop (disch := assumption)))
    exact h₄.comp (g := fun z : (M × M) × (M × M) => ![z.1.1, z.1.2, z.2.1, z.2.2]) (by fun_prop)
  have hpre {A : Set (M × M)} {B : Set (N × N)} (h : ∀ p ∈ A, e p ∈ B) (hA : A.Infinite) :
      B.Infinite := (hA.image he.injOn).mono (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)
  -- bounds for the finite sets
  have hπ : L.DefinableOver (univ : Set M) fun c : Fin 2 → M => (c 0, c 1) := by fun_prop
  have hπ' : Function.Surjective fun c : Fin 2 → M => (c 0, c 1) := fun p => ⟨![p.1, p.2], rfl⟩
  have hinf : L.DefinableOver (univ : Set M) fun p : (M × M) × (M × M) =>
      {P | (P, p.1) ∈ I ∧ (P, p.2) ∈ I}.Infinite :=
    definableOver_infinite_pair hM (by fun_prop (disch := assumption))
  obtain ⟨N₁, hN₁⟩ := exists_encard_le_pair hM hπ hπ'
    (A := fun t => {t' | {P | (P, t) ∈ I ∧ (P, t') ∈ I}.Infinite}) (.ofPred hinf)
  obtain ⟨N₂, hN₂⟩ := exists_encard_le_pair hM (X := (M × M) × (M × M)) (m := 4)
    (π := fun c => ((c 0, c 1), (c 2, c 3))) (by fun_prop)
    (fun p => ⟨![p.1.1, p.1.2, p.2.1, p.2.2], rfl⟩)
    (A := fun p => {t | (p.1, t) ∈ I ∧ (p.2, t) ∈ I}) (by fun_prop (disch := assumption))
  have hinf' : L.DefinableOver (univ : Set M) fun p : (M × M) × (M × M) =>
      {t | (p.1, t) ∈ I ∧ (p.2, t) ∈ I}.Infinite :=
    definableOver_infinite_pair hM (by fun_prop (disch := assumption))
  obtain ⟨N₃, hN₃⟩ := exists_encard_le_pair hM hπ hπ'
    (A := fun P => {Q | {t | (P, t) ∈ I ∧ (Q, t) ∈ I}.Infinite}) (.ofPred hinf')
  obtain ⟨N₄, hN₄⟩ := hM.exists_infinite_or_encard_le (k := 1) (m := 3)
    (S := fun c => {y | ∀ t : M × M, ¬ (((c 0, c 1), t) ∈ I ∧ ((c 2, y 0), t) ∈ I)})
    (by fun_prop (disch := assumption))
  let N₀ := E.N + N₁ + N₂ + N₃ + N₄
  have hle {a : ℕ} (h : a ≤ N₀) {Y : Type w} {A : Set Y} (hA : A.encard ≤ a) : A.encard ≤ N₀ :=
    hA.trans (by exact_mod_cast h)
  have hle' {A : Set M} {B : Set N} (h : ∀ a ∈ A, j a ∈ B) (hB : B.encard ≤ E.N) :
      A.encard ≤ N₀ := by
    refine hle (a := E.N) (by omega) (le_trans ?_ hB)
    rw [← j.injective.encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨a, ha, rfl⟩
    exact h a ha
  refine ⟨{
    I := I
    definable := hI
    N := N₀
    encard_x_le := fun y t => hle' (fun x hx => hx) (E.encard_x_le (j y) (j t.1) (j t.2))
    encard_y_le := fun x t => hle' (fun y hy => hy) (E.encard_y_le (j x) (j t.1) (j t.2))
    encard_fst_le := fun P t => hle' (fun s hs => hs) (E.encard_fst_le (j P.1) (j P.2) (j t))
    encard_snd_le := fun P s => hle' (fun t ht => ht) (E.encard_snd_le (j P.1) (j P.2) (j s))
    encard_curves_le := fun t => hle (a := N₁) (by omega) ((hN₁ t).resolve_left fun h => ?_)
    encard_points_le := fun P => hle (a := N₃) (by omega) (le_trans
      (encard_le_encard fun Q hQ => ?_) ((hN₃ P).resolve_left fun h => ?_))
    infinite_or_encard_le := fun P x => ?_
    generic := ?_ }⟩
  · exact hpre (fun t' ht' => hpre (fun P hP => hP) ht') h (E.finite_curves (e t))
  · exact (hN₂ (P, Q)).resolve_right fun h => hQ (hle (a := N₂) (by omega) h)
  · exact hpre (fun Q hQ => hpre (fun t ht => ht) hQ) h (E.finite_points (e P))
  · have h₄ : {y : Fin 1 → M | ∀ t : M × M, ¬ ((P, t) ∈ I ∧ ((x, y 0), t) ∈ I)} =
        (fun (y : M) (_ : Fin 1) => y) '' {y | ∀ t, ¬ ((P, t) ∈ I ∧ ((x, y), t) ∈ I)} := by
      ext y
      constructor
      · exact fun hy => ⟨y 0, hy, funext fun i => by rw [Subsingleton.elim i 0]⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
    have hinj : Function.Injective fun (y : M) (_ : Fin 1) => y := fun y y' h => congrFun h 0
    refine (hN₄ ![P.1, P.2, x]).imp (fun h => ?_) fun h => hle (a := N₄) (by omega) ?_
    · change {y : Fin 1 → M | ∀ t : M × M, ¬ ((P, t) ∈ I ∧ ((x, y 0), t) ∈ I)}.Infinite at h
      rw [h₄] at h
      exact h.of_image
    · change {y : Fin 1 → M | ∀ t : M × M, ¬ ((P, t) ∈ I ∧ ((x, y 0), t) ∈ I)}.encard ≤ _ at h
      rwa [h₄, hinj.encard_image] at h
  · -- a curve through two points of `M` can be chosen in `M`
    by_contra hinf
    refine not_iteratedInfinite hN' hsmall E (iteratedInfinite_map j
      (Y := {w : Fin 4 → M | ∀ t, ¬ (((w 1, w 0), t) ∈ I ∧ ((w 2, w 3), t) ∈ I)}) ?_ ?_)
    · intro w hw s t hst
      have hju (x : M) : j x ∈ (definableRel L M).dcl N (Set.range j) :=
        ((definableRel L M).dcl N).le_closure _ (mem_range_self x)
      have hE := E.definable.mono (empty_subset (Set.range j))
      obtain ⟨z, hz⟩ := j.exists_comp_mem (S := {z : Fin 2 → N |
          ((j (w 1), j (w 0)), (z 0, z 1)) ∈ E.I ∧ ((j (w 2), j (w 3)), (z 0, z 1)) ∈ E.I}) (by
        change (definableRel L M).DefinableOver _ fun z : Fin 2 → N =>
          ((j (w 1), j (w 0)), (z 0, z 1)) ∈ E.I ∧ ((j (w 2), j (w 3)), (z 0, z 1)) ∈ E.I
        fun_prop (disch := first | assumption | apply hju)) ⟨![s, t], hst⟩
      exact hw (z 0, z 1) hz
    · exact Set.Infinite.mono (fun v hv => Set.Infinite.mono (fun u hu => Set.Infinite.mono
        (fun x hx => Set.Infinite.mono (fun y hy => ⟨![], hy⟩) hx) hu) hv) hinf

end P0021
