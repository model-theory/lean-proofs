module

public import Formalized.Common.DefinableRelations
public import Formalized.P0021.Field.Defs
public import Formalized.P0021.Field.MinimalSort
public import Formalized.P0021.Field.Transfer

/-!
# An interpreted field as a sort, and compositions of interpretations

Let the field `F` be interpreted in the structure `M` (`Trichotomy.InterpRing`). Then `F` is a sort
of `M` with definable operations (`P0021.ringSort`, `P0021.definableFieldSort`), and the subsets of
powers of `F` that are definable in `M` are definable as subsets of powers of this sort
(`P0021.isDefinableSetOver_of_isDefinable`).

The file also has the following constructions.

* `P0021.mapRing`: we may replace the interpreted ring by an isomorphic one.
* `P0021.changeLanguage`, `P0021.ofDefinableRel`: we may change the language of `M`, if the same
  sets remain definable.
* `P0021.compReduct`, `P0021.compRing`: if `M` is interpreted in a structure `K`, and a structure or
  a ring is interpreted in `M`, then it is interpreted in `K`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v u' v' w w' w₁ u₂ v₂ w₂

namespace P0021

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- A condition that is equivalent to a definable one is definable. -/
theorem _root_.FirstOrder.Language.DefinableOver.congr {X : Type*} [PlotSpace L M X] {A : Set M}
    {P Q : X → Prop} (hP : L.DefinableOver A P) (h : ∀ x, P x ↔ Q x) : L.DefinableOver A Q :=
  (congrArg _ (funext fun x => propext (h x))).mp hP

/-! ### Isomorphic rings, and changes of the language -/

/-- If a ring is interpreted in `M`, then so are all rings that are isomorphic to it. -/
def mapRing {F : Type w'} [Ring F] {F' : Type w₁} [Ring F'] (D : Trichotomy.InterpRing L M F)
    (e : F ≃+* F') : Trichotomy.InterpRing L M F' where
  n := D.n
  carrier := D.carrier
  proj u := e (D.proj u)
  surjOn x _ := by
    obtain ⟨u, hu, h⟩ := D.surjOn (mem_univ (e.symm x))
    exact ⟨u, hu, (congrArg e h).trans (e.apply_symm_apply x)⟩
  definable_carrier := D.definable_carrier
  definable_eq := by simpa only [e.injective.eq_iff] using D.definable_eq
  definable_add := by simpa only [← map_add, e.injective.eq_iff] using D.definable_add
  definable_mul := by simpa only [← map_mul, e.injective.eq_iff] using D.definable_mul

theorem definable_of_definableRel {α : Type} [Finite α] {S : Set (α → M)}
    (hS : (univ : Set M).Definable (definableRel L M) S) : (univ : Set M).Definable L S := by
  obtain ⟨s, c, R, -, hR, rfl⟩ := (isDefinableSetOver_iff_definable.2 hS).exists_family
  have h₁ : L.IsDefinableSetOver (univ : Set M) {z : Fin s ⊕ α → M |
      z ∘ Sum.inr ∈ R (z ∘ Sum.inl)} :=
    isDefinableSetOver_definableRel_iff.1 (DefinableOver.mem
      (E := fun z : Fin s ⊕ α → M => R (z ∘ Sum.inl)) (f := fun z => z ∘ Sum.inr)
      (hR.comp (by fun_prop)) (by fun_prop))
  refine isDefinableSetOver_iff_definable.1 (DefinableOver.comp h₁
    (g := fun x : α → M => Sum.elim c x) (.sumElim (.const_tuple fun i =>
      (L.dcl M).le_closure _ (mem_univ (c i))) .id))

/-- If the sets that are definable in `M` for one language are definable for another one, then a
ring that is interpreted for the first language is interpreted for the second one. -/
def changeLanguage {L₁ : Language.{u', v'}} [L₁.Structure M] {F : Type w'} [Ring F]
    (h : ∀ {α : Type} [Finite α] {S : Set (α → M)}, (univ : Set M).Definable L₁ S →
      (univ : Set M).Definable L S) (D : Trichotomy.InterpRing L₁ M F) :
    Trichotomy.InterpRing L M F where
  n := D.n
  carrier := D.carrier
  proj := D.proj
  surjOn := D.surjOn
  definable_carrier := h D.definable_carrier
  definable_eq := h D.definable_eq
  definable_add := h D.definable_add
  definable_mul := h D.definable_mul

/-- A ring that is interpreted in `M` for the language of all definable relations of `M` is
interpreted for the given language. -/
def ofDefinableRel {F : Type w'} [Ring F] (D : Trichotomy.InterpRing (definableRel L M) M F) :
    Trichotomy.InterpRing L M F :=
  changeLanguage definable_of_definableRel D

/-! ### The sort -/

variable {F : Type w'} [Field F] (D : Trichotomy.InterpRing L M F)

open Classical in
/-- The element of the interpreted field `F` that is represented by a tuple. The tuples that do not
represent an element are mapped to `0`. -/
noncomputable def ringProj (u : Fin D.n → M) : F := if u ∈ D.carrier then D.proj u else 0

theorem ringProj_of_mem {u : Fin D.n → M} (hu : u ∈ D.carrier) : ringProj D u = D.proj u := by
  simp [ringProj, hu]

theorem ringProj_of_notMem {u : Fin D.n → M} (hu : u ∉ D.carrier) : ringProj D u = 0 := by
  simp [ringProj, hu]

theorem exists_ringProj_eq (x : F) : ∃ u ∈ D.carrier, ringProj D u = x := by
  obtain ⟨u, hu, rfl⟩ := D.surjOn (mem_univ x)
  exact ⟨u, hu, ringProj_of_mem D hu⟩

/-- The interpreted field as a sort of `M`. -/
noncomputable def ringSort : SortOver L (univ : Set M) F where
  n := D.n
  proj := ringProj D
  surjective x := (exists_ringProj_eq D x).imp fun _ h => h.2
  definable_eq := by
    classical
    obtain ⟨o, ho, ho'⟩ := D.surjOn (mem_univ 0)
    have hC : L.IsDefinableSetOver (univ : Set M) D.carrier :=
      isDefinableSetOver_iff_definable.2 D.definable_carrier
    let r (u : Fin D.n → M) (i : Fin D.n) : M := if u ∈ D.carrier then u i else o i
    have hr : L.DefinableOver (univ : Set M) r :=
      .pi fun i => .ite hC (.apply i) (.const ((L.dcl M).le_closure _ (mem_univ (o i))))
    have hr' (u : Fin D.n → M) : r u ∈ D.carrier ∧ D.proj (r u) = ringProj D u := by
      by_cases hu : u ∈ D.carrier
      · have h : r u = u := by simp [r, hu]
        rw [h]
        exact ⟨hu, (ringProj_of_mem D hu).symm⟩
      · have h : r u = o := by simp [r, hu]
        rw [h]
        exact ⟨ho, ho'.trans (by simp [ringProj, hu])⟩
    refine (congrArg _ (Set.ext fun z => ?_)).mp (definableOver_iff_definable.1 (DefinableOver.comp
      (isDefinableSetOver_iff_definable.2 D.definable_eq) (g := fun z : Fin D.n ⊕ Fin D.n → M =>
        Sum.elim (r (z ∘ Sum.inl)) (r (z ∘ Sum.inr))) (by fun_prop)))
    simp only [mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, (hr' _).2, (hr' _).1, true_and]

/-- The operations of the interpreted field are definable. -/
theorem definableFieldSort : letI := (ringSort D).plotSpace; DefinableFieldSort L M F := by
  let _ := (ringSort D).plotSpace
  have := (ringSort D).isSort
  have hπ : L.DefinableOver (univ : Set M) (ringProj D) :=
    (ringSort D).definableOver_proj subset_rfl
  have hop {op : F → F → F} {S : Set ((Fin D.n ⊕ Fin D.n) ⊕ Fin D.n → M)}
      (hS : L.IsDefinableSetOver (univ : Set M) S) (h : ∀ x ∈ D.carrier, ∀ y ∈ D.carrier,
        ∀ z ∈ D.carrier, Sum.elim (Sum.elim x y) z ∈ S ↔ op (D.proj x) (D.proj y) = D.proj z) :
      L.DefinableOver (univ : Set M) fun p : F × F => op p.1 p.2 := by
    have hC : L.IsDefinableSetOver (univ : Set M) D.carrier :=
      isDefinableSetOver_iff_definable.2 D.definable_carrier
    have h₁ : L.DefinableOver (univ : Set M) fun p : (F × F) × F => ∃ x y z : Fin D.n → M,
        ((x ∈ D.carrier ∧ y ∈ D.carrier ∧ z ∈ D.carrier) ∧
          ringProj D x = p.1.1 ∧ ringProj D y = p.1.2 ∧ ringProj D z = p.2) ∧
            Sum.elim (Sum.elim x y) z ∈ S := by
      refine .exists_tuple (.exists_tuple (.exists_tuple (.and (.and (.and ?_ (.and ?_ ?_))
        (.and (.eq_sort (by fun_prop) (by fun_prop)) (.and (.eq_sort (by fun_prop) (by fun_prop))
          (.eq_sort (by fun_prop) (by fun_prop))))) ?_)))
      · exact hC.comp (by fun_prop)
      · exact hC.comp (by fun_prop)
      · exact hC.comp (by fun_prop)
      · exact hS.comp (by fun_prop)
    refine .of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp h₁)
    constructor
    · rintro ⟨x, y, z, ⟨⟨hx, hy, hz⟩, h₂, h₃, h₄⟩, h₅⟩
      rw [← h₂, ← h₃, ← h₄, ringProj_of_mem D hx, ringProj_of_mem D hy, ringProj_of_mem D hz]
      exact (h x hx y hy z hz).1 h₅
    · intro h₂
      obtain ⟨x, hx, hx'⟩ := exists_ringProj_eq D p.1.1
      obtain ⟨y, hy, hy'⟩ := exists_ringProj_eq D p.1.2
      obtain ⟨z, hz, hz'⟩ := exists_ringProj_eq D p.2
      refine ⟨x, y, z, ⟨⟨hx, hy, hz⟩, hx', hy', hz'⟩, (h x hx y hy z hz).2 ?_⟩
      rw [← ringProj_of_mem D hx, ← ringProj_of_mem D hy, ← ringProj_of_mem D hz, hx', hy', hz',
        h₂]
  constructor
  · exact hop (isDefinableSetOver_iff_definable.2 D.definable_add) fun x hx y hy z hz =>
      and_iff_right ⟨hx, hy, hz⟩
  · exact hop (isDefinableSetOver_iff_definable.2 D.definable_mul) fun x hx y hy z hz =>
      and_iff_right ⟨hx, hy, hz⟩

/-- A subset of a power of the interpreted field that is definable in `M` is definable as a subset
of a power of the sort. -/
theorem isDefinableSetOver_of_isDefinable {m : ℕ} {S : Set (Fin m → F)} (hS : D.IsDefinable S) :
    letI := (ringSort D).plotSpace; L.IsDefinableSetOver (univ : Set M) S := by
  let _ := (ringSort D).plotSpace
  have := (ringSort D).isSort
  have hπ : L.DefinableOver (univ : Set M) (ringProj D) :=
    (ringSort D).definableOver_proj subset_rfl
  have h : L.DefinableOver (univ : Set M) fun t : Fin m → F => ∃ z : Fin m × Fin D.n → M,
      (∀ i, ringProj D (fun j => z (i, j)) = t i) ∧ z ∈ {z : Fin m × Fin D.n → M |
        (∀ i, (fun j => z (i, j)) ∈ D.carrier) ∧ (fun i => D.proj fun j => z (i, j)) ∈ S} :=
    .exists_tuple (.and (.forall_finite fun i => .eq_sort (by fun_prop) (by fun_prop))
      (.comp (isDefinableSetOver_iff_definable.2 hS) .snd))
  refine (congrArg _ (funext fun t => propext ?_)).mp h
  constructor
  · rintro ⟨z, hz, hz₁, hz₂⟩
    have h₁ : (fun i => D.proj fun j => z (i, j)) = t :=
      funext fun i => (ringProj_of_mem D (hz₁ i)).symm.trans (hz i)
    exact h₁ ▸ hz₂
  · intro ht
    choose u hu hu' using fun i => exists_ringProj_eq D (t i)
    refine ⟨fun p => u p.1 p.2, hu', hu, ?_⟩
    have h₁ : (fun i => D.proj (u i)) = t :=
      funext fun i => (ringProj_of_mem D (hu i)).symm.trans (hu' i)
    exact h₁ ▸ ht

/-! ### Composition -/

section Composition

variable {K : Type w₁} [L.Structure K] {L' : Language.{u', v'}} {M : Type w} [L'.Structure M]
  {F : Type w'} [Ring F]

/-- A tuple of length `N * n` as a tuple of `N` points. -/
def points {K : Type*} {N n : ℕ} (X : Fin (N * n) → K) (i : Fin N) (l : Fin n) : K :=
  X (finProdFinEquiv (i, l))

theorem points_surjective {K : Type*} {N n : ℕ} :
    Function.Surjective (points : (Fin (N * n) → K) → Fin N → Fin n → K) := fun X =>
  ⟨fun p => X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2, by
    funext i l
    simp [points]⟩

@[fun_prop]
theorem definableOver_points {A : Set K} {N n : ℕ} :
    L.DefinableOver A (points : (Fin (N * n) → K) → Fin N → Fin n → K) := by
  unfold points
  fun_prop

/-- Let `M` be interpreted in `K`. The relations of `M` with an arbitrary finite set of variables
give definable relations between the representatives. -/
theorem definableOver_reduct (Q : Trichotomy.InducedReduct L K L' M) {α : Type} [Finite α]
    {S : Set (α → M)} (hS : L'.IsDefinableSetOver (univ : Set M) S) :
    L.DefinableOver (univ : Set K) fun z : α → Fin Q.n → K =>
      (∀ i, z i ∈ Q.carrier) ∧ (fun i => Q.proj (z i)) ∈ S := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have h := isDefinableSetOver_iff_definable.2 (Q.definable k {x | (fun a => x (e a)) ∈ S}
    (isDefinableSetOver_iff_definable.1 (DefinableOver.comp hS
      (g := fun (x : Fin k → M) a => x (e a)) (by fun_prop))))
  refine (DefinableOver.comp h (g := fun (z : α → Fin Q.n → K) (p : Fin k × Fin Q.n) =>
    z (e.symm p.1) p.2) (by fun_prop)).congr fun z => and_congr ?_ ?_
  · exact e.symm.forall_congr_left.trans (forall_congr' fun a => by simp)
  · exact iff_of_eq (congrArg (· ∈ S) (funext fun a => by simp))

theorem reduct_sumElim₂ (Q : Trichotomy.InducedReduct L K L' M) {α β : Type} {S : Set (α ⊕ β → M)}
    (X : α → Fin Q.n → K) (Y : β → Fin Q.n → K) :
    ((∀ i, Sum.elim X Y i ∈ Q.carrier) ∧ (fun i => Q.proj (Sum.elim X Y i)) ∈ S) ↔
      ((∀ i, X i ∈ Q.carrier) ∧ ∀ i, Y i ∈ Q.carrier) ∧
        Sum.elim (fun i => Q.proj (X i)) (fun i => Q.proj (Y i)) ∈ S := by
  rw [Sum.forall]
  refine and_congr Iff.rfl (iff_of_eq (congrArg (· ∈ S) (funext fun i => ?_)))
  rcases i with i | i <;> rfl

theorem reduct_sumElim₃ (Q : Trichotomy.InducedReduct L K L' M) {α β γ : Type}
    {S : Set ((α ⊕ β) ⊕ γ → M)} (X : α → Fin Q.n → K) (Y : β → Fin Q.n → K) (Z : γ → Fin Q.n → K) :
    ((∀ i, Sum.elim (Sum.elim X Y) Z i ∈ Q.carrier) ∧
      (fun i => Q.proj (Sum.elim (Sum.elim X Y) Z i)) ∈ S) ↔
        (((∀ i, X i ∈ Q.carrier) ∧ ∀ i, Y i ∈ Q.carrier) ∧ ∀ i, Z i ∈ Q.carrier) ∧
          Sum.elim (Sum.elim (fun i => Q.proj (X i)) (fun i => Q.proj (Y i)))
            (fun i => Q.proj (Z i)) ∈ S := by
  rw [Sum.forall, Sum.forall]
  refine and_congr Iff.rfl (iff_of_eq (congrArg (· ∈ S) (funext fun i => ?_)))
  rcases i with (i | i) | i <;> rfl

/-- **Composition of interpretations.** If the structure `S` is interpreted in `M`, and `M` is
interpreted in `K`, then `S` is interpreted in `K`. -/
def compReduct (Q : Trichotomy.InducedReduct L K L' M) {L'' : Language.{u₂, v₂}} {S : Type w₂}
    [L''.Structure S] (Q' : Trichotomy.InducedReduct L' M L'' S) :
    Trichotomy.InducedReduct L K L'' S where
  n := Q'.n * Q.n
  carrier := {X | (∀ i, points X i ∈ Q.carrier) ∧ (fun i => Q.proj (points X i)) ∈ Q'.carrier}
  proj X := Q'.proj fun i => Q.proj (points X i)
  surjOn s _ := by
    obtain ⟨m, hm, rfl⟩ := Q'.surjOn (mem_univ s)
    choose Y hY hY' using fun i => Q.surjOn (mem_univ (m i))
    obtain ⟨X, rfl⟩ := points_surjective Y
    have h : (fun i => Q.proj (points X i)) = m := funext hY'
    exact ⟨X, ⟨hY, h ▸ hm⟩, congrArg Q'.proj h⟩
  definable k T hT := by
    have h := (definableOver_reduct Q (isDefinableSetOver_iff_definable.2
      (Q'.definable k T hT))).comp (g := fun (z : Fin k × Fin (Q'.n * Q.n) → K)
        (p : Fin k × Fin Q'.n) l => z (p.1, finProdFinEquiv (p.2, l))) (by fun_prop)
    refine definableOver_iff_definable.1 (h.congr fun z => ?_)
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨fun i => ⟨fun l => h₁ (i, l), h₂ i⟩, h₃⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun p => (h₁ p.1).1 p.2, fun i => (h₁ i).2, h₂⟩

/-- **Composition of interpretations.** If the ring `F` is interpreted in the structure `M`, and `M`
is interpreted in `K`, then `F` is interpreted in `K`. -/
noncomputable def compRing (D : Trichotomy.InterpRing L' M F)
    (Q : Trichotomy.InducedReduct L K L' M) :
    Trichotomy.InterpRing L K F :=
  (D.isRingGraph.preimage (X₀ := Fin (D.n * Q.n) → K) (f := fun X i => Q.proj (points X i))
    (dom := fun X => ∀ i, points X i ∈ Q.carrier) fun u => by
      choose Y hY hY' using fun i => Q.surjOn (mem_univ (u i))
      obtain ⟨X, rfl⟩ := points_surjective Y
      exact ⟨X, hY, funext hY'⟩).interpRing (L' := L)
    (((definableOver_reduct Q (isDefinableSetOver_iff_definable.2 D.definable_eq)).comp
      (g := fun p : (Fin (D.n * Q.n) → K) × (Fin (D.n * Q.n) → K) =>
        Sum.elim (points p.1) (points p.2)) (by fun_prop)).congr fun _ => reduct_sumElim₂ Q _ _)
    (((definableOver_reduct Q (isDefinableSetOver_iff_definable.2 D.definable_add)).comp
      (g := fun p : ((Fin (D.n * Q.n) → K) × (Fin (D.n * Q.n) → K)) × (Fin (D.n * Q.n) → K) =>
        Sum.elim (Sum.elim (points p.1.1) (points p.1.2)) (points p.2)) (by fun_prop)).congr
          fun _ => reduct_sumElim₃ Q _ _ _)
    (((definableOver_reduct Q (isDefinableSetOver_iff_definable.2 D.definable_mul)).comp
      (g := fun p : ((Fin (D.n * Q.n) → K) × (Fin (D.n * Q.n) → K)) × (Fin (D.n * Q.n) → K) =>
        Sum.elim (Sum.elim (points p.1.1) (points p.1.2)) (points p.2)) (by fun_prop)).congr
          fun _ => reduct_sumElim₃ Q _ _ _)

/-- The elements of `F` that are represented by tuples of elements of `K`. -/
theorem compRing_iff (D : Trichotomy.InterpRing L' M F) (Q : Trichotomy.InducedReduct L K L' M)
    (X : Fin (D.n * Q.n) → K) (t : F) :
    ((∀ i, points X i ∈ Q.carrier) ∧ (fun i => Q.proj (points X i)) ∈ D.carrier ∧
      D.proj (fun i => Q.proj (points X i)) = t) ↔
        X ∈ (compRing D Q).carrier ∧ (compRing D Q).proj X = t := by
  refine Iff.trans ?_ (IsRingGraph.interpRing_iff _ _ _ _ X t)
  exact Iff.rfl

end Composition

end P0021
