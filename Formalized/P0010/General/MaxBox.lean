module

public import Formalized.P0010.General.BoxChoice
public import Formalized.P0021.Curves
public import Formalized.P0109.General.Field.Translates
import Formalized.Common.OMinimalChoice
import Formalized.Common.OMinimalFiniteFibers
import Formalized.P0109.General.Field.IntervalLemmas
import Formalized.P0109.General.OMinimal.Dimension

/-!
# Curves through the points of a box

Let `U` be an o-minimal expansion of a dense linear order without endpoints, and let `M` be a
strongly minimal structure that is a reduct of a structure interpreted in `U`, given as a sort of
`U` (`P0010.IsReduct`). Let `T` be a definable family of plane curves in `M` in which there is a
curve through almost any two points (`P0021.PlaneFamily`). Let `J` be a definable subset of `U`.

We consider maps with finite fibres from an open box in `J ^ r` to `M`, where `r` is as large as
possible (`P0010.MaxBox`). Let `f` be such a map. A pair `z` of two points of the box gives a point
`pt z` of the plane `M × M`, and for a curve `C_t` of the family let `E t` be the set of all `z`
such that `pt z` is a point of `C_t`. The dimension of `E t` is at most `r`
(`MaxBox.dimension_E_le`).

The main result is that the set `E t` is infinite for every curve `C_t` that contains a given point
`P` and a point `pt z`, if `P` is almost arbitrary and `z` belongs to a suitable box
(`MaxBox.exists_box_curves`). For otherwise we could choose, for the points `z` of a box of
dimension `2 r`, a curve `C_t` through `P` and `pt z` with a finite set `E t`. Then the first
component of `t` is a function of `z` with finite fibres, since there are only finitely many curves
through `P` with a given first component of the parameter. This contradicts the choice of `r`.
There is a similar statement for two points that both come from the box
(`MaxBox.exists_box_curves₂`).

This is the place where the paper uses generic points and ranks: points of a box are generic in `M`
because the image of a box of dimension one is infinite.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language P0109.General

universe u v u' v' w w'

namespace P0010

/-- A smaller box of a product of two boxes is a product of two smaller boxes. -/
theorem isSubbox_halves {V : Type*} [LinearOrder V] {m n : ℕ} {a₁ b₁ : Fin m → V}
    {a₂ b₂ : Fin n → V} {c d : Fin (m + n) → V}
    (h : IsSubbox (Fin.append a₁ a₂) (Fin.append b₁ b₂) c d) :
    IsSubbox a₁ b₁ (halves c).1 (halves d).1 ∧ IsSubbox a₂ b₂ (halves c).2 (halves d).2 :=
  ⟨⟨fun _ => h.lt _, fun i => (Fin.append_left a₁ a₂ i).symm.le.trans (h.left _),
      fun i => (h.right _).trans (Fin.append_left b₁ b₂ i).le⟩,
    fun _ => h.lt _, fun i => (Fin.append_right a₁ a₂ i).symm.le.trans (h.left _),
      fun i => (h.right _).trans (Fin.append_right b₁ b₂ i).le⟩

variable (L : Language.{u, v}) (U : Type w) [LinearOrder U] [L.Structure U]
  (L' : Language.{u', v'}) (M : Type w') [L'.Structure M] [PlotSpace L U M]

/-- The set `M` is a sort of `U`, and the relations that are definable in the structure `M` are
definable in `U`. -/
def IsReduct : Prop := ∀ (k : ℕ) (S : Set (Fin k → M)),
  L'.IsDefinableSetOver (univ : Set M) S → L.IsDefinableSetOver (univ : Set U) S

variable {L U L' M}

omit [LinearOrder U] in
/-- A definable family of plane curves in `M` is definable in `U`. -/
theorem IsReduct.definable_planeFamily (h : IsReduct L U L' M) (T : P0021.PlaneFamily L' M) :
    L.IsDefinableSetOver (univ : Set U) T.I := by
  have h₁ : L'.IsDefinableSetOver (univ : Set M)
      {v : Fin 4 → M | ((v 0, v 1), (v 2, v 3)) ∈ T.I} :=
    T.definable.comp (g := fun v : Fin 4 → M => ((v 0, v 1), (v 2, v 3))) (by fun_prop)
  exact (h 4 _ h₁).comp (g := fun p : (M × M) × (M × M) => ![p.1.1, p.1.2, p.2.1, p.2.2])
    (by fun_prop)

variable (L M) in
/-- A definable map `f` with finite fibres from an open box in `J ^ r` to `M`, where `r` is as large
as possible and positive. -/
structure MaxBox (J : Set U) where
  /-- The dimension of the box. -/
  r : ℕ
  pos : 0 < r
  /-- The lower corner of the box. -/
  a : Fin r → U
  /-- The upper corner of the box. -/
  b : Fin r → U
  lt : ∀ i, a i < b i
  subset : ∀ i, Ioo (a i) (b i) ⊆ J
  /-- The map to `M`. -/
  f : (Fin r → U) → M
  definable : L.DefinableOver (univ : Set U) f
  finite_fibres : ∀ m, {x | x ∈ box a b ∧ f x = m}.Finite
  le : ∀ (d : ℕ) (a' b' : Fin d → U) (g : (Fin d → U) → M), (∀ i, a' i < b' i) →
    (∀ i, Ioo (a' i) (b' i) ⊆ J) → L.DefinableOver (univ : Set U) g →
      (∀ m, {x | x ∈ box a' b' ∧ g x = m}.Finite) → d ≤ r

variable [DenselyOrdered U] [NoMinOrder U] [NoMaxOrder U] [Nonempty U] [L.IsOrdered]
  [L.OrderedStructure U] [L.IsOMinimal U] [IsSort L U M]

/-- If there is a definable map with finite fibres from an open box in `U ^ d` to `M`, then `d` is
bounded by the length of the tuples that represent the elements of `M`. -/
theorem exists_forall_box_le (L : Language.{u, v}) (U : Type w) [LinearOrder U] [DenselyOrdered U]
    [NoMinOrder U] [NoMaxOrder U] [Nonempty U] [L.IsOrdered] [L.Structure U] [L.OrderedStructure U]
    [L.IsOMinimal U] (M : Type w') [PlotSpace L U M] [IsSort L U M] :
    ∃ n : ℕ, ∀ (d : ℕ) (a b : Fin d → U) (g : (Fin d → U) → M), (∀ i, a i < b i) →
      L.DefinableOver (univ : Set U) g → (∀ m, {x | x ∈ box a b ∧ g x = m}.Finite) → d ≤ n := by
  obtain ⟨n, π, hπ, hπD⟩ := IsSort.exists_param L U M
  refine ⟨n, fun d a b g hab hg hfin => ?_⟩
  have h := dimension_add_le_dimension_add (L := L) (M := U)
    (Γ := fun (x : Fin d → U) (u : Fin n → U) => x ∈ box a b ∧ g x = π u)
    (.and (DefinableOver.comp isDefinableSetOver_box .fst)
      (.eq_sort (hg.comp .fst) (hπD.comp .snd)))
    (A := box a b) (B := univ) (e := 0) (e' := 0) (fun _ _ _ => mem_univ _) (fun x hx => ?_)
      fun u _ => ?_
  · have h₁ := h.trans (add_le_add (dimension_le_natCast isDefinableSetOver_univ) le_rfl)
    have h₂ : L.dimension U (box a b) = d := dimension_box hab
    rw [h₂] at h₁
    exact_mod_cast h₁
  · obtain ⟨u, hu⟩ := hπ (g x)
    have h₁ : {u | x ∈ box a b ∧ g x = π u}.Nonempty := ⟨u, hx, hu.symm⟩
    exact_mod_cast dimension_nonneg h₁
  · exact_mod_cast dimension_le_zero_of_finite (hfin (π u))

/-- If there is an injective definable map from an interval in `J` to `M`, then there is a map with
finite fibres from a box of maximal positive dimension. -/
theorem nonempty_maxBox {J : Set U} {e : U → M} (he : L.DefinableOver (univ : Set U) e) {p q : U}
    (hpq : p < q) (hJ : Ioo p q ⊆ J) (hinj : InjOn e (Ioo p q)) : Nonempty (MaxBox L M J) := by
  obtain ⟨n, hn⟩ := exists_forall_box_le L U M
  let S : Set ℕ := {d | ∃ (a b : Fin d → U) (g : (Fin d → U) → M), (∀ i, a i < b i) ∧
    (∀ i, Ioo (a i) (b i) ⊆ J) ∧ L.DefinableOver (univ : Set U) g ∧
      ∀ m, {x | x ∈ box a b ∧ g x = m}.Finite}
  have hS : BddAbove S := ⟨n, fun d ⟨a, b, g, hab, _, hg, hfin⟩ => hn d a b g hab hg hfin⟩
  have h₁ : 1 ∈ S := by
    refine ⟨fun _ => p, fun _ => q, fun x => e (x 0), fun _ => hpq, fun _ => hJ,
      he.comp (.apply 0), fun m => Set.Subsingleton.finite fun x hx y hy => ?_⟩
    have h := hinj (hx.1 0) (hy.1 0) (hx.2.trans hy.2.symm)
    exact funext fun i => by rw [Subsingleton.elim i 0, h]
  obtain ⟨a, b, f, hab, hsub, hf, hfin⟩ := Nat.sSup_mem ⟨1, h₁⟩ hS
  exact ⟨⟨sSup S, le_csSup hS h₁, a, b, hab, hsub, f, hf, hfin, fun d a' b' g h h' hg hfin' =>
    le_csSup hS ⟨a', b', g, h, h', hg, hfin'⟩⟩⟩

namespace MaxBox

variable {J : Set U} (S : MaxBox L M J)

/-- The lower corner of the product of two copies of the box. -/
def a₂ : Fin (S.r + S.r) → U := Fin.append S.a S.a

/-- The upper corner of the product of two copies of the box. -/
def b₂ : Fin (S.r + S.r) → U := Fin.append S.b S.b

/-- The point of the plane that is given by a pair of points of the box. -/
def pt (z : Fin (S.r + S.r) → U) : M × M := (S.f (halves z).1, S.f (halves z).2)

omit [L.IsOrdered] [L.OrderedStructure U] [L.IsOMinimal U] [L.IsSort U M] in
theorem lt₂ : ∀ i, S.a₂ i < S.b₂ i := append_lt_append S.lt S.lt

omit [L.IsOrdered] [L.OrderedStructure U] [L.IsOMinimal U] [L.IsSort U M] in
theorem mem_box₂_iff {z : Fin (S.r + S.r) → U} :
    z ∈ box S.a₂ S.b₂ ↔ (halves z).1 ∈ box S.a S.b ∧ (halves z).2 ∈ box S.a S.b := by
  have h := halves_mem_iff (a := S.a₂) (b := S.b₂) (w := z)
  rw [a₂, b₂, halves_append, halves_append] at h
  exact h.symm

omit [DenselyOrdered U] [NoMinOrder U] [NoMaxOrder U] [Nonempty U] [L.IsOrdered] [L.OrderedStructure
  U] [L.IsOMinimal U] [L.IsSort U M] in
theorem subset₂ (i) : Ioo (S.a₂ i) (S.b₂ i) ⊆ J := by
  unfold a₂ b₂
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, Fin.append_left]
    exact S.subset i
  | right i =>
    rw [Fin.append_right, Fin.append_right]
    exact S.subset i

omit [L.IsSort U M] in
theorem definable_pt : L.DefinableOver (univ : Set U) S.pt :=
  .prodMk (S.definable.comp (.comp .fst definableOver_halves))
    (S.definable.comp (.comp .snd definableOver_halves))

omit [L.IsOrdered] [L.OrderedStructure U] [L.IsOMinimal U] [L.IsSort U M] in
/-- Only finitely many pairs of points of the box give the same point of the plane. -/
theorem finite_pt (P : M × M) : {z | z ∈ box S.a₂ S.b₂ ∧ S.pt z = P}.Finite := by
  refine Set.Finite.of_finite_image (((S.finite_fibres P.1).prod (S.finite_fibres P.2)).subset ?_)
    injective_halves.injOn
  rintro _ ⟨z, ⟨hz, rfl⟩, rfl⟩
  have h := S.mem_box₂_iff.1 hz
  exact ⟨⟨h.1, rfl⟩, h.2, rfl⟩

omit [L.IsOrdered] [L.OrderedStructure U] [L.IsOMinimal U] [L.IsSort U M] in
/-- An infinite set of pairs of points of the box gives infinitely many points of the plane. -/
theorem infinite_image_pt {A : Set (Fin (S.r + S.r) → U)} (hA : A ⊆ box S.a₂ S.b₂)
    (hinf : A.Infinite) : (S.pt '' A).Infinite := fun h =>
  hinf ((h.biUnion fun P _ => S.finite_pt P).subset fun z hz =>
    mem_biUnion (x := S.pt z) ⟨z, hz, rfl⟩ ⟨hA hz, rfl⟩)

omit [NoMinOrder U] [NoMaxOrder U] [Nonempty U] [L.IsOrdered] [L.OrderedStructure U] [L.IsOMinimal
  U] [L.IsSort U M] in
/-- The image of a smaller box is infinite. -/
theorem infinite_image_f {a' b' : Fin S.r → U} (h : IsSubbox S.a S.b a' b') :
    (S.f '' box a' b').Infinite := by
  intro hfin
  have h₁ : (box a' b').Finite := (hfin.biUnion fun m _ => S.finite_fibres m).subset fun x hx =>
    mem_biUnion (x := S.f x) ⟨x, hx, rfl⟩ ⟨h.subset hx, rfl⟩
  obtain ⟨x, hx⟩ := nonempty_box h.lt
  let i : Fin S.r := ⟨0, S.pos⟩
  refine Ioo_infinite (h.lt i) ((h₁.image fun y => y i).subset fun t ht => ?_)
  exact ⟨Function.update x i t, (update_mem_box_iff hx).2 ht, Function.update_self i t x⟩

variable (T : P0021.PlaneFamily L' M)

/-- The set of the pairs of points of the box that give a point of the curve with the parameter
`t`. -/
def E (t : M × M) : Set (Fin (S.r + S.r) → U) := {z | z ∈ box S.a₂ S.b₂ ∧ (S.pt z, t) ∈ T.I}

/-- The set of the parameters of the curves that contain the points `P` and `Q`. -/
def _root_.P0021.PlaneFamily.through (P Q : M × M) : Set (M × M) :=
  {t | (P, t) ∈ T.I ∧ (Q, t) ∈ T.I}

variable {T}

omit [L.IsSort U M] in
theorem definable_E (hT : L.IsDefinableSetOver (univ : Set U) T.I) :
    L.DefinableOver (univ : Set U) (S.E T) :=
  .ofPred (.and (DefinableOver.comp (isDefinableSetOver_box (a := S.a₂) (b := S.b₂)) .snd)
    (DefinableOver.comp hT (.prodMk (S.definable_pt.comp .snd) .fst)))

/-- The dimension of `E t` is at most `r`. -/
theorem dimension_E_le (hT : L.IsDefinableSetOver (univ : Set U) T.I) (t : M × M) :
    L.dimension U (S.E T t) ≤ S.r := by
  have hE : L.IsDefinableSetOver (univ : Set U) (S.E T t) :=
    (S.definable_E hT).isDefinableSetOver (.const_sort t)
  have h := dimension_le_dimension_image_add (L := L) (M := U)
    (f := fun z : Fin (S.r + S.r) → U => (halves z).1) (.comp .fst definableOver_halves) hE (e := 0)
    fun x => by
      refine dimension_le_zero_of_finite ?_
      -- for a given first half there are only finitely many possibilities for the second one
      refine Set.Finite.of_finite_image (f := fun z => (halves z).2)
        (((finite_of_encard_le_coe (T.encard_y_le (S.f x) t)).biUnion fun y _ =>
          S.finite_fibres y).subset ?_) ?_
      · rintro _ ⟨z, ⟨hz, rfl⟩, rfl⟩
        exact mem_biUnion (x := S.f (halves z).2) hz.2 ⟨(S.mem_box₂_iff.1 hz.1).2, rfl⟩
      · rintro z ⟨-, hz⟩ z' ⟨-, hz'⟩ h
        exact injective_halves (Prod.ext (hz.trans hz'.symm) h)
  refine h.trans ?_
  rw [Nat.cast_zero, add_zero]
  exact (dimension_mono (subset_univ _)).trans (dimension_le_natCast isDefinableSetOver_univ)

/-- Let `P` be a point of the plane such that through `P` and `pt z`, for `z` in a box, there is a
curve, and not more than `N` curves. Then on a smaller box all sets `E t` that belong to these
curves are infinite. -/
theorem exists_box_infinite_E (hT : L.IsDefinableSetOver (univ : Set U) T.I) (P : M × M)
    {c d : Fin (S.r + S.r) → U} (hcd : IsSubbox S.a₂ S.b₂ c d)
    (h : ∀ z ∈ box c d, (T.through P (S.pt z)).Nonempty ∧
      (T.through P (S.pt z)).encard ≤ T.N) :
    ∃ c' d', IsSubbox c d c' d' ∧
      ∀ z ∈ box c' d', ∀ t ∈ T.through P (S.pt z), (S.E T t).Infinite := by
  classical
  have hT' : L.DefinableOver (univ : Set U) fun p : (Fin (S.r + S.r) → U) × (M × M) =>
      p.2 ∈ T.through P (S.pt p.1) :=
    .and (DefinableOver.comp hT (.prodMk (.const_sort P) .snd))
      (DefinableOver.comp hT (.prodMk (S.definable_pt.comp .fst) .snd))
  have hinf : L.DefinableOver (univ : Set U) fun t : M × M => (S.E T t).Infinite :=
    definableOver_infinite (S.definable_E hT)
  have hR : L.DefinableOver (univ : Set U) fun z : Fin (S.r + S.r) → U =>
      ∀ t ∈ T.through P (S.pt z), (S.E T t).Infinite :=
    .forall_sort (.imp hT' (hinf.comp .snd))
  let _ : TopologicalSpace U := Preorder.topology U
  have _ : OrderTopology U := ⟨rfl⟩
  obtain ⟨c', d', hcd', h₁ | h₁⟩ := exists_box_forall_or hR hcd.lt
  · exact ⟨c', d', hcd', h₁⟩
  exfalso
  push Not at h₁
  -- choose a curve with a finite set `E t`
  have hB : L.DefinableOver (univ : Set U) fun z : Fin (S.r + S.r) → U => z ∈ box c' d' :=
    isDefinableSetOver_box
  let F : (Fin (S.r + S.r) → U) → Set (M × M) := fun z =>
    {t | (z ∈ box c' d' ∧ t ∈ T.through P (S.pt z) ∧ ¬ (S.E T t).Infinite) ∨
      (z ∉ box c' d' ∧ t = P)}
  have hF : L.DefinableOver (univ : Set U) F :=
    .ofPred (.or (.and (hB.comp .fst) (.and hT' (.not (hinf.comp .snd))))
      (.and (.not (hB.comp .fst)) (.eq_sort .snd (.const_sort P))))
  obtain ⟨τ, hτ, hτF, -⟩ := hF.exists_choice_of_finite (fun z => by
    by_cases hz : z ∈ box c' d'
    · exact (finite_of_encard_le_coe (h z (hcd'.subset hz)).2).subset fun t ht =>
        ht.elim (fun h => h.2.1) fun h => (h.1 hz).elim
    · exact (finite_singleton P).subset fun t ht =>
        ht.elim (fun h => (hz h.1).elim) fun h => h.2) fun z => by
    by_cases hz : z ∈ box c' d'
    · obtain ⟨t, ht, ht'⟩ := h₁ z hz
      exact ⟨t, .inl ⟨hz, ht, not_infinite.2 ht'⟩⟩
    · exact ⟨P, .inr ⟨hz, rfl⟩⟩
  have hτ' : ∀ z ∈ box c' d', τ z ∈ T.through P (S.pt z) ∧ (S.E T (τ z)).Finite := fun z hz =>
    (hτF z).elim (fun h => ⟨h.2.1, not_infinite.1 h.2.2⟩) fun h => (h.1 hz).elim
  -- its first parameter is a function with finite fibres on a box that is too large
  have hle := S.le (S.r + S.r) c' d' (fun z => (τ z).1) hcd'.lt (fun i =>
    ((hcd.trans hcd').Ioo_subset i).trans (S.subset₂ i)) (.comp .fst hτ) fun m => by
      have h₂ : {t : M × M | (P, t) ∈ T.I ∧ t.1 = m ∧ (S.E T t).Finite}.Finite := by
        refine Set.Finite.of_finite_image (f := Prod.snd)
          ((finite_of_encard_le_coe (T.encard_snd_le P m)).subset ?_) ?_
        · rintro _ ⟨t, ⟨ht, rfl, -⟩, rfl⟩
          exact ht
        · rintro t ⟨-, ht, -⟩ t' ⟨-, ht', -⟩ h
          exact Prod.ext (ht.trans ht'.symm) h
      refine (h₂.biUnion fun t ht => ht.2.2).subset fun z hz => ?_
      have h₃ := hτ' z hz.1
      exact mem_biUnion (x := τ z) ⟨h₃.1.1, hz.2, h₃.2⟩
        ⟨(hcd.trans hcd').subset hz.1, h₃.1.2⟩
  have := S.pos
  omega

/-- Let `P` be a point of the plane such that for almost all `x` and almost all `y` there is a curve
through `P` and `(x, y)`. Then every box contains a smaller box of pairs `z` such that there is a
curve through `P` and `pt z`, there are at most `N` such curves, and the sets `E t` that belong to
them are infinite. -/
theorem exists_box_curves (hT : L.IsDefinableSetOver (univ : Set U) T.I) {P : M × M}
    (hP : {x | {y | ∀ t, ¬ ((P, t) ∈ T.I ∧ ((x, y), t) ∈ T.I)}.Infinite}.Finite)
    {c d : Fin (S.r + S.r) → U} (hcd : IsSubbox S.a₂ S.b₂ c d) :
    ∃ c' d', IsSubbox c d c' d' ∧ ∀ z ∈ box c' d', ((T.through P (S.pt z)).Nonempty ∧
      (T.through P (S.pt z)).encard ≤ T.N) ∧
        ∀ t ∈ T.through P (S.pt z), (S.E T t).Infinite := by
  let _ : TopologicalSpace U := Preorder.topology U
  have _ : OrderTopology U := ⟨rfl⟩
  have hT' : L.DefinableOver (univ : Set U) fun p : (Fin (S.r + S.r) → U) × (M × M) =>
      p.2 ∈ T.through P (S.pt p.1) :=
    .and (DefinableOver.comp hT (.prodMk (.const_sort P) .snd))
      (DefinableOver.comp hT (.prodMk (S.definable_pt.comp .fst) .snd))
  have hG : L.DefinableOver (univ : Set U) fun z : Fin (S.r + S.r) → U =>
      (T.through P (S.pt z)).Nonempty ∧ (T.through P (S.pt z)).encard ≤ T.N :=
    .and (.exists_sort hT') (.encard_le (.set_iff.2 hT'))
  obtain ⟨c₁, d₁, h₁, h₂ | h₂⟩ := exists_box_forall_or hG hcd.lt
  · obtain ⟨c₂, d₂, h₃, h₄⟩ := S.exists_box_infinite_E hT P (hcd.trans h₁) h₂
    exact ⟨c₂, d₂, h₁.trans h₃, fun z hz => ⟨h₂ z (h₃.subset hz), h₄ z hz⟩⟩
  exfalso
  have hsub := hcd.trans h₁
  obtain ⟨hsub₁, hsub₂⟩ := isSubbox_halves hsub
  obtain ⟨_, ⟨u, hu, rfl⟩, hu'⟩ := ((S.infinite_image_f hsub₁).sdiff hP).nonempty
  refine S.infinite_image_f hsub₂ (((not_infinite.1 hu').union ((finite_of_encard_le_coe
    (T.encard_points_le P)).preimage (Prod.mk_right_injective (S.f u)).injOn)).subset ?_)
  rintro _ ⟨v, hv, rfl⟩
  have h₃ := h₂ (Fin.append u v) (halves_mem_iff.1 (by rw [halves_append]; exact ⟨hu, hv⟩))
  have h₄ : S.pt (Fin.append u v) = (S.f u, S.f v) := by rw [pt, halves_append]
  rw [h₄, not_and_or] at h₃
  refine h₃.imp (fun h t ht => h ⟨t, ht⟩) fun h => h

/-- Every box contains a smaller box of pairs `(z, z')` such that there is a curve through `pt z`
and `pt z'`, there are at most `N` such curves, and the sets `E t` that belong to them are
infinite. -/
theorem exists_box_curves₂ (hT : L.IsDefinableSetOver (univ : Set U) T.I) :
    ∃ c d : Fin ((S.r + S.r) + (S.r + S.r)) → U,
      IsSubbox (Fin.append S.a₂ S.a₂) (Fin.append S.b₂ S.b₂) c d ∧ ∀ w ∈ box c d,
        ((T.through (S.pt (halves w).1) (S.pt (halves w).2)).Nonempty ∧
          (T.through (S.pt (halves w).1) (S.pt (halves w).2)).encard ≤ T.N) ∧
            ∀ t ∈ T.through (S.pt (halves w).1) (S.pt (halves w).2), (S.E T t).Infinite := by
  let _ : TopologicalSpace U := Preorder.topology U
  have _ : OrderTopology U := ⟨rfl⟩
  have h₁ : L.DefinableOver (univ : Set U)
      fun w : Fin ((S.r + S.r) + (S.r + S.r)) → U => S.pt (halves w).1 :=
    S.definable_pt.comp (.comp .fst definableOver_halves)
  have h₂ : L.DefinableOver (univ : Set U)
      fun w : Fin ((S.r + S.r) + (S.r + S.r)) → U => S.pt (halves w).2 :=
    S.definable_pt.comp (.comp .snd definableOver_halves)
  have hT' : L.DefinableOver (univ : Set U)
      fun p : (Fin ((S.r + S.r) + (S.r + S.r)) → U) × (M × M) =>
        p.2 ∈ T.through (S.pt (halves p.1).1) (S.pt (halves p.1).2) :=
    .and (DefinableOver.comp hT (.prodMk (h₁.comp .fst) .snd))
      (DefinableOver.comp hT (.prodMk (h₂.comp .fst) .snd))
  have hinf : L.DefinableOver (univ : Set U) fun t : M × M => (S.E T t).Infinite :=
    definableOver_infinite (S.definable_E hT)
  have hG : L.DefinableOver (univ : Set U) fun w : Fin ((S.r + S.r) + (S.r + S.r)) → U =>
      ((T.through (S.pt (halves w).1) (S.pt (halves w).2)).Nonempty ∧
        (T.through (S.pt (halves w).1) (S.pt (halves w).2)).encard ≤ T.N) ∧
          ∀ t ∈ T.through (S.pt (halves w).1) (S.pt (halves w).2), (S.E T t).Infinite :=
    .and (.and (.exists_sort hT') (.encard_le (.set_iff.2 hT')))
      (.forall_sort (.imp hT' (hinf.comp .snd)))
  obtain ⟨c, d, hcd, h₃ | h₃⟩ := exists_box_forall_or hG (append_lt_append S.lt₂ S.lt₂)
  · exact ⟨c, d, hcd, h₃⟩
  exfalso
  obtain ⟨hsub₁, hsub₂⟩ := isSubbox_halves hcd
  obtain ⟨hsub₃, hsub₄⟩ := isSubbox_halves hsub₁
  -- a point `P` such that there is a curve through `P` and almost any other point
  obtain ⟨_, ⟨q, hq, rfl⟩, hq'⟩ := ((S.infinite_image_f hsub₄).sdiff T.generic).nonempty
  obtain ⟨_, ⟨p, hp, rfl⟩, hp'⟩ :=
    ((S.infinite_image_f hsub₃).sdiff (not_infinite.1 hq')).nonempty
  obtain ⟨c', d', h₄, h₅⟩ := S.exists_box_curves hT (not_infinite.1 hp') hsub₂
  obtain ⟨z, hz⟩ := nonempty_box h₄.lt
  have h₆ : S.pt (Fin.append p q) = (S.f p, S.f q) := by rw [pt, halves_append]
  have h₇ : Fin.append p q ∈ box (halves c).1 (halves d).1 :=
    halves_mem_iff.1 (by rw [halves_append]; exact ⟨hp, hq⟩)
  refine h₃ (Fin.append (Fin.append p q) z) (halves_mem_iff.1 (by
    rw [halves_append]; exact ⟨h₇, h₄.subset hz⟩)) ?_
  rw [halves_append]
  simp only [h₆]
  exact h₅ z hz

end MaxBox

end P0010
