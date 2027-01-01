module

public import Formalized.Common.OMinimalEulerSort
public import Formalized.Vendor.TauCeti.ModelTheory.OMinimal.Dimension.Fiber
import Formalized.Common.OMinimalSupport

/-!
# The dimension of definable sets in sorts with coordinates

Let `M` be an o-minimal expansion of a nonempty dense linear order without endpoints. The file
`Formalized.Vendor.TauCeti.ModelTheory.OMinimal.Dimension.Basic` has the dimension of a definable
subset of `Mⁿ`. Here we define the dimension of a subset `A` of a sort that has coordinates
(`FirstOrder.Language.HasCoordinates`), that is, of a sort that is a copy of a definable set
(`FirstOrder.Language.dimension`). It does not depend on the coordinates.

* `FirstOrder.Language.dimension_add_le_dimension_add`: let `Γ` be a definable relation between `A`
  and `B`. If all sets `{z | Γ y z}` for `y ∈ A` have dimension at least `e`, and all sets
  `{y | Γ y z}` for `z ∈ B` have dimension at most `e'`, then `dim A + e ≤ dim B + e'`.
* `FirstOrder.Language.dimension_image_le`, `FirstOrder.Language.dimension_image_of_injOn`:
  definable maps do not raise the dimension, and injective definable maps preserve it.
* `FirstOrder.Language.dimension_union`: the dimension of a union is the maximum of the dimensions.
* `FirstOrder.Language.definableOver_dimension_eq`: in a definable family the sets of a given
  dimension form a definable subfamily.
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open Set

universe w w' w''

namespace TauCeti.OMinimalStructure

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R] [DenselyOrdered R]
  [NoMinOrder R] [NoMaxOrder R] [Nonempty R] {S : OMinimalStructure R} {m n : ℕ}

/-- Comparison of dimensions by a definable relation `Γ` between `A` and `B`: if the sets
`{y | Γ x y}` for `x ∈ A` have dimension at least `e`, and the sets `{x | Γ x y}` for `y ∈ B` have
dimension at most `e'`, then `dim A + e ≤ dim B + e'`. -/
theorem dim_add_le_dim_add {Γ : (Fin m → R) → (Fin n → R) → Prop}
    (hΓ : S.Definable (m + n) {z | Γ (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd m)})
    {A : Set (Fin m → R)} {B : Set (Fin n → R)} (h : ∀ x y, Γ x y → y ∈ B) {e e' : ℕ}
    (he : ∀ x ∈ A, (e : WithBot ℕ∞) ≤ S.dim {y | Γ x y})
    (he' : ∀ y ∈ B, S.dim {x | Γ x y} ≤ e') : S.dim A + e ≤ S.dim B + e' := by
  have hfib (x : Fin m → R) : {y : Fin n → R | Fin.append x y ∈
      {z : Fin (m + n) → R | Γ (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd m)}} = {y | Γ x y} := by
    ext y
    simp [Function.comp_def]
  -- The lower bound for the dimension of `Γ`.
  have h₁ : S.dim A + e ≤
      S.dim {z : Fin (m + n) → R | Γ (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd m)} := by
    obtain rfl | hA := A.eq_empty_or_nonempty
    · simp
    have hsub : A ⊆ ⋃ k ∈ Icc e n, {x | S.dim {y | Γ x y} = (k : WithBot ℕ∞)} := by
      intro x hx
      have h₂ := he x hx
      have h₃ : {y | Γ x y}.Nonempty := by
        rw [← dim_ne_bot_iff (S := S)]
        intro h₃
        rw [h₃, le_bot_iff] at h₂
        exact absurd h₂ (WithBot.coe_ne_bot)
      obtain ⟨k, hk, -⟩ := exists_dim_eq_natCast (S := S) h₃
      refine mem_iUnion₂.2 ⟨k, ⟨?_, ?_⟩, hk⟩
      · exact_mod_cast hk ▸ h₂
      · exact_mod_cast hk ▸ S.dim_le _
    have hdef : ∀ k ∈ Icc e n, S.Definable m {x | S.dim {y | Γ x y} = (k : WithBot ℕ∞)} :=
      fun k _ => by simpa only [hfib] using definable_setOf_dim_fiber_eq hΓ k
    have hne : (Icc e n).Nonempty := by
      obtain ⟨x, hx⟩ := hA
      obtain ⟨k, hk, -⟩ := mem_iUnion₂.1 (hsub hx)
      exact ⟨k, hk⟩
    obtain ⟨k, hk, hdim⟩ := exists_dim_biUnion_eq (finite_Icc e n) hdef hne
    have h₄ := dim_sep_dim_fiber_eq hΓ (k : WithBot ℕ∞)
    simp only [hfib] at h₄
    calc S.dim A + e ≤ S.dim {x | S.dim {y | Γ x y} = (k : WithBot ℕ∞)} + (k : WithBot ℕ∞) :=
          add_le_add ((dim_mono hsub).trans hdim.le) (by exact_mod_cast hk.1)
      _ ≤ _ := h₄ ▸ dim_mono (sep_subset _ _)
  -- The upper bound, after an exchange of the two blocks of variables.
  have h₂ : S.dim {z : Fin (m + n) → R | Γ (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd m)} =
      S.dim {z : Fin (n + m) → R | Γ (z ∘ Fin.natAdd n) (z ∘ Fin.castAdd m)} := by
    rw [← dim_image_comp_of_surjective (finAddFlip (m := m) (n := n)).surjective]
    congr 1
    have h₃ (z : Fin (n + m) → R) : (z ∘ finAddFlip) ∘ Fin.castAdd n = z ∘ Fin.natAdd n := by
      ext i
      simp
    have h₄ (z : Fin (n + m) → R) : (z ∘ finAddFlip) ∘ Fin.natAdd m = z ∘ Fin.castAdd m := by
      ext i
      simp
    ext z
    constructor
    · intro hz
      refine ⟨z ∘ (finAddFlip (m := m) (n := n)).symm, ?_, by ext i; simp⟩
      rw [mem_ofPred_eq, ← h₃, ← h₄]
      simpa [Function.comp_assoc] using hz
    · rintro ⟨w, hw, rfl⟩
      rw [mem_ofPred_eq, h₃, h₄]
      exact hw
  have hΓ' : S.Definable (n + m) {z | Γ (z ∘ Fin.natAdd n) (z ∘ Fin.castAdd m)} := by
    have h₃ := hΓ.preimage_comp (finAddFlip (m := m) (n := n))
    have h₄ (z : Fin (n + m) → R) : (z ∘ finAddFlip) ∘ Fin.castAdd n = z ∘ Fin.natAdd n := by
      ext i
      simp
    have h₅ (z : Fin (n + m) → R) : (z ∘ finAddFlip) ∘ Fin.natAdd m = z ∘ Fin.castAdd m := by
      ext i
      simp
    simpa only [preimage, mem_ofPred_eq, h₄, h₅] using h₃
  have hfib' (y : Fin n → R) : {x : Fin m → R | Fin.append y x ∈
      {z : Fin (n + m) → R | Γ (z ∘ Fin.natAdd n) (z ∘ Fin.castAdd m)}} = {x | Γ x y} := by
    ext x
    simp [Function.comp_def]
  refine h₁.trans (h₂.trans_le ?_)
  rw [dim_eq_iSup_dim_setOf_dim_fiber_eq_add hΓ']
  refine iSup_le fun k => ?_
  simp only [hfib']
  obtain hem | ⟨y, hy⟩ := {y | S.dim {x | Γ x y} = k}.eq_empty_or_nonempty
  · simp [hem]
  obtain rfl | hk := eq_or_ne k ⊥
  · simp
  have hB (y : Fin n → R) (hy : S.dim {x | Γ x y} = k) : y ∈ B := by
    obtain ⟨x, hx⟩ := dim_ne_bot_iff.1 (hy ▸ hk)
    exact h x y hx
  exact add_le_add (dim_mono hB) (hy ▸ he' y (hB y hy))

end TauCeti.OMinimalStructure

namespace FirstOrder.Language

open TauCeti (OMinimalStructure)

variable (L : Language) (M : Type w) [LinearOrder M] [L.IsOrdered] [L.Structure M]
  [L.OrderedStructure M] [L.IsOMinimal M]

/-- The dimension of a subset of a space with coordinates. It is only meaningful for definable sets.
The dimension of the empty set is `⊥`. -/
noncomputable def dimension {Y : Type*} [PlotSpace L M Y] [HasCoordinates L M Y] (A : Set Y) :
    WithBot ℕ∞ :=
  letI := Preorder.topology M
  (L.oMinimalStructure M).dim (coordinates L M Y '' A)

variable {L M} [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
  {Y : Type w'} [PlotSpace L M Y] [IsSort L M Y] [HasCoordinates L M Y]
  {Z : Type w''} [PlotSpace L M Z] [IsSort L M Z] [HasCoordinates L M Z]

/-- **Comparison of dimensions by a relation.** Let `Γ` be a definable relation. Suppose that
`Γ y z` implies `z ∈ B`. If the sets `{z | Γ y z}` for `y ∈ A` have dimension at least `e`, and the
sets `{y | Γ y z}` for `z ∈ B` have dimension at most `e'`, then `dim A + e ≤ dim B + e'`. -/
theorem dimension_add_le_dimension_add {Γ : Y → Z → Prop}
    (hΓ : L.DefinableOver (univ : Set M) fun p : Y × Z => Γ p.1 p.2) {A : Set Y} {B : Set Z}
    (h : ∀ y z, Γ y z → z ∈ B) {e e' : ℕ}
    (he : ∀ y ∈ A, (e : WithBot ℕ∞) ≤ L.dimension M {z | Γ y z})
    (he' : ∀ z ∈ B, L.dimension M {y | Γ y z} ≤ e') :
    L.dimension M A + e ≤ L.dimension M B + e' := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  have hc := coordinates_injective (L := L) (M := M) (Y := Y)
  have hc' := definableOver_coordinates (L := L) (M := M) (Y := Y)
  have hd := coordinates_injective (L := L) (M := M) (Y := Z)
  have hd' := definableOver_coordinates (L := L) (M := M) (Y := Z)
  unfold dimension at *
  set c := coordinates L M Y
  set d := coordinates L M Z
  refine OMinimalStructure.dim_add_le_dim_add (S := L.oMinimalStructure M)
    (Γ := fun x y => ∃ u v, Γ u v ∧ c u = x ∧ d v = y) ?_ ?_ ?_ ?_
  · refine DefinableOver.definable_oMinimalStructure (.exists_sort (.exists_sort (.and ?_
      (.and ?_ ?_))))
    · exact hΓ.comp (g := fun p : ((Fin _ → M) × Y) × Z => (p.1.2, p.2)) (by fun_prop)
    · exact .eq_tuple (hc'.comp (by fun_prop)) (by fun_prop)
    · exact .eq_tuple (hd'.comp (by fun_prop)) (by fun_prop)
  · rintro _ _ ⟨u, v, huv, rfl, rfl⟩
    exact mem_image_of_mem d (h u v huv)
  · rintro _ ⟨u, hu, rfl⟩
    refine (he u hu).trans (le_of_eq (congrArg _ (Set.ext fun y => ⟨?_, ?_⟩)))
    · rintro ⟨v, huv, rfl⟩
      exact ⟨u, v, huv, rfl, rfl⟩
    · rintro ⟨u', v, huv, h₃, rfl⟩
      exact ⟨v, hc h₃ ▸ huv, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine (le_of_eq (congrArg _ (Set.ext fun x => ⟨?_, ?_⟩))).trans (he' v hv)
    · rintro ⟨u, v', huv, rfl, h₃⟩
      exact ⟨u, hd h₃ ▸ huv, rfl⟩
    · rintro ⟨u, huv, rfl⟩
      exact ⟨u, v, huv, rfl, rfl⟩

theorem dimension_mono {A B : Set Y} (h : A ⊆ B) : L.dimension M A ≤ L.dimension M B :=
  letI := Preorder.topology M
  OMinimalStructure.dim_mono (image_mono h)

@[simp]
theorem dimension_eq_bot_iff {A : Set Y} : L.dimension M A = ⊥ ↔ A = ∅ := by
  let := Preorder.topology M
  rw [dimension, OMinimalStructure.dim_eq_bot_iff, image_eq_empty]

theorem dimension_singleton (y : Y) : L.dimension M {y} = 0 := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  rw [dimension, image_singleton, OMinimalStructure.dim_singleton]

/-- A nonempty set has dimension at least `0`. -/
theorem dimension_nonneg {A : Set Y} (h : A.Nonempty) : 0 ≤ L.dimension M A := by
  obtain ⟨y, hy⟩ := h
  rw [← dimension_singleton (L := L) (M := M) y]
  exact dimension_mono (singleton_subset_iff.2 hy)

/-- A finite set has dimension at most `0`. -/
theorem dimension_le_zero_of_finite {A : Set Y} (h : A.Finite) : L.dimension M A ≤ 0 := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  obtain rfl | hne := A.eq_empty_or_nonempty
  · rw [dimension_eq_bot_iff.2 rfl]
    exact bot_le
  · exact (OMinimalStructure.dim_eq_zero_of_finite (h.image _) (hne.image _)).le

/-- The dimension of a nonempty set is a natural number. The dimensions of all sets are bounded.
-/
theorem exists_dimension_eq (L : Language) (M : Type w) [LinearOrder M] [L.IsOrdered]
    [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M] (Y : Type w') [PlotSpace L M Y]
    [h : HasCoordinates L M Y] :
    ∃ n : ℕ, ∀ A : Set Y, A.Nonempty → ∃ k ≤ n, L.dimension M A = (k : ℕ) := by
  let := Preorder.topology M
  refine ⟨h.exists_coordinates.choose, fun A hA => ?_⟩
  obtain ⟨k, hk, -⟩ := OMinimalStructure.exists_dim_eq_natCast (S := L.oMinimalStructure M)
    (hA.image (coordinates L M Y))
  exact ⟨k, by exact_mod_cast hk ▸ OMinimalStructure.dim_le _ _, hk⟩

/-- The dimension of a union is the maximum of the dimensions. -/
theorem dimension_union {A : Set Y} (hA : L.IsDefinableSetOver (univ : Set M) A) (B : Set Y) :
    L.dimension M (A ∪ B) = max (L.dimension M A) (L.dimension M B) := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  rw [dimension, image_union, OMinimalStructure.dim_union
    hA.image_coordinates.definable_oMinimalStructure]
  rfl

/-- A finite union of definable sets of dimension less than `e` has dimension less than `e`. -/
theorem dimension_biUnion_lt {ι : Type*} {s : ι → Set Y}
    (hs : ∀ i, L.IsDefinableSetOver (univ : Set M) (s i)) {e : WithBot ℕ∞} (he : ⊥ < e)
    (T : Finset ι) (h : ∀ i ∈ T, L.dimension M (s i) < e) :
    L.IsDefinableSetOver (univ : Set M) (⋃ i ∈ T, s i) ∧ L.dimension M (⋃ i ∈ T, s i) < e := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact ⟨.const_prop False, (dimension_eq_bot_iff.2 rfl).trans_lt he⟩
  | insert a T ha ih =>
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biUnion_insert]
    refine ⟨(hs a).or ih'.1, ?_⟩
    rw [dimension_union (hs a)]
    exact max_lt (h a (Finset.mem_insert_self a T)) ih'.2

/-- In a definable family the sets of a given dimension form a definable subfamily. -/
theorem definableOver_dimension_eq {Γ : Y → Z → Prop}
    (hΓ : L.DefinableOver (univ : Set M) fun p : Y × Z => Γ p.1 p.2) (k : WithBot ℕ∞) :
    L.IsDefinableSetOver (univ : Set M) {y | L.dimension M {z | Γ y z} = k} := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  have hc := coordinates_injective (L := L) (M := M) (Y := Y)
  have hc' := definableOver_coordinates (L := L) (M := M) (Y := Y)
  have hd' := definableOver_coordinates (L := L) (M := M) (Y := Z)
  unfold dimension
  set c := coordinates L M Y
  set d := coordinates L M Z
  have h₁ : (L.oMinimalStructure M).Definable _
      {z | ∃ u v, Γ u v ∧ c u = z ∘ Fin.castAdd _ ∧ d v = z ∘ Fin.natAdd _} := by
    refine DefinableOver.definable_oMinimalStructure (.exists_sort (.exists_sort (.and ?_
      (.and ?_ ?_))))
    · exact hΓ.comp (g := fun p : ((Fin _ → M) × Y) × Z => (p.1.2, p.2)) (by fun_prop)
    · exact .eq_tuple (hc'.comp (by fun_prop)) (by fun_prop)
    · exact .eq_tuple (hd'.comp (by fun_prop)) (by fun_prop)
  have h₂ := definable_oMinimalStructure_iff_definableOver.1
    (OMinimalStructure.definable_setOf_dim_fiber_eq h₁ k)
  refine (congrArg _ (funext fun y => propext ?_)).mp (h₂.comp hc')
  rw [mem_ofPred_eq]
  refine Eq.congr_left (congrArg _ (Set.ext fun w => ?_))
  constructor
  · rintro ⟨u, v, huv, h₃, h₄⟩
    have h₅ : c u = c y := h₃.trans (funext fun i => Fin.append_left _ _ i)
    have h₆ : d v = w := h₄.trans (funext fun i => Fin.append_right _ _ i)
    exact ⟨v, hc h₅ ▸ huv, h₆⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨y, v, hv, (funext fun i => (Fin.append_left _ _ i).symm),
      funext fun i => (Fin.append_right _ _ i).symm⟩

section Maps

/-- Definable maps do not raise the dimension. -/
theorem dimension_image_le {f : Y → Z} (hf : L.DefinableOver (univ : Set M) f) {A : Set Y}
    (hA : L.IsDefinableSetOver (univ : Set M) A) : L.dimension M (f '' A) ≤ L.dimension M A := by
  have h := dimension_add_le_dimension_add (Γ := fun z y => y ∈ A ∧ f y = z) (A := f '' A) (B := A)
    (e := 0) (e' := 0) (.and (hA.comp .snd) (.eq_sort (hf.comp .snd) .fst)) (fun z y h => h.1) ?_ ?_
  · simpa using h
  · rintro _ ⟨y, hy, rfl⟩
    rw [Nat.cast_zero, ← dimension_singleton (L := L) (M := M) y]
    exact dimension_mono (singleton_subset_iff.2 ⟨hy, rfl⟩)
  · intro y _
    rw [Nat.cast_zero, ← dimension_singleton (L := L) (M := M) (f y)]
    exact dimension_mono fun z hz => hz.2.symm

/-- If the fibres of a definable map on a definable set `A` have dimension at most `e`, then the
dimension of `A` is at most the dimension of the image plus `e`. -/
theorem dimension_le_dimension_image_add {f : Y → Z} (hf : L.DefinableOver (univ : Set M) f)
    {A : Set Y} (hA : L.IsDefinableSetOver (univ : Set M) A) {e : ℕ}
    (he : ∀ z, L.dimension M {y | y ∈ A ∧ f y = z} ≤ e) :
    L.dimension M A ≤ L.dimension M (f '' A) + e := by
  have h := dimension_add_le_dimension_add (Γ := fun y z => y ∈ A ∧ f y = z) (A := A) (B := f '' A)
    (e := 0) (e' := e) (.and (hA.comp .fst) (.eq_sort (hf.comp .fst) .snd))
    (fun y z h => ⟨y, h.1, h.2⟩) ?_ fun z _ => he z
  · simpa using h
  · intro y hy
    rw [Nat.cast_zero, ← dimension_singleton (L := L) (M := M) (f y)]
    exact dimension_mono (singleton_subset_iff.2 ⟨hy, rfl⟩)

/-- Injective definable maps preserve the dimension. -/
theorem dimension_image_of_injOn {f : Y → Z} (hf : L.DefinableOver (univ : Set M) f) {A : Set Y}
    (hA : L.IsDefinableSetOver (univ : Set M) A) (hinj : InjOn f A) :
    L.dimension M (f '' A) = L.dimension M A := by
  refine (dimension_image_le hf hA).antisymm ?_
  have h := dimension_le_dimension_image_add hf hA (e := 0) fun z => ?_
  · simpa using h
  · obtain h | ⟨y, hy, rfl⟩ := {y | y ∈ A ∧ f y = z}.eq_empty_or_nonempty
    · rw [dimension_eq_bot_iff.2 h]
      exact bot_le
    · rw [Nat.cast_zero, ← dimension_singleton (L := L) (M := M) y]
      exact dimension_mono fun y' hy' => hinj hy'.1 hy hy'.2

end Maps

end FirstOrder.Language
