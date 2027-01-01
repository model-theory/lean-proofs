module

public import Formalized.Common.OMinimalChoice
public import Formalized.Common.OMinimalEuler
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# The Euler characteristic of definable sets in sorts, and free actions of finite groups

Let `M` be an o-minimal expansion of a nonempty dense linear order without endpoints. We consider
the sorts of `M` in the sense of `Formalized.Common.DefinableSort`. A sort `Y` *has coordinates* if
there is an injective definable map from `Y` to a power of `M`, so that `Y` is a copy of a definable
set (`FirstOrder.Language.HasCoordinates`). For the definable subsets of such a sort we have the
Euler characteristic (`FirstOrder.Language.euler`). It does not depend on the coordinates.

* `FirstOrder.Language.mul_euler_eq_mul_euler`: double counting for a definable relation.
* `FirstOrder.Language.euler_image`: invariance under definable bijections.
* `FirstOrder.Language.euler_union`, `FirstOrder.Language.euler_iUnion`,
  `FirstOrder.Language.euler_univ_prod`, `FirstOrder.Language.euler_univ_pi`: sums and products.
* `FirstOrder.Language.card_dvd_euler_preimage`: let `f : Y → Z` be a definable map to an arbitrary
  sort, and let a finite group act definably on `Z`, and freely on the definable set `A ⊆ Z`. If the
  fibres of `f` over `A` have the same Euler characteristic `e ≠ 0`, then the order of the group
  divides the Euler characteristic of `f ⁻¹(A)`. For the identity map this says that the order of a
  finite group that acts freely on a definable set divides its Euler characteristic.
-/

@[expose] public section

-- All statements are about o-minimal expansions of dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open Set

universe w w' w''

namespace FirstOrder.Language

section Coordinates

variable (L : Language) (M : Type w) [L.Structure M]

/-- The space `Y` has an injective definable map to a power of `M`. For a sort this means that it is
a copy of a definable set. -/
class HasCoordinates (Y : Type*) [PlotSpace L M Y] : Prop where
  exists_coordinates : ∃ (n : ℕ) (c : Y → Fin n → M), Function.Injective c ∧
    L.DefinableOver (univ : Set M) c

variable {L M} {Y Z : Type*} [PlotSpace L M Y] [PlotSpace L M Z]

namespace HasCoordinates

theorem of_finite {ι : Type} [Finite ι] {c : Y → ι → M} (hc : Function.Injective c)
    (hc' : L.DefinableOver (univ : Set M) c) : HasCoordinates L M Y := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n, fun y i => c y (e.symm i), fun y y' h => hc (funext fun i => ?_), by fun_prop⟩
  simpa using congrFun h (e i)

instance instSelf : HasCoordinates L M M :=
  ⟨1, fun y _ => y, fun _ _ h => congrFun h 0, by fun_prop⟩

instance instPi {I : Type} [Finite I] [HasCoordinates L M Y] : HasCoordinates L M (I → Y) := by
  obtain ⟨n, c, hc, hc'⟩ := exists_coordinates (L := L) (M := M) (Y := Y)
  refine of_finite (ι := I × Fin n) (c := fun y p => c (y p.1) p.2) (fun y y' h => ?_) ?_
  · exact funext fun i => hc (funext fun j => congrFun h (i, j))
  · exact .pi fun p => (DefinableOver.apply p.2).comp (hc'.comp (.apply p.1))

instance instProd [HasCoordinates L M Y] [HasCoordinates L M Z] : HasCoordinates L M (Y × Z) := by
  obtain ⟨n, c, hc, hc'⟩ := exists_coordinates (L := L) (M := M) (Y := Y)
  obtain ⟨m, d, hd, hd'⟩ := exists_coordinates (L := L) (M := M) (Y := Z)
  refine of_finite (ι := Fin n ⊕ Fin m) (c := fun p => Sum.elim (c p.1) (d p.2))
    (fun p q h => ?_) (.sumElim (hc'.comp .fst) (hd'.comp .snd))
  refine Prod.ext (hc (funext fun i => ?_)) (hd (funext fun i => ?_))
  · exact congrFun h (.inl i)
  · exact congrFun h (.inr i)

/-- A type with an injective map to a space with coordinates has coordinates. -/
theorem comap [HasCoordinates L M Y] {W : Type*} {e : W → Y} (he : Function.Injective e) :
    letI := PlotSpace.comap (L := L) (M := M) e; HasCoordinates L M W := by
  let := PlotSpace.comap (L := L) (M := M) e
  obtain ⟨n, c, hc, hc'⟩ := exists_coordinates (L := L) (M := M) (Y := Y)
  exact ⟨n, fun y => c (e y), hc.comp he, hc'.comp (IsSort.definableOver_comap e)⟩

end HasCoordinates

variable (L M Y) in
/-- An injective definable map from a space with coordinates to a power of `M`. -/
noncomputable def coordinates [h : HasCoordinates L M Y] :
    Y → Fin h.exists_coordinates.choose → M :=
  h.exists_coordinates.choose_spec.choose

theorem coordinates_injective [h : HasCoordinates L M Y] :
    Function.Injective (coordinates L M Y) :=
  h.exists_coordinates.choose_spec.choose_spec.1

@[fun_prop]
theorem definableOver_coordinates [h : HasCoordinates L M Y] :
    L.DefinableOver (univ : Set M) (coordinates L M Y) :=
  h.exists_coordinates.choose_spec.choose_spec.2

end Coordinates

variable (L : Language) (M : Type w) [LinearOrder M] [L.Structure M]

/-- The Euler characteristic of a subset of a space with coordinates. It is only meaningful for
definable sets. -/
noncomputable def euler {Y : Type*} [PlotSpace L M Y] [HasCoordinates L M Y] (A : Set Y) : ℤ :=
  letI := Preorder.topology M
  TauCeti.eulerChar (coordinates L M Y '' A)

variable {L M} [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] [L.IsOrdered]
  [L.OrderedStructure M] [L.IsOMinimal M]
  {Y : Type w'} [PlotSpace L M Y] [IsSort L M Y] [HasCoordinates L M Y]
  {Z : Type w''} [PlotSpace L M Z] [IsSort L M Z]

/-- **Double counting.** Let `Γ` be a definable relation between the definable sets `A` and `B`. If
the sets `{z | Γ y z}` for `y ∈ A` have the Euler characteristic `e`, and the sets `{y | Γ y z}` for
`z ∈ B` have the Euler characteristic `e'`, then `e χ(A) = e' χ(B)`. -/
theorem mul_euler_eq_mul_euler [HasCoordinates L M Z] {Γ : Y → Z → Prop}
    (hΓ : L.DefinableOver (univ : Set M) fun p : Y × Z => Γ p.1 p.2) {A : Set Y}
    (hA : L.IsDefinableSetOver (univ : Set M) A) {B : Set Z}
    (hB : L.IsDefinableSetOver (univ : Set M) B) (h : ∀ y z, Γ y z → y ∈ A ∧ z ∈ B) {e e' : ℤ}
    (he : ∀ y ∈ A, L.euler M {z | Γ y z} = e) (he' : ∀ z ∈ B, L.euler M {y | Γ y z} = e') :
    e * L.euler M A = e' * L.euler M B := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  have hc := coordinates_injective (L := L) (M := M) (Y := Y)
  have hc' := definableOver_coordinates (L := L) (M := M) (Y := Y)
  have hd := coordinates_injective (L := L) (M := M) (Y := Z)
  have hd' := definableOver_coordinates (L := L) (M := M) (Y := Z)
  unfold euler at *
  set c := coordinates L M Y
  set d := coordinates L M Z
  refine TauCeti.OMinimalStructure.mul_eulerChar_eq_mul_eulerChar (S := L.oMinimalStructure M)
    (Γ := fun x y => ∃ u v, Γ u v ∧ c u = x ∧ d v = y) ?_ ?_ ?_ ?_ ?_ ?_
  · refine DefinableOver.definable_oMinimalStructure (.exists_sort (.exists_sort (.and ?_
      (.and ?_ ?_))))
    · exact hΓ.comp (g := fun p : ((Fin _ → M) × Y) × Z => (p.1.2, p.2)) (by fun_prop)
    · exact .eq_tuple (hc'.comp (by fun_prop)) (by fun_prop)
    · exact .eq_tuple (hd'.comp (by fun_prop)) (by fun_prop)
  · refine DefinableOver.definable_oMinimalStructure (P := fun x => ∃ y, y ∈ A ∧ c y = x)
      (.exists_sort (.and (hA.comp .snd) (.eq_tuple (hc'.comp .snd) .fst)))
  · refine DefinableOver.definable_oMinimalStructure (P := fun x => ∃ y, y ∈ B ∧ d y = x)
      (.exists_sort (.and (hB.comp .snd) (.eq_tuple (hd'.comp .snd) .fst)))
  · rintro _ _ ⟨u, v, huv, rfl, rfl⟩
    exact ⟨mem_image_of_mem c (h u v huv).1, mem_image_of_mem d (h u v huv).2⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [← he u hu]
    refine congrArg _ (Set.ext fun y => ⟨?_, ?_⟩)
    · rintro ⟨u', v, huv, h₃, rfl⟩
      exact ⟨v, hc h₃ ▸ huv, rfl⟩
    · rintro ⟨v, huv, rfl⟩
      exact ⟨u, v, huv, rfl, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [← he' v hv]
    refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨u, v', huv, rfl, h₃⟩
      exact ⟨u, hd h₃ ▸ huv, rfl⟩
    · rintro ⟨u, huv, rfl⟩
      exact ⟨u, v, huv, rfl, rfl⟩

theorem euler_empty : L.euler M (∅ : Set Y) = 0 := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  rw [euler, image_empty]
  exact TauCeti.eulerChar_empty

/-- The Euler characteristic of a point is `1`. -/
theorem euler_singleton (y : Y) : L.euler M {y} = 1 := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  rw [euler, image_singleton]
  exact TauCeti.eulerChar_singleton _

/-- The set of the coordinates of a definable set is definable. -/
theorem IsDefinableSetOver.image_coordinates {A : Set Y}
    (hA : L.IsDefinableSetOver (univ : Set M) A) :
    L.IsDefinableSetOver (univ : Set M) (coordinates L M Y '' A) :=
  .exists_sort (.and (hA.comp .snd) (.eq_tuple (definableOver_coordinates.comp .snd) .fst))

theorem isDefinableSetOver_univ {W : Type*} [PlotSpace L M W] :
    L.IsDefinableSetOver (univ : Set M) (univ : Set W) := .const_prop True

theorem IsDefinableSetOver.prod {A : Set Y} (hA : L.IsDefinableSetOver (univ : Set M) A)
    {B : Set Z} (hB : L.IsDefinableSetOver (univ : Set M) B) :
    L.IsDefinableSetOver (univ : Set M) (A ×ˢ B) := .and (hA.comp .fst) (hB.comp .snd)

/-- The Euler characteristic is additive. -/
theorem euler_union {A B : Set Y} (hA : L.IsDefinableSetOver (univ : Set M) A)
    (hB : L.IsDefinableSetOver (univ : Set M) B) (hAB : Disjoint A B) :
    L.euler M (A ∪ B) = L.euler M A + L.euler M B := by
  let := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  rw [euler, euler, euler, image_union]
  exact TauCeti.OMinimalStructure.eulerChar_union
    hA.image_coordinates.definable_oMinimalStructure
    hB.image_coordinates.definable_oMinimalStructure
    ((disjoint_image_iff coordinates_injective).2 hAB)

/-- The Euler characteristic of a finite disjoint union. -/
theorem euler_biUnion {ι : Type*} {s : ι → Set Y}
    (hs : ∀ i, L.IsDefinableSetOver (univ : Set M) (s i))
    (hd : Pairwise fun i j => Disjoint (s i) (s j)) (T : Finset ι) :
    L.IsDefinableSetOver (univ : Set M) (⋃ i ∈ T, s i) ∧
      L.euler M (⋃ i ∈ T, s i) = ∑ i ∈ T, L.euler M (s i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty]
    exact ⟨.const_prop False, euler_empty⟩
  | insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih.2]
    refine ⟨(hs a).or ih.1, euler_union (hs a) ih.1 ?_⟩
    rw [disjoint_iUnion₂_right]
    exact fun i hi => hd fun h => ha (h ▸ hi)

/-- The Euler characteristic of a finite disjoint union. -/
theorem euler_iUnion {ι : Type*} [Fintype ι] {s : ι → Set Y}
    (hs : ∀ i, L.IsDefinableSetOver (univ : Set M) (s i))
    (hd : Pairwise fun i j => Disjoint (s i) (s j)) :
    L.euler M (⋃ i, s i) = ∑ i, L.euler M (s i) := by
  simpa using (euler_biUnion hs hd Finset.univ).2

section Maps

variable [HasCoordinates L M Z]

/-- The Euler characteristic is multiplicative on fibres: if `f` maps `A` to `B`, and the fibres of
`f` on `A` over all points of `B` have the Euler characteristic `e`, then `χ(A) = e χ(B)`. -/
theorem euler_eq_mul_of_mapsTo {f : Y → Z} (hf : L.DefinableOver (univ : Set M) f) {A : Set Y}
    (hA : L.IsDefinableSetOver (univ : Set M) A) {B : Set Z}
    (hB : L.IsDefinableSetOver (univ : Set M) B) (h : MapsTo f A B) {e : ℤ}
    (he : ∀ z ∈ B, L.euler M {y | y ∈ A ∧ f y = z} = e) :
    L.euler M A = e * L.euler M B := by
  have h₁ := mul_euler_eq_mul_euler (Γ := fun y z => y ∈ A ∧ f y = z)
    (.and (hA.comp .fst) (.eq_sort (hf.comp .fst) .snd)) hA hB
    (fun y z hyz => ⟨hyz.1, hyz.2 ▸ h hyz.1⟩) (e := 1) (fun y hy => ?_) he
  · rwa [one_mul] at h₁
  · rw [show {z | y ∈ A ∧ f y = z} = {f y} from Set.ext fun z =>
      ⟨fun h => h.2.symm, fun h => ⟨hy, h.symm⟩⟩, euler_singleton]

/-- The Euler characteristic is invariant under definable bijections. -/
theorem euler_image {f : Y → Z} (hf : L.DefinableOver (univ : Set M) f) {A : Set Y}
    (hA : L.IsDefinableSetOver (univ : Set M) A) (hinj : InjOn f A) :
    L.euler M (f '' A) = L.euler M A := by
  have hB : L.IsDefinableSetOver (univ : Set M) (f '' A) :=
    .exists_sort (.and (hA.comp .snd) (.eq_sort (hf.comp .snd) .fst))
  rw [euler_eq_mul_of_mapsTo hf hA hB (mapsTo_image f A) (e := 1), one_mul]
  rintro _ ⟨y, hy, rfl⟩
  rw [show {y' | y' ∈ A ∧ f y' = f y} = {y} from Set.ext fun y' =>
    ⟨fun h => hinj h.1 hy h.2, fun h => by obtain rfl := h; exact ⟨hy, rfl⟩⟩, euler_singleton]

/-- The Euler characteristic of a product. -/
theorem euler_prod {A : Set Y} {B : Set Z} (hA : L.IsDefinableSetOver (univ : Set M) A)
    (hB : L.IsDefinableSetOver (univ : Set M) B) :
    L.euler M (A ×ˢ B) = L.euler M A * L.euler M B := by
  rw [mul_comm]
  refine euler_eq_mul_of_mapsTo (f := Prod.fst) .fst (hA.prod hB) hA (fun p hp => hp.1)
    fun y hy => ?_
  rw [← euler_image (f := fun z => (y, z)) (A := B) (by fun_prop) hB
    fun z _ z' _ h => (Prod.mk.inj h).2]
  refine congrArg _ (Set.ext fun p => ⟨?_, ?_⟩)
  · rintro ⟨⟨-, h⟩, rfl⟩
    exact ⟨p.2, h, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨hy, hz⟩, rfl⟩

end Maps

/-- The Euler characteristic of a power. -/
theorem euler_univ_pi (n : ℕ) :
    L.euler M (univ : Set (Fin n → Y)) = L.euler M (univ : Set Y) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, ← euler_singleton (L := L) (M := M) (![] : Fin 0 → Y)]
    exact congrArg _ (Set.ext fun y => ⟨fun _ => Subsingleton.elim _ _, fun _ => mem_univ _⟩)
  | succ n ih =>
    have h : (fun p : Y × (Fin n → Y) => (Fin.cons p.1 p.2 : Fin (n + 1) → Y)) '' univ ×ˢ univ =
        univ := by
      refine eq_univ_of_forall fun y => ⟨(y 0, Fin.tail y), ⟨mem_univ _, mem_univ _⟩, ?_⟩
      exact Fin.cons_self_tail y
    rw [← h, euler_image (L := L) (M := M)
      (f := fun p : Y × (Fin n → Y) => (Fin.cons p.1 p.2 : Fin (n + 1) → Y)) (by fun_prop)
      (isDefinableSetOver_univ.prod isDefinableSetOver_univ) ?_,
      euler_prod isDefinableSetOver_univ isDefinableSetOver_univ, ih, pow_succ, mul_comm]
    rintro ⟨y, z⟩ - ⟨y', z'⟩ - h
    obtain ⟨h₁, h₂⟩ := Fin.cons_inj.1 h
    exact Prod.ext h₁ h₂

/-! ### Free actions of finite groups -/

/-- **Free actions.** Let `f : Y → Z` be a definable map from a sort with coordinates to an
arbitrary sort. Let a finite group act definably on `Z`, and freely on the definable set `A ⊆ Z`. If
the fibres of `f` over `A` have the same Euler characteristic `e ≠ 0`, then the order of the group
divides the Euler characteristic of `f ⁻¹(A)`. -/
theorem card_dvd_euler_preimage {Z : Type w} [PlotSpace L M Z] [IsSort L M Z] {f : Y → Z}
    (hf : L.DefinableOver (univ : Set M) f) {A : Set Z}
    (hA : L.IsDefinableSetOver (univ : Set M) A) {e : ℤ} (he₀ : e ≠ 0)
    (he : ∀ z ∈ A, L.euler M (f ⁻¹' {z}) = e) {P : Type*} [Group P] [Finite P] [MulAction P Z]
    (hP : ∀ g : P, L.DefinableOver (univ : Set M) fun z : Z => g • z)
    (hPA : ∀ (g : P), ∀ z ∈ A, g • z ∈ A) (hfree : ∀ z ∈ A, ∀ g : P, g • z = z → g = 1) :
    (Nat.card P : ℤ) ∣ L.euler M (f ⁻¹' A) := by
  have := Fintype.ofFinite P
  -- Choose an element from every orbit.
  obtain ⟨s, hs, hs', hs''⟩ := DefinableOver.exists_choice_of_finite
    (E := fun z : Z => {z' | ∃ g : P, g • z = z'})
    (.ofPred (.exists_finite fun g => .eq_sort ((hP g).comp .fst) .snd))
    (fun z => finite_range fun g : P => g • z) (fun z => ⟨z, 1, one_smul P z⟩)
  have hsg (g : P) (z : Z) : s (g • z) = s z := by
    refine hs'' _ _ (Set.ext fun z' => ⟨?_, ?_⟩)
    · rintro ⟨h, rfl⟩
      exact ⟨h * g, mul_smul h g z⟩
    · rintro ⟨h, rfl⟩
      exact ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul]⟩
  have hss (z : Z) : s (s z) = s z := by
    obtain ⟨g, hg⟩ := hs' z
    rw [← hg, hsg, hg]
  let T : Set Z := {z | z ∈ A ∧ s z = z}
  have hT : L.IsDefinableSetOver (univ : Set M) (f ⁻¹' T) :=
    .and (hA.comp hf) (.eq_sort (hs.comp hf) hf)
  -- Every point `y` over `A` belongs to the points `y'` over the chosen element of its orbit.
  have h := mul_euler_eq_mul_euler (L := L) (M := M) (Y := Y) (Z := Y)
    (Γ := fun y y' => f y ∈ A ∧ f y' = s (f y)) (A := f ⁻¹' A) (B := f ⁻¹' T) (e := e)
    (e' := Nat.card P * e)
    (.and (hA.comp (hf.comp .fst)) (.eq_sort (hf.comp .snd) (hs.comp (hf.comp .fst))))
    (hA.comp hf) hT ?_ ?_ ?_
  · refine ⟨L.euler M (f ⁻¹' T), mul_left_cancel₀ he₀ ?_⟩
    rw [h]
    ring
  · rintro y y' ⟨hy, h⟩
    obtain ⟨g, hg⟩ := hs' (f y)
    refine ⟨hy, ?_, ?_⟩
    · rw [h, ← hg]
      exact hPA g _ hy
    · rw [h, hss]
  · intro y hy
    rw [← he (s (f y)) ?_]
    · exact congrArg _ (Set.ext fun y' => ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩)
    · obtain ⟨g, hg⟩ := hs' (f y)
      rw [← hg]
      exact hPA g _ hy
  · rintro y' ⟨hy', h⟩
    have h₁ : {y | f y ∈ A ∧ f y' = s (f y)} = ⋃ g : P, f ⁻¹' {g • f y'} := by
      ext y
      simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨-, h₂⟩
        obtain ⟨g, hg⟩ := hs' (f y)
        exact ⟨g⁻¹, by rw [h₂, ← hg, inv_smul_smul]⟩
      · rintro ⟨g, hg⟩
        rw [hg, hsg, h]
        exact ⟨hPA g _ hy', rfl⟩
    have h₂ (g : P) : L.IsDefinableSetOver (univ : Set M) (f ⁻¹' {g • f y'}) :=
      .eq_sort hf (.const_sort _)
    rw [h₁, euler_iUnion h₂, Finset.sum_congr rfl fun g _ => he _ (hPA g _ hy'), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    intro g g' hg
    refine disjoint_left.2 fun y (hy : f y = g • f y') (hy'' : f y = g' • f y') => hg ?_
    have h₃ : (g'⁻¹ * g) • f y' = f y' := by rw [mul_smul, ← hy, hy'', inv_smul_smul]
    exact (inv_mul_eq_one.1 (hfree _ hy' _ h₃)).symm

end FirstOrder.Language
