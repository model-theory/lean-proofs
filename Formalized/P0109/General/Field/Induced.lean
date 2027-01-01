module

public import Formalized.Common.OMinimalOfLanguage
public import Formalized.P0109.General.Linear.AutGroup
public import Formalized.P0109.General.Linear.Transfer
public import TauCeti.Algebra.Lie.Hom
import Formalized.Common.OMinimalRealClosed

/-!
# The structure that `M` induces on a definable field

Let `F` be a definable ordered field in the o-minimal structure `M` whose universe is a convex
subset of `M` (`DefField`). The subsets of the powers of `F` that are definable in `M` are the
definable sets of an o-minimal structure on `F` (`DefField.oMinimalStructure`). The main point is
that a definable subset of `F` is a finite union of points and open intervals. This is true because
the universe is convex: an open interval of `M` meets it in an open interval of `F`, or in the empty
set (`isOpenIntervalOrRay_preimage`). So there is an o-minimal expansion of the ordered field `F`
with these definable sets (`DefField.exists_structure`).

* `DefField.isRealClosed`: so `F` is a real closed field.
* `DefField.exists_lieData`: let `S` be a group in `M` whose elements have definable coordinates in
  `F`. Then the theorem on groups without normal abelian subgroups in o-minimal expansions of fields
  (`exists_lieData_of_field`) can be applied to `S`.
* `exists_representation_of_isLieData`: the result as a homomorphism from `S` to the automorphism
  group of a Lie algebra.

This is used in the file `Main` when all elements of the group under consideration have coordinates
in the field. Then the theorem for groups in o-minimal expansions of fields gives the result.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

section LieData

variable {F : Type w} [Field F] {S : Type w} [Group S] {n m : ℕ} {c : Fin n → Fin n → Fin n → F}
  {A : S → Matrix (Fin n) (Fin n) F} {E : Fin m → Matrix (Fin n) (Fin n) F}

/-- The representation that is given by Lie data. -/
theorem exists_representation_of_isLieData (hn : 0 < n) (h : IsLieData c A E) :
    ∃ (𝔰 : Type w) (_ : LieRing 𝔰) (_ : LieAlgebra F 𝔰) (φ : S →* (𝔰 ≃ₗ⁅F⁆ 𝔰)),
      Module.Finite F 𝔰 ∧ LieAlgebra.IsKilling F 𝔰 ∧ Nontrivial 𝔰 ∧ Function.Injective φ ∧
        φ.range.FiniteIndex ∧ ∀ (x : 𝔰) (l : Module.Dual F 𝔰), ∃ a b : Fin n → F, ∀ g,
          l (φ g x) = ∑ i, (∑ k, A g i k * a k) * b i := by
  let := lieRingOfConst h.isLieConst
  let := lieAlgebraOfConst h.isLieConst
  let φ : S →* ((Fin n → F) ≃ₗ⁅F⁆ (Fin n → F)) :=
    MonoidHom.mk' (fun g => autOfMatrix h.isLieConst (h.isConstAut g)) fun g g' => by
      refine LieEquiv.ext fun x => ?_
      change (A (g * g')).mulVec x = (A g).mulVec ((A g').mulVec x)
      rw [h.map_mul, Matrix.mulVec_mulVec]
  have hφ : ∀ g x, φ g x = (A g).mulVec x := fun _ _ => rfl
  have : Nontrivial (Fin n → F) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  refine ⟨Fin n → F, inferInstance, inferInstance, φ, inferInstance,
    isKilling_of_isNondegConst h.isLieConst h.isNondegConst, this, ?_, ?_, fun x l =>
      ⟨x, fun i => l (Pi.single i 1), fun g => ?_⟩⟩
  · intro g g' hg
    refine h.injective (Matrix.ext_iff_mulVec.2 fun x => ?_)
    rw [← hφ, ← hφ, hg]
  · -- every automorphism lies in one of finitely many cosets
    let q : Fin m → ((Fin n → F) ≃ₗ⁅F⁆ (Fin n → F)) ⧸ φ.range :=
      fun i => QuotientGroup.mk (autOfMatrix h.isLieConst (h.isConstAut_rep i))
    have hq : Function.Surjective q := by
      intro y
      obtain ⟨ψ, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨B, hB, hBψ⟩ := exists_matrix_of_aut h.isLieConst ψ
      obtain ⟨i, s, h'⟩ := h.exists_eq B hB
      refine ⟨i, QuotientGroup.eq.2 ⟨s, ?_⟩⟩
      rw [eq_inv_mul_iff_mul_eq]
      refine LieEquiv.ext fun x => ?_
      change (E i).mulVec ((A s).mulVec x) = ψ x
      rw [Matrix.mulVec_mulVec, ← h', hBψ]
    have := Finite.of_surjective q hq
    exact Subgroup.finiteIndex_of_finite_quotient
  · conv_lhs => rw [hφ, pi_eq_sum_univ' ((A g).mulVec x), map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl

end LieData

section Intervals

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β}

/-- Let `f` be a strictly increasing map between linear orders whose range is convex. Then the
preimage of an open interval, possibly unbounded or empty, is an interval of the same kind. -/
theorem isOpenIntervalOrRay_preimage (hf : StrictMono f) (hr : (range f).OrdConnected) {I : Set β}
    (hI : I.IsOpenIntervalOrRay) : (f ⁻¹' I).IsOpenIntervalOrRay := by
  have hout {a : β} (ha : a ∉ range f) : (∀ x, f x < a) ∨ ∀ x, a < f x := by
    by_contra h
    push Not at h
    obtain ⟨⟨x, hx⟩, y, hy⟩ := h
    exact ha (hr.out (mem_range_self y) (mem_range_self x) ⟨hy, hx⟩)
  have h₁ (a : β) : (f ⁻¹' Ioi a).IsOpenIntervalOrRay := by
    by_cases ha : a ∈ range f
    · obtain ⟨c, rfl⟩ := ha
      rw [show f ⁻¹' Ioi (f c) = Ioi c from ext fun x => hf.lt_iff_lt]
      exact .Ioi c
    · rcases hout ha with h | h
      · rw [show f ⁻¹' Ioi a = ∅ from eq_empty_of_forall_notMem fun x hx => (h x).asymm hx]
        exact .empty
      · rw [show f ⁻¹' Ioi a = univ from eq_univ_of_forall h]
        exact .univ
  have h₂ (a : β) : (f ⁻¹' Iio a).IsOpenIntervalOrRay := by
    by_cases ha : a ∈ range f
    · obtain ⟨c, rfl⟩ := ha
      rw [show f ⁻¹' Iio (f c) = Iio c from ext fun x => hf.lt_iff_lt]
      exact .Iio c
    · rcases hout ha with h | h
      · rw [show f ⁻¹' Iio a = univ from eq_univ_of_forall h]
        exact .univ
      · rw [show f ⁻¹' Iio a = ∅ from eq_empty_of_forall_notMem fun x hx => (h x).asymm hx]
        exact .empty
  obtain rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ := isOpenIntervalOrRay_iff.1 hI
  · exact .empty
  · exact .univ
  · exact h₂ b
  · exact h₁ a
  · exact (h₁ a).inter (h₂ b)

/-- Let `f` be a strictly increasing map between linear orders whose range is convex. Then the
preimage of a finite union of points and open intervals is a set of the same kind. -/
theorem isFiniteUnionOfPointsAndIntervals_preimage (hf : StrictMono f)
    (hr : (range f).OrdConnected) {s : Set β} (hs : s.IsFiniteUnionOfPointsAndIntervals) :
    (f ⁻¹' s).IsFiniteUnionOfPointsAndIntervals := by
  obtain ⟨P, ℐ, hP, hℐ, hI, rfl⟩ := hs
  refine ⟨f ⁻¹' P, preimage f '' ℐ, hP.preimage hf.injective.injOn, hℐ.image _, ?_, ?_⟩
  · rintro _ ⟨I, hI', rfl⟩
    exact isOpenIntervalOrRay_preimage hf hr (hI I hI')
  · rw [preimage_union, sUnion_image, preimage_sUnion]

/-- A finite union of points and open intervals, in terms of the end points of the intervals. -/
theorem exists_finset_endpoints {s : Set α} (hs : s.IsFiniteUnionOfPointsAndIntervals) :
    ∃ (P : Finset α) (J : Finset (WithBot α × WithTop α)),
      s = {x | x ∈ P ∨ ∃ p ∈ J, p.1 < (x : WithBot α) ∧ (x : WithTop α) < p.2} := by
  classical
  obtain ⟨P, ℐ, hP, hℐ, hI, rfl⟩ := hs
  choose! p hp using fun I hI' => (hI I hI').exists_endpoints
  refine ⟨hP.toFinset, hℐ.toFinset.image p, ?_⟩
  ext x
  refine or_congr hP.mem_toFinset.symm ⟨?_, ?_⟩
  · rintro ⟨I, hI', hx⟩
    rw [hp I hI'] at hx
    exact ⟨p I, Finset.mem_image_of_mem p (hℐ.mem_toFinset.2 hI'), hx⟩
  · rintro ⟨q, hq, hx⟩
    obtain ⟨I, hI', rfl⟩ := Finset.mem_image.1 hq
    refine ⟨I, hℐ.mem_toFinset.1 hI', ?_⟩
    rw [hp I (hℐ.mem_toFinset.1 hI')]
    exact hx

end Intervals

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [L.Structure M]
  {F : Type w} [Field F] [LinearOrder F] (C : DefField L M F)

/-- A set of tuples of elements of the field is definable for the calculus if and only if the set of
the tuples of elements of `M` that represent its elements is definable. -/
theorem DefField.isDefinableSetOver_pi_iff {n : ℕ} {X : Set (Fin n → F)} :
    letI := C.plotSpace
    L.IsDefinableSetOver (univ : Set M) X ↔
      (univ : Set M).Definable L ((fun x : Fin n → F => C.code ∘ x) '' X) := by
  let := C.plotSpace
  have := C.isSort
  have hcode : L.DefinableOver (univ : Set M) fun x : Fin n → F => C.code ∘ x :=
    .pi fun i => C.definableOver_code.comp (.apply i)
  rw [← isDefinableSetOver_iff_definable]
  constructor
  · intro h
    exact .exists_sort (.and (h.comp .snd) (.eq_tuple (hcode.comp .snd) .fst))
  · intro h
    exact (h.comp hcode).congr' fun x =>
      propext (C.strictMono.injective.comp_left.mem_set_image)

variable [L.IsOMinimal M]

/-- The definable subsets of the field are finite unions of points and open intervals. -/
theorem DefField.isFiniteUnionOfPointsAndIntervals {s : Set F}
    (hs : letI := C.plotSpace; L.IsDefinableSetOver (univ : Set M) s) :
    s.IsFiniteUnionOfPointsAndIntervals := by
  have h₁ := isDefinableSetOver_iff_definable₁.1 (C.isDefinableSetOver_iff.1 hs)
  have h₂ := isFiniteUnionOfPointsAndIntervals_preimage C.strictMono C.ordConnected
    h₁.isFiniteUnionOfPointsAndIntervals
  rwa [preimage_image_eq _ C.strictMono.injective] at h₂

variable [L.IsOrdered] [L.OrderedStructure M]

/-- The subsets of the powers of the field that are definable in `M` form an o-minimal structure on
the field. -/
noncomputable def DefField.oMinimalStructure : TauCeti.OMinimalStructure F :=
  letI := C.plotSpace
  haveI := C.isFieldSort
  { Definable' := fun _ s => L.IsDefinableSetOver (univ : Set M) s
    isSetAlgebra' := fun _ =>
      { empty_mem := .const_prop False
        compl_mem := fun _ hs => .not hs
        union_mem := fun _ _ hs ht => .or hs ht }
    definable_setOf_tail_mem' := fun hs => hs.comp (.pi fun i => .apply i.succ)
    definable_setOf_init_mem' := fun hs => hs.comp (.pi fun i => .apply i.castSucc)
    definable_setOf_eq' := fun _ i j => .eq_sort (.apply i) (.apply j)
    definable_setOf_lt' := .lt_sort (.apply 0) (.apply 1)
    definable_image_tail' := fun hs =>
      .exists_sort (.and (hs.comp .snd)
        (.eq_sort (.pi fun i => (DefinableOver.apply i.succ).comp .snd) .fst))
    definable_one_iff' := by
      intro s
      constructor
      · intro hs
        have hs' : L.IsDefinableSetOver (univ : Set M) {t : F | (fun _ : Fin 1 => t) ∈ s} :=
          hs.comp (.pi fun _ => .id)
        obtain ⟨P, J, h⟩ := exists_finset_endpoints (C.isFiniteUnionOfPointsAndIntervals hs')
        refine ⟨P, J, ext fun x => ?_⟩
        have h₁ := Set.ext_iff.1 h (x 0)
        have h₀ : (fun _ => x 0) = x := funext fun i => congrArg x (Subsingleton.elim 0 i)
        rwa [mem_ofPred_eq, h₀] at h₁
      · rintro ⟨P, J, rfl⟩
        have h₁ (a : WithBot F) : L.DefinableOver (univ : Set M) fun x : Fin 1 → F =>
            a < (x 0 : WithBot F) := by
          cases a with
          | bot => exact (DefinableOver.const_prop True).congr' fun x => by simp
          | coe a =>
            exact (DefinableOver.lt_sort (.const_sort a) (.apply 0)).congr' fun x => by simp
        have h₂ (b : WithTop F) : L.DefinableOver (univ : Set M) fun x : Fin 1 → F =>
            (x 0 : WithTop F) < b := by
          cases b with
          | top => exact (DefinableOver.const_prop True).congr' fun x => by simp
          | coe b =>
            exact (DefinableOver.lt_sort (.apply 0) (.const_sort b)).congr' fun x => by simp
        have h₃ : L.DefinableOver (univ : Set M) fun x : Fin 1 → F =>
            (∃ a : P, x 0 = a) ∨ ∃ p : J, p.1.1 < (x 0 : WithBot F) ∧ (x 0 : WithTop F) < p.1.2 :=
          .or (.exists_finite fun a => .eq_sort (.apply 0) (.const_sort (a : F)))
            (.exists_finite fun p => .and (h₁ p.1.1) (h₂ p.1.2))
        exact h₃.congr' fun x => propext (or_congr
          ⟨fun ⟨a, h⟩ => h ▸ a.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
          ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩) }

/-- The definable sets of the o-minimal structure on the field. -/
theorem DefField.definable_oMinimalStructure_iff {n : ℕ} {X : Set (Fin n → F)} :
    C.oMinimalStructure.Definable n X ↔
      letI := C.plotSpace; L.IsDefinableSetOver (univ : Set M) X :=
  TauCeti.OMinimalStructure.definable_def _

/-- **The induced structure.** There is an o-minimal expansion of the ordered field `F` whose
definable sets are the sets that are definable in `M`. -/
theorem DefField.exists_structure :
    ∃ (L' : Language.{0, w}) (_ : L'.IsOrdered) (_ : L'.Structure F), L'.OrderedStructure F ∧
      L'.IsOMinimal F ∧ DefinableField L' F ∧ ∀ (n : ℕ) (X : Set (Fin n → F)),
        (univ : Set F).Definable L' X ↔
          (univ : Set M).Definable L ((fun x : Fin n → F => C.code ∘ x) '' X) := by
  let := C.plotSpace
  have := C.isFieldSort
  -- the language has a relation symbol for every definable set
  let S := C.oMinimalStructure
  have hle : S.Definable 2 {x : Fin 2 → F | x 0 ≤ x 1} :=
    C.definable_oMinimalStructure_iff.2 (.le_sort (.apply 0) (.apply 1))
  let _ : S.language.IsOrdered := ⟨TauCeti.OMinimalStructure.relationSymbol hle⟩
  have hdef (A : Set F) {n : ℕ} {X : Set (Fin n → F)} :
      A.Definable S.language X ↔ L.IsDefinableSetOver (univ : Set M) X :=
    (TauCeti.OMinimalStructure.definable_iff_setDefinable_language A).symm.trans
      C.definable_oMinimalStructure_iff
  refine ⟨S.language, inferInstance, inferInstance, ⟨fun x => ?_⟩, ⟨fun s hs => ?_⟩, ⟨?_, ?_⟩,
    fun n X => (hdef univ).trans C.isDefinableSetOver_pi_iff⟩
  · exact TauCeti.OMinimalStructure.relMap_relationSymbol hle x
  · have h₁ : L.IsDefinableSetOver (univ : Set M) {x : Fin 1 → F | x 0 ∈ s} := (hdef univ).1 hs
    exact C.isFiniteUnionOfPointsAndIntervals (h₁.comp (g := fun (t : F) (_ : Fin 1) => t)
      (.pi fun _ => .id))
  · exact definableFun_iff_definable_setOf_eq_tail.2
      ((hdef ∅).2 (.eq_sort (.apply (0 : Fin 3)) (.add_sort (.apply 1) (.apply 2))))
  · exact definableFun_iff_definable_setOf_eq_tail.2
      ((hdef ∅).2 (.eq_sort (.apply (0 : Fin 3)) (.mul_sort (.apply 1) (.apply 2))))

variable [IsStrictOrderedRing F]

include C in
/-- A definable field whose universe is a convex subset of an o-minimal structure is real closed. -/
theorem DefField.isRealClosed : IsRealClosed F := by
  obtain ⟨L', _, _, _, _, _, -⟩ := C.exists_structure
  exact IsOMinimal.isRealClosed (L := L')

variable {S : Type w} [Group S] [PlotSpace L M S] [IsSort L M S] [DefinableMul L M S]

/-- **Groups with coordinates in the field.** Let `S` be an infinite group such that every element
of `S` is given by a tuple of elements of `F`. Suppose that elements of `S` with finitely many
conjugates and definable abelian normal subgroups of `S` are trivial. Then `S` is a group of finite
index in the automorphism group of a Lie algebra on `F ^ n` with non-degenerate Killing form. -/
theorem DefField.exists_lieData [Infinite S] {m : ℕ} {T : Set (Fin m → M)}
    (hTC : ∀ x ∈ T, ∀ i, x i ∈ range C.code) {τ : (Fin m → M) → S}
    (hτ : L.DefinableOver (univ : Set M) τ) (hsurj : τ '' T = univ)
    (H1 : ∀ g : S, {x | ∃ z : S, z * g * z⁻¹ = x}.Finite → g = 1)
    (H2 : ∀ H : Subgroup S, H.Normal → L.DefinableOver (univ : Set M) (fun g : S => g ∈ H) →
      (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) → H = ⊥) :
    ∃ (n : ℕ) (c : Fin n → Fin n → Fin n → F) (A : S → Matrix (Fin n) (Fin n) F) (k : ℕ)
      (E : Fin k → Matrix (Fin n) (Fin n) F), 0 < n ∧
        (∀ i j, L.DefinableOver (univ : Set M) fun g => C.code (A g i j)) ∧ IsLieData c A E := by
  obtain ⟨L', _, _, _, _, _, hL'⟩ := C.exists_structure
  let := C.plotSpace
  have := C.isFieldSort
  have : Nontrivial M := C.strictMono.injective.nontrivial
  -- the definable conditions on tuples of elements of the field are the same in both structures
  have hP {α : Type} [Finite α] {P : (α → F) → Prop} :
      L'.DefinableOver (univ : Set F) P ↔ L.DefinableOver (univ : Set M) P := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    have h₁ : L'.DefinableOver (univ : Set F) (fun x : Fin n → F => P fun i => x (e i)) ↔
        L.DefinableOver (univ : Set M) fun x : Fin n → F => P fun i => x (e i) :=
      definableOver_iff_definable.trans ((hL' n _).trans C.isDefinableSetOver_pi_iff.symm)
    have h₂ (x : α → F) : (P fun i => (x ∘ e.symm) (e i)) = P x :=
      congrArg P (funext fun i => congrArg x (e.symm_apply_apply i))
    constructor
    · intro h
      exact ((h₁.1 (h.comp (.pi fun i => .apply (e i)))).comp
        (g := fun (x : α → F) (i : Fin n) => x (e.symm i)) (.pi fun i => .apply _)).congr' h₂
    · intro h
      exact ((h₁.2 (h.comp (.pi fun i => .apply (e i)))).comp
        (g := fun (x : α → F) (i : Fin n) => x (e.symm i)) (.pi fun i => .apply _)).congr' h₂
  -- the elements of the group are parametrized by tuples of elements of the field
  let π (x : Fin m → F) : S := τ (C.code ∘ x)
  have hπ : L.DefinableOver (univ : Set M) π :=
    hτ.comp (.pi fun i => C.definableOver_code.comp (.apply i))
  have hπs : Function.Surjective π := by
    intro s
    obtain ⟨t, ht, rfl⟩ : s ∈ τ '' T := hsurj ▸ mem_univ s
    choose x hx using hTC t ht
    exact ⟨x, congrArg τ (funext hx)⟩
  have hπ' {α : Type} (e : Fin m → α) :
      L.DefinableOver (univ : Set M) fun z : α → F => π (z ∘ e) :=
    hπ.comp (.pi fun i => .apply (e i))
  let D : L'.InterpGroup F S :=
    { n := m
      carrier := univ
      proj := π
      surjOn := fun s _ => (hπs s).imp fun x hx => ⟨mem_univ x, hx⟩
      definable_carrier := definable_univ
      definable_eq := definableOver_iff_definable.1 (hP.2
        (.and (.const_prop (True ∧ True)) (.eq_sort (hπ' Sum.inl) (hπ' Sum.inr))))
      definable_mul := definableOver_iff_definable.1 (hP.2 (.and (.const_prop (True ∧ True ∧ True))
        (.eq_sort (.mul_group (hπ' (Sum.inl ∘ Sum.inl)) (hπ' (Sum.inl ∘ Sum.inr)))
          (hπ' Sum.inr)))) }
  let := plots D
  have := isSort_plots D
  have := definableMul_plots D
  -- a definable set in the induced structure is definable in `M`
  have hset {H : Set S} (h : L'.IsDefinableSetOver (univ : Set F) H) :
      L.IsDefinableSetOver (univ : Set M) H := by
    have h₁ := hP.1 (definableOver_iff_definable.2 (isDefinable_iff_plots.2 h))
    exact .of_comp_surjective hπs hπ (h₁.congr' fun x => propext (and_iff_right (mem_univ x)))
  obtain ⟨n, c, A, k, E, hn, hA, hdata⟩ := exists_lieData_of_field (L := L') (R := F) H1
    fun H hH hHD => H2 H hH (hset hHD)
  refine ⟨n, c, A, k, E, hn, fun i j => C.definableOver_code.comp
    (.of_comp_surjective hπs hπ (.of_graph_sort ?_)), hdata⟩
  have h₁ := (definableOver_proj_iff (D := D) (P := fun (a : F) g => A g i j = a)).1
    (.eq_sort ((hA i j).comp .snd) .fst)
  have h₂ := hP.1 (h₁.comp (g := fun z : Fin m ⊕ Unit → F => (z (.inr ()), fun i => z (.inl i)))
    (by fun_prop))
  exact (h₂.comp (g := fun p : (Fin m → F) × F => Sum.elim p.1 fun _ => p.2)
    (by fun_prop)).congr' fun p => propext (and_iff_right (mem_univ p.1))

end P0109.General
