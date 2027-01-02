module

public import Formalized.Common.InterpGroupOver
public import Formalized.P0010.General.Defs
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import PaperLib.ModelTheory.Stability.DefinableClosure
public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Formalized.Common.DefinableRelations
import Formalized.P0010.General.Conclusion
import Formalized.P0010.General.Minimal
import Formalized.P0010.General.DenseCover
import Formalized.P0010.General.Discrete.Constant
import Formalized.P0010.General.Discrete.Covers
import Formalized.P0010.General.Discrete.DenseCore
import Formalized.P0010.General.Discrete.InducedLanguage
import Formalized.P0010.General.Discrete.Orthogonal
import Formalized.P0010.General.Reinterpret
import Formalized.P0010.Setup.Basic

/-!
# Zilber's trichotomy for structures interpreted in arbitrary o-minimal structures

Castle and Hasson's theorem, conjectured by Y. Peterzil (announced in *Strongly minimal relics of
T-convex fields*, Model Theory 5 (2026), page 184; their proof has not yet appeared); another proof.

Let `U` be an o-minimal structure, whose order is not assumed to be dense, and let `M` be a strongly
minimal structure that is a reduct of a structure interpreted in `U` and that is not locally
modular. We prove that there are an open interval `J` of `U` and a real closed field with universe
`J` and with the order of `U`, definable in `U`, such that the field `J[i]` is interpretable in `M`;
its universe is a strongly minimal set, the isomorphism between the interpreted field and `J[i]` is
definable in `U`, and there is an interpretable relation between the elements of the field and of
`M` whose projections have finite fibres and images with finite complements
(`P0010.exists_stronglyMinimal_field_of_isOMinimal`). This is Theorem 1.2 of the paper.

If `U` is an expansion of an ordered field, then this field can be taken for `J`
(`P0010.exists_stronglyMinimal_field`). We reduce the general case to this one in three steps.

* Definable maps from `U` to `M` are eventually constant along all sequences of consecutive elements
  of `U` (`P0010.IsConsecutive.exists_forall_eq_of_planeFamily`). It follows that `M` is the union
  of the images of finitely many definable maps from powers of the dense part of `U`
  (`P0010.ConstantOnSequences.exists_cover`).
* So `M` is interpreted in a dense o-minimal structure without end points that is contained in `U`
  (`P0010.denseCore`). There the curves in `M` give a definable ordered field on an interval, and
  `M` is the union of the images of finitely many definable maps from powers of this interval
  (`P0010.exists_defField_cover`).
* Now we apply the theorem for expansions of ordered fields to the structure that `U` induces on
  this interval (`P0010.exists_field_of_defField`).

The paper quotes the trichotomy theorem of Y. Peterzil and S. Starchenko and, for orders that are
not dense, the theorem of A. Pillay and C. Steinhorn on elementary extensions of o-minimal
structures. Both are not needed here.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language P0109.General Trichotomy

universe u v u' v' w w'

namespace P0010

variable {L : Language.{u, v}} {U : Type w} [LinearOrder U] [L.Structure U] {L' : Language.{u', v'}}
  {M : Type w'} [L'.Structure M]

omit [LinearOrder U] [L.Structure U] [L'.Structure M] in
/-- If a finite subset of `U` and finitely many maps cover `M`, then `M` is finite. -/
private theorem finite_of_cover {D : Set U} (hD : D.Finite) {K m : ℕ}
    {c : Fin K → (Fin m → U) → M} (hcover : ∀ v, ∃ k x, (∀ i, x i ∈ D) ∧ c k x = v) :
    Finite M := by
  have h₁ : {x : Fin m → U | ∀ i, x i ∈ D}.Finite := by
    have h := Set.Finite.pi (t := fun _ : Fin m => D) fun _ => hD
    exact h.subset fun x hx i _ => hx i
  have h₂ : (⋃ k : Fin K, c k '' {x : Fin m → U | ∀ i, x i ∈ D}).Finite :=
    finite_iUnion fun k => h₁.image _
  refine Set.finite_univ_iff.1 (h₂.subset fun v _ => ?_)
  obtain ⟨k, x, hx, hv⟩ := hcover v
  exact mem_iUnion.2 ⟨k, x, hx, hv⟩

/-- The main theorem, if the order is given by a symbol of the language. -/
private theorem exists_field_aux [L.IsOrdered] [L.OrderedStructure U] [L.IsOMinimal U]
    (hM : L'.IsStronglyMinimal M) (I : InducedReduct L U L' M) (hlm : ¬ IsLocallyModular L' M) :
    ∃ (J : Set U) (_ : Field J), J.IsOpenIntervalOrRay ∧ IsStrictOrderedRing J ∧ IsRealClosed J ∧
      (univ : Set U).Definable L {z : Fin 3 → U | ∃ x y : J, z = ![↑x, ↑y, ↑(x + y)]} ∧
      (univ : Set U).Definable L {z : Fin 3 → U | ∃ x y : J, z = ![↑x, ↑y, ↑(x * y)]} ∧
      ∃ D : InterpRing L' M (QuadraticAlgebra J (-1) 0), D.IsStronglyMinimal ∧
        (univ : Set U).Definable L {z : (Fin D.n × Fin I.n) ⊕ Fin 2 → U |
          (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
          (fun i => I.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
          ∃ x y : J, z (.inr 0) = x ∧ z (.inr 1) = y ∧
            D.proj (fun i => I.proj fun j => z (.inl (i, j))) = ⟨x, y⟩} ∧
        ∃ Γ : Set (QuadraticAlgebra J (-1) 0 × M), D.IsDefinableRel Γ ∧
          IsFiniteCorrespondence Γ := by
  classical
  have _ : Infinite M := hM.1
  obtain ⟨T⟩ := P0021.exists_planeFamily hM hlm
  let _ := I.toSort.plotSpace
  have _ : IsSort L U M := I.toSort.isSort
  have hred : IsReduct L U L' M := I.isReduct
  -- the discrete part does not contribute, and the dense part covers `M`
  have hconst : ConstantOnSequences L U (univ : Set M) := fun R e he f hf _ =>
    he.exists_forall_eq_of_planeFamily T (hred.definable_planeFamily T) hf
  obtain ⟨K₀, m₀, c₀, hc₀, hcover₀⟩ := hconst.exists_cover
  have hinf : (densePart U).Infinite := fun hfin =>
    not_finite_iff_infinite.2 ‹Infinite M› (finite_of_cover hfin hcover₀)
  have hne : (denseCore U).Nonempty := nonempty_denseCore (L := L) hinf
  obtain ⟨K₁, c₁, hc₁, hcover₁⟩ :=
    exists_cover_of_finite_diff (finite_densePart_diff (L := L) (U := U)) hne hc₀ hcover₀
  -- the dense order `F` inside of `U`, with the induced structure
  let F := denseCore U
  have _ : Nonempty F := hne.to_subtype
  have _ : DenselyOrdered F := denselyOrdered_denseCore (L := L)
  have _ : NoMinOrder F := noMinOrder_denseCore (L := L)
  have _ : NoMaxOrder F := noMaxOrder_denseCore (L := L)
  have _ : Infinite F := NoMaxOrder.infinite
  let _ : PlotSpace L U F := PlotSpace.comap Subtype.val
  have hval : L.DefinableOver (univ : Set U) (Subtype.val : F → U) := IsSort.definableOver_comap _
  have _ : IsSort L U F := IsSort.isSort_comap Subtype.val_injective (by
    rw [Subtype.range_coe]
    exact definable_denseCore)
  obtain ⟨Λ, _, _, _, _, hΛ⟩ := exists_induced_language (L := L) (U := U) (F := F)
    (.lt (hval.comp .fst) (hval.comp .snd)) fun s hs =>
      isFiniteUnion_of_denseCore (.exists_sort (P := fun (u : U) (x : F) => x ∈ s ∧ (x : U) = u)
        (.and (hs.comp .snd) (.eq (hval.comp .snd) .fst)))
  obtain ⟨π, hπ, hπs⟩ := exists_surjective_of_cover hval hc₁ (by rwa [Subtype.range_coe])
  -- `M` is interpreted in `F`, and there is a definable field on an interval of `F`
  let I₁ : InducedReduct Λ F L' M := inducedReductOfSurjective hΛ hred hπ hπs
  let _ : PlotSpace Λ F M := I₁.toSort.plotSpace
  have _ : IsSort Λ F M := I₁.toSort.isSort
  obtain ⟨E, _, _, C, hE, hdisj, K₂, m₂, c₂, hc₂, hcover₂⟩ :=
    exists_defField_cover (L := Λ) (U := F) I₁.isReduct T (P := Subtype.val ⁻¹' separatingPoints U)
      ((finite_separatingPoints (L := L) (U := U)).preimage Subtype.val_injective.injOn)
  -- this field is definable in `U`, and its universe is an interval of `U`
  let C' : DefField L U E :=
    { code := fun x => C.code x
      strictMono := fun x y hxy => C.strictMono hxy
      ordConnected := by
        have h := ordConnected_of_disjoint (L := L) C.ordConnected (by
          rintro _ ⟨x, rfl⟩
          exact hdisj x)
        rwa [← range_comp] at h
      definable_add := by
        have h := (hΛ _).1 (isDefinableSetOver_iff_definable.2 C.definable_add)
        refine isDefinableSetOver_iff_definable.1 ((congrArg _ (funext fun z => propext ?_)).mp
          (.exists_sort (P := fun (z : Fin 3 → U) (y : Fin 3 → F) => y ∈ {z : Fin 3 → F |
            ∃ x y, z = ![C.code x, C.code y, C.code (x + y)]} ∧ (fun i => (y i : U)) = z)
              (.and (DefinableOver.comp h .snd)
                (.eq_tuple (.pi fun i => hval.comp ((DefinableOver.apply i).comp .snd)) .fst))))
        constructor
        · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
          exact ⟨x, y, funext fun i => by fin_cases i <;> rfl⟩
        · rintro ⟨x, y, rfl⟩
          exact ⟨_, ⟨x, y, rfl⟩, funext fun i => by fin_cases i <;> rfl⟩
      definable_mul := by
        have h := (hΛ _).1 (isDefinableSetOver_iff_definable.2 C.definable_mul)
        refine isDefinableSetOver_iff_definable.1 ((congrArg _ (funext fun z => propext ?_)).mp
          (.exists_sort (P := fun (z : Fin 3 → U) (y : Fin 3 → F) => y ∈ {z : Fin 3 → F |
            ∃ x y, z = ![C.code x, C.code y, C.code (x * y)]} ∧ (fun i => (y i : U)) = z)
              (.and (DefinableOver.comp h .snd)
                (.eq_tuple (.pi fun i => hval.comp ((DefinableOver.apply i).comp .snd)) .fst))))
        constructor
        · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
          exact ⟨x, y, funext fun i => by fin_cases i <;> rfl⟩
        · rintro ⟨x, y, rfl⟩
          exact ⟨_, ⟨x, y, rfl⟩, funext fun i => by fin_cases i <;> rfl⟩ }
  -- the maps that cover `M` as maps from a power of `U`
  let ψ : U → F := fun u => if h : u ∈ denseCore U then ⟨u, h⟩ else Classical.arbitrary F
  have hψ : L.DefinableOver (univ : Set U) ψ := by
    have hd : L.IsDefinableSetOver (univ : Set U) (denseCore U) := definable_denseCore
    have h : L.DefinableOver (univ : Set U) fun p : U × F =>
        p.1 = p.2 ∨ (p.1 ∉ denseCore U ∧ Classical.arbitrary F = p.2) :=
      .or (.eq .fst (hval.comp .snd)) (.and (.not (hd.comp .fst)) (.eq_sort (.const_sort _) .snd))
    refine .of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp h)
    by_cases hp : p.1 ∈ denseCore U
    · have h₁ : ψ p.1 = ⟨p.1, hp⟩ := dite_eq_left hp
      rw [h₁]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact Subtype.ext h
        · exact (h hp).elim
      · exact fun h => .inl (congrArg Subtype.val h)
    · have h₁ : ψ p.1 = Classical.arbitrary F := dite_eq_right hp
      rw [h₁]
      constructor
      · rintro (h | ⟨-, h⟩)
        · exact (hp (h ▸ p.2.2)).elim
        · exact h
      · exact fun h => .inr ⟨hp, h⟩
  have hψval (x : F) : ψ x = x := dite_eq_left x.2
  refine exists_field_of_defField hM I hlm C' (c := fun k u => c₂ k fun i => ψ (u i))
    (fun k => (definableOver_of_inducedReductOfSurjective hΛ hred hπ hπs (hc₂ k)).comp
      (.pi fun i => hψ.comp (.apply i))) fun v => ?_
  obtain ⟨k, x, hx, hkx⟩ := hcover₂ v
  refine ⟨k, fun i => x i, fun i => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hx i
    exact ⟨y, congrArg Subtype.val hy⟩
  · simpa only [hψval] using hkx

/-- **Zilber's trichotomy for strongly minimal structures interpreted in o-minimal structures**, a
theorem of B. Castle and A. Hasson. Let `U` be an o-minimal structure; the order of `U` is
definable, but it is not assumed to be dense. Let `M` be a strongly minimal structure that is a
reduct of a structure interpreted in `U`, and suppose that `M` is not locally modular. Then there
are an open interval `J` of `U` and a real closed field with universe `J` and with the order of `U`
such that:

* the addition and the multiplication of `J` are definable in `U`;
* the algebraically closed field `J[i]` is interpretable in `M`, and its universe is a strongly
  minimal set;
* the isomorphism between the field that is interpreted in `M` and `J[i]` is definable in `U`: this
  is the statement about the set of all pairs of a tuple of representatives in `U` for a tuple in
  `M` that represents `x + y i`, and of the pair `(x, y)`;
* there is a relation `Γ` between the elements of `J[i]` and the elements of `M` that is
  interpretable in `M`, and whose two projections have finite fibres and images with finite
  complements. -/
theorem exists_stronglyMinimal_field_of_isOMinimal [L.IsOMinimal U]
    (hlt : (univ : Set U).Definable L {z : Fin 2 → U | z 0 < z 1})
    (hM : L'.IsStronglyMinimal M) (I : InducedReduct L U L' M) (hlm : ¬ IsLocallyModular L' M) :
    ∃ (J : Set U) (_ : Field J), J.IsOpenIntervalOrRay ∧ IsStrictOrderedRing J ∧ IsRealClosed J ∧
      (univ : Set U).Definable L {z : Fin 3 → U | ∃ x y : J, z = ![↑x, ↑y, ↑(x + y)]} ∧
      (univ : Set U).Definable L {z : Fin 3 → U | ∃ x y : J, z = ![↑x, ↑y, ↑(x * y)]} ∧
      ∃ D : InterpRing L' M (QuadraticAlgebra J (-1) 0), D.IsStronglyMinimal ∧
        (univ : Set U).Definable L {z : (Fin D.n × Fin I.n) ⊕ Fin 2 → U |
          (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
          (fun i => I.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
          ∃ x y : J, z (.inr 0) = x ∧ z (.inr 1) = y ∧
            D.proj (fun i => I.proj fun j => z (.inl (i, j))) = ⟨x, y⟩} ∧
        ∃ Γ : Set (QuadraticAlgebra J (-1) 0 × M), D.IsDefinableRel Γ ∧
          IsFiniteCorrespondence Γ := by
  -- the language of all definable relations of `U` has a symbol for the order
  have hle : L.IsDefinableSetOver (univ : Set U) {z : Fin 2 → U | z 0 ≤ z 1} := by
    have h := (definableOver_iff_definable.2 hlt).comp (g := fun z : Fin 2 → U => ![z 1, z 0])
      (by fun_prop)
    exact (congrArg (L.DefinableOver univ) (funext fun z => propext not_lt)).mp h.not
  let _ : (definableRel L U).IsOrdered := ⟨⟨_, hle⟩⟩
  have _ : (definableRel L U).OrderedStructure U := ⟨fun x => Iff.rfl⟩
  have hdef {n : ℕ} (S : Set (Fin n → U)) :
      (∅ : Set U).Definable (definableRel L U) S ↔ (univ : Set U).Definable L S := by
    rw [← isDefinableSetOver_iff_definable, ← isDefinableSetOver_iff_definable]
    exact isDefinableSetOver_definableRel_iff
  have _ : (definableRel L U).IsOMinimal U := ⟨fun S hS =>
    IsOMinimal.isFiniteUnionOfPointsAndIntervals_of_definable₁ (L := L)
      ((definable_univ_iff hdef _).1 hS)⟩
  let I' : InducedReduct (definableRel L U) U L' M :=
    { n := I.n
      carrier := I.carrier
      proj := I.proj
      surjOn := I.surjOn
      definable := fun k S hS => (definable_univ_iff hdef _).2 (I.definable k S hS) }
  obtain ⟨J, f, h₁, h₂, h₃, h₄, h₅, D, hD, h₆, hΓ⟩ := exists_field_aux hM I' hlm
  exact ⟨J, f, h₁, h₂, h₃, (definable_univ_iff hdef _).1 h₄, (definable_univ_iff hdef _).1 h₅, D,
    hD, (definable_univ_iff hdef _).1 h₆, hΓ⟩

/-- Let `U` and `M` be as in the theorem. Then a strongly minimal group is interpretable in `M`. -/
theorem exists_stronglyMinimal_interpGroup_of_isOMinimal [L.IsOMinimal U]
    (hlt : (univ : Set U).Definable L {z : Fin 2 → U | z 0 < z 1})
    (hM : L'.IsStronglyMinimal M) (I : InducedReduct L U L' M) (hlm : ¬ IsLocallyModular L' M) :
    ∃ (Γ : Type w) (_ : Group Γ) (D : L'.InterpGroup M Γ), D.IsStronglyMinimal := by
  obtain ⟨J, f, -, -, -, -, -, D, hD, -⟩ :=
    exists_stronglyMinimal_field_of_isOMinimal hlt hM I hlm
  exact ⟨Multiplicative (QuadraticAlgebra J (-1) 0), inferInstance, D.addGroup,
    D.isStronglyMinimal_addGroup_iff.2 hD⟩

end P0010
