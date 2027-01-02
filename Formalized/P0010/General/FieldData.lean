module

public import Formalized.P0010.Identification
import Formalized.Common.FiniteCorrespondence
import Formalized.Common.Generic.Monad
import Formalized.Common.Generic.Nhds
import Formalized.Common.OMinimalRealClosed
import Formalized.P0010.Endomorphism
import Formalized.P0010.Slopes
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# The field in the big strongly minimal structure, and a correspondence between the two

In `Formalized.P0010.Identification` a field that is isomorphic to `K[i]` is found in the saturated
strongly minimal structure `M` (`P0010.BigPair.FieldData`). Its universe is the strongly minimal
group `V` of `P0010.BigPair.GermGroup`. So there is a definable relation between the elements of the
field and the elements of `M` such that the projections to the two sides have finite fibres of
bounded size and images with finite complements of bounded size
(`FirstOrder.Language.SortOver.IsStronglyMinimal.exists_correspondence`). We write these conditions
as first-order conditions on the tuples that represent the elements of the field
(`P0010.IsCorrespondence`), so that they can be transferred to an elementary substructure.

The construction of the field is the same as in `BigPair.exists_fieldData`.
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace

universe u v u' v' w

namespace P0010

/-- Let `Car` be a set of `n`-tuples from `X` with an equivalence relation `Eq`. We regard the
tuples in `Car` as representatives of the classes. A relation `Rel` between tuples and elements of
`X` is a *correspondence with the bound `l`* if it depends only on the classes, if every class is
related to at most `l` elements, if every element is related to at most `l` classes, and if all but
at most `l` classes and all but at most `l` elements are related to something. -/
structure IsCorrespondence {X : Type*} {n : ℕ} (l : ℕ) (Car : Set (Fin n → X))
    (Eq : (Fin n → X) → (Fin n → X) → Prop) (Rel : (Fin n → X) → X → Prop) : Prop where
  congr : ∀ z ∈ Car, ∀ z' ∈ Car, Eq z z' → ∀ m, Rel z m → Rel z' m
  fst : ∀ z ∈ Car, ∀ m : Fin (l + 1) → X, (∀ i, Rel z (m i)) → ∃ i j, i ≠ j ∧ m i = m j
  snd : ∀ m, ∀ z : Fin (l + 1) → Fin n → X, (∀ i, z i ∈ Car) → (∀ i, Rel (z i) m) →
    ∃ i j, i ≠ j ∧ Eq (z i) (z j)
  cofinite_fst : ∀ z : Fin (l + 1) → Fin n → X, (∀ i, z i ∈ Car) →
    (∀ i j, i ≠ j → ¬ Eq (z i) (z j)) → ∃ i m, Rel (z i) m
  cofinite_snd : ∀ m : Fin (l + 1) → X, (∀ i j, i ≠ j → m i ≠ m j) → ∃ i, ∃ z ∈ Car, Rel z (m i)

namespace BigPair

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ} {BP : BigPair L K κ L' M d}

namespace GermGroup

variable {G : BP.LabelField} {F : Frame G.toLabelGroup} (Γ : GermGroup F)

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- There is a correspondence between the strongly minimal group `V` and the strongly minimal
structure `M`. -/
theorem exists_isCorrespondence : ∃ (l : ℕ) (Rel : (Fin Γ.interp.n → M) → M → Prop),
    (L'.DefinableOver (Set.univ : Set M) fun z : (Fin Γ.interp.n → M) × M => Rel z.1 z.2) ∧
      IsCorrespondence l Γ.interp.carrier (fun c c' =>
        (c ∈ Γ.interp.carrier ∧ c' ∈ Γ.interp.carrier) ∧
          Γ.interp.proj c = Γ.interp.proj c') Rel := by
  let hD := Γ.interp.isOver_univ
  let π := Γ.interp.toSort hD
  let _ := π.plotSpace
  have hπ : π.IsStronglyMinimal := (Γ.interp.isStronglyMinimal_toSort_iff hD).2 Γ.stronglyMinimal
  have hproj : ∀ c ∈ Γ.interp.carrier, π.proj c = Γ.interp.proj c := fun c hc =>
    InterpGroup.toSort_proj hD hc
  obtain ⟨Z, l, hZ, h₁, h₂, h₃, h₄⟩ :=
    SortOver.IsStronglyMinimal.exists_correspondence BP.sm hπ
  have hZ' : L'.DefinableOver (Set.univ : Set M) fun p : Γ.V × M => p ∈ Z := hZ
  -- among more than `l` elements of a set with at most `l` elements two are equal
  have key : ∀ {T : Type w} {S : Set T}, S.encard ≤ l → ∀ x : Fin (l + 1) → T, (∀ i, x i ∈ S) →
      ∃ i j, i ≠ j ∧ x i = x j := by
    intro T S hS x hx
    by_contra h
    push Not at h
    exact Set.encard_gt_iff_exists_fin.2 ⟨x, h, hx⟩ hS
  refine ⟨l, fun z m => (π.proj z, m) ∈ Z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hZ'.comp (((π.definableOver_proj (subset_univ _)).comp .fst).prodMk .snd)
  · rintro z hz z' hz' ⟨-, h⟩ m hm
    rwa [hproj z' hz', ← h, ← hproj z hz]
  · exact fun z _ m hm => key (h₁ (π.proj z)) m hm
  · intro m z hz hzm
    obtain ⟨i, j, hij, h⟩ := key (h₂ m) (fun i => π.proj (z i)) hzm
    exact ⟨i, j, hij, ⟨hz i, hz j⟩, by rw [← hproj _ (hz i), ← hproj _ (hz j)]; exact h⟩
  · intro z hz hne
    by_contra h
    push Not at h
    obtain ⟨i, j, hij, h'⟩ := key h₃ (fun i => π.proj (z i)) fun i => by
      rintro ⟨m, hm⟩
      exact h i m hm
    exact hne i j hij ⟨⟨hz i, hz j⟩, by rw [← hproj _ (hz i), ← hproj _ (hz j)]; exact h'⟩
  · intro m hne
    by_contra h
    push Not at h
    obtain ⟨i, j, hij, h'⟩ := key h₄ m fun i => by
      rintro ⟨y, hy⟩
      obtain ⟨c, hc, rfl⟩ := Γ.interp.surjOn (mem_univ y)
      exact h i c hc (by rwa [hproj c hc])
    exact hne i j hij h'

end GermGroup

attribute [local fun_prop] definableOver_emb in
/-- If the elements of an infinitesimal neighbourhood of `0` in `K^d` have labels in `M` such that
the addition and the multiplication by certain matrices are algebraic in `M`, then the field `K[i]`
is interpretable in `M`, by an interpretation that is definable in `K`, and there is a definable
correspondence between this field and `M`. -/
theorem exists_fieldData_isCorrespondence (G : BP.LabelField) :
    ∃ (D : BP.FieldData) (l : ℕ) (Rel : (Fin D.n → M) → M → Prop),
      (L'.DefinableOver (Set.univ : Set M) fun z : (Fin D.n → M) × M => Rel z.1 z.2) ∧
        IsCorrespondence l D.Car D.Eq Rel := by
  obtain ⟨F⟩ := G.toLabelGroup.exists_frame
  obtain ⟨Γ⟩ := F.exists_germGroup
  obtain ⟨E, _, e, he, hsq, hmul⟩ := Γ.exists_field
  obtain ⟨Λ, hΛ⟩ := Γ.exists_matrix e he hmul
  have _ : IsRealClosed K := IsOMinimal.isRealClosed (L := L)
  let _ := BP.plotSpace
  have hdef := Γ.definableOver_scalar e hmul hΛ
  -- every scalar matrix belongs to an element of the field
  have hscalar : ∀ r : K, ∃ v, Λ v = algebraMap K (Matrix (Fin d) (Fin d) K) r := by
    let H : AddSubgroup K := Λ.range.toAddSubgroup.comap
      (algebraMap K (Matrix (Fin d) (Fin d) K)).toAddMonoidHom
    have hH : L.IsDefinableSetOver (Set.univ : Set K) (H : Set K) := by
      refine (congrArg (L.DefinableOver (Set.univ : Set K)) (funext fun r => propext ?_)).mp
        (BP.definableOver_exists_tuple (P := fun r c => c ∈ Γ.interp.carrier ∧
          Λ (e (Γ.interp.proj c)) = algebraMap K (Matrix (Fin d) (Fin d) K) r) hdef)
      constructor
      · rintro ⟨c, -, h⟩
        exact ⟨_, h⟩
      · rintro ⟨v, h⟩
        obtain ⟨c, hc, hcv⟩ := Γ.interp.surjOn (mem_univ (e.symm v))
        exact ⟨c, hc, by rw [hcv, Equiv.apply_symm_apply]; exact h⟩
    have h : H = ⊤ := addSubgroup_eq_top H hH (infinite_of_injective_forall_mem
      (f := fun n : ℕ => (n : K)) Nat.cast_injective fun n => ⟨n, by simp⟩)
    exact fun r => (h ▸ AddSubgroup.mem_top r : r ∈ H)
  obtain ⟨θ, hθ⟩ := exists_ringEquiv_quadraticAlgebra hsq BP.d_pos Λ hscalar
  let n := Γ.interp.n
  let Add : (Fin n → M) → (Fin n → M) → (Fin n → M) → Prop := fun c c' c'' =>
    (c ∈ Γ.interp.carrier ∧ c' ∈ Γ.interp.carrier ∧ c'' ∈ Γ.interp.carrier) ∧
      Γ.interp.proj c * Γ.interp.proj c' = Γ.interp.proj c''
  have hAdd : L'.DefinableOver (Set.univ : Set M)
      fun z : ((Fin n → M) × (Fin n → M)) × (Fin n → M) => Add z.1.1 z.1.2 z.2 :=
    Γ.interp.isOver_univ.definableOver_proj_mul
  -- the function `Ψ` maps the coordinates of a tuple `c` to the image of the element that is
  -- represented by `c`
  classical
  let Ψ : (Fin n → Fin d → K) → QuadraticAlgebra K (-1) 0 := fun z =>
    if h : ∃ c ∈ Γ.interp.carrier, (fun k => BP.emb (c k)) = z then
      θ (e (Γ.interp.proj h.choose)) else 0
  have hΨ : ∀ c ∈ Γ.interp.carrier, Ψ (fun k => BP.emb (c k)) = θ (e (Γ.interp.proj c)) := by
    intro c hc
    have h : ∃ c' ∈ Γ.interp.carrier, (fun k => BP.emb (c' k)) = fun k => BP.emb (c k) :=
      ⟨c, hc, rfl⟩
    have h₁ : h.choose = c := funext fun k => BP.injective (congrFun h.choose_spec.2 k)
    have h₂ : Ψ (fun k => BP.emb (c k)) = θ (e (Γ.interp.proj h.choose)) := dite_eq_left h
    rw [h₂, h₁]
  -- this function is definable, because `a + b i` is the image of the sum of the element with the
  -- scalar matrix `a` and the product of the preimage of `i` and the element with the scalar
  -- matrix `b`
  obtain ⟨cᵢ, hcᵢ, hi⟩ := Γ.interp.surjOn (mem_univ (e.symm (θ.symm QuadraticAlgebra.omega)))
  let S : K → (Fin n → M) → Prop := fun r c => c ∈ Γ.interp.carrier ∧
    Λ (e (Γ.interp.proj c)) = algebraMap K (Matrix (Fin d) (Fin d) K) r
  let P : (Fin n → Fin d → K) → K → K → Prop := fun z a b => ∃ c₁ c₂ c₃ c : Fin n → M,
    ((S a c₁ ∧ S b c₂) ∧ Γ.MulRel e cᵢ c₂ c₃ ∧ Add c₁ c₃ c) ∧ ∀ k j, BP.emb (c k) j = z k j
  have hP : ∀ z a b, P z a b ↔
      (∃ c ∈ Γ.interp.carrier, (fun k => BP.emb (c k)) = z) ∧ Ψ z = ⟨a, b⟩ := by
    have hab : ∀ a b, (⟨a, b⟩ : QuadraticAlgebra K (-1) 0) =
        algebraMap K _ a + QuadraticAlgebra.omega * algebraMap K _ b := fun a b => by
      rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def, mul_comm QuadraticAlgebra.omega]
    intro z a b
    constructor
    · rintro ⟨c₁, c₂, c₃, c, ⟨⟨⟨hc₁, h₁⟩, hc₂, h₂⟩, ⟨-, hm⟩, ⟨-, -, hc⟩, ha⟩, hz⟩
      obtain rfl : (fun k => BP.emb (c k)) = z := funext fun k => funext (hz k)
      refine ⟨⟨c, hc, rfl⟩, ?_⟩
      rw [hΨ c hc, ← ha, he, ← hm, hi, Equiv.apply_symm_apply, map_add, map_mul, hθ _ _ h₁,
        hθ _ _ h₂, RingEquiv.apply_symm_apply, hab]
    · rintro ⟨⟨c, hc, rfl⟩, h⟩
      obtain ⟨v₁, h₁⟩ := hscalar a
      obtain ⟨v₂, h₂⟩ := hscalar b
      obtain ⟨c₁, hc₁, hv₁⟩ := Γ.interp.surjOn (mem_univ (e.symm v₁))
      obtain ⟨c₂, hc₂, hv₂⟩ := Γ.interp.surjOn (mem_univ (e.symm v₂))
      obtain ⟨c₃, hc₃, hv₃⟩ := Γ.interp.surjOn
        (mem_univ (e.symm (θ.symm QuadraticAlgebra.omega * v₂)))
      refine ⟨c₁, c₂, c₃, c, ⟨⟨⟨hc₁, ?_⟩, hc₂, ?_⟩, ⟨⟨hcᵢ, hc₂, hc₃⟩, ?_⟩, ⟨hc₁, hc₃, hc⟩, ?_⟩,
        fun _ _ => rfl⟩
      · rw [hv₁, Equiv.apply_symm_apply, h₁]
      · rw [hv₂, Equiv.apply_symm_apply, h₂]
      · rw [hi, hv₂, hv₃, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · refine e.injective (θ.injective ?_)
        rw [← hΨ c hc, h, he, hv₁, hv₃, Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_add,
          map_mul, hθ _ _ h₁, hθ _ _ h₂, RingEquiv.apply_symm_apply, hab]
  have hPdef : L.DefinableOver (Set.univ : Set K)
      fun z : ((Fin n → Fin d → K) × K) × K => P z.1.1 z.1.2 z.2 := by
    have hAdd' := BP.definableOver_triple hAdd
    have hMul' : L.DefinableOver (Set.univ : Set K)
        fun z : (Fin n → M) × (Fin n → M) => Γ.MulRel e cᵢ z.1 z.2 :=
      (BP.definableOver_triple hmul).comp (g := fun z : (Fin n → M) × (Fin n → M) => (cᵢ, z))
        (.prodMk (.pi fun k =>
          definableOver_const ((subset_univ _).trans ((L.dcl K).le_closure _))) .id)
    have hS : L.DefinableOver (Set.univ : Set K) fun z : K × (Fin n → M) => S z.1 z.2 := hdef
    refine BP.definableOver_exists_tuple (BP.definableOver_exists_tuple
      (BP.definableOver_exists_tuple (BP.definableOver_exists_tuple ?_)))
    clear_value S Add
    generalize Γ.MulRel e cᵢ = R at hMul' ⊢
    fun_prop
  have h₀ : ∀ z, (¬ ∃ a b, P z a b) → Ψ z = 0 := fun z h => dite_eq_right fun h' =>
    h ⟨(Ψ z).re, (Ψ z).im, (hP _ _ _).2 ⟨h', rfl⟩⟩
  have hre : L.DefinableOver (Set.univ : Set K) fun z => (Ψ z).re := by
    refine .of_unique (P := fun z a => ∃ b, P z a b) hPdef.exists_elem ?_ ?_ ?_
    · rintro z a a' ⟨b, h⟩ ⟨b', h'⟩
      exact congrArg QuadraticAlgebra.re (((hP _ _ _).1 h).2.symm.trans ((hP _ _ _).1 h').2)
    · rintro z ⟨a, b, h⟩
      have h₁ := ((hP _ _ _).1 h).2
      exact ⟨b, by rwa [h₁]⟩
    · intro z h
      rw [h₀ z h]
      rfl
  have him : L.DefinableOver (Set.univ : Set K) fun z => (Ψ z).im := by
    refine .of_unique (P := fun z b => ∃ a, P z a b) ?_ ?_ ?_ ?_
    · exact DefinableOver.exists_elem (hPdef.comp
        (g := fun p : ((Fin n → Fin d → K) × K) × K => ((p.1.1, p.2), p.1.2)) (by fun_prop))
    · rintro z b b' ⟨a, h⟩ ⟨a', h'⟩
      exact congrArg QuadraticAlgebra.im (((hP _ _ _).1 h).2.symm.trans ((hP _ _ _).1 h').2)
    · rintro z ⟨b, a, h⟩
      have h₁ := ((hP _ _ _).1 h).2
      exact ⟨a, by rwa [h₁]⟩
    · intro z h
      rw [h₀ z fun ⟨a, b, h'⟩ => h ⟨b, a, h'⟩]
      rfl
  let D : BP.FieldData := {
    n := n
    Car := Γ.interp.carrier
    Eq := fun c c' => (c ∈ Γ.interp.carrier ∧ c' ∈ Γ.interp.carrier) ∧
      Γ.interp.proj c = Γ.interp.proj c'
    Add := Add
    Mul := Γ.MulRel e
    Ψ := Ψ
    definable_Car := isDefinableSetOver_iff_definable.2 Γ.interp.definable_carrier
    definable_Eq := Γ.interp.isOver_univ.definableOver_proj_eq
    definable_Add := hAdd
    definable_Mul := hmul
    definable_re := hre
    definable_im := him
    onto := fun x => by
      obtain ⟨c, hc, hcx⟩ := Γ.interp.surjOn (mem_univ (e.symm (θ.symm x)))
      exact ⟨c, hc, by rw [hΨ c hc, hcx, Equiv.apply_symm_apply, RingEquiv.apply_symm_apply]⟩
    eq_iff := fun c hc c' hc' => by
      rw [hΨ c hc, hΨ c' hc', θ.injective.eq_iff, e.injective.eq_iff]
      exact and_iff_right ⟨hc, hc'⟩
    add_iff := fun c hc c' hc' c'' hc'' => by
      rw [hΨ c hc, hΨ c' hc', hΨ c'' hc'', ← map_add, θ.injective.eq_iff, ← he,
        e.injective.eq_iff]
      exact and_iff_right ⟨hc, hc', hc''⟩
    mul_iff := fun c hc c' hc' c'' hc'' => by
      rw [hΨ c hc, hΨ c' hc', hΨ c'' hc'', ← map_mul, θ.injective.eq_iff]
      exact and_iff_right ⟨hc, hc', hc''⟩ }
  obtain ⟨l, Rel, hRel, hcorr⟩ := Γ.exists_isCorrespondence
  exact ⟨D, l, Rel, hRel, hcorr⟩

end BigPair

end P0010
