module

public import Formalized.Common.Generic.Velocity
public import Formalized.P0109.General.Linear.Conjugates
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The adjoint representation of a group of points

Let `S` be a group of points of `K ^ n` in a saturated o-minimal expansion of an ordered field `K`,
and suppose that `S` has dimension `n`, that is, some element of `S` is a generic point of `K ^ n`.
We define the adjoint representation of `S` without the topology of `S`. Fix a generic element `b`.
For `g ∈ S` the map

  `x ↦ g * x * b⁻¹ * g⁻¹ * b`

fixes `b`, and it is the composition of a left translation and a right translation. If `g` is
generic over `b`, then these translations are strictly differentiable at the points `b` and `g * b`.
Every element of `S` is a product of two generic elements. So all these maps are differentiable
at `b`, and their derivatives form a representation `adHom` of `S` by matrices.

The main result of this file is that an element `g` in the kernel of this representation has only
finitely many conjugates (`finite_conj_of_adHom_eq_one`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology Cardinal CoordSpace

universe u v w

namespace P0109.General

section Lift

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {S : Type w} [Group S] {n : ℕ}
  [PointGroup L K S n]

variable (L K) in
/-- A map between elements of the group as a map between points. -/
noncomputable def liftMap (F : S → S) (x : Fin n → K) : Fin n → K := pt L K (F (ofPt L S x))

@[simp] theorem liftMap_pt (F : S → S) (s : S) : liftMap L K F (pt L K s) = pt L K (F s) := by
  rw [liftMap, ofPt_pt]

theorem liftMap_comp (F G : S → S) :
    liftMap L K F ∘ liftMap L K G = liftMap L K fun s => F (G s) := by
  funext x
  rw [Function.comp_apply, liftMap, liftMap, ofPt_pt]
  rfl

theorem definableOver_liftMap {D : Set K} {F : S → S} (hF : L.DefinableOver D F) :
    L.DefinableOver D (liftMap L K F) := (hF.comp definableOver_ofPt).point

/-- The map whose derivative at `b` is the adjoint representation. -/
def conjAt (b g x : S) : S := g * x * b⁻¹ * g⁻¹ * b

@[simp] theorem conjAt_self (b g : S) : conjAt b g b = b := by simp [conjAt]

theorem conjAt_mul (b g h x : S) : conjAt b (g * h) x = conjAt b g (conjAt b h x) := by
  simp [conjAt, mul_assoc]

theorem conjAt_one (b x : S) : conjAt b 1 x = x := by simp [conjAt]

end Lift

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {S : Type w} [Group S] {n : ℕ} [PointGroup L K S n]
  {κ : Cardinal.{w}} (hK : IsBig L K κ) {D : Set K}

include hK in
/-- At a generic element the lift of a definable map has a differential. -/
theorem exists_hasDiff_liftMap (hD : #D < κ) {z : S} (hz : IsGen L D (pt L K z)) {F : S → S}
    (hF : L.DefinableOver D F) : ∃ T, HasDiff (K := K) (liftMap L K F) T (pt L K z) :=
  hz.exists_hasDiff hK hD (definableOver_liftMap hF)

omit [OrderTopology K] [DefinableField L K] in
theorem isGen_pair_comm {a b : S} (ha : IsGen L D (pt L K a))
    (hb : IsGen L (D ∪ crd (pt L K a)) (pt L K b)) :
    IsGen L D (pt L K b) ∧ IsGen L (D ∪ crd (pt L K b)) (pt L K a) :=
  isGen_prod_iff.1 (isGen_prod_comm.1 (isGen_prod_iff.2 ⟨ha, hb⟩))

include hK in
/-- For `g` generic over `b` the map `conjAt b g` is strictly differentiable at `b`. -/
theorem exists_hasSD_conjAt_of_isGen (hD : #D < κ) {b g : S} (hb : IsGen L D (pt L K b))
    (hg : IsGen L (D ∪ crd (pt L K b)) (pt L K g)) :
    ∃ A, HasSD (K := K) (liftMap L K (conjAt b g)) A (pt L K b) := by
  obtain ⟨-, hbg⟩ := isGen_pair_comm hb hg
  have hgD := definableOver_const_self (L := L) D g
  -- the left translation by `g`
  obtain ⟨A, -, hA⟩ := hbg.exists_hasSD hK (hK.mk_union_lt hD (hK.mk_crd_lt _))
    (definableOver_liftMap (F := fun x : S => g * x)
      (.mul_pointGroup (definableOver_const_of_const hgD) .id))
  -- the right translation by `h = b⁻¹ * g⁻¹ * b`
  let h : S := b⁻¹ * g⁻¹ * b
  have hgen : IsGen L (D ∪ crd (pt L K h)) (pt L K (g * b)) := by
    have h₁ : IsGen L D (pt L K (g * b), pt L K h) := by
      refine (isGen_prod_iff.2 ⟨hb, hg⟩).of_crd_subset rfl ?_
      rw [crd_prodMk, crd_prodMk]
      have hu : L.DefinableOver (D ∪ (crd (pt L K (g * b)) ∪ crd (pt L K h))) fun _ : K => g * b :=
        definableOver_const_of_crd_subset (subset_union_left.trans subset_union_right)
      have hh : L.DefinableOver (D ∪ (crd (pt L K (g * b)) ∪ crd (pt L K h))) fun _ : K => h :=
        definableOver_const_of_crd_subset (subset_union_right.trans subset_union_right)
      have hb' : g * b * h = b := by simp [h, mul_assoc]
      have h₂ := hu.mul_pointGroup hh
      simp only [hb'] at h₂
      have h₃ := hu.mul_pointGroup h₂.inv_pointGroup
      simp only [mul_inv_cancel_right] at h₃
      exact union_subset (crd_pt_subset_iff.2 h₂) (crd_pt_subset_iff.2 h₃)
    exact (isGen_prod_iff.1 (isGen_prod_comm.1 h₁)).2
  have hhD := definableOver_const_self (L := L) D h
  obtain ⟨B, -, hB⟩ := hgen.exists_hasSD hK (hK.mk_union_lt hD (hK.mk_crd_lt _))
    (definableOver_liftMap (F := fun x : S => x * h)
      (.mul_pointGroup .id (definableOver_const_of_const hhD)))
  have h₁ := HasSD.comp (f := liftMap L K fun x : S => g * x) (g := liftMap L K fun x : S => x * h)
    (a := pt L K b) (by rw [liftMap_pt]; exact hB.self_of_nhds.1) hA.self_of_nhds.1
  rw [liftMap_comp] at h₁
  have h₂ : (fun s : S => g * s * h) = conjAt b g := by
    funext s
    simp [conjAt, h, mul_assoc]
  rw [h₂] at h₁
  exact ⟨_, h₁⟩

variable (hS : ∃ s : S, IsGen L (∅ : Set K) (pt L K s))

include hK hS in
/-- For every `g` the map `conjAt b g` is strictly differentiable at the generic element `b`. -/
theorem exists_hasSD_conjAt {b : S} (hb : IsGen L (∅ : Set K) (pt L K b)) (g : S) :
    ∃ A, HasSD (K := K) (liftMap L K (conjAt b g)) A (pt L K b) := by
  have h₀ : #(∅ : Set K) < κ := hK.mk_lt_of_finite finite_empty
  obtain ⟨g₁, g₂, rfl, h₁, h₂⟩ := exists_mul_isGen hK hS
    (hK.mk_union_lt h₀ (hK.mk_crd_lt (pt L K b))) g
  obtain ⟨A₁, hA₁⟩ := exists_hasSD_conjAt_of_isGen hK h₀ hb h₁
  obtain ⟨A₂, hA₂⟩ := exists_hasSD_conjAt_of_isGen hK h₀ hb h₂
  refine ⟨A₁ * A₂, ?_⟩
  have h₃ := HasSD.comp (f := liftMap L K (conjAt b g₂)) (g := liftMap L K (conjAt b g₁))
    (a := pt L K b) (by rwa [liftMap_pt, conjAt_self]) hA₂
  rw [liftMap_comp] at h₃
  simpa only [← conjAt_mul] using h₃

section Representation

variable {b : S} (hb : IsGen L (∅ : Set K) (pt L K b))

/-- **The adjoint representation.** The matrix of `g` is the derivative at the generic element `b`
of the map `x ↦ g * x * b⁻¹ * g⁻¹ * b`. -/
noncomputable def adHom : S →* Matrix (Fin n) (Fin n) K where
  toFun g := (exists_hasSD_conjAt hK hS hb g).choose
  map_one' := by
    have h₀ : #(∅ : Set K) < κ := hK.mk_lt_of_finite finite_empty
    refine (exists_hasSD_conjAt hK hS hb 1).choose_spec.unique
      (HasSD.congr ?_ (HasSD.id (K := K) (pt L K b)))
    filter_upwards [eventually_mem_range_pt hK h₀ hb] with x hx
    obtain ⟨s, rfl⟩ := hx
    rw [liftMap_pt, conjAt_one]
  map_mul' g h := by
    refine (exists_hasSD_conjAt hK hS hb (g * h)).choose_spec.unique ?_
    have h₁ := HasSD.comp (f := liftMap L K (conjAt b h)) (g := liftMap L K (conjAt b g))
      (a := pt L K b) (by rw [liftMap_pt, conjAt_self]
                          exact (exists_hasSD_conjAt hK hS hb g).choose_spec)
      (exists_hasSD_conjAt hK hS hb h).choose_spec
    rw [liftMap_comp] at h₁
    simpa only [← conjAt_mul] using h₁

theorem hasSD_adHom (g : S) :
    HasSD (K := K) (liftMap L K (conjAt b g)) (adHom hK hS hb g) (pt L K b) :=
  (exists_hasSD_conjAt hK hS hb g).choose_spec

/-- The entries of the adjoint representation are definable over `b`. -/
theorem definableOver_adHom (i j : Fin n) :
    L.DefinableOver (crd (pt L K b) : Set K) fun g => adHom hK hS hb g i j := by
  have hbD : ∀ {X : Type w} [PlotSpace L K X],
      L.DefinableOver (crd (pt L K b) : Set K) fun _ : X => b :=
    fun {X} _ => definableOver_const_of_const (definableOver_const_of_crd_subset subset_rfl)
  refine .of_graph ((congrArg _ (funext fun p => propext ?_)).mp (.exists_tuple
    (α := Fin n × Fin n) (P := fun (p : S × K) M => HasSD (K := K) (liftMap L K (conjAt b p.1))
      (Matrix.of fun i j => M (i, j)) (pt L K b) ∧ M (i, j) = p.2) (.and ?_ (by fun_prop))))
  · constructor
    · rintro ⟨M, hM, h⟩
      rw [(hasSD_adHom hK hS hb p.1).unique hM, ← h]
      rfl
    · intro h
      exact ⟨fun q => adHom hK hS hb p.1 q.1 q.2, hasSD_adHom hK hS hb p.1, h⟩
  · refine DefinableOver.hasSD (L := L) (Z := (S × K) × (Fin n × Fin n → K)) (X := Fin n → K)
      (Y := Fin n → K) (F := fun z => liftMap L K (conjAt b z.1.1))
      (A := fun z => Matrix.of fun i j => z.2 (i, j)) (f := fun _ => pt L K b) ?_ ?_ ?_
    · have h₁ : L.DefinableOver (crd (pt L K b) : Set K)
          fun q : ((S × K) × (Fin n × Fin n → K)) × (Fin n → K) => b := hbD
      simp only [liftMap, conjAt]
      fun_prop
    · intro i j
      simp only [Matrix.of_apply]
      fun_prop
    · exact hbD.point

/-- Let `g` be in the kernel of the adjoint representation. Then the map
`x ↦ e * x * (g * x * b⁻¹ * g⁻¹ * b)⁻¹ * e'` has the same differential at `b` as the constant map
`x ↦ e * x * x⁻¹ * e'`, for generic elements `e` and `e'`. -/
theorem hasDiff_zero_of_adHom_eq_one {g : S} (hg : adHom hK hS hb g = 1) {e e' : S}
    (he : IsGen L (crd (pt L K b) : Set K) (pt L K e))
    (he' : IsGen L (crd (pt L K b) ∪ crd (pt L K e) : Set K) (pt L K e')) :
    HasDiff (K := K) (liftMap L K fun x => e * x * ((conjAt b g x)⁻¹ * e')) 0 (pt L K b) := by
  have h₀ : #(∅ : Set K) < κ := hK.mk_lt_of_finite finite_empty
  have hbe : IsGen L (∅ ∪ crd (pt L K e) : Set K) (pt L K b) :=
    (isGen_pair_comm hb (by rwa [empty_union])).2
  have hbe' : IsGen L (∅ ∪ crd (pt L K e') : Set K) (pt L K b) :=
    (isGen_pair_comm hb (he'.mono (by
      rw [empty_union]
      exact subset_union_left.trans ((L.dcl K).le_closure _)))).2
  obtain ⟨T₁, hT₁⟩ := exists_hasDiff_liftMap hK (hK.mk_union_lt h₀ (hK.mk_crd_lt _)) hbe
    (F := fun x => e * x)
    (.mul_pointGroup (definableOver_const_of_const (definableOver_const_self _ e)) .id)
  obtain ⟨T₂, hT₂⟩ := exists_hasDiff_liftMap hK (hK.mk_union_lt h₀ (hK.mk_crd_lt _)) hbe'
    (F := fun x => x⁻¹ * e')
    (.mul_pointGroup (.inv_pointGroup .id)
      (definableOver_const_of_const (definableOver_const_self _ e')))
  -- the multiplication has a differential at the generic pair `(e * b, b⁻¹ * e')`
  let m : (Fin n → K) × (Fin n → K) → Fin n → K := fun p => pt L K (ofPt L S p.1 * ofPt L S p.2)
  have hbD : L.DefinableOver (crd (pt L K b) : Set K) fun _ : K => b :=
    definableOver_const_of_crd_subset subset_rfl
  have hgen : IsGen L (crd (pt L K b) : Set K) (pt L K (e * b), pt L K (b⁻¹ * e')) := by
    refine isGen_prod_iff.2 ⟨isGen_mul_right he hbD, isGen_mul_left (he'.mono ?_)
      (hbD.inv_pointGroup.mono subset_union_left)⟩
    refine union_subset (subset_union_left.trans ((L.dcl K).le_closure _))
      (crd_pt_subset_iff.2 (.mul_pointGroup (definableOver_const_self _ e)
        (hbD.mono subset_union_left)))
  obtain ⟨T₃, hT₃⟩ := hgen.exists_hasDiff hK (hK.mk_crd_lt _) (f := m) (by fun_prop)
  -- the constant map
  have hzero : T₃ ∘ₗ T₁.prod T₂ = 0 := by
    have h₁ : HasDiff (K := K) (m ∘ fun x => (liftMap L K (fun x => e * x) x,
        liftMap L K (fun x => x⁻¹ * e') x)) (T₃ ∘ₗ T₁.prod T₂) (pt L K b) :=
      HasDiff.comp (by rw [liftMap_pt, liftMap_pt]; exact hT₃) (hT₁.prodMk hT₂)
    refine h₁.unique ((HasDiff.const (pt L K b) (pt L K (e * e'))).congr (.of_forall fun x => ?_))
    simp [m, liftMap, mul_assoc]
  -- the differential of `conjAt b g` is the identity
  have hc : HasDiff (K := K) (liftMap L K (conjAt b g)) LinearMap.id (pt L K b) := by
    have h₁ := (hasSD_adHom hK hS hb g).hasDiff
    rwa [hg, matrixMap_one] at h₁
  have h₂ : HasDiff (K := K) (liftMap L K (fun x => x⁻¹ * e') ∘ liftMap L K (conjAt b g)) T₂
      (pt L K b) := HasDiff.comp (T := LinearMap.id) (by rwa [liftMap_pt, conjAt_self]) hc
  have h₃ : HasDiff (K := K) (m ∘ fun x => (liftMap L K (fun x => e * x) x,
      (liftMap L K (fun x => x⁻¹ * e') ∘ liftMap L K (conjAt b g)) x)) (T₃ ∘ₗ T₁.prod T₂)
      (pt L K b) := by
    refine HasDiff.comp ?_ (hT₁.prodMk h₂)
    rw [Function.comp_apply, liftMap_pt, liftMap_pt, liftMap_pt, conjAt_self]
    exact hT₃
  rw [hzero] at h₃
  refine h₃.congr (.of_forall fun x => ?_)
  simp [m, liftMap]

/-- Let `g` be in the kernel of the adjoint representation. For generic `e`, `e'` and `z` the
element `z * g * z⁻¹` is definable over `b`, `g`, `e` and `e'`. -/
theorem definableOver_conj_of_adHom_eq_one {g : S} (hg : adHom hK hS hb g = 1) {D : Set K}
    (hD : #D < κ) (hbD : L.DefinableOver D fun _ : K => b)
    (hgD : L.DefinableOver D fun _ : K => g) {e e' z : S} (he : IsGen L D (pt L K e))
    (he' : IsGen L (D ∪ crd (pt L K e)) (pt L K e'))
    (hz : IsGen L (D ∪ crd (pt L K e) ∪ crd (pt L K e')) (pt L K z)) :
    L.DefinableOver (D ∪ crd (pt L K e) ∪ crd (pt L K e')) fun _ : K => z * g * z⁻¹ := by
  have h₀ : #(∅ : Set K) < κ := hK.mk_lt_of_finite finite_empty
  have hDe := hK.mk_union_lt hD (hK.mk_crd_lt (pt L K e))
  have hDee := hK.mk_union_lt hDe (hK.mk_crd_lt (pt L K e'))
  have hbD' : crd (pt L K b) ⊆ L.dcl K D := crd_pt_subset_iff.2 hbD
  have hsub : D ⊆ D ∪ crd (pt L K e) ∪ crd (pt L K e') :=
    subset_union_left.trans subset_union_left
  have heD : L.DefinableOver (D ∪ crd (pt L K e) ∪ crd (pt L K e')) fun _ : K => e :=
    definableOver_const_of_crd_subset (subset_union_right.trans subset_union_left)
  have heD' : L.DefinableOver (D ∪ crd (pt L K e) ∪ crd (pt L K e')) fun _ : K => e' :=
    definableOver_const_of_crd_subset subset_union_right
  have hgD' := hgD.mono hsub
  -- the map `W` whose value at `z` we have to compute
  let W : S → S := fun x => e * x * g * x⁻¹ * g⁻¹ * e'
  have hW : L.DefinableOver (D ∪ crd (pt L K e) ∪ crd (pt L K e')) W := by
    have h₁ : L.DefinableOver (D ∪ crd (pt L K e) ∪ crd (pt L K e')) fun _ : S => e :=
      definableOver_const_of_const heD
    have h₂ : L.DefinableOver (D ∪ crd (pt L K e) ∪ crd (pt L K e')) fun _ : S => e' :=
      definableOver_const_of_const heD'
    have h₃ : L.DefinableOver (D ∪ crd (pt L K e) ∪ crd (pt L K e')) fun _ : S => g :=
      definableOver_const_of_const hgD'
    exact ((((h₁.mul_pointGroup .id).mul_pointGroup h₃).mul_pointGroup
      (.inv_pointGroup .id)).mul_pointGroup h₃.inv_pointGroup).mul_pointGroup h₂
  obtain ⟨T, hT⟩ := exists_hasDiff_liftMap hK hDee hz hW
  -- the map `x ↦ z * x * b⁻¹` maps `b` to `z`, and its differential at `b` is invertible
  have hzb : IsGen L (crd (pt L K b) : Set K) (pt L K z) :=
    hz.mono (hbD'.trans ((L.dcl K).monotone hsub))
  have hbz : IsGen L (∅ ∪ crd (pt L K z) : Set K) (pt L K b) :=
    (isGen_pair_comm hb (by rwa [empty_union])).2
  obtain ⟨P₁, hP₁⟩ := exists_hasDiff_liftMap hK (hK.mk_union_lt h₀ (hK.mk_crd_lt _)) hbz
    (F := fun x => z * x)
    (.mul_pointGroup (definableOver_const_of_const (definableOver_const_self _ z)) .id)
  have hP₁' : Function.Injective P₁ := by
    refine hbz.injective_of_hasDiff hK (hK.mk_union_lt h₀ (hK.mk_crd_lt _)) (definableOver_liftMap
      (.mul_pointGroup (definableOver_const_of_const (definableOver_const_self _ z)) .id)) ?_ hP₁
    rw [liftMap_pt]
    have h₁ := (definableOver_const_self (L := L) (∅ : Set K) z).mono
      (subset_union_left (t := crd (pt L K (z * b))))
    have h₂ := h₁.inv_pointGroup.mul_pointGroup (definableOver_const_self (L := L) _ (z * b))
    simp only [inv_mul_cancel_left] at h₂
    exact crd_pt_subset_iff.2 h₂
  have hbb : L.DefinableOver (crd (pt L K b) : Set K) fun _ : K => b :=
    definableOver_const_of_crd_subset subset_rfl
  have hzb' : IsGen L (crd (pt L K b) : Set K) (pt L K (z * b)) := isGen_mul_right hzb hbb
  obtain ⟨P₂, hP₂⟩ := exists_hasDiff_liftMap hK (hK.mk_crd_lt _) hzb' (F := fun x => x * b⁻¹)
    (.mul_pointGroup .id (definableOver_const_of_const hbb.inv_pointGroup))
  have hP₂' : Function.Injective P₂ := by
    refine hzb'.injective_of_hasDiff hK (hK.mk_crd_lt _) (definableOver_liftMap
      (.mul_pointGroup .id (definableOver_const_of_const hbb.inv_pointGroup))) ?_ hP₂
    rw [liftMap_pt]
    have h₂ := (definableOver_const_self (L := L) (crd (pt L K b) : Set K)
      (z * b * b⁻¹)).mul_pointGroup (hbb.mono subset_union_left)
    simp only [inv_mul_cancel_right] at h₂
    exact crd_pt_subset_iff.2 h₂
  -- the differential of the composition is zero
  have h₁ : HasDiff (K := K) (liftMap L K W ∘ liftMap L K (fun x => x * b⁻¹) ∘
      liftMap L K fun x => z * x) (T ∘ₗ P₂ ∘ₗ P₁) (pt L K b) := by
    refine HasDiff.comp ?_ (HasDiff.comp (by rwa [liftMap_pt]) hP₁)
    rw [Function.comp_apply, liftMap_pt, liftMap_pt, mul_inv_cancel_right]
    exact hT
  have hez : IsGen L (D ∪ crd (pt L K z)) (pt L K e) := by
    refine (isGen_pair_comm he (hz.mono ?_)).2
    exact subset_union_left.trans ((L.dcl K).le_closure _)
  have hez' : IsGen L (D ∪ crd (pt L K e) ∪ crd (pt L K z)) (pt L K e') :=
    (isGen_pair_comm he' hz).2
  have h₂ : HasDiff (K := K) (liftMap L K fun x => e * z * x * ((conjAt b g x)⁻¹ *
      (g * z⁻¹ * g⁻¹ * e'))) 0 (pt L K b) := by
    have hzD : L.DefinableOver (D ∪ crd (pt L K e) ∪ crd (pt L K z)) fun _ : K => z :=
      definableOver_const_self _ z
    have hgD₂ : L.DefinableOver (D ∪ crd (pt L K e) ∪ crd (pt L K z)) fun _ : K => g :=
      hgD.mono (subset_union_left.trans subset_union_left)
    have hbD₂ : L.DefinableOver (D ∪ crd (pt L K e) ∪ crd (pt L K z)) fun _ : K => b :=
      hbD.mono (subset_union_left.trans subset_union_left)
    have heD₂ : L.DefinableOver (D ∪ crd (pt L K e) ∪ crd (pt L K z)) fun _ : K => e :=
      definableOver_const_of_crd_subset (subset_union_right.trans subset_union_left)
    refine hasDiff_zero_of_adHom_eq_one hK hS hb hg ?_ ?_
    · refine (isGen_mul_right hez (definableOver_const_self _ z)).mono ?_
      exact hbD'.trans ((L.dcl K).monotone subset_union_left)
    · refine (isGen_mul_left hez' ((hgD₂.mul_pointGroup hzD.inv_pointGroup).mul_pointGroup
        hgD₂.inv_pointGroup)).mono (union_subset (crd_pt_subset_iff.2 hbD₂)
          (crd_pt_subset_iff.2 (heD₂.mul_pointGroup hzD)))
  have h₃ : T ∘ₗ P₂ ∘ₗ P₁ = 0 := by
    refine h₁.unique (h₂.congr (.of_forall fun x => ?_))
    simp only [Function.comp_apply, liftMap, ofPt_pt, W, conjAt]
    congr 1
    group
  have h₄ : T = 0 := by
    have hsurj : Function.Surjective (P₂ ∘ₗ P₁) :=
      LinearMap.surjective_of_injective (hP₂'.comp hP₁')
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := hsurj v
    exact LinearMap.congr_fun h₃ w
  rw [h₄] at hT
  have h₅ := hz.crd_subset_of_hasDiff_zero hK hDee (definableOver_liftMap hW) hT
  rw [liftMap_pt] at h₅
  have h₆ := (((heD.inv_pointGroup).mul_pointGroup (crd_pt_subset_iff.1 h₅)).mul_pointGroup
    heD'.inv_pointGroup).mul_pointGroup hgD'
  have h₇ : e⁻¹ * W z * e'⁻¹ * g = z * g * z⁻¹ := by
    simp only [W]
    group
  simpa only [h₇] using h₆

/-- **The kernel of the adjoint representation.** An element in the kernel has only finitely many
conjugates. -/
theorem finite_conj_of_adHom_eq_one {g : S} (hg : adHom hK hS hb g = 1) :
    {x | ∃ z : S, z * g * z⁻¹ = x}.Finite := by
  let D : Set K := crd (pt L K b) ∪ crd (pt L K g)
  have hD : #D < κ := hK.mk_union_lt (hK.mk_crd_lt _) (hK.mk_crd_lt _)
  have hbD : L.DefinableOver D fun _ : K => b := definableOver_const_of_crd_subset subset_union_left
  have hgD : L.DefinableOver D fun _ : K => g :=
    definableOver_const_of_crd_subset subset_union_right
  obtain ⟨e, he⟩ := exists_isGen_pt hK hS hD
  have hDe := hK.mk_union_lt hD (hK.mk_crd_lt (pt L K e))
  obtain ⟨e', he'⟩ := exists_isGen_pt hK hS hDe
  have hDee := hK.mk_union_lt hDe (hK.mk_crd_lt (pt L K e'))
  have hsub : D ⊆ D ∪ crd (pt L K e) ∪ crd (pt L K e') :=
    subset_union_left.trans subset_union_left
  obtain ⟨z₀, hz₀⟩ := exists_isGen_pt hK hS hDee
  have h := finite_conj hK hDee (H := ⊤) (r := n) (by simpa using .const_prop True)
    (fun s _ => (dim_le_card (pt L K s)).trans_eq (Fintype.card_fin n))
    ⟨z₀, Subgroup.mem_top _, ((isGen_iff_dim.1 hz₀).trans (Fintype.card_fin n)).ge⟩
    (hgD.mono hsub) fun z _ hz => definableOver_conj_of_adHom_eq_one hK hS hb hg hD hbD hgD he he'
      (isGen_iff_dim.2 (le_antisymm (dim_le_card _) ((Fintype.card_fin n).trans_le hz)))
  simpa using h

end Representation

end P0109.General
