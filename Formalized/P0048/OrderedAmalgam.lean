module

public import Formalized.P0048.Ultrapower
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis
import PaperLib.FieldTheory.IsRealClosed.RealClosure
import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
import PaperLib.FieldTheory.RealClosure.SemialgebraicProjection
import TauCeti.Algebra.Order.Ring.Ordering.RealClosure
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.Separable.Regular
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# P0048: free amalgams of regular extensions of ordered fields

Let `F` be a regular extension of a field `E`, and let `L` be any extension of `E`. Then `F ⊗ L` is
a domain, and its field of fractions is a regular extension of `L`. If `F` and `L` carry orders that
induce the same order on `E`, then there is an order on the field of fractions that extends both.
This is due to L. van den Dries. We prove it for several orders at the same time
(`P0048.exists_amalgam`).

An order of a field is given here by an embedding of the field into a real closed field: the
positive elements are those that become squares. The embedding of `F ⊗ L` into a real closed field
is constructed with an ultrapower of a real closure of `E` (`P0048.exists_injective_tensor`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter TensorProduct

universe u

namespace P0048

/-- A ring homomorphism induces a homomorphism between the rings of germs. -/
def germMap {ι : Type*} (l : Filter ι) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    l.Germ A →+* l.Germ B where
  toFun := Germ.map f
  map_one' := congrArg _ (funext fun _ => map_one f)
  map_zero' := congrArg _ (funext fun _ => map_zero f)
  map_mul' a b := by
    induction a, b using Germ.inductionOn₂ with
    | _ a b => exact congrArg _ (funext fun _ => map_mul f _ _)
  map_add' a b := by
    induction a, b using Germ.inductionOn₂ with
    | _ a b => exact congrArg _ (funext fun _ => map_add f _ _)

theorem germMap_coe {ι : Type*} (l : Filter ι) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (x : ι → A) : germMap l f (x : l.Germ A) = ((fun t => f (x t) : ι → B) : l.Germ B) := rfl

/-- The constant germs. -/
def germConst {ι : Type*} (l : Filter ι) (A : Type*) [CommRing A] : A →+* l.Germ A :=
  (Germ.coeRingHom l).comp (Pi.constRingHom ι A)

theorem germConst_apply {ι : Type*} (l : Filter ι) {A : Type*} [CommRing A] (x : A) :
    germConst l A x = ((fun _ => x : ι → A) : l.Germ A) := rfl

/-- **Amalgamation of orders.** Let `F` be an extension of `E` in which `E` is algebraically closed,
and let `L` be another extension of `E`. Let `F` and `L` be embedded into real closed fields `W` and
`V` that induce the same order on `E`. Then `V` has a real closed extension into which `F ⊗ L`
embeds over `L`. -/
theorem exists_injective_tensor {E F L W V : Type u} [Field E] [Field F] [Field L] [Field W]
    [Field V] [Algebra E F] [Algebra E L] [IsRealClosed W] [IsRealClosed V]
    (hF : IsIntegrallyClosedIn E F) (ω : F →+* W) (ε : L →+* V)
    (h : ∀ y : E, IsSquare (ω (algebraMap E F y)) → IsSquare (ε (algebraMap E L y))) :
    ∃ (V' : Type u) (_ : Field V') (_ : IsRealClosed V') (φ : F ⊗[E] L →+* V') (c : V →+* V'),
      Function.Injective φ ∧ ∀ x : L, φ (1 ⊗ₜ x) = c (ε x) := by
  classical
  let : Algebra E W := (ω.comp (algebraMap E F)).toAlgebra
  -- The order on `E`.
  let P : TauCeti.OrderingSpace E := TauCeti.OrderingSpace.comap (algebraMap E W) default
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  have hsq : ∀ x : E, 0 ≤ x → IsSquare (algebraMap E W x) := fun x hx =>
    (TauCeti.OrderingSpace.mem_cone_iff_isSquare _).1
      (TauCeti.OrderingSpace.mem_comap_cone.1 (P.linearOrder_nonneg_iff.1 hx))
  -- The real closure of `E` in `W`, and its embedding into `V`.
  let R := algebraicClosure E W
  have hR : IsRealClosure E R := algebraicClosure.isRealClosure hsq
  have hRc : IsRealClosed R := IsRealClosure.toIsRealClosed E
  let v : R →+* V := IsRealClosure.liftRingHom (K := E) (ε.comp (algebraMap E L))
    fun x hx => h x (hsq x hx)
  have hv : ∀ x : E, v (algebraMap E R x) = ε (algebraMap E L x) := fun x =>
    IsRealClosure.liftRingHom_algebraMap (K := E) (ε.comp (algebraMap E L)) _ x
  -- The field `W` embeds into an ultrapower of this real closure.
  let := Ring.compatibleRingOfRing R
  let := Ring.compatibleRingOfRing W
  let j : R ↪ₑ[Language.ring] W := IsRealClosed.toRingElementaryEmbedding R.val.toRingHom
  have hj : ∀ x : R, j x = (x : W) := fun x => rfl
  obtain ⟨ι, D, x, w, hw, hwc, -⟩ := exists_ultrapower j
  let c : V →+* (D : Filter ι).Germ V := germConst _ V
  let : Algebra E ((D : Filter ι).Germ V) := (c.comp (ε.comp (algebraMap E L))).toAlgebra
  let f : F →ₐ[E] (D : Filter ι).Germ V :=
    { ((germMap _ v).comp w).comp ω with
      commutes' := fun y => by
        change germMap _ v (w (ω (algebraMap E F y))) = c (ε (algebraMap E L y))
        rw [← hv, show ω (algebraMap E F y) = j (algebraMap E R y) from rfl, hwc]
        rfl }
  let g : L →ₐ[E] (D : Filter ι).Germ V := { c.comp ε with commutes' := fun _ => rfl }
  refine ⟨(D : Filter ι).Germ V, inferInstance, inferInstance,
    (Algebra.TensorProduct.productMap f g).toRingHom, c, ?_, fun y => ?_⟩
  swap
  · change Algebra.TensorProduct.productMap f g (1 ⊗ₜ y) = _
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
    rfl
  -- Linearly independent elements of `F` stay independent over the real closure.
  have hE : CharZero E :=
    ((algebraMap E W).charZero_iff (algebraMap E W).injective).2 inferInstance
  have hdom : IsDomain (F ⊗[E] R) := TauCeti.isDomain_tensorProduct_of_isIntegrallyClosedIn hF R
  have hfield : IsField (F ⊗[E] R) := by
    exact isField_of_isIntegral_of_isField' (R := F) (S := F ⊗[E] R) (Field.toIsField F)
  let ω' : F →ₐ[E] W := { ω with commutes' := fun _ => rfl }
  have hψ : ∀ z : F ⊗[E] R, Algebra.TensorProduct.productMap ω' R.val z = 0 → z = 0 := by
    intro z hz
    by_contra hz0
    obtain ⟨y, hy⟩ := hfield.mul_inv_cancel hz0
    have := congrArg (Algebra.TensorProduct.productMap ω' R.val) hy
    rw [map_mul, hz, zero_mul, map_one] at this
    exact zero_ne_one this
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  let b := Module.Basis.ofVectorSpace E F
  obtain ⟨l, rfl⟩ := TensorProduct.eq_repr_basis_left b z
  by_contra hne
  obtain ⟨i₀, hi₀⟩ : ∃ i, l i ≠ 0 := by
    by_contra! h0
    exact hne (by rw [show l = 0 from Finsupp.ext h0, Finsupp.sum_zero_index])
  let : Algebra R V := v.toAlgebra
  obtain ⟨π, hπ⟩ : ∃ π : V →ₗ[R] R, π (ε (l i₀)) ≠ 0 := by
    by_contra! h0
    exact hi₀ (ε.injective (((Module.forall_dual_apply_eq_zero_iff R _).1 h0).trans
      (map_zero ε).symm))
  -- A relation with coefficients in `L` gives one with coefficients in the real closure.
  let e (i) : R := π (ε (l i))
  have hev : ∀ᶠ t in (D : Filter ι), ∑ i ∈ l.support, x t (ω (b i)) * e i = 0 := by
    have hz' : ((fun t => ∑ i ∈ l.support, v (x t (ω (b i))) * ε (l i) : ι → V) :
        (D : Filter ι).Germ V) = ((fun _ => 0 : ι → V) : (D : Filter ι).Germ V) := by
      refine Eq.trans ?_ hz
      change _ = Algebra.TensorProduct.productMap f g _
      rw [Finsupp.sum, map_sum]
      have : (fun t => ∑ i ∈ l.support, v (x t (ω (b i))) * ε (l i) : ι → V) =
          ∑ i ∈ l.support, fun t => v (x t (ω (b i))) * ε (l i) :=
        funext fun t => by rw [Finset.sum_apply]
      rw [this]
      refine (map_sum (Germ.coeRingHom (R := V) (D : Filter ι)) _ _).trans
        (Finset.sum_congr rfl fun i _ => ?_)
      rw [Algebra.TensorProduct.productMap_apply_tmul]
      change _ = germMap _ v (w (ω (b i))) * _
      rw [hw]
      rfl
    filter_upwards [Germ.coe_eq.1 hz'] with t ht
    have := congrArg π ht
    rw [map_zero, map_sum] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show v (x t (ω (b i))) * ε (l i) = x t (ω (b i)) • ε (l i) from rfl, map_smul]
      rfl
  have hW : ∑ i ∈ l.support, ω (b i) * (e i : W) = 0 := by
    refine w.injective ?_
    rw [map_zero, map_sum]
    have hterm : ∀ i, w (ω (b i) * (e i : W)) =
        ((fun t => x t (ω (b i)) * e i : ι → R) : (D : Filter ι).Germ R) := fun i => by
      rw [map_mul, hw, ← hj, hwc]
      rfl
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    refine (map_sum (Germ.coeRingHom (R := R) (D : Filter ι)) _ _).symm.trans
      (Germ.coe_eq.2 ?_)
    filter_upwards [hev] with t ht
    rw [Finset.sum_apply]
    exact ht
  let m : Module.Basis.ofVectorSpaceIndex E F →₀ R := Finsupp.onFinset l.support e fun i hi => by
    rw [Finsupp.mem_support_iff]
    exact fun h0 => hi (by simp only [e, h0, map_zero])
  have hm : (m.sum fun i n => b i ⊗ₜ[E] n) = 0 := by
    refine hψ _ ?_
    rw [Finsupp.onFinset_sum _ fun i => tmul_zero _ _, map_sum, ← hW]
    exact Finset.sum_congr rfl fun i _ => Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
  exact hπ (DFunLike.congr_fun (TensorProduct.sum_tmul_basis_left_eq_zero b m hm) i₀)

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower in
/-- **The free amalgam of a regular extension.** Let `E` be a perfect field that is algebraically
closed in `F`, and let `L` be another extension of `E`. Then `F` and `L` embed over `E` into a field
`M` such that `L` is algebraically closed in `M`. If `F` and `L` are embedded into real closed
fields `W i` and `V i` that induce the same order on `E`, then the order of `V i` on `L` extends to
`M`. -/
theorem exists_amalgam {E F L : Type u} [Field E] [Field F] [Field L] [Algebra E F] [Algebra E L]
    [PerfectField E] (hF : IsIntegrallyClosedIn E F) {I : Type*} {W V : I → Type u}
    [∀ i, Field (W i)] [∀ i, Field (V i)] [∀ i, IsRealClosed (W i)] [∀ i, IsRealClosed (V i)]
    (ω : ∀ i, F →+* W i) (ε : ∀ i, L →+* V i)
    (h : ∀ i (y : E), IsSquare (ω i (algebraMap E F y)) → IsSquare (ε i (algebraMap E L y))) :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra L M) (f : F →+* M),
      (∀ y : E, f (algebraMap E F y) = algebraMap L M (algebraMap E L y)) ∧
      IsIntegrallyClosedIn L M ∧
      ∀ i, ∃ (V' : Type u) (_ : Field V') (_ : IsRealClosed V') (ε' : M →+* V'),
        ∀ x : L, IsSquare (ε i x) → IsSquare (ε' (algebraMap L M x)) := by
  have hdom : IsDomain (F ⊗[E] L) :=
    TauCeti.isDomain_tensorProduct_of_isGeometricallyReduced hF L
  refine ⟨FractionRing (F ⊗[E] L), inferInstance, inferInstance,
    (algebraMap (F ⊗[E] L) (FractionRing (F ⊗[E] L))).comp
      Algebra.TensorProduct.includeLeftRingHom, fun y => ?_,
    TauCeti.isIntegrallyClosedIn_right_of_isFractionRing_tensorProduct (k := E) (F := F) hF,
    fun i => ?_⟩
  · rw [IsScalarTower.algebraMap_apply L (F ⊗[E] L) (FractionRing (F ⊗[E] L))]
    refine congrArg (algebraMap (F ⊗[E] L) (FractionRing (F ⊗[E] L))) ?_
    change (algebraMap E F y) ⊗ₜ[E] (1 : L) = (1 : F) ⊗ₜ[E] (algebraMap E L y)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  · obtain ⟨V', _, _, φ, c, hφ, hc⟩ := exists_injective_tensor hF (ω i) (ε i) (h i)
    refine ⟨V', inferInstance, inferInstance, IsFractionRing.lift hφ, fun x hx => ?_⟩
    rw [IsScalarTower.algebraMap_apply L (F ⊗[E] L) (FractionRing (F ⊗[E] L)),
      IsFractionRing.lift_algebraMap]
    exact (hc x).symm ▸ hx.map c

/-- If `L` is algebraically closed in `M` and `M` is algebraically closed in `M'`, then `L` is
algebraically closed in `M'`. -/
theorem isIntegrallyClosedIn_trans (L M M' : Type*) [Field L] [Field M] [Field M'] [Algebra L M]
    [Algebra M M'] [Algebra L M'] [IsScalarTower L M M'] (h : IsIntegrallyClosedIn L M)
    (h' : IsIntegrallyClosedIn M M') : IsIntegrallyClosedIn L M' := by
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap L M').injective, fun {x} hx => ?_⟩
  obtain ⟨y, rfl⟩ := (isIntegrallyClosedIn_iff.1 h').2 hx.tower_top
  obtain ⟨z, rfl⟩ := (isIntegrallyClosedIn_iff.1 h).2
    (isIntegral_algebraMap_iff.1 hx)
  exact ⟨z, IsScalarTower.algebraMap_apply L M M' z⟩

/-- **The free amalgam of several copies of a regular extension.** Let `E` be a perfect field that
is algebraically closed in `F`. Let `τ r`, for `r < k`, be embeddings of `E` into a field `L`. Then
there are an extension `M` of `L`, in which `L` is algebraically closed, and embeddings of `F` into
`M` that extend the embeddings `τ r`. Orders extend as in `P0048.exists_amalgam`. -/
theorem exists_amalgam_fin {E F L : Type u} [Field E] [Field F] [Field L] [Algebra E F]
    [PerfectField E] (hF : IsIntegrallyClosedIn E F) {I : Type*} {W V : I → Type u}
    [∀ i, Field (W i)] [∀ i, Field (V i)] [∀ i, IsRealClosed (W i)] [∀ i, IsRealClosed (V i)]
    (ω : ∀ i, F →+* W i) (ε : ∀ i, L →+* V i) {k : ℕ} (τ : Fin k → E →+* L)
    (h : ∀ i r (y : E), IsSquare (ω i (algebraMap E F y)) → IsSquare (ε i (τ r y))) :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra L M) (f : Fin k → F →+* M),
      (∀ r (y : E), f r (algebraMap E F y) = algebraMap L M (τ r y)) ∧
      IsIntegrallyClosedIn L M ∧
      ∀ i, ∃ (V' : Type u) (_ : Field V') (_ : IsRealClosed V') (ε' : M →+* V'),
        ∀ x : L, IsSquare (ε i x) → IsSquare (ε' (algebraMap L M x)) := by
  induction k with
  | zero =>
    exact ⟨L, inferInstance, inferInstance, fun r => r.elim0, fun r => r.elim0,
      isIntegrallyClosedIn_iff.2 ⟨fun _ _ => id, fun {x} _ => ⟨x, rfl⟩⟩,
      fun i => ⟨V i, inferInstance, inferInstance, ε i, fun _ => id⟩⟩
  | succ k ih =>
    obtain ⟨M, _, _, f, hf, hM, hV⟩ := ih (fun r => τ r.castSucc) fun i r => h i _
    choose V' _ _ ε' hε' using hV
    let : Algebra E M := ((algebraMap L M).comp (τ (Fin.last k))).toAlgebra
    obtain ⟨M', _, _, f', hf', hM', hV'⟩ := exists_amalgam (L := M) hF ω ε' fun i y hy =>
      hε' i _ (h i (Fin.last k) y hy)
    let : Algebra L M' := ((algebraMap M M').comp (algebraMap L M)).toAlgebra
    have : IsScalarTower L M M' := .of_algebraMap_eq fun _ => rfl
    refine ⟨M', inferInstance, inferInstance,
      Fin.snoc (fun r => (algebraMap M M').comp (f r)) f', fun r y => ?_,
      isIntegrallyClosedIn_trans L M M' hM hM', fun i => ?_⟩
    · refine Fin.lastCases ?_ (fun r => ?_) r
      · rw [Fin.snoc_last]
        exact hf' y
      · rw [Fin.snoc_castSucc]
        exact congrArg (algebraMap M M') (hf r y)
    · obtain ⟨V₂, _, _, ε₂, hε₂⟩ := hV' i
      exact ⟨V₂, inferInstance, inferInstance, ε₂, fun x hx => hε₂ _ (hε' i x hx)⟩

end P0048
