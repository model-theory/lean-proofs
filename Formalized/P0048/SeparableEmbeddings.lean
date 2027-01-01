module

public import Formalized.P0048.ElementaryExtension
public import Formalized.P0048.Separable
public import Mathlib.FieldTheory.IntermediateField.Basic
import Formalized.P0048.FixedField
import Formalized.P0048.SeparableBounded
import Formalized.P0048.SeparableShift
import Formalized.P0048.ShiftSetting
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import TauCeti.FieldTheory.Separable.Regular

/-!
# P0048: the shifted embeddings in characteristic `p`

Let `N ⊆ U` be elementary extensions of the bounded field `K` of characteristic `p`, and let `B` be
a field between `N` and `U` such that `U` is separable over `B`. Let `σ` be an automorphism of `B`
that maps `N` to itself and fixes `K`. Let `E` be a finite extension of `B` in `U`. Then there are
`k` embeddings `τ r` of `E` into a separable algebraic extension `L` of `B` in which `N` is
algebraically closed, and they agree with different powers of `σ` on `B`
(`P0048.exists_shift_embeddings_of_isSeparableHom`).

**The proof.** Let `Ω` be the algebraic closure of `B` inside the algebraic closure of `U`. The
automorphism `σ` extends to an automorphism `s` of `Ω` that fixes the algebraic closure of `K`. We
apply the theorem on fixed fields (`P0048.exists_fixedField`) to `s` and to the perfect closures of
the fields `N`, `B` and `U ∩ Ω`. The field `L` consists of the elements of the field given by this
theorem that are separable over `B`. The embedding `τ r` is the restriction of `s ^ j r` to `E`.
-/

@[expose] public section

open Polynomial IntermediateField TensorProduct

universe u

namespace P0048

/-- An automorphism that maps `B` to itself preserves the separable elements. -/
theorem isSeparable_apply {B Ω : Type*} [Field B] [Field Ω] [Algebra B Ω] {s : RingAut Ω}
    {ρ : B →+* B} (hs : ∀ y, s (algebraMap B Ω y) = algebraMap B Ω (ρ y)) {z : Ω}
    (hz : IsSeparable B z) : IsSeparable B (s z) := by
  have h₁ : aeval (s z) ((minpoly B z).map ρ) = 0 := by
    rw [← ringAut_aeval s ρ hs, minpoly.aeval, map_zero]
  exact (Polynomial.Separable.map hz).of_dvd (minpoly.dvd B _ h₁)

/-- The algebraic closure of `B` inside an algebraically closed field. -/
theorem exists_algClosure {B C : Type u} [Field B] [Field C] [IsAlgClosed C] [Algebra B C] :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra B Ω) (_ : Algebra Ω C),
      IsScalarTower B Ω C ∧ IsAlgClosed Ω ∧ Algebra.IsAlgebraic B Ω :=
  ⟨algebraicClosure B C, inferInstance, inferInstance, inferInstance, inferInstance,
    IsAlgClosure.isAlgClosed B, inferInstance⟩

/-- **The shifted embeddings.** -/
theorem exists_shift_embeddings_of_isSeparableHom (p : ℕ) [Fact p.Prime] {K N B U : Type u}
    [Field K] [CharP K p] [Field N] [Field B] [Field U] [Algebra K N] [Algebra K B] [Algebra K U]
    [Algebra N B] [Algebra N U] [Algebra B U] [IsScalarTower K N B] [IsScalarTower K N U]
    [IsScalarTower K B U] [IsScalarTower N B U] (hb : IsBounded K) (hN : IsElementaryExtension K N)
    (hU : IsElementaryExtension K U) (hNU : IsSeparableHom p (algebraMap N U))
    (hBU : IsSeparableHom p (algebraMap B U)) (σ : N ≃ₐ[K] N) (σ' : B ≃+* B)
    (hσ : ∀ y, σ' (algebraMap N B y) = algebraMap N B (σ y)) (E : IntermediateField B U)
    [FiniteDimensional B E] (k : ℕ) :
    ∃ (j : Fin k → ℕ) (L : Type u) (_ : Field L) (_ : Algebra B L) (_ : Algebra N L)
      (_ : IsScalarTower N B L) (τ : Fin k → E →+* L), StrictMono j ∧ Algebra.IsSeparable B L ∧
        IsIntegrallyClosedIn N L ∧
        ∀ r (y : B), τ r (algebraMap B E y) = algebraMap B L ((σ' ^ j r) y) := by
  classical
  have : CharP N p := charP_of_injective_algebraMap (algebraMap K N).injective p
  have : CharP B p := charP_of_injective_algebraMap (algebraMap K B).injective p
  have : CharP U p := charP_of_injective_algebraMap (algebraMap K U).injective p
  have hNUc : IsIntegrallyClosedIn N U := hb.isIntegrallyClosedIn_of_isSeparableHom hN hU hNU
  have hNUs : ∀ y : N, algebraMap B U (algebraMap N B y) = algebraMap N U y := fun y =>
    (IsScalarTower.algebraMap_apply N B U y).symm
  -- The algebraic closure `Ω` of `B` in the algebraic closure `C` of `U`.
  let C := AlgebraicClosure U
  obtain ⟨Ω, _, _, _, _, _, _⟩ := exists_algClosure (B := B) (C := C)
  let : Algebra N Ω := ((algebraMap B Ω).comp (algebraMap N B)).toAlgebra
  have : IsScalarTower N B Ω := .of_algebraMap_eq fun _ => rfl
  let : Algebra K Ω := ((algebraMap B Ω).comp (algebraMap K B)).toAlgebra
  have : IsScalarTower K B Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K N Ω := .of_algebraMap_eq fun x =>
    congrArg (algebraMap B Ω) (IsScalarTower.algebraMap_apply K N B x)
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap B Ω).injective p
  have hinj : Function.Injective (algebraMap Ω C) := (algebraMap Ω C).injective
  have hBC : ∀ y : B, algebraMap Ω C (algebraMap B Ω y) = algebraMap U C (algebraMap B U y) :=
    fun y => by rw [← IsScalarTower.algebraMap_apply B Ω C, ← IsScalarTower.algebraMap_apply B U C]
  have hNC : ∀ y : N, algebraMap Ω C (algebraMap N Ω y) = algebraMap U C (algebraMap N U y) :=
    fun y => (hBC _).trans (congrArg _ (hNUs y))
  have hKC : ∀ x : K, algebraMap Ω C (algebraMap K Ω x) = algebraMap U C (algebraMap K U x) :=
    fun x => (hBC _).trans (congrArg _ (IsScalarTower.algebraMap_apply K B U x).symm)
  -- The shift.
  let σB : B ≃ₐ[K] B := AlgEquiv.ofCommutes σ' fun x => by
    rw [IsScalarTower.algebraMap_apply K N B, hσ, AlgEquiv.commutes]
  have hKB : IsIntegrallyClosedIn K B := by
    refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap K B).injective, fun {x} hx => ?_⟩
    obtain ⟨y, hy⟩ := (isIntegrallyClosedIn_iff.1 hU.isIntegrallyClosedIn).2
      (hx.map (IsScalarTower.toAlgHom K B U))
    refine ⟨y, (algebraMap B U).injective ?_⟩
    rw [← IsScalarTower.algebraMap_apply K B U]
    exact hy
  have hKBs : Algebra.IsGeometricallyReduced K B := by
    refine isSeparableHom_algebraMap_iff.1 (IsSeparableHom.of_comp (g := algebraMap B U) ?_)
    rw [← IsScalarTower.algebraMap_eq K B U]
    exact hU.isSeparableHom p
  obtain ⟨s, hsB, hsK⟩ := exists_ringAut_extension_of_isDomain (Ω := Ω)
    (TauCeti.isDomain_tensorProduct_of_isGeometricallyReduced hKB _) σB
  have hsB' : ∀ y, s.symm (algebraMap B Ω y) = algebraMap B Ω (σ'.symm y) := fun y => by
    rw [RingEquiv.symm_apply_eq, hsB]
    exact congrArg _ (σ'.apply_symm_apply y).symm
  have hsN : ∀ y, s (algebraMap N Ω y) = algebraMap N Ω (σ y) := fun y =>
    (hsB _).trans (congrArg _ (hσ y))
  have hsN' : ∀ y, s.symm (algebraMap N Ω y) = algebraMap N Ω (σ.symm y) := fun y => by
    rw [RingEquiv.symm_apply_eq, hsN, AlgEquiv.apply_symm_apply]
  -- The subfields of `Ω` and their perfect closures.
  let N₀ : Subfield Ω := (algebraMap N Ω).fieldRange
  let B₀ : Subfield Ω := (algebraMap B Ω).fieldRange
  let U₀ : Subfield Ω := (algebraMap U C).fieldRange.comap (algebraMap Ω C)
  have hNB₀ : N₀ ≤ B₀ := by
    rintro _ ⟨y, rfl⟩
    exact ⟨algebraMap N B y, rfl⟩
  have hBU₀ : B₀ ≤ U₀ := by
    rintro _ ⟨y, rfl⟩
    exact ⟨algebraMap B U y, (hBC y).symm⟩
  obtain ⟨N₁, _, hN₁⟩ := exists_perfect_subfield p N₀
  obtain ⟨B₁, _, hB₁⟩ := exists_perfect_subfield p B₀
  obtain ⟨U₁, _, hU₁⟩ := exists_perfect_subfield p U₀
  have hσN₀ : ∀ x, s x ∈ N₀ ↔ x ∈ N₀ := fun x => by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨σ.symm y, by rw [← hsN', hy, RingEquiv.symm_apply_apply]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨σ y, (hsN y).symm⟩
  have hσB₀ : ∀ x, s x ∈ B₀ ↔ x ∈ B₀ := fun x => by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨σ'.symm y, by rw [← hsB', hy, RingEquiv.symm_apply_apply]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨σ' y, (hsB y).symm⟩
  have halgN : ∀ x, IsAlgebraic N₁ x → IsAlgebraic N x := fun x hx =>
    IsAlgebraic.of_ringHom_of_comp_eq (f := (algebraMap N Ω).rangeRestrictField)
      (g := RingHom.id Ω) (isAlgebraic_of_isAlgebraic_perfect hN₁ hx) (by
        rintro ⟨_, y, rfl⟩
        exact ⟨y, rfl⟩) Function.injective_id rfl
  have hUalg : ∀ x ∈ U₀, IsAlgebraic N x → ∃ y, algebraMap N Ω y = x := by
    rintro x ⟨z, hz⟩ hx
    have h₁ : IsAlgebraic N (algebraMap U C z) :=
      hz ▸ hx.ringHom_of_comp_eq (RingHom.id N) (algebraMap Ω C) Function.injective_id
        (RingHom.ext fun y => (IsScalarTower.algebraMap_apply N U C y).trans (hNC y).symm)
    have h₂ := (isAlgebraic_algebraMap_iff (algebraMap U C).injective).1 h₁
    obtain ⟨y, rfl⟩ := (isIntegrallyClosedIn_iff.1 hNUc).2 h₂.isIntegral
    exact ⟨y, hinj ((hNC y).trans hz)⟩
  have hmono : ∀ {S T S₁ T₁ : Subfield Ω}, S ≤ T → (∀ x, x ∈ S₁ ↔ ∃ n : ℕ, x ^ p ^ n ∈ S) →
      (∀ x, x ∈ T₁ ↔ ∃ n : ℕ, x ^ p ^ n ∈ T) → S₁ ≤ T₁ := fun h hS hT x hx =>
    (hT x).2 (((hS x).1 hx).imp fun n hn => h hn)
  have hsub : ∀ {S S₁ : Subfield Ω}, (∀ x, x ∈ S₁ ↔ ∃ n : ℕ, x ^ p ^ n ∈ S) → S ≤ S₁ :=
    fun h x hx => (h x).2 ⟨0, by simpa using hx⟩
  -- The assumptions of the theorem on fixed fields.
  have hNU₁ : ∀ x ∈ U₁, IsAlgebraic N₁ x → x ∈ N₁ := fun x hx hx' => by
    obtain ⟨n, hn⟩ := (hU₁ x).1 hx
    obtain ⟨y, hy⟩ := hUalg _ hn ((halgN x hx').pow _)
    exact (hN₁ x).2 ⟨n, y, hy⟩
  have halgB₁ : Algebra.IsAlgebraic B₁ Ω := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := B) x).ringHom_of_comp_eq
      ((algebraMap B Ω).codRestrict B₁ fun y => hsub hB₁ ⟨y, rfl⟩) (RingHom.id Ω)
      (RingHom.injective _) rfl⟩
  have halgU₀ : Algebra.IsAlgebraic U₀ Ω := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := B) x).ringHom_of_comp_eq
      ((algebraMap B Ω).codRestrict U₀ fun y => hBU₀ ⟨y, rfl⟩) (RingHom.id Ω)
      (RingHom.injective _) rfl⟩
  have hfix : ∀ g ∈ fixer (U₁ : Set Ω), ∀ x ∈ U₀, g x = x := fun g hg x hx => hg _ (hsub hU₁ hx)
  have hcomm : ∀ g ∈ fixer (U₁ : Set Ω), ∀ x, IsAlgebraic N₁ x → s (g x) = g (s x) :=
    fun g hg x hx => hb.apply_apply_comm_of_charP p hN (ρ := (σ : N →+* N)) hsN hsK
      (fun y => hfix g hg _ (hBU₀ (hNB₀ ⟨y, rfl⟩))) (halgN x hx)
  have hBalg : ∀ x : U, (∃ z : Ω, algebraMap Ω C z = algebraMap U C x) → IsSeparable B x := by
    rintro x ⟨z, hz⟩
    refine hBU.isSeparable ?_
    have h₁ : IsAlgebraic B (algebraMap U C x) :=
      hz ▸ (Algebra.IsAlgebraic.isAlgebraic (R := B) z).algebraMap
    exact (isAlgebraic_algebraMap_iff (algebraMap U C).injective).1 h₁
  -- `U` is separable over `U ∩ Ω`, because `U ∩ Ω` is separable algebraic over `B`.
  have hUs : ∀ i : U₀ →+* U, (∀ x, algebraMap U C (i x) = algebraMap Ω C x) →
      IsSeparableHom p i := by
    intro i hi
    let : Algebra B U₀ := ((algebraMap B Ω).codRestrict U₀ fun y => hBU₀ ⟨y, rfl⟩).toAlgebra
    have hiB : i.comp (algebraMap B U₀) = algebraMap B U := RingHom.ext fun y =>
      (algebraMap U C).injective ((hi _).trans (hBC y))
    let i' : U₀ →ₐ[B] U := { i with commutes' := fun y => congrFun (congrArg DFunLike.coe hiB) y }
    have : Algebra.IsSeparable B U₀ := ⟨fun x => by
      have h₁ : IsSeparable B (i' x) := hBalg _ ⟨x, (hi x).symm⟩
      rwa [IsSeparable, minpoly.algHom_eq i' i'.injective] at h₁⟩
    exact IsSeparableHom.of_isSeparable (B := B) (hiB ▸ hBU)
  have hbd : ∀ m : ℕ, ∃ κ : Ω, ∀ g ∈ fixer (U₁ : Set Ω), g κ = κ →
      ∀ z : Ω, (minpoly U₁ z).natDegree ≤ m → g z = z := by
    intro m
    obtain ⟨κ, hκ⟩ :=
      hb.exists_forall_fixer_of_charP p hKC hU (U₀ := U₀) (fun _ => Iff.rfl) hU₁ hUs m
    exact ⟨κ, fun g hg => hκ g (hfix g hg)⟩
  -- The field `E` inside `Ω`.
  have hEs : ∀ y : E, IsSeparable B (y : U) := fun y =>
    hBU.isSeparable ((Algebra.IsAlgebraic.isAlgebraic (R := B) y).algebraMap)
  have : Algebra.IsSeparable B E := ⟨fun y => by
    have h₁ : IsSeparable B (E.val y) := hEs y
    rwa [IsSeparable, minpoly.algHom_eq E.val E.val.injective] at h₁⟩
  obtain ⟨e, he⟩ := exists_ringHom_lift (algebraMap Ω C) ((algebraMap U C).comp E.val.toRingHom)
    fun y => exists_algebraMap_eq (((hEs y).isIntegral.isAlgebraic.algebraMap
      (A := C)).tower_top Ω)
  have heB : ∀ y, e (algebraMap B E y) = algebraMap B Ω y := fun y =>
    hinj ((he _).trans (hBC y).symm)
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element B E
  have hα : e θ ∈ U₁ := hsub hU₁ ⟨θ, (he θ).symm⟩
  have hαs : IsSeparable B (e θ) := by
    let e' : E →ₐ[B] Ω := { e with commutes' := heB }
    have h₁ : IsSeparable B θ := Algebra.IsSeparable.isSeparable B θ
    rwa [IsSeparable, ← minpoly.algHom_eq e' e'.injective θ] at h₁
  let R : Fin 0 → Subfield Ω := fun i => i.elim0
  have : ∀ i, IsRealClosed (R i) := fun i => i.elim0
  obtain ⟨j, hj, L₁, hBL, hLN, hLα, -⟩ := exists_fixedField (N := N₁) (B := B₁) (U₀ := U₁)
    (hmono hNB₀ hN₁ hB₁) (hmono hBU₀ hB₁ hU₁) hNU₁ (apply_mem_perfect_iff hN₁ hσN₀)
    (apply_mem_perfect_iff hB₁ hσB₀) hcomm hbd (R := R) (fun i => i.elim0) (fun i => i.elim0) hα k
  have hBL₁ : ∀ y, algebraMap B Ω y ∈ L₁ := fun y => hBL (hsub hB₁ ⟨y, rfl⟩)
  let L : IntermediateField B Ω := L₁.toIntermediateField hBL₁ ⊓ separableClosure B Ω
  have hL : ∀ x, x ∈ L ↔ x ∈ L₁ ∧ IsSeparable B x := fun x =>
    IntermediateField.mem_inf.trans (and_congr Iff.rfl mem_separableClosure_iff)
  -- The powers of the shift.
  have hsB : ∀ (m : ℕ) (y : B), (s ^ m) (algebraMap B Ω y) = algebraMap B Ω ((σ' ^ m) y) := by
    intro m
    induction m with
    | zero => exact fun y => rfl
    | succ m ih => exact fun y => (congrArg (s ^ m) (hsB y)).trans (ih (σ' y))
  have hmem : ∀ r (y : E), (s ^ j r) (e y) ∈ L := fun r y =>
    mem_of_mem_adjoin_simple (P := (L.toSubfield).comap (((s ^ j r : RingAut Ω) : Ω →+* Ω).comp e))
      (fun b => by
        change (s ^ j r) (e (algebraMap B E b)) ∈ L
        rw [heB, hsB]
        exact L.algebraMap_mem _)
      ((hL _).2 ⟨hLα r, isSeparable_apply (ρ := ((σ' ^ j r : RingAut B) : B →+* B)) (hsB _) hαs⟩)
      (hθ ▸ IntermediateField.mem_top : y ∈ B⟮θ⟯)
  let : Algebra N L := ((algebraMap B L).comp (algebraMap N B)).toAlgebra
  have : IsScalarTower N B L := .of_algebraMap_eq fun _ => rfl
  refine ⟨j, L, inferInstance, inferInstance, inferInstance, inferInstance,
    fun r => (((s ^ j r : RingAut Ω) : Ω →+* Ω).comp e).codRestrict L (hmem r), hj, ⟨fun x => ?_⟩,
    ?_, fun r y => Subtype.ext ((congrArg (s ^ j r) (heB y)).trans (hsB _ y))⟩
  · have h₁ : IsSeparable B (L.val x) := ((hL _).1 x.2).2
    rwa [IsSeparable, minpoly.algHom_eq L.val L.val.injective] at h₁
  · refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap N L).injective, fun {x} hx => ?_⟩
    have hxN : IsAlgebraic N (x : Ω) := hx.isAlgebraic.ringHom_of_comp_eq (RingHom.id N)
      (algebraMap L Ω) Function.injective_id rfl
    have hxN₁ : IsAlgebraic N₁ (x : Ω) := hxN.ringHom_of_comp_eq
      ((algebraMap N Ω).codRestrict N₁ fun y => hsub hN₁ ⟨y, rfl⟩) (RingHom.id Ω)
      (RingHom.injective _) rfl
    obtain ⟨n, y, hy⟩ := (hN₁ _).1 (hLN _ ((hL _).1 x.2).1 hxN₁)
    -- The element `x` is separable and purely inseparable over `B`.
    have h₁ : (x : Ω) ∈ separableClosure B Ω ⊓ perfectClosure B Ω :=
      ⟨((hL _).1 x.2).2, (mem_perfectClosure_iff_pow_mem p).2 ⟨n, algebraMap N B y, hy⟩⟩
    rw [separableClosure_inf_perfectClosure] at h₁
    obtain ⟨b, hb⟩ := IntermediateField.mem_bot.1 h₁
    obtain ⟨z, hz⟩ := hUalg _ (hb ▸ hBU₀ ⟨b, rfl⟩) hxN
    exact ⟨z, Subtype.ext hz⟩

end P0048
