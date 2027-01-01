module

public import Formalized.P0117.Defs
public import Formalized.P0117.ZeroCurve.Statement
import Formalized.Common.AlgebraicTuple
import Formalized.Common.DCF.Saturated
import Formalized.Common.StronglyMinimalSet
import Formalized.P0117.Solutions
import Formalized.P0117.ZeroCurve.Acl
import Formalized.P0117.ZeroCurve.Induction
import Mathlib.RingTheory.Etale.Field
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# P0117: generic solutions, their types, and forking

Let `D` be a rational vector field, that is, a derivation of a field `F` over the algebraically
closed field `k`. The solutions of `D` in a differential field `Ω` are the embeddings of `F` in `Ω`
over `k` that are compatible with the derivations. So they are the generic solutions, the ones that
satisfy no algebraic relations over `k` except those that hold in `F`.

* `P0117.exists_isSolution`: there is a generic solution in some differentially closed field.
* `P0117.sameType_of_isSolution`: any two generic solutions have the same type over `k`. So the
  *generic type* of `D` is well defined.
* `P0117.not_typeForks_of_generic`: let the solution `a` be generic over the differential field `K`,
  that is, `a(F)` and `K` are linearly disjoint over `k`. Then the type of `a` over each subset of
  `K` does not fork over `k`.
* `P0117.hasMinimalGenericType_of_le_or_generic`: if every solution is algebraic or generic over
  every algebraically closed differential field `K`, then the generic type of `D` is minimal.

## The proof that generic solutions do not fork

Let `M` be a differentially closed field. By quantifier elimination all solutions that are generic
over `M`, in all elementary extensions of `M`, have the same type over `M`
(`P0117.sameType_of_generic`). Moreover, whether they satisfy a formula with parameters from `M`
depends only on the type of the parameters over `k` (`P0117.exists_generic_extension`). So if such
a solution satisfies a formula, then it satisfies all its conjugates over `k` at the same time, and
the formula does not divide over `k` (`P0117.not_divides_of_generic`). Therefore it satisfies no
formula that implies a finite disjunction of formulas that divide over `k`.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language TensorProduct

namespace P0117

universe u v w

/-! ### Uniqueness of the generic extensions -/

section Unique

variable {k F S Ω₁ Ω₂ : Type*} [Field k] [Field F] [Field S] [Field Ω₁] [Field Ω₂] [Algebra k F]
  [Algebra k S] [Algebra k Ω₁] [Algebra k Ω₂] {D : Derivation k F F} {d : Derivation k S S}
  {δ₁ : Derivation k Ω₁ Ω₁} {δ₂ : Derivation k Ω₂ Ω₂}

/-- The homomorphism `S ⊗ F → Ω` that is given by an embedding of `S` and an embedding of `F`. -/
noncomputable def pairHom {Ω : Type*} [Field Ω] [Algebra k Ω] (i : S →ₐ[k] Ω) (a : F →ₐ[k] Ω) :
    S ⊗[k] F →ₐ[k] Ω := Algebra.TensorProduct.productMap i a

theorem pairHom_tmul {Ω : Type*} [Field Ω] [Algebra k Ω] (i : S →ₐ[k] Ω) (a : F →ₐ[k] Ω) (s : S)
    (f : F) : pairHom i a (s ⊗ₜ f) = i s * a f := by
  rw [pairHom, Algebra.TensorProduct.productMap_apply_tmul]

theorem pairHom_comp {Ω : Type*} [Field Ω] [Algebra k Ω] (i : S →ₐ[k] Ω) (a : F →ₐ[k] Ω) :
    (pairHom i a).toRingHom ∘ Sum.elim (fun s : S => s ⊗ₜ[k] (1 : F)) (fun f => (1 : S) ⊗ₜ[k] f) =
      Sum.elim i a := funext fun x => by
  rcases x with s | f
  · exact (pairHom_tmul i a s 1).trans (by rw [map_one, mul_one]; rfl)
  · exact (pairHom_tmul i a 1 f).trans (by rw [map_one, one_mul]; rfl)

theorem pairHom_injective {Ω : Type*} [Field Ω] [Algebra k Ω] {i : S →ₐ[k] Ω} {a : F →ₐ[k] Ω}
    (hg : Generic a i.fieldRange) : Function.Injective (pairHom i a) := by
  let _ : Algebra S Ω := i.toRingHom.toAlgebra
  have _ : IsScalarTower k S Ω := .of_algebraMap_eq fun c => (i.commutes c).symm
  let b := Module.Basis.ofVectorSpace k F
  have h1 : LinearIndependent S fun j => a (b j) := by
    rw [linearIndependent_iff']
    intro s c hc j hj
    have h2 := linearIndependent_iff'.1 (hg.linearIndependent b.linearIndependent) s
      (fun j => ⟨i (c j), c j, rfl⟩) hc j hj
    exact i.injective ((congrArg Subtype.val h2).trans (map_zero i).symm)
  have h3 := injective_productLeftAlgHom a b h1
  have h4 (P : S ⊗[k] F) : pairHom i a P =
      Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId S Ω) a P := by
    induction P using TensorProduct.inductionOn with
    | tmul s f => exact pairHom_tmul i a s f
    | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  exact fun P Q h => h3 (by rw [← h4, ← h4, h])

theorem deriv_pairHom {Ω : Type*} [Field Ω] [Algebra k Ω] {δ : Derivation k Ω Ω} {i : S →ₐ[k] Ω}
    {a : F →ₐ[k] Ω} (hi : ∀ s, δ (i s) = i (d s)) (ha : IsSolution D δ a)
    {d' : Derivation k (S ⊗[k] F) (S ⊗[k] F)} (hd' : ∀ s f, d' (s ⊗ₜ f) = d s ⊗ₜ f + s ⊗ₜ D f)
    (P : S ⊗[k] F) : δ (pairHom i a P) = pairHom i a (d' P) := by
  induction P using TensorProduct.inductionOn with
  | tmul s f =>
    rw [hd', map_add, pairHom_tmul, pairHom_tmul, pairHom_tmul, δ.leibniz, ha f, hi, smul_eq_mul,
      smul_eq_mul, add_comm, mul_comm (a f)]
  | add P Q hP hQ => rw [map_add, map_add, map_add, map_add, hP, hQ]

/-- **Uniqueness of the generic extensions.** Let `S` be a differential field with embeddings in two
differentially closed fields, and let `a₁` and `a₂` be solutions in these fields that are generic
over the images of `S`. Then the elements of `S` together with the values of `a₁` have the same type
as the elements of `S` together with the values of `a₂`. -/
theorem sameType_of_generic (h₁ : IsDifferentiallyClosed (δ₁.restrictScalars ℤ))
    (h₂ : IsDifferentiallyClosed (δ₂.restrictScalars ℤ)) {i₁ : S →ₐ[k] Ω₁} {i₂ : S →ₐ[k] Ω₂}
    (hi₁ : ∀ s, δ₁ (i₁ s) = i₁ (d s)) (hi₂ : ∀ s, δ₂ (i₂ s) = i₂ (d s)) {a₁ : F →ₐ[k] Ω₁}
    {a₂ : F →ₐ[k] Ω₂} (ha₁ : IsSolution D δ₁ a₁) (ha₂ : IsSolution D δ₂ a₂)
    (hg₁ : Generic a₁ i₁.fieldRange) (hg₂ : Generic a₂ i₂.fieldRange) :
    letI := diffStructure (δ₁.restrictScalars ℤ)
    letI := diffStructure (δ₂.restrictScalars ℤ)
    diffLang.SameType (Sum.elim i₁ a₁) (Sum.elim i₂ a₂) := by
  obtain ⟨d', hd'⟩ := exists_tensorDerivation d D
  have h := DCF.sameType (δA := d'.restrictScalars ℤ) h₁ h₂ (pairHom i₁ a₁).toRingHom
    (pairHom_injective hg₁) (deriv_pairHom hi₁ ha₁ hd') (pairHom i₂ a₂).toRingHom
    (pairHom_injective hg₂) (deriv_pairHom hi₂ ha₂ hd')
  let _ := diffStructure (δ₁.restrictScalars ℤ)
  let _ := diffStructure (δ₂.restrictScalars ℤ)
  have h' := h.comp (Sum.elim (fun s : S => s ⊗ₜ[k] (1 : F)) fun f => (1 : S) ⊗ₜ[k] f)
  rwa [pairHom_comp, pairHom_comp] at h'

end Unique

/-! ### Generic solutions -/

/-- Every rational vector field has generic solutions in a differentially closed field. -/
theorem exists_isSolution {k : Type v} {F : Type w} [Field k] [Field F] [CharZero F] [Algebra k F]
    (D : Derivation k F F) :
    ∃ (𝕌 : Type w) (_ : Field 𝕌) (_ : Algebra k 𝕌) (δ : Derivation k 𝕌 𝕌) (a : F →ₐ[k] 𝕌),
      IsDifferentiallyClosed (δ.restrictScalars ℤ) ∧ IsSolution D δ a := by
  obtain ⟨𝕌, _, _, δ, hδ, h⟩ := DCF.exists_isDifferentiallyClosed (D.restrictScalars ℤ)
  let _ : Algebra k 𝕌 := ((algebraMap F 𝕌).comp (algebraMap k F)).toAlgebra
  obtain ⟨δ', rfl⟩ := DCF.exists_restrictScalars_eq (k := k) δ fun c =>
    (h _).trans ((congrArg (algebraMap F 𝕌) (D.map_algebraMap c)).trans (map_zero _))
  exact ⟨𝕌, inferInstance, inferInstance, δ', { algebraMap F 𝕌 with commutes' := fun _ => rfl }, hδ,
    h⟩

theorem generic_fieldRange_ofId {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F]
    [Algebra k Ω] (a : F →ₐ[k] Ω) : Generic a (Algebra.ofId k Ω).fieldRange :=
  (generic_bot a).mono fun _ ⟨x, hx⟩ => hx ▸ (⊥ : IntermediateField k Ω).algebraMap_mem x

/-- **The generic type.** Any two generic solutions of a rational vector field, in any two
differentially closed fields whose constants contain `k`, have the same type over `k`. -/
theorem sameType_of_isSolution {k F Ω₁ Ω₂ : Type*} [Field k] [Field F] [Field Ω₁] [Field Ω₂]
    [Algebra k F] [Algebra k Ω₁] [Algebra k Ω₂] {D : Derivation k F F} {δ₁ : Derivation k Ω₁ Ω₁}
    {δ₂ : Derivation k Ω₂ Ω₂} (h₁ : IsDifferentiallyClosed (δ₁.restrictScalars ℤ))
    (h₂ : IsDifferentiallyClosed (δ₂.restrictScalars ℤ)) {a₁ : F →ₐ[k] Ω₁} {a₂ : F →ₐ[k] Ω₂}
    (ha₁ : IsSolution D δ₁ a₁) (ha₂ : IsSolution D δ₂ a₂) :
    letI := diffStructure (δ₁.restrictScalars ℤ)
    letI := diffStructure (δ₂.restrictScalars ℤ)
    diffLang.SameType (Sum.elim (algebraMap k Ω₁) a₁) (Sum.elim (algebraMap k Ω₂) a₂) := by
  exact sameType_of_generic (S := k) (d := 0) h₁ h₂ (i₁ := Algebra.ofId k Ω₁)
    (i₂ := Algebra.ofId k Ω₂) (fun c => (δ₁.map_algebraMap c).trans (map_zero _).symm)
      (fun c => (δ₂.map_algebraMap c).trans (map_zero _).symm) ha₁ ha₂
        (generic_fieldRange_ofId a₁) (generic_fieldRange_ofId a₂)

/-! ### Extensions with generic solutions -/

section Extension

variable {k : Type v} {F : Type w} {M : Type u} [Field k] [Field F] [Field M] [Algebra k F]
  [Algebra k M] {D : Derivation k F F} {δ : Derivation k M M}

/-- An elementary extension of a differentially closed field is a differentially closed field. -/
theorem exists_field_of_elementaryEmbedding (h : IsDifferentiallyClosed (δ.restrictScalars ℤ))
    {N : Type u} [T : diffLang.Structure N]
    (e : letI := diffStructure (δ.restrictScalars ℤ); M ↪ₑ[diffLang] N) :
    ∃ (_ : Field N) (_ : Algebra k N) (δN : Derivation k N N) (j : M →ₐ[k] N),
      IsDifferentiallyClosed (δN.restrictScalars ℤ) ∧ T = diffStructure (δN.restrictScalars ℤ) ∧
        (∀ x, j x = e x) ∧ ∀ x, δN (j x) = j (δ x) := by
  let _ := diffStructure (δ.restrictScalars ℤ)
  have hN : N ⊨ Theory.dcf := (e.theory_model_iff Theory.dcf).1 ((model_dcf _).2 h)
  obtain ⟨_, δN, hδN, rfl⟩ := model_dcf_iff.1 hN
  obtain ⟨j, hje, hj⟩ : ∃ j : M →+* N, (∀ x, j x = e x) ∧ ∀ x, δN (j x) = j (δ x) :=
    let _ := diffStructure δN
    ⟨diffRingHom e.toEmbedding, fun _ => rfl, diffRingHom_deriv e.toEmbedding⟩
  let _ : Algebra k N := (j.comp (algebraMap k M)).toAlgebra
  obtain ⟨δ', rfl⟩ := DCF.exists_restrictScalars_eq (k := k) δN fun c =>
    (hj _).trans ((congrArg j (δ.map_algebraMap c)).trans (map_zero j))
  exact ⟨inferInstance, inferInstance, δ', { j with commutes' := fun _ => rfl }, hδN, rfl, hje, hj⟩

/-- A tensor product of differential fields over an algebraically closed field of constants embeds
in a differential field, and each element of this field is a quotient of two of its elements. -/
theorem exists_field_of_tensorProduct [IsAlgClosed k] (δ : Derivation k M M)
    (D : Derivation k F F) :
    ∃ (L : Type (max u w)) (_ : Field L) (_ : Algebra k L) (_ : Algebra M L)
      (_ : IsScalarTower k M L) (δL : Derivation k L L) (a : F →ₐ[k] L),
      (∀ x, δL (algebraMap M L x) = algebraMap M L (δ x)) ∧ IsSolution D δL a ∧
        Function.Injective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId M L) a) ∧
          ∀ z : L, ∃ P Q : M ⊗[k] F, Q ≠ 0 ∧
            z * Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId M L) a Q =
              Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId M L) a P := by
  obtain ⟨d, hd⟩ := exists_tensorDerivation δ D
  let T := M ⊗[k] F
  let Q := FractionRing T
  have _ : Algebra.FormallyEtale T Q := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors T)
  let δL : Derivation k Q Q := ((Algebra.linearMap T Q).compDer d).extendOfFormallyEtale Q
  have hδL (z : T) : δL (algebraMap T Q z) = algebraMap T Q (d z) :=
    Derivation.extendOfFormallyEtale_algebraMap _ z
  let a : F →ₐ[k] Q := (IsScalarTower.toAlgHom k T Q).comp Algebra.TensorProduct.includeRight
  have h1 (z : T) : Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId M Q) a z =
      algebraMap T Q z := by
    induction z using TensorProduct.inductionOn with
    | tmul x f =>
      refine (Algebra.TensorProduct.lift_tmul _ _ _ x f).trans ?_
      change algebraMap T Q (x ⊗ₜ 1) * algebraMap T Q (1 ⊗ₜ f) = _
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  refine ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, δL, a, fun x => ?_,
    fun f => ?_, fun y z h => ?_, fun z => ?_⟩
  · change δL (algebraMap T Q (x ⊗ₜ 1)) = algebraMap T Q (δ x ⊗ₜ 1)
    rw [hδL, hd, D.map_one_eq_zero, TensorProduct.tmul_zero, add_zero]
  · change δL (algebraMap T Q (1 ⊗ₜ f)) = algebraMap T Q (1 ⊗ₜ D f)
    rw [hδL, hd, δ.map_one_eq_zero, TensorProduct.zero_tmul, zero_add]
  · rw [h1, h1] at h
    exact IsFractionRing.injective T Q h
  · obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := T) z
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    refine ⟨x, y, hy0, ?_⟩
    rw [h1, h1, div_mul_cancel₀]
    exact fun h => hy0 (IsFractionRing.injective T Q (h.trans (map_zero _).symm))

/-- **Generic solutions in an extension.** Let `M` be a differentially closed field, and let `k` be
algebraically closed. There is a differentially closed extension `N` of `M` with a solution `a` that
is generic over `M`. Moreover, if two finite tuples from `M` have the same type over `k`, then `a`
satisfies the same formulas with these tuples as parameters. -/
theorem exists_generic_extension {F : Type u} [Field F] [Algebra k F] {D : Derivation k F F}
    [IsAlgClosed k] (h : IsDifferentiallyClosed (δ.restrictScalars ℤ)) :
    ∃ (N : Type u) (_ : Field N) (_ : Algebra k N) (δN : Derivation k N N) (j : M →ₐ[k] N)
      (a : F →ₐ[k] N), IsDifferentiallyClosed (δN.restrictScalars ℤ) ∧
        (∀ x, δN (j x) = j (δ x)) ∧ IsSolution D δN a ∧ Generic a j.fieldRange ∧
          ∀ {r n : ℕ} (b c : Fin r → M) (g : Fin n → F) (ψ : diffLang.Formula (Fin n ⊕ Fin r)),
            (letI := diffStructure (δ.restrictScalars ℤ);
              diffLang.SameTypeOver (Set.range (algebraMap k M)) b c) →
            letI := diffStructure (δN.restrictScalars ℤ)
            (ψ.Realize (Sum.elim (a ∘ g) (j ∘ b)) ↔ ψ.Realize (Sum.elim (a ∘ g) (j ∘ c))) := by
  let _ := diffStructure (δ.restrictScalars ℤ)
  obtain ⟨L, _, _, _, _, δL, a₀, hδL, ha₀, hinj, -⟩ := exists_field_of_tensorProduct δ D
  obtain ⟨κ, hκ, hκM, hκL⟩ : ∃ κ : Cardinal.{u}, ℵ₀ ≤ κ ∧ #M < κ ∧ #L < κ :=
    ⟨Order.succ (max ℵ₀ (max #M #L)), (le_max_left _ _).trans (Order.le_succ _),
      Order.lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _)),
      Order.lt_succ_of_le ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨N, T, ⟨e⟩, hsat, hhom⟩ :=
    exists_isSaturated_and_exists_equiv.{0, 0, u, u} (L := diffLang) M κ
  obtain ⟨_, _, δN, j, hδN, rfl, hje, hj⟩ := exists_field_of_elementaryEmbedding h e
  let _ : Algebra M N := j.toRingHom.toAlgebra
  obtain ⟨ψ₀, hψ₀⟩ := DCF.exists_algHom (δK := δ.restrictScalars ℤ)
    (δL := δL.restrictScalars ℤ) (δN := δN.restrictScalars ℤ) hδL hj hδN hsat hκ
      (lift_lt.2 hκL)
  have _ : IsScalarTower k M N := .of_algebraMap_eq fun c => (j.commutes c).symm
  -- the solution
  let a : F →ₐ[k] N := (ψ₀.restrictScalars k).comp a₀
  have ha : IsSolution D δN a := fun f => (hψ₀ (a₀ f)).trans (congrArg ψ₀ (ha₀ f))
  have hag : Generic a j.fieldRange := by
    let b := Module.Basis.ofVectorSpace k F
    refine .of_basis b (linearIndependent_iff'.2 fun s c hc i hi => ?_)
    choose c' hc' using fun i => (c i).2
    have hψ : Function.Injective ψ₀ := ψ₀.injective
    have h1 : ∑ i ∈ s, c' i • (1 : M) ⊗ₜ[k] b i = 0 := by
      refine hinj (hψ ?_)
      rw [map_zero, map_zero, map_sum, map_sum, ← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul]
      refine (Algebra.smul_def _ _).trans ((Algebra.smul_def _ _).trans ?_).symm
      refine congrArg₂ (· * ·) (hc' i).symm (congrArg ψ₀ ?_)
      refine ((Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_).symm
      rw [map_one, one_mul]
      rfl
    have h2 := linearIndependent_iff'.1 (Algebra.TensorProduct.basis M b).linearIndependent s c'
      (by simpa only [Algebra.TensorProduct.basis_apply] using h1) i hi
    exact Subtype.ext ((hc' i).symm.trans ((congrArg j h2).trans (map_zero j)))
  refine ⟨N, inferInstance, inferInstance, δN, j, a, hδN, hj, ha, hag, fun {r n} b c g ψ hbc => ?_⟩
  let _ := diffStructure (δN.restrictScalars ℤ)
  -- an automorphism over `k` that takes the first tuple to the second one
  let v (x : Fin r → M) : ULift.{u} (Fin r) ⊕ Set.range (algebraMap k M) → M :=
    Sum.elim (x ∘ ULift.down) (↑)
  have hι : #(ULift.{u} (Fin r) ⊕ Set.range (algebraMap k M)) < κ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt hκ ((mk_lt_aleph0 _).trans_le hκ) ((mk_set_le _).trans_lt hκM)
  have hv : diffLang.SameType (v b) (v c) := by
    have h1 := hbc.comp (Sum.map (ULift.down : ULift.{u} (Fin r) → Fin r) id)
    rwa [Sum.elim_comp_map, Sum.elim_comp_map] at h1
  obtain ⟨σ₀, hσ₀⟩ := hhom (e ∘ v b) (e ∘ v c) hι
    (((e.sameType _).symm.trans hv).trans (e.sameType _))
  let σ : N →ₐ[k] N :=
    { diffRingHom σ₀.toEmbedding with
      commutes' := fun x => by
        have h1 : σ₀ (e (algebraMap k M x)) = e (algebraMap k M x) := hσ₀ (.inr ⟨_, x, rfl⟩)
        rw [← hje, j.commutes] at h1
        exact h1 }
  have hσ (x : N) : δN (σ x) = σ (δN x) := diffRingHom_deriv σ₀.toEmbedding x
  have hσb (i : Fin r) : σ (j (b i)) = j (c i) := by
    rw [hje, hje]
    exact hσ₀ (.inl ⟨i⟩)
  -- the field of the elements of `M` that the automorphism takes to elements of `M`
  let E : IntermediateField k N := j.fieldRange ⊓ j.fieldRange.comap σ
  have hE : Stable δN E := by
    rintro x ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    refine ⟨⟨δ y, ?_⟩, ⟨δ z, ?_⟩⟩
    · exact (hj y).symm.trans (congrArg δN hy)
    · exact (hj z).symm.trans ((congrArg δN hz).trans (hσ x))
  have key := sameType_of_generic (d := hE.deriv) hδN hδN (i₁ := E.val) (i₂ := σ.comp E.val)
    (fun _ => rfl) (fun x => hσ x) ha ha (hag.mono ?_) (hag.mono ?_)
  · have h1 := key.comp (Sum.elim (fun i => .inr (g i)) fun i =>
      .inl ⟨j (b i), ⟨b i, rfl⟩, c i, (hσb i).symm⟩ : Fin n ⊕ Fin r → E ⊕ F) ψ
    have h2 : Sum.elim E.val a ∘ (Sum.elim (fun i => .inr (g i)) fun i =>
        .inl ⟨j (b i), ⟨b i, rfl⟩, c i, (hσb i).symm⟩ : Fin n ⊕ Fin r → E ⊕ F) =
          Sum.elim (a ∘ g) (j ∘ b) := funext fun i => by
      rcases i with i | i <;> rfl
    have h3 : Sum.elim (σ.comp E.val) a ∘ (Sum.elim (fun i => .inr (g i)) fun i =>
        .inl ⟨j (b i), ⟨b i, rfl⟩, c i, (hσb i).symm⟩ : Fin n ⊕ Fin r → E ⊕ F) =
          Sum.elim (a ∘ g) (j ∘ c) := funext fun i => by
      rcases i with i | i
      · rfl
      · exact hσb i
    rwa [h2, h3] at h1
  · rintro _ ⟨x, rfl⟩
    exact x.2.1
  · rintro _ ⟨x, rfl⟩
    exact x.2.2

end Extension

/-! ### Generic extensions do not fork -/

section Forking

variable {k : Type v} {F M : Type u} [Field k] [IsAlgClosed k] [Field F] [Field M] [Algebra k F]
  [Algebra k M] {D : Derivation k F F} {δ : Derivation k M M}

/-- Let `N` be an elementary extension of `M`, and let `a` be a solution in `N` that is generic over
`M`. Then `a` satisfies no formula with parameters from `M` that divides over `k`. -/
theorem not_divides_of_generic (h : IsDifferentiallyClosed (δ.restrictScalars ℤ)) {N : Type u}
    [Field N] [Algebra k N] {δN : Derivation k N N}
    (hδN : IsDifferentiallyClosed (δN.restrictScalars ℤ)) {j : M →ₐ[k] N}
    (hj : ∀ x, δN (j x) = j (δ x)) {a : F →ₐ[k] N} (ha : IsSolution D δN a)
    (hag : Generic a j.fieldRange) {n r : ℕ} (g : Fin n → F) (ψ : diffLang.Formula (Fin n ⊕ Fin r))
    (d : Fin r → M)
    (hψ : letI := diffStructure (δ.restrictScalars ℤ);
      ψ.Divides d (Set.range (algebraMap k M))) :
    letI := diffStructure (δN.restrictScalars ℤ)
    ¬ ψ.Realize (Sum.elim (a ∘ g) (j ∘ d)) := by
  let _ := diffStructure (δ.restrictScalars ℤ)
  let _ := diffStructure (δN.restrictScalars ℤ)
  intro hr
  obtain ⟨M₂, T, e, m, c, hc, hm⟩ := hψ
  obtain ⟨_, _, δ₂, j₂, h₂, rfl, hje, hj₂⟩ := exists_field_of_elementaryEmbedding h e
  obtain ⟨N₂, _, _, δN₂, j', a₂, hN₂, hj', ha₂, hag₂, key⟩ :=
    exists_generic_extension (F := F) (D := D) h₂
  let _ := diffStructure (δ₂.restrictScalars ℤ)
  let _ := diffStructure (δN₂.restrictScalars ℤ)
  -- the two generic solutions satisfy the same formulas over `M`
  have h1 : ψ.Realize (Sum.elim (a₂ ∘ g) (j' ∘ e ∘ d)) := by
    have h3 := (sameType_of_generic hδN hN₂ (i₁ := j) (i₂ := j'.comp j₂) hj
      (fun x => (hj' _).trans (congrArg j' (hj₂ x))) ha ha₂ hag (hag₂.mono ?_)).comp
        (Sum.elim (fun i => .inr (g i)) fun i => .inl (d i) : Fin n ⊕ Fin r → M ⊕ F) ψ
    · rw [Sum.comp_elim, Sum.comp_elim] at h3
      have h4 : j' ∘ e ∘ d = fun i => j' (j₂ (d i)) := funext fun i => congrArg j' (hje _).symm
      rw [h4]
      exact h3.1 hr
    · rintro _ ⟨x, rfl⟩
      exact ⟨j₂ x, rfl⟩
  have hk : e '' Set.range (algebraMap k M) = Set.range (algebraMap k M₂) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun x => (hje _).symm.trans (j₂.commutes x))
  -- so the generic solution over the larger field satisfies all conjugate formulas
  have h2 (i : ℕ) : ψ.Realize (Sum.elim (a₂ ∘ g) (j' ∘ c i)) :=
    (key (e ∘ d) (c i) g ψ (hk ▸ (hc i).symm)).1 h1
  -- and hence finitely many of them are satisfied by a tuple from the larger field
  let e' : M₂ ↪ₑ[diffLang] N₂ := DCF.elementaryEmbedding h₂ hN₂ j'.toRingHom hj'
  have he' : ⇑e' = j' := DCF.coe_elementaryEmbedding h₂ hN₂ j'.toRingHom hj'
  let χ : diffLang.Formula ((Fin m × Fin r) ⊕ Fin n) := Formula.iInf fun i : Fin m =>
    ψ.relabel (Sum.elim .inr fun l => .inl (i, l))
  have hχ {P : Type u} [diffLang.Structure P] (c : ℕ → Fin r → P) (x : Fin n → P) :
      χ.Realize (Sum.elim (fun q : Fin m × Fin r => c q.1 q.2) x) ↔
        ∀ i : Fin m, ψ.Realize (Sum.elim x (c i)) := by
    rw [Formula.realize_iInf]
    refine forall_congr' fun i => ?_
    rw [Formula.realize_relabel, Sum.comp_elim]
    rfl
  obtain ⟨x, hx⟩ := (e'.exists_realize_sumElim_iff χ fun q => c q.1 q.2).1
    ⟨a₂ ∘ g, he' ▸ (hχ (fun i => j' ∘ c i) (a₂ ∘ g)).2 fun i => h2 i⟩
  exact hm (Finset.range m) (Finset.card_range m)
    ⟨x, fun i hi => (hχ c x).1 hx ⟨i, Finset.mem_range.1 hi⟩⟩

/-- **Generic solutions do not fork.** Let `a` be a solution in `M` that is generic over the stable
field `K`, and let `B` be a subset of `K`. Then the type of `a` over `B` does not fork over `k`. -/
theorem not_typeForks_of_generic (h : IsDifferentiallyClosed (δ.restrictScalars ℤ))
    {a : F →ₐ[k] M} (ha : IsSolution D δ a) {K : IntermediateField k M} (hK : Stable δ K)
    (hag : Generic a K) {B : Set M} (hB : B ⊆ K) {n : ℕ} (g : Fin n → F) :
    letI := diffStructure (δ.restrictScalars ℤ)
    ¬ diffLang.TypeForks (a ∘ g) B (Set.range (algebraMap k M)) := by
  let _ := diffStructure (δ.restrictScalars ℤ)
  rintro ⟨m, φ, b, hb, hφ, M₁, T, e, r, l, ψ, d, hψ, hcover⟩
  obtain ⟨_, _, δ₁, j₁, h₁, rfl, hje, hj₁⟩ := exists_field_of_elementaryEmbedding h e
  let _ := diffStructure (δ₁.restrictScalars ℤ)
  obtain ⟨N, _, _, δN, j, a₁, hN, hj, ha₁, hag₁, -⟩ :=
    exists_generic_extension (F := F) (D := D) h₁
  let _ := diffStructure (δN.restrictScalars ℤ)
  -- a generic solution over the larger field satisfies `φ`
  have h1 : φ.Realize (Sum.elim (a₁ ∘ g) (j ∘ e ∘ b)) := by
    have h3 := (sameType_of_generic h hN (d := hK.deriv) (i₁ := K.val)
      (i₂ := (j.comp j₁).comp K.val) (fun _ => rfl)
      (fun x => (hj _).trans (congrArg j (hj₁ x))) ha ha₁ (hag.mono ?_) (hag₁.mono ?_)).comp
        (Sum.elim (fun i => .inr (g i)) fun i => .inl ⟨b i, hB (hb i)⟩ :
          Fin n ⊕ Fin m → K ⊕ F) φ
    · rw [Sum.comp_elim, Sum.comp_elim] at h3
      have h4 : j ∘ e ∘ b = fun i => j (j₁ (b i)) := funext fun i => congrArg j (hje _).symm
      rw [h4]
      exact h3.1 hφ
    · rintro _ ⟨x, rfl⟩
      exact x.2
    · rintro _ ⟨x, rfl⟩
      exact ⟨j₁ x, rfl⟩
  have hk : e '' Set.range (algebraMap k M) = Set.range (algebraMap k M₁) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun x => (hje _).symm.trans (j₁.commutes x))
  rw [hk] at hψ
  -- and none of the formulas that divide
  have h2 (i : Fin r) : ¬ (ψ i).Realize (Sum.elim (a₁ ∘ g) (j ∘ d i)) :=
    not_divides_of_generic h₁ hN hj ha₁ hag₁ g (ψ i) (d i) (hψ i)
  -- this contradicts the covering, which holds in all elementary extensions
  let e' : M₁ ↪ₑ[diffLang] N := DCF.elementaryEmbedding h₁ hN j.toRingHom hj
  have he' : ⇑e' = j := DCF.coe_elementaryEmbedding h₁ hN j.toRingHom hj
  let χ : diffLang.Formula ((Fin m ⊕ Σ i, Fin (l i)) ⊕ Fin n) :=
    φ.relabel (Sum.elim .inr fun i => .inl (.inl i)) ⊓ Formula.iInf fun i : Fin r =>
      ((ψ i).relabel (Sum.elim .inr fun q => .inl (.inr ⟨i, q⟩))).not
  have hχ {P : Type u} [diffLang.Structure P] (b : Fin m → P) (d : ∀ i, Fin (l i) → P)
      (x : Fin n → P) : χ.Realize (Sum.elim (Sum.elim b fun q => d q.1 q.2) x) ↔
        φ.Realize (Sum.elim x b) ∧ ∀ i, ¬ (ψ i).Realize (Sum.elim x (d i)) := by
    rw [Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel, Sum.comp_elim]
    refine and_congr Iff.rfl (forall_congr' fun i => ?_)
    rw [Formula.realize_not, Formula.realize_relabel, Sum.comp_elim]
    rfl
  obtain ⟨x, hx⟩ := (e'.exists_realize_sumElim_iff χ
    (Sum.elim (e ∘ b) fun q => d q.1 q.2)).1 ⟨a₁ ∘ g, by
      rw [he', Sum.comp_elim]
      exact (hχ (j ∘ e ∘ b) (fun i => j ∘ d i) (a₁ ∘ g)).2 ⟨h1, h2⟩⟩
  obtain ⟨hx1, hx2⟩ := (hχ (e ∘ b) d x).1 hx
  obtain ⟨i, hi⟩ := hcover x hx1
  exact hx2 i hi

/-- **A criterion for minimal generic types.** Suppose that not all elements of `F` are in `k`, and
that the following holds for all differentially closed fields `Ω` and all algebraically closed
subfields `K` of `Ω` that are closed under the derivation: a solution of `D` in `Ω` has all its
values in `K`, or it is generic over `K`. Then the generic type of `D` is minimal. -/
theorem hasMinimalGenericType_of_le_or_generic (D : Derivation k F F)
    (hF : ∃ f : F, f ∉ (algebraMap k F).range)
    (hD : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] (δ : Derivation k Ω Ω),
      IsDifferentiallyClosed (δ.restrictScalars ℤ) → ∀ (a : F →ₐ[k] Ω) (K : IntermediateField k Ω)
        [IsAlgClosed K], IsSolution D δ a → Stable δ K → a.fieldRange ≤ K ∨ Generic a K) :
    HasMinimalGenericType.{u} D := by
  intro 𝕌 _ _ δ hδ n g hg a ha
  let _ := diffStructure (δ.restrictScalars ℤ)
  refine ⟨?_, fun B hB hforks => ?_⟩
  · rintro ⟨S, hS, hfin, haS⟩
    obtain ⟨N, _, _, δN, j, a', hN, hj, ha', hag', -⟩ :=
      exists_generic_extension (F := F) (D := D) hδ
    let _ := diffStructure (δN.restrictScalars ℤ)
    -- the generic solution over `𝕌` is in the finite set, too
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hS
    have hφS (x : Fin n → 𝕌) : x ∈ S ↔ (φ.relabel (Sum.map (↑) id) :
        diffLang.Formula (𝕌 ⊕ Fin n)).Realize (Sum.elim id x) := by
      rw [hφ, Set.mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map]
      rfl
    let e : 𝕌 ↪ₑ[diffLang] N := DCF.elementaryEmbedding hδ hN j.toRingHom hj
    have he : ⇑e = j := DCF.coe_elementaryEmbedding hδ hN j.toRingHom hj
    have h1 : (φ.relabel (Sum.map (↑) id) : diffLang.Formula (𝕌 ⊕ Fin n)).Realize
        (Sum.elim e (a' ∘ g)) := by
      choose c hc using fun x : Set.range (algebraMap k 𝕌) => x.2
      have h2 := (sameType_of_isSolution hδ hN ha ha').comp (Sum.map c g) φ
      rw [Sum.elim_comp_map, Sum.elim_comp_map] at h2
      rw [Formula.realize_relabel, Sum.elim_comp_map, he]
      have h3 : j ∘ (↑) = algebraMap k N ∘ c := funext fun x =>
        (congrArg j (hc x).symm).trans (j.commutes (c x))
      have h4 : ((↑) : Set.range (algebraMap k 𝕌) → 𝕌) = algebraMap k 𝕌 ∘ c :=
        funext fun x => (hc x).symm
      rw [h3]
      refine h2.1 ?_
      rw [← h4]
      rw [hφ] at haS
      exact haS
    obtain ⟨y, hy⟩ := e.exists_eq_comp_of_finite
      (hfin.subset fun x hx => (hφS x).2 hx) h1
    -- so its values are in `𝕌`, and it is a constant
    have h3 : a'.fieldRange ≤ j.fieldRange := by
      have h4 : (⊤ : IntermediateField k F) ≤ j.fieldRange.comap a' := by
        rw [← hg, IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact ⟨y i, (congrFun he _).symm.trans (congrFun hy i).symm⟩
      rintro _ ⟨f, rfl⟩
      exact h4 (IntermediateField.mem_top (x := f))
    have h4 : a'.fieldRange = ⊥ := (hag'.mono h3).eq_bot_of_self
    obtain ⟨f, hf⟩ := hF
    have h5 : a' f ∈ a'.fieldRange := ⟨f, rfl⟩
    rw [h4] at h5
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 h5
    exact hf ⟨c, a'.injective ((a'.commutes c).trans hc)⟩
  · have _ : IsAlgClosed 𝕌 := hδ.isAlgClosed
    have _ := isAlgClosed_aclField δ hB
    rcases hD 𝕌 δ hδ a (aclField δ hB) ha (stable_aclField δ hB) with h1 | h1
    · exact exists_finite_definable_of_mem_acl fun i => h1 ⟨g i, rfl⟩
    · exact absurd hforks
        (not_typeForks_of_generic hδ ha (stable_aclField δ hB) h1 (subset_aclField δ hB) g)

end Forking

end P0117
