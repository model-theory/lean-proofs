module

public import Formalized.P0117.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Unramified.Field
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# P0117: linear independence over algebraically closed fields

Let `F` be a field of transcendence degree two over the algebraically closed field `k`, and let `a`
be an embedding of `F` in an algebraically closed field `Ω` over `k`. It is *generic* over a
subfield `K` of `Ω` if `a(F)` and `K` are linearly disjoint over `k`. This file contains the facts
on fields without derivations that the proof of Theorem 1.3 of the paper on P0117 uses.

* `P0117.linearIndependent_of_algebraicIndependent`: let `A` be an algebraically closed field with
  extensions `N` and `L` in `Ω`, and let `L` be algebraic over `A(x)`, where the family `x` is
  algebraically independent over `N`. Then elements of `L` that are linearly independent over `A`
  are linearly independent over `N`. The reason is that the tensor product of `N` and `L` over `A`
  is a domain.
* `P0117.acl`: the algebraic closure of a subfield in `Ω`.
* `P0117.generic_of_transcendental`: if two elements of `F` have values that are algebraically
  independent over `K`, then the embedding is generic over `K`.
* `P0117.not_generic_inf`: let `K₁` and `K₂` be algebraically closed subfields of an algebraically
  closed field `N` that does not contain `a(F)`. If `a` is generic neither over `K₁` nor over `K₂`,
  then it is not generic over the intersection of `K₁` and `K₂`. The reason is that, up to a factor,
  there is only one minimal linear relation between values of `a` over `N`.
-/

@[expose] public section

open scoped TensorProduct

namespace P0117

section General

variable {A N L Ω ι κ : Type*} [Field A] [IsAlgClosed A] [Field N] [Field L] [Field Ω]
  [Algebra A N] [Algebra A L] [Algebra A Ω] [Algebra N Ω] [Algebra L Ω] [IsScalarTower A N Ω]
  [IsScalarTower A L Ω]

/-- Let `A` be an algebraically closed field with extensions `N` and `L` in `Ω`. If `L` is algebraic
over `A(x)`, where the family `x` is algebraically independent over `N`, then elements of `L` that
are linearly independent over `A` are linearly independent over `N`. -/
theorem linearIndependent_of_algebraicIndependent {x : ι → L}
    (hx : AlgebraicIndependent N fun i => algebraMap L Ω (x i))
    (hL : Algebra.IsAlgebraic (Algebra.adjoin A (Set.range x)) L) {v : κ → L}
    (hv : LinearIndependent A v) : LinearIndependent N fun i => algebraMap L Ω (v i) := by
  let m : N ⊗[A] L →ₐ[N] Ω := Algebra.TensorProduct.lift (Algebra.ofId N Ω)
    (IsScalarTower.toAlgHom A L Ω) fun _ _ => Commute.all _ _
  have hm (c : N) (l : L) : m (c ⊗ₜ l) = algebraMap N Ω c * algebraMap L Ω l := rfl
  let φ : MvPolynomial ι N →ₐ[N] N ⊗[A] L := MvPolynomial.aeval fun i => 1 ⊗ₜ x i
  have hmφ (p : MvPolynomial ι N) :
      m (φ p) = MvPolynomial.aeval (fun i => algebraMap L Ω (x i)) p := by
    rw [← AlgHom.comp_apply]
    congr 1
    ext i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hm, map_one, one_mul]
  let _ : Algebra (MvPolynomial ι N) (N ⊗[A] L) := φ.toRingHom.toAlgebra
  -- the ring `N ⊗ L` is algebraic over the ring of polynomials
  have hxA : AlgebraicIndependent A x := by
    have h1 : AlgebraicIndependent A fun i => algebraMap L Ω (x i) :=
      hx.restrictScalars (algebraMap A N).injective
    exact AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom A L Ω) h1
  have hR (l : L) : IsAlgebraic (MvPolynomial ι N) ((1 : N) ⊗ₜ[A] l) := by
    refine (hL.isAlgebraic l).ringHom_of_comp_eq
      ((MvPolynomial.map (algebraMap A N)).comp (hxA.aevalEquiv.symm : _ →+* MvPolynomial ι A))
      (Algebra.TensorProduct.includeRight : L →ₐ[A] N ⊗[A] L) ?_ ?_
    · exact (MvPolynomial.map_injective _ (algebraMap A N).injective).comp
        hxA.aevalEquiv.symm.injective
    · refine RingHom.ext fun r => ?_
      obtain ⟨p, rfl⟩ := hxA.aevalEquiv.surjective r
      change φ (MvPolynomial.map (algebraMap A N) (hxA.aevalEquiv.symm (hxA.aevalEquiv p))) =
        (Algebra.TensorProduct.includeRight : L →ₐ[A] N ⊗[A] L)
          (algebraMap (Algebra.adjoin A (Set.range x)) L (hxA.aevalEquiv p))
      rw [AlgEquiv.symm_apply_apply, hxA.algebraMap_aevalEquiv, MvPolynomial.aeval_map_algebraMap]
      exact (MvPolynomial.comp_aeval_apply x
        (Algebra.TensorProduct.includeRight : L →ₐ[A] N ⊗[A] L) p).symm
  have halg (z : N ⊗[A] L) : IsAlgebraic (MvPolynomial ι N) z := by
    induction z using TensorProduct.inductionOn with
    | tmul c l =>
      have h1 : c ⊗ₜ[A] l = algebraMap (MvPolynomial ι N) _ (MvPolynomial.C c) * (1 : N) ⊗ₜ l := by
        change _ = φ (MvPolynomial.C c) * _
        rw [MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rfl
      rw [h1]
      exact (isAlgebraic_algebraMap _).mul (hR l)
    | add y z hy hz => exact hy.add hz
  have hinj : Function.Injective m := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hne
    obtain ⟨r, hr, w, hw⟩ := (halg z).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hne)
    refine hr (hx.eq_zero_of_aeval_eq_zero r ?_)
    rw [← hmφ]
    change m (algebraMap _ _ r) = 0
    rw [hw, map_mul, hz, zero_mul]
  have h1 : LinearIndependent N fun i => (1 : N) ⊗ₜ[A] v i :=
    Module.Flat.linearIndependent_one_tmul hv
  have h2 := h1.map' m.toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  convert h2 using 2 with i
  simp [hm]

end General

/-! ### The algebraic closure of a subfield -/

section Closure

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {K L : IntermediateField k Ω}

/-- The algebraic closure in `Ω` of the subfield `K`. -/
def acl (K : IntermediateField k Ω) : IntermediateField k Ω :=
  (algebraicClosure K Ω).restrictScalars k

theorem mem_acl {x : Ω} : x ∈ acl K ↔ IsAlgebraic K x := mem_algebraicClosure_iff

theorem le_acl : K ≤ acl K := fun x hx => mem_acl.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : K))

theorem acl_le [IsAlgClosed L] (h : K ≤ L) : acl K ≤ L := fun x hx => by
  have h1 : IsAlgebraic L x := (mem_acl.1 hx).ringHom_of_comp_eq (IntermediateField.inclusion h)
    (RingHom.id Ω) (IntermediateField.inclusion h).injective rfl
  have h2 := mem_algebraicClosure_iff.2 h1
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure L Ω)] at h2
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 h2
  exact y.2

instance [IsAlgClosed Ω] : IsAlgClosed (acl K) :=
  (algebraicClosure.isAlgClosure K Ω).isAlgClosed

theorem acl_mono [IsAlgClosed Ω] (h : K ≤ L) : acl K ≤ acl L := acl_le (h.trans le_acl)

theorem acl_eq [IsAlgClosed K] : acl K = K := (acl_le le_rfl).antisymm le_acl

/-- The intersection of two algebraically closed subfields is algebraically closed. -/
theorem isAlgClosed_inf [IsAlgClosed Ω] [IsAlgClosed K] [IsAlgClosed L] :
    IsAlgClosed ↥(K ⊓ L) := by
  have h : acl (K ⊓ L) = K ⊓ L :=
    (le_inf (acl_le inf_le_left) (acl_le inf_le_right)).antisymm le_acl
  rw [← h]
  infer_instance

/-- The algebraic closure of a field that is closed under the derivation is closed under the
derivation. -/
theorem Stable.acl [CharZero k] {δ : Derivation k Ω Ω} (hK : Stable δ K) : Stable δ (acl K) := by
  let M := algebraicClosure K Ω
  have _ : IsScalarTower k M Ω := .of_algebraMap_eq fun _ => rfl
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have _ : Algebra.IsSeparable K M := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have _ : Algebra.FormallyUnramified K M := Algebra.FormallyUnramified.of_isSeparable _ _
  -- the derivation `δ`, as a map from `M` to the `M`-vector space `Ω / M`
  let d : Derivation k M (Ω ⧸ LinearMap.range (Algebra.linearMap M Ω)) :=
    (Submodule.mkQ (LinearMap.range (Algebra.linearMap M Ω))).compDer (δ.compAlgebraMap M)
  have hd : d = 0 := Derivation.eq_of_formallyUnramified (S := K) fun c =>
    (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨δ c, le_acl (hK c c.2)⟩, rfl⟩
  intro x hx
  have h1 : d ⟨x, hx⟩ = 0 := by rw [hd]; rfl
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
  exact (show (y : Ω) = δ x from hy) ▸ y.2

end Closure

/-! ### Generic embeddings -/

section Generic

variable {k F Ω : Type*} [Field k] [IsAlgClosed k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω]
  {a : F →ₐ[k] Ω}

/-- If coordinates of `F` have values that are algebraically independent over `K`, then the
embedding is generic over `K`. -/
theorem generic_of_algebraicIndependent {K : IntermediateField k Ω} {ι : Type*} {x : ι → F}
    (hx : AlgebraicIndependent K fun i => a (x i))
    (hF : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) F) : Generic a K := by
  let _ : Algebra F Ω := a.toRingHom.toAlgebra
  have _ : IsScalarTower k F Ω := .of_algebraMap_eq fun c => (a.commutes c).symm
  exact .of_basis (Module.Basis.ofVectorSpace k F)
    (linearIndependent_of_algebraicIndependent (L := F) hx hF
      (Module.Basis.ofVectorSpace k F).linearIndependent)

/-- An element is algebraic over the ring that is generated by a set if and only if this holds for
the images under an injective homomorphism. -/
theorem isAlgebraic_adjoin_image_iff {A L M : Type*} [CommRing A] [CommRing L] [CommRing M]
    [Algebra A L] [Algebra A M] (g : L →ₐ[A] M) (hg : Function.Injective g) (s : Set L) (l : L) :
    IsAlgebraic (Algebra.adjoin A (g '' s)) (g l) ↔ IsAlgebraic (Algebra.adjoin A s) l := by
  rw [← AlgHom.map_adjoin]
  exact isAlgebraic_ringHom_iff_of_comp_eq ((Algebra.adjoin A s).equivMapOfInjective g hg) g hg
    (RingHom.ext fun _ => rfl)

/-- Let the field `F` have transcendence degree two over `k`. If `a x` is transcendental over `K`,
and `a y` is transcendental over `K[a x]`, then the embedding `a` is generic over `K`. -/
theorem generic_of_transcendental (hF : Algebra.trdeg k F = 2) {K : IntermediateField k Ω} {x y : F}
    (hx : Transcendental K (a x)) (hy : Transcendental (Algebra.adjoin K {a x}) (a y)) :
    Generic a K := by
  let v : Option Unit → F := fun o => o.elim y fun _ => x
  have hv : AlgebraicIndependent K fun i => a (v i) := by
    have h1 : AlgebraicIndependent K fun _ : Unit => a x :=
      algebraicIndependent_unique_type_iff.2 hx
    have h2 := (h1.option_iff_transcendental (a y)).2 (by rwa [Set.range_const])
    convert h2 using 2 with o
    cases o <;> rfl
  have hv' : AlgebraicIndependent k v :=
    .of_comp a (hv.restrictScalars (algebraMap k K).injective)
  refine generic_of_algebraicIndependent hv ?_
  refine (hv'.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_).isAlgebraic
  rw [hF]
  simp

/-- Let `A ≤ N` be algebraically closed subfields, and let the field `F` have transcendence degree
two over `k`. Let the embedding `a` be not generic over `A`, and suppose that not all its values are
in `N`. Then values of `a` that are linearly independent over `A` are linearly independent over
`N`. -/
theorem linearIndependent_of_not_generic (hF : Algebra.trdeg k F = 2) {A N : IntermediateField k Ω}
    [IsAlgClosed A] [IsAlgClosed N] (hAN : A ≤ N) (hA : ¬ Generic a A) (hN : ¬ a.fieldRange ≤ N)
    {κ : Type*} {f : κ → F} (hf : LinearIndependent A fun i => a (f i)) :
    LinearIndependent N fun i => a (f i) := by
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := not_le_iff_exists_mem_notMem.1 hN
  change a x ∉ N at hx
  have hxN : Transcendental N (a x) := fun h => hx (acl_le le_rfl (mem_acl.2 h))
  let _ : Algebra A N := (IntermediateField.inclusion hAN).toRingHom.toAlgebra
  have _ : IsScalarTower A N Ω := .of_algebraMap_eq fun _ => rfl
  have hxA : Transcendental A (a x) := hxN.restrictScalars (algebraMap A N).injective
  -- all values are algebraic over `A(a x)`
  have hxy (y : F) : IsAlgebraic (Algebra.adjoin A {a x}) (a y) := by
    by_contra h
    exact hA (generic_of_transcendental hF hxA h)
  let E : IntermediateField A Ω := IntermediateField.adjoin A {a x}
  let L : IntermediateField A Ω := (algebraicClosure E Ω).restrictScalars A
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have hL (z : Ω) : z ∈ L ↔ IsAlgebraic (Algebra.adjoin A {a x}) z :=
    mem_algebraicClosure_iff.trans (IsFractionRing.isAlgebraic_iff _ E Ω).symm
  let x' : Unit → L := fun _ => ⟨a x, (hL _).2 (hxy x)⟩
  refine linearIndependent_of_algebraicIndependent (A := A) (N := N) (L := L) (x := x')
    (algebraicIndependent_unique_type_iff.2 hxN) ⟨fun z => ?_⟩
    (v := fun i => ⟨a (f i), (hL _).2 (hxy _)⟩) ?_
  · rw [← isAlgebraic_adjoin_image_iff L.val L.val.injective, Set.range_const,
      Set.image_singleton]
    exact (hL z).1 z.2
  · exact .of_comp L.val.toLinearMap hf

/-- If the embedding `a` is not generic over the algebraically closed fields `K₁` and `K₂`, and if
not all its values are in an algebraically closed field `N` that contains both, then it is not
generic over the intersection of `K₁` and `K₂`. -/
theorem not_generic_inf (hF : Algebra.trdeg k F = 2) {K₁ K₂ N : IntermediateField k Ω}
    [IsAlgClosed K₁] [IsAlgClosed K₂] [IsAlgClosed N] (h₁ : K₁ ≤ N) (h₂ : K₂ ≤ N)
    (hn₁ : ¬ Generic a K₁) (hn₂ : ¬ Generic a K₂) (hN : ¬ a.fieldRange ≤ N) :
    ¬ Generic a (K₁ ⊓ K₂) := by
  classical
  let b := Module.Basis.ofVectorSpace k F
  -- linear independence of finitely many values, without subtypes
  have key {K : IntermediateField k Ω} {s : Finset (Module.Basis.ofVectorSpaceIndex k F)}
      (h : LinearIndependent K fun i : s => a (b i)) {g : Module.Basis.ofVectorSpaceIndex k F → Ω}
      (hg : ∀ i ∈ s, g i ∈ K) (h0 : ∑ i ∈ s, g i * a (b i) = 0) : ∀ i ∈ s, g i = 0 := fun i hi => by
    have h1 := Fintype.linearIndependent_iff.1 h (fun i => ⟨g i, hg i i.2⟩) (by
      rw [← h0, ← Finset.sum_coe_sort s]
      rfl) ⟨i, hi⟩
    exact congrArg Subtype.val h1
  have key' {K : IntermediateField k Ω} {s : Finset (Module.Basis.ofVectorSpaceIndex k F)}
      (h : ¬ LinearIndependent K fun i : s => a (b i)) :
      ∃ g : Module.Basis.ofVectorSpaceIndex k F → Ω, (∀ i, g i ∈ K) ∧ (∃ i ∈ s, g i ≠ 0) ∧
        ∑ i ∈ s, g i * a (b i) = 0 := by
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h
    refine ⟨fun i => if hi : i ∈ s then g ⟨i, hi⟩ else 0, fun i => ?_, ⟨i, i.2, ?_⟩, ?_⟩
    · dsimp only
      split_ifs
      · exact (g _).2
      · exact zero_mem _
    · beta_reduce
      rw [dite_eq_left i.2]
      exact fun h0 => hi (Subtype.ext h0)
    · rw [← Finset.sum_coe_sort s]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hg
      beta_reduce
      rw [dite_eq_left i.2]
      rfl
  have hex : ∃ s : Finset (Module.Basis.ofVectorSpaceIndex k F),
      ¬ LinearIndependent K₁ fun i : s => a (b i) := by
    by_contra! h
    exact hn₁ (.of_basis b (linearIndependent_iff_linearIndepOn_finset.2 h))
  obtain ⟨s, hs, hmin⟩ := exists_minimal_of_wellFoundedLT _ hex
  obtain ⟨g, hg, ⟨i₀, hi₀, hgi₀⟩, hg0⟩ := key' hs
  have hN' : LinearIndependent N fun i : s.erase i₀ => a (b i) := by
    refine linearIndependent_of_not_generic hF h₁ hn₁ hN ?_
    by_contra h
    exact (Finset.notMem_erase i₀ s) (hmin h (Finset.erase_subset _ _) hi₀)
  have hs₂ : ¬ LinearIndependent K₂ fun i : s => a (b i) := fun h => hgi₀
    (key (linearIndependent_of_not_generic hF h₂ hn₂ hN h) (fun i _ => h₁ (hg i)) hg0 i₀ hi₀)
  obtain ⟨h, hh, ⟨i₁, hi₁, hhi₁⟩, hh0⟩ := key' hs₂
  have hhi₀ : h i₀ ≠ 0 := fun h0 => by
    rw [← Finset.add_sum_erase s _ hi₀, h0, zero_mul, zero_add] at hh0
    have h1 := key hN' (fun i _ => h₂ (hh i)) hh0 i₁
      (Finset.mem_erase.2 ⟨fun h1 => hhi₁ (h1 ▸ h0), hi₁⟩)
    exact hhi₁ h1
  -- the two relations are proportional
  have hprop : ∀ i ∈ s, (g i₀)⁻¹ * g i = (h i₀)⁻¹ * h i := by
    intro i hi
    by_cases hii : i = i₀
    · rw [hii, inv_mul_cancel₀ hgi₀, inv_mul_cancel₀ hhi₀]
    · refine sub_eq_zero.1 (key hN' (g := fun i => (g i₀)⁻¹ * g i - (h i₀)⁻¹ * h i)
        (fun i _ => sub_mem (h₁ (mul_mem (inv_mem (hg i₀)) (hg i)))
          (h₂ (mul_mem (inv_mem (hh i₀)) (hh i)))) ?_ i (Finset.mem_erase.2 ⟨hii, hi⟩))
      have h1 : ∑ i ∈ s, ((g i₀)⁻¹ * g i - (h i₀)⁻¹ * h i) * a (b i) = 0 := by
        simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hg0, hh0,
          mul_zero, sub_zero]
      rwa [← Finset.add_sum_erase s _ hi₀, inv_mul_cancel₀ hgi₀, inv_mul_cancel₀ hhi₀, sub_self,
        zero_mul, zero_add] at h1
  intro hgen
  have h2 : LinearIndependent ↥(K₁ ⊓ K₂) fun i : s => a (b i) :=
    (hgen.linearIndependent b.linearIndependent).comp _ Subtype.val_injective
  have h3 := key h2 (g := fun i => (g i₀)⁻¹ * g i) (fun i hi =>
    ⟨mul_mem (inv_mem (hg i₀)) (hg i), hprop i hi ▸ mul_mem (inv_mem (hh i₀)) (hh i)⟩) (by
      simp only [mul_assoc, ← Finset.mul_sum, hg0, mul_zero]) i₀ hi₀
  rw [inv_mul_cancel₀ hgi₀] at h3
  exact one_ne_zero h3

end Generic

end P0117
