module

public import Formalized.P0117.Expansion
public import Formalized.P0117.ZeroCurve.Induction
public import Formalized.P0117.ZeroCurve.Series
import Formalized.P0117.HahnClosed
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# P0117: the expansion along a curve of zeros, and the embedding of a solution

Let `D` be a vector field on a surface, that is, a derivation of a field `F` of transcendence degree
two over `k`.

* `P0117.ZeroExpansion`: an embedding of `F` in the field `k⟦Γ⟧⟦Γ⟧` of iterated series such that `D`
  multiplies the coefficient at `γ` by `w(γ) s ^ e`, where `s` is the variable of the field `k⟦Γ⟧`
  of the coefficients. We think of the other variable as an equation of a curve on which `D`
  vanishes, and of `s ^ e` as the eigenvalue of `D` in the direction transversal to this curve. The
  file `Formalized.P0117.ZeroCurve.NormalForm` shows that such an expansion exists if the eigenvalue
  is not constant.
* `P0117.exists_embedding`: let the solution `a` of `D` be generic over the differential field `B`.
  Then every differential field `E` between `B(a)` and its algebraic closure embeds over `B` in the
  field `H` of iterated series over `B` such that `a` goes to the expansion.
-/

@[expose] public section

open HahnSeries TensorProduct

namespace P0117

variable {k F Γ : Type*} [Field k] [CharZero k] [Field F] [Algebra k F] [AddCommGroup Γ]
  [LinearOrder Γ] [IsOrderedAddMonoid Γ] {D : Derivation k F F} {w : Γ →+ ℚ} {e : Γ}

variable (D w e) in
/-- **The expansion along a zero curve.** An embedding of `F` in the field of the iterated series
`k⟦Γ⟧⟦Γ⟧` such that `D` becomes the derivation that multiplies the coefficient at `γ` by
`w(γ) s ^ e`. Here `s` is the variable of the field `k⟦Γ⟧` of coefficients. -/
structure ZeroExpansion where
  /-- The embedding. -/
  hom : F →ₐ[k] k⟦Γ⟧⟦Γ⟧
  curveDeriv_hom (f : F) :
    curveDeriv (0 : Derivation k k⟦Γ⟧ k⟦Γ⟧) (single e 1) w (hom f) = hom (D f)
  /-- Some element of `F` has an order different from zero. -/
  exists_order_ne : ∃ f, f ≠ 0 ∧ (hom f).order ≠ 0

section Extension

variable {B : Type*} [Field B] [Algebra k B]

/-- The series of the elements of `F`, regarded as series over a larger field `B`. -/
noncomputable def ZeroExpansion.series (X : ZeroExpansion D w e) (B : Type*) [Field B]
    [Algebra k B] : F →ₐ[k] B⟦Γ⟧⟦Γ⟧ :=
  (mapAlgHom (mapAlgHom (Algebra.ofId k B))).comp X.hom

theorem ZeroExpansion.coeff_series (X : ZeroExpansion D w e) (f : F) (γ γ' : Γ) :
    ((X.series B f).coeff γ).coeff γ' = algebraMap k B (((X.hom f).coeff γ).coeff γ') := by
  rw [ZeroExpansion.series, AlgHom.comp_apply, coeff_mapAlgHom, coeff_mapAlgHom]
  rfl

theorem ZeroExpansion.curveDeriv_series [CharZero B] (X : ZeroExpansion D w e)
    (δ : Derivation k B B) (f : F) :
    curveDeriv (coeffDerivation δ) (single e 1) w (X.series B f) = X.series B (D f) := by
  ext γ γ'
  rw [X.coeff_series, ← X.curveDeriv_hom, coeff_curveDeriv, coeff_curveDeriv,
    zero_apply, zero_add, coeff_add, coeff_coeffDerivation, X.coeff_series,
    δ.map_algebraMap, zero_add]
  rw [coeff_single_mul_ratCast_mul, coeff_single_mul_ratCast_mul, X.coeff_series, map_mul,
    map_ratCast]

/-- Elements of `F` that are linearly independent over `k` have series that are linearly independent
over `B`. Here `B` consists of the constant series. -/
theorem ZeroExpansion.eq_zero_of_sum_eq_zero (X : ZeroExpansion D w e) {ι : Type*} {f : ι → F}
    (hf : LinearIndependent k f) (s : Finset ι) (g : ι → B)
    (h : ∑ i ∈ s, C (C (g i)) * X.series B (f i) = 0) : ∀ i ∈ s, g i = 0 := by
  have h1 : LinearIndependent k fun i => X.hom (f i) :=
    hf.map' X.hom.toLinearMap (LinearMap.ker_eq_bot.2 X.hom.injective)
  intro i hi
  rw [← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  refine linearIndependent_iff'.1 h1 s (fun i => φ (g i)) ?_ i hi
  ext γ γ'
  have h2 : ∑ i ∈ s, g i * algebraMap k B (((X.hom (f i)).coeff γ).coeff γ') = 0 := by
    have h3 := congrArg (fun z : B⟦Γ⟧⟦Γ⟧ => (z.coeff γ).coeff γ') h
    simpa only [coeff_sum, C_mul_eq_smul, coeff_smul, X.coeff_series, smul_eq_mul,
      coeff_zero] using h3
  rw [coeff_sum, coeff_sum, coeff_zero, coeff_zero, ← map_zero φ, ← h2, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_smul, coeff_smul, smul_eq_mul, mul_comm (g i), ← Algebra.smul_def, map_smul,
    smul_eq_mul, mul_comm]

end Extension

section Embedding

/-- Let the field `E` be algebraic over the image of the ring `T` under an injective homomorphism.
Every injective homomorphism from `T` to an algebraically closed field extends to `E`. -/
theorem exists_ringHom_comp_eq {T E H : Type*} [CommRing T] [IsDomain T] [Field E] [Field H]
    [IsAlgClosed H] {τ : T →+* E} (hτ : Function.Injective τ) {j : T →+* H}
    (hj : Function.Injective j)
    (halg : ∀ z : E, ∃ p : Polynomial T, p ≠ 0 ∧ p.eval₂ τ z = 0) :
    ∃ Φ : E →+* H, ∀ t, Φ (τ t) = j t := by
  let _ : Algebra T E := τ.toAlgebra
  let _ : Algebra T H := j.toAlgebra
  have _ : Module.IsTorsionFree T E := Module.isTorsionFree_iff_algebraMap_injective.2 hτ
  have _ : Module.IsTorsionFree T H := Module.isTorsionFree_iff_algebraMap_injective.2 hj
  have _ : Algebra.IsAlgebraic T E := ⟨fun z => halg z⟩
  let Φ₀ : E →ₐ[T] H := IsAlgClosed.lift
  exact ⟨Φ₀.toRingHom, Φ₀.commutes⟩

variable {Ω : Type*} [Field Ω] [Algebra k Ω] {δ : Derivation k Ω Ω} {a : F →ₐ[k] Ω}
  {B : IntermediateField k Ω}

omit [CharZero k] in
/-- An element that is algebraic over the field that is generated by `B` and the values of `a` is a
zero of a polynomial with coefficients in `B ⊗ F`. -/
theorem exists_eval₂_tensorEval_eq_zero (hg : Generic a B) {z : Ω}
    (hz : IsAlgebraic ↥(B ⊔ a.fieldRange) z) : ∃ p : Polynomial (B ⊗[k] F), p ≠ 0 ∧
      p.eval₂ (tensorEval a B).toRingHom z = 0 := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  obtain ⟨p, hp, hp0⟩ : IsAlgebraic (Algebra.adjoin k (B ∪ a.fieldRange : Set Ω)) z :=
    (IsFractionRing.isAlgebraic_iff _
      (IntermediateField.adjoin k (B ∪ a.fieldRange : Set Ω)) Ω).2 hz
  have h2 : Algebra.adjoin k (B ∪ a.fieldRange : Set Ω) ≤
      ((tensorEval a B).restrictScalars k).range := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨f, rfl⟩)
    · exact ⟨⟨x, hx⟩ ⊗ₜ 1, (tensorEval_tmul _ _).trans (by rw [map_one, mul_one])⟩
    · exact ⟨1 ⊗ₜ f, (tensorEval_tmul _ _).trans (one_mul _)⟩
  let e := AlgEquiv.ofInjective ((tensorEval a B).restrictScalars k) (tensorEval_injective hg)
  let σ : Algebra.adjoin k (B ∪ a.fieldRange : Set Ω) →ₐ[k] B ⊗[k] F :=
    (e.symm : _ →ₐ[k] B ⊗[k] F).comp (Subalgebra.inclusion h2)
  have hσ : Function.Injective σ := e.symm.injective.comp (Subalgebra.inclusion_injective h2)
  refine ⟨p.map σ.toRingHom, (Polynomial.map_ne_zero_iff hσ).2 hp, ?_⟩
  rw [Polynomial.eval₂_map, ← hp0]
  refine Polynomial.eval₂_congr (RingHom.ext fun r => ?_) rfl rfl
  exact congrArg Subtype.val (e.apply_symm_apply (Subalgebra.inclusion h2 r))

/-- Let the solution `a` be generic over the field `B`, and let `y` be a solution of `D` in an
algebraically closed differential field `H` that contains `B` and is such that values of `y` are
linearly independent over `B` if the elements of `F` are linearly independent over `k`. Let `E` be a
differential subfield of the algebraic closure of `B(a)` that contains `B` and the values of `a`.
Then `E` embeds in `H` over `B` such that `a` goes to `y`, and the embedding commutes with the
derivations. -/
theorem exists_embedding {H : Type*} [Field H] [Algebra k H] [Algebra B H] [IsScalarTower k B H]
    [IsAlgClosed H] {Δ : Derivation k H H} {y : F →ₐ[k] H}
    (hy : LinearIndependent B fun i => y (Module.Basis.ofVectorSpace k F i))
    (hyD : ∀ f, Δ (y f) = y (D f)) (hB : Stable δ B)
    (hΔ : ∀ b : B, Δ (algebraMap B H b) = algebraMap B H (hB.deriv b)) (ha : IsSolution D δ a)
    (hg : Generic a B) {E : Type*} [Field E] [Algebra k E] (ι : E →ₐ[k] Ω) {d : Derivation k E E}
    (hι : ∀ z, δ (ι z) = ι (d z)) (hBE : ∀ b : B, ∃ z, ι z = b) (haE : ∀ f, ∃ z, ι z = a f)
    (halg : ∀ z, IsAlgebraic ↥(B ⊔ a.fieldRange) (ι z)) :
    ∃ Φ : E →ₐ[k] H, (∀ z (b : B), ι z = b → Φ z = algebraMap B H b) ∧
      (∀ z f, ι z = a f → Φ z = y f) ∧ ∀ z, Δ (Φ z) = Φ (d z) := by
  let T := B ⊗[k] F
  let j : T →ₐ[B] H := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId B H) y
  have hj : Function.Injective j :=
    injective_productLeftAlgHom _ (Module.Basis.ofVectorSpace k F) hy
  have hτ : Function.Injective (tensorEval a B) := tensorEval_injective hg
  have hTE (t : T) : tensorEval a B t ∈ ι.fieldRange := by
    induction t using TensorProduct.inductionOn with
    | tmul b f => exact mul_mem (hBE b) (haE f)
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
  let τ : T →+* E := (AlgEquiv.ofInjectiveField ι).symm.toRingHom.comp
    ((tensorEval a B).toRingHom.codRestrict ι.fieldRange hTE)
  have hτι (t : T) : ι (τ t) = tensorEval a B t :=
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField ι).apply_symm_apply ⟨_, hTE t⟩)
  have hιi {s t : E} (h : ι s = ι t) : s = t := ι.injective h
  have hτ' : Function.Injective τ := fun s t h => hτ (by rw [← hτι, ← hτι, h])
  have _ : IsDomain T := hj.isDomain j.toRingHom
  have halg' (z : E) : ∃ p : Polynomial T, p ≠ 0 ∧ p.eval₂ τ z = 0 := by
    obtain ⟨p, hp, hp0⟩ := exists_eval₂_tensorEval_eq_zero hg (halg z)
    refine ⟨p, hp, ι.injective ?_⟩
    rw [map_zero, ← hp0]
    exact (Polynomial.hom_eval₂ p τ (ι : E →+* Ω) z).trans
      (Polynomial.eval₂_congr (RingHom.ext hτι) rfl rfl)
  obtain ⟨Φ₀, hΦ₀⟩ := exists_ringHom_comp_eq (T := T) hτ' (j := j.toRingHom) hj halg'
  let Φ : E →ₐ[k] H :=
    { Φ₀ with
      commutes' := fun c => by
        have h1 : algebraMap k E c = τ (algebraMap k T c) := hιi (by
          rw [hτι, ι.commutes]
          exact (((tensorEval a B).restrictScalars k).commutes c).symm)
        refine (congrArg Φ₀ h1).trans ((hΦ₀ _).trans ?_)
        exact (j.restrictScalars k).commutes c }
  have hΦ (t : T) : Φ (τ t) = j t := hΦ₀ t
  have hΦB (z : E) (b : B) (hz : ι z = b) : Φ z = algebraMap B H b := by
    have h1 : z = τ (b ⊗ₜ 1) := hιi (by
      rw [hτι, hz, tensorEval_tmul, map_one, mul_one])
    rw [h1, hΦ]
    change algebraMap B H b * y 1 = _
    rw [map_one, mul_one]
  have hΦa (z : E) (f : F) (hz : ι z = a f) : Φ z = y f := by
    have h1 : z = τ (1 ⊗ₜ f) := hιi (by
      rw [hτι, hz, tensorEval_tmul, OneMemClass.coe_one, one_mul])
    rw [h1, hΦ]
    change algebraMap B H 1 * y f = _
    rw [map_one, one_mul]
  refine ⟨Φ, hΦB, hΦa, fun z => ?_⟩
  refine (apply_algHom_eq_of_isAlgebraic Φ d Δ (S := Set.range τ) ⟨fun z => ?_⟩ ?_ z)
  · obtain ⟨p, hp, hp0⟩ := halg' z
    have hmem (t : T) : τ t ∈ IntermediateField.adjoin k (Set.range τ) :=
      IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩
    let τ₁ : T →+* IntermediateField.adjoin k (Set.range τ) := τ.codRestrict _ hmem
    have hτ₁ : Function.Injective τ₁ := fun s t h => hτ' (congrArg Subtype.val h)
    refine ⟨p.map τ₁, (Polynomial.map_ne_zero_iff hτ₁).2 hp, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hp0]
    exact Polynomial.eval₂_congr (RingHom.ext fun _ => rfl) rfl rfl
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul b f =>
      obtain ⟨z₁, hz₁⟩ := hBE b
      obtain ⟨z₂, hz₂⟩ := haE f
      have h1 : τ (b ⊗ₜ f) = z₁ * z₂ := hιi (by rw [hτι, tensorEval_tmul, map_mul, hz₁, hz₂])
      have h2 : Φ (d z₁) = algebraMap B H (hB.deriv b) := hΦB _ _ (by
        rw [← hι, hz₁]; rfl)
      have h3 : Φ (d z₂) = y (D f) := hΦa _ _ (by rw [← hι, hz₂, ha])
      rw [h1, map_mul, Δ.leibniz, d.leibniz, map_add, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, map_mul, map_mul, h2, h3, hΦB z₁ b hz₁, hΦa z₂ f hz₂, hyD, hΔ]
    | add s t hs ht => simp only [map_add, hs, ht]

end Embedding

end P0117
