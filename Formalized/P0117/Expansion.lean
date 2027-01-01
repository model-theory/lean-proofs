module

public import Formalized.P0117.GenericConstants
public import Formalized.P0117.SeriesConstants
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Free

/-!
# P0117: no new constants

Let `F` be a field over `k` with a derivation `D`, and let `a : F → Ω` be a solution of `D` in a
differential field `Ω`. Suppose that `D` has no nonconstant rational first integral, that is, its
constants are in `k`. Let `K` be a stable subfield of `Ω` over which `a` is generic. In general the
field `K(a)` can have constants that are not in `K`. This file proves that this does not happen if
`F` can be embedded in a field of Hahn series `k⟦Γ⟧` such that `D` becomes a derivation
`T₁ E₁ + T₂ E₂` of the form that is treated in `P0117.coeff_mem_constants`.

* `P0117.Expansion D W`: such an embedding.
* `P0117.Expansion.mem_of_const`: all constants of `K(a)` are in `K`.
* `P0117.Expansion.generic_adjoin_linear`: if `g` is a solution of a linear differential equation of
  order one over `K`, then `a` is generic over `K(g)`.

For the proof of the first theorem, both `K(a)` and `K⟦Γ⟧` are compared with the tensor product
`K ⊗ F`.
-/

@[expose] public section

open HahnSeries TensorProduct

namespace P0117

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω]
  {D : Derivation k F F} {δ : Derivation k Ω Ω} {a : F →ₐ[k] Ω} {K : IntermediateField k Ω}

/-- If `a` becomes generic over `N` after an embedding of `Ω`, then `a` is generic over the preimage
of `N`. -/
theorem Generic.comap {Ω' : Type*} [Field Ω'] [Algebra k Ω'] {f : Ω →ₐ[k] Ω'}
    {N : IntermediateField k Ω'} (h : Generic (f.comp a) N) : Generic a (N.comap f) := by
  refine .of_basis (Module.Basis.ofVectorSpace k F) ?_
  have hb := h.linearIndependent (Module.Basis.ofVectorSpace k F).linearIndependent
  rw [linearIndependent_iff'] at hb ⊢
  intro s x hx i hi
  have h1 := hb s (fun i => ⟨f (x i), (x i).2⟩) ?_ i hi
  · exact Subtype.ext (f.injective ((congrArg Subtype.val h1).trans (map_zero f).symm))
  · have h2 := congrArg f hx
    rw [map_sum, map_zero] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => (map_mul f _ _).symm

/-! ### The map from the tensor product to the differential field -/

/-- The map `K ⊗ F → A` is injective if a basis of `F` over `k` has linearly independent images over
`K`. -/
theorem injective_productLeftAlgHom {K A β : Type*} [Field K] [Algebra k K] [CommRing A]
    [Algebra k A] [Algebra K A] [IsScalarTower k K A] (φ : F →ₐ[k] A) (b : Module.Basis β k F)
    (h : LinearIndependent K fun i => φ (b i)) :
    Function.Injective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K A) φ) := by
  have h1 : (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K A) φ).toLinearMap =
      (Finsupp.linearCombination K fun i => φ (b i)) ∘ₗ
        (Algebra.TensorProduct.basis K b).repr.toLinearMap := by
    refine (Algebra.TensorProduct.basis K b).ext fun i => ?_
    simp
  have h2 : Function.Injective
      (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K A) φ).toLinearMap := by
    rw [h1]
    exact (show Function.Injective (Finsupp.linearCombination K fun i => φ (b i)) from h).comp
      (Algebra.TensorProduct.basis K b).repr.injective
  exact h2

/-- The map `K ⊗ F → Ω` that is given by the embedding `a`. -/
noncomputable def tensorEval (a : F →ₐ[k] Ω) (K : IntermediateField k Ω) : K ⊗[k] F →ₐ[K] Ω :=
  Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId K Ω) a

theorem tensorEval_tmul (c : K) (f : F) : tensorEval a K (c ⊗ₜ f) = c * a f := rfl

theorem tensorEval_injective (hg : Generic a K) : Function.Injective (tensorEval a K) :=
  injective_productLeftAlgHom a (Module.Basis.ofVectorSpace k F)
    (hg.linearIndependent (Module.Basis.ofVectorSpace k F).linearIndependent)

/-- Every element of the field `K(a)` is a quotient of two elements of the image of `K ⊗ F`. -/
theorem exists_tensorEval_mul_eq {g : Ω} (hg : g ∈ K ⊔ a.fieldRange) :
    ∃ P Q, tensorEval a K Q ≠ 0 ∧ g * tensorEval a K Q = tensorEval a K P := by
  have h1 : Algebra.adjoin k (K ∪ a.fieldRange : Set Ω) ≤
      ((tensorEval a K).restrictScalars k).range := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨f, rfl⟩)
    · exact ⟨⟨x, hx⟩ ⊗ₜ 1, (tensorEval_tmul _ _).trans (by rw [map_one, mul_one])⟩
    · exact ⟨1 ⊗ₜ f, (tensorEval_tmul _ _).trans (one_mul _)⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hg
  obtain ⟨P, rfl⟩ := h1 hx
  obtain ⟨Q, rfl⟩ := h1 hy
  by_cases hQ : tensorEval a K Q = 0
  · refine ⟨0, 1 ⊗ₜ 1, by rw [tensorEval_tmul, map_one, mul_one]; exact one_ne_zero, ?_⟩
    rw [map_zero]
    exact mul_eq_zero_of_left ((congrArg _ hQ).trans (div_zero _)) _
  · exact ⟨P, Q, hQ, div_mul_cancel₀ _ hQ⟩

theorem tensorEval_eq_sum {β : Type*} (b : Module.Basis β k F) (R : K ⊗[k] F) (s : Finset β)
    (hs : ((Algebra.TensorProduct.basis K b).repr R).support ⊆ s) :
    tensorEval a K R = ∑ i ∈ s, ((Algebra.TensorProduct.basis K b).repr R i : Ω) * a (b i) := by
  have h1 : R = ∑ i ∈ s, (Algebra.TensorProduct.basis K b).repr R i •
      Algebra.TensorProduct.basis K b i := by
    conv_lhs => rw [← (Algebra.TensorProduct.basis K b).linearCombination_repr R,
      Finsupp.linearCombination_apply]
    exact Finsupp.sum_of_support_subset _ hs _ fun _ _ => zero_smul _ _
  refine (congrArg (tensorEval a K) h1).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Algebra.TensorProduct.basis_apply, tensorEval_tmul, OneMemClass.coe_one, one_mul]
  rfl

/-- Let the constant `g` be the quotient of the images of two elements of `K ⊗ F` whose coordinates
are constants. If `a` is generic over the constants, then `g` is a quotient of two coordinates. -/
theorem mem_of_tensorEval_mul_eq (ha : Generic a (constants δ)) {β : Type*}
    (b : Module.Basis β k F) {g : Ω} (h0 : δ g = 0) {P Q : K ⊗[k] F} (hQ : Q ≠ 0)
    (h : g * tensorEval a K Q = tensorEval a K P)
    (hP : ∀ i, δ ((Algebra.TensorProduct.basis K b).repr P i : Ω) = 0)
    (hQ' : ∀ i, δ ((Algebra.TensorProduct.basis K b).repr Q i : Ω) = 0) : g ∈ K := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, p = (Algebra.TensorProduct.basis K b).repr P := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (Algebra.TensorProduct.basis K b).repr Q := ⟨_, rfl⟩
  have h1 := tensorEval_eq_sum (a := a) b P (p.support ∪ q.support)
    (hp ▸ Finset.subset_union_left)
  have h2 := tensorEval_eq_sum (a := a) b Q (p.support ∪ q.support)
    (hq ▸ Finset.subset_union_right)
  rw [← hp] at h1 hP
  rw [← hq] at h2 hQ'
  have hc : ∀ i, g * (q i : Ω) - (p i : Ω) ∈ constants δ := fun i =>
    sub_mem (mul_mem h0 (hQ' i)) (hP i)
  have h3 : ∑ i ∈ p.support ∪ q.support, (⟨_, hc i⟩ : constants δ) • a (b i) = 0 := by
    calc ∑ i ∈ p.support ∪ q.support, (⟨_, hc i⟩ : constants δ) • a (b i)
        = ∑ i ∈ p.support ∪ q.support, (g * ((q i : Ω) * a (b i)) - (p i : Ω) * a (b i)) :=
          Finset.sum_congr rfl fun i _ => by
            rw [← mul_assoc, ← sub_mul]
            rfl
      _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← h1, ← h2, h, sub_self]
  obtain ⟨i, hi⟩ : ∃ i, q i ≠ 0 := by
    by_contra! h4
    refine hQ ((Algebra.TensorProduct.basis K b).repr.injective ?_)
    rw [map_zero, ← hq]
    exact Finsupp.ext h4
  have h4 := congrArg Subtype.val (linearIndependent_iff'.1
    (ha.linearIndependent b.linearIndependent) _ _ h3 i
    (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 hi)))
  have h5 : (q i : Ω) ≠ 0 := fun h => hi (Subtype.ext h)
  rw [eq_div_of_mul_eq h5 (sub_eq_zero.1 h4)]
  exact div_mem (p i).2 (q i).2

theorem repr_rTensor {L β : Type*} [Field L] [Algebra k L] (b : Module.Basis β k F)
    (π : L →ₗ[k] L) (R : L ⊗[k] F) (i : β) :
    (Algebra.TensorProduct.basis L b).repr (π.rTensor F R) i =
      π ((Algebra.TensorProduct.basis L b).repr R i) := by
  induction R using TensorProduct.inductionOn with
  | tmul c f =>
    rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.basis_repr_tmul,
      Algebra.TensorProduct.basis_repr_tmul, smul_apply, smul_apply,
      Finsupp.mapRange_apply, smul_eq_mul, smul_eq_mul, mul_comm, ← Algebra.smul_def, mul_comm,
      ← Algebra.smul_def, map_smul]
  | add R S hR hS =>
    rw [map_add, map_add, add_apply, hR, hS, map_add, add_apply, map_add]

/-! ### Expansions in Hahn series -/

/-- An ordered abelian group `Γ` with two homomorphisms to `ℚ` and two elements that are dual to
them. The first homomorphism is monotone. The example that we use is `ℚ × ℚ` with the lexicographic
order. -/
structure Weights (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] where
  /-- The first weight. -/
  w₁ : Γ →+ ℚ
  /-- The second weight. -/
  w₂ : Γ →+ ℚ
  /-- The element of the weights `1` and `0`. -/
  e₁ : Γ
  /-- The element of the weights `0` and `1`. -/
  e₂ : Γ
  monotone_w₁ : Monotone w₁
  e₂_pos : 0 < e₂
  w₁_e₁ : w₁ e₁ = 1
  w₁_e₂ : w₁ e₂ = 0
  w₂_e₁ : w₂ e₁ = 0
  w₂_e₂ : w₂ e₂ = 1

variable {Γ : Type*} [CharZero k] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {W : Weights Γ}

/-- An embedding `ι` of the field `F` with the derivation `D` into the field `k⟦Γ⟧` with a
derivation `T₁ E₁ + T₂ E₂`, such that the theorem `P0117.coeff_mem_constants` applies. -/
structure Expansion (D : Derivation k F F) (W : Weights Γ) where
  /-- The embedding. -/
  ι : F →ₐ[k] k⟦Γ⟧
  /-- The first coefficient of the derivation. -/
  T₁ : k⟦Γ⟧
  /-- The second coefficient of the derivation. -/
  T₂ : k⟦Γ⟧
  /-- The leading exponent of `T₁`, with the opposite sign. -/
  e : Γ
  e_pos : 0 < e
  w₁_e : W.w₁ e = 0
  coeff_T₁ : ∀ γ < -e, T₁.coeff γ = 0
  coeff_T₁_ne : T₁.coeff (-e) ≠ 0
  coeff_T₂ : ∀ γ, W.w₁ γ < 1 → T₂.coeff γ = 0
  map_D : ∀ f, ι (D f) = T₁ * weight k k W.w₁ (ι f) + T₂ * weight k k W.w₂ (ι f)

namespace Expansion

section Field

variable (E : Expansion D W) (L : Type*) [Field L] [Algebra k L]

/-- The embedding of `F` into the field of series with coefficients in a larger field `L`. -/
noncomputable def series : F →ₐ[k] L⟦Γ⟧ := (mapAlgHom (Algebra.ofId k L)).comp E.ι

theorem series_apply (f : F) : E.series L f = (E.ι f).map (algebraMap k L) := by
  ext γ
  rw [map_coeff]
  exact coeff_mapAlgHom _ _ _

theorem coeff_series (f : F) (γ : Γ) :
    (E.series L f).coeff γ = algebraMap k L ((E.ι f).coeff γ) := by
  rw [series_apply, map_coeff]

theorem linearIndependent_series {β : Type*} {f : β → F} (hf : LinearIndependent k f) :
    LinearIndependent L fun i => E.series L (f i) := by
  have h : LinearIndependent k fun i => E.ι (f i) :=
    hf.map' E.ι.toLinearMap (LinearMap.ker_eq_bot.2 E.ι.injective)
  simpa only [series_apply] using linearIndependent_map (K := L) h

variable {L}
variable [CharZero L]

/-- The derivation of `L⟦Γ⟧` that extends the derivations of `L` and of `F`. -/
noncomputable def deriv (d : Derivation k L L) : Derivation k L⟦Γ⟧ L⟦Γ⟧ :=
  seriesDeriv d (E.T₁.map (algebraMap k L)) W.w₁ (E.T₂.map (algebraMap k L)) W.w₂

theorem deriv_C (d : Derivation k L L) (c : L) : E.deriv d (C c) = C (d c) := seriesDeriv_C ..

theorem deriv_series (d : Derivation k L L) (f : F) :
    E.deriv d (E.series L f) = E.series L (D f) := by
  have h0 : ∀ x : k⟦Γ⟧, x.map (algebraMap k L) = mapAlgHom (Algebra.ofId k L) x := fun x => by
    ext γ
    rw [map_coeff, coeff_mapAlgHom, Algebra.ofId_apply]
  have h1 : ∀ w : Γ →+ ℚ, weight k L w (E.series L f) =
      mapAlgHom (Algebra.ofId k L) (weight k k w (E.ι f)) := fun w => by
    ext γ
    rw [coeff_weight, coeff_series, coeff_mapAlgHom, coeff_weight, map_mul, Algebra.ofId_apply,
      Algebra.ofId_apply, map_ratCast]
  have h2 : coeffDerivation d (E.series L f) = 0 := by
    ext γ
    rw [coeff_coeffDerivation, coeff_series, d.map_algebraMap, coeff_zero]
  rw [deriv, seriesDeriv_apply, h1, h1, h2, zero_add, h0, h0, ← map_mul, ← map_mul, ← map_add,
    ← E.map_D]
  rfl

theorem coeff_mem_constants {d : Derivation k L L} {G : L⟦Γ⟧} (hG : E.deriv d G = 0) (γ : Γ) :
    G.coeff γ ∈ constants d := by
  refine P0117.coeff_mem_constants W.monotone_w₁ E.e_pos E.w₁_e (fun γ => ?_) (fun γ => ?_)
    (fun γ hγ => ?_) ?_ (fun γ hγ => ?_) hG γ
  · exact (constants d).algebraMap_mem _
  · exact (constants d).algebraMap_mem _
  · rw [map_coeff, E.coeff_T₁ γ hγ, map_zero]
  · rw [map_coeff]
    exact (map_ne_zero_iff _ (algebraMap k L).injective).2 E.coeff_T₁_ne
  · rw [map_coeff, E.coeff_T₂ γ hγ, map_zero]

end Field

end Expansion

namespace Expansion

variable (E : Expansion D W)

section

variable (L : Type*) [Field L] [Algebra k L]

/-- The map `L ⊗ F → L⟦Γ⟧` that is given by the embedding of `F` in the field of series. -/
noncomputable def tensorSeries : L ⊗[k] F →ₐ[L] L⟦Γ⟧ :=
  Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId L L⟦Γ⟧) (E.series L)

theorem tensorSeries_tmul (c : L) (f : F) :
    E.tensorSeries L (c ⊗ₜ f) = c • E.series L f := by
  rw [tensorSeries, Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
  rfl

theorem tensorSeries_injective : Function.Injective (E.tensorSeries L) :=
  injective_productLeftAlgHom _ (Module.Basis.ofVectorSpace k F)
    (E.linearIndependent_series L (Module.Basis.ofVectorSpace k F).linearIndependent)

variable {L}

theorem tensorSeries_rTensor (π : L →ₗ[k] L) (R : L ⊗[k] F) :
    E.tensorSeries L (π.rTensor F R) = (E.tensorSeries L R).map π := by
  induction R using TensorProduct.inductionOn with
  | tmul c f =>
    rw [LinearMap.rTensor_tmul, tensorSeries_tmul, tensorSeries_tmul]
    ext γ
    rw [map_coeff, coeff_smul, coeff_smul, E.coeff_series, smul_eq_mul, smul_eq_mul,
      mul_comm, ← Algebra.smul_def, mul_comm, ← Algebra.smul_def, map_smul]
  | add R S hR hS =>
    rw [map_add, map_add, hR, hS, map_add]
    ext γ
    rw [coeff_add, map_coeff, map_coeff, map_coeff, coeff_add, map_add]

/-- Let `C` be a subfield of `L`. If the quotient `G` of two elements of the image of `L ⊗ F` in the
field of series has coefficients in `C`, then it is a quotient of two elements with coordinates in
`C`. For the proof, apply a `C`-linear projection `L → C` to all coefficients. -/
theorem exists_coordinates_mem (C : IntermediateField k L) {G : L⟦Γ⟧} (hG : ∀ γ, G.coeff γ ∈ C)
    {P Q : L ⊗[k] F} (h : G * E.tensorSeries L Q = E.tensorSeries L P) (hQ : Q ≠ 0)
    {β : Type*} (b : Module.Basis β k F) :
    ∃ P₁ Q₁ : L ⊗[k] F, Q₁ ≠ 0 ∧ G * E.tensorSeries L Q₁ = E.tensorSeries L P₁ ∧
      (∀ i, (Algebra.TensorProduct.basis L b).repr P₁ i ∈ C) ∧
      ∀ i, (Algebra.TensorProduct.basis L b).repr Q₁ i ∈ C := by
  obtain ⟨γ, hγ⟩ : ∃ γ, (E.tensorSeries L Q).coeff γ ≠ 0 := by
    by_contra! h
    exact (map_ne_zero_iff _ (E.tensorSeries_injective L)).2 hQ (HahnSeries.ext (funext h))
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual C L, φ ((E.tensorSeries L Q).coeff γ) ≠ 0 := by
    by_contra! h
    exact hγ ((Module.forall_dual_apply_eq_zero_iff C _).1 h)
  let π : L →ₗ[k] L := C.val.toLinearMap ∘ₗ φ.restrictScalars k
  have hπ : ∀ x, π x ∈ C := fun x => (φ x).2
  have hπmul : ∀ c ∈ C, ∀ x, π (c * x) = c * π x := fun c hc x =>
    congrArg Subtype.val (φ.map_smul ⟨c, hc⟩ x)
  refine ⟨π.rTensor F P, π.rTensor F Q, fun h0 => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · have h1 := E.tensorSeries_rTensor π Q
    rw [h0, map_zero] at h1
    exact hφ (Subtype.ext (congrArg (fun x => x.coeff γ) h1).symm)
  · have hsupp : ((E.tensorSeries L Q).map π).support ⊆ (E.tensorSeries L Q).support :=
      fun γ hγ h0 => hγ (by rw [map_coeff, h0, map_zero])
    rw [tensorSeries_rTensor, tensorSeries_rTensor, ← h]
    refine (HahnSeries.ext (funext fun γ => ?_)).symm
    rw [map_coeff, coeff_mul, map_sum,
      coeff_mul_right' (E.tensorSeries L Q).isPWO_support hsupp]
    exact Finset.sum_congr rfl fun ij _ => hπmul _ (hG _) _
  · rw [repr_rTensor]
    exact hπ _
  · rw [repr_rTensor]
    exact hπ _

end

/-- The derivations of `Ω` and of `K⟦Γ⟧` come from the same map on `K ⊗ F`. -/
theorem exists_deriv [CharZero K] (ha : IsSolution D δ a) (hK : Stable δ K) (P : K ⊗[k] F) :
    ∃ P' : K ⊗[k] F, δ (tensorEval a K P) = tensorEval a K P' ∧
      E.deriv hK.deriv (E.tensorSeries K P) = E.tensorSeries K P' := by
  induction P using TensorProduct.inductionOn with
  | tmul c f =>
    refine ⟨hK.deriv c ⊗ₜ f + c ⊗ₜ D f, ?_, ?_⟩
    · rw [map_add, tensorEval_tmul, tensorEval_tmul, tensorEval_tmul, δ.leibniz, ha f,
        smul_eq_mul, smul_eq_mul, add_comm, mul_comm (a f)]
      rfl
    · rw [map_add, tensorSeries_tmul, tensorSeries_tmul, tensorSeries_tmul, Algebra.smul_def,
        Derivation.leibniz, E.deriv_series, smul_eq_mul, smul_eq_mul, add_comm,
        mul_comm (E.series K f), Algebra.smul_def, Algebra.smul_def]
      congr 2
      exact E.deriv_C hK.deriv c
  | add P Q hP hQ =>
    obtain ⟨P', h1, h2⟩ := hP
    obtain ⟨Q', h3, h4⟩ := hQ
    exact ⟨P' + Q', by rw [map_add, map_add, map_add, h1, h3],
      by rw [map_add, map_add, map_add, h2, h4]⟩

include E in
/-- **No new constants.** Let `D` be a derivation of `F` that has an expansion and no nonconstant
rational first integral. Let `a` be a solution of `D`, and let `K` be a stable field over which `a`
is generic. Then all constants of the field `K(a)` are in `K`. -/
theorem mem_of_const (hD : ∀ f, D f = 0 → f ∈ (algebraMap k F).range)
    (ha : IsSolution D δ a) (hK : Stable δ K) (hg : Generic a K) {g : Ω}
    (hgm : g ∈ K ⊔ a.fieldRange) (h0 : δ g = 0) : g ∈ K := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨P, Q, hQ, hgQ⟩ := exists_tensorEval_mul_eq hgm
  obtain ⟨P', hP'm, hP'J⟩ := E.exists_deriv ha hK P
  obtain ⟨Q', hQ'm, hQ'J⟩ := E.exists_deriv ha hK Q
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact hQ (map_zero _)
  have hJQ : E.tensorSeries K Q ≠ 0 := (map_ne_zero_iff _ (E.tensorSeries_injective K)).2 hQ0
  have h1 : P' * Q = P * Q' := by
    apply tensorEval_injective hg
    have h2 : tensorEval a K P' = g * tensorEval a K Q' := by
      rw [← hP'm, ← hQ'm, ← hgQ, δ.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
    rw [map_mul, map_mul, h2, ← hgQ]
    ring
  -- The corresponding series `G` is a constant, so its coefficients are constants.
  obtain ⟨G, hGQ⟩ : ∃ G, G * E.tensorSeries K Q = E.tensorSeries K P :=
    ⟨E.tensorSeries K P / E.tensorSeries K Q, div_mul_cancel₀ _ hJQ⟩
  have hG0 : E.deriv hK.deriv G = 0 := by
    have h2 := congrArg (E.deriv hK.deriv) hGQ
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hP'J, hQ'J] at h2
    have h3 : E.tensorSeries K P' * E.tensorSeries K Q =
        E.tensorSeries K P * E.tensorSeries K Q' := by rw [← map_mul, h1, map_mul]
    have h4 : (E.tensorSeries K Q * E.tensorSeries K Q) * E.deriv hK.deriv G = 0 := by
      linear_combination (E.tensorSeries K Q) * h2 + h3 - (E.tensorSeries K Q') * hGQ
    exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero hJQ hJQ)
  obtain ⟨P₁, Q₁, hQ₁, h5, hP₁', hQ₁'⟩ := E.exists_coordinates_mem (constants hK.deriv)
    (E.coeff_mem_constants hG0) hGQ hQ0 (Module.Basis.ofVectorSpace k F)
  refine mem_of_tensorEval_mul_eq (ha.generic_constants hD) (Module.Basis.ofVectorSpace k F) h0
    hQ₁ ?_ (fun i => congrArg Subtype.val (hP₁' i)) (fun i => congrArg Subtype.val (hQ₁' i))
  have h7 : Q * P₁ = P * Q₁ := E.tensorSeries_injective K (by
    rw [map_mul, map_mul, ← h5, ← hGQ]
    ring)
  have h8 := congrArg (tensorEval a K) h7
  rw [map_mul, map_mul, ← hgQ] at h8
  exact mul_left_cancel₀ hQ (by linear_combination -h8)

end Expansion

/-! ### Linear equations -/

/-- **Linear equations of order one.** Let `D`, `a` and `K` be as in `P0117.Expansion.mem_of_const`,
and let `g` be a solution of the equation `δ g = μ g + h` with `μ` and `h` in `K`. Then `a` is
generic over `K(g)`.

For the proof we go to the field `Ω⟦Γ⟧` with a derivation for which two monomials `X₀` and `X₁`
satisfy the equations `X₀' = μ X₀` and `X₁' = μ X₁ + h`. The solution `a` is generic over the field
of the series with coefficients in `K`. So it is generic over the field that is generated by these
series and the constants. This field contains `g`, because `(g - X₁) / X₀` is a constant. -/
theorem Expansion.generic_adjoin_linear (E : Expansion D W)
    (hD : ∀ f, D f = 0 → f ∈ (algebraMap k F).range) (ha : IsSolution D δ a) (hK : Stable δ K)
    (hg : Generic a K) {g μ h : Ω} (hμ : μ ∈ K) (hh : h ∈ K) (e : δ g = μ * g + h) :
    Generic a (K ⊔ IntermediateField.adjoin k {g}) := by
  classical
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  let c : Ω →ₐ[k] Ω⟦Γ⟧ := IsScalarTower.toAlgHom k Ω Ω⟦Γ⟧
  have hc : ∀ x, c x = C x := fun x => rfl
  let 𝔇 : Derivation k Ω⟦Γ⟧ Ω⟦Γ⟧ :=
    seriesDeriv δ (C μ) (W.w₁ + W.w₂) (single (-W.e₂) h) W.w₂
  have hDc : ∀ x, 𝔇 (C x) = C (δ x) := fun x => seriesDeriv_C ..
  -- The field of the series with coefficients in `K`.
  let K₂ : IntermediateField k Ω⟦Γ⟧ := (mapAlgHom K.val : K⟦Γ⟧ →ₐ[k] Ω⟦Γ⟧).fieldRange
  have hmem : ∀ x : Ω⟦Γ⟧, x ∈ K₂ ↔ ∀ γ, x.coeff γ ∈ K := fun x => by
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, rfl⟩ γ
      have h1 := coeff_mapAlgHom K.val y γ
      exact h1 ▸ (y.coeff γ).2
    · refine ⟨⟨fun γ => ⟨x.coeff γ, hx γ⟩,
        x.isPWO_support.mono fun γ hγ h0 => hγ (Subtype.ext h0)⟩, ?_⟩
      ext γ
      exact coeff_mapAlgHom K.val _ γ
  have hs : ∀ γ, ∀ y ∈ K, single γ y ∈ K₂ := fun γ y hy => (hmem _).2 fun γ' => by
    rw [coeff_single]
    split_ifs
    exacts [hy, zero_mem _]
  have hK₂ : Stable 𝔇 K₂ := fun x hx => by
    have hw : ∀ w : Γ →+ ℚ, weight k Ω w x ∈ K₂ := fun w => (hmem _).2 fun γ => by
      rw [coeff_weight]
      exact mul_mem (SubfieldClass.ratCast_mem _ _) ((hmem x).1 hx γ)
    have hδ : coeffDerivation δ x ∈ K₂ := (hmem _).2 fun γ => hK _ ((hmem x).1 hx γ)
    exact add_mem (add_mem hδ (mul_mem (hs 0 μ hμ) (hw _))) (mul_mem (hs _ h hh) (hw _))
  -- The solution `a`, seen in the larger field.
  have ha₂ : IsSolution D 𝔇 (c.comp a) := fun f => by
    change 𝔇 (C (a f)) = C (a (D f))
    rw [hDc, ha f]
  have hg₂ : Generic (c.comp a) K₂ := by
    refine .of_basis (Module.Basis.ofVectorSpace k F) ?_
    have hb := hg.linearIndependent (Module.Basis.ofVectorSpace k F).linearIndependent
    rw [linearIndependent_iff'] at hb ⊢
    intro s x hx i hi
    refine Subtype.ext (HahnSeries.ext (funext fun γ => ?_))
    have h1 := hb s (fun i => ⟨(x i : Ω⟦Γ⟧).coeff γ, (hmem _).1 (x i).2 γ⟩) ?_ i hi
    · exact congrArg Subtype.val h1
    · have h2 := congrArg (fun y : Ω⟦Γ⟧ => y.coeff γ) hx
      rw [coeff_sum, coeff_zero] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => (coeff_mul_single_zero (Γ := Γ)).symm
  have h1 := hg₂.sup_constants hK₂ ha₂ fun x hx hx0 => E.mem_of_const hD ha₂ hK₂ hg₂ hx hx0
  refine h1.comap.mono (sup_le (fun x hx => ?_) (IntermediateField.adjoin_le_iff.2 ?_))
  · exact (le_sup_left : K₂ ≤ K₂ ⊔ constants 𝔇) (hs 0 x hx)
  rintro x rfl
  -- The constant `(g - X₁) / X₀`.
  have hs𝔇 : ∀ γ, 𝔇 (single γ 1) =
      C (((W.w₁ γ : ℚ) + (W.w₂ γ : ℚ) : Ω) * μ) * single γ 1 +
        single (γ - W.e₂) (h * ((W.w₂ γ : ℚ) : Ω)) := fun γ => by
    change seriesDeriv δ (C μ) (W.w₁ + W.w₂) (single (-W.e₂) h) W.w₂ (single γ 1) = _
    rw [seriesDeriv_apply, coeffDerivation_single, weight_single, weight_single,
      δ.map_one_eq_zero, single_eq_zero, zero_add, C_apply, C_apply, single_mul_single,
      single_mul_single, single_mul_single, AddMonoidHom.add_apply, Rat.cast_add]
    congr 2
    · ring
    · rw [neg_add_eq_sub]
    · ring
  have hξ : 𝔇 ((C x - single W.e₂ 1) * single (-W.e₁) 1) = 0 := by
    have h2 : 𝔇 (single W.e₂ 1) = C μ * single W.e₂ 1 + C h := by
      rw [hs𝔇, W.w₁_e₂, W.w₂_e₂, sub_self]
      simp [C_apply]
    have h3 : 𝔇 (single (-W.e₁) 1) = - (C μ * single (-W.e₁) 1) := by
      rw [hs𝔇, map_neg, map_neg, W.w₁_e₁, W.w₂_e₁]
      simp
    rw [Derivation.leibniz, map_sub, hDc, h2, h3, e, map_add, map_mul, smul_eq_mul, smul_eq_mul]
    ring
  have hx : c x = (C x - single W.e₂ 1) * single (-W.e₁) 1 * single W.e₁ 1 + single W.e₂ 1 := by
    rw [mul_assoc, single_mul_single, neg_add_cancel, one_mul, single_zero_one, mul_one,
      sub_add_cancel]
    rfl
  change c x ∈ K₂ ⊔ constants 𝔇
  rw [hx]
  have hl : K₂ ≤ K₂ ⊔ constants 𝔇 := le_sup_left
  have hr : constants 𝔇 ≤ K₂ ⊔ constants 𝔇 := le_sup_right
  exact add_mem (mul_mem (hr hξ) (hl (hs _ 1 (one_mem _)))) (hl (hs _ 1 (one_mem _)))

end P0117
