module

public import Formalized.P0048.Separable
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.TensorProduct.Basic
import Formalized.P0048.OrderedAmalgam
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.Separable.GeometricallyReduced
import TauCeti.FieldTheory.Separable.Regular

/-!
# P0048: free amalgams and separable extensions

Let `E` be a field of characteristic `p`, let `F` be a regular extension of `E`, and let `M` be a
separable extension of `E`. Then `F ⊗ M` is a domain, and its field of fractions is a regular
extension of `M` and a separable extension of `F` (`P0048.exists_amalgam_one`). By induction one can
add several copies of `F` freely to an extension of `E`, along different embeddings of `E`
(`P0048.exists_amalgam_pow`).

The field of fractions is separable over `F` for the following reason. Let `x i` be finitely many
elements of `F` that are independent over the `p`-th powers in `F`, and let `c i` be elements of `F
⊗ M` with `∑ c i ^ p * x i = 0`. We write the `c i` as linear combinations of elements `1 ⊗ b j`
with coefficients in `F`, where the `b j` are linearly independent over `E`. Since `M` is separable
over `E`, the `p`-th powers of the `b j` are linearly independent over `E`, too. So we can compare
the coefficients, and it follows that all `c i` are zero
(`P0048.eq_zero_of_sum_pow_mul_tmul_eq_zero`).
-/

@[expose] public section

open TensorProduct

universe u

namespace P0048

section One

variable {E F M : Type*} [Field E] [Field F] [Field M] [Algebra E F] [Algebra E M] {p : ℕ}
  [hp : Fact p.Prime] [CharP E p]

/-- Let `M` be a separable extension of `E`. Elements of `F` that are independent over the `p`-th
powers in `F` are also independent over the `p`-th powers in the ring `F ⊗ M`. -/
theorem eq_zero_of_sum_pow_mul_tmul_eq_zero (hM : IsSeparableHom p (algebraMap E M)) {ι : Type*}
    [Fintype ι] {x : ι → F} (hx : LinearIndependentPow p x) {c : ι → F ⊗[E] M}
    (hc : ∑ i, c i ^ p * (x i ⊗ₜ[E] (1 : M)) = 0) (i : ι) : c i = 0 := by
  classical
  have hcharF : CharP F p := charP_of_injective_algebraMap (algebraMap E F).injective p
  have hred : Algebra.IsGeometricallyReduced E M := isSeparableHom_algebraMap_iff.1 hM
  let b := Module.Basis.ofVectorSpace E M
  let B := Algebra.TensorProduct.basis F b
  -- the `p`-th powers of the elements of the basis are independent over `F`
  have hpow : LinearIndependent F fun j => (1 : F) ⊗ₜ[E] (b j ^ p) := by
    have h₁ : LinearIndependent E fun j => b j ^ p := by
      have h₂ : LinearIndepOn E _root_.id (b '' Set.univ) :=
        (b.linearIndependent.linearIndepOn (s := Set.univ)).id_image
      exact linearIndepOn_univ_iff.1 (LinearIndepOn.comp_of_image
        (TauCeti.linearIndepOn_pow_of_isGeometricallyReduced p h₂) b.injective.injOn)
    exact Module.Flat.linearIndependent_one_tmul h₁
  have hchar : CharP (F ⊗[E] M) p :=
    charP_of_injective_algebraMap (algebraMap F (F ⊗[E] M)).injective p
  let T := Finset.univ.biUnion fun i => (B.repr (c i)).support
  have hT (i) : c i = ∑ j ∈ T, B.repr (c i) j • B j := by
    conv_lhs => rw [← B.linearCombination_repr (c i), Finsupp.linearCombination_apply]
    exact Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun i => (B.repr (c i)).support) (Finset.mem_univ i)) _ (by simp)
  have h₁ : ∑ j ∈ T, (∑ i, B.repr (c i) j ^ p * x i) • ((1 : F) ⊗ₜ[E] (b j ^ p)) = 0 := by
    rw [← hc]
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [hT i, sum_pow_char, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_pow, Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.tmul_pow, one_pow,
      smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_smul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h₂ := linearIndepOn_finset_iff.1 (hpow.linearIndepOn (s := (T : Set _))) _ h₁
  rw [hT i]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [hx (fun i => B.repr (c i) j) (h₂ j hj) i, zero_smul]

/-- Let `M` be a separable extension of `E`, and suppose that `F ⊗ M` is a domain. Then its field of
fractions is a separable extension of `F`. -/
theorem isSeparableHom_fractionRing_tensorProduct (hM : IsSeparableHom p (algebraMap E M))
    [IsDomain (F ⊗[E] M)] : IsSeparableHom p
      ((algebraMap (F ⊗[E] M) (FractionRing (F ⊗[E] M))).comp
        Algebra.TensorProduct.includeLeftRingHom) := by
  intro n x hx c hc i
  let Q := FractionRing (F ⊗[E] M)
  -- a common denominator
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (F ⊗[E] M)) c
  choose a ha using hd
  have hd0 : algebraMap (F ⊗[E] M) Q d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  have ha' (i) : algebraMap (F ⊗[E] M) Q (a i) = algebraMap (F ⊗[E] M) Q d * c i :=
    (ha i).trans (Algebra.smul_def _ _)
  have h₁ : ∑ i, a i ^ p * (x i ⊗ₜ[E] (1 : M)) = 0 := by
    refine IsFractionRing.injective (F ⊗[E] M) Q ?_
    rw [map_zero, map_sum, ← mul_zero (algebraMap (F ⊗[E] M) Q d ^ p), ← hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ha', mul_pow, mul_assoc]
    rfl
  have h₂ := ha' i
  rw [eq_zero_of_sum_pow_mul_tmul_eq_zero hM hx h₁ i, map_zero] at h₂
  exact (mul_eq_zero.1 h₂.symm).resolve_left hd0

end One

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower in
/-- **The free amalgam of a regular and a separable extension.** Let `F` be a regular extension of
`E`, and let `M` be a separable extension of `E`. Then there are a regular extension `M'` of `M` and
an embedding of `F` into `M'` over `E` such that `M'` is also a separable extension of `F`. -/
theorem exists_amalgam_one {E F M : Type u} [Field E] [Field F] [Field M] [Algebra E F]
    [Algebra E M] (p : ℕ) [Fact p.Prime] [CharP E p]
    (hF : IsDomain (F ⊗[E] AlgebraicClosure E)) (hM : IsSeparableHom p (algebraMap E M)) :
    ∃ (M' : Type u) (_ : Field M') (_ : Algebra M M') (f : F →+* M'),
      (∀ x, f (algebraMap E F x) = algebraMap M M' (algebraMap E M x)) ∧
        IsDomain (M' ⊗[M] AlgebraicClosure M) ∧ IsSeparableHom p f := by
  obtain ⟨hcl, hred⟩ :=
    (TauCeti.isDomain_tensorProduct_iff_of_isAlgClosed (AlgebraicClosure E)).1 hF
  have hdom : IsDomain (F ⊗[E] M) := TauCeti.isDomain_tensorProduct_of_isGeometricallyReduced hcl M
  refine ⟨FractionRing (F ⊗[E] M), inferInstance, inferInstance,
    (algebraMap (F ⊗[E] M) (FractionRing (F ⊗[E] M))).comp
      Algebra.TensorProduct.includeLeftRingHom, fun x => ?_,
    TauCeti.isDomain_tensorProduct_right_of_isFractionRing_tensorProduct (k := E) (F := F) hcl _,
    isSeparableHom_fractionRing_tensorProduct hM⟩
  rw [IsScalarTower.algebraMap_apply M (F ⊗[E] M) (FractionRing (F ⊗[E] M))]
  refine congrArg (algebraMap (F ⊗[E] M) (FractionRing (F ⊗[E] M))) ?_
  change (algebraMap E F x) ⊗ₜ[E] (1 : M) = (1 : F) ⊗ₜ[E] (algebraMap E M x)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

/-- **The free amalgam of several copies of a regular extension.** Let `F` be a regular extension of
`E`. Let `τ r`, for `r < k`, be embeddings of `E` into a field `L` such that `L` is separable over
the image. Then there are a regular extension `M` of `L` and embeddings of `F` into `M` that extend
the embeddings `τ r`, such that `M` is separable over the images of `F`. -/
theorem exists_amalgam_pow {E F L : Type u} [Field E] [Field F] [Field L] [Algebra E F] (p : ℕ)
    [Fact p.Prime] [CharP E p] (hF : IsDomain (F ⊗[E] AlgebraicClosure E)) (k : ℕ)
    (τ : Fin k → E →+* L) (hτ : ∀ r, IsSeparableHom p (τ r)) :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra L M) (f : Fin k → F →+* M),
      (∀ r x, f r (algebraMap E F x) = algebraMap L M (τ r x)) ∧
        IsDomain (M ⊗[L] AlgebraicClosure L) ∧ ∀ r, IsSeparableHom p (f r) := by
  induction k with
  | zero =>
    exact ⟨L, inferInstance, inferInstance, fun r => r.elim0, fun r => r.elim0,
      (Algebra.TensorProduct.lid L (AlgebraicClosure L)).toRingEquiv.toMulEquiv.isDomain _,
      fun r => r.elim0⟩
  | succ k ih =>
    obtain ⟨M, _, _, f, hf, hM, hfs⟩ := ih (fun r => τ r.castSucc) fun r => hτ _
    have hcharL : CharP L p := charP_of_injective_ringHom (τ (Fin.last k)).injective p
    have hcharM : CharP M p := charP_of_injective_algebraMap (algebraMap L M).injective p
    obtain ⟨hclM, hredM⟩ :=
      (TauCeti.isDomain_tensorProduct_iff_of_isAlgClosed (AlgebraicClosure L)).1 hM
    have hLM : IsSeparableHom p (algebraMap L M) := isSeparableHom_algebraMap_iff.2 hredM
    let : Algebra E M := ((algebraMap L M).comp (τ (Fin.last k))).toAlgebra
    obtain ⟨M', _, _, f', hf', hM', hf's⟩ := exists_amalgam_one (M := M) p hF (hLM.comp (hτ _))
    obtain ⟨hclM', hredM'⟩ :=
      (TauCeti.isDomain_tensorProduct_iff_of_isAlgClosed (AlgebraicClosure M)).1 hM'
    have hMM' : IsSeparableHom p (algebraMap M M') := isSeparableHom_algebraMap_iff.2 hredM'
    let : Algebra L M' := ((algebraMap M M').comp (algebraMap L M)).toAlgebra
    have : IsScalarTower L M M' := .of_algebraMap_eq fun _ => rfl
    have hred : Algebra.IsGeometricallyReduced L M' :=
      (isSeparableHom_algebraMap_iff (p := p)).1 (hMM'.comp hLM)
    refine ⟨M', inferInstance, inferInstance,
      Fin.snoc (fun r => (algebraMap M M').comp (f r)) f', fun r x => ?_,
      TauCeti.isDomain_tensorProduct_of_isGeometricallyReduced
        (isIntegrallyClosedIn_trans L M M' hclM hclM') _, fun r => ?_⟩
    · refine Fin.lastCases ?_ (fun r => ?_) r
      · rw [Fin.snoc_last]
        exact hf' x
      · rw [Fin.snoc_castSucc]
        exact congrArg (algebraMap M M') (hf r x)
    · refine Fin.lastCases ?_ (fun r => ?_) r
      · rw [Fin.snoc_last]
        exact hf's
      · rw [Fin.snoc_castSucc]
        exact hMM'.comp (hfs r)

end P0048
