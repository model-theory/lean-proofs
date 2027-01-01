module

public import Formalized.P0048.Hypersurface
public import Formalized.P0048.Separable
public import Mathlib.RingTheory.TensorProduct.Basic
import Formalized.P0048.PerfectClosure
import Formalized.P0048.RegularPoint
import Mathlib.FieldTheory.KummerPolynomial
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.Separable.Regular

/-!
# P0048: points that keep the independence over the `p`-th powers

Let `N` be a field of characteristic `p` that has points on hypersurfaces, and let `L` be a regular
extension of `N`. Then every finitely generated subalgebra of `L` has a homomorphism to `N` over
`N`. Suppose now that `N` has infinite degree over the field of its `p`-th powers. Then there is
such a homomorphism with an additional property: it maps the independent families in a given finite
set `S` to independent families, where independence is meant over the fields of the `p`-th powers
(`P0048.HasHypersurfacePoints.exists_algHom_linearIndependentPow`).

**The proof.**

1. Suppose first that the elements of `S` are linear combinations of elements `b j` of `N` whose
   coefficients are `p`-th powers in `L`. We may assume that the `b j` are independent over the
   `p`-th powers. Then a family in `S` is independent if and only if the vectors of the `p`-th roots
   of the coefficients are linearly independent over `L`. This is true if and only if these vectors
   have a dual family of vectors. So it is enough to take a homomorphism from a subalgebra that
   contains also the `p`-th roots of the coefficients and the dual families
   (`P0048.exists_algHom_of_forall_mem_span`).
2. Let `t` be an element of `S` that is not a linear combination of this kind. We choose an element
   `b` of `N` and pass to the extension `L₁ = L(y)` with `y ^ p = t - b`. Here `t = y ^ p + b` is a
   linear combination of this kind. The field `L₁` is a regular extension of `N`, too, because `t -
   b` does not belong to the field that `N` and the `p`-th powers of `L` generate. The families in
   `S` that are independent in `L` are independent in `L₁`, if `b` does not belong to the field that
   `S` and the `p`-th powers of `L` generate. There is such an element `b`, because this field has
   finite degree over the field of the `p`-th powers, and `N` has infinite degree
   (`P0048.exists_extension_mem_span`).
3. After finitely many steps of this kind we are in the first case.
-/

@[expose] public section

open TensorProduct

universe u

namespace P0048

section Adjoin

variable {L L₁ : Type*} [Field L] [Field L₁] [Algebra L L₁] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

/-- Let `F` be a subfield of `L` that contains all `p`-th powers, and let `z` be an element of `L`
that does not belong to `F`. Then the powers `1, z, …, z ^ (p - 1)` are independent over `F`. -/
theorem eq_zero_of_sum_mul_pow_eq_zero {F : Subfield L} (hF : ∀ u : L, u ^ p ∈ F) {z : L}
    (hz : z ∉ F) {a : Fin p → L} (ha : ∀ j, a j ∈ F) (h : ∑ j, a j * z ^ (j : ℕ) = 0) (j : Fin p) :
    a j = 0 := by
  -- the minimal polynomial of `z` over `F` is `X ^ p - z ^ p`
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C (⟨z ^ p, hF z⟩ : F)) := by
    refine irreducible_X_pow_sub_C_of_prime hp.out fun b hb => hz ?_
    have h₁ : (b : L) ^ p = z ^ p := congrArg Subtype.val hb
    have h₂ : (b : L) = z := frobenius_inj L p h₁
    exact h₂ ▸ b.2
  have hmin : Polynomial.X ^ p - Polynomial.C (⟨z ^ p, hF z⟩ : F) = minpoly F z := by
    refine minpoly.eq_of_irreducible_of_monic hirr ?_
      (Polynomial.monic_X_pow_sub_C _ hp.out.ne_zero)
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_self _
  have hdeg : (minpoly F z).natDegree = p := by rw [← hmin, Polynomial.natDegree_X_pow_sub_C]
  have hind := linearIndependent_pow (K := F) z
  rw [hdeg] at hind
  have h₁ := Fintype.linearIndependent_iff.1 hind (fun j => ⟨a j, ha j⟩) h j
  exact congrArg Subtype.val h₁

/-- Let `F` be a subfield of `L` that contains all `p`-th powers, and let `z` be an element of `L`
that does not belong to `F`. Let `L₁ = L(y)` with `y ^ p = z`. Then elements of `F` that are
independent over the `p`-th powers of elements of `L` are also independent over the `p`-th powers
of elements of `L₁`. -/
theorem LinearIndependentPow.map_of_pow_eq {F : Subfield L} (hF : ∀ u : L, u ^ p ∈ F) {z : L}
    (hz : z ∉ F) {y : L₁} (hy : y ^ p = algebraMap L L₁ z)
    (hL₁ : ∀ w : L₁, ∃ c : Fin p → L, w = ∑ j, algebraMap L L₁ (c j) * y ^ (j : ℕ))
    {ι : Type*} [Fintype ι] {x : ι → L} (hxF : ∀ i, x i ∈ F) (hx : LinearIndependentPow p x) :
    LinearIndependentPow p fun i => algebraMap L L₁ (x i) := by
  have hchar : CharP L₁ p := charP_of_injective_algebraMap (algebraMap L L₁).injective p
  intro c hc i
  choose a ha using fun i => hL₁ (c i)
  have h₁ (i) : c i ^ p = algebraMap L L₁ (∑ j, a i j ^ p * z ^ (j : ℕ)) := by
    rw [ha, sum_pow_char, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) p, pow_mul, hy, map_mul, map_pow, map_pow]
  have h₂ : ∑ j : Fin p, (∑ i, a i j ^ p * x i) * z ^ (j : ℕ) = 0 := by
    refine (algebraMap L L₁).injective ?_
    rw [map_zero, ← hc]
    simp only [h₁, ← map_mul, ← map_sum]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h₃ (j : Fin p) : ∑ i, a i j ^ p * x i = 0 :=
    eq_zero_of_sum_mul_pow_eq_zero hF hz
      (fun j => sum_mem fun i _ => mul_mem (hF _) (hxF i)) h₂ j
  rw [ha]
  exact Finset.sum_eq_zero fun j _ => by rw [hx _ (h₃ j) i, map_zero, zero_mul]

end Adjoin

/-! ### The elements of `N L ^ p` -/

section Base

/-- Finitely many independent vectors have a dual family of vectors. -/
theorem exists_dual {F ι κ : Type*} [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {c : ι → κ → F} (hc : LinearIndependent F c) :
    ∃ w : ι → κ → F, ∀ i i', ∑ j, c i j * w i' j = if i = i' then 1 else 0 := by
  have hinj : LinearMap.ker (Fintype.linearCombination F c) = ⊥ :=
    LinearMap.ker_eq_bot.2 hc.fintypeLinearCombination_injective
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  refine ⟨fun i' j => g (Pi.single j 1) i', fun i i' => ?_⟩
  have h₁ : g (c i) = Pi.single i 1 := by
    have h₂ := LinearMap.congr_fun hg (Pi.single i 1)
    rwa [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
      LinearMap.id_apply] at h₂
  have h₂ : c i = ∑ j, c i j • (Pi.single j 1 : κ → F) := pi_eq_sum_univ' (c i)
  have h₃ := congrFun (congrArg g h₂) i'
  rw [h₁, map_sum, Finset.sum_apply] at h₃
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at h₃
  rw [← h₃, Pi.single_apply]
  simp [eq_comm]

/-- If a family of vectors has a dual family, then it is independent. -/
theorem linearIndependent_of_dual {F ι κ : Type*} [Field F] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {c w : ι → κ → F} (h : ∀ i i', ∑ j, c i j * w i' j = if i = i' then 1 else 0) :
    LinearIndependent F c := by
  refine Fintype.linearIndependent_iff.2 fun g hg i' => ?_
  have h₁ : ∑ i, g i * ∑ j, c i j * w i' j = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h₂ := congrFun hg j
    rw [Finset.sum_apply] at h₂
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h₂
    rw [← zero_mul (w i' j), ← h₂, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simpa [h] using h₁

variable {N L : Type u} [Field N] [Field L] [Algebra N L] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

/-- **Points, first case.** Let `S` be a finite set of elements of `L` that are linear combinations
of elements of `N` whose coefficients are `p`-th powers in `L`. -/
theorem exists_algHom_of_forall_mem_span (hN : HasHypersurfacePoints N)
    (hL : IsDomain (L ⊗[N] AlgebraicClosure N)) [CharP L p] (S : Finset L)
    (hS : ∀ t ∈ S, t ∈ Submodule.span (frobenius L p).fieldRange (Set.range (algebraMap N L))) :
    ∃ h : Algebra.adjoin N (S : Set L) →ₐ[N] N,
      ∀ n (x : Fin n → Algebra.adjoin N (S : Set L)), (∀ i, (x i : L) ∈ S) →
        LinearIndependentPow p (fun i => (x i : L)) → LinearIndependentPow p fun i => h (x i) := by
  classical
  obtain ⟨m, β, hβ, hβi, c, hc⟩ := exists_eq_sum_pow_mul (x := fun t : S => (t : L))
    fun t => hS t t.2
  choose b hb using hβ
  have hbi : LinearIndependentPow p b := by
    refine .of_map (algebraMap N L) ?_
    simpa only [hb] using hβi
  -- the dual families of the independent families in `S`
  let T := Σ k : Fin (S.card + 1), (Fin k → S)
  have hw (τ : T) : ∃ w : Fin τ.1 → Fin m → L, LinearIndependent L (fun i => c (τ.2 i)) →
      ∀ i i', ∑ j, c (τ.2 i) j * w i' j = if i = i' then 1 else 0 := by
    by_cases h : LinearIndependent L fun i => c (τ.2 i)
    · obtain ⟨w, hw⟩ := exists_dual h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose w hw using hw
  let S₁ : Finset L := Finset.univ.image fun q : S × Fin m => c q.1 q.2
  let S₂ : Finset L := Finset.univ.image fun q : Σ τ : T, Fin τ.1 × Fin m => w q.1 q.2.1 q.2.2
  obtain ⟨h⟩ := hN.exists_algHom_of_isDomain hL
    (fun R _ _ hR _ => (not_isRealClosed_of_charP (K := N) p hR).elim) (S ∪ (S₁ ∪ S₂))
  have hS₁ (t : S) (j : Fin m) : c t j ∈ Algebra.adjoin N ((S ∪ (S₁ ∪ S₂) : Finset L) : Set L) :=
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨(t, j), Finset.mem_univ _, rfl⟩))))
  have hS₂ (τ : T) (i : Fin τ.1) (j : Fin m) :
      w τ i j ∈ Algebra.adjoin N ((S ∪ (S₁ ∪ S₂) : Finset L) : Set L) :=
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨⟨τ, i, j⟩, Finset.mem_univ _, rfl⟩))))
  have hle : Algebra.adjoin N (S : Set L) ≤
      Algebra.adjoin N ((S ∪ (S₁ ∪ S₂) : Finset L) : Set L) :=
    Algebra.adjoin_mono (Finset.coe_subset.2 Finset.subset_union_left)
  refine ⟨h.comp (Subalgebra.inclusion hle), fun n x hxS hx => ?_⟩
  -- the family `x` belongs to one of the finitely many families
  have hinj : Function.Injective fun i => (⟨x i, hxS i⟩ : S) := fun i i' hii => by
    have h₁ : (x i : L) = x i' := congrArg (Subtype.val : S → L) hii
    exact (linearIndependentPow_iff.1 hx).injective h₁
  have hn : n ≤ S.card := by
    simpa using Fintype.card_le_of_injective _ hinj
  let τ : T := ⟨⟨n, Nat.lt_succ_of_le hn⟩, fun i => ⟨x i, hxS i⟩⟩
  have hrows : LinearIndependent L fun i : Fin n => c ⟨x i, hxS i⟩ :=
    (linearIndependentPow_iff_of_eq_sum hβi fun i => hc ⟨x i, hxS i⟩).1 hx
  have hdual := hw τ hrows
  refine (linearIndependentPow_iff_of_eq_sum hbi
    (c := fun i j => h ⟨c ⟨x i, hxS i⟩ j, hS₁ _ _⟩) fun i => ?_).2
      (linearIndependent_of_dual (w := fun i' j => h ⟨w τ i' j, hS₂ τ i' j⟩) fun i i' => ?_)
  · have h₁ : Subalgebra.inclusion hle (x i) = ∑ j, (⟨c ⟨x i, hxS i⟩ j, hS₁ _ _⟩ :
        Algebra.adjoin N ((S ∪ (S₁ ∪ S₂) : Finset L) : Set L)) ^ p * algebraMap N _ (b j) := by
      refine Subtype.ext ((hc ⟨x i, hxS i⟩).trans ?_)
      rw [AddSubmonoidClass.coe_finsetSum]
      exact Finset.sum_congr rfl fun j _ => by rw [← hb]; rfl
    change h (Subalgebra.inclusion hle (x i)) = _
    rw [h₁, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, h.commutes]; rfl
  · rw [← map_one h, ← map_zero h, ← apply_ite h]
    simp only [← map_mul, ← map_sum]
    refine congrArg h (Subtype.ext ?_)
    rw [AddSubmonoidClass.coe_finsetSum]
    refine (hdual i i').trans ?_
    split_ifs <;> rfl

end Base

/-! ### Adjoining a `p`-th root -/

section Extension

variable {L : Type u} [Field L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

/-- The field that a set `S` generates over the field of the `p`-th powers. -/
def powAdjoin (p : ℕ) [Fact p.Prime] [CharP L p] (S : Set L) : Subfield L :=
  (IntermediateField.adjoin (frobenius L p).fieldRange S).toSubfield

/-- This field contains the `p`-th powers. -/
theorem pow_mem_powAdjoin (S : Set L) (u : L) : u ^ p ∈ powAdjoin p S :=
  (IntermediateField.adjoin (frobenius L p).fieldRange S).algebraMap_mem ⟨u ^ p, u, rfl⟩

/-- This field contains `S`. -/
theorem subset_powAdjoin (S : Set L) : S ⊆ powAdjoin p S :=
  IntermediateField.subset_adjoin _ S

/-- Every field is algebraic over the field of its `p`-th powers. -/
theorem isIntegral_frobenius (x : L) : IsIntegral (frobenius L p).fieldRange x :=
  .of_pow hp.out.pos (isIntegral_algebraMap (x := (⟨x ^ p, x, rfl⟩ : (frobenius L p).fieldRange)))

/-- The elements of the field that the image of `N` generates over the `p`-th powers are linear
combinations of elements of `N`. -/
theorem mem_span_of_mem_powAdjoin {N : Type*} [Field N] [Algebra N L] {x : L}
    (hx : x ∈ powAdjoin p (Set.range (algebraMap N L))) :
    x ∈ Submodule.span (frobenius L p).fieldRange (Set.range (algebraMap N L)) := by
  have h₁ : x ∈ (IntermediateField.adjoin (frobenius L p).fieldRange
      (Set.range (algebraMap N L))).toSubalgebra := hx
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ =>
    (isIntegral_frobenius x).isAlgebraic, ← Subalgebra.mem_toSubmodule,
    Algebra.adjoin_eq_span] at h₁
  have h₂ : (Submonoid.closure (Set.range (algebraMap N L)) : Set L) = Set.range (algebraMap N L) :=
    congrArg SetLike.coe (Submonoid.closure_eq (MonoidHom.mrange (algebraMap N L : N →* L)))
  rwa [h₂] at h₁

/-- Let `N` have infinite degree over the field of its `p`-th powers, and let `L` be a separable
extension of `N`. Then no finite set generates a field over the `p`-th powers that contains `N`. -/
theorem exists_notMem_powAdjoin {N : Type*} [Field N] [Algebra N L]
    (hsep : IsSeparableHom p (algebraMap N L))
    (hinf : ∀ n, ∃ x : Fin n → N, LinearIndependentPow p x) (S : Finset L) :
    ∃ b : N, algebraMap N L b ∉ powAdjoin p (S : Set L) := by
  by_contra! h
  let M := IntermediateField.adjoin (frobenius L p).fieldRange (S : Set L)
  have : FiniteDimensional (frobenius L p).fieldRange M :=
    IntermediateField.finiteDimensional_adjoin fun x _ => isIntegral_frobenius x
  obtain ⟨x, hx⟩ := hinf (Module.finrank (frobenius L p).fieldRange M + 1)
  have h₁ := linearIndependentPow_iff.1 (hsep _ x hx)
  have h₂ : LinearIndependent (frobenius L p).fieldRange
      fun i => (⟨algebraMap N L (x i), h (x i)⟩ : M) :=
    LinearIndependent.of_comp M.val.toLinearMap h₁
  have h₃ := h₂.fintype_card_le_finrank
  rw [Fintype.card_fin] at h₃
  omega

/-- **Adjoining a `p`-th root.** Let `N` have infinite degree over the field of its `p`-th powers,
let `L` be a regular extension of `N`, and let `t` be an element of the finite subset `S` of `L`. If
`t` is not a linear combination of elements of `N` whose coefficients are `p`-th powers in `L`, then
there is a regular extension `L₁` of `N` that contains `L`, in which `t` is such a linear
combination, and in which all families in `S` that are independent over the `p`-th powers in `L` are
independent over the `p`-th powers in `L₁`. -/
theorem exists_extension_mem_span {N : Type u} [Field N] [CharP N p] [Algebra N L]
    (hL : IsDomain (L ⊗[N] AlgebraicClosure N))
    (hinf : ∀ n, ∃ x : Fin n → N, LinearIndependentPow p x) {S : Finset L} {t : L} (htS : t ∈ S)
    (ht : t ∉ powAdjoin p (Set.range (algebraMap N L))) :
    ∃ (L₁ : Type u) (_ : Field L₁) (_ : CharP L₁ p) (_ : Algebra N L₁) (i : L →ₐ[N] L₁),
      IsDomain (L₁ ⊗[N] AlgebraicClosure N) ∧
        i t ∈ powAdjoin p (Set.range (algebraMap N L₁)) ∧
        ∀ n (x : Fin n → L), (∀ j, x j ∈ S) → LinearIndependentPow p x →
          LinearIndependentPow p fun j => i (x j) := by
  obtain ⟨hcl, hred⟩ :=
    (TauCeti.isDomain_tensorProduct_iff_of_isAlgClosed (AlgebraicClosure N)).1 hL
  have hsep : IsSeparableHom p (algebraMap N L) := isSeparableHom_algebraMap_iff.2 hred
  obtain ⟨b, hb⟩ := exists_notMem_powAdjoin hsep hinf S
  let z : L := t - algebraMap N L b
  have hz₁ : z ∉ powAdjoin p (Set.range (algebraMap N L)) := fun h => ht (by
    have := add_mem h (subset_powAdjoin (p := p) _ ⟨b, rfl⟩)
    rwa [sub_add_cancel] at this)
  have hz₂ : z ∉ powAdjoin p (S : Set L) := fun h => hb (by
    have := sub_mem (subset_powAdjoin (p := p) (S : Set L) htS) h
    rwa [sub_sub_cancel] at this)
  let f : Polynomial L := Polynomial.X ^ p - Polynomial.C z
  have hirr : Fact (Irreducible f) := ⟨irreducible_X_pow_sub_C_of_prime hp.out fun c hc =>
    hz₁ (hc ▸ pow_mem_powAdjoin _ c)⟩
  have hmonic : f.Monic := Polynomial.monic_X_pow_sub_C z hp.out.ne_zero
  let L₁ := AdjoinRoot f
  have hchar : CharP L₁ p := charP_of_injective_algebraMap (algebraMap L L₁).injective p
  let y : L₁ := AdjoinRoot.root f
  have hy : y ^ p = algebraMap L L₁ z := by
    have h₁ : Polynomial.eval₂ (AdjoinRoot.of f) y (Polynomial.X ^ p - Polynomial.C z) = 0 :=
      AdjoinRoot.eval₂_root f
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h₁
    exact sub_eq_zero.1 h₁
  have hL₁ (w : L₁) : ∃ c : Fin p → L, w = ∑ j, algebraMap L L₁ (c j) * y ^ (j : ℕ) := by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective w
    have hlt : (g %ₘ f).natDegree < p := by
      have h₁ := Polynomial.natDegree_modByMonic_lt g hmonic fun h => by
        have h₂ : f.natDegree = p := Polynomial.natDegree_X_pow_sub_C z
        rw [h, Polynomial.natDegree_one] at h₂
        exact hp.out.ne_zero h₂.symm
      rwa [show f.natDegree = p from Polynomial.natDegree_X_pow_sub_C z] at h₁
    refine ⟨fun j => (g %ₘ f).coeff j, ?_⟩
    have h₁ : AdjoinRoot.mk f g = AdjoinRoot.mk f (g %ₘ f) := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div g f]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [h₁]
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (g %ₘ f) hlt]
    rw [map_sum, Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
      rfl
  have hsep₁ : IsSeparableHom p (algebraMap N L₁) := fun n x hx =>
    (hsep n x hx).map_of_pow_eq (pow_mem_powAdjoin _) hz₁ hy hL₁ fun j =>
      subset_powAdjoin _ ⟨x j, rfl⟩
  have hcl₁ : IsIntegrallyClosedIn N L₁ := by
    refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap N L₁).injective, fun {α} hα => ?_⟩
    -- the power `α ^ p` belongs to `L`, so it belongs to `N`
    obtain ⟨l, hl⟩ : ∃ l : L, algebraMap L L₁ l = α ^ p := by
      obtain ⟨c, hc⟩ := hL₁ α
      refine ⟨∑ j, c j ^ p * z ^ (j : ℕ), ?_⟩
      rw [hc, sum_pow_char, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) p, pow_mul, hy, map_mul, map_pow, map_pow]
    obtain ⟨m, hm⟩ := (isIntegrallyClosedIn_iff.1 hcl).2 (x := l) (by
      refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom N L L₁)
        (algebraMap L L₁).injective).1 ?_
      change IsIntegral N (algebraMap L L₁ l)
      rw [hl]
      exact hα.pow p)
    have hmα : algebraMap N L₁ m = α ^ p := by
      rw [IsScalarTower.algebraMap_apply N L L₁, hm, hl]
    -- if `m` is not a `p`-th power in `N`, then `1` and `m` are independent
    by_contra! hno
    have hind : LinearIndependentPow p ![1, m] := by
      intro c hc
      rw [Fin.sum_univ_two] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hc
      have h₁ : c 1 = 0 := by
        by_contra h₁
        refine hno (-(c 0 / c 1)) (frobenius_inj L₁ p ?_)
        have h₂ : (-(c 0 / c 1)) ^ p = m := by
          have h₃ : (-(c 0 / c 1)) ^ p = -(c 0 / c 1) ^ p := map_neg (frobenius N p) _
          rw [h₃, div_pow]
          field_simp
          linear_combination -hc
        change algebraMap N L₁ (-(c 0 / c 1)) ^ p = α ^ p
        rw [← map_pow, h₂, hmα]
      have h₂ : c 0 = 0 := by
        rw [h₁, zero_pow hp.out.ne_zero, zero_mul, add_zero] at hc
        exact eq_zero_of_pow_eq_zero hc
      exact Fin.forall_fin_two.2 ⟨h₂, h₁⟩
    have h₁ := hsep₁ 2 _ hind ![α, -1] (by
      have h₂ : (-1 : L₁) ^ p = -1 := (map_neg (frobenius L₁ p) 1).trans (by rw [map_one])
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, mul_one, hmα, h₂]
      ring) 1
    exact one_ne_zero (neg_eq_zero.1 h₁)
  have hred₁ : Algebra.IsGeometricallyReduced N L₁ := isSeparableHom_algebraMap_iff.1 hsep₁
  refine ⟨L₁, inferInstance, hchar, inferInstance, IsScalarTower.toAlgHom N L L₁,
    TauCeti.isDomain_tensorProduct_of_isGeometricallyReduced hcl₁ _, ?_, fun n x hxS hx =>
      hx.map_of_pow_eq (pow_mem_powAdjoin _) hz₂ hy hL₁ fun j => subset_powAdjoin _ (hxS j)⟩
  have h₁ : algebraMap L L₁ t = y ^ p + algebraMap N L₁ b := by
    rw [hy, IsScalarTower.algebraMap_apply N L L₁, ← map_add, sub_add_cancel]
  change algebraMap L L₁ t ∈ _
  rw [h₁]
  exact add_mem (pow_mem_powAdjoin _ y) (subset_powAdjoin _ ⟨b, rfl⟩)

end Extension

/-! ### The theorem -/

/-- **Points that keep the independence over the `p`-th powers.** Let `N` be a field of
characteristic `p` that has points on hypersurfaces and infinite degree over the field of its `p`-th
powers. Let `L` be a regular extension of `N`, and let `S` be a finite subset of `L`. Then there is
a homomorphism `h` over `N` from the subalgebra that `S` generates to `N` such that `h` maps every
family of elements of `S` that is independent over the `p`-th powers in `L` to a family that is
independent over the `p`-th powers in `N`. -/
theorem HasHypersurfacePoints.exists_algHom_linearIndependentPow {N L : Type u} [Field N] [Field L]
    [Algebra N L] (p : ℕ) [Fact p.Prime] [CharP N p] (hN : HasHypersurfacePoints N)
    (hL : IsDomain (L ⊗[N] AlgebraicClosure N))
    (hinf : ∀ n, ∃ x : Fin n → N, LinearIndependentPow p x) (S : Finset L) :
    ∃ h : Algebra.adjoin N (S : Set L) →ₐ[N] N,
      ∀ n (x : Fin n → Algebra.adjoin N (S : Set L)), (∀ i, (x i : L) ∈ S) →
        LinearIndependentPow p (fun i => (x i : L)) → LinearIndependentPow p fun i => h (x i) := by
  classical
  have hchar : CharP L p := charP_of_injective_algebraMap (algebraMap N L).injective p
  -- induction on the number of the elements of `S` that are not yet of the form of the first case
  obtain ⟨m, hm⟩ : ∃ m, (S.filter (· ∉ powAdjoin p (Set.range (algebraMap N L)))).card = m :=
    ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing L with
  | _ m ih =>
    by_cases hS : ∀ t ∈ S, t ∈ powAdjoin p (Set.range (algebraMap N L))
    · exact exists_algHom_of_forall_mem_span hN hL S fun t ht => mem_span_of_mem_powAdjoin (hS t ht)
    · push Not at hS
      obtain ⟨t, htS, ht⟩ := hS
      obtain ⟨L₁, _, hchar₁, _, i, hL₁, hit, hind⟩ := exists_extension_mem_span hL hinf htS ht
      have himage (s : L) (hs : s ∈ powAdjoin p (Set.range (algebraMap N L))) :
          i s ∈ powAdjoin p (Set.range (algebraMap N L₁)) := by
        have hs' := mem_span_of_mem_powAdjoin hs
        clear hs
        induction hs' using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨y, rfl⟩ := hx
          rw [i.commutes]
          exact subset_powAdjoin _ ⟨y, rfl⟩
        | zero =>
          rw [map_zero]
          exact zero_mem _
        | add x y _ _ hx hy =>
          rw [map_add]
          exact add_mem hx hy
        | smul a x _ hx =>
          obtain ⟨u, hu⟩ := a.2
          have h₁ : i (a • x) = i u ^ p * i x := by
            rw [← map_pow, ← map_mul]
            exact congrArg i (congrArg (· * x) hu.symm)
          rw [h₁]
          exact mul_mem (pow_mem_powAdjoin _ _) hx
      have hcard : ((S.image i).filter
          (· ∉ powAdjoin p (Set.range (algebraMap N L₁)))).card < m := by
        rw [← hm]
        refine (Finset.card_le_card (t := ((S.filter
          (· ∉ powAdjoin p (Set.range (algebraMap N L)))).erase t).image i) fun s hs => ?_).trans_lt
            (Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem
              (Finset.mem_filter.2 ⟨htS, ht⟩)))
        obtain ⟨hs₁, hs₂⟩ := Finset.mem_filter.1 hs
        obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.1 hs₁
        refine Finset.mem_image_of_mem i (Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2
          ⟨hsS, fun h => hs₂ (himage s h)⟩⟩)
        rintro rfl
        exact hs₂ hit
      obtain ⟨h, hh⟩ := ih _ hcard hL₁ (S.image i) hchar₁ rfl
      -- restrict the homomorphism to the subalgebra that `S` generates
      have hmem (x : Algebra.adjoin N (S : Set L)) :
          i x ∈ Algebra.adjoin N ((S.image i : Finset L₁) : Set L₁) := by
        rw [Finset.coe_image, ← AlgHom.map_adjoin]
        exact ⟨x, x.2, rfl⟩
      let φ := (i.comp (Algebra.adjoin N (S : Set L)).val).codRestrict _ hmem
      exact ⟨h.comp φ, fun n x hxS hx => hh n (fun j => φ (x j))
        (fun j => Finset.mem_image_of_mem i (hxS j)) (hind n _ hxS hx)⟩

end P0048
