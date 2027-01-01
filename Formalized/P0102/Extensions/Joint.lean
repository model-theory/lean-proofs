module

public import Formalized.P0102.AlgebraicClosure
public import Formalized.P0102.Extensions.Specialization
public import Formalized.P0102.Extensions.Sum
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Ring.Hom.InjSurj

/-!
# Joint embedding of globally valued fields over a field of constants

Let `M` and `N` be globally valued fields that contain a common subfield `k`, and assume that all
elements of `k` have the height `0` in both. Then there is a globally valued field that contains `M`
and `N` over `k` (`P0102.GVFHeight.exists_joint`).

We may assume that `k` is algebraically closed. Let `E` be the field of fractions of the tensor
product of `M` and `N` over `k`. By specializations of `N` over `k` there is a height on `E` that
extends the height of `M` and for which all elements of `N` have the height `0`; and there is a
height on `E` that extends the height of `N` and for which all elements of `M` have the height `0`.
The sum of the two heights extends both.

In particular two globally valued fields of the same characteristic embed into a third one, if the
height of `2` is `0` in both (`P0102.GVFHeight.exists_joint_of_charP`).
-/

@[expose] public section

open scoped TensorProduct

universe u w w'

namespace P0102.GVFHeight

private theorem comp_ne_zero {F : Type u} {K : Type w} [Field F] [Field K] (i : F →+* K) {n : ℕ}
    {x : Fin n → F} (hx : x ≠ 0) : i ∘ x ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  exact Function.ne_iff.2 ⟨j, (map_ne_zero i).2 hj⟩

/-- Joint embedding over an algebraically closed field of constants. The Archimedean error is the
sum of the two errors. -/
theorem exists_joint_of_isAlgClosed {e e' : ℝ} {k : Type u} {M : Type w} {N : Type w'} [Field k]
    [IsAlgClosed k] [Field M] [Field N] [Algebra k M] [Algebra k N] (H : GVFHeight e M)
    (H' : GVFHeight e' N) (h : ∀ c : k, H.ht (algebraMap k M c) = 0)
    (h' : ∀ c : k, H'.ht (algebraMap k N c) = 0) :
    ∃ (E : Type (max w w')) (_ : Field E) (G : GVFHeight (e + e') E) (f : M →+* E) (g : N →+* E),
      f.comp (algebraMap k M) = g.comp (algebraMap k N) ∧
        (∀ {n : ℕ} (x : Fin n → M), G.toFun (f ∘ x) = H.toFun x) ∧
          ∀ {n : ℕ} (y : Fin n → N), G.toFun (g ∘ y) = H'.toFun y := by
  obtain ⟨V₁, _, G₁, φ₁, hφ₁, h₁, h₁'⟩ := exists_extension_tensorProduct N H h
  obtain ⟨V₂, _, G₂, φ₂, hφ₂, h₂, h₂'⟩ := exists_extension_tensorProduct M H' h'
  have : IsDomain (M ⊗[k] N) := hφ₁.isDomain φ₁
  let ψ₂ : M ⊗[k] N →+* V₂ := φ₂.comp (Algebra.TensorProduct.comm k M N : _ →+* _)
  have hψ₂ : Function.Injective ψ₂ := hφ₂.comp (Algebra.TensorProduct.comm k M N).injective
  -- the two heights on the field of fractions
  let p₁ : FractionRing (M ⊗[k] N) →+* V₁ := IsFractionRing.lift hφ₁
  let p₂ : FractionRing (M ⊗[k] N) →+* V₂ := IsFractionRing.lift hψ₂
  let f : M →+* FractionRing (M ⊗[k] N) := (algebraMap (M ⊗[k] N) _).comp
    (Algebra.TensorProduct.includeLeft : M →ₐ[k] M ⊗[k] N).toRingHom
  let g : N →+* FractionRing (M ⊗[k] N) := (algebraMap (M ⊗[k] N) _).comp
    (Algebra.TensorProduct.includeRight : N →ₐ[k] M ⊗[k] N).toRingHom
  have hf₁ (x : M) : p₁ (f x) = φ₁ (x ⊗ₜ 1) := IsFractionRing.lift_algebraMap hφ₁ _
  have hg₁ (y : N) : p₁ (g y) = φ₁ (1 ⊗ₜ y) := IsFractionRing.lift_algebraMap hφ₁ _
  have hf₂ (x : M) : p₂ (f x) = φ₂ (1 ⊗ₜ x) := IsFractionRing.lift_algebraMap hψ₂ _
  have hg₂ (y : N) : p₂ (g y) = φ₂ (y ⊗ₜ 1) := IsFractionRing.lift_algebraMap hψ₂ _
  refine ⟨_, _, (G₁.comap p₁).add (G₂.comap p₂), f, g, ?_, fun {n} x => ?_, fun {n} y => ?_⟩
  · ext c
    exact congrArg (algebraMap (M ⊗[k] N) _)
      (((Algebra.TensorProduct.includeLeft : M →ₐ[k] M ⊗[k] N).commutes c).trans
        ((Algebra.TensorProduct.includeRight : N →ₐ[k] M ⊗[k] N).commutes c).symm)
  · by_cases hx : x = 0
    · rw [hx, H.toFun_zero]
      exact (congrArg _ (funext fun _ => map_zero f)).trans (toFun_zero _ n)
    · have e₁ : p₁ ∘ f ∘ x = fun i => φ₁ (x i ⊗ₜ 1) := funext fun i => hf₁ (x i)
      have e₂ : G₂.toFun (p₂ ∘ f ∘ x) = 0 := (G₂.comap (p₂.comp f)).toFun_eq_zero (fun z => by
        rw [comap_ht]
        exact (congrArg G₂.ht (hf₂ z)).trans (h₂' z)) hx
      rw [add_toFun _ _ (comp_ne_zero f hx), comap_toFun, comap_toFun, e₁, h₁, e₂, add_zero]
  · by_cases hy : y = 0
    · rw [hy, H'.toFun_zero]
      exact (congrArg _ (funext fun _ => map_zero g)).trans (toFun_zero _ n)
    · have e₁ : G₁.toFun (p₁ ∘ g ∘ y) = 0 := (G₁.comap (p₁.comp g)).toFun_eq_zero (fun z => by
        rw [comap_ht]
        exact (congrArg G₁.ht (hg₁ z)).trans (h₁' z)) hy
      have e₂ : p₂ ∘ g ∘ y = fun i => φ₂ (y i ⊗ₜ 1) := funext fun i => hg₂ (y i)
      rw [add_toFun _ _ (comp_ne_zero g hy), comap_toFun, comap_toFun, e₁, e₂, h₂, zero_add]

/-- **Joint embedding over a field of constants.** Let `M` and `N` be globally valued fields with
Archimedean error at most `e`, and let `k` be a field with embeddings into `M` and `N` such that all
elements of `k` have the height `0` in `M` and in `N`. Then there is a globally valued field with
Archimedean error at most `e` that contains `M` and `N`, and the two embeddings agree on `k`. -/
theorem exists_joint {e : ℝ} {k : Type u} {M : Type w} {N : Type w'} [Field k] [Field M] [Field N]
    (H : GVFHeight e M) (H' : GVFHeight e N) (i : k →+* M) (j : k →+* N)
    (hi : ∀ c, H.ht (i c) = 0) (hj : ∀ c, H'.ht (j c) = 0) :
    ∃ (E : Type (max w w')) (_ : Field E) (G : GVFHeight e E) (f : M →+* E) (g : N →+* E),
      f.comp i = g.comp j ∧ (∀ {n : ℕ} (x : Fin n → M), G.toFun (f ∘ x) = H.toFun x) ∧
        ∀ {n : ℕ} (y : Fin n → N), G.toFun (g ∘ y) = H'.toFun y := by
  -- the algebraic closures of the three fields
  obtain ⟨H₁, hH₁⟩ := H.exists_algebraicClosure
  obtain ⟨H₂, hH₂⟩ := H'.exists_algebraicClosure
  let _ : Algebra k (AlgebraicClosure M) := ((algebraMap M (AlgebraicClosure M)).comp i).toAlgebra
  let _ : Algebra k (AlgebraicClosure N) := ((algebraMap N (AlgebraicClosure N)).comp j).toAlgebra
  let i' : AlgebraicClosure k →ₐ[k] AlgebraicClosure M := IsAlgClosed.lift
  let j' : AlgebraicClosure k →ₐ[k] AlgebraicClosure N := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure M) := i'.toRingHom.toAlgebra
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure N) := j'.toRingHom.toAlgebra
  have h₁ (c : AlgebraicClosure k) : H₁.ht (i' c) = 0 :=
    H₁.ht_eq_zero_of_isAlgebraic (k := k)
      (fun c => ((H.toEmb H₁ _ hH₁).gauge_apply (i c)).trans (hi c))
      ((Algebra.IsAlgebraic.isAlgebraic c : IsAlgebraic k c).algHom i')
  have h₂ (c : AlgebraicClosure k) : H₂.ht (j' c) = 0 :=
    H₂.ht_eq_zero_of_isAlgebraic (k := k)
      (fun c => ((H'.toEmb H₂ _ hH₂).gauge_apply (j c)).trans (hj c))
      ((Algebra.IsAlgebraic.isAlgebraic c : IsAlgebraic k c).algHom j')
  -- the number `2` is a constant, so both heights have the error `0`
  have h₃ : H₁.ht 2 + H₂.ht 2 ≤ e := by
    have h₄ := h₁ 2
    have h₅ := h₂ 2
    rw [map_ofNat] at h₄ h₅
    rw [h₄, h₅, add_zero]
    exact H.error_nonneg
  obtain ⟨E, _, G, f, g, hfg, hf, hg⟩ := exists_joint_of_isAlgClosed H₁.tight H₂.tight h₁ h₂
  refine ⟨E, _, G.ofLE h₃, f.comp (algebraMap M _), g.comp (algebraMap N _), ?_,
    fun x => (hf _).trans (hH₁ x), fun y => (hg _).trans (hH₂ y)⟩
  ext c
  have h₄ := congrArg (fun φ : AlgebraicClosure k →+* E => φ (algebraMap k _ c)) hfg
  refine Eq.trans ?_ (h₄.trans ?_)
  · exact congrArg f (i'.commutes c).symm
  · exact congrArg g (j'.commutes c)

/-- Two globally valued fields of the same characteristic in which the element `2` has the height
`0` embed into one globally valued field. In prime characteristic the height of `2` is always `0`.
-/
theorem exists_joint_of_charP {e : ℝ} {M : Type w} {N : Type w'} [Field M] [Field N]
    (H : GVFHeight e M) (H' : GVFHeight e N) (p : ℕ) [CharP M p] [CharP N p] (h : H.ht 2 = 0)
    (h' : H'.ht 2 = 0) :
    ∃ (E : Type (max w w')) (_ : Field E) (G : GVFHeight e E) (f : M →+* E) (g : N →+* E),
      (∀ {n : ℕ} (x : Fin n → M), G.toFun (f ∘ x) = H.toFun x) ∧
        ∀ {n : ℕ} (y : Fin n → N), G.toFun (g ∘ y) = H'.toFun y := by
  obtain hp | rfl := CharP.char_is_prime_or_zero M p
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨E, _, G, f, g, -, hf, hg⟩ := exists_joint H H' (ZMod.castHom dvd_rfl M)
      (ZMod.castHom dvd_rfl N) (H.ht_map_zmod_eq_zero p _) (H'.ht_map_zmod_eq_zero p _)
    exact ⟨E, _, G, f, g, hf, hg⟩
  · have : CharZero M := CharP.charP_to_charZero M
    have : CharZero N := CharP.charP_to_charZero N
    obtain ⟨E, _, G, f, g, -, hf, hg⟩ := exists_joint H H' (Rat.castHom M) (Rat.castHom N)
      (H.ht_map_rat_eq_zero h _) (H'.ht_map_rat_eq_zero h' _)
    exact ⟨E, _, G, f, g, hf, hg⟩

end P0102.GVFHeight
