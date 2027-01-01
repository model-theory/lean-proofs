module

public import Formalized.Common.GenericJets.Defs
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.Algebraic.Integral
import PaperLib.FieldTheory.IsRealClosed.RealClosure
import TauCeti.FieldTheory.RealClosure.Hom

/-!
# Algebraic closures in real closed fields

Facts about a real closed ordered field `K` and the relative algebraic closure in `K`. A
homomorphism that respects the signs extends to the relative algebraic closure of its domain
(`exists_ringHom_acl`). This follows from the uniqueness of the real closure. A relatively
algebraically closed subfield is real closed, its homomorphisms to `K` preserve the order, and their
images are relatively algebraically closed.
-/

@[expose] public section

open Set

namespace GenericJets

/-- For the image of a field `k` in an extension field `K` the closure `acl` is the relative
algebraic closure of `k` in `K`. -/
theorem mem_acl_range_algebraMap_iff {k K : Type*} [Field k] [Field K] [CharZero K] [Algebra k K]
    {x : K} : x ∈ acl K (range (algebraMap k K)) ↔ x ∈ algebraicClosure k K := by
  have : CharZero k := (algebraMap k K).charZero_iff (algebraMap k K).injective |>.2 inferInstance
  let f : k →ₐ[ℚ] K := (algebraMap k K).toRatAlgHom
  have hf : Function.Injective f := (algebraMap k K).injective
  rw [mem_acl_iff, mem_algebraicClosure_iff,
    show Algebra.adjoin ℚ (range (algebraMap k K)) = f.range from Algebra.adjoin_eq f.range]
  exact isAlgebraic_ringHom_iff_of_comp_eq (AlgEquiv.ofInjective f hf) (RingHom.id K)
    Function.injective_id rfl

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- Let `e` and `e'` be two homomorphisms of a ring `R` to the real closed field `K` such that the
same elements of `R` have positive values. Then there is a homomorphism from the relative algebraic
closure of the image of `e` to `K` that maps `e r` to `e' r`. -/
theorem exists_ringHom_acl {R : Type*} [CommRing R] (e e' : R →+* K)
    (h : ∀ r, 0 < e r ↔ 0 < e' r) (S : Subfield K) (hS : (S : Set K) = acl K (range e)) :
    ∃ τ : S →+* K, ∀ (r : R) (hr : e r ∈ S), τ ⟨e r, hr⟩ = e' r := by
  have h1 (r) : 0 ≤ e r ↔ 0 ≤ e' r := by simpa using not_congr (h (-r))
  -- the two homomorphisms have the same kernel
  have h0 (r) : e r = 0 ↔ e' r = 0 := le_antisymm_iff.trans
    ((and_congr (by simpa using h1 (-r)) (h1 r)).trans le_antisymm_iff.symm)
  -- the field of fractions `F` of the image of `e`, with two homomorphisms to `K`
  let i : R ⧸ RingHom.ker e →+* K := e.kerLift
  let i' : R ⧸ RingHom.ker e →+* K := Ideal.Quotient.lift _ e' fun r hr => (h0 r).1 hr
  have hi : Function.Injective i := e.kerLift_injective
  have hi' : Function.Injective i' := by
    refine (injective_iff_map_eq_zero i').2 fun a ha => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((h0 r).2 ha)
  have : IsDomain (R ⧸ RingHom.ker e) := hi.isDomain i
  let F := FractionRing (R ⧸ RingHom.ker e)
  let c (r : R) : F := algebraMap _ F (Ideal.Quotient.mk (RingHom.ker e) r)
  let g : F →+* K := IsFractionRing.lift hi
  let g' : F →+* K := IsFractionRing.lift hi'
  have hg (r) : g (c r) = e r := IsFractionRing.lift_algebraMap hi _
  have hg' (r) : g' (c r) = e' r := IsFractionRing.lift_algebraMap hi' _
  have h2 (x : F) (hx : 0 ≤ g x) : 0 ≤ g' x := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (R ⧸ RingHom.ker e) x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    change 0 ≤ g (c r / c s) at hx
    change 0 ≤ g' (c r / c s)
    rw [map_div₀, hg, hg, div_nonneg_iff, ← mul_nonneg_iff, ← map_mul] at hx
    rw [map_div₀, hg', hg', div_nonneg_iff, ← mul_nonneg_iff, ← map_mul]
    exact (h1 _).1 hx
  -- the algebraic closure of `F` in `K` is a real closure of `F`
  let := LinearOrder.lift' g g.injective
  have : IsStrictOrderedRing F := Function.Injective.isStrictOrderedRing g (map_zero g)
    (map_one g) (map_add g) (map_mul g) Iff.rfl Iff.rfl
  let := g.toAlgebra
  have h3 (x : F) (hx : 0 ≤ x) : 0 ≤ g x := (map_zero g).symm.trans_le hx
  have : IsRealClosure F (algebraicClosure F K) :=
    algebraicClosure.isRealClosure fun x hx => .of_nonneg (h3 x hx)
  have hSF (s : S) : S.subtype s ∈ algebraicClosure F K := by
    refine mem_acl_range_algebraMap_iff.1 ((acl K).monotone ?_ (hS.le s.2))
    rintro _ ⟨r, rfl⟩
    exact ⟨c r, hg r⟩
  have h4 (x : F) (hx : 0 ≤ x) : IsSquare (g' x) := .of_nonneg (h2 x (h3 x hx))
  let L : algebraicClosure F K →+* K := IsRealClosure.liftRingHom g' h4
  refine ⟨L.comp (S.subtype.codRestrict (algebraicClosure F K) hSF), fun r hr => ?_⟩
  have h5 : S.subtype.codRestrict (algebraicClosure F K) hSF ⟨e r, hr⟩ = algebraMap F _ (c r) :=
    Subtype.ext (hg r).symm
  exact (congrArg L h5).trans ((IsRealClosure.liftRingHom_algebraMap g' h4 (c r)).trans (hg' r))

/-- A relatively algebraically closed subfield of a real closed field is real closed. -/
theorem isRealClosed_of_acl_subset (S : Subfield K) (hS : acl K (S : Set K) ⊆ S) :
    IsRealClosed S := by
  refine (IsRealClosed.algebraicClosure_eq_bot_iff (E := K)).1 (eq_bot_iff.2 fun x hx => ?_)
  refine IntermediateField.mem_bot.2 ⟨⟨x, hS ?_⟩, rfl⟩
  exact (acl K).monotone (range_subset_iff.2 fun s => s.2) (mem_acl_range_algebraMap_iff.2 hx)

/-- The image of a relatively algebraically closed subfield of `K` under a homomorphism to `K` is
relatively algebraically closed. -/
theorem acl_range_subset (S : Subfield K) (hS : acl K (S : Set K) ⊆ S) (τ : S →+* K) :
    acl K (range τ) ⊆ range τ := by
  have := isRealClosed_of_acl_subset S hS
  let := τ.toAlgebra
  intro x hx
  have h1 : x ∈ algebraicClosure S K := mem_acl_range_algebraMap_iff.1 hx
  rwa [IsRealClosed.algebraicClosure_eq_bot, IntermediateField.mem_bot] at h1

/-- A homomorphism from a relatively algebraically closed subfield of `K` to `K` preserves the
order. -/
theorem strictMono_of_acl_subset (S : Subfield K) (hS : acl K (S : Set K) ⊆ S) (τ : S →+* K) :
    StrictMono τ := by
  have := isRealClosed_of_acl_subset S hS
  exact τ.strictMono_of_isRealClosed

end GenericJets
