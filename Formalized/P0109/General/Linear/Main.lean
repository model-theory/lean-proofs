module

public import Formalized.Common.DefinableOver
public import Formalized.P0109.General.Basic
public import Mathlib.Algebra.Lie.Killing
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import TauCeti.Algebra.Lie.Hom
import Formalized.P0109.General.Linear.Transfer
import Formalized.P0109.General.OMinimal.Center

/-!
# The semisimple quotient of a definable group over a field

Let `R` be an o-minimal expansion of an ordered field, and let `Q` be a tame group that is definably
connected and has no nontrivial definable normal solvable subgroup without elements of finite order.
If `Q` is not commutative, then there are a semisimple Lie algebra `𝔰` over `R` and a definable
homomorphism from `Q` to the automorphism group of `𝔰` whose kernel is the centre of `Q` and whose
image has finite index (`exists_semisimple_representation`).

The proof applies the theorem on groups without normal abelian subgroups
(`exists_lieData_of_field`) to the quotient of `Q` by its centre.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

section Algebra

/-- A symmetric bilinear form without positive values is negative definite if it is
non-degenerate. -/
theorem neg_of_forall_nonpos {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}
    (hB : ∀ x y, B x y = B y x) (hker : ∀ x, (∀ y, B x y = 0) → x = 0) (h : ∀ x, B x x ≤ 0)
    {x : V} (hx : x ≠ 0) : B x x < 0 := by
  refine lt_of_le_of_ne (h x) fun h₀ => hx (hker x fun y => ?_)
  by_contra hxy
  have h₁ := h (y + ((1 - B y y) / (2 * B x y)) • x)
  have h₂ : B y x = B x y := hB y x
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, h₀, h₂,
    mul_zero, add_zero] at h₁
  have h₃ : (1 - B y y) / (2 * B x y) * B x y + (1 - B y y) / (2 * B x y) * B x y = 1 - B y y := by
    field_simp
    ring
  linarith

end Algebra

variable {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {L : Language.{u, v}} [L.IsOrdered] [L.Structure K] [L.OrderedStructure K] [L.IsOMinimal K]
  [DefinableField L K] {Q : Type w} [Group Q] {D : L.InterpGroup K Q}

/-- **The semisimple quotient.** Let `Q` be a tame group in an o-minimal expansion `K` of an ordered
field that is definably connected and has no nontrivial definable normal solvable subgroup without
elements of finite order. Then `Q` is commutative, or there are a semisimple Lie algebra `𝔰 ≠ 0`
over `K` and a definable homomorphism from `Q` to the automorphism group of `𝔰` whose kernel is the
centre of `Q` and whose image has finite index. -/
theorem exists_semisimple_representation (hD : IsTame D) (hc : IsDefinablyConnected D)
    (hr : HasTrivialRadical D) :
    (∀ x y : Q, Commute x y) ∨ ∃ (𝔰 : Type w) (_ : LieRing 𝔰) (_ : LieAlgebra K 𝔰)
      (φ : Q →* (𝔰 ≃ₗ⁅K⁆ 𝔰)), Module.Finite K 𝔰 ∧ LieAlgebra.IsKilling K 𝔰 ∧ Nontrivial 𝔰 ∧
        (∀ (x : 𝔰) (l : Module.Dual K 𝔰), (univ : Set K).Definable L {z : Fin D.n ⊕ Unit → K |
          z ∘ Sum.inl ∈ D.carrier ∧ z (Sum.inr ()) = l (φ (D.proj (z ∘ Sum.inl)) x)}) ∧
        φ.range.FiniteIndex ∧ φ.ker = Subgroup.center Q := by
  by_cases hcomm : ∀ x y : Q, Commute x y
  · exact .inl hcomm
  right
  -- the quotient by the centre
  have hZ := isDefinable_center D
  let := plots D
  have := isSort_plots D
  let D' := D.quotient (Subgroup.center Q) hZ
  let := plots D'
  have := isSort_plots D'
  have := definableMul_plots D'
  have H1 : ∀ g : Q ⧸ Subgroup.center Q, {x | ∃ z : Q ⧸ Subgroup.center Q,
      z * g * z⁻¹ = x}.Finite → g = 1 := fun g hg =>
    eq_one_of_finite_conj_quotient_center hD hc hr hg
  have hinf : Infinite (Q ⧸ Subgroup.center Q) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    refine hcomm fun x y => ?_
    have h₁ : (x : Q ⧸ Subgroup.center Q) = 1 := H1 _ (toFinite _)
    exact (Subgroup.mem_center_iff.1 ((QuotientGroup.eq_one_iff x).1 h₁) y).symm
  obtain ⟨n, c, M, m, F, hn, hM, hdata⟩ := exists_lieData_of_field (L := L) (R := K) H1
    fun H _ hH h => eq_bot_of_commute_quotient_center hD hc hr hZ (isDefinable_iff_plots.2 hH) h
  -- the Lie algebra
  let := lieRingOfConst hdata.isLieConst
  let := lieAlgebraOfConst hdata.isLieConst
  let φ₀ : Q ⧸ Subgroup.center Q →* ((Fin n → K) ≃ₗ⁅K⁆ (Fin n → K)) :=
    MonoidHom.mk' (fun g => autOfMatrix hdata.isLieConst (hdata.isConstAut g)) fun g g' => by
      refine LieEquiv.ext fun x => ?_
      change (M (g * g')).mulVec x = (M g).mulVec ((M g').mulVec x)
      rw [hdata.map_mul, Matrix.mulVec_mulVec]
  have hφ₀ : ∀ g x, φ₀ g x = (M g).mulVec x := fun _ _ => rfl
  have hinj : Function.Injective φ₀ := by
    intro g g' h
    refine hdata.injective (Matrix.ext_iff_mulVec.2 fun x => ?_)
    rw [← hφ₀, ← hφ₀, h]
  have : Nontrivial (Fin n → K) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  refine ⟨Fin n → K, inferInstance, inferInstance, φ₀.comp (QuotientGroup.mk' _), inferInstance,
    isKilling_of_isNondegConst hdata.isLieConst hdata.isNondegConst, this, fun x l => ?_, ?_, ?_⟩
  · -- the representation is definable
    let ψ : Q → K := fun q => ∑ i, (∑ k, M (QuotientGroup.mk' _ q) i k * x k) *
      l (Pi.single i 1)
    have h₁ : ∀ q, l (φ₀ (QuotientGroup.mk' _ q) x) = ψ q := fun q => by
      conv_lhs => rw [hφ₀, pi_eq_sum_univ' ((M (QuotientGroup.mk' _ q)).mulVec x), map_sum]
      simp only [map_smul, smul_eq_mul]
      rfl
    have hmk : L.DefinableOver (univ : Set K) (QuotientGroup.mk' (Subgroup.center Q)) :=
      isDefinableHom_iff_plots.1 (isDefinableHom_mk hZ)
    have hu : ∀ a : K, a ∈ L.dcl K univ := fun a => (L.dcl K).le_closure _ (mem_univ a)
    have hψ : L.DefinableOver (univ : Set K) ψ := .sum fun i => .mul (.sum fun k =>
      .mul ((hM i k).comp hmk) (.const (hu _))) (.const (hu _))
    have h₂ := (definableOver_proj_iff (D := D) (P := fun (t : K) q => t = ψ q)).1
      (.eq .fst (hψ.comp .snd))
    refine definableOver_iff_definable.1 ((congrArg _ (funext fun z => propext ?_)).mp (h₂.comp
      (g := fun z : Fin D.n ⊕ Unit → K => (z (Sum.inr ()), z ∘ Sum.inl)) (by fun_prop)))
    refine and_congr_right fun _ => ?_
    rw [← h₁]
    rfl
  · -- every automorphism lies in one of finitely many cosets
    let q : Fin m → ((Fin n → K) ≃ₗ⁅K⁆ (Fin n → K)) ⧸ (φ₀.comp (QuotientGroup.mk' _)).range :=
      fun i => QuotientGroup.mk (autOfMatrix hdata.isLieConst (hdata.isConstAut_rep i))
    have hq : Function.Surjective q := by
      intro y
      obtain ⟨ψ, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨A, hA, hAψ⟩ := exists_matrix_of_aut hdata.isLieConst ψ
      obtain ⟨i, s, h⟩ := hdata.exists_eq A hA
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ s
      refine ⟨i, QuotientGroup.eq.2 ⟨g, ?_⟩⟩
      rw [eq_inv_mul_iff_mul_eq]
      refine LieEquiv.ext fun x => ?_
      change (F i).mulVec ((M (QuotientGroup.mk' _ g)).mulVec x) = ψ x
      rw [Matrix.mulVec_mulVec, ← h, hAψ]
    have := Finite.of_surjective q hq
    exact Subgroup.finiteIndex_of_finite_quotient
  · refine Subgroup.ext fun q => ?_
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_eq_one_iff φ₀ hinj]
    exact QuotientGroup.eq_one_iff q

end P0109.General
