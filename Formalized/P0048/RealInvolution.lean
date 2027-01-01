module

public import Formalized.P0048.Shift
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import PaperLib.FieldTheory.IsRealClosed.RealClosure
import PaperLib.FieldTheory.IsRealClosed.ArtinSchreier
import TauCeti.Algebra.Order.Ring.Ordering.RealClosure

/-!
# P0048: real closed subfields of an algebraically closed field

Let `Ω` be an algebraically closed field and `R` a real closed subfield such that `Ω` is algebraic
over `R`. Then there is exactly one automorphism of `Ω` whose fixed field is `R`
(`P0048.exists_involution`, `P0048.involution_unique`). Two such subfields that induce the same
order on a common subfield `B`, over which `Ω` is algebraic, are conjugate over `B`. If they have
the same elements that are algebraic over a subfield `N` of `B`, then there is even a conjugation
that fixes all elements of `Ω` that are algebraic over `N` (`P0048.exists_conj`).
-/

@[expose] public section

open Polynomial

namespace P0048

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω]

/-- A real closed subfield over which `Ω` is algebraic is the fixed field of an involution. -/
theorem exists_involution (R : Subfield Ω) [IsRealClosed R] [Algebra.IsAlgebraic R Ω] :
    ∃ ι : RingAut Ω, (∀ x, ι x = x ↔ x ∈ R) ∧ ∀ x, ι (ι x) = x := by
  have hcard : Nat.card (Ω ≃ₐ[R] Ω) = 2 := IsRealClosed.card_algEquiv_of_isAlgClosed
  have hgal : IsGalois R Ω := IsRealClosed.isGalois_of_isAlgClosed
  have hfd : FiniteDimensional R Ω := IsRealClosed.finiteDimensional_of_isAlgClosed
  have : Finite (Ω ≃ₐ[R] Ω) := Nat.finite_of_card_ne_zero (by lia)
  obtain ⟨ι, hι⟩ : ∃ ι : Ω ≃ₐ[R] Ω, ι ≠ 1 := by
    by_contra! h
    have : Subsingleton (Ω ≃ₐ[R] Ω) := ⟨fun a b => (h a).trans (h b).symm⟩
    have := Nat.card_of_subsingleton (1 : Ω ≃ₐ[R] Ω)
    lia
  have hall : ∀ τ : Ω ≃ₐ[R] Ω, τ = 1 ∨ τ = ι := by
    classical
    have := Fintype.ofFinite (Ω ≃ₐ[R] Ω)
    intro τ
    by_contra! h
    have h₃ : ({1, ι, τ} : Finset (Ω ≃ₐ[R] Ω)).card = 3 :=
      Finset.card_eq_three.2 ⟨1, ι, τ, hι.symm, h.1.symm, h.2.symm, rfl⟩
    have := Finset.card_le_univ ({1, ι, τ} : Finset (Ω ≃ₐ[R] Ω))
    rw [h₃, ← Nat.card_eq_fintype_card, hcard] at this
    lia
  refine ⟨ι.toRingEquiv, fun x => ⟨fun hx => ?_, fun hx => ι.commutes ⟨x, hx⟩⟩, fun x => ?_⟩
  swap
  · have h : ι * ι = 1 := (hall (ι * ι)).resolve_right fun h => hι (mul_eq_left.1 h)
    exact AlgEquiv.congr_fun h x
  have hfix : ∀ τ : Ω ≃ₐ[R] Ω, τ x = x := fun τ => by
    rcases hall τ with rfl | rfl
    · rfl
    · exact hx
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed x).2 hfix)
  exact y.2

/-- There is only one automorphism with a given real closed fixed field. -/
theorem involution_unique (R : Subfield Ω) [IsRealClosed R] [Algebra.IsAlgebraic R Ω]
    {ι ι' : RingAut Ω} (hι : ∀ x, ι x = x ↔ x ∈ R) (hι' : ∀ x, ι' x = x ↔ x ∈ R) : ι = ι' := by
  have hcard : Nat.card (Ω ≃ₐ[R] Ω) = 2 := IsRealClosed.card_algEquiv_of_isAlgClosed
  have : Finite (Ω ≃ₐ[R] Ω) := Nat.finite_of_card_ne_zero (by lia)
  let f : Ω ≃ₐ[R] Ω := .ofCommutes ι fun x => (hι x).2 x.2
  let f' : Ω ≃ₐ[R] Ω := .ofCommutes ι' fun x => (hι' x).2 x.2
  have hne : ∃ x : Ω, x ∉ R := by
    by_contra! h
    have hR : Function.Bijective (algebraMap R Ω) :=
      ⟨(algebraMap R Ω).injective, fun x => ⟨⟨x, h x⟩, rfl⟩⟩
    exact IsRealClosed.not_isAlgClosed (R := R)
      (IsAlgClosed.of_ringEquiv Ω R (RingEquiv.ofBijective _ hR).symm)
  obtain ⟨x, hx⟩ := hne
  have hf : f ≠ 1 := fun h => hx ((hι x).1 (AlgEquiv.congr_fun h x))
  have hf' : f' ≠ 1 := fun h => hx ((hι' x).1 (AlgEquiv.congr_fun h x))
  have heq : f = f' := by
    classical
    have := Fintype.ofFinite (Ω ≃ₐ[R] Ω)
    by_contra h
    have h₃ : ({1, f, f'} : Finset (Ω ≃ₐ[R] Ω)).card = 3 :=
      Finset.card_eq_three.2 ⟨1, f, f', hf.symm, hf'.symm, h, rfl⟩
    have := Finset.card_le_univ ({1, f, f'} : Finset (Ω ≃ₐ[R] Ω))
    rw [h₃, ← Nat.card_eq_fintype_card, hcard] at this
    lia
  exact RingEquiv.ext fun y => AlgEquiv.congr_fun heq y

/-- **Uniqueness of the real closure.** Two real closed subfields that induce the same order on a
common subfield `B` are conjugate over `B` if `Ω` is algebraic over `B`. -/
theorem exists_aut_of_isSquare {B R R' : Subfield Ω} (hB : B ≤ R) (hB' : B ≤ R') [IsRealClosed R]
    [IsRealClosed R'] [Algebra.IsAlgebraic B Ω]
    (h : ∀ b ∈ B, (∃ y ∈ R, y * y = b) → ∃ y ∈ R', y * y = b) :
    ∃ τ ∈ fixer (B : Set Ω), ∀ x, τ x ∈ R' ↔ x ∈ R := by
  let := (Subfield.inclusion hB).toAlgebra
  let := (Subfield.inclusion hB').toAlgebra
  have : IsScalarTower B R Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B R' Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic B R := .of_injective (IsScalarTower.toAlgHom B R Ω)
    (algebraMap R Ω).injective
  have : Algebra.IsAlgebraic B R' := .of_injective (IsScalarTower.toAlgHom B R' Ω)
    (algebraMap R' Ω).injective
  have : Algebra.IsAlgebraic R Ω := .tower_top (K := B) R
  have : Algebra.IsAlgebraic R' Ω := .tower_top (K := B) R'
  -- The order on `B` that is induced by `R`.
  let P : TauCeti.OrderingSpace B := TauCeti.OrderingSpace.comap (algebraMap B R) default
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  have hsq : ∀ x : B, 0 ≤ x → IsSquare (algebraMap B R x) := fun x hx =>
    (TauCeti.OrderingSpace.mem_cone_iff_isSquare _).1
      (TauCeti.OrderingSpace.mem_comap_cone.1 (P.linearOrder_nonneg_iff.1 hx))
  have h₁ : IsRealClosure B R := ⟨inferInstance, inferInstance, hsq _⟩
  have h₂ : IsRealClosure B R' := ⟨inferInstance, inferInstance, fun {x} hx => by
    obtain ⟨y, hy⟩ := hsq x hx
    obtain ⟨z, hz, hzx⟩ := h x x.2 ⟨y, y.2, (congrArg Subtype.val hy).symm⟩
    exact ⟨⟨z, hz⟩, Subtype.ext hzx.symm⟩⟩
  let e : R ≃ₐ[B] R' := IsRealClosure.equiv B R R'
  have : IsAlgClosure R Ω := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure R' Ω := ⟨inferInstance, inferInstance⟩
  let τ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω e.toRingEquiv
  have hτ : ∀ x : R, τ x = e x := fun x => IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e.toRingEquiv x
  refine ⟨τ, fun x hx => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [show x = ((algebraMap B R ⟨x, hx⟩ : R) : Ω) from rfl, hτ, e.commutes]
    rfl
  · have h₃ : τ (e.symm ⟨τ x, hx⟩ : R) = τ x := by rw [hτ, e.apply_symm_apply]
    exact τ.injective h₃ ▸ (e.symm ⟨τ x, hx⟩).2
  · rw [show x = ((⟨x, hx⟩ : R) : Ω) from rfl, hτ]
    exact (e ⟨x, hx⟩).2

omit [IsAlgClosed Ω] in
/-- Automorphisms over a subfield map algebraic elements to algebraic elements. -/
theorem isAlgebraic_apply {N : Subfield Ω} {γ : RingAut Ω} (hγ : γ ∈ fixer (N : Set Ω)) {x : Ω}
    (hx : IsAlgebraic N x) : IsAlgebraic N (γ x) :=
  hx.algHom (AlgEquiv.ofCommutes γ fun y : N => hγ y y.2 : Ω ≃ₐ[N] Ω).toAlgHom

/-- A conjugation between two real closed subfields conjugates the involutions. -/
theorem conj_involution {R R' : Subfield Ω} [IsRealClosed R'] [Algebra.IsAlgebraic R' Ω]
    {ι ι' δ : RingAut Ω} (hι : ∀ x, ι x = x ↔ x ∈ R) (hι' : ∀ x, ι' x = x ↔ x ∈ R')
    (hδ : ∀ x, δ x ∈ R' ↔ x ∈ R) : δ * ι * δ⁻¹ = ι' := by
  refine involution_unique R' (fun x => ?_) hι'
  change δ (ι (δ⁻¹ x)) = x ↔ x ∈ R'
  rw [eq_comm, ← inv_apply_eq, eq_comm, hι, ← hδ, aut_apply_inv]

/-- **Conjugation over the algebraic elements.** Let `N ≤ B` be subfields such that `Ω` is algebraic
over `B`. Let `R` and `R'` be real closed subfields that contain `B`, induce the same order on `B`
and have the same elements that are algebraic over `N`. Then some automorphism over `B` maps `R` to
`R'` and fixes all elements that are algebraic over `N`. -/
theorem exists_conj {N B R R' : Subfield Ω} (hN : N ≤ B) (hB : B ≤ R) (hB' : B ≤ R')
    [IsRealClosed R] [IsRealClosed R'] [Algebra.IsAlgebraic B Ω]
    (h : ∀ b ∈ B, (∃ y ∈ R, y * y = b) → ∃ y ∈ R', y * y = b)
    (hA : ∀ x, IsAlgebraic N x → x ∈ R → x ∈ R') :
    ∃ δ ∈ fixer (B : Set Ω) ⊓ fixer {x | IsAlgebraic N x}, ∀ x, δ x ∈ R' ↔ x ∈ R := by
  have : Algebra.IsAlgebraic R Ω := by
    let := (Subfield.inclusion hB).toAlgebra
    have : IsScalarTower B R Ω := .of_algebraMap_eq fun _ => rfl
    exact .tower_top (K := B) R
  have : Algebra.IsAlgebraic R' Ω := by
    let := (Subfield.inclusion hB').toAlgebra
    have : IsScalarTower B R' Ω := .of_algebraMap_eq fun _ => rfl
    exact .tower_top (K := B) R'
  obtain ⟨τ, hτB, hτ⟩ := exists_aut_of_isSquare hB hB' h
  obtain ⟨ι, hι, hι₂⟩ := exists_involution R
  obtain ⟨ι', hι', -⟩ := exists_involution R'
  -- The elements of `R` that are algebraic over `N` are fixed.
  have hfix : ∀ x, IsAlgebraic N x → x ∈ R → τ x = x := by
    let := (Subfield.inclusion (hN.trans hB)).toAlgebra
    have : IsScalarTower N R Ω := .of_algebraMap_eq fun _ => rfl
    have hmem : ∀ x : algebraicClosure N R, ((x : R) : Ω) ∈ R' := fun x =>
      hA _ ((mem_algebraicClosure_iff.1 x.2).algebraMap (A := Ω)) (x : R).2
    let f : algebraicClosure N R →+* Ω := R.subtype.comp (algebraicClosure N R).val.toRingHom
    let g₁ : algebraicClosure N R →+* R' := (τ.toRingHom.comp f).codRestrict R' fun x =>
      (hτ _).2 (x : R).2
    let g₂ : algebraicClosure N R →+* R' := f.codRestrict R' hmem
    have hg : g₁ = g₂ := IsRealClosed.ringHom_ext_of_isAlgebraic (K := N) (RingHom.ext fun y =>
      Subtype.ext (hτB _ (hN y.2)))
    intro x hx hxR
    have hx' : (⟨x, hxR⟩ : R) ∈ algebraicClosure N R := by
      rw [mem_algebraicClosure_iff]
      exact (isAlgebraic_algebraMap_iff (A := Ω) (algebraMap R Ω).injective).1 hx
    exact congrArg Subtype.val (RingHom.congr_fun hg ⟨⟨x, hxR⟩, hx'⟩)
  -- The square root of `-1`.
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : Ω)
  have hiA : IsAlgebraic N i :=
    .of_pow two_pos (by rw [pow_two, ← hi]; exact isAlgebraic_one.neg)
  have hnot : ∀ S : Subfield Ω, IsRealClosed S → i ∉ S := fun S _ hiS =>
    IsRealClosed.not_isSquare_neg_one (R := S) ⟨⟨i, hiS⟩, Subtype.ext hi⟩
  have hpm : ∀ γ : RingAut Ω, γ i = i ∨ γ i = -i := fun γ => by
    rw [← mul_self_eq_mul_self_iff, ← map_mul, ← hi, map_neg, map_one]
  obtain ⟨δ, hδB, hδ, hδfix, hδi⟩ : ∃ δ ∈ fixer (B : Set Ω), (∀ x, δ x ∈ R' ↔ x ∈ R) ∧
      (∀ x, IsAlgebraic N x → x ∈ R → δ x = x) ∧ δ i = i := by
    rcases hpm τ with h₁ | h₁
    · exact ⟨τ, hτB, hτ, hfix, h₁⟩
    · refine ⟨ι' * τ, (fixer _).mul_mem (fun x hx => (hι' x).2 (hB' hx)) hτB, fun x => ?_,
        fun x hx hxR => ?_, ?_⟩
      · rw [← hτ, ← hι', ← hι', RingAut.mul_apply, ι'.injective.eq_iff]
      · rw [RingAut.mul_apply, hfix x hx hxR, hι']
        exact hA x hx hxR
      · rw [RingAut.mul_apply, h₁, map_neg,
          (hpm ι').resolve_left fun h => hnot R' inferInstance ((hι' i).1 h), neg_neg]
  -- Every element is a combination of `1` and the root with coefficients in `R`.
  refine ⟨δ, ⟨hδB, fun y hy => ?_⟩, hδ⟩
  have hιN : ι ∈ fixer (N : Set Ω) := fun x hx => (hι x).2 (hB (hN hx))
  have hιi : ι i = -i := (hpm ι).resolve_left fun h => hnot R inferInstance ((hι i).1 h)
  have h2 : (2 : Ω) ≠ 0 := by
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap R Ω).injective
    exact two_ne_zero
  have hi0 : i ≠ 0 := fun h0 => hnot R inferInstance (h0 ▸ R.zero_mem)
  have hu : δ (y + ι y) = y + ι y :=
    hδfix _ (hy.add (isAlgebraic_apply hιN hy)) ((hι _).1 (by rw [map_add, hι₂, add_comm]))
  have hv : δ ((y - ι y) * i) = (y - ι y) * i :=
    hδfix _ ((hy.sub (isAlgebraic_apply hιN hy)).mul hiA)
      ((hι _).1 (by rw [map_mul, map_sub, hι₂, hιi]; ring))
  rw [map_mul, hδi] at hv
  have hv' := mul_right_cancel₀ hi0 hv
  refine mul_left_cancel₀ h2 ?_
  calc 2 * δ y = δ (y + ι y) + δ (y - ι y) := by rw [← map_add, ← map_ofNat δ 2, ← map_mul]; ring_nf
    _ = 2 * y := by rw [hu, hv']; ring

end P0048
