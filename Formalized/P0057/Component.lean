module

public import Formalized.P0057.GenericType
import Formalized.Common.SaturatedDefinable

/-!
# P0057: the stabilizer is the connected component `X⁰⁰`

Let `X` be a group that is definable over the small elementary substructure `M` of the monster model
`U`, and let `p` be a type on `X` all of whose left translates are invariant over `M`
(`P0057.IsInvariantType`). This file shows that the stabilizer `N` of `p` is the group `X⁰⁰`
(`P0057.connectedComponent_eq_stab`). This is Proposition 5.6 (i) of E. Hrushovski and A. Pillay,
*On NIP and invariant measures*, arXiv:0710.2330.

* `N` is type-definable, and its index is at most the number of types over `M`
  (`P0057.isTypeDefinable_stab`, `P0057.mk_quotient_stab_lt`).
* `N` is contained in every type-definable subgroup `H` of bounded index (`P0057.stab_le`). Let
  `g ∈ N`, and let `a` be a realization of `p` over `g` and over a small set that contains the
  parameters of `H` and representatives of the cosets of `H`. Then `g a` and `a` belong to the same
  cosets `H r`. So `g = (g a r) (a r)⁻¹ ∈ H`.
* So `N` is a normal subgroup (`P0057.normal_stab`).
-/

@[expose] public section

universe u v w

open Cardinal Filter FirstOrder FirstOrder.Language Set

namespace P0057

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {n : ℕ} {X : Set (Fin n → U)} [Group X]
  {M : L.ElementarySubstructure U} [hX : Fact (IsDefinableGroup L X (M : Set U))]
  {p : Ultrafilter X} {κ : Cardinal.{w}}

/-- The number of the `M`-definable subsets of `X` is smaller than `κ`. -/
theorem mk_definable_subsets_lt (hκ : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ)
    (hM : #M < κ) : #{S : Set X // L.IsDefinableSetOver (M : Set U) S} < κ := by
  refine (mk_le_of_injective (f := fun S =>
    (⟨Subtype.val '' S.1, isDefinableSubset_iff_over.2 S.2⟩ :
      {V : Set (Fin n → U) // (M : Set U).Definable L V})) fun S S' h => ?_).trans_lt
        (mk_definable_lt hκ hL hM n)
  exact Subtype.ext (Subtype.val_injective.image_injective (congrArg Subtype.val h))

theorem isTypeDefinable_stab (hs : L.SaturatedOver (M : Set U)) (hp : IsInvariantType M p)
    (hκ : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ) (hM : #M < κ) :
    IsTypeDefinable L X κ (stab M p : Set X) := by
  refine ⟨{W | L.IsDefinableSetOver (M : Set U) W ∧ (stab M p : Set X) ⊆ W}, ?_, fun W hW => ?_, ?_⟩
  · exact (mk_subtype_mono fun W hW => hW.1).trans_lt (mk_definable_subsets_lt hκ hL hM)
  · exact (isDefinableSubset_univ_iff M).2 (hW.1.mono (subset_univ _))
  · refine Subset.antisymm (fun x hx => ?_) (subset_sInter fun W hW => hW.2)
    by_contra hcon
    obtain ⟨W, hW, hNW, hxW⟩ := exists_definable_of_notMem_stab hs hp isPointOver_one (x := x)
      (by simpa using hcon)
    exact hxW (hx W ⟨hW, fun h hh => by simpa using hNW h hh⟩)

/-- Every coset of the stabilizer is determined by the type of any of its elements over `M`. -/
theorem mk_quotient_stab_lt (hs : L.SaturatedOver (M : Set U)) (hp : IsInvariantType M p)
    (hκ : ℵ₀ < κ) (hκ' : κ.IsStrongLimit) (hL : lift.{w} L.card < lift.{max u v} κ)
    (hM : #M < κ) : #(X ⧸ stab M p) < κ := by
  refine (mk_le_of_injective (f := fun q : X ⧸ stab M p =>
    {S : {S : Set X // L.IsDefinableSetOver (M : Set U) S} | q.out ∈ S.1})
      fun q q' h => ?_).trans_lt
        (mk_set.trans_lt (hκ'.isStrongPrelimit (mk_definable_subsets_lt hκ hL hM)))
  rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
  exact inv_mul_mem_stab hs hp fun S hS => (Set.ext_iff.1 h ⟨S, hS⟩ :)

/-- A union of fewer than `κ` finite sets has fewer than `κ` elements, if `κ` is uncountable. -/
theorem mk_iUnion_finite_lt (hκ : ℵ₀ < κ) {ι : Type w} (hι : #ι < κ) {f : ι → Set U}
    (hf : ∀ i, (f i).Finite) : #(⋃ i, f i) < κ :=
  (mk_iUnion_le f).trans_lt (mul_lt_of_lt hκ.le hι
    ((ciSup_le' fun i => (hf i).mk_lt_aleph0.le).trans_lt hκ))

/-- The stabilizer is contained in every type-definable subgroup of bounded index. -/
theorem stab_le (hU : L.IsMonster κ U) (hκ : ℵ₀ < κ) (hM : #M < κ) {H : Subgroup X}
    (hH : IsTypeDefinable L X κ (H : Set X)) (hH' : #(X ⧸ H) < κ) : stab M p ≤ H := by
  obtain ⟨𝓕, h𝓕, hdef, hH⟩ := hH
  choose A hA hA' using fun S : 𝓕 => definable_iff_finitely_definable.1 (hdef S.1 S.2)
  -- the small set of parameters
  let B : Set U := (M : Set U) ∪
    ((⋃ S : 𝓕, (A S : Set U)) ∪ ⋃ q : X ⧸ H, range ((q.out : X) : Fin n → U))
  have hB : #B < κ := (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hM
    ((mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le
      (mk_iUnion_finite_lt hκ h𝓕 fun S => (A S).finite_toSet)
      (mk_iUnion_finite_lt hκ hH' fun q => finite_range _))))
  have hMB : (M : Set U) ⊆ B := subset_union_left
  have hXB : Fact (IsDefinableGroup L X B) :=
    ⟨Definable.mono (show (M : Set U).Definable L X from hX.out.1) hMB,
      Definable.mono (show (M : Set U).Definable L _ from hX.out.2) hMB⟩
  have : TupleSpace L B X := .mono hMB
  intro g hg
  obtain ⟨a, ha⟩ := exists_realization (B := B) ⟨κ, hκ.le, hB, hU.isSaturated⟩ p g
  -- `a r ∈ H` for one of the representatives `r`
  let r : X := (QuotientGroup.mk a⁻¹ : X ⧸ H).out
  have hr : a * r ∈ H := by
    have h₁ : (QuotientGroup.mk r : X ⧸ H) = QuotientGroup.mk a⁻¹ := QuotientGroup.out_eq' _
    have h₂ := inv_mem (QuotientGroup.eq.1 h₁)
    rwa [mul_inv_rev, inv_inv, inv_inv] at h₂
  have hrB : L.IsPointOver B r := isPointOver_subtype_iff.2 (.const_tuple fun i =>
    (L.dcl U).le_closure _ (.inr (.inr (mem_iUnion.2 ⟨QuotientGroup.mk a⁻¹, i, rfl⟩))))
  have hr' : g * a * r ∈ H := by
    rw [← SetLike.mem_coe, ← hH] at hr ⊢
    intro S hS
    have hSB : L.IsDefinableSetOver B S := (isDefinableSubset_iff hMB).1
      ((hA' ⟨S, hS⟩).mono ((subset_iUnion (fun S : 𝓕 => (A S : Set U)) ⟨S, hS⟩).trans
        (subset_union_left.trans subset_union_right)))
    have hrB' : L.DefinableOver B fun _ : X => r := hrB.const
    have hS' : L.IsDefinableSetOver B {x : X | x * r ∈ S} :=
      hSB.preimage (f := fun x : X => x * r) (by fun_prop)
    have h₁ := ha (Prod.snd ⁻¹' {x : X | x * r ∈ S}) (hS'.preimage .snd)
    have h₂ := ha {q : X × X | q.1 * q.2 ∈ {x : X | x * r ∈ S}}
      (hS'.preimage (f := fun q : X × X => q.1 * q.2) (by fun_prop))
    have h₃ := hg {x : X | x * r ∈ S}
      ((isDefinableSubset_univ_iff M).2 (hS'.mono (subset_univ _)))
    exact h₂.2 (h₃.2 (h₁.1 (hr S hS)))
  have h₄ := mul_mem hr' (inv_mem hr)
  rwa [mul_assoc g a r, mul_inv_cancel_right] at h₄

/-- **The stabilizer is `X⁰⁰`.** -/
theorem connectedComponent_eq_stab (hU : L.IsMonster κ U) (hκ : ℵ₀ < κ) (hκ' : κ.IsStrongLimit)
    (hL : lift.{w} L.card < lift.{max u v} κ) (hM : #M < κ) (hp : IsInvariantType M p) :
    connectedComponent L X κ = stab M p := by
  have hs : L.SaturatedOver (M : Set U) := ⟨κ, hκ.le, hM, hU.isSaturated⟩
  exact le_antisymm (sInf_le ⟨isTypeDefinable_stab hs hp hκ hL hM,
    mk_quotient_stab_lt hs hp hκ hκ' hL hM⟩) (le_sInf fun H hH => stab_le hU hκ hM hH.1 hH.2)

/-- The stabilizer is a normal subgroup. -/
theorem normal_stab (hU : L.IsMonster κ U) (hκ : ℵ₀ < κ) (hκ' : κ.IsStrongLimit)
    (hL : lift.{w} L.card < lift.{max u v} κ) (hM : #M < κ) (hp : IsInvariantType M p) :
    (stab M p).Normal := by
  have hs : L.SaturatedOver (M : Set U) := ⟨κ, hκ.le, hM, hU.isSaturated⟩
  refine ⟨fun h hh c => ?_⟩
  let H : Subgroup X := (stab M p).comap (MulAut.conj c).toMonoidHom
  have hmem (x : X) : x ∈ H ↔ c * x * c⁻¹ ∈ stab M p := Iff.rfl
  refine (hmem h).1 (stab_le hU hκ hM ?_ ?_ hh)
  · obtain ⟨𝓕, h𝓕, hdef, h⟩ := isTypeDefinable_stab hs hp hκ hL hM
    refine ⟨(fun S => (fun x => c * x * c⁻¹) ⁻¹' S) '' 𝓕, mk_image_le.trans_lt h𝓕, ?_, ?_⟩
    · rintro _ ⟨S, hS, rfl⟩
      obtain ⟨m, d, R, hR, rfl⟩ := exists_fiber M (hdef S hS)
      exact isDefinableSubset_fiber (Y := (Fin m → U) × X)
        (R := {q | (q.1.1, q.1.2 * q.2 * q.1.2⁻¹) ∈ R}) (hR.preimage (by fun_prop)) (d, c)
    · rw [sInter_image]
      ext x
      rw [SetLike.mem_coe, hmem, ← SetLike.mem_coe, ← h]
      simp
  · refine (mk_le_of_injective (f := fun q : X ⧸ H =>
      (QuotientGroup.mk (c * q.out * c⁻¹) : X ⧸ stab M p)) fun q q' h => ?_).trans_lt
        (mk_quotient_stab_lt hs hp hκ hκ' hL hM)
    rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq, hmem]
    have h₁ := QuotientGroup.eq.1 h
    have h₂ : (c * q.out * c⁻¹)⁻¹ * (c * q'.out * c⁻¹) = c * (q.out⁻¹ * q'.out) * c⁻¹ := by
      simp [mul_assoc]
    rwa [h₂] at h₁

end P0057
