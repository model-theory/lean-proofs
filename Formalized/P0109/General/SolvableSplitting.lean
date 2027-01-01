module

public import Formalized.P0109.CentralQuotient
public import Mathlib.GroupTheory.OrderOfElement
import Formalized.P0109.DivisibleGroup
import Mathlib.Tactic.Group

/-!
# Extensions by finite groups that split over a normal subgroup

`P0109.HasTrivialFiniteExtensions N` says that every extension of the group `N` by a finite group
is a direct product. This file contains the facts on abstract groups that are needed to pass from a
group `Q` to its quotient by a normal subgroup `N` with this property.

* `hasTrivialFiniteExtensions_of_divisible`: a commutative divisible group without elements of
  finite order has the property.
* `hasTrivialFiniteExtensions_of_quotient`: if a normal subgroup `V` of `N` and the quotient `N / V`
  have the property, then `N` has it.
* `exists_normal_lift`: let `1 → Γ → E → Q → 1` be an extension by a finite group, and let `N` be a
  normal subgroup of `Q` with the property. Then `E` has a normal subgroup `N'` that is mapped
  isomorphically onto `N`, and `N'` lies in every subgroup of finite index of `E`.
* `quotientExtension`: in this situation, `1 → Γ → E / N' → Q / N → 1` is an extension.
-/

@[expose] public section

universe u v w

namespace P0109.General

/-- **Divisible groups.** Every extension of a commutative divisible group without elements of
finite order by a finite group is a direct product. -/
theorem hasTrivialFiniteExtensions_of_divisible {T : Type u} [CommGroup T]
    (hT : ∀ n ≠ 0, ∀ t : T, ∃ u, u ^ n = t) (htor : ∀ x : T, IsOfFinOrder x → x = 1) :
    HasTrivialFiniteExtensions T := by
  refine hasTrivialFiniteExtensions_of_central (Subgroup.eq_top_of_forall_exists_pow_eq hT)
    fun A E _ _ _ S hS => ?_
  have hm : Nat.card A ≠ 0 := Nat.card_pos.ne'
  obtain ⟨ℓ, hℓ⟩ := GroupExtension.exists_lift_powMonoidHom hS (m := Nat.card A)
    (fun γ => pow_card_eq_one') (hT _ hm)
  have hbij : Function.Bijective (powMonoidHom (Nat.card A) : T →* T) := by
    refine ⟨(injective_iff_map_eq_one _).2 fun x hx => ?_, hT _ hm⟩
    exact htor x (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.card_pos, hx⟩)
  let φ : T ≃* T := MulEquiv.ofBijective _ hbij
  refine ⟨{ ℓ.comp φ.symm.toMonoidHom with rightInverse_rightHom := fun x => ?_ }⟩
  change S.rightHom (ℓ (φ.symm x)) = x
  have h := DFunLike.congr_fun hℓ (φ.symm x)
  rw [MonoidHom.comp_apply] at h
  exact h.trans (φ.apply_symm_apply x)

variable {Γ : Type v} {E : Type w} {Q : Type u} [Group Γ] [Group E] [Group Q]

/-- **Lifts of normal subgroups.** Let `N` be a normal subgroup of `Q` such that all extensions of
`N` by finite groups are direct products. Then an extension `E` of `Q` by a finite group has a
normal subgroup that is mapped isomorphically onto `N`, and it lies in every subgroup of finite
index of `E`. -/
theorem exists_normal_lift [Finite Γ] (S : GroupExtension Γ E Q) {N : Subgroup Q} [hNn : N.Normal]
    (hN : HasTrivialFiniteExtensions N) :
    ∃ N' : Subgroup E, N'.Normal ∧ N'.map S.rightHom = N ∧ N' ⊓ S.rightHom.ker = ⊥ ∧
      ∀ Φ : Subgroup E, Φ.FiniteIndex → N' ≤ Φ := by
  obtain ⟨ℓ, hℓ, huniq⟩ := hN.existsUnique_lift S N.subtype
  have hℓ' (n : N) : S.rightHom (ℓ n) = n := DFunLike.congr_fun hℓ n
  refine ⟨ℓ.range, ⟨?_⟩, ?_, ?_, fun Φ hΦ => ?_⟩
  · -- The conjugate of the lift is another lift.
    rintro _ ⟨n, rfl⟩ e
    let c : N →* N := (MulAut.conjNormal (S.rightHom e)⁻¹ : MulAut N).toMonoidHom
    let ℓ' : N →* E := (MulAut.conj e).toMonoidHom.comp (ℓ.comp c)
    have h₁ : ℓ' = ℓ := huniq ℓ' (MonoidHom.ext fun x => by
      change S.rightHom (e * ℓ (c x) * e⁻¹) = x
      rw [map_mul, map_mul, hℓ', map_inv]
      change _ * ((MulAut.conjNormal (S.rightHom e)⁻¹ x : N) : Q) * _ = _
      rw [MulAut.conjNormal_apply]
      group)
    refine ⟨MulAut.conjNormal (S.rightHom e) n, (DFunLike.congr_fun h₁ _).symm.trans ?_⟩
    have h₂ : c (MulAut.conjNormal (S.rightHom e) n) = n := by
      change MulAut.conjNormal (S.rightHom e)⁻¹ (MulAut.conjNormal (S.rightHom e) n) = n
      rw [map_inv, MulAut.inv_apply_self]
    change e * ℓ (c _) * e⁻¹ = _
    rw [h₂]
  · ext q
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      rw [hℓ']
      exact n.2
    · intro hq
      exact ⟨ℓ ⟨q, hq⟩, ⟨_, rfl⟩, hℓ' _⟩
  · refine eq_bot_iff.2 ?_
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    have h₁ : n = 1 := Subtype.ext ((hℓ' n).symm.trans hn)
    rw [h₁, map_one]
    exact one_mem _
  · have h₁ : Φ.normalCore.comap ℓ = ⊤ := hN.eq_top_of_finiteIndex _ inferInstance inferInstance
    rintro _ ⟨n, rfl⟩
    exact Φ.normalCore_le ((Subgroup.eq_top_iff' _).1 h₁ n)

/-- Let `N'` be a normal subgroup of `E` that is mapped isomorphically onto the normal subgroup `N`
of `Q`. Then an extension `1 → Γ → E → Q → 1` gives an extension `1 → Γ → E / N' → Q / N → 1`. -/
def quotientExtension (S : GroupExtension Γ E Q) (N : Subgroup Q) [N.Normal] (N' : Subgroup E)
    [N'.Normal] (h₁ : N'.map S.rightHom = N) (h₂ : N' ⊓ S.rightHom.ker = ⊥) :
    GroupExtension Γ (E ⧸ N') (Q ⧸ N) where
  inl := (QuotientGroup.mk' N').comp S.inl
  rightHom := QuotientGroup.map N' N S.rightHom (Subgroup.map_le_iff_le_comap.1 h₁.le)
  inl_injective := by
    rw [injective_iff_map_eq_one]
    intro γ hγ
    have h : S.inl γ ∈ N' ⊓ S.rightHom.ker :=
      ⟨(QuotientGroup.eq_one_iff _).1 hγ, S.rightHom_inl γ⟩
    rw [h₂, Subgroup.mem_bot] at h
    exact S.inl_injective (h.trans (map_one _).symm)
  range_inl_eq_ker_rightHom := by
    ext x
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective x
    constructor
    · rintro ⟨γ, hγ⟩
      rw [← hγ, MonoidHom.mem_ker]
      change ((S.rightHom (S.inl γ) : Q) : Q ⧸ N) = 1
      rw [S.rightHom_inl, QuotientGroup.mk_one]
    · intro he
      have he : S.rightHom e ∈ N := (QuotientGroup.eq_one_iff _).1 he
      rw [← h₁] at he
      obtain ⟨n, hn, hne⟩ := he
      have h : e * n⁻¹ ∈ S.inl.range := by
        rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hne, mul_inv_cancel]
      obtain ⟨γ, hγ⟩ := h
      refine ⟨γ, ?_⟩
      change ((S.inl γ : E) : E ⧸ N') = e
      rw [hγ, QuotientGroup.eq]
      simpa using hn
  rightHom_surjective := by
    intro x
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨e, rfl⟩ := S.rightHom_surjective q
    exact ⟨e, rfl⟩

section Quotient

variable {S : GroupExtension Γ E Q} {N : Subgroup Q} [N.Normal] {N' : Subgroup E} [N'.Normal]
  {h₁ : N'.map S.rightHom = N} {h₂ : N' ⊓ S.rightHom.ker = ⊥}

theorem quotientExtension_inl (γ : Γ) :
    (quotientExtension S N N' h₁ h₂).inl γ = (S.inl γ : E ⧸ N') := rfl

theorem quotientExtension_rightHom (e : E) :
    (quotientExtension S N N' h₁ h₂).rightHom (e : E ⧸ N') = (S.rightHom e : Q ⧸ N) := rfl

omit [N.Normal] [N'.Normal] in
/-- An element of `E` is determined by its image in `Q` and its class modulo `N'`. -/
theorem eq_of_rightHom_eq_of_mk_eq (h₂ : N' ⊓ S.rightHom.ker = ⊥) {e e' : E}
    (h : S.rightHom e = S.rightHom e') (h' : (e : E ⧸ N') = e') : e = e' := by
  have h₃ : e⁻¹ * e' ∈ N' ⊓ S.rightHom.ker := by
    refine Subgroup.mem_inf.2 ⟨QuotientGroup.eq.1 h', MonoidHom.mem_ker.2 ?_⟩
    rw [map_mul, map_inv, h, inv_mul_cancel]
  rw [h₂, Subgroup.mem_bot] at h₃
  exact inv_mul_eq_one.1 h₃

/-- Let `x` be an element of `E / N'`, and let `q` be an element of `Q` with the same image in
`Q / N`. Then there is an element of `E` with image `q` in `Q` and `x` in `E / N'`. -/
theorem exists_rightHom_eq_and_mk_eq {q : Q} {x : E ⧸ N'}
    (h : (quotientExtension S N N' h₁ h₂).rightHom x = (q : Q ⧸ N)) :
    ∃ e, S.rightHom e = q ∧ (e : E ⧸ N') = x := by
  obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective x
  have h₃ : (S.rightHom e)⁻¹ * q ∈ N := QuotientGroup.eq.1 h
  rw [← h₁] at h₃
  obtain ⟨n, hn, hne⟩ := h₃
  refine ⟨e * n, ?_, ?_⟩
  · rw [map_mul, hne, mul_inv_cancel_left]
  · rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left]
    exact hn

end Quotient

/-- If a normal subgroup `V` of `N` and the quotient `N / V` have only trivial extensions by finite
groups, then this is also true for `N`. -/
theorem hasTrivialFiniteExtensions_of_quotient {N : Type u} [Group N] {V : Subgroup N}
    [hVn : V.Normal] (hV : HasTrivialFiniteExtensions V)
    (hNV : HasTrivialFiniteExtensions (N ⧸ V)) : HasTrivialFiniteExtensions N := by
  refine hasTrivialFiniteExtensions_of_central (fun H hH hHf => ?_) fun A E _ _ _ S _ => ?_
  · -- `H` contains `V`, and its image in `N / V` is the whole group.
    have h₁ : V ≤ H := by
      have h := hV.eq_top_of_finiteIndex (H.subgroupOf V) inferInstance inferInstance
      exact Subgroup.subgroupOf_eq_top.1 h
    have h₂ := hNV.eq_top_of_finiteIndex (H.map (QuotientGroup.mk' V))
      (hH.map _ (QuotientGroup.mk'_surjective V)) ⟨ne_zero_of_dvd_ne_zero hHf.index_ne_zero
        (H.index_map_dvd (QuotientGroup.mk'_surjective V))⟩
    refine (Subgroup.eq_top_iff' H).2 fun x => ?_
    obtain ⟨y, hy, hyx⟩ := (Subgroup.eq_top_iff' _).1 h₂ (x : N ⧸ V)
    have h₃ := H.mul_mem hy (h₁ (QuotientGroup.eq.1 hyx))
    rwa [mul_inv_cancel_left] at h₃
  · obtain ⟨V', _, h₁, h₂, -⟩ := exists_normal_lift S hV
    obtain ⟨s, -⟩ := hNV.exists_splitting (quotientExtension S V V' h₁ h₂)
    choose t ht ht' using fun x : N => exists_rightHom_eq_and_mk_eq (h₁ := h₁) (h₂ := h₂)
      (q := x) (x := s (x : N ⧸ V)) (s.rightInverse_rightHom _)
    refine ⟨{ MonoidHom.mk' t fun x y => ?_ with rightInverse_rightHom := ht }⟩
    refine eq_of_rightHom_eq_of_mk_eq h₂ ?_ ?_
    · rw [ht, map_mul, ht, ht]
    · rw [ht', QuotientGroup.mk_mul, QuotientGroup.mk_mul, map_mul, ht', ht']

end P0109.General
