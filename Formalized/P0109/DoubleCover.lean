module

public import Formalized.Common.CentralExtension
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.GroupExtension.Basic
import TauCeti.GroupTheory.GroupExtension.Pullback

/-!
# Extensions of a group that has a double cover

Let `q : K → G` be a surjective homomorphism of groups whose kernel consists of two elements `1` and
`ε`. We call it a double cover (`P0109.IsDoubleCover q ε`). Examples are the homomorphisms

    Sp(1,F) → SO(3,F),   Sp(1,F) × Sp(1,F) → SO(4,F),   Sp(2,F) → SO(5,F)

over a real closed field `F`. In these examples every extension of `K` by a finite group splits. In
this file we derive a description of the extensions of `G` from this property of `K`.

Let `Γ` be a commutative group, and let `z` be an element of `Γ` with `z² = 1`. Then

    1 → Γ → (Γ × K) / {(1,1), (z,ε)} → G → 1

is a central extension of `G` by `Γ`. We call it `P0109.IsDoubleCover.extension z`. Let `S` be an
arbitrary extension of `G` by `Γ` with the group `E` in the middle, and suppose that `q` lifts to a
homomorphism `ℓ : K → E`. This is so if the pullback of `S` to `K` splits.

## Main results

* `P0109.IsDoubleCover.nonempty_equiv_extension_iff`: if `S` is central, then it is equivalent to
  the extension `P0109.IsDoubleCover.extension z` if and only if `q` has a lift that maps `ε`
  to `z`.
* Suppose that `ε` is the commutator of two elements `a` and `b` of `K`. If `S` is central and `q`
  has a lift, then `S` is equivalent to `P0109.IsDoubleCover.extension z` for exactly one `z`
  (`P0109.IsDoubleCover.existsUnique_equiv_extension`), and `z` is the commutator of any two
  elements of `E` that lie over `q(a)` and `q(b)` (`P0109.IsDoubleCover.inl_eq_commutatorElement`).
  The extension splits if and only if `z = 1` (`P0109.IsDoubleCover.nonempty_splitting_iff_eq_one`).
* `P0109.IsDoubleCover.nonempty_splitting_or_exists_mulEquiv`: if `Γ` has two elements and `q` has a
  lift, then `S` splits, or it is equivalent to the extension `q : K → G`.
* `P0109.IsDoubleCover.nonempty_splitting_iff_hasCommutingLifts`: suppose that a central extension
  of `K` by `Γ` splits if commuting elements have commuting lifts. Then the same is true for `G`.

The file begins with two general facts about a central extension. A homomorphism from a perfect
group has at most one lift to it (`GroupExtension.eq_of_comp_eq_of_isPerfect`). A central extension
of a direct product `G × K` splits if it splits over both factors and all homomorphisms from `G` to
the kernel are trivial (`GroupExtension.nonempty_splitting_prod`; a more general statement is
`GroupExtension.exists_lift_prod`).
-/

@[expose] public section

open scoped commutatorElement

/-! ### Lifts to an extension -/

namespace GroupExtension

variable {Γ E G K : Type*} [Group E] [Group G] [Group K]

/-- If the pullback of an extension along a homomorphism `q` has a splitting whose values commute
with the elements of the kernel `Γ`, then `q` has a lift with this property. -/
theorem exists_lift_of_splitting_pullback [Group Γ] {S : GroupExtension Γ E G} {q : K →* G}
    (s : (S.pullback q).Splitting) (hs : ∀ x γ, Commute (s x) ((S.pullback q).inl γ)) :
    ∃ ℓ : K →* E, S.rightHom.comp ℓ = q ∧ ∀ x γ, Commute (ℓ x) (S.inl γ) := by
  refine ⟨S.pullbackSplittingEquiv q s, (S.pullbackSplittingEquiv q s).2, fun x γ => ?_⟩
  have h := (hs x γ).map ((MonoidHom.snd K E).comp (S.pullbackSubgroup q).subtype)
  simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply, S.coe_pullback_inl, MonoidHom.coe_snd,
    ← S.coe_pullbackSplittingEquiv_apply q] using h

/-- Suppose that a surjective homomorphism `q : K → G` has a lift to an extension of `G` by a
commutative group `Γ`, and that the values of the lift commute with the elements of `Γ`. Then the
extension is central. -/
theorem range_inl_le_center_of_lift [CommGroup Γ] {S : GroupExtension Γ E G} {q : K →* G}
    (hq : Function.Surjective q) {ℓ : K →* E} (hℓ : S.rightHom.comp ℓ = q)
    (hℓΓ : ∀ x γ, Commute (ℓ x) (S.inl γ)) : S.inl.range ≤ Subgroup.center E := by
  rintro _ ⟨γ, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro e
  obtain ⟨x, hx⟩ := hq (S.rightHom e)
  obtain ⟨δ, hδ⟩ : e * (ℓ x)⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, ← hx, ← hℓ]
    exact mul_inv_cancel _
  rw [← inv_mul_cancel_right e (ℓ x), ← hδ]
  exact ((Commute.all δ γ).map S.inl).mul_left (hℓΓ x γ)

/-- A homomorphism from a perfect group to `G` has at most one lift to a central extension
of `G`. -/
theorem eq_of_comp_eq_of_isPerfect [Group Γ] {S : GroupExtension Γ E G}
    (hS : S.inl.range ≤ Subgroup.center E) [Group.IsPerfect K] {ℓ ℓ' : K →* E}
    (h : S.rightHom.comp ℓ = S.rightHom.comp ℓ') : ℓ = ℓ' :=
  MonoidHom.eq_of_comp_eq_of_ker_le_center (S.range_inl_eq_ker_rightHom ▸ hS) h

/-- All homomorphisms from a perfect group to the kernel of a central extension are trivial. -/
theorem monoidHom_eq_one_of_isPerfect [Group Γ] {S : GroupExtension Γ E G}
    (hS : S.inl.range ≤ Subgroup.center E) [Group.IsPerfect K] (χ : K →* Γ) : χ = 1 := by
  have h : S.inl.comp χ = 1 := eq_of_comp_eq_of_isPerfect hS
    (MonoidHom.ext fun x => (S.rightHom_inl (χ x)).trans (map_one S.rightHom).symm)
  exact MonoidHom.ext fun x => S.inl_injective ((DFunLike.congr_fun h x).trans (map_one _).symm)

/-- A central extension of a perfect group has at most one splitting. -/
theorem subsingleton_splitting_of_isPerfect [Group Γ] {S : GroupExtension Γ E G}
    (hS : S.inl.range ≤ Subgroup.center E) [Group.IsPerfect G] : Subsingleton S.Splitting := by
  refine ⟨fun s t => DFunLike.ext _ _ fun x => ?_⟩
  have h : s.toMonoidHom = t.toMonoidHom := eq_of_comp_eq_of_isPerfect hS
    (MonoidHom.ext fun y => (s.rightHom_splitting y).trans (t.rightHom_splitting y).symm)
  exact DFunLike.congr_fun h x

/-- Let `q` be a homomorphism from a direct product `G × K` to a group `H`, and suppose that all
homomorphisms from `G` to `Γ` are trivial. If the restrictions of `q` to both factors have lifts to
a central extension of `H` by `Γ`, then `q` has a lift. -/
theorem exists_lift_prod [Group Γ] {H : Type*} [Group H] {S : GroupExtension Γ E H}
    {q : G × K →* H} (hS : S.inl.range ≤ Subgroup.center E) (hG : ∀ χ : G →* Γ, χ = 1)
    (h₁ : ∃ ℓ : G →* E, S.rightHom.comp ℓ = q.comp (MonoidHom.inl G K))
    (h₂ : ∃ ℓ : K →* E, S.rightHom.comp ℓ = q.comp (MonoidHom.inr G K)) :
    ∃ ℓ : G × K →* E, S.rightHom.comp ℓ = q := by
  obtain ⟨ℓ₁, hℓ₁⟩ := h₁
  obtain ⟨ℓ₂, hℓ₂⟩ := h₂
  have h₁' : ∀ x, S.rightHom (ℓ₁ x) = q (x, 1) := DFunLike.congr_fun hℓ₁
  have h₂' : ∀ y, S.rightHom (ℓ₂ y) = q (1, y) := DFunLike.congr_fun hℓ₂
  have h : ∀ x y, Commute (ℓ₁ x) (ℓ₂ y) := fun x y => by
    refine commute_of_forall_monoidHom_eq_one hS hG (q.comp (MonoidHom.inl G K)) (h₁' x).symm
      fun d => ?_
    rw [h₂']
    exact (MonoidHom.commute_inl_inr d y).map q
  refine ⟨MonoidHom.noncommCoprod ℓ₁ ℓ₂ h, MonoidHom.ext fun p => ?_⟩
  change S.rightHom (ℓ₁ p.1 * ℓ₂ p.2) = q p
  rw [map_mul, h₁', h₂', ← map_mul]
  exact congrArg q (Prod.ext (mul_one _) (one_mul _))

/-- **Extensions of a direct product.** Suppose that all homomorphisms from `G` to `Γ` are trivial.
If a central extension of `G × K` by `Γ` splits over both factors, then it splits. -/
theorem nonempty_splitting_prod [Group Γ] {S : GroupExtension Γ E (G × K)}
    (hS : S.inl.range ≤ Subgroup.center E) (hG : ∀ χ : G →* Γ, χ = 1)
    (h₁ : ∃ ℓ : G →* E, S.rightHom.comp ℓ = MonoidHom.inl G K)
    (h₂ : ∃ ℓ : K →* E, S.rightHom.comp ℓ = MonoidHom.inr G K) : Nonempty S.Splitting :=
  let ⟨ℓ, hℓ⟩ := exists_lift_prod (q := MonoidHom.id _) hS hG h₁ h₂
  ⟨{ ℓ with rightInverse_rightHom := fun p => DFunLike.congr_fun hℓ p }⟩

end GroupExtension

namespace P0109

/-- A homomorphism `q : K → G` is a *double cover* if it is surjective and its kernel consists of
the two different elements `1` and `ε`. -/
structure IsDoubleCover {K G : Type*} [Group K] [Group G] (q : K →* G) (ε : K) : Prop where
  /-- The homomorphism is surjective. -/
  surjective : Function.Surjective q
  /-- The elements of the kernel are `1` and `ε`. -/
  eq_one_iff : ∀ x, q x = 1 ↔ x = 1 ∨ x = ε
  /-- The two elements of the kernel are different. -/
  ne_one : ε ≠ 1

namespace IsDoubleCover

variable {K G : Type*} [Group K] [Group G] {q : K →* G} {ε : K}

theorem map_eps (hq : IsDoubleCover q ε) : q ε = 1 :=
  (hq.eq_one_iff ε).2 (Or.inr rfl)

theorem mul_self_eq_one (hq : IsDoubleCover q ε) : ε * ε = 1 := by
  rcases (hq.eq_one_iff (ε * ε)).1 (by rw [map_mul, hq.map_eps, one_mul]) with h | h
  · exact h
  · exact absurd (mul_eq_left.1 h) hq.ne_one

theorem commute_eps (hq : IsDoubleCover q ε) (x : K) : Commute x ε := by
  rcases (hq.eq_one_iff (x * ε * x⁻¹)).1
    (by rw [map_mul, map_mul, hq.map_eps, mul_one, map_inv, mul_inv_cancel]) with h | h
  · exact absurd (conj_eq_one_iff.1 h) hq.ne_one
  · exact mul_inv_eq_iff_eq_mul.1 h

/-- The two elements of `K` over an element of `G` differ by the factor `ε`. -/
theorem map_eq_map_iff (hq : IsDoubleCover q ε) {x y : K} : q x = q y ↔ x = y ∨ x = ε * y := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, hq.eq_one_iff, mul_inv_eq_one,
    mul_inv_eq_iff_eq_mul]

/-! ### Lifts of a double cover -/

section Lift

variable {Γ E : Type*} [Group Γ] [Group E] {S : GroupExtension Γ E G}

/-- A lift of a double cover to an extension by `Γ` maps `ε` to an element `z` of `Γ` with
`z² = 1`. -/
theorem exists_lift_eps_eq (hq : IsDoubleCover q ε) {ℓ : K →* E} (hℓ : S.rightHom.comp ℓ = q) :
    ∃ z : Γ, z ^ 2 = 1 ∧ ℓ ε = S.inl z := by
  obtain ⟨z, hz⟩ : ℓ ε ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, ← MonoidHom.comp_apply, hℓ, hq.map_eps]
  refine ⟨z, S.inl_injective ?_, hz.symm⟩
  rw [map_pow, hz, ← map_pow, sq, hq.mul_self_eq_one, map_one, map_one]

/-- If a double cover `q` has a lift `ℓ` that maps `ε` to `1`, then the extension splits, and there
is a splitting `s` with `s(q(x)) = ℓ(x)` for all `x`. -/
theorem exists_splitting_of_lift (hq : IsDoubleCover q ε) {ℓ : K →* E}
    (hℓ : S.rightHom.comp ℓ = q) (h : ℓ ε = 1) : ∃ s : S.Splitting, ∀ x, s (q x) = ℓ x := by
  -- the homomorphism `ℓ` factors through `G`
  let s : G →* E := q.liftOfSurjective hq.surjective ⟨ℓ, by
    intro x hx
    rcases (hq.eq_one_iff x).1 hx with rfl | rfl
    · exact map_one ℓ
    · exact h⟩
  have h1 : ∀ x, s (q x) = ℓ x := fun x => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  refine ⟨{ s with rightInverse_rightHom := fun g => ?_ }, h1⟩
  obtain ⟨x, rfl⟩ := hq.surjective g
  exact (congrArg S.rightHom (h1 x)).trans (DFunLike.congr_fun hℓ x)

/-- **Extensions with a kernel of order two.** If a double cover `q : K → G` has a lift to an
extension of `G` by a group with two elements, then the extension splits, or it is equivalent to the
extension `q`. -/
theorem nonempty_splitting_or_exists_mulEquiv (hq : IsDoubleCover q ε) (hΓ : Nat.card Γ = 2)
    (h : ∃ ℓ : K →* E, S.rightHom.comp ℓ = q) :
    Nonempty S.Splitting ∨ ∃ ℓ : K ≃* E, ∀ x, S.rightHom (ℓ x) = q x := by
  obtain ⟨ℓ, hℓ⟩ := h
  have hℓ' : ∀ x, S.rightHom (ℓ x) = q x := DFunLike.congr_fun hℓ
  by_cases h1 : ℓ ε = 1
  · exact Or.inl (let ⟨s, _⟩ := hq.exists_splitting_of_lift hℓ h1; ⟨s⟩)
  refine Or.inr ⟨MulEquiv.ofBijective ℓ ⟨?_, ?_⟩, hℓ'⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    rcases (hq.eq_one_iff x).1 (by rw [← hℓ', hx, map_one]) with rfl | rfl
    · rfl
    · exact absurd hx h1
  · intro e
    obtain ⟨x, hx⟩ := hq.surjective (S.rightHom e)
    -- the kernel consists of `1` and `ℓ(ε)`
    obtain ⟨z, -, hz⟩ := hq.exists_lift_eps_eq hℓ
    obtain ⟨γ, hγ⟩ : e * (ℓ x)⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hℓ', hx,
        mul_inv_cancel]
    by_cases hγ1 : γ = 1
    · refine ⟨x, ?_⟩
      rw [hγ1, map_one, eq_comm, mul_inv_eq_one] at hγ
      exact hγ.symm
    · refine ⟨ε * x, ?_⟩
      obtain ⟨g, -, hg⟩ := (Nat.card_eq_two_iff' (1 : Γ)).1 hΓ
      have hz1 : z ≠ 1 := by
        rintro rfl
        exact h1 (hz.trans (map_one _))
      rw [map_mul, hz, hg z hz1, ← hg γ hγ1, hγ, inv_mul_cancel_right]

variable {a b : K}

/-- If `ε` is the commutator of `a` and `b`, then the images of `a` and `b` commute. -/
theorem commute_map (hq : IsDoubleCover q ε) (hab : ⁅a, b⁆ = ε) : Commute (q a) (q b) := by
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, hab, hq.map_eps]

/-- Let `ε` be the commutator of `a` and `b`. A lift of `q` to a central extension maps `ε` to the
commutator of any two elements that lie over `q(a)` and `q(b)`. -/
theorem lift_eps_eq_commutatorElement (hab : ⁅a, b⁆ = ε) (hS : S.inl.range ≤ Subgroup.center E)
    {ℓ : K →* E} (hℓ : S.rightHom.comp ℓ = q) {e f : E} (he : S.rightHom e = q a)
    (hf : S.rightHom f = q b) : ℓ ε = ⁅e, f⁆ := by
  rw [← hab, map_commutatorElement]
  exact GroupExtension.commutatorElement_congr hS (by rw [he, ← hℓ]; rfl) (by rw [hf, ← hℓ]; rfl)

/-- Let `ε` be a commutator, and let `ℓ` be a lift of the double cover `q` to a central extension.
The extension splits if and only if `ℓ(ε) = 1`. -/
theorem nonempty_splitting_iff_lift_eps_eq_one (hq : IsDoubleCover q ε) (hab : ⁅a, b⁆ = ε)
    (hS : S.inl.range ≤ Subgroup.center E) {ℓ : K →* E} (hℓ : S.rightHom.comp ℓ = q) :
    Nonempty S.Splitting ↔ ℓ ε = 1 := by
  refine ⟨?_, fun h => let ⟨s, _⟩ := hq.exists_splitting_of_lift hℓ h; ⟨s⟩⟩
  rintro ⟨s⟩
  rw [lift_eps_eq_commutatorElement hab hS hℓ (s.rightHom_splitting _) (s.rightHom_splitting _),
    ← map_commutatorElement, commutatorElement_eq_one_iff_commute.2 (hq.commute_map hab), map_one]

/-- Let `q : K → G` be a double cover for which `ε` is a commutator. Suppose that the following is
true for the pullback of a central extension of `G` to `K`: it splits if commuting elements have
commuting lifts. Then this is true for the extension of `G`. -/
theorem nonempty_splitting_iff_hasCommutingLifts (hq : IsDoubleCover q ε) (hab : ⁅a, b⁆ = ε)
    (hS : S.inl.range ≤ Subgroup.center E)
    (hK : (S.pullback q).HasCommutingLifts → Nonempty (S.pullback q).Splitting) :
    Nonempty S.Splitting ↔ S.HasCommutingLifts := by
  refine ⟨fun ⟨s⟩ => s.hasCommutingLifts hS, fun h => ?_⟩
  obtain ⟨ℓ, hℓ⟩ := (S.nonempty_splitting_pullback_iff q).1 (hK (h.pullback q))
  obtain ⟨e, he⟩ := S.rightHom_surjective (q a)
  obtain ⟨f, hf⟩ := S.rightHom_surjective (q b)
  rw [hq.nonempty_splitting_iff_lift_eps_eq_one hab hS hℓ,
    lift_eps_eq_commutatorElement hab hS hℓ he hf, commutatorElement_eq_one_iff_commute]
  exact h e f (by rw [he, hf]; exact hq.commute_map hab)

end Lift

/-! ### The classification -/

section Model

variable {Γ E : Type*} [CommGroup Γ] [Group E]

/-- If `z² = 1`, then the normal subgroup of `Γ × K` that is generated by `(z,ε)` consists of the
two elements `(1,1)` and `(z,ε)`. -/
theorem mem_normalClosure_iff (hq : IsDoubleCover q ε) {z : Γ} (hz : z ^ 2 = 1) {p : Γ × K} :
    p ∈ Subgroup.normalClosure {((z, ε) : Γ × K)} ↔ p = 1 ∨ p = (z, ε) := by
  have h2 : ((z, ε) : Γ × K) ^ 2 = 1 := Prod.ext hz ((sq ε).trans hq.mul_self_eq_one)
  constructor
  · -- the subgroup generated by `(z,ε)` is normal, because `(z,ε)` lies in the centre
    have hN : (Subgroup.zpowers ((z, ε) : Γ × K)).Normal := by
      refine Subgroup.normal_of_le_center ?_
      rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]
      exact fun r => Prod.ext (mul_comm _ _) (hq.commute_eps r.2)
    intro h
    obtain ⟨k, rfl⟩ := Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.2 (Subgroup.mem_zpowers _)) h
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · exact Or.inl (by simp only [zpow_mul, zpow_ofNat, h2, one_zpow])
    · exact Or.inr (by simp only [zpow_add, zpow_mul, zpow_ofNat, h2, one_zpow, pow_one, one_mul])
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.subset_normalClosure rfl

/-- Let `q : K → G` be a double cover, and let `z` be an element of the commutative group `Γ` with
`z² = 1`. This is the extension

    1 → Γ → (Γ × K) / {(1,1), (z,ε)} → G → 1

in which `γ ∈ Γ` is mapped to the class of `(γ,1)`, and the class of `(γ,x)` is mapped to `q(x)`. -/
def extension (hq : IsDoubleCover q ε) (z : Γ) (hz : z ^ 2 = 1) :
    GroupExtension Γ ((Γ × K) ⧸ Subgroup.normalClosure {((z, ε) : Γ × K)}) G where
  inl := (QuotientGroup.mk' _).comp (MonoidHom.inl Γ K)
  rightHom := QuotientGroup.lift _ (q.comp (MonoidHom.snd Γ K)) (by
    intro p hp
    rcases (hq.mem_normalClosure_iff hz).1 hp with rfl | rfl
    · exact map_one _
    · exact hq.map_eps)
  inl_injective := by
    rw [injective_iff_map_eq_one]
    intro γ h
    rcases (hq.mem_normalClosure_iff hz).1 ((QuotientGroup.eq_one_iff _).1 h) with h | h
    · exact congrArg Prod.fst h
    · exact absurd (congrArg Prod.snd h).symm hq.ne_one
  range_inl_eq_ker_rightHom := by
    ext p
    obtain ⟨⟨γ, x⟩, rfl⟩ := QuotientGroup.mk_surjective p
    constructor
    · rintro ⟨γ', h⟩
      rw [← h]
      exact map_one q
    · intro h
      rcases (hq.eq_one_iff x).1 h with rfl | rfl
      · exact ⟨γ, rfl⟩
      · refine ⟨γ * z⁻¹, QuotientGroup.eq.2 ?_⟩
        rw [hq.mem_normalClosure_iff hz]
        refine Or.inr (Prod.ext ?_ ?_)
        · change (γ * z⁻¹)⁻¹ * γ = z
          group
        · change (1 : K)⁻¹ * x = x
          rw [inv_one, one_mul]
  rightHom_surjective := by
    intro g
    obtain ⟨x, rfl⟩ := hq.surjective g
    exact ⟨QuotientGroup.mk (1, x), rfl⟩

theorem extension_inl (hq : IsDoubleCover q ε) {z : Γ} (hz : z ^ 2 = 1) (γ : Γ) :
    (hq.extension z hz).inl γ = QuotientGroup.mk (γ, 1) :=
  rfl

theorem extension_rightHom (hq : IsDoubleCover q ε) {z : Γ} (hz : z ^ 2 = 1) (γ : Γ) (x : K) :
    (hq.extension z hz).rightHom (QuotientGroup.mk (γ, x)) = q x :=
  rfl

/-- The extension `P0109.IsDoubleCover.extension z` is central. -/
theorem range_inl_extension_le_center (hq : IsDoubleCover q ε) {z : Γ} (hz : z ^ 2 = 1) :
    (hq.extension z hz).inl.range ≤ Subgroup.center _ := by
  rintro _ ⟨γ, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro p
  obtain ⟨⟨δ, x⟩, rfl⟩ := QuotientGroup.mk_surjective p
  rw [extension_inl, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Prod.mk_mul_mk,
    Prod.mk_mul_mk, mul_comm δ γ, mul_one, one_mul]

variable {S : GroupExtension Γ E G}

/-- A central extension of `G` by `Γ` is equivalent to `P0109.IsDoubleCover.extension z` if and only
if the double cover has a lift that maps `ε` to `z`. -/
theorem nonempty_equiv_extension_iff (hq : IsDoubleCover q ε)
    (hS : S.inl.range ≤ Subgroup.center E) {z : Γ} (hz : z ^ 2 = 1) :
    Nonempty (S.Equiv (hq.extension z hz)) ↔
      ∃ ℓ : K →* E, S.rightHom.comp ℓ = q ∧ ℓ ε = S.inl z := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm.toMulEquiv.toMonoidHom.comp
      ((QuotientGroup.mk' _).comp (MonoidHom.inr Γ K)), MonoidHom.ext fun x => ?_, ?_⟩
    · exact e.symm.rightHom_map (QuotientGroup.mk (1, x))
    · have h : (QuotientGroup.mk (1, ε) :
          (Γ × K) ⧸ Subgroup.normalClosure {((z, ε) : Γ × K)}) = (hq.extension z hz).inl z := by
        refine QuotientGroup.eq.2 ((hq.mem_normalClosure_iff hz).2 (Or.inr (Prod.ext ?_ ?_)))
        · change (1 : Γ)⁻¹ * z = z
          group
        · change ε⁻¹ * 1 = ε
          rw [mul_one, inv_eq_iff_mul_eq_one, hq.mul_self_eq_one]
      exact (congrArg e.symm h).trans (e.symm.map_inl z)
  · rintro ⟨ℓ, hℓ, h⟩
    have hℓΓ : ∀ (x : K) (γ : Γ), Commute (ℓ x) (S.inl γ) := fun x =>
      GroupExtension.commute_inl hS (ℓ x)
    refine ⟨(GroupExtension.Equiv.ofMonoidHom (QuotientGroup.lift _
      (GroupExtension.prodLift ℓ hℓΓ) ?_) (MonoidHom.ext fun γ => ?_)
      (MonoidHom.ext fun p => ?_)).symm⟩
    · intro p hp
      rcases (hq.mem_normalClosure_iff hz).1 hp with rfl | rfl
      · exact map_one _
      · rw [MonoidHom.mem_ker, GroupExtension.prodLift_apply, h, ← map_mul, ← sq, hz, map_one]
    · change GroupExtension.prodLift ℓ hℓΓ (γ, 1) = S.inl γ
      rw [GroupExtension.prodLift_apply, map_one, mul_one]
    · obtain ⟨⟨γ, x⟩, rfl⟩ := QuotientGroup.mk_surjective p
      change S.rightHom (GroupExtension.prodLift ℓ hℓΓ (γ, x)) = q x
      rw [GroupExtension.prodLift_apply, map_mul, S.rightHom_inl, one_mul]
      exact DFunLike.congr_fun hℓ x

variable {a b : K}

/-- Let `ε` be the commutator of `a` and `b`. If a central extension of `G` is equivalent to
`P0109.IsDoubleCover.extension z`, then `z` is the commutator of any two elements that lie over
`q(a)` and `q(b)`. -/
theorem inl_eq_commutatorElement (hq : IsDoubleCover q ε) (hab : ⁅a, b⁆ = ε)
    (hS : S.inl.range ≤ Subgroup.center E) {z : Γ} {hz : z ^ 2 = 1}
    (h : Nonempty (S.Equiv (hq.extension z hz))) {e f : E} (he : S.rightHom e = q a)
    (hf : S.rightHom f = q b) : S.inl z = ⁅e, f⁆ := by
  obtain ⟨ℓ, hℓ, h1⟩ := (hq.nonempty_equiv_extension_iff hS hz).1 h
  rw [← h1, lift_eps_eq_commutatorElement hab hS hℓ he hf]

/-- **Classification of the central extensions.** Let `q : K → G` be a double cover for which `ε` is
a commutator. If `q` has a lift to a central extension of `G` by `Γ`, then there is exactly one
element `z ∈ Γ` with `z² = 1` such that the extension is equivalent to

    1 → Γ → (Γ × K) / {(1,1), (z,ε)} → G → 1. -/
theorem existsUnique_equiv_extension (hq : IsDoubleCover q ε) (hab : ⁅a, b⁆ = ε)
    (hS : S.inl.range ≤ Subgroup.center E) (h : ∃ ℓ : K →* E, S.rightHom.comp ℓ = q) :
    ∃! z : {z : Γ // z ^ 2 = 1}, Nonempty (S.Equiv (hq.extension z.1 z.2)) := by
  obtain ⟨ℓ, hℓ⟩ := h
  obtain ⟨z, hz, h⟩ := hq.exists_lift_eps_eq hℓ
  refine ⟨⟨z, hz⟩, (hq.nonempty_equiv_extension_iff hS hz).2 ⟨ℓ, hℓ, h⟩, ?_⟩
  rintro ⟨y, hy⟩ hy'
  obtain ⟨e, he⟩ := S.rightHom_surjective (q a)
  obtain ⟨f, hf⟩ := S.rightHom_surjective (q b)
  refine Subtype.ext (S.inl_injective ?_)
  rw [hq.inl_eq_commutatorElement hab hS hy' he hf, ← h,
    lift_eps_eq_commutatorElement hab hS hℓ he hf]

/-- Let `ε` be a commutator. A central extension that is equivalent to
`P0109.IsDoubleCover.extension z` splits if and only if `z = 1`. -/
theorem nonempty_splitting_iff_eq_one (hq : IsDoubleCover q ε) (hab : ⁅a, b⁆ = ε)
    (hS : S.inl.range ≤ Subgroup.center E) {z : Γ} {hz : z ^ 2 = 1}
    (h : Nonempty (S.Equiv (hq.extension z hz))) : Nonempty S.Splitting ↔ z = 1 := by
  obtain ⟨ℓ, hℓ, h1⟩ := (hq.nonempty_equiv_extension_iff hS hz).1 h
  rw [hq.nonempty_splitting_iff_lift_eps_eq_one hab hS hℓ, h1, S.inl_injective.eq_iff' (map_one _)]

end Model

end IsDoubleCover

end P0109
