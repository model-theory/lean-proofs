module

public import Formalized.P0109.CentralQuotient
public import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Extensions of a finite direct product

Let `K` be the direct product of finitely many groups `Kᵢ`. In this file we show that `K` has only
trivial extensions by finite groups, if this is so for all factors `Kᵢ`. The property is
`P0109.HasTrivialFiniteExtensions`; it says that every extension by a finite group `Γ` has a
splitting that commutes with the elements of `Γ`.

## Main results

* `GroupExtension.nonempty_splitting_pi`: suppose that all homomorphisms from the factors `Kᵢ` to
  `Γ` are trivial. If a central extension of `K` by `Γ` splits over every factor, then it splits.
  Here `Γ` may be infinite. The condition on the homomorphisms is always satisfied if the factors
  are perfect (`GroupExtension.nonempty_splitting_pi_of_isPerfect`). A more general statement is
  `GroupExtension.exists_lift_pi`. The case of two factors is
  `GroupExtension.nonempty_splitting_prod` in the file `Formalized.P0109.DoubleCover`.
* `P0109.HasTrivialFiniteExtensions.prod` and `P0109.HasTrivialFiniteExtensions.pi`: if all
  extensions of the factors by finite groups are trivial, then the same is true for the product.
* `P0109.eq_top_of_finiteIndex_prod`, `P0109.eq_top_of_finiteIndex_pi` and
  `P0109.eq_top_of_finiteIndex_of_surjective`: if some groups have no proper normal subgroup of
  finite index, then the same is true for their direct product and for its quotients.
* `P0109.finite_preimage`, `P0109.finite_center_of_surjective`: let `q : K → G` be a homomorphism
  with a finite kernel. Then the inverse images of finite sets are finite. If in addition `q` is
  surjective and the centre of `G` is finite, then the centre of `K` is finite.

The idea of the proof is that the lifts of two factors commute with each other: for fixed `y` the
commutator of a lift of `x ∈ Kᵢ` with a lift of `y ∈ Kⱼ` is a homomorphism in `x`, so it is trivial.
An extension by a finite group that is not central is reduced to a central extension. For this we
need that `K` has no proper normal subgroup of finite index.
-/

@[expose] public section

universe u v

/-! ### Central extensions of a finite product -/

namespace GroupExtension

variable {ι : Type*} [Finite ι] [DecidableEq ι] {K : ι → Type*} [∀ i, Group (K i)]
  {Γ E : Type*} [Group Γ] [Group E]

/-- Let `q` be a homomorphism from the direct product of finitely many groups `Kᵢ` to a group `H`,
and suppose that all homomorphisms from the factors `Kᵢ` to `Γ` are trivial. If the restrictions of
`q` to all factors have lifts to a central extension of `H` by `Γ`, then `q` has a lift. -/
theorem exists_lift_pi {H : Type*} [Group H] {S : GroupExtension Γ E H} {q : (∀ i, K i) →* H}
    (hS : S.inl.range ≤ Subgroup.center E) (hK : ∀ (i : ι) (χ : K i →* Γ), χ = 1)
    (h : ∀ i, ∃ ℓ : K i →* E, S.rightHom.comp ℓ = q.comp (MonoidHom.mulSingle K i)) :
    ∃ ℓ : (∀ i, K i) →* E, S.rightHom.comp ℓ = q := by
  let _ : Fintype ι := Fintype.ofFinite ι
  choose ℓ hℓ using h
  have h1 : ∀ i x, S.rightHom (ℓ i x) = q (Pi.mulSingle i x) := fun i => DFunLike.congr_fun (hℓ i)
  have h2 : Pairwise fun i j => ∀ x y, Commute (ℓ i x) (ℓ j y) := fun i j hij x y => by
    refine commute_of_forall_monoidHom_eq_one hS (hK i) (q.comp (MonoidHom.mulSingle K i))
      (h1 i x).symm fun d => ?_
    rw [h1]
    exact (Pi.mulSingle_commute hij d y).map q
  refine ⟨MonoidHom.noncommPiCoprod ℓ h2, MonoidHom.pi_ext fun i x => ?_⟩
  rw [MonoidHom.comp_apply, MonoidHom.noncommPiCoprod_mulSingle, h1]

/-- **Extensions of a finite direct product.** Let `K` be the direct product of finitely many groups
`Kᵢ`, and suppose that all homomorphisms from the factors `Kᵢ` to `Γ` are trivial. If a central
extension of `K` by `Γ` splits over every factor, then it splits. -/
theorem nonempty_splitting_pi {S : GroupExtension Γ E (∀ i, K i)}
    (hS : S.inl.range ≤ Subgroup.center E) (hK : ∀ (i : ι) (χ : K i →* Γ), χ = 1)
    (h : ∀ i, ∃ ℓ : K i →* E, S.rightHom.comp ℓ = MonoidHom.mulSingle K i) :
    Nonempty S.Splitting :=
  let ⟨ℓ, hℓ⟩ := exists_lift_pi (q := MonoidHom.id _) hS hK h
  ⟨{ ℓ with rightInverse_rightHom := fun p => DFunLike.congr_fun hℓ p }⟩

/-- Let `K` be the direct product of finitely many perfect groups. If a central extension of `K`
splits over every factor, then it splits. -/
theorem nonempty_splitting_pi_of_isPerfect [∀ i, Group.IsPerfect (K i)]
    {S : GroupExtension Γ E (∀ i, K i)} (hS : S.inl.range ≤ Subgroup.center E)
    (h : ∀ i, ∃ ℓ : K i →* E, S.rightHom.comp ℓ = MonoidHom.mulSingle K i) :
    Nonempty S.Splitting :=
  nonempty_splitting_pi hS (fun _ => monoidHom_eq_one_of_isPerfect hS) h

end GroupExtension

namespace P0109

/-! ### Normal subgroups of finite index -/

/-- If two groups have no proper normal subgroup of finite index, then the same is true for their
direct product. -/
theorem eq_top_of_finiteIndex_prod {G K : Type*} [Group G] [Group K]
    (hG : ∀ H : Subgroup G, H.Normal → H.FiniteIndex → H = ⊤)
    (hK : ∀ H : Subgroup K, H.Normal → H.FiniteIndex → H = ⊤) (H : Subgroup (G × K))
    (hN : H.Normal) (hF : H.FiniteIndex) : H = ⊤ := by
  have h1 := hG (H.comap (MonoidHom.inl G K)) inferInstance inferInstance
  have h2 := hK (H.comap (MonoidHom.inr G K)) inferInstance inferInstance
  rw [Subgroup.eq_top_iff'] at h1 h2 ⊢
  rintro ⟨g, k⟩
  have h3 := H.mul_mem (h1 g) (h2 k)
  rwa [MonoidHom.inl_apply, MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one, one_mul] at h3

/-- If finitely many groups have no proper normal subgroup of finite index, then the same is true
for their direct product. -/
theorem eq_top_of_finiteIndex_pi {ι : Type*} [Finite ι] {K : ι → Type*} [∀ i, Group (K i)]
    (hK : ∀ i, ∀ H : Subgroup (K i), H.Normal → H.FiniteIndex → H = ⊤) (H : Subgroup (∀ i, K i))
    (hN : H.Normal) (hF : H.FiniteIndex) : H = ⊤ := by
  classical
  rw [Subgroup.eq_top_iff']
  intro x
  refine Subgroup.pi_mem_of_mulSingle_mem x fun i => ?_
  have h := hK i (H.comap (MonoidHom.mulSingle K i)) inferInstance inferInstance
  exact (Subgroup.eq_top_iff' _).1 h (x i)

/-- Let `q : K → G` be a surjective homomorphism. If `K` has no proper normal subgroup of finite
index, then `G` has no proper subgroup of finite index. -/
theorem eq_top_of_finiteIndex_of_surjective {K G : Type*} [Group K] [Group G] {q : K →* G}
    (hq : Function.Surjective q) (hK : ∀ H : Subgroup K, H.Normal → H.FiniteIndex → H = ⊤)
    (H : Subgroup G) [H.FiniteIndex] : H = ⊤ := by
  have h := hK (H.normalCore.comap q) inferInstance inferInstance
  rw [Subgroup.eq_top_iff'] at h ⊢
  intro g
  obtain ⟨x, rfl⟩ := hq g
  exact H.normalCore_le (h x)

/-! ### Trivial extensions -/

namespace HasTrivialFiniteExtensions

/-- **Products of two groups.** If all extensions of `G` and `K` by finite groups are trivial, then
the same is true for `G × K`. -/
theorem prod {G : Type u} {K : Type v} [Group G] [Group K] (hG : HasTrivialFiniteExtensions G)
    (hK : HasTrivialFiniteExtensions K) : HasTrivialFiniteExtensions (G × K) :=
  hasTrivialFiniteExtensions_of_central
    (eq_top_of_finiteIndex_prod hG.eq_top_of_finiteIndex hK.eq_top_of_finiteIndex)
    fun _ _ _ _ _ S hS => GroupExtension.nonempty_splitting_prod hS hG.monoidHom_eq_one
      (hG.existsUnique_lift S _).exists (hK.existsUnique_lift S _).exists

/-- **Finite products.** If all extensions of the groups `Kᵢ` by finite groups are trivial, and if
the number of these groups is finite, then all extensions of their direct product by finite groups
are trivial. -/
theorem pi {ι : Type v} [Finite ι] {K : ι → Type u} [∀ i, Group (K i)]
    (hK : ∀ i, HasTrivialFiniteExtensions (K i)) : HasTrivialFiniteExtensions (∀ i, K i) := by
  classical
  exact hasTrivialFiniteExtensions_of_central
    (eq_top_of_finiteIndex_pi fun i => (hK i).eq_top_of_finiteIndex)
    fun _ _ _ _ _ S hS => GroupExtension.nonempty_splitting_pi hS
      (fun i => (hK i).monoidHom_eq_one) fun i => ((hK i).existsUnique_lift S _).exists

end HasTrivialFiniteExtensions

/-! ### Homomorphisms with a finite kernel -/

/-- Let `q : K → G` be a homomorphism with a finite kernel. The inverse image of a finite subset of
`G` is finite. -/
theorem finite_preimage {K G : Type*} [Group K] [Group G] {q : K →* G} (hN : Finite q.ker)
    {D : Set G} (hD : D.Finite) : (q ⁻¹' D).Finite := by
  refine hD.preimage' fun g _ => ?_
  rcases (q ⁻¹' {g}).eq_empty_or_nonempty with h | ⟨x, rfl⟩
  · rw [h]
    exact Set.finite_empty
  · refine ((Set.toFinite (q.ker : Set K)).image fun z => x * z).subset fun y hy => ?_
    refine ⟨x⁻¹ * y, ?_, mul_inv_cancel_left x y⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact (Set.mem_singleton_iff.1 hy).symm

/-- Let `q : K → G` be a surjective homomorphism with a finite kernel. If the centre of `G` is
finite, then the centre of `K` is finite. -/
theorem finite_center_of_surjective {K G : Type*} [Group K] [Group G] {q : K →* G}
    (hq : Function.Surjective q) (hN : Finite q.ker) (hG : Finite (Subgroup.center G)) :
    Finite (Subgroup.center K) := by
  refine ((finite_preimage hN (Set.toFinite (Subgroup.center G : Set G))).subset
    fun x hx => ?_).to_subtype
  refine Subgroup.mem_center_iff.2 fun g => ?_
  obtain ⟨y, rfl⟩ := hq g
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hx y]

end P0109
