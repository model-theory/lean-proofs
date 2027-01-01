module

public import Formalized.P0109.DoubleCover
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Shrink
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.GroupExtension.Basic
import TauCeti.GroupTheory.GroupExtension.Pullback

/-!
# Extensions of a quotient by a central subgroup

Let `K` be a group such that every extension of `K` by a finite group is trivial in the following
sense: it has a splitting that commutes with the kernel, so that the middle group is a direct
product of the kernel and a copy of `K`. We write `P0109.HasTrivialFiniteExtensions K` for this
property. The groups `SU(n,F)` and `Sp(n,F)` over a real closed field `F` are examples.

Let `q : K → G` be a surjective homomorphism whose kernel `N` lies in the centre of `K`
(`P0109.IsCentralQuotient q`). In this file we describe all extensions of `G` by finite groups. Let
`Γ` be a finite group, and let `χ : N → Γ` be a homomorphism with values in the centre of `Γ`. Then

    1 → Γ → (Γ × K) / {(χ(z)⁻¹, z) : z ∈ N} → G → 1

is an extension of `G` by `Γ`. We call it `P0109.IsCentralQuotient.extension χ`.

## Main results

* `P0109.hasTrivialFiniteExtensions_iff`: the group `K` has the property above if and only if every
  extension of `K` by a finite group splits and `K` has no proper normal subgroup of finite index.
* `P0109.HasTrivialFiniteExtensions.existsUnique_lift`: every homomorphism `K → G` has exactly one
  lift to a given extension of `G` by a finite group `Γ`, and the values of this lift commute with
  the elements of `Γ` (`P0109.HasTrivialFiniteExtensions.commute_lift`).
* `P0109.IsCentralQuotient.existsUnique_equiv_extension`: every extension of `G` by a finite group
  `Γ` is equivalent to `P0109.IsCentralQuotient.extension χ` for exactly one homomorphism `χ` from
  `N` to the centre of `Γ`. If `Γ` is commutative, then these are all homomorphisms from `N` to `Γ`
  (`P0109.IsCentralQuotient.existsUnique_equiv_extension_of_comm`).
* `P0109.IsCentralQuotient.nonempty_splitting_iff_eq_one`: the extension splits if and only if
  `χ = 1`.
* `P0109.IsDoubleCover.nonempty_equiv_extension_isCentralQuotient`: the double covers of the file
  `Formalized.P0109.DoubleCover` are the special case in which `N` has two elements.

A finite normal subgroup of a group with the property above always lies in the centre
(`P0109.HasTrivialFiniteExtensions.le_center_of_finite`). So the results apply to all quotients of
`K` by finite normal subgroups.
-/

@[expose] public section

universe u v w

namespace P0109

/-! ### Extensions by finite groups -/

/-- Up to isomorphisms of the groups `Γ` and `E`, every extension `1 → Γ → E → K → 1` by a finite
group `Γ` consists of groups in two fixed universes. -/
theorem exists_extension_mulEquiv {K : Type u} [Group K] {Γ : Type v} {E : Type w} [Group Γ]
    [Finite Γ] [Group E] (S : GroupExtension Γ E K) :
    ∃ (Γ' : Type) (E' : Type u) (_ : Group Γ') (_ : Finite Γ') (_ : Group E')
      (S' : GroupExtension Γ' E' K) (a : Γ ≃* Γ') (b : E' ≃* E),
      (∀ γ, b (S'.inl (a γ)) = S.inl γ) ∧ ∀ e, S.rightHom (b e) = S'.rightHom e := by
  -- the middle group has the size of `Γ × K`
  have hE : Small.{u} E := by
    refine small_of_surjective (f := fun p : Γ × K => S.inl p.1 * S.surjInvRightHom p.2) fun e => ?_
    obtain ⟨γ, hγ⟩ : e * (S.surjInvRightHom (S.rightHom e))⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        GroupExtension.Section.rightHom_section, mul_inv_cancel]
    exact ⟨(γ, S.rightHom e), by simp only [hγ, inv_mul_cancel_right]⟩
  let a : Shrink.{0} Γ ≃* Γ := Shrink.mulEquiv
  let b : Shrink.{u} E ≃* E := Shrink.mulEquiv
  let S' : GroupExtension (Shrink.{0} Γ) (Shrink.{u} E) K :=
    { inl := b.symm.toMonoidHom.comp (S.inl.comp a.toMonoidHom)
      rightHom := S.rightHom.comp b.toMonoidHom
      inl_injective := b.symm.injective.comp (S.inl_injective.comp a.injective)
      range_inl_eq_ker_rightHom := by
        ext e
        rw [MonoidHom.mem_ker]
        change _ ↔ S.rightHom (b e) = 1
        rw [← MonoidHom.mem_ker, ← S.range_inl_eq_ker_rightHom]
        constructor
        · rintro ⟨γ, rfl⟩
          exact ⟨a γ, (b.apply_symm_apply _).symm⟩
        · rintro ⟨γ, h⟩
          refine ⟨a.symm γ, ?_⟩
          change b.symm (S.inl (a (a.symm γ))) = e
          rw [a.apply_symm_apply, h, b.symm_apply_apply]
      rightHom_surjective := S.rightHom_surjective.comp b.surjective }
  refine ⟨_, _, inferInstance, Finite.of_equiv _ a.symm.toEquiv, inferInstance, S', a.symm, b,
    fun γ => ?_, fun _ => rfl⟩
  change b (b.symm (S.inl (a (a.symm γ)))) = _
  rw [b.apply_symm_apply, a.apply_symm_apply]

/-- Suppose that for every extension `1 → Γ → E → K → 1` by a finite group `Γ` there is a
homomorphism `ℓ : K → E` whose values commute with the elements of `Γ` such that the composition
`K → E → K` is surjective. Then `K` has no proper normal subgroup of finite index. For the proof,
let `H` be a normal subgroup of finite index. The group `K` permutes the elements of the finite
group `K / H`, and so it acts on the finite group of all functions from `K / H` to a group with two
elements. The semidirect product is an extension of `K`. If there is a homomorphism `ℓ` as above,
then `K` acts trivially, and `H = K` follows. -/
theorem eq_top_of_forall_exists_lift {K : Type u} [Group K]
    (h : ∀ (Γ : Type) (E : Type u) [Group Γ] [Finite Γ] [Group E] (S : GroupExtension Γ E K),
      ∃ ℓ : K →* E, (∀ x γ, Commute (ℓ x) (S.inl γ)) ∧ Function.Surjective (S.rightHom.comp ℓ))
    (H : Subgroup K) (hN : H.Normal) (hF : H.FiniteIndex) : H = ⊤ := by
  classical
  let φ : K →* MulAut (K ⧸ H → Multiplicative (ZMod 2)) := mulAutArrow
  obtain ⟨Γ', E', _, _, _, S', a, b, hab, hb⟩ :=
    exists_extension_mulEquiv (SemidirectProduct.toGroupExtension φ)
  obtain ⟨ℓ, hℓ, hℓ'⟩ := h Γ' E' S'
  rw [Subgroup.eq_top_iff']
  intro x
  obtain ⟨y, hy⟩ := hℓ' x
  let f : K ⧸ H → Multiplicative (ZMod 2) := Pi.mulSingle 1 (Multiplicative.ofAdd 1)
  have h1 : φ x f = f := by
    have h2 := (hℓ y (a f)).map b
    rw [hab] at h2
    have h3 := congrArg SemidirectProduct.left h2.eq
    have hx : (b (ℓ y)).right = x := (hb (ℓ y)).trans hy
    change (b (ℓ y)).left * φ (b (ℓ y)).right f = f * φ 1 (b (ℓ y)).left at h3
    rw [hx, map_one, MulAut.one_apply, mul_comm] at h3
    exact mul_right_cancel h3
  have h2 : f (x⁻¹ • (1 : K ⧸ H)) = Multiplicative.ofAdd 1 :=
    (congrFun h1 1).trans (Pi.mulSingle_eq_same _ _)
  have h3 : x⁻¹ • (1 : K ⧸ H) = 1 := by
    by_contra hne
    have h4 : f (x⁻¹ • (1 : K ⧸ H)) = 1 := Pi.mulSingle_eq_of_ne hne _
    rw [h4] at h2
    exact absurd (congrArg Multiplicative.toAdd h2) (by decide)
  change ((x⁻¹ * 1 : K) : K ⧸ H) = 1 at h3
  rw [mul_one, QuotientGroup.eq_one_iff] at h3
  exact inv_mem_iff.1 h3

/-- If `K` has no proper normal subgroup of finite index, then every finite normal subgroup of `K`
lies in the centre. -/
theorem le_center_of_finite {K : Type*} [Group K]
    (hK : ∀ H : Subgroup K, H.Normal → H.FiniteIndex → H = ⊤) (N : Subgroup K) [N.Normal]
    [Finite N] : N ≤ Subgroup.center K := by
  intro z hz
  rw [Subgroup.mem_center_iff]
  intro x
  have h : (MulAut.conjNormal x : MulAut N) = 1 := MonoidHom.mem_ker.1
    ((Subgroup.eq_top_iff' _).1 (hK (MulAut.conjNormal : K →* MulAut N).ker inferInstance
      inferInstance) x)
  have h1 : x * z * x⁻¹ = z := by
    rw [← MulAut.conjNormal_apply x ⟨z, hz⟩, h, MulAut.one_apply]
  exact mul_inv_eq_iff_eq_mul.1 h1

/-! ### Groups whose extensions by finite groups are trivial -/

/-- Every extension of `K` by a finite group `Γ` is trivial: it has a splitting whose values commute
with the elements of `Γ`. Then the middle group is the direct product of `Γ` and a copy of `K`
(`GroupExtension.exists_mulEquiv_prod`). The definition mentions only groups `Γ` and `E` in two
fixed universes; `P0109.HasTrivialFiniteExtensions.exists_splitting` is the statement for all
universes. -/
def HasTrivialFiniteExtensions (K : Type u) [Group K] : Prop :=
  ∀ (Γ : Type) (E : Type u) [Group Γ] [Finite Γ] [Group E] (S : GroupExtension Γ E K),
    ∃ s : S.Splitting, ∀ (x : K) (γ : Γ), Commute (s x) (S.inl γ)

namespace HasTrivialFiniteExtensions

variable {K : Type u} [Group K]

/-- Every extension of `K` by a finite group has a splitting that commutes with the kernel. -/
theorem exists_splitting (hK : HasTrivialFiniteExtensions K) {Γ : Type v} {E : Type w} [Group Γ]
    [Finite Γ] [Group E] (S : GroupExtension Γ E K) :
    ∃ s : S.Splitting, ∀ (x : K) (γ : Γ), Commute (s x) (S.inl γ) := by
  obtain ⟨Γ', E', _, _, _, S', a, b, hab, hb⟩ := exists_extension_mulEquiv S
  obtain ⟨s, hs⟩ := hK Γ' E' S'
  refine ⟨{ b.toMonoidHom.comp s.toMonoidHom with
    rightInverse_rightHom := fun x => (hb _).trans (s.rightHom_splitting x) }, fun x γ => ?_⟩
  rw [← hab]
  exact (hs x (a γ)).map b

/-- The property passes to isomorphic groups. -/
theorem of_mulEquiv (hK : HasTrivialFiniteExtensions K) {K' : Type v} [Group K'] (e : K ≃* K') :
    HasTrivialFiniteExtensions K' := by
  intro Γ E _ _ _ S
  obtain ⟨s, hs⟩ := hK.exists_splitting (S.relabelQuotient e.symm)
  refine ⟨{ s.toMonoidHom.comp e.symm.toMonoidHom with
    rightInverse_rightHom := fun x => e.symm.injective ?_ }, fun x γ => ?_⟩
  · have h := s.rightHom_splitting (e.symm x)
    rwa [GroupExtension.relabelQuotient_rightHom] at h
  · have h := hs (e.symm x) γ
    rwa [GroupExtension.relabelQuotient_inl] at h

/-- A group whose extensions by finite groups are trivial has no proper normal subgroup of finite
index. -/
theorem eq_top_of_finiteIndex (hK : HasTrivialFiniteExtensions K) (H : Subgroup K)
    (hN : H.Normal) (hF : H.FiniteIndex) : H = ⊤ :=
  eq_top_of_forall_exists_lift (fun Γ E _ _ _ S => let ⟨s, hs⟩ := hK Γ E S
    ⟨s.toMonoidHom, hs, fun x => ⟨x, s.rightHom_splitting x⟩⟩) H hN hF

/-- All homomorphisms from `K` to a finite group are trivial. -/
theorem monoidHom_eq_one (hK : HasTrivialFiniteExtensions K) {Γ : Type*} [Group Γ] [Finite Γ]
    (χ : K →* Γ) : χ = 1 := by
  rw [← MonoidHom.ker_eq_top_iff]
  exact hK.eq_top_of_finiteIndex _ inferInstance inferInstance

/-- Every finite normal subgroup of `K` lies in the centre. -/
theorem le_center_of_finite (hK : HasTrivialFiniteExtensions K) (N : Subgroup K) [N.Normal]
    [Finite N] : N ≤ Subgroup.center K :=
  P0109.le_center_of_finite hK.eq_top_of_finiteIndex N

/-! ### Lifts -/

variable {Γ : Type v} {E : Type w} {G : Type*} [Group Γ] [Finite Γ] [Group E] [Group G]

/-- Two lifts of a homomorphism `K → G` to an extension of `G` by a finite group are equal, if the
values of one of them commute with the elements of the kernel. -/
theorem eq_of_comp_eq (hK : HasTrivialFiniteExtensions K) {S : GroupExtension Γ E G}
    {ℓ ℓ' : K →* E} (h : S.rightHom.comp ℓ' = S.rightHom.comp ℓ)
    (hℓ : ∀ x γ, Commute (ℓ x) (S.inl γ)) : ℓ' = ℓ := by
  have h1 : ∀ x, ∃ γ, S.inl γ = ℓ' x * (ℓ x)⁻¹ := fun x => by
    have h2 : ℓ' x * (ℓ x)⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
      exact DFunLike.congr_fun h x
    exact h2
  choose δ hδ using h1
  -- the quotient of the two lifts is a homomorphism to the kernel
  let χ : K →* Γ := MonoidHom.mk' δ fun x y => S.inl_injective (by
    rw [map_mul, hδ, hδ x, mul_assoc, (hℓ x (δ y)).inv_left.eq, hδ, map_mul, map_mul]
    group)
  ext x
  have h2 : δ x = 1 := DFunLike.congr_fun (hK.monoidHom_eq_one χ) x
  rw [← mul_inv_eq_one, ← hδ, h2, map_one]

/-- Every homomorphism from `K` to `G` has a lift to a given extension of `G` by a finite group such
that the values of the lift commute with the elements of the kernel. -/
theorem exists_lift (hK : HasTrivialFiniteExtensions K) (S : GroupExtension Γ E G) (q : K →* G) :
    ∃ ℓ : K →* E, S.rightHom.comp ℓ = q ∧ ∀ x γ, Commute (ℓ x) (S.inl γ) :=
  let ⟨s, hs⟩ := hK.exists_splitting (S.pullback q)
  GroupExtension.exists_lift_of_splitting_pullback s hs

/-- **Lifts to an extension by a finite group.** Every homomorphism from `K` to `G` has exactly one
lift to a given extension of `G` by a finite group. -/
theorem existsUnique_lift (hK : HasTrivialFiniteExtensions K) (S : GroupExtension Γ E G)
    (q : K →* G) : ∃! ℓ : K →* E, S.rightHom.comp ℓ = q := by
  obtain ⟨ℓ, hℓ, h⟩ := hK.exists_lift S q
  exact ⟨ℓ, hℓ, fun ℓ' hℓ' => hK.eq_of_comp_eq (hℓ'.trans hℓ.symm) h⟩

/-- The values of a homomorphism from `K` to the middle group of an extension by a finite group
commute with the elements of the kernel. -/
theorem commute_lift (hK : HasTrivialFiniteExtensions K) (S : GroupExtension Γ E G) (ℓ : K →* E)
    (x : K) (γ : Γ) : Commute (ℓ x) (S.inl γ) := by
  obtain ⟨ℓ', hℓ', h⟩ := hK.exists_lift S (S.rightHom.comp ℓ)
  rw [hK.eq_of_comp_eq hℓ'.symm h]
  exact h x γ

end HasTrivialFiniteExtensions

/-- Suppose that `K` has no proper normal subgroup of finite index and that every central extension
of `K` by a finite group splits. Then all extensions of `K` by finite groups are trivial. -/
theorem hasTrivialFiniteExtensions_of_central {K : Type u} [Group K]
    (h₁ : ∀ H : Subgroup K, H.Normal → H.FiniteIndex → H = ⊤)
    (h₂ : ∀ (A : Type) (E : Type u) [Group A] [Finite A] [Group E] (S : GroupExtension A E K),
      S.inl.range ≤ Subgroup.center E → Nonempty S.Splitting) : HasTrivialFiniteExtensions K := by
  intro Γ E _ _ _ S
  have hS := GroupExtension.hasCentralizingLifts_of_finite h₁ S
  exact GroupExtension.exists_splitting_of_centralizerExtension hS
    (h₂ (Subgroup.center Γ) (Subgroup.centralizer (S.inl.range : Set E))
      (S.centralizerExtension hS) (GroupExtension.range_inl_centralizerExtension_le_center hS))

/-- All extensions of `K` by finite groups are trivial if and only if `K` has no proper normal
subgroup of finite index and every extension of `K` by a finite group splits. -/
theorem hasTrivialFiniteExtensions_iff {K : Type u} [Group K] :
    HasTrivialFiniteExtensions K ↔
      (∀ H : Subgroup K, H.Normal → H.FiniteIndex → H = ⊤) ∧
        ∀ (Γ : Type) (E : Type u) [Group Γ] [Finite Γ] [Group E] (S : GroupExtension Γ E K),
          Nonempty S.Splitting :=
  ⟨fun hK => ⟨hK.eq_top_of_finiteIndex, fun Γ E _ _ _ S => let ⟨s, _⟩ := hK Γ E S; ⟨s⟩⟩,
    fun h => hasTrivialFiniteExtensions_of_central h.1 fun A E _ _ _ S _ => h.2 A E S⟩

/-! ### Quotients by a central subgroup -/

/-- A homomorphism `q : K → G` is a *central quotient* if it is surjective and its kernel lies in
the centre of `K`. So `G` is isomorphic to the quotient of `K` by a central subgroup. -/
structure IsCentralQuotient {K G : Type*} [Group K] [Group G] (q : K →* G) : Prop where
  /-- The homomorphism is surjective. -/
  surjective : Function.Surjective q
  /-- The kernel lies in the centre. -/
  ker_le_center : q.ker ≤ Subgroup.center K

/-- The homomorphism from `K` to its quotient by a central subgroup is a central quotient. -/
theorem isCentralQuotient_mk' {K : Type*} [Group K] (N : Subgroup K) [N.Normal]
    (hN : N ≤ Subgroup.center K) : IsCentralQuotient (QuotientGroup.mk' N) :=
  ⟨QuotientGroup.mk'_surjective N, (QuotientGroup.ker_mk' N).trans_le hN⟩

/-- If all extensions of `K` by finite groups are trivial, then every surjective homomorphism from
`K` with a finite kernel is a central quotient. -/
theorem HasTrivialFiniteExtensions.isCentralQuotient {K : Type u} {G : Type*} [Group K] [Group G]
    (hK : HasTrivialFiniteExtensions K) {q : K →* G} (hq : Function.Surjective q)
    [Finite q.ker] : IsCentralQuotient q :=
  ⟨hq, hK.le_center_of_finite q.ker⟩

namespace IsCentralQuotient

variable {K : Type u} {G : Type*} [Group K] [Group G] {q : K →* G}

section Graph

variable {Γ : Type v} [Group Γ]

/-- Let `N` be the kernel of `q`, and let `χ` be a homomorphism from `N` to the centre of `Γ`. The
pairs `(χ(z)⁻¹, z)` with `z ∈ N` form a central subgroup of `Γ × K`. -/
def graph (_ : IsCentralQuotient q) (χ : q.ker →* Γ) (hχ : ∀ z γ, Commute (χ z) γ) :
    Subgroup (Γ × K) where
  carrier := {p | ∃ z : q.ker, p = ((χ z)⁻¹, (z : K))}
  mul_mem' := by
    rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
    refine ⟨y * z, Prod.ext ?_ rfl⟩
    change (χ y)⁻¹ * (χ z)⁻¹ = (χ (y * z))⁻¹
    rw [map_mul, mul_inv_rev, (hχ y (χ z)).inv_inv.eq]
  one_mem' := ⟨1, by rw [map_one, inv_one]; rfl⟩
  inv_mem' := by
    rintro _ ⟨z, rfl⟩
    exact ⟨z⁻¹, by rw [map_inv]; rfl⟩

variable (hq : IsCentralQuotient q) {χ : q.ker →* Γ} (hχ : ∀ z γ, Commute (χ z) γ)

theorem graph_le_center : hq.graph χ hχ ≤ Subgroup.center (Γ × K) := by
  rintro _ ⟨z, rfl⟩
  rw [Subgroup.mem_center_iff]
  exact fun p => Prod.ext (hχ z p.1).inv_left.eq.symm
    (Subgroup.mem_center_iff.1 (hq.ker_le_center z.2) p.2)

instance normal_graph : (hq.graph χ hχ).Normal :=
  Subgroup.normal_of_le_center (hq.graph_le_center hχ)

variable (χ) in
/-- Let `q : K → G` be a central quotient with the kernel `N`, and let `χ` be a homomorphism from
`N` to the centre of `Γ`. This is the extension

    1 → Γ → (Γ × K) / {(χ(z)⁻¹, z) : z ∈ N} → G → 1

in which `γ ∈ Γ` is mapped to the class of `(γ,1)`, and the class of `(γ,x)` is mapped to `q(x)`. -/
def extension : GroupExtension Γ ((Γ × K) ⧸ hq.graph χ hχ) G where
  inl := (QuotientGroup.mk' _).comp (MonoidHom.inl Γ K)
  rightHom := QuotientGroup.lift _ (q.comp (MonoidHom.snd Γ K)) (by
    rintro _ ⟨z, rfl⟩
    exact z.2)
  inl_injective := by
    rw [injective_iff_map_eq_one]
    intro γ h
    obtain ⟨z, hz⟩ := (QuotientGroup.eq_one_iff _).1 h
    have h1 : z = 1 := Subtype.ext (congrArg Prod.snd hz).symm
    rw [h1, map_one, inv_one] at hz
    exact congrArg Prod.fst hz
  range_inl_eq_ker_rightHom := by
    ext p
    obtain ⟨⟨γ, x⟩, rfl⟩ := QuotientGroup.mk_surjective p
    constructor
    · rintro ⟨γ', h⟩
      rw [← h]
      exact map_one q
    · intro h
      refine ⟨γ * χ ⟨x, h⟩, QuotientGroup.eq.2 ⟨⟨x, h⟩, Prod.ext ?_ ?_⟩⟩
      · change (γ * χ ⟨x, h⟩)⁻¹ * γ = (χ ⟨x, h⟩)⁻¹
        group
      · change (1 : K)⁻¹ * x = x
        rw [inv_one, one_mul]
  rightHom_surjective := by
    intro g
    obtain ⟨x, rfl⟩ := hq.surjective g
    exact ⟨QuotientGroup.mk (1, x), rfl⟩

theorem extension_inl (γ : Γ) : (hq.extension χ hχ).inl γ = QuotientGroup.mk (γ, 1) :=
  rfl

theorem extension_rightHom (γ : Γ) (x : K) :
    (hq.extension χ hχ).rightHom (QuotientGroup.mk (γ, x)) = q x :=
  rfl

/-- In the extension `P0109.IsCentralQuotient.extension χ`, the class of `(1,z)` is equal to the
class of `(χ(z),1)` for `z ∈ N`. -/
theorem mk_one_eq_extension_inl (z : q.ker) :
    (QuotientGroup.mk (1, (z : K)) : (Γ × K) ⧸ hq.graph χ hχ) =
      (hq.extension χ hχ).inl (χ z) := by
  have h : ((χ z, 1) : Γ × K)⁻¹ * (1, (z : K)) ∈ hq.graph χ hχ := by
    refine ⟨z, Prod.ext ?_ ?_⟩
    · change (χ z)⁻¹ * 1 = (χ z)⁻¹
      rw [mul_one]
    · change (1 : K)⁻¹ * z = z
      rw [inv_one, one_mul]
  exact (QuotientGroup.eq.2 h).symm

/-- The homomorphism `x ↦ (1,x)` from `K` to the middle group of the extension
`P0109.IsCentralQuotient.extension χ` commutes with the elements of `Γ`. -/
theorem commute_mk_extension_inl (x : K) (γ : Γ) :
    Commute (QuotientGroup.mk (1, x) : (Γ × K) ⧸ hq.graph χ hχ) ((hq.extension χ hχ).inl γ) := by
  rw [extension_inl, Commute, SemiconjBy, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    Prod.mk_mul_mk, Prod.mk_mul_mk, one_mul, one_mul, mul_one, mul_one]

end Graph

/-! ### The classification -/

section Classification

variable {Γ : Type v} {E : Type w} [Group Γ] [Group E] {S : GroupExtension Γ E G}

/-- Let `ℓ` be a lift of a homomorphism `q : K → G` to an extension of `G` by `Γ`, and suppose that
the values of `ℓ` commute with the elements of `Γ`. The restriction of `ℓ` to the kernel `N` of `q`
is a homomorphism from `N` to the centre of `Γ`. -/
theorem exists_eq_inl_of_lift {ℓ : K →* E}
    (hℓ : S.rightHom.comp ℓ = q) (hℓΓ : ∀ x γ, Commute (ℓ x) (S.inl γ)) :
    ∃ χ : q.ker →* Γ, (∀ z γ, Commute (χ z) γ) ∧ ∀ z : q.ker, ℓ z = S.inl (χ z) := by
  have h : ∀ z : q.ker, ∃ γ, S.inl γ = ℓ z := fun z => by
    have h1 : ℓ z ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      exact (DFunLike.congr_fun hℓ (z : K)).trans z.2
    exact h1
  choose χ hχ using h
  refine ⟨MonoidHom.mk' χ fun y z => S.inl_injective ?_, fun z γ => ?_, fun z => (hχ z).symm⟩
  · rw [map_mul, hχ, hχ, hχ, ← map_mul]
    rfl
  · have h1 := hℓΓ z γ
    rw [← hχ] at h1
    exact S.inl_injective ((map_mul _ _ _).trans (h1.eq.trans (map_mul _ _ _).symm))

/-- An extension of `G` by `Γ` is equivalent to `P0109.IsCentralQuotient.extension χ` if and only if
the central quotient `q` has a lift that commutes with the elements of `Γ` and that is equal to `χ`
on the kernel of `q`. -/
theorem nonempty_equiv_extension_iff (hq : IsCentralQuotient q) {χ : q.ker →* Γ}
    (hχ : ∀ z γ, Commute (χ z) γ) :
    Nonempty (S.Equiv (hq.extension χ hχ)) ↔
      ∃ ℓ : K →* E, S.rightHom.comp ℓ = q ∧ (∀ x γ, Commute (ℓ x) (S.inl γ)) ∧
        ∀ z : q.ker, ℓ z = S.inl (χ z) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm.toMulEquiv.toMonoidHom.comp
      ((QuotientGroup.mk' _).comp (MonoidHom.inr Γ K)), MonoidHom.ext fun x => ?_, fun x γ => ?_,
      fun z => ?_⟩
    · exact e.symm.rightHom_map (QuotientGroup.mk (1, x))
    · rw [← e.symm.map_inl γ]
      exact (hq.commute_mk_extension_inl hχ x γ).map e.symm.toMulEquiv
    · exact (congrArg e.symm (hq.mk_one_eq_extension_inl hχ z)).trans (e.symm.map_inl _)
  · rintro ⟨ℓ, hℓ, hℓΓ, h⟩
    refine ⟨(GroupExtension.Equiv.ofMonoidHom (QuotientGroup.lift _
      (GroupExtension.prodLift ℓ hℓΓ) ?_) (MonoidHom.ext fun γ => ?_)
      (MonoidHom.ext fun p => ?_)).symm⟩
    · rintro _ ⟨z, rfl⟩
      rw [MonoidHom.mem_ker, GroupExtension.prodLift_apply, h, map_inv, inv_mul_cancel]
    · change GroupExtension.prodLift ℓ hℓΓ (γ, 1) = S.inl γ
      rw [GroupExtension.prodLift_apply, map_one, mul_one]
    · obtain ⟨⟨γ, x⟩, rfl⟩ := QuotientGroup.mk_surjective p
      change S.rightHom (GroupExtension.prodLift ℓ hℓΓ (γ, x)) = q x
      rw [GroupExtension.prodLift_apply, map_mul, S.rightHom_inl, one_mul]
      exact DFunLike.congr_fun hℓ x

/-- **Classification of the extensions by a finite group.** Let `q : K → G` be a central quotient
with the kernel `N`, where all extensions of `K` by finite groups are trivial. For every extension
of `G` by a finite group `Γ` there is exactly one homomorphism `χ` from `N` to the centre of `Γ`
such that the extension is equivalent to

    1 → Γ → (Γ × K) / {(χ(z)⁻¹, z) : z ∈ N} → G → 1. -/
theorem existsUnique_equiv_extension [Finite Γ] (hq : IsCentralQuotient q)
    (hK : HasTrivialFiniteExtensions K) (S : GroupExtension Γ E G) :
    ∃! χ : {χ : q.ker →* Γ // ∀ z γ, Commute (χ z) γ},
      Nonempty (S.Equiv (hq.extension χ.1 χ.2)) := by
  obtain ⟨ℓ, hℓ, hℓΓ⟩ := hK.exists_lift S q
  obtain ⟨χ, hχ, h⟩ := exists_eq_inl_of_lift hℓ hℓΓ
  refine ⟨⟨χ, hχ⟩, (hq.nonempty_equiv_extension_iff hχ).2 ⟨ℓ, hℓ, hℓΓ, h⟩, ?_⟩
  rintro ⟨χ', hχ'⟩ h'
  obtain ⟨ℓ', hℓ', -, h1⟩ := (hq.nonempty_equiv_extension_iff hχ').1 h'
  obtain rfl := hK.eq_of_comp_eq (hℓ'.trans hℓ.symm) hℓΓ
  exact Subtype.ext (MonoidHom.ext fun z => S.inl_injective ((h1 z).symm.trans (h z)))

/-- **Classification of the extensions by a finite commutative group.** Let `q : K → G` be a central
quotient with the kernel `N`, where all extensions of `K` by finite groups are trivial. For every
extension of `G` by a finite commutative group `Γ` there is exactly one homomorphism `χ : N → Γ`
such that the extension is equivalent to

    1 → Γ → (Γ × K) / {(χ(z)⁻¹, z) : z ∈ N} → G → 1. -/
theorem existsUnique_equiv_extension_of_comm {Γ : Type v} [CommGroup Γ] [Finite Γ]
    (hq : IsCentralQuotient q) (hK : HasTrivialFiniteExtensions K) (S : GroupExtension Γ E G) :
    ∃! χ : q.ker →* Γ, Nonempty (S.Equiv (hq.extension χ fun _ _ => Commute.all _ _)) := by
  obtain ⟨χ, hχ, h⟩ := hq.existsUnique_equiv_extension hK S
  exact ⟨χ.1, hχ, fun χ' hχ' => congrArg Subtype.val (h ⟨χ', fun _ _ => Commute.all _ _⟩ hχ')⟩

/-- If a central quotient `q` has a lift `ℓ` that is trivial on the kernel of `q`, then the
extension splits, and there is a splitting `s` with `s(q(x)) = ℓ(x)` for all `x`. -/
theorem exists_splitting_of_lift (hq : IsCentralQuotient q) {ℓ : K →* E}
    (hℓ : S.rightHom.comp ℓ = q) (h : ∀ z : q.ker, ℓ z = 1) :
    ∃ s : S.Splitting, ∀ x, s (q x) = ℓ x := by
  -- the homomorphism `ℓ` factors through `G`
  let s : G →* E := q.liftOfSurjective hq.surjective ⟨ℓ, fun x hx => h ⟨x, hx⟩⟩
  have h1 : ∀ x, s (q x) = ℓ x := fun x => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  refine ⟨{ s with rightInverse_rightHom := fun g => ?_ }, h1⟩
  obtain ⟨x, rfl⟩ := hq.surjective g
  exact (congrArg S.rightHom (h1 x)).trans (DFunLike.congr_fun hℓ x)

/-- **Extensions that split.** Suppose that all extensions of `K` by finite groups are trivial. An
extension of `G` by a finite group that is equivalent to `P0109.IsCentralQuotient.extension χ`
splits if and only if `χ = 1`. -/
theorem nonempty_splitting_iff_eq_one [Finite Γ] (hq : IsCentralQuotient q)
    (hK : HasTrivialFiniteExtensions K) {χ : q.ker →* Γ} {hχ : ∀ z γ, Commute (χ z) γ}
    (h : Nonempty (S.Equiv (hq.extension χ hχ))) : Nonempty S.Splitting ↔ χ = 1 := by
  obtain ⟨ℓ, hℓ, hℓΓ, h1⟩ := (hq.nonempty_equiv_extension_iff hχ).1 h
  constructor
  · rintro ⟨s⟩
    -- the composition of a splitting with `q` is a lift, so it is equal to `ℓ`
    have h2 : s.toMonoidHom.comp q = ℓ := hK.eq_of_comp_eq
      (Eq.trans (MonoidHom.ext fun x => s.rightHom_splitting (q x)) hℓ.symm) hℓΓ
    refine MonoidHom.ext fun z => S.inl_injective ?_
    rw [← h1, ← h2, MonoidHom.one_apply, map_one, MonoidHom.comp_apply, z.2, map_one]
  · rintro rfl
    obtain ⟨s, -⟩ := hq.exists_splitting_of_lift hℓ fun z => (h1 z).trans (map_one _)
    exact ⟨s⟩

end Classification

end IsCentralQuotient

/-! ### Double covers -/

namespace IsDoubleCover

variable {K G : Type*} [Group K] [Group G] {q : K →* G} {ε : K}

/-- A double cover is a central quotient. -/
theorem isCentralQuotient (hq : IsDoubleCover q ε) : IsCentralQuotient q := by
  refine ⟨hq.surjective, fun x hx => ?_⟩
  rcases (hq.eq_one_iff x).1 hx with rfl | rfl
  · exact one_mem _
  · exact Subgroup.mem_center_iff.2 fun y => hq.commute_eps y

/-- The kernel of a double cover is finite. -/
theorem finite_ker (hq : IsDoubleCover q ε) : Finite q.ker := by
  refine ((Set.toFinite ({1, ε} : Set K)).subset fun x hx => ?_).to_subtype
  exact (hq.eq_one_iff x).1 hx

/-- The extensions of the file `Formalized.P0109.DoubleCover` are a special case: if `z = χ(ε)`,
then `P0109.IsDoubleCover.extension z` is equivalent to `P0109.IsCentralQuotient.extension χ`. -/
theorem nonempty_equiv_extension_isCentralQuotient {Γ : Type*} [CommGroup Γ]
    (hq : IsDoubleCover q ε) {z : Γ} (hz : z ^ 2 = 1) {χ : q.ker →* Γ}
    (h : χ ⟨ε, hq.map_eps⟩ = z) :
    Nonempty ((hq.extension z hz).Equiv
      (hq.isCentralQuotient.extension χ fun _ _ => Commute.all _ _)) := by
  obtain ⟨ℓ, hℓ, h1⟩ := (hq.nonempty_equiv_extension_iff
    (hq.range_inl_extension_le_center hz) hz).1 ⟨GroupExtension.Equiv.refl _⟩
  refine (hq.isCentralQuotient.nonempty_equiv_extension_iff _).2 ⟨ℓ, hℓ, fun x γ =>
    GroupExtension.commute_inl (hq.range_inl_extension_le_center hz) _ _, ?_⟩
  rintro ⟨x, hx⟩
  rcases (hq.eq_one_iff x).1 hx with rfl | rfl
  · have h2 : (⟨1, hx⟩ : q.ker) = 1 := rfl
    rw [h2, map_one, map_one]
    exact map_one ℓ
  · rw [h]
    exact h1

end IsDoubleCover

end P0109
