module

public import Formalized.P0060.Triangles
import Formalized.Common.NSOP1.JointExtension
import Mathlib.Combinatorics.Hindman
import Mathlib.Topology.Algebra.Semigroup

/-!
# Types that are independent from a model

Let `E` be a small set in a monster model of an NSOP₁ theory, and suppose that `E` is a good base
(`FirstOrder.Language.IsGoodBase`): the existence axiom is true in the monster model, or `E` is a
model. Let `G` be a group that is type-definable over `E`, and let `X` be a subset of `G` that is
type-definable over `E` such that `x * y ∈ X` for all `x, y ∈ X` that are Kim-independent over `E`.

The main result is `P0060.TypeDefinableGroup.exists_generic`: let `g₁, g₂ ∈ X`, let `g = g₁⁻¹ * g₂`,
and let `C` be a small set. Then there is an element `z` such that `z`, `z⁻¹` and `z * g` belong to
`X` and `z` is Kim-independent from `C` and `g` over `E`.

The proof has the following steps.

* `P0060.TypeDefinableGroup.exists_models`: there are small models `M 0 ⊆ M 1 ⊆ …` that contain `E`
  such that `M (i + 1)` contains a conjugate of `g₁` over `E` whose type over `M i` does not fork
  over `E`. Let `N` be the union of these models.
* `P0060.TypeDefinableGroup.nonforkingSet`: let `D i` be the set of all elements of `X` with
  coordinates in `N` whose type over `M i` does not fork over `E`. We consider the ultrafilters on
  the group that contain all sets `D i`. By
  `P0060.TypeDefinableGroup.exists_forall_mul_mem_nonforkingSet` they form a semigroup.
* `P0060.TypeDefinableGroup.kimIndepSet_of_realizes`: let `a` realize the limit type over `N` of
  such an ultrafilter. Then `a` is Kim-independent from `N` over `E`. So if `a` is Kim-independent
  from `C` over `N`, then it is Kim-independent from `C` over `E`.
* `P0060.exists_isIdempotentUltrafilter`: a theorem of R. Ellis gives idempotent ultrafilters in
  this semigroup. We apply the results of `Formalized.P0060.Triangles` to them.
* `P0060.TypeDefinableGroup.inv_mem_of_realizes`: if `b` realizes the limit type over `N` of such an
  idempotent ultrafilter, then `b⁻¹` belongs to `X`. The element `b` belongs to `X` by
  `P0060.TypeDefinableGroup.mem_of_realizes`.
-/

@[expose] public section

universe u v w w' u₁

open Cardinal FirstOrder FirstOrder.Language Set Filter

namespace P0060

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {E : Set 𝕄} {Γ : Type w'} [Group Γ]

/-! ### Idempotent ultrafilters -/

section Idempotent

attribute [local instance] Ultrafilter.mul Ultrafilter.semigroup

/-- **Idempotent ultrafilters.** Let `D i` be a family of subsets of a group such that for each
`g ∈ D i` there is `j` with `g * h ∈ D i` for all `h ∈ D j`. Let `𝒱` be an ultrafilter that contains
all sets `D i`. Then there is an ultrafilter `𝒲` that contains all sets `D i` such that the product
`𝒰` of `𝒲` and `𝒱` is idempotent. It contains all sets `D i` as well. -/
theorem exists_isIdempotentUltrafilter {ι : Type u₁} {D : ι → Set Γ}
    (hD : ∀ i, ∀ g ∈ D i, ∃ j, ∀ h ∈ D j, g * h ∈ D i) {𝒱 : Ultrafilter Γ}
    (h𝒱 : ∀ i, D i ∈ 𝒱) :
    ∃ 𝒰 𝒲 : Ultrafilter Γ, (∀ i, D i ∈ 𝒰) ∧ (∀ i, D i ∈ 𝒲) ∧ IsIdempotentUltrafilter 𝒰 ∧
      ∀ p : Γ → Prop, (∀ᶠ g in 𝒰, p g) ↔ ∀ᶠ g in 𝒲, ∀ᶠ h in 𝒱, p (g * h) := by
  let S : Set (Ultrafilter Γ) := {𝒲 | ∀ i, D i ∈ 𝒲}
  have hS : IsCompact S := by
    have : S = ⋂ i, {𝒲 | D i ∈ 𝒲} := ext fun 𝒲 => by simp [S]
    rw [this]
    exact (isClosed_iInter fun i => ultrafilter_isClosed_basic _).isCompact
  have hmul : ∀ 𝒰 ∈ S, ∀ 𝒲 ∈ S, 𝒰 * 𝒲 ∈ S := fun 𝒰 h𝒰 𝒲 h𝒲 i => by
    refine (Ultrafilter.eventually_mul 𝒰 𝒲 (· ∈ D i)).2 ?_
    filter_upwards [h𝒰 i] with g hg
    obtain ⟨j, hj⟩ := hD i g hg
    filter_upwards [h𝒲 j] with h hh using hj h hh
  have hcont (𝒲 : Ultrafilter Γ) : Continuous (· * 𝒲) := Ultrafilter.continuous_mul_left 𝒲
  obtain ⟨_, ⟨𝒲, h𝒲, rfl⟩, hidem⟩ := exists_idempotent_in_compact_subsemigroup hcont
    ((· * 𝒱) '' S) ⟨_, mem_image_of_mem _ h𝒱⟩ (hS.image (hcont 𝒱)) (by
      rintro _ ⟨𝒲, h𝒲, rfl⟩ _ ⟨𝒲', h𝒲', rfl⟩
      exact ⟨𝒲 * 𝒱 * 𝒲', hmul _ (hmul _ h𝒲 _ h𝒱) _ h𝒲', mul_assoc _ _ _⟩)
  refine ⟨𝒲 * 𝒱, 𝒲, hmul _ h𝒲 _ h𝒱, h𝒲, fun p => ?_, Ultrafilter.eventually_mul 𝒲 𝒱⟩
  rw [← Ultrafilter.eventually_mul (𝒲 * 𝒱) (𝒲 * 𝒱)]
  exact iff_of_eq (congr_arg (fun 𝒰 : Ultrafilter Γ => ∀ᶠ g in 𝒰, p g) hidem.symm)

end Idempotent

namespace TypeDefinableGroup

variable (G : TypeDefinableGroup L E Γ)

/-- The set `D i` of all elements of `X` with coordinates in the union of the sets `M j` such that
the type of the element over `M i` does not fork over `E`. -/
def nonforkingSet (X : Set Γ) (M : ℕ → Set 𝕄) (i : ℕ) : Set Γ :=
  {a | a ∈ X ∧ G.coordSet a ⊆ ⋃ j, M j ∧ L.ForkIndep E (G.coordSet a) (M i)}

section Nonforking

variable {X : Set Γ} {M : ℕ → Set 𝕄} {𝒱 : Ultrafilter Γ}

/-- An ultrafilter that contains the sets `D i` is concentrated on elements with coordinates in the
union of the sets `M i`. -/
theorem eventually_coordSet_subset_iUnion (h𝒱 : ∀ i, G.nonforkingSet X M i ∈ 𝒱) :
    ∀ᶠ g in 𝒱, G.coordSet g ⊆ ⋃ i, M i :=
  mem_of_superset (h𝒱 0) fun _ h => h.2.1

/-- The realizations of the limit type of an ultrafilter that contains the sets `D i` belong to
`X`. -/
theorem mem_of_realizes (hX : E.TypeDefinable L (G.coord '' X)) (hE : E ⊆ ⋃ i, M i)
    (h𝒱 : ∀ i, G.nonforkingSet X M i ∈ 𝒱) {a : Γ} (ha : G.Realizes 𝒱 (⋃ i, M i) a) : a ∈ X :=
  Realizes.mem hX hE (mem_of_superset (h𝒱 0) fun _ h => h.1) ha

end Nonforking

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [IsNSOP1In L 𝕄]
  [IsGoodBase L E] [SmallerThan κ E]

include κ

/-! ### A sequence of models -/

omit [IsNSOP1In L 𝕄] in
/-- There are small models `M 0 ⊆ M 1 ⊆ …` that contain `E`, and elements `a 0, a 1, …` of the group
with the type of `g` over `E`, such that the coordinates of `a i` belong to `M (i + 1)` and the type
of `a i` over `M i` does not fork over `E`. -/
theorem exists_models (g : Γ) : ∃ (M : ℕ → Set 𝕄) (a : ℕ → Γ), Monotone M ∧
    (∀ i, IsModelSet L (M i)) ∧ (∀ i, SmallerThan κ (M i)) ∧ (∀ i, E ⊆ M i) ∧
    (∀ i, G.coordSet (a i) ⊆ M (i + 1)) ∧ (∀ i, L.ConjOver E (G.coord g) (G.coord (a i))) ∧
    ∀ i, L.ForkIndep E (G.coordSet (a i)) (M i) := by
  have step (P : {P : Set 𝕄 // IsModelSet L P ∧ SmallerThan κ P ∧ E ⊆ P}) :
      ∃ (b : Γ) (Q : {P : Set 𝕄 // IsModelSet L P ∧ SmallerThan κ P ∧ E ⊆ P}), P.1 ⊆ Q.1 ∧
        G.coordSet b ⊆ Q.1 ∧ L.ConjOver E (G.coord g) (G.coord b) ∧
        L.ForkIndep E (G.coordSet b) P.1 := by
    obtain ⟨P, hP, hPs, hEP⟩ := P
    obtain ⟨σ, hσ, hind⟩ := (IsGoodBase.forkIndep_empty L E (G.coordSet g)).exists_fixes
      (forkSmall_isIdealAt E) P
    rw [union_empty] at hσ
    rw [empty_union] at hind
    obtain ⟨f, hf⟩ := G.exists_mulEquiv hσ
    obtain ⟨Q, hQ, hQs, hPQ⟩ := exists_isModelSet_superset (L := L) (P ∪ G.coordSet (f g))
    refine ⟨f g, ⟨Q, hQ, hQs, hEP.trans (subset_union_left.trans hPQ)⟩,
      subset_union_left.trans hPQ, subset_union_right.trans hPQ, ⟨σ, hσ, (hf g).symm⟩, ?_⟩
    rwa [coordSet, hf, range_comp]
  choose b next h₁ h₂ h₃ h₄ using step
  obtain ⟨P, hP, hPs, hEP⟩ := exists_isModelSet_superset (L := L) E
  let M (i : ℕ) := next^[i] ⟨P, hP, hPs, hEP⟩
  have hM (i : ℕ) : M (i + 1) = next (M i) := Function.iterate_succ_apply' next i _
  refine ⟨fun i => (M i).1, fun i => b (M i), monotone_nat_of_le_succ fun i => ?_,
    fun i => (M i).2.1, fun i => (M i).2.2.1, fun i => (M i).2.2.2, fun i => ?_, fun i => h₃ _,
    fun i => h₄ _⟩
  · simpa only [hM] using h₁ (M i)
  · simpa only [hM] using h₂ (M i)

/-! ### Elements that are independent from the models -/

section Models

variable {X : Set Γ} {M : ℕ → Set 𝕄} [∀ i, IsModelSet L (M i)] [∀ i, SmallerThan κ (M i)]
  (hM : Monotone M) (hEM : ∀ i, E ⊆ M i)

include hM hEM

/-- For each element `a` of the set `D i` there is `j` such that `a * b ∈ D i` for all `b ∈ D j`. -/
theorem exists_forall_mul_mem_nonforkingSet
    (hmul : ∀ x ∈ X, ∀ y ∈ X, L.KimIndepSet E (G.coordSet x) (G.coordSet y) → x * y ∈ X)
    {i : ℕ} {a : Γ} (ha : a ∈ G.nonforkingSet X M i) :
    ∃ j, ∀ b ∈ G.nonforkingSet X M j, a * b ∈ G.nonforkingSet X M i := by
  obtain ⟨haX, haM, ha⟩ := ha
  -- the coordinates of `a` belong to one of the models
  obtain ⟨k, hk⟩ := exists_forall_mem_of_monotone hM fun l => haM (mem_range_self l)
  have hsub : G.coordSet a ⊆ M (max i k) :=
    (range_subset_iff.2 hk).trans (hM (le_max_right i k))
  have hsub' : G.coordSet a ∪ M i ⊆ M (max i k) := union_subset hsub (hM (le_max_left i k))
  refine ⟨max i k, fun b ⟨hbX, hbM, hb⟩ => ⟨?_, ?_, ?_⟩⟩
  · exact hmul a haX b hbX (ForkIndep.kimIndepSet (hb.mono_right hsub)).symm
  · have := IsModelSet.iUnion_of_monotone (L := L) hM
    exact G.coordSet_mul_subset_model ((hEM 0).trans (subset_iUnion M 0)) haM hbM
  · have h₁ : L.ForkIndep (E ∪ G.coordSet a) (G.coordSet b) (G.coordSet a ∪ M i) :=
      ForkIndep.mono_base (hb.mono_right hsub') subset_union_left
        (union_subset_union_right _ subset_union_left)
    have h₂ : L.ForkIndep E (G.coordSet a ∪ G.coordSet b) (M i) :=
      ForkIndep.trans_left ha (h₁.mono_right subset_union_right)
    exact h₂.dcl.mono
      (G.coordSet_mul_subset subset_union_left
        (G.coordSet_subset_dcl (subset_union_left.trans subset_union_right))
        (G.coordSet_subset_dcl (subset_union_right.trans subset_union_right)))
      ((subset_union_right.trans (subset_dcl _)).trans subset_union_right)

omit [IsNSOP1In L 𝕄] [IsGoodBase L E] [∀ i, IsModelSet L (M i)] [∀ i, SmallerThan κ (M i)] in
/-- Suppose that the ultrafilter `𝒱` contains all sets `D i`. If `a` realizes the limit type of `𝒱`
over the union of the models `M i`, then `a` is Kim-independent from this union over `E`. -/
theorem kimIndepSet_iUnion_of_realizes {𝒱 : Ultrafilter Γ} (h𝒱 : ∀ i, G.nonforkingSet X M i ∈ 𝒱)
    {a : Γ} (ha : G.Realizes 𝒱 (⋃ i, M i) a) :
    L.KimIndepSet E (G.coordSet a) (⋃ i, M i) := by
  refine IndepOf.iUnion_right hM.directed_le fun i => ?_
  have h : L.KimIndepSet E (∅ ∪ G.coordSet a) (M i) := by
    refine RealizesLimit.indepOf_left ha ((hEM 0).trans (subset_iUnion M 0)) (empty_subset _)
      (subset_iUnion M i) fun X₀ hX₀ _ => ?_
    rw [subset_empty_iff.1 hX₀]
    simp only [empty_union]
    have h₁ : ∀ᶠ g in 𝒱, L.KimIndepSet E (G.coordSet g) (M i) := by
      filter_upwards [h𝒱 i] with g hg using ForkIndep.kimIndepSet hg.2.2
    exact h₁
  rwa [empty_union] at h

/-- Suppose that the ultrafilter `𝒱` contains all sets `D i`. If `a` realizes the limit type of `𝒱`
over the union `N` of the models `M i`, and if `a` is Kim-independent from `C` over `N`, then `a` is
Kim-independent from `C` over `E`. -/
theorem kimIndepSet_of_realizes {𝒱 : Ultrafilter Γ} (h𝒱 : ∀ i, G.nonforkingSet X M i ∈ 𝒱)
    {a : Γ} (ha : G.Realizes 𝒱 (⋃ i, M i) a) {C : Set 𝕄} [SmallerThan κ C]
    (h : L.KimIndepModel (⋃ i, M i) (G.coordSet a) C) : L.KimIndepSet E (G.coordSet a) C := by
  have := IsModelSet.iUnion_of_monotone (L := L) hM
  exact (KimIndepSet.trans_isModelSet ((hEM 0).trans (subset_iUnion M 0))
    (G.kimIndepSet_iUnion_of_realizes hM hEM h𝒱 ha) h).mono_right subset_union_right

/-- Suppose that the idempotent ultrafilter `𝒰` contains all sets `D i`. If `b` realizes the limit
type of `𝒰` over the union of the models `M i`, then `b⁻¹ ∈ X`. -/
theorem inv_mem_of_realizes (hX : E.TypeDefinable L (G.coord '' X))
    (hmul : ∀ x ∈ X, ∀ y ∈ X, L.KimIndepSet E (G.coordSet x) (G.coordSet y) → x * y ∈ X)
    {𝒰 : Ultrafilter Γ} (h𝒰 : ∀ i, G.nonforkingSet X M i ∈ 𝒰) (hidem : IsIdempotentUltrafilter 𝒰)
    {b : Γ} (hb : G.Realizes 𝒰 (⋃ i, M i) b) : b⁻¹ ∈ X := by
  have := IsModelSet.iUnion_of_monotone (L := L) hM
  have hE : E ⊆ ⋃ i, M i := (hEM 0).trans (subset_iUnion M 0)
  -- `a₁ * a₂ ∈ X`, and its inverse realizes the limit type
  obtain ⟨a₁, a₂, h₁, h₂, h, hinv⟩ :=
    G.exists_inv_mul hE (G.eventually_coordSet_subset_iUnion h𝒰) hidem
  have hmem : a₁ * a₂ ∈ X := hmul a₁ (G.mem_of_realizes hX hE h𝒰 h₁) a₂
    (G.mem_of_realizes hX hE h𝒰 h₂) (G.kimIndepSet_of_realizes hM hEM h𝒰 h₁ h)
  -- all realizations are conjugate
  obtain ⟨σ, f, hσ, hf, hfb⟩ := G.exists_mulEquiv_of_conjOver hE (hinv.conjOver hb)
  refine G.mem_of_conjOver hX ⟨σ, hσ.mono hE, ?_⟩ hmem
  rw [← hf, ← hfb, map_inv, inv_inv]

end Models

/-! ### The main result -/

omit [IsGoodBase L E] [SmallerThan κ E] in
/-- Let `N` be a small model that contains `E`, and let both `d` and `y * d` be Kim-independent from
`y` over `N`. For each small set `F` there is an element `d'` such that `d'` is conjugate to `d` and
`y * d'` is conjugate to `y * d` over `N`, and such that both `d'` and `y * d'` are Kim-independent
from `F` over `N`. -/
theorem exists_conjOver_translate {N : Set 𝕄} [IsModelSet L N] [SmallerThan κ N] (hE : E ⊆ N)
    {y d : Γ} (h₁ : L.KimIndepModel N (G.coordSet d) (G.coordSet y))
    (h₂ : L.KimIndepModel N (G.coordSet (y * d)) (G.coordSet y)) (F : Set 𝕄) [SmallerThan κ F] :
    ∃ d', L.ConjOver N (G.coord d) (G.coord d') ∧
      L.ConjOver N (G.coord (y * d)) (G.coord (y * d')) ∧
      L.KimIndepModel N (G.coordSet d') F ∧ L.KimIndepModel N (G.coordSet (y * d')) F := by
  -- joint extension for `y` and the two elements `d` and `y * d`
  obtain ⟨σ, hσ, hi⟩ := KimIndepModel.exists_fixes_forall (M := N) (Y := G.coordSet y)
    (D := fun i : Bool => G.coordSet (bif i then d else y * d))
    (by rintro (_ | _); exacts [h₂.symm, h₁.symm]) F
  -- the inverse of `σ` maps `d` to `d'`
  obtain ⟨f, hf : G.Induces σ.symm f⟩ :=
    G.exists_mulEquiv (hσ.symm.mono (hE.trans subset_union_left))
  have hfN := hσ.symm.mono (subset_union_left : N ⊆ N ∪ G.coordSet y)
  have hfd : f (y * d) = y * f d := by rw [map_mul, hf.apply_eq hσ.symm subset_union_right]
  have key {c : Γ} (hc : L.KimIndepModel N (G.coordSet y ∪ σ '' F) (G.coordSet c)) :
      L.KimIndepModel N (G.coordSet (f c)) F := by
    have h := (hc.symm.mono_right subset_union_right).image_of_fixes kimSmall_isInvariant hfN
    rwa [hf.image_coordSet, Language.Equiv.symm_image_image] at h
  refine ⟨f d, hf.conjOver hfN d, hfd ▸ hf.conjOver hfN (y * d), key (hi true), ?_⟩
  rw [← hfd]
  exact key (hi false)

/-- This is the theorem `exists_generic` below under an additional assumption: `g₁` realizes the
limit type of an ultrafilter `𝒱` over the union of the models `M i`, and there is an ultrafilter `𝒲`
such that the product `𝒰` of `𝒲` and `𝒱` is idempotent and such that `𝒰` and `𝒲` contain all sets
`D i`. -/
theorem exists_generic_of_realizes {X : Set Γ} (hX : E.TypeDefinable L (G.coord '' X))
    (hmul : ∀ x ∈ X, ∀ y ∈ X, L.KimIndepSet E (G.coordSet x) (G.coordSet y) → x * y ∈ X)
    {M : ℕ → Set 𝕄} [∀ i, IsModelSet L (M i)] [∀ i, SmallerThan κ (M i)] (hM : Monotone M)
    (hEM : ∀ i, E ⊆ M i) {𝒰 𝒱 𝒲 : Ultrafilter Γ} (h𝒰 : ∀ i, G.nonforkingSet X M i ∈ 𝒰)
    (h𝒲 : ∀ i, G.nonforkingSet X M i ∈ 𝒲) (hidem : IsIdempotentUltrafilter 𝒰)
    (hprod : ∀ p : Γ → Prop, (∀ᶠ g in 𝒰, p g) ↔ ∀ᶠ g in 𝒲, ∀ᶠ h in 𝒱, p (g * h)) {g₁ g₂ : Γ}
    (h₁ : G.Realizes 𝒱 (⋃ i, M i) g₁) (h₂ : g₂ ∈ X) (C : Set 𝕄) [SmallerThan κ C] :
    ∃ z ∈ X, z⁻¹ ∈ X ∧ L.KimIndepSet E (G.coordSet z) (C ∪ G.coordSet (g₁⁻¹ * g₂)) ∧
      z * (g₁⁻¹ * g₂) ∈ X := by
  have := IsModelSet.iUnion_of_monotone (L := L) hM
  have hE : E ⊆ ⋃ i, M i := (hEM 0).trans (subset_iUnion M 0)
  have h𝒲' := G.eventually_coordSet_subset_iUnion h𝒲
  -- the elements `x`, `y = x * g₁` and `k = x * g₂`
  obtain ⟨x, hx⟩ := G.exists_realizes 𝒲 ((⋃ i, M i) ∪ (G.coordSet g₁ ∪ G.coordSet g₂))
  have hy : G.Realizes 𝒰 (⋃ i, M i) (x * g₁) :=
    (hx.mono (union_subset_union_right _ subset_union_left)).mul hE h𝒲' hprod h₁
  have hk : x * g₂ ∈ X := by
    have hx₂ : L.CoheirIndep (⋃ i, M i) (G.coordSet x) (G.coordSet g₂) :=
      (hx.mono (union_subset_union_right _ subset_union_right)).coheirIndep
        (h𝒲'.mono fun g hg i => hg (mem_range_self i))
    replace hx := hx.mono subset_union_left
    exact hmul x (G.mem_of_realizes hX hE h𝒲 hx) g₂ h₂
      (G.kimIndepSet_of_realizes hM hEM h𝒲 hx hx₂.kimIndepModel)
  -- the element `d'`: it realizes the same limit type as `y`, and so does `y * d'`
  obtain ⟨d, hd, hyd, hdy, hydy⟩ :=
    hy.exists_translate hE (G.eventually_coordSet_subset_iUnion h𝒰) hidem
  obtain ⟨d', hdd', hydd', hd', hyd'⟩ := G.exists_conjOver_translate hE hdy hydy
    ((C ∪ G.coordSet (g₁⁻¹ * g₂)) ∪ G.coordSet (x * g₂))
  replace hd := hd.of_conjOver hdd'
  replace hyd := hyd.of_conjOver hydd'
  have hinv {c : Γ} (hc : G.Realizes 𝒰 (⋃ i, M i) c) : c⁻¹ ∈ X :=
    G.inv_mem_of_realizes hM hEM hX hmul h𝒰 hidem hc
  -- the element `z = d'⁻¹` has the required properties, since `z * g = (y * d')⁻¹ * k`
  refine ⟨d'⁻¹, hinv hd, by rw [inv_inv]; exact G.mem_of_realizes hX hE h𝒰 hd, G.kimIndepSet_inv
    (G.kimIndepSet_of_realizes hM hEM h𝒰 hd (hd'.mono_right subset_union_left)), ?_⟩
  rw [show d'⁻¹ * (g₁⁻¹ * g₂) = (x * g₁ * d')⁻¹ * (x * g₂) by group]
  exact hmul _ (hinv hyd) _ hk (G.kimIndepSet_inv
    (G.kimIndepSet_of_realizes hM hEM h𝒰 hyd (hyd'.mono_right subset_union_right)))

/-- Let `X` be type-definable over `E` and closed under products of elements that are
Kim-independent over `E`. Let `g₁, g₂ ∈ X`, and let `C` be a small set. Then there is `z` in `X` and
in `X⁻¹` that is Kim-independent from `C` and `g₁⁻¹ * g₂` over `E` such that
`z * (g₁⁻¹ * g₂) ∈ X`. -/
theorem exists_generic {X : Set Γ} (hX : E.TypeDefinable L (G.coord '' X))
    (hmul : ∀ x ∈ X, ∀ y ∈ X, L.KimIndepSet E (G.coordSet x) (G.coordSet y) → x * y ∈ X)
    {g₁ g₂ : Γ} (h₁ : g₁ ∈ X) (h₂ : g₂ ∈ X) (C : Set 𝕄) [SmallerThan κ C] :
    ∃ z ∈ X, z⁻¹ ∈ X ∧ L.KimIndepSet E (G.coordSet z) (C ∪ G.coordSet (g₁⁻¹ * g₂)) ∧
      z * (g₁⁻¹ * g₂) ∈ X := by
  obtain ⟨M, a, hM, hMm, hMs, hEM, haM, hag, hai⟩ := G.exists_models g₁
  have hE : E ⊆ ⋃ i, M i := (hEM 0).trans (subset_iUnion M 0)
  -- the limit `𝒱` of the sequence `a`, and the idempotent ultrafilter `𝒰`
  let 𝒱 : Ultrafilter Γ := (hyperfilter ℕ).map a
  have h𝒱 (i : ℕ) : G.nonforkingSet X M i ∈ 𝒱 := by
    have h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a n ∈ G.nonforkingSet X M i := by
      filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop i)] with n hn
      exact ⟨G.mem_of_conjOver hX (hag n) h₁, (haM n).trans (subset_iUnion M _),
        (hai n).mono_right (hM hn)⟩
    exact h
  obtain ⟨𝒰, 𝒲, h𝒰, h𝒲, hidem, hprod⟩ := exists_isIdempotentUltrafilter
    (fun i g hg => G.exists_forall_mul_mem_nonforkingSet hM hEM hmul hg) h𝒱
  -- a conjugate `b` of `g₁` over `E` realizes the limit type of `𝒱`
  obtain ⟨b, hb⟩ := G.exists_realizes 𝒱 (⋃ i, M i)
  have hgb : L.ConjOver E (G.coord g₁) (G.coord b) := by
    have h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), L.ConjOver E (G.coord g₁) (G.coord (a n)) :=
      .of_forall hag
    exact RealizesLimit.conjOver_of_eventually hb hE h
  obtain ⟨σ, f, hσ, hf, rfl⟩ := G.exists_mulEquiv_of_conjOver Subset.rfl hgb
  obtain ⟨z, hz, hz', hzi, hzg⟩ := G.exists_generic_of_realizes hX hmul hM hEM h𝒰 h𝒲 hidem hprod
    hb (G.mem_of_conjOver hX (hf.conjOver hσ g₂) h₂) (σ '' C)
  -- move everything back
  have hback {c : Γ} (hc : c ∈ X) : f.symm c ∈ X :=
    G.mem_of_conjOver hX (hf.symm.conjOver hσ.symm c) hc
  refine ⟨f.symm z, hback hz, by rw [← map_inv]; exact hback hz', ?_, ?_⟩
  · have := hzi.image_of_fixes kimSmallSet_isInvariant hσ.symm
    rwa [image_union, Language.Equiv.symm_image_image, hf.symm.image_coordSet,
      hf.symm.image_coordSet, ← map_inv, ← map_mul, f.symm_apply_apply] at this
  · have := hback hzg
    rwa [map_mul, ← map_inv, ← map_mul f, f.symm_apply_apply] at this

end TypeDefinableGroup

end P0060
