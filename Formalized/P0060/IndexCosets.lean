module

public import Formalized.P0060.LeftIdeal
public import Formalized.P0060.Positive

/-!
# Cosets of Kim-stabilizers

Let `E` be a small set in a monster model of an NSOP₁ theory, and suppose that `E` is a good base
(`FirstOrder.Language.IsGoodBase`): the existence axiom is true in the monster model, or `E` is a
model. Let `G` be a group that is type-definable over `E`. Suppose that there are only few types
over `E`. The main results are the following.

* `P0060.TypeDefinableGroup.exists_forall_exists_mul_mem_kimStab`: there is a type `p` over `E` in
  `G` with the following property: for every `g` in `G` there is an element `x` of `G` that is
  Kim-independent from `g` over `E` such that `x * g ∈ Stab_K(p)`.
* `P0060.TypeDefinableGroup.inv_mul_mem_kimStab_of_sameLascarType`: for every such type `p` we have
  `g * Stab_K(p) = g' * Stab_K(p)` for any two elements `g` and `g'` of `G` with the same Lascar
  strong type over `E`.
* `P0060.TypeDefinableGroup.mul_inv_mem_of_conjOver`: let `E` be a model, and let `H` be a subgroup
  of small index that is type-definable over `E`. If `s` and `t` have the same type over `E`, then
  `s * t⁻¹ ∈ H`.

For the first result we choose small models `M 0 ⊆ M 1 ⊆ …` that contain `E` such that `M (i + 1)`
contains a realization of each type over `E` in `G` that does not fork with `M i` over `E`. We
consider the semigroup of the ultrafilters on `G` whose limit types are independent from the union
`N` of these models, as in `Formalized.P0060.Semigroup`. Let `𝒰` be an idempotent ultrafilter in a
minimal closed left ideal of this semigroup, and let `p` be its limit type over `E`. Every
realization of its limit type over `N` belongs to `S_K(p)`. By minimality, for each `g` in the group
there is `x` with `x * g ∈ Stab_K(p)` that is Kim-independent from `g` over `E`. The independence
theorem for Lascar strong types then gives the second result.
-/

@[expose] public section

universe u v w w' u₁

open Cardinal FirstOrder FirstOrder.Language Set Filter

namespace P0060.TypeDefinableGroup

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {E : Set 𝕄} {Γ : Type w'} [Group Γ]
  (G : TypeDefinableGroup L E Γ) {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]
  [SmallerThan κ E]

/-! ### Automorphisms and Kim-stabilizers -/

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ E] in
variable {G} in
/-- The Kim-stabilizer of a type over `E` is invariant under the automorphisms that fix `E`. -/
theorem Induces.map_mem_kimStab {σ : 𝕄 ≃[L] 𝕄} {f : Γ ≃* Γ} (hf : G.Induces σ f) (hσ : σ.Fixes E)
    {b g : Γ} (hg : g ∈ G.kimStab b) : f g ∈ G.kimStab b := by
  have key {c d : Γ} (h : L.KimIndependent E (G.coord c) (G.coord d)) :
      L.KimIndependent E (G.coord (f c)) (G.coord (f d)) := by
    have := (kimIndependent_iff.1 h).image_of_fixes kimSmallSet_isInvariant hσ
    rw [hf.image_coordSet, hf.image_coordSet] at this
    exact kimIndependent_iff.2 this
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨a, ha, hga, h₁, h₂⟩ := hg
    refine Subgroup.subset_closure ⟨f a, (hf.conjOver hσ a).symm.sameTypeOver.trans ha, ?_, key h₁,
      ?_⟩ <;> rw [← map_mul]
    · exact (hf.conjOver hσ _).symm.sameTypeOver.trans hga
    · exact key h₂
  | one => rw [map_one]; exact one_mem _
  | mul g h _ _ hg hh => rw [map_mul]; exact mul_mem hg hh
  | inv g _ hg => rw [map_inv]; exact inv_mem hg

variable [IsGoodBase L E]

include κ

/-! ### A sequence of models for all types -/

/-- Let `R` be a small set of elements of the group such that every type over `E` in the group is
the type of an element of `R`. There are small models `M 0 ⊆ M 1 ⊆ …` that contain `E` such that,
for every `i`, each type over `E` in the group has a realization with coordinates in `M (i + 1)`
whose type over `M i` does not fork over `E`. -/
theorem exists_models_forall {R : Set Γ} [SmallerThan κ R]
    (hR : ∀ g, ∃ r ∈ R, L.ConjOver E (G.coord g) (G.coord r)) : ∃ M : ℕ → Set 𝕄, Monotone M ∧
      (∀ i, IsModelSet L (M i)) ∧ (∀ i, SmallerThan κ (M i)) ∧ (∀ i, E ⊆ M i) ∧
      ∀ (g : Γ) (i : ℕ), ∃ a : Γ, G.coordSet a ⊆ M (i + 1) ∧
        L.ConjOver E (G.coord g) (G.coord a) ∧ L.ForkIndep E (G.coordSet a) (M i) := by
  have step (P : {P : Set 𝕄 // IsModelSet L P ∧ SmallerThan κ P ∧ E ⊆ P}) :
      ∃ Q : {P : Set 𝕄 // IsModelSet L P ∧ SmallerThan κ P ∧ E ⊆ P}, P.1 ⊆ Q.1 ∧
        ∀ g, ∃ a : Γ, G.coordSet a ⊆ Q.1 ∧ L.ConjOver E (G.coord g) (G.coord a) ∧
          L.ForkIndep E (G.coordSet a) P.1 := by
    obtain ⟨P, hP, hPs, hEP⟩ := P
    have h (g : Γ) : ∃ a : Γ, L.ConjOver E (G.coord g) (G.coord a) ∧
        L.ForkIndep E (G.coordSet a) P := by
      obtain ⟨σ, hσ, hind⟩ := (IsGoodBase.forkIndep_empty L E (G.coordSet g)).exists_fixes
        (forkSmall_isIdealAt E) P
      rw [union_empty] at hσ
      rw [empty_union] at hind
      obtain ⟨f, hf⟩ := G.exists_mulEquiv hσ
      exact ⟨f g, ⟨σ, hσ, (hf g).symm⟩, by rwa [coordSet, hf, range_comp]⟩
    choose a ha ha' using h
    obtain ⟨Q, hQ, hQs, hPQ⟩ :=
      exists_isModelSet_superset (L := L) (P ∪ ⋃ r : R, G.coordSet (a r))
    refine ⟨⟨Q, hQ, hQs, hEP.trans (subset_union_left.trans hPQ)⟩, subset_union_left.trans hPQ,
      fun g => ?_⟩
    obtain ⟨r, hr, hgr⟩ := hR g
    exact ⟨a r, ((subset_iUnion (fun r : R => G.coordSet (a r)) ⟨r, hr⟩).trans
      subset_union_right).trans hPQ, hgr.trans (ha r), ha' r⟩
  choose next h₁ h₂ using step
  obtain ⟨P, hP, hPs, hEP⟩ := exists_isModelSet_superset (L := L) E
  let M (i : ℕ) := next^[i] ⟨P, hP, hPs, hEP⟩
  have hM (i : ℕ) : M (i + 1) = next (M i) := Function.iterate_succ_apply' next i _
  refine ⟨fun i => (M i).1, monotone_nat_of_le_succ fun i => ?_, fun i => (M i).2.1,
    fun i => (M i).2.2.1, fun i => (M i).2.2.2, fun g i => ?_⟩
  · simpa only [hM] using h₁ (M i)
  · simpa only [hM] using h₂ (M i) g

/-! ### Elements that move a given element into the stabilizer -/

variable [IsNSOP1In L 𝕄]

/-- There is a type `p` over `E` in the group with the following property: for every element `g`
there is `x` with `x * g ∈ Stab_K(p)` that is Kim-independent from `g` over `E`. Here we assume that
there is a small set `R` such that every type over `E` in the group is the type of an element
of `R`. -/
theorem exists_forall_exists_mul_mem_kimStab {R : Set Γ} [SmallerThan κ R]
    (hR : ∀ g, ∃ r ∈ R, L.ConjOver E (G.coord g) (G.coord r)) : ∃ b : Γ, ∀ g : Γ, ∃ x : Γ,
      L.KimIndepSet E (G.coordSet x) (G.coordSet g) ∧ x * g ∈ G.kimStab b := by
  obtain ⟨M, hM, hMm, hMs, hEM, hMa⟩ := G.exists_models_forall hR
  have := IsModelSet.iUnion_of_monotone (L := L) hM
  have hE : E ⊆ ⋃ i, M i := (hEM 0).trans (subset_iUnion M 0)
  -- every type over `E` is contained in the limit type of an ultrafilter in the semigroup
  have hlim (g : Γ) : ∃ 𝒱 : Ultrafilter Γ, (∀ i, G.nonforkingSet univ M i ∈ 𝒱) ∧
      ∀ᶠ h in 𝒱, L.ConjOver E (G.coord g) (G.coord h) := by
    choose a haM hag hai using hMa g
    refine ⟨(hyperfilter ℕ).map a, fun i => ?_, ?_⟩
    · have h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a n ∈ G.nonforkingSet univ M i := by
        filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop i)] with n hn
        exact ⟨mem_univ _, (haM n).trans (subset_iUnion M _), (hai n).mono_right (hM hn)⟩
      exact h
    · have h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), L.ConjOver E (G.coord g) (G.coord (a n)) :=
        .of_forall hag
      exact h
  obtain ⟨𝒰, h𝒰, hidem, hmin⟩ := exists_isIdempotentUltrafilter_minimal
    (fun i g hg => G.exists_forall_mul_mem_nonforkingSet hM hEM (X := univ)
      (fun _ _ _ _ _ => mem_univ _) hg) ((hlim 1).imp fun _ h => h.1)
  have h𝒰' := G.eventually_coordSet_subset_iUnion h𝒰
  obtain ⟨b, hb⟩ := G.exists_realizes 𝒰 (⋃ i, M i)
  -- every realization of the limit type over the union of the models belongs to `S_K(p)`
  have hreal {c : Γ} (hc : G.Realizes 𝒰 (⋃ i, M i) c) : c ∈ G.kimStab b := by
    obtain ⟨d, hd, hcd, hdc, hcdc⟩ := hc.exists_translate hE h𝒰' hidem
    exact Subgroup.subset_closure ⟨d, ((hd.conjOver hb).mono hE).sameTypeOver,
      ((hcd.conjOver hb).mono hE).sameTypeOver,
      kimIndependent_iff.2 (G.kimIndepSet_of_realizes hM hEM h𝒰 hd hdc),
      kimIndependent_iff.2 (G.kimIndepSet_of_realizes hM hEM h𝒰 hcd hcdc)⟩
  refine ⟨b, fun g => ?_⟩
  obtain ⟨𝒱, h𝒱, hg𝒱⟩ := hlim g
  obtain ⟨𝒲, h𝒲, hprod⟩ := hmin 𝒱 h𝒱
  have h𝒱' := G.eventually_coordSet_subset_iUnion h𝒱
  have h𝒲' := G.eventually_coordSet_subset_iUnion h𝒲
  -- `x * (h * a)` realizes the limit type of `𝒰`, and `h` has the same type over `E` as `g`
  obtain ⟨a, ha⟩ := G.exists_realizes 𝒰 (⋃ i, M i)
  obtain ⟨h, hh⟩ := G.exists_realizes 𝒱 ((⋃ i, M i) ∪ G.coordSet a)
  obtain ⟨x, hx⟩ := G.exists_realizes 𝒲 ((⋃ i, M i) ∪ (G.coordSet h ∪ G.coordSet (h * a)))
  have hha : G.Realizes (𝒱.bind fun g => 𝒰.map (g * ·)) (⋃ i, M i) (h * a) :=
    hh.mul hE h𝒱' (fun p => Iff.rfl) ha
  have hxha : G.Realizes 𝒰 (⋃ i, M i) (x * (h * a)) :=
    (hx.mono (union_subset_union_right _ subset_union_right)).mul hE h𝒲'
      (fun p => (hprod p).trans Iff.rfl) hha
  have hxh : x * h ∈ G.kimStab b := by
    have := mul_mem (hreal hxha) (inv_mem (hreal ha))
    rwa [show x * (h * a) * a⁻¹ = x * h by group] at this
  have hi : L.KimIndepSet E (G.coordSet x) (G.coordSet h) := by
    have hi : L.CoheirIndep (⋃ i, M i) (G.coordSet x) (G.coordSet h) :=
      (hx.mono (union_subset_union_right _ subset_union_left)).coheirIndep
        (h𝒲'.mono fun g hg i => hg (mem_range_self i))
    exact G.kimIndepSet_of_realizes hM hEM h𝒲 (hx.mono subset_union_left) hi.kimIndepModel
  -- an automorphism maps `h` to `g`
  have hgh : L.ConjOver E (G.coord h) (G.coord g) :=
    (RealizesLimit.conjOver_of_eventually (hh.mono subset_union_left) hE hg𝒱).symm
  obtain ⟨σ, f, hσ, hf, rfl⟩ := G.exists_mulEquiv_of_conjOver Subset.rfl hgh
  refine ⟨f x, ?_, ?_⟩
  · have := hi.image_of_fixes kimSmallSet_isInvariant hσ
    rwa [hf.image_coordSet, hf.image_coordSet] at this
  · rw [← map_mul]
    exact hf.map_mem_kimStab hσ hxh

/-- Let `H` be the Kim-stabilizer of a type with the property in
`P0060.TypeDefinableGroup.exists_forall_exists_mul_mem_kimStab`. If `g` and `g'` have the same
Lascar strong type over `E` and are Kim-independent over `E`, then `g * H = g' * H`. -/
theorem inv_mul_mem_kimStab_of_kimIndepSet {b : Γ} (hb : ∀ g : Γ, ∃ x : Γ,
      L.KimIndepSet E (G.coordSet x) (G.coordSet g) ∧ x * g ∈ G.kimStab b) {g g' : Γ}
    (h : L.SameLascarType E (G.coord g) (G.coord g'))
    (hi : L.KimIndepSet E (G.coordSet g) (G.coordSet g')) : g⁻¹ * g' ∈ G.kimStab b := by
  obtain ⟨x, hxg, hx⟩ := hb g
  -- the image `f x` of `x` has the same Lascar strong type as `x`, and `f g = g'`
  obtain ⟨σ, hσ, hσg, hσL⟩ := h.exists_fixes
  obtain ⟨f, hf : G.Induces σ f⟩ := G.exists_mulEquiv hσ
  obtain rfl : f g = g' := G.coord_injective ((hf g).trans hσg)
  have hxL : L.SameLascarType E (G.coord x) (G.coord (f x)) := by
    rw [hf x]
    exact hσL.comp (G.coord x)
  have hxg' : L.KimIndepSet E (G.coordSet (f x)) (G.coordSet (f g)) := by
    have := hxg.image_of_fixes kimSmallSet_isInvariant hσ
    rwa [hf.image_coordSet, hf.image_coordSet] at this
  have hx' : f x * f g ∈ G.kimStab b := by
    rw [← map_mul]
    exact hf.map_mem_kimStab hσ hx
  -- models that contain `g` and `f g`, and an amalgam `z` of the types of `x` and `f x`
  obtain ⟨N₀, _, _, hN₀, hN₀g, hN₀x, -⟩ := KimIndepSet.exists_isModelSet_three hi hxg.symm hxg.symm
  obtain ⟨N₁, _, _, hN₁, hN₁N, hN₁x, -⟩ :=
    KimIndepSet.exists_isModelSet_three hN₀g.symm hxg'.symm hxg'.symm
  have hE₀ : E ⊆ N₀ := subset_union_left.trans hN₀
  have hE₁ : E ⊆ N₁ := subset_union_left.trans hN₁
  obtain ⟨_, ⟨σ₀, hσ₀, rfl⟩, ⟨σ₁, hσ₁, hσ₁₀⟩, -, -⟩ :=
    hN₁N.symm.exists_conjOver_models hE₀ hE₁ hxL hN₀x.symm hN₁x.symm
  obtain ⟨f₀, hf₀ : G.Induces σ₀ f₀⟩ := G.exists_mulEquiv (hσ₀.mono hE₀)
  obtain ⟨f₁, hf₁ : G.Induces σ₁ f₁⟩ := G.exists_mulEquiv (hσ₁.mono hE₁)
  have hz : f₁ (f x) = f₀ x := G.coord_injective ((hf₁ _).trans (hσ₁₀.trans (hf₀ x).symm))
  have h₀ : f₀ x * g ∈ G.kimStab b := by
    have := hf₀.map_mem_kimStab (hσ₀.mono hE₀) hx
    rwa [map_mul, hf₀.apply_eq hσ₀ (subset_union_right.trans hN₀)] at this
  have h₁ : f₀ x * f g ∈ G.kimStab b := by
    have := hf₁.map_mem_kimStab (hσ₁.mono hE₁) hx'
    rwa [map_mul, hf₁.apply_eq hσ₁ (subset_union_right.trans hN₁), hz] at this
  have := mul_mem (inv_mem h₀) h₁
  rwa [show (f₀ x * g)⁻¹ * (f₀ x * f g) = g⁻¹ * f g by group] at this

/-- Let `C` be a small set. Every element `g` of the group has a conjugate with the same Lascar
strong type over `E` that is Kim-independent from `C` over `E`. -/
theorem exists_sameLascarType_kimIndepSet (g : Γ) (C : Set 𝕄) [SmallerThan κ C] : ∃ g' : Γ,
    L.SameLascarType E (G.coord g) (G.coord g') ∧ L.KimIndepSet E (G.coordSet g') C := by
  -- a model `N` that is independent from `C`, and a coheir over `N` of the type of `g` over `N`
  have h₀ : L.KimIndepSet E ∅ C :=
    kimIndepSet_of_subset_dcl (IsGoodBase.forkIndep_empty L E C).kimIndepSet.symm
      (empty_subset _) ((subset_union_right.trans (subset_dcl _)))
  obtain ⟨N, hN, _, hEN, hNC, -, -⟩ := KimIndepSet.exists_isModelSet_three h₀ h₀ h₀
  replace hEN : E ⊆ N := subset_union_left.trans hEN
  obtain ⟨𝒰, h𝒰, hg⟩ := exists_ultrafilter_of_isModelSet L N (G.coord g)
  obtain ⟨a, ha⟩ := exists_realizesLimit L 𝒰 (N ∪ C)
  have hag : L.ConjOver N (G.coord g) a := hg.conjOver (ha.mono subset_union_left)
  obtain ⟨σ, hσ, rfl⟩ := hag
  obtain ⟨f, hf : G.Induces σ f⟩ := G.exists_mulEquiv (hσ.mono hEN)
  rw [← hf] at ha
  refine ⟨f g, ?_, ?_⟩
  · rw [hf]
    exact .of_fixes hEN hσ _
  · have h₁ : L.KimIndepModel N C (G.coordSet (f g)) := (ha.coheirIndep h𝒰).kimIndepModel.symm
    exact KimIndepSet.symm
      ((KimIndepSet.trans_isModelSet hEN hNC.symm h₁).mono_right subset_union_right)

/-- Let `H` be the Kim-stabilizer of a type with the property in
`P0060.TypeDefinableGroup.exists_forall_exists_mul_mem_kimStab`. If `g` and `g'` have the same
Lascar strong type over `E`, then `g * H = g' * H`. -/
theorem inv_mul_mem_kimStab_of_sameLascarType {b : Γ} (hb : ∀ g : Γ, ∃ x : Γ,
      L.KimIndepSet E (G.coordSet x) (G.coordSet g) ∧ x * g ∈ G.kimStab b) {g g' : Γ}
    (h : L.SameLascarType E (G.coord g) (G.coord g')) : g⁻¹ * g' ∈ G.kimStab b := by
  obtain ⟨c, hgc, hc⟩ := G.exists_sameLascarType_kimIndepSet (E := E) g
    (G.coordSet g ∪ G.coordSet g')
  have h₁ := G.inv_mul_mem_kimStab_of_kimIndepSet hb hgc
    (KimIndepSet.symm (hc.mono_right subset_union_left))
  have h₂ := G.inv_mul_mem_kimStab_of_kimIndepSet hb (h.symm.trans hgc)
    (KimIndepSet.symm (hc.mono_right subset_union_right))
  have := mul_mem h₁ (inv_mem h₂)
  rwa [show g⁻¹ * c * (g'⁻¹ * c)⁻¹ = g⁻¹ * g' by group] at this

/-! ### Subgroups of small index over a model -/

omit [IsGoodBase L E] [IsNSOP1In L 𝕄] in
/-- Let `E` be a model, and let `H` be a subgroup of small index that is type-definable over `E`. If
`s` and `t` have the same type over `E`, then `s * t⁻¹ ∈ H`.

Let `r` be an element whose type over `E`, `s`, `t` and representatives of the cosets of `H` is
finitely satisfiable in `E` and extends the type of `s` over `E`. Some representative `c` satisfies
`r * c ∈ H`. Choose `r'` like `r`, but over `r` as well. Then `r' * c ∈ H`, and so `r' * r⁻¹ ∈ H`.
Since `r`, `s` and `t` have the same type over `E` and `r'`, both `r' * s⁻¹` and `r' * t⁻¹` belong
to `H`. -/
theorem mul_inv_mem_of_conjOver [IsModelSet L E] {H : Subgroup Γ} [SmallerThan κ (Γ ⧸ H)]
    (hH : E.TypeDefinable L (G.coord '' (H : Set Γ))) {s t : Γ}
    (h : L.ConjOver E (G.coord s) (G.coord t)) : s * t⁻¹ ∈ H := by
  obtain ⟨𝒰, h𝒰, hs⟩ := exists_ultrafilter_of_isModelSet L E (G.coord s)
  -- an element that realizes the limit type of `𝒰` belongs to the group
  have hlim (B : Set 𝕄) [SmallerThan κ B] (hB : E ⊆ B) : ∃ r : Γ, L.RealizesLimit 𝒰 B (G.coord r) ∧
      L.ConjOver E (G.coord s) (G.coord r) := by
    obtain ⟨a, ha⟩ := exists_realizesLimit L 𝒰 B
    obtain ⟨σ, hσ, rfl⟩ := hs.conjOver (ha.mono hB)
    obtain ⟨f, hf : G.Induces σ f⟩ := G.exists_mulEquiv hσ
    exact ⟨f s, by rwa [hf], ⟨σ, hσ, (hf s).symm⟩⟩
  let C : Set 𝕄 := ⋃ q : Γ ⧸ H, G.coordSet q.out
  obtain ⟨r, hr, hsr⟩ := hlim (E ∪ C) subset_union_left
  obtain ⟨r', hr', -⟩ := hlim (E ∪ (C ∪ (G.coordSet r ∪ (G.coordSet s ∪ G.coordSet t))))
    subset_union_left
  have hsub {B B' : Set 𝕄} (h : B' ⊆ B) : E ∪ B' ⊆ E ∪ B := union_subset_union_right _ h
  -- the coset of `r`
  let c : Γ := ((r⁻¹ : Γ) : Γ ⧸ H).out
  have hc : r * c ∈ H := by
    have := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((r⁻¹ : Γ) : Γ ⧸ H))
    have := H.inv_mem this
    rwa [show (c⁻¹ * r⁻¹)⁻¹ = r * c by group] at this
  have hcC : G.coordSet c ⊆ E ∪ C :=
    (subset_iUnion (fun q : Γ ⧸ H => G.coordSet q.out) ((r⁻¹ : Γ) : Γ ⧸ H)).trans subset_union_right
  have hr'c : r' * c ∈ H := by
    obtain ⟨σ, f, hσ, hf, hfr⟩ := G.exists_mulEquiv_of_conjOver (B := E ∪ C) subset_union_left
      (hr.conjOver (hr'.mono (hsub subset_union_left)))
    have := G.mem_of_conjOver hH (hf.conjOver (hσ.mono subset_union_left) (r * c)) hc
    rwa [map_mul, hfr, hf.apply_eq hσ hcC] at this
  have hr'r : r' * r⁻¹ ∈ H := by
    have := H.mul_mem hr'c (H.inv_mem hc)
    rwa [show r' * c * (r * c)⁻¹ = r' * r⁻¹ by group] at this
  -- `r` and `a` have the same type over `E` and `r'`, for `a = s` and for `a = t`
  have key {a : Γ} (hra : L.ConjOver E (G.coord r) (G.coord a))
      (ha : G.coordSet a ⊆ G.coordSet s ∪ G.coordSet t) : r' * a⁻¹ ∈ H := by
    have hra' : L.ConjOver (E ∪ range (G.coord r')) (G.coord r) (G.coord a) :=
      hr'.conjOver_union h𝒰 subset_union_left
        (fun i => .inr (.inr (.inl (mem_range_self i))))
        (fun i => .inr (.inr (.inr (ha (mem_range_self i))))) hra
    obtain ⟨σ, f, hσ, hf, hfr', hfr⟩ := G.exists_induces_of_conjOver Subset.rfl hra'
    have := G.mem_of_conjOver hH (hf.conjOver hσ (r' * r⁻¹)) hr'r
    rwa [map_mul, map_inv, hfr', hfr] at this
  have h₁ := key hsr.symm subset_union_left
  have h₂ := key (hsr.symm.trans h) subset_union_right
  have := H.mul_mem (H.inv_mem h₁) h₂
  rwa [show (r' * s⁻¹)⁻¹ * (r' * t⁻¹) = s * t⁻¹ by group] at this

end P0060.TypeDefinableGroup
