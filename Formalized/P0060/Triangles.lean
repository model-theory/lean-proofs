module

public import Formalized.P0060.Groups
import Formalized.Common.NSOP1.JointExtension

/-!
# Idempotent types and triangles

Let `G` be a group that is type-definable over `E` in a monster model of an NSOP₁ theory, and let
`M` be a small model that contains `E`. Let `𝒱` be an idempotent ultrafilter on the group that is
concentrated on elements with coordinates in `M`, and let `p` be its limit type over `M`. The
existence axiom is not needed.

* `P0060.TypeDefinableGroup.Realizes.exists_translate`: for each realization `b` of `p` there is a
  realization `d` of `p` such that `b * d` realizes `p` as well, and such that both `d` and `b * d`
  are Kim-independent from `b` over `M`.
* `P0060.TypeDefinableGroup.exists_inv_mul`: there are realizations `a`, `b` of `p` that are
  Kim-independent over `M` such that `(a * b)⁻¹` realizes `p`.

This is the proposition on idempotent types in the paper. As in the paper, the elements belong to
the sides of a triangle with the vertices `x₀`, `x₁`, `z`.

* `P0060.TypeDefinableGroup.IsEdge`: a pair `x, x'` is an edge over a model `N` that contains `M` if
  `x⁻¹ * x'` realizes `p`, if `x` and `x'` have the same type over `N`, and if certain independence
  conditions hold.
* `P0060.TypeDefinableGroup.exists_isEdge`: there is an edge over some small model `N`.
* `P0060.TypeDefinableGroup.IsEdge.exists_triangle`: two edges `x₀, x₁` and `x₁, z₁` can be
  completed to a triangle.

The proof uses Kim-independence only over models. To find an edge, we choose a pair `x, x * e`,
where `e` realizes `p` and `x` realizes the limit type over `M` and `e`. This pair is an edge over a
model `N` that is constructed as the union of models `P₀ ⊆ P₁ ⊆ …` with elements `yₙ` in `Pₙ` that
approximate `x` (`P0060.TypeDefinableGroup.IsApprox`): the quotient `r = yₙ⁻¹ * x` realizes the
limit type over `M` and `e`, and the type of `Pₙ` over `M`, `r` and `e` is finitely satisfiable in
`M`. Since `𝒱` is idempotent, we can write `r` as a product `t * r'` such that `r'` has the same
properties as `r`, and the next approximation of `x` is `yₙ₊₁ = yₙ * t`.

A triangle is obtained by amalgamation over two models `N₀` and `N₁` that contain `N` and `x₀`, or
`N` and `x₁`. The model `N₀` has to be Kim-independent over `N` from several elements that can
depend on each other, for example from `x₁` and from `x₀⁻¹ * x₁`. Such a model exists by the theorem
on joint extensions (`FirstOrder.Language.KimIndepModel.exists_isModelSet_three`), and the same is
true for `N₁`.
-/

@[expose] public section

universe u v w w'

open Cardinal FirstOrder FirstOrder.Language Set Filter

namespace P0060

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {E M : Set 𝕄} {Γ : Type w'} [Group Γ]

/-- The ultrafilter `𝒱` on a group is **idempotent**: a set belongs to `𝒱` if and only if it
contains `g * h` for `𝒱`-almost all `g` and `𝒱`-almost all `h`. -/
def IsIdempotentUltrafilter (𝒱 : Ultrafilter Γ) : Prop :=
  ∀ p : Γ → Prop, (∀ᶠ g in 𝒱, p g) ↔ ∀ᶠ g in 𝒱, ∀ᶠ h in 𝒱, p (g * h)

namespace TypeDefinableGroup

section BigMonster

variable {G : TypeDefinableGroup L E Γ} {κ : Cardinal.{w}} [BigMonster L κ 𝕄]
  [RegularUncountable κ] {𝒱 : Ultrafilter Γ}

include κ

/-! ### Products of realizations -/

variable [SmallerThan κ M]

/-- **Decomposition.** Let `𝒱` be idempotent and concentrated on elements with coordinates in `M`.
Let `r` realize the limit type of `𝒱` over `M` and `e`, and let the type of `P` over `M`, `r` and
`e` be finitely satisfiable in `M`. Then `r` is a product `t * r'` such that `r'` realizes the limit
type over `M` and `e`, such that `t` realizes it over `M`, `e` and `r'`, and such that the type of
`P` over `M`, `t`, `e` and `r'` is finitely satisfiable in `M`. -/
theorem Realizes.exists_mul_eq (hE : E ⊆ M) (h𝒱 : ∀ᶠ g in 𝒱, G.coordSet g ⊆ M)
    (hidem : IsIdempotentUltrafilter 𝒱) {r e : Γ} (hr : G.Realizes 𝒱 (M ∪ G.coordSet e) r)
    {P : Set 𝕄} [SmallerThan κ P] (hP : L.CoheirIndep M P (G.coordSet r ∪ G.coordSet e)) :
    ∃ t r' : Γ, t * r' = r ∧ G.Realizes 𝒱 (M ∪ (G.coordSet e ∪ G.coordSet r')) t ∧
      G.Realizes 𝒱 (M ∪ G.coordSet e) r' ∧
      L.CoheirIndep M P (G.coordSet t ∪ (G.coordSet e ∪ G.coordSet r')) := by
  have : SmallerThan κ E := .of_subset hE
  have hE' : E ⊆ M ∪ G.coordSet e := hE.trans subset_union_left
  -- a product of two independent realizations has the same type over `M` and `e` as `r`
  obtain ⟨r₀, hr₀⟩ := G.exists_realizes 𝒱 (M ∪ G.coordSet e)
  obtain ⟨t₀, ht₀⟩ := G.exists_realizes 𝒱 (M ∪ G.coordSet e ∪ G.coordSet r₀)
  have htr : G.Realizes 𝒱 (M ∪ G.coordSet e) (t₀ * r₀) :=
    ht₀.mul hE' (h𝒱.mono fun g hg => hg.trans subset_union_left) hidem hr₀
  obtain ⟨σ, f, hσ, hf, hfr⟩ := G.exists_mulEquiv_of_conjOver hE' (htr.conjOver hr)
  -- by extension we can move the factors over `M`, `r` and `e` such that the last condition holds
  obtain ⟨τ, hτ, hτP⟩ := IndepOf.exists_fixes (coheirSmall_isIdealAt M) hP
    (G.coordSet (f t₀) ∪ G.coordSet (f r₀))
  have hτ := hτ.symm
  obtain ⟨f', hf' : G.Induces τ.symm f'⟩ :=
    G.exists_mulEquiv (hτ.mono (hE.trans subset_union_left))
  have hσM : σ.Fixes M := hσ.mono subset_union_left
  have hτM : τ.symm.Fixes M := hτ.mono subset_union_left
  have he : f e = e := hf.apply_eq hσ subset_union_right
  have he' : f' e = e := hf'.apply_eq hτ (subset_union_right.trans subset_union_right)
  have hr' : f' r = r := hf'.apply_eq hτ (subset_union_left.trans subset_union_right)
  refine ⟨f' (f t₀), f' (f r₀), by rw [← map_mul, ← map_mul, hfr, hr'], ?_, ?_, ?_⟩
  · have := hf'.realizes hτM h𝒱 (hf.realizes hσM h𝒱 ht₀)
    simpa only [image_union, hσM.image_eq, hτM.image_eq, hf.image_coordSet, hf'.image_coordSet, he,
      he', union_assoc] using this
  · have := hf'.realizes hτM h𝒱 (hf.realizes hσM h𝒱 hr₀)
    simpa only [image_union, hσM.image_eq, hτM.image_eq, hf.image_coordSet, hf'.image_coordSet, he,
      he'] using this
  · have := hτP.image_of_fixes coheirSmall_isInvariant hτM
    simp only [image_union, FirstOrder.Language.Equiv.symm_image_image, hf'.image_coordSet, he',
      hr'] at this
    exact this.mono_right (by grind)

/-! ### Approximations -/

/-- Let `P` be a small model that contains `M`, and let `y` be an element with coordinates in `P`.
Then `P, y` is an **approximation** of the pair `x, e` if `y⁻¹ * x` realizes the limit type of `𝒱`
over `M` and `e`, and if the type of `P` over `M`, `y⁻¹ * x` and `e` is finitely satisfiable in `M`.
-/
structure IsApprox (G : TypeDefinableGroup L E Γ) (κ : Cardinal.{w}) (𝒱 : Ultrafilter Γ) (M : Set 𝕄)
    (x e : Γ) (P : Set 𝕄) (y : Γ) : Prop where
  isModelSet : IsModelSet L P
  smallerThan : SmallerThan κ P
  subset : M ⊆ P
  coordSet_subset : G.coordSet y ⊆ P
  realizes : G.Realizes 𝒱 (M ∪ G.coordSet e) (y⁻¹ * x)
  coheirIndep : L.CoheirIndep M P (G.coordSet (y⁻¹ * x) ∪ G.coordSet e)

/-- Let `e` realize the limit type of the idempotent ultrafilter `𝒱` over `M`. If `P, y` is an
approximation of `x, e`, then `x` and `x * e` are conjugate over `P`. -/
theorem IsApprox.conjOver_mul (hE : E ⊆ M) (h𝒱 : ∀ᶠ g in 𝒱, G.coordSet g ⊆ M)
    (hidem : IsIdempotentUltrafilter 𝒱) {x e : Γ} (he : G.Realizes 𝒱 M e) {P : Set 𝕄} {y : Γ}
    (h : G.IsApprox κ 𝒱 M x e P y) : L.ConjOver P (G.coord x) (G.coord (x * e)) := by
  obtain ⟨_, _, hMP, hy, hr, hP⟩ := h
  have hx : y * (y⁻¹ * x) = x := mul_inv_cancel_left y x
  generalize y⁻¹ * x = r at *
  subst hx
  -- the elements `r` and `r * e` are conjugate over `M`, and so they are conjugate over `P`
  have h₁ : L.ConjOver M (G.coord r) (G.coord (r * e)) :=
    (hr.mono subset_union_left).conjOver (hr.mul hE h𝒱 hidem he)
  have hD := subset_dcl (L := L) (M ∪ (G.coordSet r ∪ G.coordSet e))
  simp only [union_subset_iff] at hD
  have h₂ : L.CoheirIndep M P (range (G.coord r) ∪ range (G.coord (r * e))) :=
    (hP.dcl_right (coheirSmall_isIdealAt M)).mono_right (union_subset hD.2.1
      (G.coordSet_mul_subset (hE.trans subset_union_left) hD.2.1 hD.2.2))
  obtain ⟨σ, f, hσ, hf, hfr⟩ := G.exists_mulEquiv_of_conjOver (hE.trans subset_union_left)
    (h₂.conjOver h₁)
  have hσ := hσ.mono subset_union_right
  have := hf.conjOver hσ (y * r)
  rwa [map_mul, hfr, hf.apply_eq hσ hy, ← mul_assoc] at this

/-- **The next approximation.** Let `e` realize the limit type of the idempotent ultrafilter `𝒱`
over `M`, and let `P, y` be an approximation of `x, e`. Then there is an approximation `P', y'` with
`P ⊆ P'` such that `x` and `y'` are conjugate over `P` and `x * e`, and also over `P` and `e`. -/
theorem IsApprox.exists_next [IsModelSet L M] (hE : E ⊆ M) (h𝒱 : ∀ᶠ g in 𝒱, G.coordSet g ⊆ M)
    (hidem : IsIdempotentUltrafilter 𝒱) {x e : Γ} (he : G.Realizes 𝒱 M e) {P : Set 𝕄} {y : Γ}
    (h : G.IsApprox κ 𝒱 M x e P y) : ∃ (P' : Set 𝕄) (y' : Γ), G.IsApprox κ 𝒱 M x e P' y' ∧ P ⊆ P' ∧
      L.ConjOver (P ∪ G.coordSet (x * e)) (G.coord x) (G.coord y') ∧
      L.ConjOver (P ∪ G.coordSet e) (G.coord x) (G.coord y') := by
  obtain ⟨_, _, hMP, hy, hr, hP⟩ := h
  have hx : y * (y⁻¹ * x) = x := mul_inv_cancel_left y x
  generalize y⁻¹ * x = r at *
  subst hx
  -- we write `r` as a product `t * r'`; the next element is `y * t`
  obtain ⟨t, r', rfl, ht, hr', hPt⟩ := hr.exists_mul_eq hE h𝒱 hidem hP
  have hEA : E ⊆ M ∪ (G.coordSet t ∪ (G.coordSet e ∪ G.coordSet r')) := hE.trans subset_union_left
  have hPD := hPt.dcl_right (coheirSmall_isIdealAt M)
  have hD := subset_dcl (L := L) (M ∪ (G.coordSet t ∪ (G.coordSet e ∪ G.coordSet r')))
  simp only [union_subset_iff] at hD
  obtain ⟨-, htD, heD, hrD⟩ := hD
  -- the elements `t * r'` and `t` are conjugate over `M` and `e`, and over `M` and `t * r' * e`
  have h₁ : L.ConjOver (M ∪ G.coordSet e) (G.coord (t * r')) (G.coord t) :=
    hr.conjOver (ht.mono (by grind))
  have h₂ : L.ConjOver (M ∪ G.coordSet (t * r' * e)) (G.coord (t * r')) (G.coord t) := by
    have ht' : G.Realizes 𝒱 (M ∪ G.coordSet (r' * e)) t := by
      have hD := subset_dcl (L := L) (M ∪ (G.coordSet e ∪ G.coordSet r'))
      simp only [union_subset_iff] at hD
      exact RealizesLimit.mono (RealizesLimit.dcl ht) (union_subset hD.1
        (G.coordSet_mul_subset (hE.trans subset_union_left) hD.2.2 hD.2.1))
    obtain ⟨σ, f, hσ, hf, hfr, hfe⟩ := hr.exists_induces hE h𝒱 he ht' (hr'.mul hE h𝒱 hidem he)
    have h : f (t * r' * e) = t * r' * e := by rw [map_mul, hfr, hfe, mul_assoc]
    exact ⟨σ, hσ.union (hf.fixes h), by rw [← hf, hfr]⟩
  -- so they are conjugate over `P` as well, and we can multiply with `y`
  have key {c : Γ}
      (hc : G.coordSet c ⊆ L.dcl 𝕄 (M ∪ (G.coordSet t ∪ (G.coordSet e ∪ G.coordSet r'))))
      (h : L.ConjOver (M ∪ G.coordSet c) (G.coord (t * r')) (G.coord t)) :
      ∃ (σ : 𝕄 ≃[L] 𝕄) (f : Γ ≃* Γ), σ.Fixes P ∧ G.Induces σ f ∧ f c = c ∧
        f (y * (t * r')) = y * t := by
    have hP' : L.CoheirIndep M P (G.coordSet (t * r') ∪ G.coordSet t ∪ G.coordSet c) :=
      hPD.mono_right (union_subset (union_subset (G.coordSet_mul_subset hEA htD hrD) htD) hc)
    obtain ⟨σ, f, hσ, hf, hfc, hfr⟩ := G.exists_induces_of_conjOver
      (hE.trans subset_union_left) (hP'.conjOver_union h)
    have hσ := hσ.mono subset_union_right
    exact ⟨σ, f, hσ, hf, hfc, by rw [map_mul, hf.apply_eq hσ hy, hfr]⟩
  -- the next model
  have h₃ : L.CoheirIndep M (G.coordSet t ∪ P) (G.coordSet e ∪ G.coordSet r') :=
    (RealizesLimit.coheirIndep ht (h𝒱.mono fun g hg i => hg (mem_range_self i))).trans_left hPt
  obtain ⟨Q, _, _, hQ⟩ := exists_isModelSet_superset (L := L) (G.coordSet t ∪ P)
  obtain ⟨σ, hσ, hσQ⟩ := h₃.exists_fixes_union Q
  have hQ' : G.coordSet t ∪ P ⊆ σ '' Q := by
    rw [← (hσ.mono subset_union_right).image_eq]
    exact image_mono hQ
  have hPQ : P ⊆ σ '' Q := subset_union_right.trans hQ'
  have hr'' : (y * t)⁻¹ * (y * (t * r')) = r' := by group
  refine ⟨σ '' Q, y * t, ⟨inferInstance, inferInstance, hMP.trans hPQ, ?_, by rwa [hr''], ?_⟩, hPQ,
    ?_, ?_⟩
  · exact G.coordSet_mul_subset_model (hE.trans (hMP.trans hPQ)) (hy.trans hPQ)
      (subset_union_left.trans hQ')
  · rw [hr'', union_comm]
    exact hσQ.mono_left subset_union_left
  · obtain ⟨σ, f, hσ, hf, hfc, hfx⟩ := key
      (G.coordSet_mul_subset hEA (G.coordSet_mul_subset hEA htD hrD) heD) h₂
    have h : f (y * (t * r') * e) = y * (t * r') * e := by
      rw [mul_assoc y, map_mul, hfc, hf.apply_eq hσ hy]
    exact ⟨σ, hσ.union (hf.fixes h), by rw [← hf, hfx]⟩
  · obtain ⟨σ, f, hσ, hf, hfc, hfx⟩ := key heD h₁
    exact ⟨σ, hσ.union (hf.fixes hfc), by rw [← hf, hfx]⟩

/-! ### Edges -/

/-- Let `N` be a model that contains `M`. The pair `x, x'` is an **edge** over `N` if `x⁻¹ * x'`
realizes the limit type of `𝒱` over `M`, if `x` and `x'` have the same type over `N`, and if the
following elements are Kim-independent: `x` and `x'` over `N`, `x` and `x⁻¹ * x'` over `N`, and
`x⁻¹ * x'` and `N` over `M`. -/
structure IsEdge (G : TypeDefinableGroup L E Γ) (𝒱 : Ultrafilter Γ) (M N : Set 𝕄) (x x' : Γ) :
    Prop where
  realizes : G.Realizes 𝒱 M (x⁻¹ * x')
  conjOver : L.ConjOver N (G.coord x) (G.coord x')
  kimIndep : L.KimIndepModel N (G.coordSet x) (G.coordSet x')
  kimIndep_inv_mul : L.KimIndepModel N (G.coordSet x) (G.coordSet (x⁻¹ * x'))
  kimIndep_base : L.KimIndepModel M (G.coordSet (x⁻¹ * x')) N

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ M] in
/-- An automorphism over `N` maps edges over `N` to edges over `N`. -/
theorem IsEdge.map {N : Set 𝕄} {x x' : Γ} (h : G.IsEdge 𝒱 M N x x') (hMN : M ⊆ N)
    (h𝒱 : ∀ᶠ g in 𝒱, G.coordSet g ⊆ M) {σ : 𝕄 ≃[L] 𝕄} {f : Γ ≃* Γ} (hσ : σ.Fixes N)
    (hf : G.Induces σ f) : G.IsEdge 𝒱 M N (f x) (f x') where
  realizes := by
    have := hf.realizes (hσ.mono hMN) h𝒱 h.realizes
    rwa [(hσ.mono hMN).image_eq, map_mul, map_inv] at this
  conjOver := (hf.conjOver hσ x).symm.trans (h.conjOver.trans (hf.conjOver hσ x'))
  kimIndep := by
    simpa only [hf.image_coordSet] using h.kimIndep.image_of_fixes kimSmall_isInvariant hσ
  kimIndep_inv_mul := by
    simpa only [hf.image_coordSet, map_mul, map_inv] using
      h.kimIndep_inv_mul.image_of_fixes kimSmall_isInvariant hσ
  kimIndep_base := by
    simpa only [hf.image_coordSet, map_mul, map_inv, hσ.image_eq] using
      h.kimIndep_base.image_of_fixes kimSmall_isInvariant (hσ.mono hMN)

variable [IsNSOP1In L 𝕄] [IsModelSet L M]

/-- **Existence of edges.** If `𝒱` is idempotent and concentrated on elements with coordinates in
`M`, then there is an edge over some small model `N` that contains `M`. -/
theorem exists_isEdge (hE : E ⊆ M) (h𝒱 : ∀ᶠ g in 𝒱, G.coordSet g ⊆ M)
    (hidem : IsIdempotentUltrafilter 𝒱) : ∃ (N : Set 𝕄) (x x' : Γ), IsModelSet L N ∧
      SmallerThan κ N ∧ M ⊆ N ∧ G.IsEdge 𝒱 M N x x' := by
  have : SmallerThan κ E := .of_subset hE
  obtain ⟨e, he⟩ := G.exists_realizes 𝒱 M
  obtain ⟨x, hx⟩ := G.exists_realizes 𝒱 (M ∪ G.coordSet e)
  have h₀ : G.IsApprox κ 𝒱 M x e M 1 := ⟨inferInstance, inferInstance, Subset.rfl,
    by simpa only [IsModelSet.dcl_eq] using G.coordSet_one_subset hE, by simpa using hx,
    coheirIndep_base_left _ _⟩
  -- the model `N` is the union of a sequence of approximations of `x, e`
  choose! P y h using fun (P : Set 𝕄) (y : Γ) (h : G.IsApprox κ 𝒱 M x e P y) =>
    h.exists_next hE h𝒱 hidem he
  let s : ℕ → Set 𝕄 × Γ := fun n => n.rec (M, 1) fun _ q => (P q.1 q.2, y q.1 q.2)
  have hs (n : ℕ) : G.IsApprox κ 𝒱 M x e (s n).1 (s n).2 := by
    induction n with
    | zero => exact h₀
    | succ n ih => exact (h _ _ ih).1
  have hmono : Monotone fun n => (s n).1 := monotone_nat_of_le_succ fun n => (h _ _ (hs n)).2.1
  have := fun n => (hs n).isModelSet
  have := fun n => (hs n).smallerThan
  have hN : IsModelSet L (⋃ n, (s n).1) := IsModelSet.iUnion_of_monotone hmono
  have hy (n : ℕ) (i : Fin G.n) : G.coord (s (n + 1)).2 i ∈ ⋃ n, (s n).1 :=
    mem_iUnion.2 ⟨n + 1, (hs (n + 1)).coordSet_subset (mem_range_self i)⟩
  refine ⟨⋃ n, (s n).1, x, x * e, hN, inferInstance, subset_iUnion (fun n => (s n).1) 0, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rwa [inv_mul_cancel_left]
  · refine conjOver_of_forall_realize fun n m φ f d hd hφ => ?_
    obtain ⟨k, hk⟩ := exists_forall_mem_of_monotone hmono hd
    exact ((((hs k).conjOver_mul hE h𝒱 hidem he).comp f).realize_iff φ hk).1 hφ
  · exact (coheirIndep_iUnion hmono fun k => ⟨_, hy k, (h _ _ (hs k)).2.2.1⟩).kimIndepModel
  · rw [inv_mul_cancel_left]
    exact (coheirIndep_iUnion hmono fun k => ⟨_, hy k, (h _ _ (hs k)).2.2.2⟩).kimIndepModel
  · rw [inv_mul_cancel_left]
    exact (CoheirIndep.kimIndepModel (IndepOf.iUnion_left hmono.directed_le fun k =>
      (hs k).coheirIndep.mono_right subset_union_right)).symm

/-! ### Triangles -/

/-- Let `M ⊆ N ⊆ Q` be models, let `a` have coordinates in `Q`, and let `e = a⁻¹ * b`. If `e` is
Kim-independent from `N` over `M` and from `Q` over `N`, and if `b` is Kim-independent from `Z` over
`Q`, then `e` is Kim-independent from the definable closure of `Q ∪ Z` over `M`. -/
theorem kimIndepModel_inv_mul {N Q Z : Set 𝕄} [IsModelSet L N] [SmallerThan κ N] [IsModelSet L Q]
    [SmallerThan κ Q] [SmallerThan κ Z] (hE : E ⊆ M) (hMN : M ⊆ N) (hNQ : N ⊆ Q) {a b : Γ}
    (ha : G.coordSet a ⊆ Q) (h₁ : L.KimIndepModel M (G.coordSet (a⁻¹ * b)) N)
    (h₂ : L.KimIndepModel N (G.coordSet (a⁻¹ * b)) Q) (h₃ : L.KimIndepModel Q (G.coordSet b) Z) :
    L.KimIndepModel M (G.coordSet (a⁻¹ * b)) (L.dcl 𝕄 (Q ∪ Z)) := by
  have h₄ : L.KimIndepModel Q (G.coordSet (a⁻¹ * b)) Z :=
    h₃.dcl.mono (G.coordSet_inv_mul_subset ((hE.trans (hMN.trans hNQ)).trans subset_union_left)
      (ha.trans subset_union_left) subset_union_right)
      ((subset_union_right.trans (subset_dcl _)).trans subset_union_right)
  -- transitivity for `N ⊆ Q` and for `M ⊆ N`
  have h₅ := h₁.trans hMN (h₂.trans hNQ h₄)
  exact (h₅.dcl_right (kimSmall_isIdealAt M)).mono_right ((L.dcl 𝕄).monotone (by grind))

/-- **Triangles.** Let `x₀, x₁` and `x₁, z₁` be edges over `N`. Let `z₀` be conjugate to `z₁` over
`N` and Kim-independent from `x₀` over `N`. Then there is an element `z` such that `x₁, z` is an
edge over `N`, such that `z` is conjugate to `z₀` over `N` and `x₀`, and such that `x₀⁻¹ * x₁` is
Kim-independent over `M` from each of the other two sides `x₀⁻¹ * z` and `x₁⁻¹ * z` of the triangle.
-/
theorem IsEdge.exists_triangle {N : Set 𝕄} [IsModelSet L N] [SmallerThan κ N]
    (hE : E ⊆ M) (hMN : M ⊆ N) (h𝒱 : ∀ᶠ g in 𝒱, G.coordSet g ⊆ M) {x₀ x₁ z₀ z₁ : Γ}
    (h : G.IsEdge 𝒱 M N x₀ x₁) (h' : G.IsEdge 𝒱 M N x₁ z₁)
    (hz : L.ConjOver N (G.coord z₀) (G.coord z₁))
    (h₀ : L.KimIndepModel N (G.coordSet x₀) (G.coordSet z₀)) :
    ∃ z : Γ, G.IsEdge 𝒱 M N x₁ z ∧ L.ConjOver (N ∪ G.coordSet x₀) (G.coord z₀) (G.coord z) ∧
      L.KimIndepModel M (G.coordSet (x₀⁻¹ * x₁)) (G.coordSet (x₀⁻¹ * z)) ∧
      L.KimIndepModel M (G.coordSet (x₀⁻¹ * x₁)) (G.coordSet (x₁⁻¹ * z)) := by
  have hEN : E ⊆ N := hE.trans hMN
  -- models `N₀` and `N₁` that contain `x₀` and `x₁`
  obtain ⟨N₀, _, _, hN₀, hN₀z, hN₀x, hN₀e⟩ :=
    KimIndepModel.exists_isModelSet_three h₀ h.kimIndep h.kimIndep_inv_mul
  obtain ⟨N₁, _, _, hN₁, hN₁z, hN₁N, hN₁e⟩ :=
    KimIndepModel.exists_isModelSet_three h'.kimIndep hN₀x.symm h'.kimIndep_inv_mul
  have hNN₀ : N ⊆ N₀ := subset_union_left.trans hN₀
  have hNN₁ : N ⊆ N₁ := subset_union_left.trans hN₁
  have hx₀ : G.coordSet x₀ ⊆ N₀ := subset_union_right.trans hN₀
  have hx₁ : G.coordSet x₁ ⊆ N₁ := subset_union_right.trans hN₁
  -- amalgamation over the two models
  obtain ⟨z', hz₀, hz₁, hk₀, hk₁⟩ := hN₁N.symm.exists_conjOver_models hNN₀ hNN₁ hz
    hN₀z.symm hN₁z.symm
  obtain ⟨z, rfl⟩ : ∃ z, G.coord z = z' := by
    obtain ⟨σ, hσ, rfl⟩ := hz₀
    obtain ⟨f, hf⟩ := G.exists_mulEquiv (hσ.mono (hEN.trans hNN₀))
    exact ⟨f z₀, hf z₀⟩
  -- an automorphism over `N₁` maps the edge `x₁, z₁` to the pair `x₁, z`
  obtain ⟨σ, f, hσ, hf, hfx, hfz⟩ := G.exists_induces_of_conjOver (hEN.trans hNN₁) (x := x₁)
    (hz₁.mono (union_subset Subset.rfl hx₁))
  have h'' : G.IsEdge 𝒱 M N x₁ z := by
    simpa only [hfx, hfz] using h'.map hMN h𝒱 (hσ.mono hNN₁) hf
  refine ⟨z, h'', hz₀.mono hN₀, ?_, ?_⟩
  · -- the edge `x₀, x₁` and the model `N₀`
    exact (kimIndepModel_inv_mul hE hMN hNN₀ hx₀ h.kimIndep_base hN₀e.symm
      (KimIndepModel.symm (hk₀.mono_right hx₁))).mono_right
        (G.coordSet_inv_mul_subset ((hEN.trans hNN₀).trans subset_union_left)
          (hx₀.trans subset_union_left) subset_union_right)
  · -- the edge `x₁, z` and the model `N₁`
    have h₃ : L.KimIndepModel N (G.coordSet (x₁⁻¹ * z)) N₁ := by
      simpa only [hf.image_coordSet, map_mul, map_inv, hfx, hfz] using
        hN₁e.symm.image_left kimSmall_isInvariant (hσ.mono (union_subset hNN₁ Subset.rfl))
    exact KimIndepModel.symm ((kimIndepModel_inv_mul hE hMN hNN₁ hx₁ h''.kimIndep_base h₃
      hk₁).mono_right (G.coordSet_inv_mul_subset ((hEN.trans hNN₁).trans subset_union_left)
        (hx₀.trans subset_union_right) (hx₁.trans subset_union_left)))

end BigMonster

/-! ### The main results -/

section Main

variable (G : TypeDefinableGroup L E Γ) {κ : Cardinal.{w}} [BigMonster L κ 𝕄]
  [RegularUncountable κ] [IsNSOP1In L 𝕄] [IsModelSet L M] [SmallerThan κ M]

include κ

variable {G} in
/-- Let `p` be the limit type over `M` of an idempotent ultrafilter that is concentrated on elements
with coordinates in `M`. For each realization `b` of `p` there is a realization `d` of `p` such that
`b * d` realizes `p`, and such that both `d` and `b * d` are Kim-independent from `b` over `M`. -/
theorem Realizes.exists_translate (hE : E ⊆ M) {𝒱 : Ultrafilter Γ}
    (h𝒱 : ∀ᶠ g in 𝒱, G.coordSet g ⊆ M) (hidem : IsIdempotentUltrafilter 𝒱) {b : Γ}
    (hb : G.Realizes 𝒱 M b) :
    ∃ d : Γ, G.Realizes 𝒱 M d ∧ G.Realizes 𝒱 M (b * d) ∧
      L.KimIndepModel M (G.coordSet d) (G.coordSet b) ∧
      L.KimIndepModel M (G.coordSet (b * d)) (G.coordSet b) := by
  obtain ⟨N, x₀, x₁, _, _, hMN, h⟩ := exists_isEdge hE h𝒱 hidem
  have hEN : E ⊆ N := hE.trans hMN
  -- a triangle with the edges `x₀, x₁` and `x₁, z` and `x₀, z`
  obtain ⟨σ, f, hσ, hf, hfx⟩ := G.exists_mulEquiv_of_conjOver hEN h.conjOver
  have h' : G.IsEdge 𝒱 M N x₁ (f x₁) := by simpa only [hfx] using h.map hMN h𝒱 hσ hf
  obtain ⟨z, hz₁, hz₀, hk₀, hk₁⟩ := h.exists_triangle hE hMN h𝒱 h' h'.conjOver h.kimIndep
  obtain ⟨σ', f', hσ', hf', hfx', hfz'⟩ := G.exists_induces_of_conjOver hEN hz₀
  have hz₀ : G.IsEdge 𝒱 M N x₀ z := by simpa only [hfx', hfz'] using h.map hMN h𝒱 hσ' hf'
  -- an automorphism over `M` maps `x₀⁻¹ * x₁` to `b`
  obtain ⟨τ, g, hτ, hg, rfl⟩ := G.exists_mulEquiv_of_conjOver hE (h.realizes.conjOver hb)
  have hmul : g (x₀⁻¹ * x₁) * g (x₁⁻¹ * z) = g (x₀⁻¹ * z) := by
    rw [← map_mul]
    group
  refine ⟨g (x₁⁻¹ * z), hz₁.realizes.of_conjOver (hg.conjOver hτ _),
    hmul ▸ hz₀.realizes.of_conjOver (hg.conjOver hτ _), ?_, ?_⟩
  · simpa only [hg.image_coordSet] using hk₁.symm.image_of_fixes kimSmall_isInvariant hτ
  · simpa only [hmul, hg.image_coordSet] using hk₀.symm.image_of_fixes kimSmall_isInvariant hτ

/-- Let `p` be the limit type over `M` of an idempotent ultrafilter that is concentrated on elements
with coordinates in `M`. There are realizations `a` and `b` of `p` that are Kim-independent over `M`
such that the inverse of `a * b` realizes `p`. -/
theorem exists_inv_mul (hE : E ⊆ M) {𝒱 : Ultrafilter Γ} (h𝒱 : ∀ᶠ g in 𝒱, G.coordSet g ⊆ M)
    (hidem : IsIdempotentUltrafilter 𝒱) :
    ∃ a b : Γ, G.Realizes 𝒱 M a ∧ G.Realizes 𝒱 M b ∧
      L.KimIndepModel M (G.coordSet a) (G.coordSet b) ∧ G.Realizes 𝒱 M (a * b)⁻¹ := by
  obtain ⟨N, x₀, x₁, _, _, hMN, h⟩ := exists_isEdge hE h𝒱 hidem
  have hEN : E ⊆ N := hE.trans hMN
  -- a triangle with the edges `x₀, x₁` and `x₁, z` and `z, x₀`
  obtain ⟨σ, f, hσ, hf, hfx⟩ := G.exists_mulEquiv_of_conjOver hEN h.conjOver
  have h₁ : G.IsEdge 𝒱 M N x₁ (f x₁) := by simpa only [hfx] using h.map hMN h𝒱 hσ hf
  have h₀ : G.IsEdge 𝒱 M N (f.symm x₀) x₀ := by
    simpa only [← hfx, f.symm_apply_apply] using h.map hMN h𝒱 hσ.symm hf.symm
  obtain ⟨z, hz₁, hz₀, hk, -⟩ := h.exists_triangle hE hMN h𝒱 h₁
    ((h₀.conjOver.trans h.conjOver).trans h₁.conjOver) h₀.kimIndep.symm
  obtain ⟨σ', f', hσ', hf', hfx', hfz'⟩ := G.exists_induces_of_conjOver hEN hz₀
  have hz₀ : G.IsEdge 𝒱 M N z x₀ := by simpa only [hfx', hfz'] using h₀.map hMN h𝒱 hσ' hf'
  refine ⟨z⁻¹ * x₀, x₀⁻¹ * x₁, hz₀.realizes, h.realizes, KimIndepModel.symm ?_, ?_⟩
  · -- the element `z⁻¹ * x₀` is the inverse of `x₀⁻¹ * z`
    refine (hk.dcl_right (kimSmall_isIdealAt M)).mono_right ?_
    rw [show z⁻¹ * x₀ = (x₀⁻¹ * z)⁻¹ by group]
    exact G.coordSet_inv_subset (hE.trans subset_union_left)
      (subset_union_right.trans (subset_dcl _))
  · rw [show (z⁻¹ * x₀ * (x₀⁻¹ * x₁))⁻¹ = x₁⁻¹ * z by group]
    exact hz₁.realizes

end Main

/-- The theorem `P0060.TypeDefinableGroup.Realizes.exists_translate`, stated for theories that
satisfy the existence axiom. -/
theorem exists_translate (G : TypeDefinableGroup L E Γ) {κ : Cardinal.{w}} [BigMonster L κ 𝕄]
    [RegularUncountable κ] [IsNSOP1In L 𝕄] [HasExistenceIn L 𝕄] [IsModelSet L M] [SmallerThan κ M]
    (hE : E ⊆ M) {𝒱 : Ultrafilter Γ} (h𝒱 : ∀ᶠ g in 𝒱, G.coordSet g ⊆ M)
    (hidem : IsIdempotentUltrafilter 𝒱) {b : Γ} (hb : G.Realizes 𝒱 M b) :
    ∃ d : Γ, G.Realizes 𝒱 M d ∧ G.Realizes 𝒱 M (b * d) ∧
      L.KimIndepModel M (G.coordSet d) (G.coordSet b) ∧
      L.KimIndepModel M (G.coordSet (b * d)) (G.coordSet b) :=
  hb.exists_translate hE h𝒱 hidem

end TypeDefinableGroup

end P0060
