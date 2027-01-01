module

public import Formalized.P0038.Rigid.Tame

/-!
# Inverses of tame pairs

Let `G` be a left-ordered group such that every nontrivial finitely generated subgroup `K` has a
nontrivial homomorphism `h : K → ℝ` for which `h k > 0` implies `k > 1`. Let `D` be a Hughes-free
division ring of `ℚ[G]`.

* `P0038.Tame.eq_zero`: if the pair `(0, α)` is tame, then the operator `α` is `0`.
* `P0038.Tame.exists_inv`: if the pair `(d, α)` is tame and `d` is not `0`, then `α` is bijective,
  and the pair `(d⁻¹, α⁻¹)` is tame.

*Proof of the second statement.* Let `(d, α)` be a pair that belongs to the finitely generated
subgroup `K`. We consider an orbit `K w` and the grading on its convex hull. The leading coefficient
of the expansion is invertible by induction, and so the expansion is an invertible Hahn series. This
gives an inverse of `α` on the series with support in the convex hull of `K w`. Different convex
hulls are disjoint and ordered like their elements. So for a series `t` the solutions `s` of
`α s = t` on the convex hulls can be put together, and the sum has a well-ordered support
(`P0038.bijective_of_local`).
-/

@[expose] public section

universe u v

open HahnSeries

namespace P0038

variable {G : Type u} [Group G] [LinearOrder G] [MulLeftMono G]

/-- **Local inverses.** Let `α` be an operator that commutes with the restriction to subsets that
are invariant under `K`. Suppose that for every `w` in `G` there is a grading on the convex hull of
`K w` for which `α` is described by an invertible Hahn series `X` of operators such that the
coefficients of the inverse have the right degrees. Then `α` is bijective. -/
theorem bijective_of_local {K : Subgroup G} {α : Module.End ℚ ℚ⟦G⟧}
    (hα : ∀ Y : Set G, (∀ k ∈ K, ∀ y ∈ Y, k * y ∈ Y) → α * restrict Y = restrict Y * α)
    (h : ∀ w, ∃ 𝔤 : Grading G, 𝔤.C = hull K w ∧ ∃ X Z : (Module.End ℚ ℚ⟦G⟧)⟦ℝ⟧,
      (∀ s, 𝔤.hat (α s) = act X (𝔤.hat s)) ∧ X * Z = 1 ∧ Z * X = 1 ∧
        ∀ r, Z.coeff r ∈ 𝔤.homog r) : Function.Bijective α := by
  have hhull : ∀ w s, α (restrict (hull K w) s) = restrict (hull K w) (α s) := fun w s =>
    LinearMap.congr_fun (hα _ fun k hk y hy => mul_mem_hull hk hy) s
  have hinj : Function.Injective α := (injective_iff_map_eq_zero α).2 fun s hs => by
    ext w
    obtain ⟨𝔤, hC, X, Z, hX, -, hZX, -⟩ := h w
    have h₁ : 𝔤.hat s = 0 := by
      rw [← act_one (𝔤.hat s), ← hZX, act_mul, ← hX, hs, map_zero, act_zero]
    rw [𝔤.coeff_eq_of_mem s (hC ▸ mem_hull_self K w), h₁]
    rfl
  refine ⟨hinj, fun t => ?_⟩
  -- the solution on the convex hull of one orbit
  have hloc : ∀ w, ∃ s, restrict (hull K w) s = s ∧ α s = restrict (hull K w) t := fun w => by
    obtain ⟨𝔤, hC, X, Z, hX, hXZ, -, hZ⟩ := h w
    obtain ⟨s, hs, hs'⟩ := 𝔤.exists_hat_eq (u := act Z (𝔤.hat t))
      fun c => Grading.proj_coeff_act hZ t c
    rw [hC] at hs
    refine ⟨s, hs, ?_⟩
    have h₁ : 𝔤.hat (α s) = 𝔤.hat t := by rw [hX, hs', ← act_mul, hXZ, act_one]
    rw [← hs, hhull]
    ext x
    by_cases hx : x ∈ hull K w
    · rw [coeff_restrict_of_mem _ hx, coeff_restrict_of_mem _ hx,
        𝔤.coeff_eq_of_mem _ (hC ▸ hx), h₁, ← 𝔤.coeff_eq_of_mem _ (hC ▸ hx)]
    · rw [coeff_restrict_of_notMem _ hx, coeff_restrict_of_notMem _ hx]
  choose S hS hS' using hloc
  have hSeq : ∀ {x w}, hull K x = hull K w → S x = S w := fun hxw =>
    hinj (by rw [hS', hS', hxw])
  -- the sum of the local solutions
  classical
  let f : G → ℚ := fun x => (S x).coeff x
  have hne : ∀ {x}, f x ≠ 0 → (t.support ∩ hull K x).Nonempty := fun {x} hx => by
    by_contra h₀
    have h₁ : restrict (hull K x) t = 0 := by
      ext y
      by_cases hy : y ∈ hull K x
      · rw [coeff_restrict_of_mem _ hy]
        by_contra h₂
        exact h₀ ⟨y, h₂, hy⟩
      · exact coeff_restrict_of_notMem _ hy
    have h₂ : S x = 0 := hinj (by rw [hS', h₁, map_zero])
    exact hx (by change (S x).coeff x = 0; rw [h₂]; rfl)
  -- the first element of the support of `t` in the convex hull
  let M : Set G → G := fun C => if h : (t.support ∩ C).Nonempty then
    (t.isPWO_support.isWF.mono Set.inter_subset_left).min h else 1
  have hM : ∀ {x}, f x ≠ 0 → M (hull K x) ∈ t.support ∩ hull K x := fun {x} hx => by
    change dite _ _ _ ∈ _
    rw [dite_eq_left (hne hx)]
    exact Set.IsWF.min_mem _ _
  have hpwo : (Function.support f).IsPWO := by
    refine isPWO_of_fibers (f := fun x => M (hull K x)) (fun x hx y hy hxy => ?_) t.isPWO_support
      (fun x hx => (hM hx).1) fun b => ?_
    · by_cases h₁ : hull K x = hull K y
      · exact (congrArg M h₁).le
      · exact (lt_of_hull_ne hxy h₁ (hM hx).2 (hM hy).2).le
    · refine (S b).isPWO_support.mono ?_
      rintro x ⟨hx, rfl⟩
      have h₁ := hSeq (hull_eq (hM hx).2)
      rw [h₁]
      exact hx
  refine ⟨⟨f, hpwo⟩, ?_⟩
  ext w
  have h₁ : restrict (hull K w) ⟨f, hpwo⟩ = S w := by
    ext x
    by_cases hx : x ∈ hull K w
    · rw [coeff_restrict_of_mem _ hx]
      change (S x).coeff x = _
      rw [hSeq (hull_eq hx)]
    · rw [← hS, coeff_restrict_of_notMem _ hx, coeff_restrict_of_notMem _ hx]
  rw [← coeff_restrict_of_mem _ (mem_hull_self K w), ← hhull, h₁, hS',
    coeff_restrict_of_mem _ (mem_hull_self K w)]

variable {D : Type v} [DivisionRing D] {γ : MonoidAlgebra ℚ G →+* D}

/-- A tame pair `(0, α)` is zero. -/
theorem Tame.eq_zero (hG : HasRealHoms G) (hγ : IsHughesEmb γ) {b : D × Module.End ℚ ℚ⟦G⟧}
    (hb : Tame γ b) (h₀ : b.1 = 0) : b = 0 := by
  have := hγ.charZero
  induction hb with
  | intro K a g ha X hX hT b hb ih =>
  subst hb
  have ha₀ : a.1 = 0 := (mul_eq_zero.1 h₀).resolve_right (groupHom_ne_zero γ g)
  suffices a = 0 by rw [this, zero_mul]
  by_cases hK : K = ⊥
  · obtain ⟨q, rfl⟩ := ha.scalar hK
    rw [(Rat.cast_eq_zero (α := D)).1 ha₀, ratPair_zero]
  refine Prod.ext ha₀ (LinearMap.ext fun s => ?_)
  ext w
  obtain ⟨𝔤, hKg, hC, hne⟩ := exists_grading hG ha.fg hK w
  have h₁ := hX 𝔤 hKg.ge hne
  have h₂ := h₁.1
  rw [ha₀] at h₂
  have h₃ := h₂.eq_zero hγ
  have h₄ : X 𝔤 = 0 := HahnSeries.ext (funext fun r =>
    ih 𝔤 hKg.ge hne r (congrArg (fun v : D⟦ℝ⟧ => v.coeff r) h₃))
  have h₅ := h₁.2.2 s
  rw [h₄, map_zero, zero_act] at h₅
  rw [𝔤.coeff_eq_of_mem _ (hC ▸ mem_hull_self K w), h₅]
  rfl

theorem Tame.neg (hγ : IsHughesEmb γ) {b : D × Module.End ℚ ℚ⟦G⟧} (hb : Tame γ b) :
    Tame γ (-b) := by
  have := hγ.charZero
  have h₁ := (tame_ratPair (γ := γ) (-1)).mul hγ hb
  have h₂ : ratPair G D (-1) * b = -b := by
    refine Prod.ext ?_ (LinearMap.ext fun s => ?_)
    · change ((-1 : ℚ) : D) * b.1 = -b.1
      rw [Rat.cast_neg, Rat.cast_one, neg_one_mul]
    · exact (neg_smul (1 : ℚ) (b.2 s)).trans (congrArg Neg.neg (one_smul ℚ (b.2 s)))
  rwa [h₂] at h₁

/-- The tame pairs whose operators have the degree `r`. -/
def tameHomog (hγ : IsHughesEmb γ) (𝔤 : Grading G) (r : ℝ) :
    AddSubgroup (D × Module.End ℚ ℚ⟦G⟧) where
  carrier := {b | Tame γ b ∧ b.2 ∈ 𝔤.homog r}
  zero_mem' := ⟨tame_zero, zero_mem _⟩
  add_mem' ha hb := ⟨ha.1.add hγ hb.1, add_mem ha.2 hb.2⟩
  neg_mem' ha := ⟨ha.1.neg hγ, neg_mem ha.2⟩

theorem tame_one : Tame γ (1 : D × Module.End ℚ ℚ⟦G⟧) := by
  have h := tame_ratPair (γ := γ) (G := G) 1
  have h₁ : ratPair G D 1 = 1 := Prod.ext Rat.cast_one (one_smul _ _)
  rwa [h₁] at h

/-- **Inverses of tame pairs are tame.** -/
theorem Tame.exists_inv (hG : HasRealHoms G) (hγ : IsHughesEmb γ)
    {b : D × Module.End ℚ ℚ⟦G⟧} (hb : Tame γ b) (h₀ : b.1 ≠ 0) :
    ∃ b', Tame γ b' ∧ b * b' = 1 ∧ b' * b = 1 := by
  have := hγ.charZero
  induction hb with
  | intro K a g ha X hX hT b hb ih =>
  subst hb
  have ha₀ : a.1 ≠ 0 := left_ne_zero_of_mul h₀
  suffices ∃ a', Tame γ a' ∧ a * a' = 1 ∧ a' * a = 1 by
    obtain ⟨a', ha', h₁, h₂⟩ := this
    refine ⟨unitHom γ g⁻¹ * a', ha'.unit_mul _, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc (unitHom γ g), ← map_mul, mul_inv_cancel, map_one, one_mul, h₁]
    · rw [mul_assoc, ← mul_assoc a', h₂, one_mul, ← map_mul, inv_mul_cancel, map_one]
  by_cases hK : K = ⊥
  · obtain ⟨q, rfl⟩ := ha.scalar hK
    have hq : q ≠ 0 := fun h => ha₀ (by rw [h, ratPair_zero]; rfl)
    have h₁ : ratPair G D 1 = 1 := Prod.ext Rat.cast_one (one_smul _ _)
    exact ⟨ratPair G D q⁻¹, tame_ratPair _, by rw [ratPair_mul, mul_inv_cancel₀ hq, h₁],
      by rw [ratPair_mul, inv_mul_cancel₀ hq, h₁]⟩
  -- the inverse of the expansion
  have hZ : ∀ 𝔤 : Grading G, K ≤ 𝔤.K → (∃ k ∈ K, 𝔤.h k ≠ 0) → ∃ Z, X 𝔤 * Z = 1 ∧ Z * X 𝔤 = 1 ∧
      ∀ r, Tame γ (Z.coeff r) ∧ (Z.coeff r).2 ∈ 𝔤.homog r := fun 𝔤 hK h => by
    have h₁ := hX 𝔤 hK h
    have hX₀ : X 𝔤 ≠ 0 := fun h₂ => by
      have h₃ := h₁.1
      rw [h₂, map_zero] at h₃
      exact ha₀ (h₃.eq_zero_of_right hγ)
    have h₂ : (X 𝔤).coeff (X 𝔤).order ≠ 0 := coeff_order_eq_zero.not.2 hX₀
    obtain ⟨c, hc, hc₁, hc₂⟩ := ih 𝔤 hK h (X 𝔤).order fun h₃ =>
      h₂ ((hT 𝔤 hK h _).eq_zero hG hγ h₃)
    obtain ⟨Z, hZ, hZ₁, hZ₂⟩ := exists_inverse (𝓒 := tameHomog hγ 𝔤)
      (h₁ := ⟨tame_one, Grading.one_mem_homog⟩)
      (hm := fun ha hb => ⟨ha.1.mul hγ hb.1, Grading.mul_mem_homog ha.2 hb.2⟩) (x := X 𝔤)
      (fun r => ⟨hT 𝔤 hK h r, h₁.2.1 r⟩) (r₀ := (X 𝔤).order)
      (fun r hr => by
        by_contra h₄
        exact (order_le_of_coeff_ne_zero h₄).not_gt hr) (a := c)
      ⟨hc, Grading.inv_mem_homog (h₁.2.1 _) (congrArg Prod.snd hc₁) (congrArg Prod.snd hc₂)⟩
      hc₂ hc₁
    exact ⟨Z, hZ₁, hZ₂, hZ⟩
  choose! Z hXZ hZX hZ using hZ
  have hbij : Function.Bijective a.2 := bijective_of_local ha.comm fun w => by
    obtain ⟨𝔤, hKg, hC, hne⟩ := exists_grading hG ha.fg hK w
    refine ⟨𝔤, hC, mapHom (RingHom.snd D (Module.End ℚ ℚ⟦G⟧)) (X 𝔤),
      mapHom (RingHom.snd D (Module.End ℚ ℚ⟦G⟧)) (Z 𝔤), (hX 𝔤 hKg.ge hne).2.2, ?_, ?_,
      fun r => (hZ 𝔤 hKg.ge hne r).2⟩
    · rw [← map_mul, hXZ 𝔤 hKg.ge hne, map_one]
    · rw [← map_mul, hZX 𝔤 hKg.ge hne, map_one]
  -- the inverse of the operator
  let e : ℚ⟦G⟧ ≃ₗ[ℚ] ℚ⟦G⟧ := LinearEquiv.ofBijective a.2 hbij
  let β : Module.End ℚ ℚ⟦G⟧ := e.symm
  have hβ₁ : a.2 * β = 1 := LinearMap.ext fun s => e.apply_symm_apply s
  have hβ₂ : β * a.2 = 1 := LinearMap.ext fun s => e.symm_apply_apply s
  have h₁ : a * (a.1⁻¹, β) = 1 := Prod.ext (mul_inv_cancel₀ ha₀) hβ₁
  have h₂ : (a.1⁻¹, β) * a = 1 := Prod.ext (inv_mul_cancel₀ ha₀) hβ₂
  refine ⟨(a.1⁻¹, β), ?_, h₁, h₂⟩
  have hbase : IsBase γ K (a.1⁻¹, β) := by
    refine ⟨ha.fg, inv_mem ha.mem, fun Y hY => ?_, fun h => absurd h hK⟩
    calc β * restrict Y = β * (restrict Y * a.2) * β := by
          rw [mul_assoc, mul_assoc, hβ₁, mul_one]
      _ = restrict Y * β := by rw [← ha.comm Y hY, ← mul_assoc, hβ₂, one_mul]
  have h₃ := Tame.mk hbase (fun 𝔤 hKg h => ⟨Z 𝔤, ⟨?_, fun r => (hZ 𝔤 hKg h r).2, fun s => ?_⟩,
    fun r => (hZ 𝔤 hKg h r).1⟩) 1
  · rwa [map_one, mul_one] at h₃
  · refine (hX 𝔤 hKg h).1.inv hγ ha₀ ?_
    rw [← map_mul, hXZ 𝔤 hKg h, map_one]
  · have h₄ := (hX 𝔤 hKg h).2.2 (β s)
    have h₅ : a.2 (β s) = s := LinearMap.congr_fun hβ₁ s
    rw [h₅] at h₄
    rw [h₄, ← act_mul, ← map_mul, hZX 𝔤 hKg h, map_one, act_one]

end P0038
