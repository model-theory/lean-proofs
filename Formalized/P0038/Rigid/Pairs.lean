module

public import Formalized.P0038.Rigid.Expansion
public import Formalized.P0038.Rigid.Grading

/-!
# Expansions of pairs

Let `G` be a left-ordered group and `D` a Hughes-free division ring of `ℚ[G]`. We consider pairs
`a = (d, α)` of an element `d` of `D` and a linear operator `α` on the space `ℚ⟦G⟧` of the formal
series on `G`. For a grading with the group `K` and the set `C` we define when a Hahn series `X`
with real exponents, whose coefficients are such pairs, is an expansion of `a` (`P0038.IsExp`). The
first components of the coefficients are the coefficients of the expansion of `d` in the sense of
`P0038.ExpRel`. The second component of the coefficient at `r` is an operator that maps series of
degree `c` to series of degree `r + c`, and the sum of these operators describes the action of `α`
on the series with support in `C`.

* `P0038.IsExp.add`, `P0038.IsExp.mul`: sums and products.
* `P0038.isExp_const`, `P0038.isExp_unitHom`: pairs of degree `0`, and the elements of `K`.
* `P0038.IsExp.conj`: conjugation by elements of `G`.
-/

@[expose] public section

universe u v

open HahnSeries

namespace P0038

/-- The ring homomorphism of the rings of Hahn series that belongs to a ring homomorphism. -/
def mapHom {R S : Type*} [Ring R] [Ring S] (f : R →+* S) : R⟦ℝ⟧ →+* S⟦ℝ⟧ where
  toFun x := x.map f
  map_one' := HahnSeries.ext (funext fun r => by
    rw [map_coeff, coeff_one, coeff_one]; split <;> simp)
  map_mul' x y := HahnSeries.map_mul (f : R →ₙ+* S)
  map_zero' := HahnSeries.ext (funext fun r => map_zero f)
  map_add' x y := HahnSeries.ext (funext fun r => map_add f _ _)

theorem coeff_mapHom {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R⟦ℝ⟧) (r : ℝ) :
    (mapHom f x).coeff r = f (x.coeff r) := rfl

theorem mapHom_single {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (r : ℝ) (x : R) :
    mapHom f (single r x) = single r (f x) := HahnSeries.ext (funext fun s => by
  rw [coeff_mapHom, coeff_single, coeff_single]; split <;> simp)

section Act

variable {G : Type u} [LinearOrder G]

/-- The action of the Hahn series of operators on the Hahn series of series. -/
noncomputable def act (X : (Module.End ℚ ℚ⟦G⟧)⟦ℝ⟧) (u : ℚ⟦G⟧⟦ℝ⟧) : ℚ⟦G⟧⟦ℝ⟧ :=
  (HahnModule.of (Module.End ℚ ℚ⟦G⟧)).symm (X • HahnModule.of (Module.End ℚ ℚ⟦G⟧) u)

section

variable (X Y : (Module.End ℚ ℚ⟦G⟧)⟦ℝ⟧) (u : ℚ⟦G⟧⟦ℝ⟧)

theorem act_mul : act (X * Y) u = act X (act Y u) :=
  congrArg (HahnModule.of _).symm (mul_smul X Y (HahnModule.of (Module.End ℚ ℚ⟦G⟧) u))

theorem act_one : act 1 u = u :=
  congrArg (HahnModule.of _).symm (one_smul (Module.End ℚ ℚ⟦G⟧)⟦ℝ⟧ (HahnModule.of _ u))

theorem act_zero : act X 0 = 0 :=
  congrArg (HahnModule.of _).symm
    (smul_zero (A := HahnModule ℝ (Module.End ℚ ℚ⟦G⟧) ℚ⟦G⟧) X)

theorem add_act : act (X + Y) u = act X u + act Y u :=
  congrArg (HahnModule.of _).symm (add_smul X Y (HahnModule.of (Module.End ℚ ℚ⟦G⟧) u))

theorem zero_act : act 0 u = 0 := by
  have h := add_act 0 0 u
  rwa [add_zero, left_eq_add] at h

theorem neg_act : act (-X) u = -act X u :=
  congrArg (HahnModule.of _).symm (neg_smul X (HahnModule.of (Module.End ℚ ℚ⟦G⟧) u))

theorem coeff_act (c : ℝ) : (act X u).coeff c =
    ∑ ij ∈ Finset.antidiagonal X.isPWO_support u.isPWO_support c,
      X.coeff ij.1 (u.coeff ij.2) :=
  HahnModule.coeff_smul ..

theorem coeff_act_single (r : ℝ) (α : Module.End ℚ ℚ⟦G⟧) (c : ℝ) :
    (act (single r α) u).coeff (r + c) = α (u.coeff c) :=
  HahnModule.coeff_single_smul_vadd

end

end Act

variable {G : Type u} [Group G] [LinearOrder G] {D : Type v} [DivisionRing D]

theorem Grading.hat_of_homog {𝔤 : Grading G} {r : ℝ} {α : Module.End ℚ ℚ⟦G⟧} (hα : α ∈ 𝔤.homog r)
    (s : ℚ⟦G⟧) : 𝔤.hat (α s) = act (single r α) (𝔤.hat s) := by
  refine HahnSeries.ext (funext fun c => ?_)
  have h₁ := coeff_act_single (𝔤.hat s) r α (c - r)
  rw [add_sub_cancel] at h₁
  rw [h₁, coeff_hat, coeff_hat]
  have h₂ := LinearMap.congr_fun (hα (c - r)) s
  rw [add_sub_cancel] at h₂
  exact h₂.symm

/-- The parts of a series of the form `act X (hat s)` have the right degrees. -/
theorem Grading.proj_coeff_act {𝔤 : Grading G} {X : (Module.End ℚ ℚ⟦G⟧)⟦ℝ⟧}
    (hX : ∀ r, X.coeff r ∈ 𝔤.homog r) (s : ℚ⟦G⟧) (c : ℝ) :
    𝔤.proj c ((act X (𝔤.hat s)).coeff c) = (act X (𝔤.hat s)).coeff c := by
  rw [coeff_act, map_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have h₁ := LinearMap.congr_fun (hX ij.1 ij.2) s
  rw [(Finset.mem_antidiagonal.1 hij).2.2] at h₁
  rw [coeff_hat]
  change 𝔤.proj c ((X.coeff ij.1 * 𝔤.proj ij.2) s) = (X.coeff ij.1 * 𝔤.proj ij.2) s
  rw [h₁]
  change (𝔤.proj c * 𝔤.proj c) _ = _
  rw [proj, restrict_mul_restrict, Set.inter_self]
  rfl

variable (γ : MonoidAlgebra ℚ G →+* D)

/-- Let `a = (d, α)` be a pair of an element of `D` and an operator on the series. The Hahn series
`X` of such pairs is an **expansion** of `a` with respect to a grading if the series of the first
components is the expansion of `d`, the second component of the coefficient at `r` is an operator of
degree `r`, and the action of `α` on the series is described by the second components. -/
def IsExp (𝔤 : Grading G) (a : D × Module.End ℚ ℚ⟦G⟧) (X : (D × Module.End ℚ ℚ⟦G⟧)⟦ℝ⟧) : Prop :=
  ExpRel γ 𝔤.hom a.1 (mapHom (RingHom.fst _ _) X) ∧ (∀ r, (X.coeff r).2 ∈ 𝔤.homog r) ∧
    ∀ s, 𝔤.hat (a.2 s) = act (mapHom (RingHom.snd _ _) X) (𝔤.hat s)

variable {γ} {𝔤 : Grading G} {a b : D × Module.End ℚ ℚ⟦G⟧} {X Y : (D × Module.End ℚ ℚ⟦G⟧)⟦ℝ⟧}

theorem IsExp.add (hγ : IsHughesEmb γ) (ha : IsExp γ 𝔤 a X) (hb : IsExp γ 𝔤 b Y) :
    IsExp γ 𝔤 (a + b) (X + Y) := by
  refine ⟨?_, fun r => (𝔤.homog r).add_mem (ha.2.1 r) (hb.2.1 r), fun s => ?_⟩
  · rw [map_add]
    exact ha.1.add hγ hb.1
  · rw [map_add, add_act, ← ha.2.2, ← hb.2.2, ← map_add]
    rfl

theorem IsExp.mul (hγ : IsHughesEmb γ) (ha : IsExp γ 𝔤 a X) (hb : IsExp γ 𝔤 b Y) :
    IsExp γ 𝔤 (a * b) (X * Y) := by
  refine ⟨?_, fun r => ?_, fun s => ?_⟩
  · rw [map_mul]
    exact ha.1.mul hγ hb.1
  · rw [coeff_mul, Prod.snd_sum]
    refine sum_mem fun ij hij => ?_
    rw [← (Finset.mem_antidiagonal.1 hij).2.2]
    exact Grading.mul_mem_homog (ha.2.1 _) (hb.2.1 _)
  · rw [map_mul, act_mul, ← hb.2.2, ← ha.2.2]
    rfl

theorem isExp_single {r : ℝ} (h₁ : a.1 ∈ degreePart γ 𝔤.hom r) (h₂ : a.2 ∈ 𝔤.homog r) :
    IsExp γ 𝔤 a (single r a) := by
  classical
  refine ⟨?_, fun s => ?_, fun s => ?_⟩
  · rw [mapHom_single]
    exact expRel_single h₁
  · rw [coeff_single]
    split
    · next hs => rw [hs]; exact h₂
    · exact zero_mem _
  · rw [mapHom_single]
    exact Grading.hat_of_homog h₂ s

/-- A pair that belongs to a subgroup `L` of `K` on which the degrees are `0` is its own
expansion. -/
theorem isExp_const {L : Subgroup G} (hL : L ≤ 𝔤.K) (h₀ : ∀ k ∈ L, 𝔤.h k = 0)
    (h₁ : a.1 ∈ Subfield.closure (groupHom γ '' L))
    (h₂ : ∀ Y : Set G, (∀ k ∈ L, ∀ y ∈ Y, k * y ∈ Y) → a.2 * restrict Y = restrict Y * a.2) :
    IsExp γ 𝔤 a (single 0 a) := by
  refine isExp_single (Or.inr ⟨1, 𝔤.K.one_mem, 𝔤.hom.map_one, a.1, ?_, by rw [map_one, mul_one]⟩)
    fun c => ?_
  · have h₃ : (L : Set G) ⊆ 𝔤.hom.ker := fun k hk => ⟨hL hk, h₀ k hk⟩
    exact Subfield.closure_mono (Set.image_mono h₃) h₁
  · rw [zero_add]
    refine h₂ _ fun k hk y hy => ⟨𝔤.mul_mem k (hL hk) y hy.1, ?_⟩
    rw [𝔤.map_mul k (hL hk) y hy.1, h₀ k hk, zero_add, hy.2]

variable [MulLeftMono G]

variable (γ) in
/-- The element `g` of `G` as an element of `D` and as an operator. -/
noncomputable def unitHom : G →* D × Module.End ℚ ℚ⟦G⟧ := (groupHom γ).prod translate

theorem isExp_unitHom {k : G} (hk : k ∈ 𝔤.K) :
    IsExp γ 𝔤 (unitHom γ k) (single (𝔤.h k) (unitHom γ k)) :=
  isExp_single (groupHom_mem_degreePart hk) (Grading.translate_mem_homog hk)

/-! ### Conjugation -/

/-- The grading that is obtained from another one by multiplication with `g`. -/
def Grading.comap (𝔤 : Grading G) (g : G) : Grading G where
  K :=
    { carrier := {k | g * k * g⁻¹ ∈ 𝔤.K}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        have h := 𝔤.K.mul_mem ha hb
        rwa [show g * a * g⁻¹ * (g * b * g⁻¹) = g * (a * b) * g⁻¹ by group] at h
      inv_mem' := fun {a} ha => by
        have h := 𝔤.K.inv_mem ha
        rwa [show (g * a * g⁻¹)⁻¹ = g * a⁻¹ * g⁻¹ by group] at h }
  C := {x | g * x ∈ 𝔤.C}
  h k := 𝔤.h (g * k * g⁻¹)
  H x := 𝔤.H (g * x)
  hom a ha b hb := by
    rw [← 𝔤.hom _ ha _ hb]
    exact congrArg 𝔤.h (by group)
  mul_mem k hk x hx := by
    have h := 𝔤.mul_mem _ hk _ hx
    rwa [show g * k * g⁻¹ * (g * x) = g * (k * x) by group] at h
  mono x hx y hy hxy := 𝔤.mono hx hy (mul_le_mul_right hxy g)
  map_mul k hk x hx := by
    rw [← 𝔤.map_mul _ hk _ hx]
    exact congrArg 𝔤.H (by group)

theorem Grading.translate_mul_proj (𝔤 : Grading G) (g : G) (c : ℝ) :
    translate g * (𝔤.comap g).proj c = 𝔤.proj c * translate g := by
  rw [proj, translate_mul_restrict]
  congr 2
  ext x
  change g * (g⁻¹ * x) ∈ 𝔤.C ∧ 𝔤.H (g * (g⁻¹ * x)) = c ↔ _
  rw [mul_inv_cancel_left]
  rfl

theorem Grading.translate_inv_mul_proj (𝔤 : Grading G) (g : G) (c : ℝ) :
    translate g⁻¹ * 𝔤.proj c = (𝔤.comap g).proj c * translate g⁻¹ := by
  have h₁ : translate g⁻¹ * translate g = (1 : Module.End ℚ ℚ⟦G⟧) := by
    rw [← _root_.map_mul, inv_mul_cancel, map_one]
  have h₂ : translate g * translate g⁻¹ = (1 : Module.End ℚ ℚ⟦G⟧) := by
    rw [← _root_.map_mul, mul_inv_cancel, map_one]
  calc translate g⁻¹ * 𝔤.proj c = translate g⁻¹ * (𝔤.proj c * translate g) * translate g⁻¹ := by
        rw [mul_assoc, mul_assoc, h₂, mul_one]
    _ = _ := by rw [← 𝔤.translate_mul_proj, ← mul_assoc, h₁, one_mul]

theorem IsExp.conj {g : G} (ha : IsExp γ (𝔤.comap g) a X) :
    IsExp γ 𝔤 (unitHom γ g * a * unitHom γ g⁻¹)
      (single 0 (unitHom γ g) * X * single 0 (unitHom γ g⁻¹)) := by
  refine ⟨?_, fun r c => ?_, fun s => ?_⟩
  · rw [map_mul, map_mul, mapHom_single, mapHom_single]
    exact ha.1.conj 𝔤.hom g fun k hk => ⟨hk, rfl⟩
  · rw [coeff_mul_single_zero, coeff_single_zero_mul]
    have h₁ := ha.2.1 r c
    change translate g * (X.coeff r).2 * translate g⁻¹ * 𝔤.proj c =
      𝔤.proj (r + c) * (translate g * (X.coeff r).2 * translate g⁻¹)
    rw [mul_assoc, 𝔤.translate_inv_mul_proj, ← mul_assoc, mul_assoc (translate g), h₁,
      ← mul_assoc, 𝔤.translate_mul_proj]
    simp only [mul_assoc]
  · have h₁ : ∀ t, 𝔤.hat (translate g t) = act (single 0 (translate g)) ((𝔤.comap g).hat t) :=
      fun t => HahnSeries.ext (funext fun c => by
        have h := coeff_act_single ((𝔤.comap g).hat t) 0 (translate g) c
        rw [zero_add] at h
        rw [h]
        exact (LinearMap.congr_fun (𝔤.translate_mul_proj g c) t).symm)
    have h₂ : ∀ t, (𝔤.comap g).hat (translate g⁻¹ t) =
        act (single 0 (translate g⁻¹)) (𝔤.hat t) :=
      fun t => HahnSeries.ext (funext fun c => by
        have h := coeff_act_single (𝔤.hat t) 0 (translate g⁻¹) c
        rw [zero_add] at h
        rw [h]
        exact (LinearMap.congr_fun (𝔤.translate_inv_mul_proj g c) t).symm)
    rw [map_mul, map_mul, mapHom_single, mapHom_single, act_mul, act_mul]
    change 𝔤.hat (translate g (a.2 (translate g⁻¹ s))) = _
    rw [h₁, ha.2.2, h₂]
    rfl

end P0038
