module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Formalized.Common.Supersimple
public import Formalized.P0079.PresentationCompanion

/-!
# P0079: groups with a homomorphism onto the integers

Let `S` be the model companion of the theory of infinite nondegenerate spaces with an action of a
group `G` by isometries (`P0079.Presentation.companion`). Suppose that there is a homomorphism `χ`
from `G` onto the group of integers. This file shows that `S` is not supersimple
(`P0079.Presentation.not_isSupersimple_companion`).

## The proof

Let `W₀` be the space of all sequences of power series over the field with two elements, with the
zero form, on which `g` acts as the multiplication by `(1 + X) ^ χ g`
(`P0079.powerSeriesAction`). If `χ t = 1`, then the element `p = 1 + t` of the group algebra acts as
the multiplication by `X`. In `W₀` consider the vectors

`a = (1, X, X², …)` and `d j = (1, X, …, X ^ (j - 1), 0, 0, …)`.

The vector `a + d j` is divisible by `X ^ j`. Embed `W₀` into a model `M` of `S`
(`P0079.FormAction.exists_extension`), and let `B` be the set of all `d j`. Let `A` be a finite
subset of `B`, say `A ⊆ {d 0, …, d j}`. The formula `∃ z, x + y = p ^ (j + 1) z` is true for `a` and
`y = d (j + 1)`. It divides over `A`: for every `i` the linear map
`αᵢ x = x + (x j) • e (j + 1 + i)` is an automorphism of `W₀` that fixes the vectors
`d 0, …, d j`. It extends to an embedding of `M` into itself, which is elementary, so
`αᵢ (d (j + 1))` has the same type as `d (j + 1)` over `A`. But for two different `i` the
difference of these vectors is not divisible by `p ^ (j + 1)` in `W₀`, and hence not in `M`, because
there is an equivariant linear retraction of `M` onto `W₀`.
-/

@[expose] public noncomputable section

namespace P0079

open FirstOrder Language Structure MonoidAlgebra FormAction Theory

variable {G : Type} [Group G] {L : Language.{0, 0}} (𝒮 : Presentation G L)

/-- The power series `1 + X` as a unit of the ring of power series. -/
def oneAddX : (PowerSeries k)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff (φ := (1 + PowerSeries.X : PowerSeries k)).2
    (by simp)).unit

theorem coe_oneAddX : (oneAddX : PowerSeries k) = 1 + PowerSeries.X := rfl

/-- The space of all sequences of power series with the zero form, on which the element `g` of the
group acts as the multiplication by `(1 + X) ^ χ g`. -/
def powerSeriesAction (χ : G →* Multiplicative ℤ) : FormAction G (ℕ → PowerSeries k) where
  B := 0
  ρ := (Module.toModuleEnd k (S := PowerSeries k) (ℕ → PowerSeries k)).toMonoidHom.comp
    ((Units.coeHom _).comp ((zpowersHom _ oneAddX).comp χ))
  alt _ := rfl
  isometry _ _ _ := rfl

theorem powerSeriesAction_ρ (χ : G →* Multiplicative ℤ) (g : G) (x : ℕ → PowerSeries k) :
    (powerSeriesAction χ).ρ g x =
      ((oneAddX ^ (χ g).toAdd : (PowerSeries k)ˣ) : PowerSeries k) • x :=
  rfl

/-- If `χ t = 1`, then `1 + t` acts as the multiplication by `X`. -/
theorem powerSeriesAction_op {χ : G →* Multiplicative ℤ} {t : G} (ht : χ t = Multiplicative.ofAdd 1)
    (j : ℕ) (x : ℕ → PowerSeries k) :
    (powerSeriesAction χ).op ((single 1 1 + single t 1) ^ j) x =
      (PowerSeries.X : PowerSeries k) ^ j • x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, map_mul, mul_apply_eq_comp, ih, map_add, LinearMap.add_apply, op_single_one,
      op_single_one, powerSeriesAction_ρ, powerSeriesAction_ρ, ht, map_one, pow_succ, mul_smul]
    congr 1
    simp only [toAdd_one, zpow_zero, Units.val_one, one_smul, toAdd_ofAdd, zpow_one, coe_oneAddX,
      add_smul]
    rw [← add_assoc, ZModModule.add_self, zero_add]

namespace Presentation

/-- There is a formula that says that `x + y` is in the image of the operator of `q`. -/
theorem exists_formula_op (q : k[G]) : ∃ φ : L.Formula (Fin 1 ⊕ Fin 1),
    ∀ {V : Type} [AddCommGroup V] [Module k V] [L.Structure V] {F : FormAction G V},
      𝒮.Represents F → V ⊨ 𝒮.T → ∀ x y : Fin 1 → V,
        φ.Realize (Sum.elim x y) ↔ ∃ z, x 0 + y 0 = F.op q z := by
  obtain ⟨φ, hφ⟩ := UniformlyDefinable.exists_elem
    (P := fun (M : 𝒮.Model) (v : Fin 1 ⊕ Fin 1 → M) z =>
      v (Sum.inl 0) + v (Sum.inr 0) = (action M).op q z)
    ((definableFun_add (UniformlyDefinableFun.var _ _) (UniformlyDefinableFun.var _ _)).eq
      (definableFun_op q (UniformlyDefinableFun.var _ (Sum.inr ()))))
  refine ⟨φ, fun {V} _ _ _ F hF hV => ?_⟩
  exact (represents_action (.of 𝒮.T V)).unique (V := V) (a₁ := _) (m₁ := _)
    (fun [AddCommGroup V] [Module k V] F => ∀ x y : Fin 1 → V,
      φ.Realize (Sum.elim x y) ↔ ∃ z, x 0 + y 0 = F.op q z)
    (fun x y => hφ (.of 𝒮.T V) (Sum.elim x y)) _ _ F hF

/-- If the group has a homomorphism onto the group of integers, then the model companion is **not
supersimple**. -/
theorem not_isSupersimple_companion {χ : G →* Multiplicative ℤ} {t : G}
    (ht : χ t = Multiplicative.ofAdd 1) : ¬ 𝒮.companion.IsSupersimple := by
  classical
  rintro ⟨-, h⟩
  -- the model
  obtain ⟨W, _, _, H, f, hf, hH, hinf, hD, hO, ⟨r, hr, hrf⟩, hext⟩ :=
    exists_extension (powerSeriesAction χ)
  obtain ⟨_, hH'⟩ := 𝒮.exists_represents H
  have hW : W ⊨ 𝒮.companion := model_companion_iff.2 ⟨_, _, H, hH', hH, hinf, hD, hO⟩
  have hWT : W ⊨ 𝒮.T := hW.mono 𝒮.T_subset_companion
  have : Nonempty W := ⟨0⟩
  -- the vectors
  let d : ℕ → ℕ → PowerSeries k := fun j l => if l < j then PowerSeries.X ^ l else 0
  let a₀ : ℕ → PowerSeries k := fun l => PowerSeries.X ^ l
  obtain ⟨A, hAB, hA, hnf⟩ := h W 1 (fun _ => f a₀) (Set.range fun j => f (d j))
  apply hnf
  obtain ⟨j, hj⟩ : ∃ j, ∀ x ∈ A, ∃ l ≤ j, f (d l) = x := by
    choose! idx hidx using fun x (hx : x ∈ A) => hAB hx
    obtain ⟨j, hj⟩ := (hA.image idx).bddAbove
    exact ⟨j, fun x hx => ⟨idx x, hj ⟨x, hx, rfl⟩, hidx x hx⟩⟩
  -- the formula
  let q : k[G] := (single 1 1 + single t 1) ^ (j + 1)
  obtain ⟨φ, hφ⟩ := 𝒮.exists_formula_op q
  refine ⟨1, φ, fun _ => f (d (j + 1)), fun _ => ⟨j + 1, rfl⟩, ?_, Formula.Divides.forks ?_⟩
  · refine (hφ hH' hWT _ _).2
      ⟨f fun l => if l < j + 1 then 0 else PowerSeries.X ^ (l - (j + 1)), ?_⟩
    rw [← hf.apply_op, powerSeriesAction_op ht, ← map_add]
    congr 1
    funext l
    by_cases hl : l ≤ j
    · simp [a₀, d, hl, ZModModule.add_self]
    · simp [a₀, d, hl, ← pow_add, Nat.add_sub_cancel' (not_le.1 hl)]
  · -- the automorphisms `α i` of `W₀`, and their extensions to the model
    let α : ℕ → (ℕ → PowerSeries k) →ₗ[PowerSeries k] (ℕ → PowerSeries k) := fun i =>
      LinearMap.id + LinearMap.single _ (fun _ => PowerSeries k) (j + 1 + i) ∘ₗ LinearMap.proj j
    have hα : ∀ i x, α i x = x + Pi.single (j + 1 + i) (x j) := fun _ _ => rfl
    have hαα : ∀ i, Function.Involutive (α i) := fun i x => by
      rw [hα i x, map_add, hα, hα, Pi.single_eq_of_ne (by omega), Pi.single_zero, add_zero,
        add_assoc, ZModModule.add_self, add_zero]
    choose β hβ hβf using fun i => hext ((LinearEquiv.ofInvolutive (α i) (hαα i)).restrictScalars k)
      (fun _ _ => rfl) fun g v => map_smul (α i) _ v
    have hdj : d (j + 1) j = PowerSeries.X ^ j := ite_eq_left (Nat.lt_succ_self j)
    have hid : (ElementaryEmbedding.refl L W : W → W) = id := funext ElementaryEmbedding.refl_apply
    refine ⟨W, inferInstance, .refl L W, 2, fun i _ => f (α i (d (j + 1))), fun i => ?_,
      fun s hs => ?_⟩
    · -- the types over `A`
      have := (𝒮.isModelComplete_companion.toElementaryEmbedding
        (hH'.toEmbedding hH' (hβ i))).sameType
          (Sum.elim (fun _ : Fin 1 => f (d (j + 1))) fun x : A => (x : W))
      rw [Theory.IsModelComplete.coe_toElementaryEmbedding] at this
      rw [hid, Set.image_id]
      refine SameType.symm ?_
      convert this using 1
      · rfl
      · funext x
        rcases x with x | ⟨x, hx⟩
        · exact (hβf i _).symm
        · obtain ⟨l, hl, rfl⟩ := hj x hx
          refine Eq.trans (congrArg f ?_) (hβf i _).symm
          change _ = α i (d l)
          rw [hα, show d l j = 0 from ite_eq_right (by omega), Pi.single_zero, add_zero]
    · -- two of the formulas are inconsistent
      obtain ⟨i, i', hii', rfl⟩ := Finset.card_eq_two.1 hs
      rintro ⟨x, hx⟩
      obtain ⟨z, hz⟩ := (hφ hH' hWT _ _).1 (hx i (by simp))
      obtain ⟨z', hz'⟩ := (hφ hH' hWT _ _).1 (hx i' (by simp))
      have h₁ : α i (d (j + 1)) + α i' (d (j + 1)) =
          (PowerSeries.X : PowerSeries k) ^ (j + 1) • r (z + z') := by
        rw [← powerSeriesAction_op ht, ← map_op_of_comm hr, map_add (H.op _), ← hz, ← hz',
          add_add_add_comm, ZModModule.add_self, zero_add, ← map_add, hrf]
      have h₂ := congrArg (PowerSeries.coeff j) (congrFun h₁ (j + 1 + i))
      rw [hα, hα, hdj, add_add_add_comm, ZModModule.add_self, zero_add, Pi.add_apply,
        Pi.single_eq_same, Pi.single_eq_of_ne (by omega), add_zero, Pi.smul_apply, smul_eq_mul,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, ite_eq_left rfl,
        ite_eq_right (by omega)] at h₂
      exact one_ne_zero h₂

end Presentation

end P0079
