module

public import Formalized.P0038.Rigid.Order
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# Formal series on a left-ordered group

Let `G` be a group with a linear order that is invariant under multiplication from the left. A
formal series on `G` is a function from `G` to `ℚ` with well-ordered support. We write `ℚ⟦G⟧` for
the space of the formal series.

* `P0038.restrict Y`: the operator that restricts a series to the subset `Y` of `G`.
* `P0038.translate g`: the action of the element `g` of `G` on the series.
* `P0038.isPWO_of_fibers`: a criterion for well-ordered sets.
-/

@[expose] public section

universe u

open HahnSeries

namespace P0038

/-- A subset `X` of a linear order is well-ordered if it has a monotone map to a well-ordered set
with well-ordered fibres. -/
theorem isPWO_of_fibers {α β : Type*} [LinearOrder α] [LinearOrder β] {X : Set α} {f : α → β}
    (hf : MonotoneOn f X) {Y : Set β} (hY : Y.IsPWO) (hXY : ∀ x ∈ X, f x ∈ Y)
    (h : ∀ b, {x ∈ X | f x = b}.IsPWO) : X.IsPWO := by
  rw [Set.isPWO_iff_isWF]
  have h₀ : (f '' X).IsWF := hY.isWF.mono (by rintro _ ⟨x, hx, rfl⟩; exact hXY x hx)
  have h₁ : X.WellFoundedOn (Function.onFun (fun a b : β => a < b) f) :=
    Set.wellFoundedOn_image.1 h₀
  have h₂ := Set.WellFoundedOn.prod_lex_of_wellFoundedOn_fiber (rβ := fun x y : α => x < y)
    (g := id) h₁ fun b => (h b).isWF
  refine h₂.mono' fun x hx y hy hxy => ?_
  obtain h₃ | h₃ := (hf hx hy hxy.le).lt_or_eq
  · exact Prod.Lex.left _ _ h₃
  · exact (Prod.lex_def).2 (Or.inr ⟨h₃, hxy⟩)

variable {G : Type u} [LinearOrder G]

/-- The restriction of a series to the subset `Y` of `G`. -/
noncomputable def restrict (Y : Set G) : Module.End ℚ ℚ⟦G⟧ where
  toFun s := ⟨Y.indicator s.coeff, s.isPWO_support.mono fun _ hx h₀ =>
    hx (Set.indicator_apply_eq_zero.2 fun _ => h₀)⟩
  map_add' s t := by
    ext x
    exact congrFun (Set.indicator_add Y s.coeff t.coeff) x
  map_smul' q s := by
    ext x
    exact congrFun (Set.indicator_const_smul Y q s.coeff) x

theorem coeff_restrict (Y : Set G) (s : ℚ⟦G⟧) (x : G) :
    (restrict Y s).coeff x = Y.indicator s.coeff x := rfl

theorem coeff_restrict_of_mem {Y : Set G} (s : ℚ⟦G⟧) {x : G} (hx : x ∈ Y) :
    (restrict Y s).coeff x = s.coeff x := Set.indicator_of_mem hx _

theorem coeff_restrict_of_notMem {Y : Set G} (s : ℚ⟦G⟧) {x : G} (hx : x ∉ Y) :
    (restrict Y s).coeff x = 0 := Set.indicator_of_notMem hx _

theorem restrict_mul_restrict (Y Z : Set G) :
    restrict Y * restrict Z = restrict (Y ∩ Z) := by
  ext s x
  change Y.indicator (Z.indicator s.coeff) x = (Y ∩ Z).indicator s.coeff x
  rw [Set.indicator_indicator]

theorem restrict_restrict (Y Z : Set G) (s : ℚ⟦G⟧) :
    restrict Y (restrict Z s) = restrict (Y ∩ Z) s :=
  LinearMap.congr_fun (restrict_mul_restrict Y Z) s

variable [Group G] [MulLeftMono G]

/-- The action of the element `g` of `G` on the series: the coefficient of `g s` at `x` is the
coefficient of `s` at `g⁻¹ x`. -/
noncomputable def translate : G →* Module.End ℚ ℚ⟦G⟧ where
  toFun g :=
    { toFun := fun s => ⟨fun x => s.coeff (g⁻¹ * x),
        (s.isPWO_support.image_of_monotone (f := fun x => g * x)
          fun _ _ h => mul_le_mul_right h g).mono fun x hx =>
            ⟨g⁻¹ * x, hx, mul_inv_cancel_left g x⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext s x
    change s.coeff (1⁻¹ * x) = s.coeff x
    rw [inv_one, one_mul]
  map_mul' g g' := by
    ext s x
    change s.coeff ((g * g')⁻¹ * x) = s.coeff (g'⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

theorem coeff_translate (g : G) (s : ℚ⟦G⟧) (x : G) :
    (translate g s).coeff x = s.coeff (g⁻¹ * x) := rfl

theorem translate_mul_restrict (g : G) (Y : Set G) :
    translate g * restrict Y = restrict ((fun x => g⁻¹ * x) ⁻¹' Y) * translate g := by
  ext s x
  rfl

end P0038
