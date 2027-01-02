module

public import Formalized.P0149.Defs
public import Mathlib.Tactic.Abel

/-!
# Rectangles on quadratic fibres

An alternating sum on four corners does not change under translation. Hence three corners
in a translated fibre force the fourth whenever some translate contains all four.
-/

@[expose] public section

namespace P0149

variable {G O : Type*} [AddCommGroup G] [AddCommGroup O] {A : Set G}

/-- The alternating sum of four values, with origin `x`. -/
def rectangle (Q : G → O) (u v x : G) : O :=
  Q (x + u + v) - Q (x + u) - Q (x + v) + Q x

/-- Restrict a shattered grid to the first two rows and columns. -/
theorem Shatters.two {k : ℕ} (h : Shatters A k) (hk : 2 ≤ k) : Shatters A 2 := by
  obtain ⟨a, b, h⟩ := h
  let e : Fin 2 → Fin k := Fin.castLE hk
  have he : Function.Injective e := Fin.castLE_injective _
  refine ⟨a ∘ e, b ∘ e, fun I => ?_⟩
  obtain ⟨c, hc⟩ := h ((Prod.map e e) '' I)
  refine ⟨c, fun i j => (hc (e i) (e j)).trans ?_⟩
  constructor
  · rintro ⟨w, hw, heq⟩
    have hw' : w = (i, j) := he.prodMap he heq
    exact hw' ▸ hw
  · exact fun h => ⟨(i, j), h, rfl⟩

/-- Translation invariance of alternating sums precludes shattering grids of side at least
two, for any fixed fibre. -/
theorem not_shatters_fibre {Q : G → O}
    (hQ : ∀ u v x y, rectangle Q u v x = rectangle Q u v y)
    (d : O) {k : ℕ} (hk : 2 ≤ k) : ¬ Shatters {x | Q x = d} k := by
  intro hs
  obtain ⟨a, b, h⟩ := hs.two hk
  obtain ⟨x, hx⟩ := h Set.univ
  obtain ⟨y, hy⟩ := h {w | w ≠ (0, 0)}
  have h₁ (i j) : Q (a i + b j + x) = d := (hx i j).2 trivial
  have h₂ (i j) (hij : (i, j) ≠ ((0, 0) : Fin 2 × Fin 2)) :
      Q (a i + b j + y) = d := (hy i j).2 hij
  have h₃ (z : G) :
      rectangle Q (a 1 - a 0) (b 1 - b 0) (a 0 + b 0 + z) =
      Q (a 1 + b 1 + z) - Q (a 1 + b 0 + z) - Q (a 0 + b 1 + z) + Q (a 0 + b 0 + z) := by
    unfold rectangle
    congr 1
    congr 1
    · congr 1 <;> congr 1 <;> abel
    · congr 1
      abel
  have h₄ := hQ (a 1 - a 0) (b 1 - b 0) (a 0 + b 0 + x) (a 0 + b 0 + y)
  rw [h₃, h₃, h₁, h₁, h₁, h₁, h₂ 1 1 (by decide), h₂ 1 0 (by decide),
    h₂ 0 1 (by decide)] at h₄
  exact (hy 0 0).1 (add_left_cancel h₄).symm rfl

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G] [Module (ZMod p) O]

/-- The diagonal of a bilinear map. No nonsingularity assumption is made. -/
def quad (B : G →ₗ[ZMod p] G →ₗ[ZMod p] O) (x : G) : O := B x x

/-- The symmetric bilinear map giving the second differences. -/
def polar (B : G →ₗ[ZMod p] G →ₗ[ZMod p] O) : G →ₗ[ZMod p] G →ₗ[ZMod p] O :=
  B + B.flip

theorem quad_add (B : G →ₗ[ZMod p] G →ₗ[ZMod p] O) (x y : G) :
    quad B (x + y) = quad B x + quad B y + polar B x y := by
  simp only [quad, polar, map_add, LinearMap.add_apply, LinearMap.flip_apply]
  abel

theorem rectangle_quad (B : G →ₗ[ZMod p] G →ₗ[ZMod p] O) (u v x : G) :
    rectangle (quad B) u v x = polar B u v := by
  rw [rectangle, quad_add, quad_add B x v, map_add, LinearMap.add_apply]
  abel

theorem not_shatters_quad (B : G →ₗ[ZMod p] G →ₗ[ZMod p] O) (d : O) {k : ℕ}
    (hk : 2 ≤ k) : ¬ Shatters {x | quad B x = d} k :=
  not_shatters_fibre (by intros; rw [rectangle_quad, rectangle_quad]) d hk

end P0149
