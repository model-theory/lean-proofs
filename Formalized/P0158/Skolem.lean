module

public import Formalized.Common.NSOP1.Basic

/-!
# Skolem functions and elementary substructures

* `P0158.skolem φ b`: a solution `x` of `φ(x; b)`, if there is one.
* `P0158.skolemFormula φ c z`: the formula in the variables `V` that says: if `φ(x; c)` has a
  solution, then `z` is one.
* `P0158.isModelSet_image_of_skolemFormula`: if a family `σ : V → 𝕄` satisfies, for every formula
  `φ` and every tuple `c` of variables in a set `F`, the formula `skolemFormula φ c z` for some
  `z` in `F`, then the image of `F` under `σ` is an elementary substructure.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

namespace P0158

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄]

open Classical in
/-- A **Skolem function**: a solution of `φ(x; b)` if there is one. -/
noncomputable def skolem [Nonempty 𝕄] {m : ℕ} (φ : L.Formula (Unit ⊕ Fin m)) (b : Fin m → 𝕄) :
    𝕄 :=
  if h : ∃ x, φ.Realize (Sum.elim (fun _ => x) b) then h.choose else Classical.arbitrary 𝕄

theorem realize_skolem [Nonempty 𝕄] {m : ℕ} {φ : L.Formula (Unit ⊕ Fin m)} {b : Fin m → 𝕄}
    (h : ∃ x, φ.Realize (Sum.elim (fun _ => x) b)) :
    φ.Realize (Sum.elim (fun _ => skolem φ b) b) := by
  simp only [skolem, h, dite_true]
  exact h.choose_spec

variable {V : Type*}

/-- The formula in the variables `V` that says: if `φ(x; c)` has a solution, then `z` is one. -/
noncomputable def skolemFormula {m : ℕ} (φ : L.Formula (Unit ⊕ Fin m)) (c : Fin m → V) (z : V) :
    L.Formula V :=
  (Formula.iExs Unit (φ.relabel (Sum.elim Sum.inr fun i => Sum.inl (c i)))).imp
    (φ.relabel (Sum.elim (fun _ => z) c))

theorem realize_skolemFormula {m : ℕ} {φ : L.Formula (Unit ⊕ Fin m)} {c : Fin m → V} {z : V}
    {σ : V → 𝕄} : (skolemFormula φ c z).Realize σ ↔
      ((∃ x, φ.Realize (Sum.elim (fun _ => x) (σ ∘ c))) →
        φ.Realize (Sum.elim (fun _ => σ z) (σ ∘ c))) := by
  have e1 : ∀ i : Unit → 𝕄, Sum.elim σ i ∘ Sum.elim Sum.inr (fun k => Sum.inl (c k)) =
      Sum.elim (fun _ => i ()) (σ ∘ c) := by
    intro i
    funext y
    rcases y with y | y <;> rfl
  have e2 : σ ∘ Sum.elim (fun _ : Unit => z) c = Sum.elim (fun _ => σ z) (σ ∘ c) := by
    funext y
    rcases y with y | y <;> rfl
  simp only [skolemFormula, Formula.realize_imp, Formula.realize_iExs, Formula.realize_relabel,
    e1, e2]
  exact ⟨fun h ⟨x, hx⟩ => h ⟨fun _ => x, hx⟩, fun h ⟨i, hi⟩ => h ⟨i (), hi⟩⟩

/-- The Skolem function gives a solution of the formula `skolemFormula`. -/
theorem realize_skolemFormula_of_eq [Nonempty 𝕄] {m : ℕ} {φ : L.Formula (Unit ⊕ Fin m)}
    {c : Fin m → V} {z : V} {σ : V → 𝕄} (h : σ z = skolem φ (σ ∘ c)) :
    (skolemFormula φ c z).Realize σ := by
  rw [realize_skolemFormula, h]
  exact realize_skolem

/-- **A set that is closed under Skolem functions is an elementary substructure**, for the values
of a family of variables. -/
theorem isModelSet_image_of_skolemFormula {σ : V → 𝕄} {F : Set V}
    (h : ∀ (m : ℕ) (φ : L.Formula (Unit ⊕ Fin m)) (c : Fin m → V), (∀ i, c i ∈ F) →
      ∃ z ∈ F, (skolemFormula φ c z).Realize σ) : IsModelSet L (σ '' F) := by
  refine isModelSet_of_forall_exists fun m φ b x hb hx => ?_
  choose c hc hcb using hb
  obtain ⟨z, hz, hzφ⟩ := h m φ c hc
  have hbc : σ ∘ c = b := funext hcb
  rw [realize_skolemFormula, hbc] at hzφ
  exact ⟨σ z, ⟨z, hz, rfl⟩, hzφ ⟨x, hx⟩⟩

end P0158
