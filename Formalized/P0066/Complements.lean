module

public import Formalized.P0066.Subgroups

/-!
# P0066: automorphisms of the group, and the cocycle

* For every real number `c`, the map `(x, s) ↦ (x, s + c x)` is an automorphism of the group `Gr a`
  (`P0066.shear`). These automorphisms are different for different `c`, and they form a definable
  family (`P0066.definable_shear`). So `Gr a` has an infinite definable family of definable
  automorphisms.
* If the set `{T a}` is not definable without parameters in the structure `(ℝ, ≤, +, ·, exp, F a)`,
  then there is no definable function `b` such that `F a (x, y) = b (x + y) - b x - b y` for all `x`
  and `y` (`P0066.not_coboundary`). So `F a` is a definable cocycle, but not the coboundary of a
  definable function.
* For the sequence `a = 0`, the group `Gr a` is the direct product of two definable subgroups of
  dimension one (`P0066.exists_isCompl_zero`). This is not used. It only shows that such pairs of
  subgroups exist for other sequences `a`.
-/

@[expose] public section

namespace P0066

open Set FirstOrder Language

variable {a : Seq}

/-! ### Automorphisms -/

/-- The automorphism `(x, s) ↦ (x, s + c x)` of the group `Gr a`. -/
def shear (a : Seq) (c : ℝ) : Gr a ≃* Gr a where
  toFun g := ⟨g.x, g.s + c * g.x⟩
  invFun g := ⟨g.x, g.s - c * g.x⟩
  left_inv g := by ext <;> simp
  right_inv g := by ext <;> simp
  map_mul' g h := by
    ext
    · simp
    · simp only [Gr.mul_s, Gr.mul_x]
      ring

theorem shear_apply (a : Seq) (c x s : ℝ) : shear a c ⟨x, s⟩ = ⟨x, s + c * x⟩ := rfl

theorem shear_injective (a : Seq) : Function.Injective (shear a) := fun c c' h ↦ by
  have h1 : shear a c ⟨1, 0⟩ = shear a c' ⟨1, 0⟩ := by rw [h]
  simpa [shear_apply] using h1

/-- The automorphisms `shear a c` form a definable family. -/
theorem definable_shear (a : Seq) :
    letI := str a
    (univ : Set ℝ).Definable Lc {z : Fin 1 ⊕ (Fin 2 ⊕ Fin 2) → ℝ |
      shear a (z (.inl 0)) ((interp a).proj (z ∘ .inr ∘ .inl)) =
        (interp a).proj (z ∘ .inr ∘ .inr)} := by
  let := str a
  have h : Dfn a fun z : Fin 1 ⊕ (Fin 2 ⊕ Fin 2) → ℝ ↦
      z (.inr (.inl 0)) = z (.inr (.inr 0)) ∧
        z (.inr (.inl 1)) + z (.inl 0) * z (.inr (.inl 0)) = z (.inr (.inr 1)) :=
    (Dfn.eq (.var _) (.var _)).and (.eq (.add (.var _) (.mul (.var _) (.var _))) (.var _))
  refine (h.congr fun z ↦ ?_).mono (empty_subset _)
  exact (Gr.ext_iff (x := (⟨z (.inr (.inl 0)), _⟩ : Gr a)) (y := ⟨_, _⟩)).symm

/-! ### The sequence `0` -/

/-- For the sequence `a = 0` the cocycle `F a` is `0`. -/
theorem F_zero (x y : ℝ) : F 0 x y = 0 := by simp [F, B]

/-- The subgroup `ℝ × {0}` of the group `Gr 0`. -/
def horiz : Subgroup (Gr 0) where
  carrier := {g | g.s = 0}
  mul_mem' {g h} hg hh := by simp_all [F_zero]
  one_mem' := rfl
  inv_mem' {g} hg := by simp_all

/-- The coordinate axes in the plane have dimension one. -/
theorem oDim_setOf_eq_zero (i : Fin 2) : oDim {w : Fin 2 → ℝ | w i = 0} = 1 := by
  refine le_antisymm (oDim_le_of_forall fun d σ hσ ⟨x, hx⟩ ↦ ?_)
    (le_oDim (fun _ : Fin 1 ↦ i.rev) (Function.injective_of_subsingleton _) ?_)
  · by_contra! hd
    have h2 : d = 2 := by
      have := Fintype.card_le_of_injective σ hσ
      simp only [Fintype.card_fin] at this
      lia
    subst h2
    obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.1 hσ) i
    have h3 : interior ((fun x : Fin 2 → ℝ ↦ x ∘ σ) '' {w | w i = 0}) ⊆
        interior ((fun y : Fin 2 → ℝ ↦ y j) ⁻¹' {0}) := by
      refine interior_mono ?_
      rintro _ ⟨w, hw, rfl⟩
      simpa [hj] using hw
    rw [← (isOpenMap_eval j).preimage_interior_eq_interior_preimage (continuous_apply j),
      interior_singleton, preimage_empty] at h3
    exact h3 hx
  · have h4 : (fun x : Fin 2 → ℝ ↦ x ∘ fun _ : Fin 1 ↦ i.rev) '' {w | w i = 0} = univ :=
      eq_univ_of_forall fun y ↦ ⟨fun l ↦ if l = i then 0 else y 0, by simp, by
        ext l
        rw [Subsingleton.elim l 0]
        fin_cases i <;> simp⟩
    simp [h4]

/-- For the sequence `a = 0` the group `Gr a` is the direct product of two definable subgroups of
dimension one. -/
theorem exists_isCompl_zero :
    letI := str 0
    ∃ H A : Subgroup (Gr 0),
      (interp 0).IsDefinable (H : Set (Gr 0)) ∧ (interp 0).IsDefinable (A : Set (Gr 0)) ∧
      oDim {x | x ∈ (interp 0).carrier ∧ (interp 0).proj x ∈ H} = 1 ∧
      oDim {x | x ∈ (interp 0).carrier ∧ (interp 0).proj x ∈ A} = 1 ∧ IsCompl H A := by
  let := str 0
  refine ⟨Gr.vert 0, horiz, isDefinable_vert 0, ?_, oDim_vert 0, ?_, ?_⟩
  · have h : Dfn 0 fun w : Fin 2 → ℝ ↦ w 1 + w 1 = w 1 := .eq (.add (.var _) (.var _)) (.var _)
    have h' : Dfn 0 fun w : Fin 2 → ℝ ↦ w ∈ (interp 0).carrier ∧ (interp 0).proj w ∈ horiz :=
      h.congr fun w ↦ add_eq_left.trans (and_iff_right trivial).symm
    exact Definable.mono h' (empty_subset _)
  · rw [← oDim_setOf_eq_zero 1]
    exact congrArg oDim (Set.ext fun _ ↦ and_iff_right trivial)
  · refine ⟨Subgroup.disjoint_def.2 fun {g} h1 h2 ↦ Gr.ext h1 h2, ?_⟩
    rw [codisjoint_iff, eq_top_iff]
    intro g _
    have h1 : g = ⟨0, g.s⟩ * ⟨g.x, 0⟩ := by ext <;> simp [F_zero]
    rw [h1]
    exact Subgroup.mul_mem_sup (show (⟨0, g.s⟩ : Gr 0) ∈ Gr.vert 0 from rfl)
      (show (⟨g.x, 0⟩ : Gr 0) ∈ horiz from rfl)

/-! ### Coboundaries -/

variable {D : Real.OMinimalStructure}
  (hexp : D.IsDefinableFun univ fun x : Fin 1 → ℝ ↦ Real.exp (x 0))
  (han : ∀ c : Seq, Bdd c → D.IsDefinableFun {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1}
    fun x ↦ ∑' j, c j * (4⁻¹ : ℝ) ^ j * x 0 ^ j)

include hexp han

/-- Suppose that the set `{T a}` is not definable without parameters in the structure
`(ℝ, ≤, +, ·, exp, F a)`. Then the cocycle `F a` is not the coboundary of a definable function. -/
theorem not_coboundary (ha : Bdd a)
    (hT : ∀ ψ : Lc.BoundedFormula Empty 1, Sat a ψ ≠ {w | w 0 = T a}) {b : ℝ → ℝ}
    (hb : letI := str a; (univ : Set ℝ).Definable Lc {w : Fin 2 → ℝ | w 1 = b (w 0)}) :
    ¬ ∀ x y, F a x y = b (x + y) - b x - b y := by
  intro h
  let H : Subgroup (Gr a) :=
    { carrier := {g | g.s = b g.x}
      mul_mem' := fun {g g'} hg hg' ↦ by
        simp only [mem_ofPred_eq] at hg hg' ⊢
        rw [Gr.mul_s, Gr.mul_x, hg, hg', h]
        ring
      one_mem' := by
        have h0 := h 0 0
        simp only [F_zero_left, add_zero] at h0
        simp only [mem_ofPred_eq, Gr.one_s, Gr.one_x]
        linarith
      inv_mem' := fun {g} hg ↦ by
        have h0 := h 0 0
        have h1 := h g.x (-g.x)
        simp only [F_zero_left, F_neg_right, add_zero, add_neg_cancel] at h0 h1
        simp only [mem_ofPred_eq, Gr.inv_s, Gr.inv_x] at hg ⊢
        linarith }
  obtain ⟨ψ, hψ⟩ := exists_formula_of_subgroup hexp han ha (H := H) hb fun _ _ ↦ Iff.rfl
  exact hT ψ hψ

end P0066
