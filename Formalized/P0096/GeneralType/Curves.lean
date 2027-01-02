module

public import Formalized.P0096.GeneralType.Defs

/-!
# P0096: two curves of general type

The function fields of the curves `y² = x⁵ - 1`, of genus 2, and `y² = x¹⁰ - 1`, of genus 4, are of
general type. The differential forms `dx/y` and `x dx/y` are regular, and their quotient is `x`.

## Main statements

* `P0096.isGeneralType_curve₅` and `P0096.isGeneralType_curve₁₀`.
-/

@[expose] public section

namespace P0096

open MvPolynomial

variable {Ω : Type} [Field Ω] {F E : Subfield Ω} {V : Subring Ω}

theorem IsValRing.mem_of_sq (h : IsValRing E V) {x : Ω} (hx : x ∈ E) (hx2 : x ^ 2 ∈ V) : x ∈ V :=
  h.mem_of_monic (n := 2) (c := ![-x ^ 2, 0]) (fun i ↦ by
    fin_cases i
    · exact V.neg_mem hx2
    · exact V.zero_mem) hx (by simp)

/-- A criterion for general type in transcendence degree one: the form `dx/y` and the form
`x dx/y` are regular. -/
theorem isGeneralType_of_forms [CharZero Ω] {x y : Ω} (hx : Transcendental F x) (hy0 : y ≠ 0)
    (hy : IsAlgebraic ↥(F ⊔ Subfield.closure {x}) y)
    (h : ∀ (δ : Ω → Ω), IsDer F (F ⊔ Subfield.closure {x, y}) δ → δ x = 1 → ∀ V,
      IsPrimeDiv F (F ⊔ Subfield.closure {x, y}) 1 V → ∀ a, a = 1 ∨ a = x →
        ∃ b ∈ V, ∃ u ∈ V, a / y = b * δ u) :
    IsGeneralType F (F ⊔ Subfield.closure {x, y}) := by
  classical
  let E := F ⊔ Subfield.closure {x, y}
  have hxE : x ∈ E := mem_sup_closure (by simp)
  have hyE : y ∈ E := mem_sup_closure (by simp)
  have hrange : Set.range (fun _ : Fin 1 ↦ x) = {x} := Set.range_const
  have halg : ∀ z ∈ E, IsAlgebraic ↥(F ⊔ Subfield.closure {x}) z := by
    intro z hz
    have h1 : E ≤ (F ⊔ Subfield.closure {x}) ⊔ Subfield.closure {y} := by
      refine sup_closure_le.2 ⟨(le_sup_left : F ≤ _).trans le_sup_left, ?_⟩
      rintro z (rfl | rfl)
      · exact (le_sup_left : F ⊔ Subfield.closure {z} ≤ _) (mem_sup_closure rfl)
      · exact mem_sup_closure rfl
    refine isAlgebraic_sup_closure ?_ (h1 hz)
    rintro _ rfl
    exact hy
  obtain ⟨δ, hδ⟩ := exists_coord (F := F) (E := E) le_sup_left (t := fun _ : Fin 1 ↦ x)
    (fun _ ↦ hxE) (algebraicIndependent_unique_type_iff.2 hx) (by rw [hrange]; exact halg)
  have hδx : δ 0 x = 1 := by simpa using hδ.dual 0 0
  have hjac : ∀ u : Fin 1 → Ω, jac δ u = δ 0 (u 0) := fun u ↦ by
    rw [jac, Matrix.det_fin_one]
    rfl
  have hform : ∀ a, a = 1 ∨ a = x → RegForm F E δ 1 (a / y) := by
    intro a ha
    refine ⟨E.div_mem ?_ hyE, fun V hV ↦ ?_⟩
    · rcases ha with rfl | rfl
      · exact E.one_mem
      · exact hxE
    · obtain ⟨b, hb, u, hu, h1⟩ := h (δ 0) (hδ.der 0) hδx V hV a ha
      exact ⟨b, hb, fun _ ↦ u, fun _ ↦ hu, by rw [hjac, pow_one, h1]⟩
  refine ⟨⟨{x, y}, by simp⟩, 1, _, δ, hδ, 1, one_pos, fun z hz ↦ ?_⟩
  refine isAlgebraic_mono (sup_closure_le.2 ⟨le_sup_left, ?_⟩) (halg z hz)
  rintro _ rfl
  refine mem_sup_closure ⟨_, _, hform _ (Or.inr rfl), hform 1 (Or.inl rfl),
    div_ne_zero one_ne_zero hy0, ?_⟩
  field_simp

variable {κ : Type} [Field κ] {ρ : V →+* κ}

/-- The regularity of the forms `dx/y` and `x dx/y` on `y² = x ^ N - 1` at the points with a finite
coordinate `x`. -/
theorem exists_regular_finite [CharZero Ω] {N : ℕ} (hN : 2 ≤ N) {x y : Ω}
    (hxy : y ^ 2 = x ^ N - 1) (hy0 : y ≠ 0) {δ : Ω → Ω} (hδ : IsDer F E δ) (hxE : x ∈ E)
    (hyE : y ∈ E) (hδx : δ x = 1) (hV : IsValRing E V) (hF : ∀ x ∈ F, x ∈ V)
    (hρ : ∀ x : V, ρ x = 0 ↔ ((x : Ω) = 0 ∨ (x : Ω)⁻¹ ∉ V)) (hxV : x ∈ V) {a : Ω}
    (ha : a = 1 ∨ a = x) : ∃ b ∈ V, ∃ u ∈ V, a / y = b * δ u := by
  have haV : a ∈ V := by
    rcases ha with rfl | rfl
    · exact V.one_mem
    · exact hxV
  have hyV : y ∈ V := hV.mem_of_sq hyE (by rw [hxy]; exact V.sub_mem (V.pow_mem hxV N) V.one_mem)
  by_cases hyu : y⁻¹ ∈ V
  · exact ⟨a * y⁻¹, V.mul_mem haV hyu, x, hxV, by rw [hδx, mul_one, div_eq_mul_inv]⟩
  · have h1 : ρ ⟨y, hyV⟩ = 0 := (hρ _).2 (Or.inr hyu)
    have h2 : ρ ⟨x, hxV⟩ ≠ 0 := by
      intro h3
      have h4 : (⟨y, hyV⟩ : V) ^ 2 = ⟨x, hxV⟩ ^ N - 1 := Subtype.ext hxy
      have h5 := congrArg ρ h4
      rw [map_pow, h1, map_sub, map_pow, h3, map_one, zero_pow (by omega), zero_pow (by omega)]
        at h5
      simp at h5
    have h3 := (hρ _).not.1 h2
    push Not at h3
    obtain ⟨hx0, hxi⟩ := h3
    have hδy : 2 * y * δ y = N * x ^ (N - 1) := by
      have h4 := hδ.pow hyE 2
      rw [hxy, hδ.sub (E.pow_mem hxE N) E.one_mem, hδ.pow hxE, hδ.one, hδx] at h4
      push_cast at h4
      linear_combination -h4
    have hN0 : (N : Ω) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    refine ⟨2 * a * (N : Ω)⁻¹ * x⁻¹ ^ (N - 1), ?_, y, hyV, ?_⟩
    · refine V.mul_mem (V.mul_mem (V.mul_mem ?_ haV) (hF _ (F.inv_mem (natCast_mem F N))))
        (V.pow_mem hxi _)
      exact_mod_cast natCast_mem V 2
    · have hx0' : x ≠ 0 := hx0
      have h4 : x ^ (N - 1) ≠ 0 := pow_ne_zero _ hx0'
      have h5 : δ y = N * x ^ (N - 1) / (2 * y) := by
        rw [← hδy]
        field_simp
      rw [h5, inv_pow]
      field_simp

/-- The curve `y² = x⁵ - 1` is of general type. -/
theorem isGeneralType_curve₅ [CharZero Ω] (F : Subfield Ω) (x y : Ω) (hxy : y ^ 2 = x ^ 5 - 1) :
    IsGeneralType F (F ⊔ Subfield.closure {x, y}) := by
  classical
  have hyalg : IsAlgebraic ↥(F ⊔ Subfield.closure {x}) y := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    rw [hxy]
    have h1 : x ∈ F ⊔ Subfield.closure {x} := mem_sup_closure rfl
    exact isAlgebraic_algebraMap (⟨_, Subfield.sub_mem _ (Subfield.pow_mem _ h1 5)
      (Subfield.one_mem _)⟩ : ↥(F ⊔ Subfield.closure {x}))
  by_cases hx : IsAlgebraic F x
  · have h1 := IsGeneralType.of_isAlgebraic F {x, y} (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hx
      · rw [Finset.mem_singleton.1 hz]
        refine isAlgebraic_trans le_sup_left (fun w hw ↦ isAlgebraic_sup_closure ?_ hw) hyalg
        rintro _ rfl
        exact hx)
    simpa using h1
  have hy0 : y ≠ 0 := by
    rintro rfl
    refine hx (IsAlgebraic.of_pow (n := 5) (by norm_num) ?_)
    have h1 : x ^ 5 = 1 := by linear_combination -hxy
    rw [h1]
    exact isAlgebraic_one
  refine isGeneralType_of_forms hx hy0 hyalg fun δ hδ hδx V hV a ha ↦ ?_
  let E := F ⊔ Subfield.closure {x, y}
  have hxE : x ∈ E := mem_sup_closure (by simp)
  have hyE : y ∈ E := mem_sup_closure (by simp)
  obtain ⟨κ, _, ρ, hρ⟩ := hV.val.exists_residue
  by_cases hxV : x ∈ V
  · exact exists_regular_finite (by norm_num) hxy hy0 hδ hxE hyE hδx hV.val hV.const hρ hxV ha
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hxV V.zero_mem
  have hwV : x⁻¹ ∈ V := (hV.val.total x hxE).resolve_left hxV
  let w : V := ⟨x⁻¹, hwV⟩
  have hw : ρ w = 0 := (hρ w).2 (Or.inr (by rwa [inv_inv]))
  have h1 : ρ (1 - w ^ 5) ≠ 0 := by simp [hw]
  have h2 : ρ (1 + 4 * w ^ 5) ≠ 0 := by simp [hw]
  obtain ⟨h1a, h1b⟩ := not_or.1 ((hρ _).not.1 h1)
  obtain ⟨h2a, h2b⟩ := not_or.1 ((hρ _).not.1 h2)
  rw [not_not] at h1b h2b
  have h1c : (1 : Ω) - x⁻¹ ^ 5 ≠ 0 := h1a
  have h2c : (1 : Ω) + 4 * x⁻¹ ^ 5 ≠ 0 := h2a
  have h1d : x ^ 5 - 1 ≠ 0 := by rw [← hxy]; exact pow_ne_zero 2 hy0
  have h2d : x ^ 5 + 4 ≠ 0 := by
    intro h3
    refine h2c ?_
    field_simp
    linear_combination h3
  -- the local parameter at infinity
  have hπ : x ^ 2 / y ∈ V := by
    refine hV.val.mem_of_sq (E.div_mem (E.pow_mem hxE 2) hyE) ?_
    have h3 : (x ^ 2 / y) ^ 2 = x⁻¹ * (1 - x⁻¹ ^ 5)⁻¹ := by
      rw [div_pow, hxy]
      have h4 : (1 : Ω) - x⁻¹ ^ 5 = (x ^ 5 - 1) / x ^ 5 := by field_simp
      rw [h4]
      field_simp
    rw [h3]
    exact V.mul_mem hwV h1b
  have hδy : 2 * y * δ y = 5 * x ^ 4 := by
    have h4 := hδ.pow hyE 2
    rw [hxy, hδ.sub (E.pow_mem hxE 5) E.one_mem, hδ.pow hxE, hδ.one, hδx] at h4
    push_cast at h4
    linear_combination -h4
  have hδπ : δ (x ^ 2 / y) = -(x * (x ^ 5 + 4)) / (2 * y ^ 3) := by
    have h3 : δ y = 5 * x ^ 4 / (2 * y) := by
      rw [← hδy]
      field_simp
    rw [hδ.div (E.pow_mem hxE 2) hyE hy0, hδ.pow hxE, hδx, h3]
    push_cast
    field_simp
    linear_combination 4 * hxy
  refine ⟨-2 * (a * x⁻¹) * (1 - x⁻¹ ^ 5) * (1 + 4 * x⁻¹ ^ 5)⁻¹, ?_, _, hπ, ?_⟩
  · have h3 : a * x⁻¹ ∈ V := by
      rcases ha with rfl | rfl
      · rw [one_mul]
        exact hwV
      · rw [mul_inv_cancel₀ hx0]
        exact V.one_mem
    have h4 : (-2 : Ω) ∈ V := by exact_mod_cast intCast_mem V (-2)
    exact V.mul_mem (V.mul_mem (V.mul_mem h4 h3) (Subtype.prop (1 - w ^ 5))) h2b
  · rw [hδπ]
    have h3 : (1 : Ω) + 4 * x⁻¹ ^ 5 = (x ^ 5 + 4) / x ^ 5 := by field_simp
    have h4 : (1 : Ω) - x⁻¹ ^ 5 = (x ^ 5 - 1) / x ^ 5 := by field_simp
    rw [h3, h4, ← hxy]
    field_simp

/-- The curve `y² = u¹⁰ - 1` is of general type. -/
theorem isGeneralType_curve₁₀ [CharZero Ω] (F : Subfield Ω) (x y : Ω) (hxy : y ^ 2 = x ^ 10 - 1) :
    IsGeneralType F (F ⊔ Subfield.closure {x, y}) := by
  classical
  have hyalg : IsAlgebraic ↥(F ⊔ Subfield.closure {x}) y := by
    refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
    rw [hxy]
    have h1 : x ∈ F ⊔ Subfield.closure {x} := mem_sup_closure rfl
    exact isAlgebraic_algebraMap (⟨_, Subfield.sub_mem _ (Subfield.pow_mem _ h1 10)
      (Subfield.one_mem _)⟩ : ↥(F ⊔ Subfield.closure {x}))
  by_cases hx : IsAlgebraic F x
  · have h1 := IsGeneralType.of_isAlgebraic F {x, y} (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hx
      · rw [Finset.mem_singleton.1 hz]
        refine isAlgebraic_trans le_sup_left (fun w hw ↦ isAlgebraic_sup_closure ?_ hw) hyalg
        rintro _ rfl
        exact hx)
    simpa using h1
  have hy0 : y ≠ 0 := by
    rintro rfl
    refine hx (IsAlgebraic.of_pow (n := 10) (by norm_num) ?_)
    have h1 : x ^ 10 = 1 := by linear_combination -hxy
    rw [h1]
    exact isAlgebraic_one
  refine isGeneralType_of_forms hx hy0 hyalg fun δ hδ hδx V hV a ha ↦ ?_
  let E := F ⊔ Subfield.closure {x, y}
  have hxE : x ∈ E := mem_sup_closure (by simp)
  have hyE : y ∈ E := mem_sup_closure (by simp)
  obtain ⟨κ, _, ρ, hρ⟩ := hV.val.exists_residue
  by_cases hxV : x ∈ V
  · exact exists_regular_finite (by norm_num) hxy hy0 hδ hxE hyE hδx hV.val hV.const hρ hxV ha
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hxV V.zero_mem
  have hwV : x⁻¹ ∈ V := (hV.val.total x hxE).resolve_left hxV
  let w : V := ⟨x⁻¹, hwV⟩
  have hw : ρ w = 0 := (hρ w).2 (Or.inr (by rwa [inv_inv]))
  have hs2 : (y * x⁻¹ ^ 5) ^ 2 = 1 - x⁻¹ ^ 10 := by
    rw [mul_pow, hxy]
    field_simp
  have hsV : y * x⁻¹ ^ 5 ∈ V := by
    refine hV.val.mem_of_sq (E.mul_mem hyE (E.pow_mem (E.inv_mem hxE) 5)) ?_
    rw [hs2]
    exact V.sub_mem V.one_mem (V.pow_mem hwV 10)
  let s : V := ⟨_, hsV⟩
  have hs : ρ s ≠ 0 := by
    intro h1
    have h2 : s ^ 2 = 1 - w ^ 10 := Subtype.ext hs2
    have h3 := congrArg ρ h2
    rw [map_pow, h1, map_sub, map_pow, hw, map_one, zero_pow (by norm_num),
      zero_pow (by norm_num)] at h3
    simp at h3
  obtain ⟨-, hsi⟩ := not_or.1 ((hρ _).not.1 hs)
  rw [not_not] at hsi
  refine ⟨-(a * x⁻¹) * x⁻¹ ^ 2 * (y * x⁻¹ ^ 5)⁻¹, ?_, _, hwV, ?_⟩
  · have h3 : a * x⁻¹ ∈ V := by
      rcases ha with rfl | rfl
      · rw [one_mul]
        exact hwV
      · rw [mul_inv_cancel₀ hx0]
        exact V.one_mem
    exact V.mul_mem (V.mul_mem (V.neg_mem h3) (V.pow_mem hwV 2)) hsi
  · rw [hδ.inv hxE hx0, hδx]
    field_simp

end P0096
