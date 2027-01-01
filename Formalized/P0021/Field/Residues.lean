module

public import Formalized.P0021.Basic
public import Formalized.P0021.Field.Transfer

/-!
# Representatives of residues in an elementary extension

Let `j : K → K₁` be an elementary embedding of valued fields. Elements of the residue fields are
represented by elements of the valuation rings (`P0021.ResidueRep`). We show that `j` gives a
homomorphism of the residue fields, and that the representatives are compatible with it in the sense
of `P0021.IsCompatible` (`P0021.exists_isCompatible_residue`). The relations between representatives
that correspond to the equality, the addition and the multiplication of residues are definable. So
the residue field can be used as the ring in `P0021.exists_interpRing_transfer`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u w

namespace P0021

variable {K : Type u} [Field K] [ValuedField K]

theorem v_lt_one_iff {x : K} : v x < 1 ↔ x = 0 ∨ x⁻¹ ∉ O K := by
  by_cases hx : x = 0
  · simp [hx]
  · have h : x⁻¹ ∉ O K ↔ 1 < v x⁻¹ := by
      rw [← (O K).valuation_le_one_iff, not_le]
    rw [h, map_inv₀, one_lt_inv₀ ((v (K := K)).pos_iff.2 hx)]
    simp [hx]

variable {K₁ : Type w} [Field K₁] [ValuedField K₁] {j : K ↪ₑ[valLang] K₁}
  (hadd : ∀ x y, j (x + y) = j x + j y) (hmul : ∀ x y, j (x * y) = j x * j y)
  (hO : ∀ x, j x ∈ O K₁ ↔ x ∈ O K)

/-- The tuple `a` of length one represents the residue `t` if it is an element of the valuation ring
and `t` is its residue. -/
def ResidueRep (K : Type u) [Field K] [ValuedField K] (t : k K) (a : Fin 1 → K) : Prop :=
  v (a 0) ≤ 1 ∧ rs (a 0) = t

theorem residueRep_iff {t : k K} {a : Fin 1 → K} :
    ResidueRep K t a ↔ ∃ h : a 0 ∈ O K, t = IsLocalRing.residue (O K) ⟨a 0, h⟩ := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨((O K).valuation_le_one_iff _).1 h, rs_of_le h⟩
  · rintro ⟨h, rfl⟩
    have h' : v (a 0) ≤ 1 := ((O K).valuation_le_one_iff _).2 h
    exact ⟨h', rs_of_le h'⟩

include hO in
theorem v_le_one_iff_of_elementary {x : K} : v (j x) ≤ 1 ↔ v x ≤ 1 := by
  rw [(O K₁).valuation_le_one_iff, (O K).valuation_le_one_iff, hO]

include hadd hmul hO in
theorem rs_eq_iff_of_elementary {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1) :
    rs (j x) = rs (j y) ↔ rs x = rs y := by
  let φ : K →+* K₁ := ringHomOfElementary j hadd hmul
  have h (z : K) : v (j z) < 1 ↔ v z < 1 := by
    have h₁ : (j z)⁻¹ = j z⁻¹ := (map_inv₀ φ z).symm
    have h₂ : j z = 0 ↔ z = 0 := map_eq_zero φ
    rw [v_lt_one_iff, v_lt_one_iff, h₁, hO, h₂]
  have h₃ : j x - j y = j (x - y) := (map_sub φ x y).symm
  rw [rs_eq_rs ((v_le_one_iff_of_elementary hO).2 hx) ((v_le_one_iff_of_elementary hO).2 hy),
    rs_eq_rs hx hy, h₃, h]

include hadd hmul hO in
/-- An elementary extension of a valued field gives an extension of the residue field, and the
representatives of residues are compatible with it. -/
theorem exists_isCompatible_residue : ∃ f : k K →+* k K₁,
    IsCompatible j f (ResidueRep K) (ResidueRep K₁) := by
  let φ : K →+* K₁ := ringHomOfElementary j hadd hmul
  choose ρ hρ hρ' using exists_rs_eq (K := K)
  have hj {x : K} (hx : v x ≤ 1) : v (j x) ≤ 1 := (v_le_one_iff_of_elementary hO).2 hx
  have hf {x : K} (hx : v x ≤ 1) : rs (j (ρ (rs x))) = rs (j x) :=
    (rs_eq_iff_of_elementary hadd hmul hO (hρ _) hx).2 (hρ' _)
  let f : k K →+* k K₁ :=
    { toFun := fun α => rs (j (ρ α))
      map_zero' := by
        have h := hf (x := 0) (by simp)
        rw [rs_zero] at h
        exact h.trans ((congrArg rs (map_zero φ)).trans rs_zero)
      map_one' := by
        have h := hf (x := 1) (by simp)
        rw [rs_one] at h
        exact h.trans ((congrArg rs (map_one φ)).trans rs_one)
      map_add' := fun α β => by
        have h := hf ((v (K := K)).map_add_le (hρ α) (hρ β))
        rw [rs_add (hρ α) (hρ β), hρ', hρ', hadd, rs_add (hj (hρ α)) (hj (hρ β))] at h
        exact h
      map_mul' := fun α β => by
        have h := hf (x := ρ α * ρ β) (by rw [map_mul]; exact mul_le_one (hρ α) (hρ β))
        rw [rs_mul (hρ α) (hρ β), hρ', hρ', hmul, rs_mul (hj (hρ α)) (hj (hρ β))] at h
        exact h }
  exact ⟨f,
    { unique := fun _ _ _ h h' => h.2.symm.trans h'.2
      exists_rep₀ := fun t => ⟨fun _ => ρ t, hρ t, hρ' t⟩
      exists_rep₁ := fun t => (exists_rs_eq t).elim fun x hx => ⟨fun _ => x, hx⟩
      map := fun t a h => ⟨hj h.1, (hf h.1).symm.trans (congrArg (fun t => rs (j (ρ t))) h.2)⟩
      exists_of_comp := fun _ a h => ⟨rs (a 0), (v_le_one_iff_of_elementary hO).1 h.1, rfl⟩ }⟩

/-! ### Definability -/

section Definability

theorem def_residueRep : Def[K] fun q : k K × (Fin 1 → K) => ResidueRep K q.1 q.2 := by
  have h : Def[K] fun q : k K × (Fin 1 → K) => v (q.2 0) ≤ v (1 : K) ∧ rs (q.2 0) = q.1 :=
    .and (by fun_prop) (.eq_sort (by fun_prop) .fst)
  rw [map_one] at h
  exact h

variable (A : Set K)

theorem definableOver_residueRep_eq :
    valLang.DefinableOver A fun q : (Fin 1 → K) × (Fin 1 → K) =>
      ∃ t, ResidueRep K t q.1 ∧ ResidueRep K t q.2 := by
  have h : valLang.DefinableOver A fun q : (Fin 1 → K) × (Fin 1 → K) =>
      (v (q.1 0) ≤ v (1 : K) ∧ v (q.2 0) ≤ v (1 : K)) ∧ v (q.1 0 - q.2 0) < v (1 : K) := by
    fun_prop
  refine (congrArg _ (funext fun q => propext ?_)).mp h
  rw [map_one]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨_, ⟨h₁, (rs_eq_rs h₁ h₂).2 h₃⟩, h₂, rfl⟩
  · rintro ⟨t, ⟨h₁, h₃⟩, h₂, h₄⟩
    exact ⟨⟨h₁, h₂⟩, (rs_eq_rs h₁ h₂).1 (h₃.trans h₄.symm)⟩

theorem definableOver_residueRep_op {F : k K → k K → k K} {G : K → K → K}
    (hG : ∀ x y, v x ≤ 1 → v y ≤ 1 → v (G x y) ≤ 1 ∧ rs (G x y) = F (rs x) (rs y))
    (hG' : valLang.DefinableOver A fun q : ((Fin 1 → K) × (Fin 1 → K)) × (Fin 1 → K) =>
      G (q.1.1 0) (q.1.2 0)) :
    valLang.DefinableOver A fun q : ((Fin 1 → K) × (Fin 1 → K)) × (Fin 1 → K) =>
      ∃ t t', (ResidueRep K t q.1.1 ∧ ResidueRep K t' q.1.2) ∧ ResidueRep K (F t t') q.2 := by
  have h : valLang.DefinableOver A fun q : ((Fin 1 → K) × (Fin 1 → K)) × (Fin 1 → K) =>
      (v (q.1.1 0) ≤ v (1 : K) ∧ v (q.1.2 0) ≤ v (1 : K)) ∧ v (q.2 0) ≤ v (1 : K) ∧
        v (q.2 0 - G (q.1.1 0) (q.1.2 0)) < v (1 : K) :=
    .and (by fun_prop) (.and (by fun_prop) (definableOver_v_lt (.sub (by fun_prop) hG') .one))
  refine (congrArg _ (funext fun q => propext ?_)).mp h
  rw [map_one]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    obtain ⟨h₅, h₆⟩ := hG _ _ h₁ h₂
    exact ⟨_, _, ⟨⟨h₁, rfl⟩, h₂, rfl⟩, h₃, ((rs_eq_rs h₃ h₅).2 h₄).trans h₆⟩
  · rintro ⟨t, t', ⟨⟨h₁, rfl⟩, h₂, rfl⟩, h₃, h₄⟩
    obtain ⟨h₅, h₆⟩ := hG _ _ h₁ h₂
    exact ⟨⟨h₁, h₂⟩, h₃, (rs_eq_rs h₃ h₅).1 (h₄.trans h₆.symm)⟩

theorem definableOver_residueRep_add :
    valLang.DefinableOver A fun q : ((Fin 1 → K) × (Fin 1 → K)) × (Fin 1 → K) =>
      ∃ t t', (ResidueRep K t q.1.1 ∧ ResidueRep K t' q.1.2) ∧ ResidueRep K (t + t') q.2 :=
  definableOver_residueRep_op A (G := (· + ·))
    (fun _ _ hx hy => ⟨(v (K := K)).map_add_le hx hy, rs_add hx hy⟩) (by fun_prop)

theorem definableOver_residueRep_mul :
    valLang.DefinableOver A fun q : ((Fin 1 → K) × (Fin 1 → K)) × (Fin 1 → K) =>
      ∃ t t', (ResidueRep K t q.1.1 ∧ ResidueRep K t' q.1.2) ∧ ResidueRep K (t * t') q.2 :=
  definableOver_residueRep_op A (G := (· * ·))
    (fun _ _ hx hy => ⟨by rw [map_mul]; exact mul_le_one hx hy, rs_mul hx hy⟩) (by fun_prop)

end Definability

end P0021
