module

public import Formalized.Common.StableCompleteTheory
public import Formalized.P0093.Stable

/-!
# P0093: the theory of the field is stable

If a formula had half-graphs of every length in the field of `M`, then it would have an infinite one
in an ultrapower. This contradicts `P0093.not_order`.

## Main statement

* `P0093.isStable`: the complete theory of the field of `M` in the language of rings is stable.
-/

@[expose] public section

namespace P0093

open P0096 MvPolynomial Filter FirstOrder Language

variable {G : GeneralTypeFacts} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  {k₀ : Subfield Ω} [IsAlgClosed k₀] {M : HField 0 Ω}

/-- For every formula the lengths of the half-graphs are bounded. -/
theorem exists_not_hasOrderPropertyAt [FirstOrder.Ring.CompatibleRing M.K] (h : IsModel G k₀ M)
    (hE : M.E = ∅) {p q : ℕ} (φ : Language.ring.Formula (Fin p ⊕ Fin q)) :
    ∃ N, ¬ φ.HasOrderPropertyAt M.K N := by
  classical
  by_contra hcon
  push Not at hcon
  choose a b hab using hcon
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let a' : ℕ → Fin p → ℕ → Ω := fun i t N ↦ if h : i < N then a N ⟨i, h⟩ t else 0
  let b' : ℕ → Fin q → ℕ → Ω := fun j t N ↦ if h : j < N then b N ⟨j, h⟩ t else 0
  have ha : ∀ i t N, a' i t N ∈ M.K := by
    intro i t N
    simp only [a']
    split_ifs
    · exact Subtype.prop _
    · exact M.K.zero_mem
  have hb : ∀ j t N, b' j t N ∈ M.K := by
    intro j t N
    simp only [b']
    split_ifs
    · exact Subtype.prop _
    · exact M.K.zero_mem
  refine not_order (h.up U) (up_E_eq_empty hE U) φ (fun i t ↦ germ U (a' i t))
    (fun j t ↦ germ U (b' j t)) (fun i t ↦ germ_mem_prodField.2 (Eventually.of_forall (ha i t)))
    (fun j t ↦ germ_mem_prodField.2 (Eventually.of_forall (hb j t))) fun i j ↦ ?_
  have h1 := sat_germ (U := U) M.K φ (Sum.elim (a' i) (b' j)) Fin.elim0
  have h2 : (fun l ↦ germ U ((Fin.elim0 : Fin 0 → ℕ → Ω) l)) = Fin.elim0 :=
    funext fun l ↦ l.elim0
  have h3 : (fun l ↦ germ U ((Sum.elim (a' i) (b' j)) l)) =
      Sum.elim (fun t ↦ germ U (a' i t)) fun t ↦ germ U (b' j t) := by
    funext l
    rcases l with l | l <;> rfl
  rw [h2, h3] at h1
  refine h1.trans ?_
  have h4 : ∀ᶠ N : ℕ in (U : Filter ℕ), max i j < N := by
    refine (Filter.hyperfilter_le_cofinite (α := ℕ)) ?_
    rw [Nat.cofinite_eq_atTop]
    exact eventually_gt_atTop _
  have h5 : ∀ᶠ N : ℕ in (U : Filter ℕ), (Sat M.K φ (fun l ↦ Sum.elim (a' i) (b' j) l N)
      (fun l ↦ (Fin.elim0 : Fin 0 → ℕ → Ω) l N) ↔ i < j) := by
    refine h4.mono fun N hN ↦ ?_
    have hi : i < N := (le_max_left i j).trans_lt hN
    have hj : j < N := (le_max_right i j).trans_lt hN
    refine Iff.trans ?_ (hab N ⟨i, hi⟩ ⟨j, hj⟩)
    refine Iff.trans ?_ (realize_iff_sat M.K φ _ _).symm
    have h6 : (fun l ↦ Sum.elim (a' i) (b' j) l N) =
        fun l ↦ ((Sum.elim (a N ⟨i, hi⟩) (b N ⟨j, hj⟩) l : M.K) : Ω) := by
      funext l
      rcases l with l | l
      · exact dite_eq_left hi
      · exact dite_eq_left hj
    rw [h6]
    exact iff_of_eq (congrArg _ (funext fun l ↦ l.elim0))
  constructor
  · intro h6
    obtain ⟨N, h7, h8⟩ := (h6.and h5).exists
    exact h8.1 h7
  · exact fun h6 ↦ h5.mono fun N hN ↦ hN.2 h6

/-- The complete theory of the field of `M` in the language of rings is stable. -/
theorem isStable [FirstOrder.Ring.CompatibleRing M.K] (h : IsModel G k₀ M) (hE : M.E = ∅) :
    (Language.ring.completeTheory M.K).IsStable :=
  Theory.isStable_completeTheory_iff.2 fun _ _ φ ↦ exists_not_hasOrderPropertyAt h hE φ

end P0093
