module

public import Formalized.P0096.Dependent
public import Formalized.P0096.Sentence

/-!
# P0096: the theory of the field is `n`-dependent

If a formula has the `n`-independence property in the theory of the field of `M`, then there are
arrays of every finite side in this field, and so there is an infinite array in an ultrapower. This
contradicts `P0096.IsModel.not_ip`.

## Main statement

* `P0096.IsModel.isNDependent`: Theorem 7.4 of the paper.
-/

@[expose] public section

namespace P0096

open MvPolynomial Filter FirstOrder Language

variable {G : GeneralTypeFacts} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {n : ℕ}
  {k₀ : Subfield Ω} [IsAlgClosed k₀] {M : HField n Ω}

/-- If there are arrays of every finite side, then there is an infinite array in an ultrapower. -/
theorem IsModel.exists_not_hasIPAt [FirstOrder.Ring.CompatibleRing M.K] (h : IsModel G k₀ M)
    (hn : 2 ≤ n) {p q : ℕ} (φ : Language.ring.Formula (Fin p ⊕ (Fin n × Fin q))) :
    ∃ N, ¬ φ.HasIPAt M.K N := by
  classical
  by_contra hcon
  push Not at hcon
  choose a ha using hcon
  choose c hc using ha
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let b : Fin n → ℕ → Fin q → ℕ → Ω := fun l m t N ↦ if h : m < N then a N l ⟨m, h⟩ t else 0
  have hbK : ∀ l m t N, b l m t N ∈ M.K := by
    intro l m t N
    simp only [b]
    split_ifs
    · exact Subtype.prop _
    · exact M.K.zero_mem
  refine (h.up U).not_ip hn φ (fun l m t ↦ germ U (b l m t))
    (fun l m t ↦ germ_mem_prodField.2 (Eventually.of_forall (hbK l m t))) fun N₀ R ↦ ?_
  let R' : ∀ N, Set (Fin n → Fin N) := fun N ↦ {i | (fun l ↦ (i l : ℕ)) ∈ R}
  refine ⟨fun t ↦ germ U fun N ↦ (c N (R' N) t : Ω), fun t ↦
    germ_mem_prodField.2 (Eventually.of_forall fun N ↦ Subtype.prop _), fun m hm ↦ ?_⟩
  have h1 := sat_germ (U := U) M.K φ
    (Sum.elim (fun t N ↦ (c N (R' N) t : Ω)) fun x ↦ b x.1 (m x.1) x.2) Fin.elim0
  have h2 : (fun j ↦ germ U ((Fin.elim0 : Fin 0 → ℕ → Ω) j)) = Fin.elim0 :=
    funext fun j ↦ j.elim0
  have h3 : (fun j ↦ germ U ((Sum.elim (fun t N ↦ (c N (R' N) t : Ω)) fun x : Fin n × Fin q ↦
      b x.1 (m x.1) x.2) j)) = Sum.elim (fun t ↦ germ U fun N ↦ (c N (R' N) t : Ω))
        fun x ↦ germ U (b x.1 (m x.1) x.2) := by
    funext j
    rcases j with j | j <;> rfl
  rw [h2, h3] at h1
  refine h1.trans ?_
  have h4 : ∀ᶠ N : ℕ in (U : Filter ℕ), N₀ ≤ N := by
    refine (Filter.hyperfilter_le_cofinite (α := ℕ)) ?_
    rw [Nat.cofinite_eq_atTop]
    exact eventually_ge_atTop N₀
  have h5 : ∀ᶠ N : ℕ in (U : Filter ℕ), (Sat M.K φ (fun j ↦ Sum.elim
      (fun t N ↦ (c N (R' N) t : Ω)) (fun x : Fin n × Fin q ↦ b x.1 (m x.1) x.2) j N)
        (fun j ↦ (Fin.elim0 : Fin 0 → ℕ → Ω) j N) ↔ m ∈ R) := by
    refine h4.mono fun N hN ↦ ?_
    have hmN : ∀ l, m l < N := fun l ↦ (hm l).trans_le hN
    refine Iff.trans ?_ (hc N (R' N) fun l ↦ ⟨m l, hmN l⟩)
    refine Iff.trans ?_ (realize_iff_sat M.K φ _ _).symm
    have h6 : (fun j ↦ Sum.elim (fun t N ↦ (c N (R' N) t : Ω))
        (fun x : Fin n × Fin q ↦ b x.1 (m x.1) x.2) j N) = fun j ↦ ((Sum.elim (c N (R' N))
          (fun x : Fin n × Fin q ↦ a N x.1 ⟨m x.1, hmN x.1⟩ x.2) j : M.K) : Ω) := by
      funext j
      rcases j with j | j
      · rfl
      · exact dite_eq_left (hmN j.1)
    rw [h6]
    refine iff_of_eq (congrArg _ (funext fun j ↦ j.elim0))
  constructor
  · intro h6
    obtain ⟨N, h7, h8⟩ := (h6.and h5).exists
    exact h8.1 h7
  · exact fun h6 ↦ h5.mono fun N hN ↦ hN.2 h6

/-- Theorem 7.4 of the paper: the theory of the field of `M` in the language of rings is
`n`-dependent. -/
theorem IsModel.isNDependent [FirstOrder.Ring.CompatibleRing M.K] (h : IsModel G k₀ M)
    (hn : 2 ≤ n) : (Language.ring.completeTheory M.K).IsNDependent n :=
  Theory.isNDependent_completeTheory fun _ _ φ ↦ h.exists_not_hasIPAt hn φ

end P0096
