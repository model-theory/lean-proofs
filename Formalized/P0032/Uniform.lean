module

public import Formalized.P0032.GoodCut
public import Formalized.Common.RecursiveFormulas

/-!
# P0032: uniform saturation over a good cut

This file contains Lemma 7.3 of the paper (`P0032.IsGoodCut.exists_uniform`). Let a
recursive sequence of conditions on an element `x` be given that also depends on a parameter `s`.
If for every `s` in the cut any finitely many of the conditions can be satisfied, then all of them
can be satisfied for some parameter `s` above the cut. Here the condition with the number `m` for
`s` has to imply the conditions with smaller numbers for smaller parameters. This is the place where
we use that the cut is strong.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0032.IsGoodCut

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {I : Set M} {e : M} {c : M → M → M}

/-! ### First facts on good cuts -/

theorem lt_of_mem_of_notMem (h : IsGoodCut I e c) {i d : M} (hi : i ∈ I) (hd : d ∉ I) : i < d := by
  refine lt_of_not_ge fun h' ↦ hd ?_
  rcases h'.lt_or_eq with h' | rfl
  exacts [h.lt_mem hi h', hi]

theorem isNonstandardElement (h : IsGoodCut I e c) {d : M} (hd : d ∉ I) :
    IsNonstandardElement d := fun n ↦ h.lt_of_mem_of_notMem (h.natCast_mem n) hd

theorem zero_mem (h : IsGoodCut I e c) : 0 ∈ I := by simpa using h.natCast_mem 0

theorem succ_mem (h : IsGoodCut I e c) {i : M} (hi : i ∈ I) : i + 1 ∈ I := by
  have h₁ : i < Exp.exp i := lt_exp i
  rcases (succ_le_iff_lt.mpr h₁).lt_or_eq with h₂ | h₂
  exacts [h.lt_mem (h.exp_mem hi) h₂, h₂ ▸ h.exp_mem hi]

/-- **Uniform saturation** (Lemma 7.3 of the paper). -/
theorem exists_uniform (hM : RecursivelySaturated ℒₒᵣ M) (h : IsGoodCut I e c) {r : ℕ}
    (b : Fin r → M) {P : ℕ → (Fin (r + 2) → M) → Prop} (hP : RecPred P)
    (hanti : ∀ m m' s s' x, m' ≤ m → s' ≤ s → P m (x :> s :> b) → P m' (x :> s' :> b))
    (hex : ∀ m, ∀ s ∈ I, ∃ x, P m (x :> s :> b)) :
    ∃ s ∉ I, ∃ x, ∀ m, P m (x :> s :> b) := by
  have he : IsNonstandardElement e := h.isNonstandardElement h.notMem
  -- one table for the truth values of `∃ x, P m (x, s, b)`
  obtain ⟨S, hS⟩ := exists_table_of_recPred hM
    (P := fun m (v : Fin (r + 1) → M) ↦ ∃ x, P m (x :> v)) (by show_definable [hP.comp]) b e
  -- the least level that is not possible
  obtain ⟨f, hf, hf'⟩ := exists_least (P := fun v : Fin 4 → M ↦ v 2 ≤ v 0 ∨ ¬⟪v 1, v 0⟫ ∈ v 3)
    (by show_definable)
  obtain ⟨J, -, -, hJ⟩ := hf.exists_code ![e, S] e
  have hlevel (m : ℕ) : (e ≤ entry J m ∨ ¬⟪(m : M), entry J m⟫ ∈ S) ∧
      ∀ s < entry J m, s < e ∧ ⟪(m : M), s⟫ ∈ S := by
    obtain ⟨h₁, h₂⟩ := hf' ![(m : M), e, S] ⟨e, .inl le_rfl⟩
    rw [entry, hJ m (he m)]
    refine ⟨h₁, fun s hs ↦ ?_⟩
    have h₃ := h₂ s hs
    push Not at h₃
    exact h₃
  have hJI (m : ℕ) : entry J m ∉ I := by
    intro h₁
    have h₂ : entry J m < e := h.lt_of_mem_of_notMem h₁ h.notMem
    rcases (hlevel m).1 with h₃ | h₃
    · exact absurd h₃ (not_le.mpr h₂)
    · exact h₃ ((hS m _ h₂).mpr (hex m _ h₁))
  obtain ⟨d, hd, hdJ⟩ := h.exists_bound J
  have hdx (m : ℕ) : ∃ x, P m (x :> d :> b) := by
    obtain ⟨h₁, h₂⟩ := (hlevel m).2 d ((hdJ m (h.natCast_mem m)).resolve_left (hJI m))
    exact (hS m d h₁).mp h₂
  -- one element for all conditions
  obtain ⟨x, hx⟩ := exists_forall_of_recPred hM hP (d :> b) fun m ↦
    (hdx m).imp fun x hx m' hm' ↦ hanti m m' d d x hm' le_rfl hx
  exact ⟨d, hd, x, hx⟩

end P0032.IsGoodCut
