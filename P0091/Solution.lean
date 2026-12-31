module

public import Formalized.P0091
public import Formalized.P0091.Bailetti
public import Formalized.P0091.Hierarchy

/-!
# Simplicity and order properties in NTP₂ theories

The theorems of `P0091.Challenge` with their proofs. The definitions come from
`Formalized.Common.Forking`, `Formalized.Common.StrictOrder`, `Formalized.P0091.StrictOrder` and
`Formalized.P0091.Bailetti`, and the proofs from `Formalized.P0091`, `Formalized.P0091.Hierarchy`
and `Formalized.P0091.Bailetti`.
The comparison of the two files checks that the definitions there and those in `P0091.Challenge` are
the same.
-/

@[expose] public section

universe u v

open Cardinal FirstOrder FirstOrder.Language

namespace P0091

theorem exists_nsop_ntp2_not_simple :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧
      T.IsNSOP ∧ T.IsNTP2 ∧ ¬ T.IsSimple ∧
      (∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ φ ⇔[T] ψ) ∧
      ∀ n, 3 ≤ n → T.HasStrongOrderProperty n := by
  obtain ⟨L, T, hL, hT, hQE, hSOP, hTP, hS, hSOPn⟩ := main
  exact ⟨L, T, hL, hT, hSOP, hTP, hS, fun _ φ =>
    (T.isQFEquivalent_iff φ).1 ((Theory.hasQuantifierElimination_iff T).1 hQE φ), hSOPn⟩

theorem ntp2_simple_iff_nsopn {L : Language.{u, v}} {T : L.Theory} (_ : T.IsComplete)
    (h : T.IsNTP2) {n : ℕ} (hn : 3 ≤ n) : T.IsSimple ↔ ¬ T.HasStrongOrderProperty n :=
  h.isSimple_iff hn

theorem ntp2_sopm_iff_sopn {L : Language.{u, v}} {T : L.Theory} (_ : T.IsComplete)
    (h : T.IsNTP2) {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    T.HasStrongOrderProperty m ↔ T.HasStrongOrderProperty n := by
  rw [← not_iff_not, ← h.isSimple_iff hm, h.isSimple_iff hn]

theorem exists_nsop_ntp2_not_simple_binary :
    ∃ T : Language.graph.Theory, T.IsComplete ∧ T.IsNSOP ∧ T.IsNTP2 ∧ ¬ T.IsSimple :=
  exists_binary

theorem exists_nsop_npm2_not_nsop3 :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNSOP ∧ T.IsNPM2 ∧
      T.HasStrongOrderProperty 3 :=
  exists_nsop_npm2_sop3

end P0091
