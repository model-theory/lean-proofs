/-
Copyright (c) 2026 Artem Chernikov. All rights reserved.
Released under Apache 2.0 license as described in the files LICENSE and NOTICE of this directory
(Formalized/Vendor/NTP2Resilience).
Authors: Artem Chernikov

Copied from NTP2Resilience (https://github.com/archernikov/ntp2-resilience), commit 7b32e4c2,
file NTP2Resilience/Equivalence.lean.
Changed: the names of the imports; only the implication from NTP₂ to resilience was kept, and the
description of the file was shortened accordingly.
-/
module
public import Formalized.Vendor.NTP2Resilience.Grids

/-!
# NTP₂ implies resilience

A failure of resilience yields either arbitrarily large finite arrays for
the original formula or a family indexed by two orders. In the latter case
an obstruction to replacement would give TP₂. Iterating replacement gives
TP₂ for a single formula.
-/

open FirstOrder FirstOrder.Language Resilience
namespace NTP2Resilience.ResProof
@[expose] public section

variable {L : FirstOrder.Language.{0,0}} {T : L.Theory} {M V α β : Type}
    [L.Structure M] [L.Structure V] {k : ℕ}

/-- A failed finite consistency test is contained in an initial segment.
The existence of a common witness is a formula, so every increasing list
of that length fails the same test. -/
theorem uniformFailure {J : Type} [Finite α] (φ : L.Formula (α ⊕ β))
    {p : J → β → M} {f : ℕ → β → M} (hf : IndiscernibleOver L p f)
    {n : ℕ} (u : Fin n → ℕ) (bad : ¬∃ x, ∀ i, Holds φ x (f (u i))) :
    ∃ k, 2 ≤ k ∧ Inconsistent (Holds φ) k f := by
  obtain ⟨m,hm⟩ := finiteBound u
  let k := m + 2
  refine ⟨k,by omega,?_⟩
  intro s hs good
  obtain ⟨θ,hθ⟩ := defCommon (M := M) φ (fun i : Fin k => fun j => (i,j))
  have h := hf k Fin.val s (fun _ _ => hs.lt_iff_lt.symm) k Sum.inr θ
  have first := (hθ (Function.uncurry (f ∘ (Fin.val : Fin k → ℕ)))).mp
    (h.mpr ((hθ (Function.uncurry (f ∘ s))).mpr good))
  obtain ⟨x,hx⟩ := first
  exact bad ⟨x,fun i => hx ⟨u i,by have := hm i; omega⟩⟩

/-- Theorem 7.2, using Lemmas 7.3–7.5 and the formula in (13). -/
theorem of_ntp₂ (h : ¬TP₂ T) : Resilient T := by
  intro M α β _ _ φ e f eq he hf good n u
  by_contra failed
  obtain ⟨k,hk,bad⟩ := uniformFailure φ hf u failed
  obtain ⟨V,C,j,hj⟩ := Tower.build M
  obtain ⟨W⟩ := witness C j hj φ e f eq he hf good bad
  have hn : ¬∀ n, Extraction.Matrix (incidence V φ) k (n+1) :=
    fun hh => h (matrixTP φ hk hh)
  obtain ⟨n,no⟩ := not_forall.mp hn
  obtain ⟨A,sw,start,stop⟩ := Extraction.twoOrders Extraction.tupleRamsey
    (reservoir C φ) W (Nat.zero_lt_succ n) no
  obtain ⟨m,l,g⟩ := selectorGrid sw start (n+1) stop
    (fun m => tame (β := β) (D := Fin m) h C)
  exact noSelector (D := Fin m) (W := Fin l) h φ g

end
end NTP2Resilience.ResProof
