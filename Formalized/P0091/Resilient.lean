module

public import Formalized.Common.ResilienceTransfer

/-!
# NTP₂ theories are resilient

This is Theorem A.1 of the paper, a theorem of A. Chernikov (*NTP₂ and resilience*, Lean
formalization, 2026, https://github.com/archernikov/ntp2-resilience). The theorem that simple
theories are exactly the NTP₂ theories without the property SOPₙ uses it. The proof is a copy of the
formal proof of Chernikov, in `Formalized/Vendor/NTP2Resilience`; the appendix of the paper is an
exposition of it. Here we only state the theorem in the words of the paper.

* `P0091.exists_forall_realize_of_indiscernible`: the theorem.
-/

@[expose] public section

universe u v w

namespace P0091

open FirstOrder FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory}

/-- **NTP₂ theories are resilient** (A. Chernikov). Let `T` be a complete NTP₂ theory, and let
`φ(x; y)` be a formula without parameters. Let `(eᵢ)`, for `i ∈ ℤ`, be an indiscernible sequence in
a model of `T`, and let `(fⱼ)`, for `j ∈ ℕ`, be a sequence with `f₀ = e₀` that is indiscernible over
the set of all entries of the tuples `eᵢ` with `i ≠ 0`. If the set of formulas `φ(x; eᵢ)`, for
`i ∈ ℤ`, is consistent, then so is the set of formulas `φ(x; fⱼ)`, for `j ∈ ℕ`. (A set of formulas
with parameters is consistent if any finitely many of them have a common solution.) -/
theorem exists_forall_realize_of_indiscernible (_ : T.IsComplete) (hT : T.IsNTP2) {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {e : ℤ → Fin n → M} {f : ℕ → Fin n → M} (he : L.IsIndiscernibleSeq ∅ e) (h₀ : f 0 = e 0)
    (hf : L.IsIndiscernibleSeq {z | ∃ i, i ≠ 0 ∧ ∃ y, e i y = z} f)
    (h : ∀ s : Finset ℤ, ∃ a : Fin m → M, ∀ i ∈ s, φ.Realize (Sum.elim a (e i))) (s : Finset ℕ) :
    ∃ a : Fin m → M, ∀ j ∈ s, φ.Realize (Sum.elim a (f j)) :=
  hT.exists_forall_realize_of_entries h₀ he hf h s

end P0091
