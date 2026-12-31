module

public import Formalized.P0091.StrictOrder
import Formalized.Common.NTP2Models
import Formalized.P0091.Alternation
import Formalized.P0091.Climb
import Formalized.P0091.SimpleNSOPn

/-!
# In NTP₂ theories, simple is the same as NSOPₙ for every `n ≥ 3`

This is the second main theorem of the paper on P0091, *Simplicity and the strict order property in
NTP₂ theories*. Let `T` be a complete NTP₂ theory, and let `n ≥ 3`. Then `T` is simple if and only
if it is NSOPₙ, that is, if it does not have the property SOPₙ. So in NTP₂ theories all properties
SOPₙ with `n ≥ 3` are equivalent. The first main theorem, in `Formalized.P0091`, shows that the
strict order property is stronger: there is a complete NTP₂ theory that is NSOP, but not simple.

The definitions are the usual ones. Simple theories and NTP₂ theories are defined in
`Formalized.Common.Forking`, and the properties SOPₙ in `Formalized.P0091.StrictOrder`.

* `P0091.isSimple_iff_not_hasStrongOrderProperty`: **the theorem**, for complete theories as in the
  paper.
* `P0091.hasStrongOrderProperty_iff`: in complete NTP₂ theories, all properties SOPₙ with `n ≥ 3`
  are equivalent.
* `FirstOrder.Language.Theory.IsNTP2.isSimple_iff`: the same theorem for theories that need not be
  complete.
* `FirstOrder.Language.Theory.IsNTP2.hasStrongOrderProperty_of_not_isSimple`: the main direction.

## The proof

The proof of the main direction differs from the one in the paper, and it is shorter. It uses only
one theorem on forking in NTP₂ theories, namely the theorem of I. Kaplan and P. Simon that a formula
which divides over the members with even numbers of an indiscernible sequence is satisfied by only
finitely many of the other members (*Some NIP-like phenomena in NTP₂*, arXiv:1707.05087v2, Theorem
4.4; here it is used in the finite form of `Formalized.Common.SetsPattern`). For this theorem one
needs that NTP₂ theories are resilient. This was proved by A. Chernikov in Lean, and the proof is
copied in `Formalized/Vendor/NTP2Resilience`.

* `Formalized.P0091.Climb`: if a formula `φ(x; y)` has the tree property, then there are an
  indiscernible sequence `(e q)`, for `q ∈ ℚ`, and a tuple `b` such that `φ(x; b)` divides over the
  part with `q < 0`, but is true for all `e q` with `q > 0`. We climb a tree and choose parameters
  and solutions together, as in the paper.
* `Formalized.P0091.Thick`: that `φ(x; b)` `k`-divides over a set is written as a condition on the
  formulas that are true for `b` and the set.
* `Formalized.P0091.Copies`: blocks, that is, infinite parts of the sequence, and lists of blocks
  that look like consecutive parts of the sequence.
* `Formalized.P0091.ClosedWalks`: if the theory does not have SOPₙ, then every type in two variables
  with an infinite forward chain has a closed walk of length `n`.
* `Formalized.P0091.States`, `Formalized.P0091.Alternation`: a graph on blocks, as in the paper. If
  the theory does not have SOPₙ, then for every choice of the outer blocks there is a walk with
  `n - 1` arrows from a block that satisfies `φ(x; b)` back to a block that can be added to the
  negative outer blocks, that is, `φ(x; b)` divides over all of them together. We choose the outer
  blocks one after the other such that there are no such walks with `0, 1, …, n - 1` arrows.
  Otherwise we could continue the outer blocks again and again, and this would contradict the
  theorem of Kaplan and Simon.
* `Formalized.P0091.SimpleNSOPn`: simple theories do not have the property SOPₙ for `n ≥ 3`. This is
  due to S. Shelah.

In the paper, blocks are infinite parts of a sequence in a language with Skolem functions, and one
has to know when two types of blocks can alternate arbitrarily often. For this the paper uses two
more theorems on forking over models in NTP₂ theories. Here this is not necessary, because we do not
consider the types of single blocks, but only the union of all negative blocks. The closed walk
returns to a part of the block with which it began, and so its last arrow gives the information on
the union.
-/

@[expose] public section

universe u v w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {n : ℕ}

/-- The tree property passes to elementary extensions. -/
theorem Formula.HasTreePropertyIn.of_elementaryEmbedding {m r : ℕ}
    {φ : L.Formula (Fin m ⊕ Fin r)} {M N : Type w} [L.Structure M] [L.Structure N]
    (h : φ.HasTreePropertyIn M) (f : M ↪ₑ[L] N) : φ.HasTreePropertyIn N := by
  classical
  obtain ⟨k, b, hrow, hpath⟩ := h
  refine ⟨k, fun s => f ∘ b s, fun s I hI ⟨x, hx⟩ => ?_, fun s => ?_⟩
  · obtain ⟨y, hy⟩ := (f.exists_forall_realize_iff φ (ι := I) fun i => b (s ++ [(i : ℕ)])).1
      ⟨x, fun i => hx i i.2⟩
    exact hrow s I hI ⟨y, fun i hi => hy ⟨i, hi⟩⟩
  · obtain ⟨y, hy⟩ := hpath s
    obtain ⟨x, hx⟩ := (f.exists_forall_realize_iff φ (ι := s.inits.toFinset.erase [])
      fun t => b t).2 ⟨y, fun t => by
        have := Finset.mem_erase.1 t.2
        exact hy t ((List.mem_inits _ _).1 (List.mem_toFinset.1 this.2)) this.1⟩
    exact ⟨x, fun t ht ht' => hx ⟨t, Finset.mem_erase.2
      ⟨ht', List.mem_toFinset.2 ((List.mem_inits _ _).2 ht)⟩⟩⟩

namespace Theory.IsNTP2

/-- **The main direction.** An NTP₂ theory that is not simple has the property SOPₙ for all `n ≥ 1`,
in the sense of `Theory.HasStrongOrderProperty`. -/
theorem hasStrongOrderProperty_of_not_isSimple (hT : T.IsNTP2) (h : ¬ T.IsSimple) (hn : 1 ≤ n) :
    T.HasStrongOrderProperty n := by
  simp only [IsSimple, not_forall, not_not] at h
  obtain ⟨m, r, φ, M, _, _, _, hφ⟩ := h
  obtain ⟨𝕄, _, _, f, κ, _, _⟩ := exists_elementaryEmbedding_bigMonster_max (L := L) M
  have : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  obtain ⟨k, e, b, he, h₀, h₁⟩ := (hφ.of_elementaryEmbedding f).exists_cut (κ := κ)
  exact P0091.hasStrongOrderProperty_of_avoids (κ := κ) hT he h₀ h₁ hn

/-- **NTP₂ theories.** Let `n ≥ 3`. An NTP₂ theory is simple if and only if it does not have the
property SOPₙ. The theory need not be complete. -/
theorem isSimple_iff (hT : T.IsNTP2) (hn : 3 ≤ n) :
    T.IsSimple ↔ ¬ T.HasStrongOrderProperty n :=
  ⟨fun h h' => h'.not_isSimple hn h, fun h => by
    by_contra h'
    exact h (hT.hasStrongOrderProperty_of_not_isSimple h' (by omega))⟩

end Theory.IsNTP2

end FirstOrder.Language

namespace P0091

open FirstOrder FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory}

/-- **Theorem.** Let `T` be a complete NTP₂ theory, and let `n ≥ 3`. Then `T` is simple if and only
if it is NSOPₙ, that is, if it does not have the property SOPₙ. -/
theorem isSimple_iff_not_hasStrongOrderProperty (_ : T.IsComplete) (h : T.IsNTP2) {n : ℕ}
    (hn : 3 ≤ n) : T.IsSimple ↔ ¬ T.HasStrongOrderProperty n :=
  h.isSimple_iff hn

/-- **The strong order properties are equivalent in NTP₂ theories.** Let `T` be a complete NTP₂
theory. If it has the property SOPₘ for one number `m ≥ 3`, then it has the property SOPₙ for all
`n ≥ 3`. -/
theorem hasStrongOrderProperty_iff (hT : T.IsComplete) (h : T.IsNTP2) {m n : ℕ} (hm : 3 ≤ m)
    (hn : 3 ≤ n) : T.HasStrongOrderProperty m ↔ T.HasStrongOrderProperty n := by
  rw [← not_iff_not, ← isSimple_iff_not_hasStrongOrderProperty hT h hm,
    isSimple_iff_not_hasStrongOrderProperty hT h hn]

end P0091
