module

public import Formalized.Common.Forking
public import Formalized.P0128.Theory
import Formalized.Common.TreeProperty
import Formalized.P0128.Copies

/-!
# P0128: the theory is simple

Let `T = P0128.theory p n` with `n ≥ 2`. This file shows that no formula has the tree property in a
model of `T` (`P0128.not_hasTreePropertyIn`), and so `T` is simple (`P0128.isSimple_theory`).

Suppose that a formula `φ(x; y)` has the tree property in a model `M`. By a combinatorial argument
that has nothing to do with `T` (`FirstOrder.Language.Formula.HasTreePropertyIn.exists_row_finset`)
there are a number `k` and tuples `a`, `e` and `f₀, f₁, …` of `M` such that `φ(a; f₀)` is true, no
tuple satisfies `k` of the formulas `φ(x; fₗ)`, the tuples `(a, e)` and `(a, f₀)` are isometric, and
all tuples `(fₗ, e)` are isometric. If a linear combination of `a` is equal to a linear combination
of `f₀`, then it is also equal to the same linear combination of `e`, and hence to the same linear
combination of every `fₗ`. So by the lemma on common solutions (`P0128.exists_common_copy`) there
are `k` indices `l` and one tuple `x` such that `(x, fₗ)` is isometric to `(a, f₀)` for all of these
indices. Then `x` satisfies the `k` formulas `φ(x; fₗ)`. This is a contradiction.

The paper has another proof, with a theorem of Kim and Pillay on relations of independence (Fact 4.1
and Proposition 4.3 there). The argument here does not use a monster model: `M` can be any model of
`T`, in any universe.
-/

@[expose] public section

namespace P0128

open FirstOrder Language

variable {p n : ℕ} [Fact p.Prime]

/-- **No formula has the tree property in a model of the theory.** -/
theorem not_hasTreePropertyIn (hn : 2 ≤ n) {M : Type*} [(lang n).Structure M]
    (hM : M ⊨ theory p n) {α β : Type*} [Finite α] [Finite β] (φ : (lang n).Formula (α ⊕ β)) :
    ¬ φ.HasTreePropertyIn M := by
  intro h
  obtain ⟨_, _, F, hF, hF', _⟩ := exists_forms hn hM
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  obtain ⟨k, hk⟩ := h.exists_row_finset
  obtain ⟨a, e, f, ha, hf, h₁, h₂⟩ := hk (isometryFormulas p n _) (isometryFormulas p n _)
  have h₁' : Isometric F F (Sum.elim a e) (Sum.elim a (f 0)) := .of_isometryFormulas hF hF h₁
  have h₂' : ∀ l, Isometric F F (Sum.elim (f l) e) (Sum.elim (f 0) e) := fun l =>
    .of_isometryFormulas hF hF fun ψ hψ => (h₂ ψ hψ).1 l
  -- a common vector of the spans of `a` and `f 0` corresponds to the same vector for all `f l`
  have h₃ : ∀ (s : α → ZMod p) (t : β → ZMod p), ∑ i, s i • a i = ∑ i, t i • f 0 i →
      ∀ l, ∑ i, t i • f l i = ∑ i, t i • e i := fun s t hst l => by
    have h₄ : ∑ i, s i • a i = ∑ i, t i • e i := by
      simpa using (h₁'.sum_eq_sum_iff (Sum.elim s 0) (Sum.elim 0 t)).2 (by simpa using hst)
    simpa using ((h₂' l).sum_eq_sum_iff (Sum.elim t 0) (Sum.elim 0 t)).2
      (by simpa using hst.symm.trans h₄)
  obtain ⟨s, x, hs, hx⟩ := exists_common_copy hF' a (f 0) f (fun l => ((h₂' l).comp Sum.inl).symm)
    (fun s t hst l l' => (h₃ s t hst l).trans (h₃ s t hst l').symm) k
  exact hf s hs ⟨x, fun l hl => ((hx l hl).sameType hF hF hF' hF' φ).1 ha⟩

/-- The theory is **simple**. -/
theorem isSimple_theory (hn : 2 ≤ n) : (theory p n).IsSimple :=
  fun _ _ φ ⟨_, _, _, hM, h⟩ => not_hasTreePropertyIn hn hM φ h

end P0128
