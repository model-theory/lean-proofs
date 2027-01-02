module

public import Formalized.P0107.Invariants

/-!
# A negative answer to the Hjorth–Kechris problem

If isomorphism of countable models of a first-order theory is essentially countable,
must it be smooth? See D. Marker, *The Borel Complexity of Isomorphism for Theories
with Many Types* (2007), Introduction, and A. S. Kechris, *The Theory of Countable
Borel Equivalence Relations*, Problem 4.27.

* `P0107.answer` gives a counterexample in a countable language, even for a complete
  theory. `P0107.refutation` negates the original universal implication.
* `P0107.degree` proves both Borel reductions between isomorphism and eventual equality
  E₀ for one and the same complete theory. It also verifies that its model space is
  standard Borel. `P0107.complete_counterexample` gives the upper bound and a separate
  proof of nonsmoothness by analytic separation.
* `P0107.standard_borel_counterexample` also verifies that isomorphism is Borel and
  excludes complete invariants in any standard Borel space.

We take all models with domain ℕ. Every countably infinite model has such a copy.
The function and relation tables, including arity zero, induce the usual product
Borel coding. Isomorphisms are equivalences of first-order structures. A reduction
preserves and reflects the equivalence relation. The targets in `EssentiallyCountable`
are Borel equivalence relations with countable classes on standard Borel spaces.
For `Smooth` the target is equality on ℝ.

A. B. Palabıyık, *A complete first-order theory with isomorphism of Borel degree E₀*,
Theorem 1.1, gives the degree statement. See also X. Peng, *The Borel spectrum of
isomorphism for complete first-order theories*, Corollary 1.1 (Hexagon 2612.02781v1),
and J. Baldwin, G. Conant, J. Freitag, M. Harrison-Trainor and C. Terry, *Vaught's
conjecture is false*, Corollary 1.3 (Hexagon 2612.01919v2).

The proof here specializes to E₀. Its input to the transfer of Conant, Freitag,
Harrison-Trainor and Terry (Hexagon 2612.01919v1) uses binary relations for finite
bit flips and one binary predicate of marks. The reverse reduction uses a measurable
lift on a residual set. The transfer code is taken from M. Harrison-Trainor,
MatthewHT/Vaughts-conjecture, revision 7caf260b, adapted to Lean 4.37.0.
-/

@[expose] public section

set_option maxHeartbeats 2000000

open FirstOrder VaughtChallenge Transfer.ModelBorel

namespace P0107

/-- A complete theory with isomorphism Borel reducible to E₀ but not smooth. -/
theorem complete_counterexample :
    ∃ (L : Language.{0,0}), Countable L.Symbols ∧ ∃ A : L.Structure ℕ,
      let T := @Language.completeTheory L ℕ A
      ReducesToE0 T ∧ ¬ Smooth T := by
  obtain ⟨σ,hσ,hs⟩ := sentence
  obtain ⟨g,hg,he,onto⟩ := valid_reduction σ hs
  exact transfer (diagrams hσ hs) g hg he onto

/-- The Hjorth–Kechris implication fails even for a complete theory. -/
theorem answer :
    ∃ (L : Language.{0,0}), Countable L.Symbols ∧ ∃ A : L.Structure ℕ,
      let T := @Language.completeTheory L ℕ A
      EssentiallyCountable T ∧ ¬ Smooth T := by
  obtain ⟨L,hL,A,h,n⟩ := complete_counterexample
  exact ⟨L,hL,A,h.essentiallyCountable,n⟩

/-- Direct negation of the assertion, which also allows incomplete theories. -/
theorem refutation :
    ¬ ∀ (L : Language.{0,0}) [Countable L.Symbols] (T : L.Theory),
      EssentiallyCountable T → Smooth T := by
  obtain ⟨L,hL,A,h,n⟩ := answer
  exact fun H => n (H L (@Language.completeTheory L ℕ A) h)

end P0107
