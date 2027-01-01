module

public import Formalized.Common.Forking
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Theories of finite structures are simple

Let `M` be a finite structure. Then the theory of `M` is simple
(`FirstOrder.Language.Theory.isSimple_completeTheory_of_finite`), and so it is NTP₂
(`FirstOrder.Language.Theory.isNTP2_completeTheory_of_finite`). Indeed, all models of the theory are
finite. Let `b s` be a tree of tuples in a model as in the definition of the tree property, for a
formula `φ(x; y)` and a number `k`. Some tuple `c` occurs infinitely often among the successors of
the root. If no `k` of the formulas `φ(x; b [i])` have a common solution, then `φ(x; c)` has no
solution, and so the paths through a node with the tuple `c` are not consistent.
-/

@[expose] public section

universe u v w

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} (M : Type w) [L.Structure M] [Finite M]

/-- The theory of a finite structure is simple. -/
theorem isSimple_completeTheory_of_finite : (L.completeTheory M).IsSimple := by
  rintro m n φ ⟨N, _, _, _, k, b, hrow, hpath⟩
  have hNM : N ≅[L] M :=
    elementarilyEquivalent_iff.2 fun ψ => realize_iff_of_model_completeTheory M N ψ
  have : Finite N := by
    rw [← not_infinite_iff_finite, hNM.infinite_iff, not_infinite_iff_finite]
    infer_instance
  -- a tuple `c` that occurs infinitely often among the successors of the root
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber fun i : ℕ => b [i]
  rw [Set.infinite_coe_iff] at hc
  obtain ⟨J, hJ, hJk⟩ := hc.exists_subset_card_eq k
  obtain ⟨j, hj⟩ := hc.nonempty
  -- a solution of the formula `φ(x; c)`
  obtain ⟨a, ha⟩ := hpath [j]
  have ha₀ : φ.Realize (Sum.elim a c) :=
    (show b [j] = c from hj) ▸ ha [j] List.prefix_rfl (List.cons_ne_nil _ _)
  exact hrow [] J hJk ⟨a, fun i hi => (show b [i] = c from hJ hi).symm ▸ ha₀⟩

/-- **The theory of a finite structure is NTP₂.** -/
theorem isNTP2_completeTheory_of_finite : (L.completeTheory M).IsNTP2 :=
  (isSimple_completeTheory_of_finite M).isNTP2

end FirstOrder.Language.Theory
