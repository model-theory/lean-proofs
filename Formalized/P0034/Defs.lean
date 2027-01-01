module

public import Formalized.Common.PeanoMathlib.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.ModelTheory.ElementarySubstructures

/-!
# P0034: strong cuts and the fixed points of an automorphism

The definitions of this file use Mathlib only.

* `PA.IsStrongCut I`: the set `I` is a strong cut of the model `M`.
* `PA.fixedPoints f`: the fixed points of the automorphism `f`, with the structure of `M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace PA

variable {M : Type*} [Model M]

/-- The set `I` is a **strong cut** of `M`. First, `I` is a cut: it contains `0`, with every element
`x` it contains `x + 1` and all elements below `x`. Second, for every function `f` that is definable
with parameters there is an element `c` above `I` such that for every `i` in `I` the value `f i`
either belongs to `I` or is larger than `c`.

(S. Coskey and R. Kossak, *The complexity of classification problems for models of arithmetic*,
Section 6. They have functions `f` that are coded in `M` and defined on a set that contains `I`.
This gives the same notion, because a function is the restriction of such an `f` to `I` if and only
if it is the restriction to `I` of a function that is definable with parameters.) -/
structure IsStrongCut (I : Set M) : Prop where
  zero_mem : 0 ∈ I
  succ_mem : ∀ x ∈ I, x + 1 ∈ I
  lt_mem : ∀ x ∈ I, ∀ y < x, y ∈ I
  exists_bound : ∀ f : M → M, (Set.univ : Set M).Definable₂ lang {p | f p.1 = p.2} →
    ∃ c : M, (∀ i ∈ I, i < c) ∧ ∀ i ∈ I, f i ∈ I ∨ c < f i

/-- The **fixed-point set** of the automorphism `f` of `M`, as a substructure of `M`: it contains
`0` and `1`, it is closed under `+` and `·`, and it has the operations and the order of `M`. -/
def fixedPoints (f : RingAut M) : lang.Substructure M where
  carrier := {x | f x = x}
  fun_mem {n} F x hx := by
    cases F
    · exact map_zero f
    · exact map_one f
    · exact (map_add f _ _).trans (congrArg₂ (· + ·) (hx 0) (hx 1))
    · exact (map_mul f _ _).trans (congrArg₂ (· * ·) (hx 0) (hx 1))

end PA
