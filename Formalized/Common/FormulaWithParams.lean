module

public import Mathlib.ModelTheory.Semantics

/-!
# Formulas with parameters

* `FirstOrder.Language.Formula.withParams`: the formula `φ(d; y)` that one gets if parameters `d`
  from a set `D` are put into the formula `φ(x; y)`. It is a formula in the language with constants
  for the elements of `D`.
-/

@[expose] public section

universe u v w u₁ u₂

namespace FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {D : Set M} {γ : Type u₁} {δ : Type u₂}

/-- The formula `φ(d; y)` with parameters `d` from the set `D`, as a formula in the language with
constants for the elements of `D`. -/
def Formula.withParams (φ : L.Formula (δ ⊕ γ)) (d : δ → D) : L[[D]].Formula γ :=
  BoundedFormula.constantsVarsEquiv.symm (φ.relabel (Sum.map d id))

@[simp] theorem Formula.realize_withParams (φ : L.Formula (δ ⊕ γ)) (d : δ → D) (x : γ → M) :
    (φ.withParams d).Realize x ↔ φ.Realize (Sum.elim (fun i => (d i : M)) x) := by
  have h : (BoundedFormula.constantsVarsEquiv (φ.withParams d)).Realize
      (Sum.elim (fun c : D => ((L.con c : L[[D]].Constants) : M)) x) default ↔
        (φ.withParams d).Realize x := BoundedFormula.realize_constantsVarsEquiv
  rw [← h, Formula.withParams, _root_.Equiv.apply_symm_apply]
  refine Formula.realize_relabel.trans ?_
  rw [Sum.elim_comp_map]
  exact Iff.rfl

end FirstOrder.Language
