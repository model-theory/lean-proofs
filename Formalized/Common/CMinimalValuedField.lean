module

public import Formalized.Common.CMinimal
public import Formalized.Common.ValuedFieldEmbedding
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Formalized.Common.ValuedFieldBalls

/-!
# Algebraically closed valued fields are C-minimal

In a field `K` with a valuation ring `V` the relation `v (y - z) < v (x - y)` is a C-relation if the
value group is dense. (We write the values multiplicatively, so that `V` is the set of all `x` with
`v x ≤ 1`.) Its instances in one variable give the balls and their complements.

* `ValuationSubring.cRelation`, `ValuationSubring.cFormula`: the C-relation and its formula in the
  language of valued fields.
* `ValuationSubring.isCRelation_cRelation`: the axioms.
* `ValuationSubring.isCMinimal_valStructure`: every algebraically closed field with a nontrivial
  valuation is C-minimal. This is Theorem 4.11 of D. Macpherson and C. Steinhorn, *On variants of
  o-minimality*, Ann. Pure Appl. Logic 79 (1996), 165–209.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Structure TauCeti

universe u w

namespace ValuationSubring

variable {K : Type u} [Field K] (V : ValuationSubring K)

/-- The **C-relation of a valued field**: the elements `y` and `z` are closer to each other than to
`x`. -/
def cRelation (x y z : K) : Prop := V.valuation (y - z) < V.valuation (x - y)

/-- **The axioms.** The C-relation of an algebraically closed field with a nontrivial valuation is a
C-relation. -/
theorem isCRelation_cRelation [IsAlgClosed K] (hV : V ≠ ⊤) : IsCRelation V.cRelation where
  symm {x y z} h := by
    have h₁ : V.valuation (x - z) = V.valuation (x - y) := by
      rw [← V.valuation.map_add_eq_of_lt_left h, sub_add_sub_cancel]
    rwa [cRelation, h₁, V.valuation.map_sub_swap]
  not_swap {x y z} h h' := by
    have h₁ : V.valuation (x - z) = V.valuation (x - y) := by
      rw [← V.valuation.map_add_eq_of_lt_left h, sub_add_sub_cancel]
    rw [cRelation, h₁, V.valuation.map_sub_swap] at h'
    exact lt_irrefl _ h'
  or_of_rel {x y z} w h := by
    rcases lt_or_ge (V.valuation (y - z)) (V.valuation (w - y)) with h₁ | h₁
    · exact .inl h₁
    · have h₂ : V.valuation (y - w) < V.valuation (x - y) := by
        rw [V.valuation.map_sub_swap]
        exact h₁.trans_lt h
      refine .inr ?_
      rw [cRelation, ← sub_add_sub_cancel x y w, V.valuation.map_add_eq_of_lt_left h₂,
        ← sub_add_sub_cancel w y z]
      exact (V.valuation.map_add _ _).trans_lt (max_lt (h₁.trans_lt h) h)
  exists_rel {x y} h := by
    have h₀ : V.valuation 0 < V.valuation (x - y) := by
      rw [map_zero]
      exact pos_iff_ne_zero.2 ((map_ne_zero _).2 (sub_ne_zero.2 h))
    obtain ⟨c, hc, hc'⟩ := V.exists_valuation_between hV h₀
    refine ⟨y - c, fun h' => hc.ne ?_, ?_⟩
    · rw [sub_eq_self.1 h']
    · rwa [cRelation, sub_sub_cancel]

/-- The formula that defines the C-relation in the language of valued fields: the element `x₁ - x₂`
does not divide `x₀ - x₁`. -/
def cFormula : valLang.Formula (Fin 3) :=
  let X (i : Fin 3) : Language.ring.Term (Fin 3) := Term.var i
  ∼(valDvd.formula₂ (LHom.sumInl.onTerm (X 1 + -X 2)) (LHom.sumInl.onTerm (X 0 + -X 1)))

theorem rel₃_cFormula (x y z : K) :
    letI := V.valStructure
    cFormula.rel₃ K x y z ↔ V.cRelation x y z := by
  let := Ring.compatibleRingOfRing K
  let := V.valStructure
  have := V.isExpansionOn_valStructure
  rw [Formula.rel₃, cFormula, Formula.realize_not, Formula.realize_rel₂,
    V.valStructure_relMap_valDvd_iff_exists, cRelation, ← not_le, V.valuation_le_iff]
  simp [sub_eq_add_neg]

/-- **Algebraically closed valued fields are C-minimal** (Macpherson and Steinhorn). -/
theorem isCMinimal_valStructure [IsAlgClosed K] (hV : V ≠ ⊤) :
    letI := V.valStructure
    IsCMinimal.{0, 0, u, w} cFormula K := by
  let := V.valStructure
  refine isCMinimal_of_forall_exists fun n φ => ?_
  obtain ⟨J, hJ, h⟩ := exists_forall_realize_iff φ
  refine ⟨J, hJ, fun b => ?_⟩
  obtain ⟨r, s, hrs⟩ := h K V hV b
  refine ⟨r, fun j => r j + s j, fun x y hxy => hrs x y fun j => ?_⟩
  have h₁ (x : K) : cFormula.rel₃ K x (r j) (r j + s j) ↔
      V.valuation (s j) < V.valuation (x - r j) := by
    rw [rel₃_cFormula, cRelation, V.valuation.map_sub_swap (r j), add_sub_cancel_left]
  have h₂ (x : K) : cFormula.rel₃ K (r j + s j) x (r j) ↔
      V.valuation (x - r j) < V.valuation (s j) := by
    rw [rel₃_cFormula, cRelation, ← V.valuation_lt_valuation_sub_iff (b := s j)]
    exact iff_of_eq (congrArg (_ < V.valuation ·) (by ring))
  obtain ⟨h₃, h₄⟩ := hxy j
  rw [h₁, h₁] at h₃
  rw [h₂, h₂] at h₄
  exact ⟨by simpa only [not_lt] using not_congr h₃, h₄⟩

end ValuationSubring
