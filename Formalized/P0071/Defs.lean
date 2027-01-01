module

public import Formalized.Common.CMinimal
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.ModelTheory.Algebra.Group.Basic

/-!
# The group of Simonetta

Let `K` be a field of characteristic `p > 0` with a valuation ring `V`, and let `t ∈ V`. On the
quotient ring `V / t²V` we have the group law `a ⋆ b = a + b + t a^p b`. With the divisibility in
this ring one defines the ternary relation `C(x; y, z)`: the element `y - z` does not divide
`x - y`.

The example is due to P. Simonetta, *An example of a C-minimal group which is not
abelian-by-finite*, Proc. Amer. Math. Soc. 131 (2003), 3913–3917. It is described in E. Hrushovski
and S. Rideau-Kikuchi, arXiv:1709.08801, Example 6.25 (2), with any bi-additive map `β(a, b)` that
is not symmetric in place of `a^p b`.

* `P0071.cGroup`, `P0071.cGroupStructure`, `P0071.cFormula`: groups with a ternary relation as
  structures.
* `P0071.SimonettaGroup`: the group.
* `P0071.SimonettaGroup.cRel`: the ternary relation.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace P0071

/-! ### Groups with a ternary relation -/

/-- A symbol for a ternary relation. -/
inductive CSymbol : ℕ → Type
  | rel : CSymbol 3

/-- The language of groups with a symbol for a ternary relation. -/
def cGroup : Language := ⟨TauCeti.groupFunc, CSymbol⟩

/-- A group `G` with a ternary relation `C` as a structure for the language `P0071.cGroup`. -/
@[instance_reducible]
def cGroupStructure (G : Type*) [Group G] (C : G → G → G → Prop) : cGroup.Structure G where
  funMap | .one, _ => 1 | .inv, x => (x 0)⁻¹ | .mul, x => x 0 * x 1
  RelMap | .rel, x => C (x 0) (x 1) (x 2)

/-- The formula `C(x₀; x₁, x₂)`. -/
def cFormula : cGroup.Formula (Fin 3) :=
  Relations.formula (L := cGroup) CSymbol.rel fun i => Term.var i

/-- In the structure that is given by the group `G` and the ternary relation `C`, the formula
`P0071.cFormula` defines the relation `C`. -/
theorem rel₃_cFormula (G : Type*) [Group G] (C : G → G → G → Prop) (x y z : G) :
    letI := cGroupStructure G C
    cFormula.rel₃ G x y z ↔ C x y z :=
  Iff.rfl

/-! ### The group -/

/-- **The group of Simonetta.** For a valuation ring `V` of a field of characteristic `p` and
`t ∈ V`, this is the set `V / t²V` with the group law `a ⋆ b = a + b + t a^p b`. -/
@[ext]
structure SimonettaGroup {K : Type u} [Field K] (V : ValuationSubring K) (t : V) (p : ℕ) where
  /-- The element of the quotient ring `V / t²V`. -/
  val : V ⧸ Ideal.span {t ^ 2}

namespace SimonettaGroup

variable {K : Type u} [Field K] {V : ValuationSubring K} {t : V} {p : ℕ}

/-- The class of `t` in the ring `V / t²V`. -/
abbrev tBar (t : V) : V ⧸ Ideal.span {t ^ 2} := Ideal.Quotient.mk _ t

theorem tBar_mul_tBar : tBar t * tBar t = 0 := by
  rw [← map_mul, ← sq]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

instance : One (SimonettaGroup V t p) := ⟨⟨0⟩⟩

instance : Mul (SimonettaGroup V t p) := ⟨fun a b => ⟨a.val + b.val + tBar t * a.val ^ p * b.val⟩⟩

instance : Inv (SimonettaGroup V t p) := ⟨fun a => ⟨-a.val + tBar t * a.val ^ p * a.val⟩⟩

theorem val_one : (1 : SimonettaGroup V t p).val = 0 := rfl

theorem val_mul (a b : SimonettaGroup V t p) :
    (a * b).val = a.val + b.val + tBar t * a.val ^ p * b.val := rfl

theorem val_inv (a : SimonettaGroup V t p) : a⁻¹.val = -a.val + tBar t * a.val ^ p * a.val := rfl

/-- The **C-relation** on the group: `C(x; y, z)` holds if `y - z` does not divide `x - y` in the
ring `V / t²V`. In terms of the valuation: `y` and `z` are closer to each other than to `x`. -/
def cRel (x y z : SimonettaGroup V t p) : Prop := ¬ y.val - z.val ∣ x.val - y.val

variable [Fact p.Prime] [CharP K p]

/-- In the ring `V / t²V` the map `a ↦ a^p` is additive. -/
theorem add_pow_p (a b : V ⧸ Ideal.span {t ^ 2}) : (a + b) ^ p = a ^ p + b ^ p := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have : (a + b) ^ p = a ^ p + b ^ p := Subtype.ext (add_pow_char (a : K) b p)
  rw [← map_add, ← map_pow, this, map_add, map_pow, map_pow]

instance : Group (SimonettaGroup V t p) :=
  have ht := tBar_mul_tBar (t := t)
  have ht' : tBar t * tBar t ^ p = 0 := by
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    rw [hq, pow_succ' (tBar t) q, ← mul_assoc, ht, zero_mul]
  Group.ofRightAxioms
    (fun a b c => by
      ext
      simp only [val_mul, add_pow_p, mul_pow]
      linear_combination ((a.val ^ p) ^ p * b.val ^ p * c.val) * ht' -
        (a.val ^ p * b.val ^ p * c.val) * ht)
    (fun a => by
      ext
      simp only [val_mul, val_one]
      ring)
    (fun a => by
      ext
      simp only [val_mul, val_one, val_inv]
      linear_combination (a.val ^ p * a.val ^ p * a.val) * ht)

/-- The group of Simonetta with its C-relation as a structure. -/
instance : cGroup.Structure (SimonettaGroup V t p) := cGroupStructure _ cRel

theorem funMap_one (x : Fin 0 → SimonettaGroup V t p) :
    Structure.funMap (L := cGroup) TauCeti.groupFunc.one x = 1 := rfl

theorem funMap_inv (x : Fin 1 → SimonettaGroup V t p) :
    Structure.funMap (L := cGroup) TauCeti.groupFunc.inv x = (x 0)⁻¹ := rfl

theorem funMap_mul (x : Fin 2 → SimonettaGroup V t p) :
    Structure.funMap (L := cGroup) TauCeti.groupFunc.mul x = x 0 * x 1 := rfl

theorem relMap_rel (x : Fin 3 → SimonettaGroup V t p) :
    Structure.RelMap (L := cGroup) CSymbol.rel x ↔ cRel (x 0) (x 1) (x 2) := Iff.rfl

end SimonettaGroup

end P0071
