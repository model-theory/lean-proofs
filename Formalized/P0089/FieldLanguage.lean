module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Complexity
import TauCeti.ModelTheory.Complexity

/-!
# P0089: the language of fields, and formulas with one quantifier

The *language of fields* is the language of rings together with a symbol for the inverse. Every
field is a structure for this language, where the inverse of `0` is `0`. Homomorphisms of fields
preserve the truth of quantifier-free formulas of this language (`P0089.realize_comp_ringHom`).

`P0089.IsOneQuantifierComb` is the class of all formulas `Φ(x)` that are obtained by finitely many
conjunctions and disjunctions from formulas `∃ y, θ(x, y)`, where `θ` is a quantifier-free formula
of the language of fields. Here `x` and `y` are single variables, and there are no parameters. The
second question of P0089 is about two kinds of formulas. Both belong to this class, up to
equivalence:

* the formulas `∃ y, θ(x, y)`, where `θ` is a quantifier-free formula of the language of rings
  (`P0089.isOneQuantifierComb_onFormula`);
* the formulas `∃ y, g(x) = h₁(y) / h₂(y)`, where `g`, `h₁` and `h₂` are polynomials with
  coefficients in the prime field (`P0089.exists_isQF_separated`). There are two ways to read the
  quotient: either `a / 0 = 0`, or `y` must not be a zero of `h₂`. Both are covered. The paper on
  P0089 calls these formulas *separated*, with the first convention.
-/

@[expose] public section

open FirstOrder FirstOrder.Ring Polynomial

namespace P0089

/-! ### The language of fields -/

/-- The function symbols of the language of fields: the symbols for `+`, `*`, `-`, `0` and `1` of
the language of rings, and a symbol for the inverse. -/
inductive FieldFunc : ℕ → Type
  | add : FieldFunc 2
  | mul : FieldFunc 2
  | neg : FieldFunc 1
  | inv : FieldFunc 1
  | zero : FieldFunc 0
  | one : FieldFunc 0

/-- The *language of fields*: the language of rings together with a symbol for the inverse. -/
def fieldLanguage : Language := ⟨FieldFunc, fun _ => Empty⟩

/-- Every field is a structure for the language of fields. The inverse of `0` is `0`. -/
instance fieldStructure (K : Type*) [Field K] : fieldLanguage.Structure K where
  funMap {n} f := match n, f with
    | _, .add => fun x => x 0 + x 1
    | _, .mul => fun x => x 0 * x 1
    | _, .neg => fun x => -x 0
    | _, .inv => fun x => (x 0)⁻¹
    | _, .zero => fun _ => 0
    | _, .one => fun _ => 1
  RelMap r := r.elim

/-- Homomorphisms of fields preserve the truth of quantifier-free formulas of the language of fields
in both directions. -/
theorem realize_comp_ringHom {F K α : Type*} {n : ℕ} [Field F] [Field K] (ι : F →+* K)
    {θ : fieldLanguage.BoundedFormula α n} (hθ : θ.IsQF) (v : α → F) (xs : Fin n → F) :
    θ.Realize (ι ∘ v) (ι ∘ xs) ↔ θ.Realize v xs := by
  let f : F ↪[fieldLanguage] K :=
    { toFun := ι
      inj' := ι.injective
      map_fun' := fun {n} (g : FieldFunc n) x => by
        cases g
        · exact map_add ι _ _
        · exact map_mul ι _ _
        · exact map_neg ι _
        · exact map_inv₀ ι _
        · exact map_zero ι
        · exact map_one ι
      map_rel' := fun r => r.elim }
  exact hθ.realize_embedding f

/-! ### Formulas with one quantifier -/

/-- The formulas `Φ(x)` that are obtained by finitely many conjunctions and disjunctions from
formulas `∃ y, θ(x, y)`, where `θ` is a quantifier-free formula of the language of fields. Here `x`
and `y` are single variables, and there are no parameters. -/
inductive IsOneQuantifierComb : fieldLanguage.Formula (Fin 1) → Prop
  | ex {θ : fieldLanguage.BoundedFormula (Fin 1) 1} (hθ : θ.IsQF) : IsOneQuantifierComb θ.ex
  | inf {Φ Ψ : fieldLanguage.Formula (Fin 1)} (hΦ : IsOneQuantifierComb Φ)
      (hΨ : IsOneQuantifierComb Ψ) : IsOneQuantifierComb (Φ ⊓ Ψ)
  | sup {Φ Ψ : fieldLanguage.Formula (Fin 1)} (hΦ : IsOneQuantifierComb Φ)
      (hΨ : IsOneQuantifierComb Ψ) : IsOneQuantifierComb (Φ ⊔ Ψ)

/-- What the formula `∃ y, θ(x, y)` says. -/
theorem realize_ex_iff {L : Language} {M α : Type*} [L.Structure M] (θ : L.BoundedFormula α 1)
    (v : α → M) : Language.Formula.Realize θ.ex v ↔ ∃ y, θ.Realize v fun _ => y := by
  rw [Language.Formula.Realize, Language.BoundedFormula.realize_ex]
  refine exists_congr fun y => iff_of_eq (congrArg _ (funext fun _ => ?_))
  simp [Fin.snoc]

/-! ### Formulas of the language of rings -/

/-- The language of rings is a part of the language of fields. -/
def ringToField : Language.ring →ᴸ fieldLanguage where
  onFunction {n} f := match n, f with
    | _, .add => FieldFunc.add
    | _, .mul => FieldFunc.mul
    | _, .neg => FieldFunc.neg
    | _, .zero => FieldFunc.zero
    | _, .one => FieldFunc.one
  onRelation {_} r := r.elim

/-- In every field, a formula of the language of rings has the same meaning if it is regarded as a
formula of the language of fields; see `FirstOrder.Language.LHom.realize_onFormula`. -/
instance (K : Type*) [Field K] [CompatibleRing K] : ringToField.IsExpansionOn K where
  map_onFunction f x := by
    cases f
    · exact (CompatibleRing.funMap_add x).symm
    · exact (CompatibleRing.funMap_mul x).symm
    · exact (CompatibleRing.funMap_neg x).symm
    · exact (CompatibleRing.funMap_zero x).symm
    · exact (CompatibleRing.funMap_one x).symm

/-- A formula `∃ y, θ(x, y)` of the language of rings with `θ` quantifier-free is also such a
formula of the language of fields. -/
theorem isOneQuantifierComb_onFormula {θ : Language.ring.BoundedFormula (Fin 1) 1} (hθ : θ.IsQF) :
    IsOneQuantifierComb (ringToField.onFormula θ.ex) :=
  .ex (hθ.onBoundedFormula ringToField)

/-! ### Separated formulas -/

section Separated

variable {K : Type*} [Field K]

/-- Every element of the prime field of `K` is the value of a term of the language of fields without
variables. -/
theorem exists_realize_eq_of_mem_bot (α : Type*) {c : K} (hc : c ∈ (⊥ : Subfield K)) :
    ∃ t : fieldLanguage.Term α, ∀ v : α → K, t.realize v = c := by
  rw [← Subfield.closure_empty] at hc
  induction hc using Subfield.closure_induction with
  | mem x hx => exact hx.elim
  | one => exact ⟨.func FieldFunc.one ![], fun _ => rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨t, ht⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨.func FieldFunc.add ![t, s], fun v => congrArg₂ (· + ·) (ht v) (hs v)⟩
  | neg x _ hx =>
    obtain ⟨t, ht⟩ := hx
    exact ⟨.func FieldFunc.neg ![t], fun v => congrArg (- ·) (ht v)⟩
  | inv x _ hx =>
    obtain ⟨t, ht⟩ := hx
    exact ⟨.func FieldFunc.inv ![t], fun v => congrArg (·⁻¹) (ht v)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨t, ht⟩ := hx
    obtain ⟨s, hs⟩ := hy
    exact ⟨.func FieldFunc.mul ![t, s], fun v => congrArg₂ (· * ·) (ht v) (hs v)⟩

/-- A polynomial with coefficients in the prime field is given by a term of the language of
fields. -/
theorem exists_realize_eq_aeval {α : Type*} (a : α) (p : (⊥ : Subfield K)[X]) :
    ∃ t : fieldLanguage.Term α, ∀ v : α → K, t.realize v = aeval (v a) p := by
  induction p using Polynomial.induction_on with
  | C c =>
    obtain ⟨t, ht⟩ := exists_realize_eq_of_mem_bot α c.2
    exact ⟨t, fun v => by rw [ht, aeval_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨t, ht⟩ := hp
    obtain ⟨s, hs⟩ := hq
    exact ⟨.func FieldFunc.add ![t, s], fun v => by
      rw [map_add, ← ht, ← hs]
      rfl⟩
  | monomial n c h =>
    obtain ⟨t, ht⟩ := h
    exact ⟨.func FieldFunc.mul ![t, .var a], fun v => by
      rw [pow_succ, ← mul_assoc, map_mul, ← ht, aeval_X]
      rfl⟩

/-- The condition `g(x) = h₁(y) / h₂(y)`, where `g`, `h₁` and `h₂` are polynomials with coefficients
in the prime field, is expressed by a quantifier-free formula of the language of fields. A second
formula says in addition that `h₂(y)` is not zero. -/
theorem exists_isQF_separated (g h₁ h₂ : (⊥ : Subfield K)[X]) :
    ∃ θ θ' : fieldLanguage.BoundedFormula (Fin 1) 1, θ.IsQF ∧ θ'.IsQF ∧
      (∀ x y : K, θ.Realize (fun _ => x) (fun _ => y) ↔ aeval x g = aeval y h₁ / aeval y h₂) ∧
      ∀ x y : K, θ'.Realize (fun _ => x) (fun _ => y) ↔
        aeval y h₂ ≠ 0 ∧ aeval x g = aeval y h₁ / aeval y h₂ := by
  obtain ⟨t, ht⟩ := exists_realize_eq_aeval (.inl 0 : Fin 1 ⊕ Fin 1) g
  obtain ⟨t₁, ht₁⟩ := exists_realize_eq_aeval (.inr 0 : Fin 1 ⊕ Fin 1) h₁
  obtain ⟨t₂, ht₂⟩ := exists_realize_eq_aeval (.inr 0 : Fin 1 ⊕ Fin 1) h₂
  have hq (s s' : fieldLanguage.Term (Fin 1 ⊕ Fin 1)) : (s.bdEqual s').IsQF :=
    (Language.BoundedFormula.IsAtomic.equal _ _).isQF
  let t₂' : fieldLanguage.Term (Fin 1 ⊕ Fin 1) := .func FieldFunc.inv ![t₂]
  let θ := t.bdEqual (.func FieldFunc.mul ![t₁, t₂'])
  have hθ (x y : K) : θ.Realize (fun _ => x) (fun _ => y) ↔
      aeval x g = aeval y h₁ / aeval y h₂ := by
    have h := ht (Sum.elim (fun _ => x) fun _ => y)
    have h₁ := ht₁ (Sum.elim (fun _ => x) fun _ => y)
    have h₂ := ht₂ (Sum.elim (fun _ => x) fun _ => y)
    rw [Sum.elim_inl] at h
    rw [Sum.elim_inr] at h₁ h₂
    rw [← h, ← h₁, ← h₂, div_eq_mul_inv]
    exact Language.BoundedFormula.realize_bdEqual _ _
  refine ⟨θ, (t₂.bdEqual (.func FieldFunc.zero ![])).not ⊓ θ, hq _ _, (hq _ _).not.inf (hq _ _), hθ,
    fun x y => ?_⟩
  rw [Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_not,
    Language.BoundedFormula.realize_bdEqual, hθ, ht₂]
  exact Iff.rfl

end Separated

end P0089
