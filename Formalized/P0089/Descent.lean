module

public import Formalized.P0089.FieldLanguage
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# P0089: descent for formulas with one quantifier

Let `F` be an infinite field, and let `K` be an extension of `F` such that every element of `K` that
is algebraic over `F` belongs to `F`. Let `θ(x, y)` be a quantifier-free formula of the language of
fields, where `x` is a tuple of variables and `y` is a single variable, and let `v` be a tuple of
elements of `F`. We show:

* If `K` satisfies `∃ y, θ(v, y)`, then so does `F` (`P0089.exists_realize_of_algebraMap`).
* If `K` satisfies `∃ y, θ(v, y)`, then `K` satisfies `∃ y, θ(ι(v), y)` for every homomorphism of
  fields `ι : F →+* K` (`P0089.exists_realize_of_ringHom`).

For the proof of the first statement, let `b ∈ K` be a witness. If `b` is algebraic over `F`, then
it belongs to `F`. If `b` is transcendental over `F`, then the formula `θ(v, y)` has the same truth
value at `b` as at all but finitely many elements of `F` (`P0089.eventually_realize_iff`), so one of
the elements of `F` is a witness. The second statement follows, because quantifier-free formulas are
preserved by `ι`.

A term of the language of fields need not be a rational function of `y`, because the inverse of `0`
is `0`. But it is given by a rational function for all but finitely many `y ∈ F`, and the same
rational function gives its value at `b` (`P0089.isGenericValue_realize`).

A similar analysis of the witnesses of formulas `∃ y, θ(x, y)` appears in C.-Y. Lin, *Decidable
fragment of theories in field arithmetic*, arXiv:1912.09155v2, Proposition 1.
-/

@[expose] public section

open FirstOrder Polynomial

namespace P0089

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-! ### Generic values -/

/-- The element `z` of `K` is the *generic value* of the function `φ : F → F` at `b ∈ K` if there is
a rational function `p / q` over `F` that has the value `z` at `b` and that agrees with `φ` at all
but finitely many elements of `F`. We use this notion for elements `b` that are transcendental
over `F`. -/
def IsGenericValue (b : K) (φ : F → F) (z : K) : Prop :=
  ∃ p q : F[X], q ≠ 0 ∧ (∀ᶠ y in Filter.cofinite, φ y = p.eval y / q.eval y) ∧
    z = aeval b p / aeval b q

namespace IsGenericValue

variable {b : K} {φ ψ : F → F} {z w : K}

/-- The generic value of a constant function. -/
theorem const (b : K) {c : F} (h : algebraMap F K c = z) : IsGenericValue b (fun _ => c) z :=
  ⟨C c, 1, one_ne_zero, .of_forall fun y => by simp, by simp [h]⟩

/-- The generic value of the identity function at `b` is `b`. -/
theorem self (b : K) : IsGenericValue b (fun y : F => y) b :=
  ⟨X, 1, one_ne_zero, .of_forall fun y => by simp, by simp⟩

/-- The generic value of `-φ`. -/
theorem neg (h : IsGenericValue b φ z) : IsGenericValue b (-φ) (-z) := by
  obtain ⟨p, q, hq, hφ, rfl⟩ := h
  refine ⟨-p, q, hq, hφ.mono fun y e => ?_, ?_⟩
  · rw [Pi.neg_apply, e, eval_neg, neg_div]
  · rw [map_neg, neg_div]

/-- The generic value of a product. -/
theorem mul (h : IsGenericValue b φ z) (h' : IsGenericValue b ψ w) :
    IsGenericValue b (φ * ψ) (z * w) := by
  obtain ⟨p, q, hq, hφ, rfl⟩ := h
  obtain ⟨r, s, hs, hψ, rfl⟩ := h'
  refine ⟨p * r, q * s, mul_ne_zero hq hs, (hφ.and hψ).mono fun y e => ?_, ?_⟩
  · rw [Pi.mul_apply, e.1, e.2, div_mul_div_comm, eval_mul, eval_mul]
  · rw [div_mul_div_comm, map_mul, map_mul]

/-- The generic value of the inverse. The inverse of `0` is `0`. -/
theorem inv (h : IsGenericValue b φ z) : IsGenericValue b φ⁻¹ z⁻¹ := by
  obtain ⟨p, q, hq, hφ, rfl⟩ := h
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, 1, one_ne_zero, hφ.mono fun y e => by simp [e], by simp⟩
  · exact ⟨q, p, hp, hφ.mono fun y e => by rw [Pi.inv_apply, e, inv_div], inv_div _ _⟩

/-- The generic value of a sum. -/
theorem add (hb : Transcendental F b) (h : IsGenericValue b φ z) (h' : IsGenericValue b ψ w) :
    IsGenericValue b (φ + ψ) (z + w) := by
  obtain ⟨p, q, hq, hφ, rfl⟩ := h
  obtain ⟨r, s, hs, hψ, rfl⟩ := h'
  refine ⟨p * s + q * r, q * s, mul_ne_zero hq hs, ?_, ?_⟩
  · filter_upwards [hφ, hψ, eventually_eval_ne_zero_cofinite hq,
      eventually_eval_ne_zero_cofinite hs] with y e e' n n'
    rw [Pi.add_apply, e, e', div_add_div _ _ n n', eval_add, eval_mul, eval_mul, eval_mul]
  · rw [div_add_div _ _ (fun e => hq (transcendental_iff.1 hb q e))
      (fun e => hs (transcendental_iff.1 hb s e)), map_add, map_mul, map_mul, map_mul]

/-- If `b` is transcendental over `F`, then two functions with the generic values `z` and `w` at `b`
agree at all but finitely many elements of `F` if `z = w`, and they agree at only finitely many
elements of `F` if `z ≠ w`. -/
theorem eventually_eq_iff (hb : Transcendental F b) (h : IsGenericValue b φ z)
    (h' : IsGenericValue b ψ w) : ∀ᶠ y in Filter.cofinite, φ y = ψ y ↔ z = w := by
  -- the difference `p / q` has the generic value `z - w`
  obtain ⟨p, q, hq, hφ, hz⟩ := h.add hb h'.neg
  have hzw : z = w ↔ p = 0 := by
    rw [← add_neg_eq_zero, hz, div_eq_zero_iff,
      or_iff_left fun e => hq (transcendental_iff.1 hb q e)]
    exact ⟨transcendental_iff.1 hb p, fun e => by rw [e, map_zero]⟩
  have hφψ : ∀ᶠ y in Filter.cofinite, φ y = ψ y ↔ p.eval y = 0 := by
    filter_upwards [hφ, eventually_eval_ne_zero_cofinite hq] with y e n
    rw [← add_neg_eq_zero, ← Pi.neg_apply, ← Pi.add_apply, e, div_eq_zero_iff, or_iff_left n]
  rcases eq_or_ne p 0 with rfl | hp
  · simpa [hzw] using hφψ
  · filter_upwards [hφψ, eventually_eval_ne_zero_cofinite hp] with y e n
    exact iff_of_false (e.not.2 n) (hzw.not.2 hp)

end IsGenericValue

/-! ### Formulas -/

section

variable {α : Type*}

/-- Let `b` be transcendental over `F`. The value of a term of the language of fields at `b`, with
parameters in `F`, is the generic value of the function on `F` that is given by this term. -/
theorem isGenericValue_realize (t : fieldLanguage.Term (α ⊕ Fin 1)) (v : α → F) {b : K}
    (hb : Transcendental F b) :
    IsGenericValue b (fun y : F => t.realize (Sum.elim v fun _ => y))
      (t.realize (Sum.elim (algebraMap F K ∘ v) fun _ => b)) := by
  induction t with
  | var i =>
    obtain i | i := i
    · exact .const b rfl
    · exact .self b
  | func f ts ih =>
    change FieldFunc _ at f
    cases f with
    | add => exact (ih 0).add hb (ih 1)
    | mul => exact (ih 0).mul (ih 1)
    | neg => exact (ih 0).neg
    | inv => exact (ih 0).inv
    | zero => exact .const b (map_zero _)
    | one => exact .const b (map_one _)

/-- Let `b` be transcendental over `F`. A quantifier-free formula of the language of fields with
parameters in `F` has the same truth value at `b` as at all but finitely many elements of `F`. -/
theorem eventually_realize_iff {θ : fieldLanguage.BoundedFormula α 1} (hθ : θ.IsQF) (v : α → F)
    {b : K} (hb : Transcendental F b) :
    ∀ᶠ y in Filter.cofinite,
      (θ.Realize v (fun _ => y) ↔ θ.Realize (algebraMap F K ∘ v) (fun _ => b)) := by
  induction hθ with
  | falsum => exact .of_forall fun _ => Iff.rfl
  | of_isAtomic h =>
    cases h with
    | rel R _ => exact R.elim
    | equal t₁ t₂ =>
      exact (isGenericValue_realize t₁ v hb).eventually_eq_iff hb (isGenericValue_realize t₂ v hb)
  | imp _ _ ih₁ ih₂ =>
    exact (ih₁.and ih₂).mono fun y h => by
      rw [Language.BoundedFormula.realize_imp, Language.BoundedFormula.realize_imp, h.1, h.2]

/-- **Descent.** Let `F` be an infinite field, and let `K` be an extension of `F` such that every
element of `K` that is algebraic over `F` belongs to `F`. If `K` satisfies `∃ y, θ(v, y)` for a
quantifier-free formula `θ` and a tuple `v` of elements of `F`, then so does `F`. -/
theorem exists_realize_of_algebraMap [Infinite F]
    (hF : ∀ b : K, IsAlgebraic F b → b ∈ Set.range (algebraMap F K))
    {θ : fieldLanguage.BoundedFormula α 1} (hθ : θ.IsQF) (v : α → F)
    (h : ∃ b : K, θ.Realize (algebraMap F K ∘ v) (fun _ => b)) :
    ∃ y : F, θ.Realize v (fun _ => y) := by
  obtain ⟨b, hb⟩ := h
  by_cases hb' : IsAlgebraic F b
  · obtain ⟨y, rfl⟩ := hF b hb'
    exact ⟨y, (realize_comp_ringHom (algebraMap F K) hθ v fun _ => y).1 hb⟩
  · obtain ⟨y, hy⟩ := (eventually_realize_iff hθ v hb').exists
    exact ⟨y, hy.2 hb⟩

/-- **Descent and transfer.** Let `F` be an infinite field, and let `K` be an extension of `F` such
that every element of `K` that is algebraic over `F` belongs to `F`. Let `ι : F →+* K` be any
homomorphism of fields. If `K` satisfies `∃ y, θ(v, y)` for a quantifier-free formula `θ` and a
tuple `v` of elements of `F`, then `K` satisfies `∃ y, θ(ι(v), y)`. -/
theorem exists_realize_of_ringHom [Infinite F]
    (hF : ∀ b : K, IsAlgebraic F b → b ∈ Set.range (algebraMap F K)) (ι : F →+* K)
    {θ : fieldLanguage.BoundedFormula α 1} (hθ : θ.IsQF) (v : α → F)
    (h : ∃ b : K, θ.Realize (algebraMap F K ∘ v) (fun _ => b)) :
    ∃ b : K, θ.Realize (ι ∘ v) (fun _ => b) := by
  obtain ⟨y, hy⟩ := exists_realize_of_algebraMap hF hθ v h
  exact ⟨ι y, (realize_comp_ringHom ι hθ v fun _ => y).2 hy⟩

end

end P0089
