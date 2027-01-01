module

public import Formalized.Common.HahnField.Models
public import Formalized.Common.HahnField.RelClosed
public import Formalized.Vendor.TauCeti.ModelTheory.ModelCompleteness
import Formalized.Common.ExistentialFormula
import Formalized.Common.FiniteBlock
import Formalized.Common.HahnField.Shift

/-!
# Model completeness, and the shift argument for models

Let `F` be a finite field, and let `Γ` be a divisible ordered abelian group that is not zero, for
example `ℚ`. Let `HahnField.hahnSeriesTheory Γ F` be the theory of the valued field `F⟦Γ⟧` of Hahn
series. We translate the results on Frobenius lifts into statements about the models of this theory.

## Main results

* `HahnField.exists_isRelClosed`: if the model `N` is embedded into the model `U`, then both are
  valued subfields of an algebraically closed valued field with a `q`-Frobenius lift `σ` that fixes
  the elements of `U`, and `N` is relatively algebraically closed in the fixed field of `σ`.
* `HahnField.isModelComplete_hahnSeriesTheory`: the theory is model complete. This is a theorem of
  F.-V. Kuhlmann (arXiv:1304.0194v2, Theorem 7.7(a)). Here it follows from Robinson's test: `N` is
  existentially closed in the fixed field of `σ`, and hence also in `U`. The case `Γ = ℚ` is
  `HahnField.isModelComplete_hahnTheory`.
* `HahnField.exists_card_eq_and_exists_forall_realize`: the shift argument of
  `HahnField.IsRelClosed.exists_forall_realize`, stated for arbitrary formulas and for models. By
  model completeness, every formula is equivalent to an existential formula.
-/

@[expose] public section

open FirstOrder FirstOrder.Language TauCeti ValuationSubring
open scoped HahnSeries

universe u v w

namespace HahnField

variable {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [IsDivisibleBy Γ ℕ]
  [Nontrivial Γ]

/-- Let `N` and `U` be models of the theory of the valued field `F⟦Γ⟧`, and let `i` be an embedding
of `N` into `U`. Then there are an algebraically closed valued field `(A, V)` with a `q`-Frobenius
lift `σ`, where `q` is the number of elements of `F`, and an embedding `e` of the valued field `U`
into the fixed field of `σ`, such that `N` is relatively algebraically closed in this fixed field.
-/
theorem exists_isRelClosed (F : Type u) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {U N : Type w} [SU : valLang.Structure U] [SN : valLang.Structure N] [Nonempty U] [Nonempty N]
    (hU : U ⊨ hahnSeriesTheory Γ F) (hN : N ⊨ hahnSeriesTheory Γ F) (i : N ↪[valLang] U) :
    ∃ (A : Type (max u v w)) (_ : Field A) (_ : IsAlgClosed A) (_ : CharP A p)
      (V : ValuationSubring A) (σ : A ≃+* A) (_ : Field U) (e : U →+* A) (_ : Field N)
      (_ : Algebra N A), IsFrobeniusLift (Nat.card F) V σ ∧ (∀ x, σ (e x) = e x) ∧
        (V.comap e).valStructure = SU ∧ (∀ x, algebraMap N A x = e (i x)) ∧
        (V.comap (algebraMap N A)).valStructure = SN ∧ IsRelClosed N V σ := by
  obtain ⟨A, _, _, _, V, σ, _, e, hσ, -, hfix, -, rfl⟩ := exists_isFrobeniusLift F p U hU
  obtain ⟨A', _, _, _, V', σ', _, e', -, ⟨x, hx⟩, -, -, rfl⟩ := exists_isFrobeniusLift F p N hN
  -- the embedding `i` is a homomorphism `j` of fields
  obtain ⟨j, hj, hjV⟩ := (V'.comap e').exists_ringHom_eq (V.comap e) i
  let : Algebra N A := (e.comp j).toAlgebra
  have hS : (V.comap (algebraMap N A)).valStructure = (V'.comap e').valStructure :=
    congrArg valStructure hjV
  refine ⟨A, inferInstance, inferInstance, inferInstance, V, σ, inferInstance, e, inferInstance,
    inferInstance, hσ, hfix, rfl, fun x => congrArg e (hj x), hS, fun x => hfix _,
    fun y hy hσy => ?_, x, fun h => hx ?_⟩
  · exact mem_fieldRange_of_isAlgebraic (S := (V'.comap e').valStructure) hN hσ (algebraMap N A) hS
      (fun x => hfix _) (isAlgebraic_fieldRange_iff.2 hy) hσy
  · rw [← mem_comap, ← hjV]
    exact h

/-- The number of elements of a finite field is a power of its characteristic. -/
theorem exists_charP_natCard_eq_pow (F : Type u) [Field F] [Finite F] :
    ∃ (p f : ℕ) (_ : Fact p.Prime) (_ : CharP F p), 0 < f ∧ Nat.card F = p ^ f := by
  have := Fintype.ofFinite F
  obtain ⟨p, hp⟩ := CharP.exists F
  obtain ⟨f, hp', h⟩ := FiniteField.card F p
  exact ⟨p, f, ⟨hp'⟩, hp, f.pos, by rw [Nat.card_eq_fintype_card, h]⟩

variable (Γ) in
/-- **The theory of the valued field `F⟦Γ⟧` is model complete**, for every finite field `F` and
every divisible ordered abelian group `Γ` that is not zero. -/
theorem isModelComplete_hahnSeriesTheory (F : Type u) [Field F] [Finite F] :
    (hahnSeriesTheory Γ F).IsModelComplete := by
  obtain ⟨p, f, _, _, hf, hq⟩ := exists_charP_natCard_eq_pow F
  -- Robinson's test: existential formulas pass from a model `U` to a submodel `N`
  refine ((Theory.isModelComplete_tfae (T := hahnSeriesTheory Γ F)).out 1 2).2 ?_
  intro N U SN SU hN hU _ _ i n φ hφ x hx
  obtain ⟨m, θ, hθ, h⟩ := hφ.exists_isQF_realize_iff
  rw [h] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  obtain ⟨A, _, _, _, V, σ, _, e, _, _, hσ, hfix, rfl, hi, rfl, hK⟩ :=
    exists_isRelClosed F p hU hN i
  rw [hq] at hσ
  have h₁ : V.Realize θ (Sum.elim (algebraMap N A) (e ∘ y) ∘ Sum.map x id) := by
    have h₂ := (V.realize_comap_iff e hθ _).1 hy
    rw [Sum.comp_elim] at h₂
    rw [Sum.elim_comp_map, show algebraMap N A ∘ x = e ∘ i ∘ x from funext fun j => hi _]
    exact h₂
  obtain ⟨y', hy'⟩ := hK.exists_realize hf hσ (e := e ∘ y) (fun j => hfix _) (J := Unit)
    (θ := fun _ => θ) (fun _ => hθ) (fun _ => Sum.map x id) (fun _ => h₁)
  have h₂ := hy' ()
  rw [Sum.elim_comp_map] at h₂
  exact ⟨y', h₂⟩

/-- **The theory of the valued field `F⟦ℚ⟧` is model complete**, for every finite field `F`. -/
theorem isModelComplete_hahnTheory (F : Type u) [Field F] [Finite F] :
    (hahnTheory F).IsModelComplete :=
  isModelComplete_hahnSeriesTheory ℚ F

/-- **The shift argument for models.** Let `N` be an elementary submodel of the model `U`, let `g`
be an automorphism of `N` with `g (c j) = c (j + 1)` for all `j ∈ ℤ`, and let `a` satisfy the
formula `φ(x; c 0)`. If the quantifier-free type of `a` over `N` is invariant under `g`, then for
every `k` some `k` of the formulas `φ(x; c j)` have a common solution. -/
theorem exists_card_eq_and_exists_forall_realize (F : Type u) [Field F] [Finite F] {α β : Type}
    [Finite α] {φ : valLang.Formula (α ⊕ β)} {U : Type w} [SU : valLang.Structure U] [Nonempty U]
    (hU : U ⊨ hahnSeriesTheory Γ F) (N : valLang.ElementarySubstructure U) (g : N ≃[valLang] N)
    {c : ℤ → β → N} (hc : ∀ j y, g (c j y) = c (j + 1) y) {a : α → U}
    (ha : φ.Realize (Sum.elim a fun y => c 0 y))
    (hqf : ∀ (r : ℕ) (ψ : valLang.Formula (α ⊕ Fin r)), ψ.IsQF → ∀ e : Fin r → N,
      (ψ.Realize (Sum.elim a fun z => e z) ↔ ψ.Realize (Sum.elim a fun z => g (e z)))) (k : ℕ) :
    ∃ J : Finset ℤ, J.card = k ∧ ∃ x : α → U, ∀ j ∈ J, φ.Realize (Sum.elim x fun y => c j y) := by
  obtain ⟨p, f, _, _, hf, hq⟩ := exists_charP_natCard_eq_pow F
  -- the formula `φ` is equivalent to `∃ w, θ` for a quantifier-free formula `θ`
  obtain ⟨r, θ, hθ, hφθ⟩ := (isModelComplete_hahnSeriesTheory Γ F).exists_isQF_realize_iff.{_, w} φ
  obtain ⟨w, hw⟩ := (hφθ U _).1 ha
  have hN : N ⊨ hahnSeriesTheory Γ F := inferInstance
  obtain ⟨A, _, _, _, V, σ, _, e, _, _, hσ, hfix, hSU, hi, -, hK⟩ :=
    exists_isRelClosed F p hU hN N.subtype.toEmbedding
  rw [hq] at hσ
  have hi' (x : N) : e x = algebraMap N A x := (hi x).symm
  -- the quantifier-free type of `a` over `N` in the valued field `A` is invariant under `g`
  have hg (ψ : valLang.Formula (α ⊕ N)) (hψ : ψ.IsQF) :
      V.Realize ψ (Sum.elim (e ∘ a) (algebraMap N A)) ↔
        V.Realize ψ (Sum.elim (e ∘ a) (algebraMap N A ∘ g)) := by
    obtain ⟨n, y, ψ', hψ', h⟩ := ψ.exists_fin_realize_iff.{_, _, w}
    have h₁ := (h U a fun x => x).trans
      ((hqf n ψ' (hψ' hψ) y).trans (h U a fun x => g x).symm)
    rw [V.realize_iff_of_valStructure_comap_eq e hSU hψ,
      V.realize_iff_of_valStructure_comap_eq e hSU hψ, Sum.comp_elim, Sum.comp_elim] at h₁
    simpa only [Function.comp_def, hi'] using h₁
  have hθA : V.Realize θ (Sum.elim (Sum.elim (e ∘ a) (algebraMap N A ∘ c 0)) (e ∘ w)) := by
    rw [V.realize_iff_of_valStructure_comap_eq e hSU hθ, Sum.comp_elim, Sum.comp_elim] at hw
    simpa only [Function.comp_def, hi'] using hw
  obtain ⟨J, a', b', hJ, h⟩ := hK.exists_forall_realize hf hσ (a := e ∘ a) (fun i => hfix _)
    g.toEquiv hg hc hθ (fun i => hfix _) hθA k
  refine ⟨J, hJ, fun i => a' i, fun j hj => (hφθ U _).2 ⟨fun i => b' j i, ?_⟩⟩
  have h₁ := (V.realize_comap_iff _ hθ _).1 (h j hj)
  rw [Sum.comp_elim, Sum.comp_elim] at h₁
  rw [V.realize_iff_of_valStructure_comap_eq e hSU hθ, Sum.comp_elim, Sum.comp_elim]
  simpa only [Function.comp_def, hi'] using h₁

end HahnField
