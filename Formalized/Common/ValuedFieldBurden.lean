module

public import Formalized.Common.InpPatternRows
public import Formalized.Common.ValuedFieldNIP
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Independent rows for quantifier-free formulas in valued fields

Let `ψ i (x; zᵢ)`, for `i ∈ ι`, be quantifier-free formulas of the language of valued fields. If the
number of the variables `x` is less than the number of the formulas, then the formulas do not have
long independent rows in the sense of `FirstOrder.Language.HasIndependentRowsAt`, uniformly in all
valued fields. This is a form of the statement that the dp-rank of an `n`-tuple in an algebraically
closed valued field is at most `n`. It follows from the bound in `Formalized.Common.ValuedFieldNIP`
for the number of patterns that are cut out by polynomials.

The result is used together with `FirstOrder.Language.IsInpPattern.exists_shift` to compute the
burden of theories of valued fields.
-/

@[expose] public section

open Finset MvPolynomial

namespace FirstOrder.Language

open TauCeti Structure

universe u

/-- **The number of rows that depend on a tuple, uniformly in all valued fields.** Let
`ψ i (x; zᵢ)`, for `i ∈ ι`, be quantifier-free formulas of the language of valued fields, where the
number of the variables `x` is less than the number of the formulas. Then there is a number `m` such
that the formulas do not have independent rows of length `m` in any valued field.

There are `m ^ |ι|` choices of one place in each row, and different choices give different truth
values of the formulas at the parameters. But the number of the possible truth values is at most a
polynomial in `m` whose degree is the number of the variables `x`, see
`Valuation.ncard_range_pattern_le`. -/
theorem BoundedFormula.IsQF.exists_forall_not_hasIndependentRowsAt {α ι : Type*} [Finite α]
    [Finite ι] (hι : Nat.card α < Nat.card ι) {γ : ι → Type*} {ψ : ∀ i, valLang.Formula (α ⊕ γ i)}
    (hψ : ∀ i, (ψ i).IsQF) :
    ∃ m : ℕ, ∀ (M : Type u) [valLang.Structure M] [M ⊨ Theory.valuedField],
      ¬ HasIndependentRowsAt ψ M m := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hι
  choose r P Q θ h using fun i => (hψ i).exists_realize_iff_valuation_le.{u}
  let κ := Σ i, Fin (r i)
  let d := univ.sup fun x : κ => max (P x.1 x.2).totalDegree (Q x.1 x.2).totalDegree
  have hd (x : κ) : max (P x.1 x.2).totalDegree (Q x.1 x.2).totalDegree ≤ d :=
    le_sup (f := fun x : κ => max (P x.1 x.2).totalDegree (Q x.1 x.2).totalDegree) (mem_univ x)
  let n := Fintype.card α
  obtain ⟨m, hm⟩ : ∃ m, m = (d * Fintype.card κ + n) ^ n + 1 := ⟨_, rfl⟩
  have hm₀ : 0 < m := hm ▸ Nat.succ_pos _
  refine ⟨m, fun M S _ ⟨s, e, he⟩ => ?_⟩
  obtain ⟨_, V, rfl⟩ := exists_valStructure_eq M
  let := V.valStructure
  choose a ha using he
  -- we substitute the parameters and get polynomials in the variables `x`
  let F (R : ∀ i, Fin (r i) → MvPolynomial (α ⊕ γ i) ℤ) (x : Fin m × κ) : MvPolynomial α M :=
    aeval (Sum.elim X (C ∘ e x.2.1 x.1)) (R x.2.1 x.2.2)
  have hF (R : ∀ i, Fin (r i) → MvPolynomial (α ⊕ γ i) ℤ) (x : Fin m × κ) (z : α → M) :
      eval z (F R x) = aeval (Sum.elim z (e x.2.1 x.1)) (R x.2.1 x.2.2) :=
    (aeval_sumElim (S := M) (T := M) (R x.2.1 x.2.2) (e x.2.1 x.1) z).symm
  have hdeg (R : ∀ i, Fin (r i) → MvPolynomial (α ⊕ γ i) ℤ) (x : Fin m × κ) :
      (F R x).totalDegree ≤ (R x.2.1 x.2.2).totalDegree := by
    refine (totalDegree_aeval_le (D := 1) _ ?_).trans (mul_one _).le
    rintro (i | j) -
    · simp
    · simp
  have hcount := V.valuation.ncard_range_pattern_le (F P) (F Q)
    (fun x => (hdeg P x).trans ((le_max_left _ _).trans (hd x.2)))
    (fun x => (hdeg Q x).trans ((le_max_right _ _).trans (hd x.2)))
  -- the tuples `a f` have different patterns
  let pat (z : α → M) : Set (Fin m × κ) :=
    {x | V.valuation (eval z (F P x)) ≤ V.valuation (eval z (F Q x))}
  have hpat {z z' : α → M} (hz : pat z = pat z') (i : ι) (l : Fin m) :
      (ψ i).Realize (Sum.elim z (e i l)) ↔ (ψ i).Realize (Sum.elim z' (e i l)) := by
    rw [h i M V, h i M V]
    refine iff_of_eq (congrArg (θ i) (Set.ext fun k => ?_))
    have := Set.ext_iff.1 hz (l, ⟨i, k⟩)
    simpa only [pat, Set.mem_ofPred_eq, hF] using this
  have hlt (f f' : ι → Fin m) (hf : pat (a f) = pat (a f')) (i : ι) : f' i ≤ f i := by
    by_contra! hi
    have h₁ := (ha f i).2 _ hi
    rw [hpat hf, (ha f' i).1] at h₁
    exact iff_not_self h₁
  have hinj : Function.Injective fun f : ι → Fin m => pat (a f) := fun f f' hf =>
    funext fun i => le_antisymm (hlt f' f hf.symm i) (hlt f f' hf i)
  have h₁ : m ^ Fintype.card ι ≤ (d * (m * Fintype.card κ) + n).choose n := by
    calc m ^ Fintype.card ι = Nat.card (ι → Fin m) := by simp
      _ = _ := (Set.ncard_range_of_injective hinj).symm
      _ ≤ (Set.range pat).ncard :=
        Set.ncard_le_ncard (Set.range_subset_iff.2 fun f => ⟨a f, rfl⟩) (Set.toFinite _)
      _ ≤ _ := hcount.trans_eq (by rw [Fintype.card_prod, Fintype.card_fin])
  -- this is too much
  have h₂ : m ^ (n + 1) ≤ m ^ Fintype.card ι := Nat.pow_le_pow_right hm₀ hι
  have h₃ : (d * (m * Fintype.card κ) + n).choose n ≤ (d * Fintype.card κ + n) ^ n * m ^ n := by
    refine (Nat.choose_le_pow _ _).trans ?_
    rw [← mul_pow, add_mul, mul_right_comm, mul_assoc d]
    exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right n hm₀) _) n
  have h₄ := (h₂.trans h₁).trans h₃
  rw [pow_succ'] at h₄
  exact (Nat.le_of_mul_le_mul_right h₄ (by positivity)).not_gt (hm ▸ Nat.lt_succ_self _)

end FirstOrder.Language
