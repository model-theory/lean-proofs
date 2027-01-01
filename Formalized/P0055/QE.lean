module

public import Formalized.P0055.Elimination

/-!
# P0055: formulas define Boolean combinations of comparisons

Every formula of the language `P0055.lang` defines a Boolean combination of comparisons in `ℚ²`
(`P0055.cmp_formula`). This is Proposition 4.4 of the paper.

The proof works for every structure on `ℚ²` in which the function symbols are interpreted by
rational linear forms and the relation symbols by Boolean combinations of comparisons
(`P0055.cmp_formula_of_symbols`). So it can also be used for the structure of the paper, where the
set of all `v` with `θ(v) < 1/2` is replaced by the cyclic order.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0055

variable {α : Type}

section Symbols

variable {L : Language.{u, v}} [L.Structure V]
  (hfun : ∀ (n : ℕ) (f : L.Functions n), (fun x : Fin n → V => funMap f x) ∈ Fm (Fin n))
  (hrel : ∀ (n : ℕ) (R : L.Relations n), Cmp fun x : Fin n → V => RelMap R x)

include hfun

/-- If the function symbols are interpreted by rational linear forms, then the terms are rational
linear forms. -/
theorem realize_mem_Fm_of_symbols (t : L.Term α) : (fun x : α → V => t.realize x) ∈ Fm α := by
  induction t with
  | var i => exact coord_mem_Fm i
  | func f ts ih => exact comp_mem_Fm (σ := fun x i => (ts i).realize x) ih (hfun _ f)

include hrel

/-- If the function symbols are interpreted by rational linear forms and the relation symbols by
Boolean combinations of comparisons, then every formula defines a Boolean combination of
comparisons. This version is for formulas with bound variables. -/
theorem cmp_boundedFormula_of_symbols {n : ℕ} (φ : L.BoundedFormula α n) :
    Cmp fun v : α ⊕ Fin n → V => φ.Realize (v ∘ Sum.inl) (v ∘ Sum.inr) := by
  induction φ with
  | falsum => exact SD.const False
  | equal t₁ t₂ =>
    refine (SD.of_sign (Or.inl (lam_mem_La (sub_mem (realize_mem_Fm_of_symbols hfun t₁)
      (realize_mem_Fm_of_symbols hfun t₂)))) fun σ => σ = 0).congr fun v => ?_
    rw [sign_eq_zero_iff, map_eq_zero_iff _ lam_injective]
    simp only [Pi.sub_apply, sub_eq_zero, BoundedFormula.Realize, Sum.elim_comp_inl_inr]
  | rel R ts =>
    refine ((hrel _ R).comp (σ := fun v i => (ts i).realize v)
      fun i => realize_mem_Fm_of_symbols hfun (ts i)).congr fun v => ?_
    simp only [BoundedFormula.Realize, Sum.elim_comp_inl_inr]
  | imp φ ψ hφ hψ => exact SD.imp hφ hψ
  | @all n φ ih =>
    -- the last variable becomes the variable that is eliminated
    let σ : ((α ⊕ Fin n) ⊕ Unit → V) → α ⊕ Fin (n + 1) → V := fun y =>
      Sum.elim (fun a => y (Sum.inl (Sum.inl a)))
        (Fin.snoc (fun j => y (Sum.inl (Sum.inr j))) (y (Sum.inr ())))
    have hσ (i) : (fun y => σ y i) ∈ Fm ((α ⊕ Fin n) ⊕ Unit) := by
      rcases i with a | i
      · exact coord_mem_Fm (Sum.inl (Sum.inl a))
      · induction i using Fin.lastCases with
        | last => simpa [σ] using coord_mem_Fm (Sum.inr ())
        | cast j => simpa [σ] using coord_mem_Fm (Sum.inl (Sum.inr j))
    refine (SD.not (Cmp.exists_elem (SD.not (ih.comp hσ)))).congr fun v => ?_
    simp only [not_exists, not_not]
    rfl

/-- **Quantifier elimination** for all structures in which the function symbols are interpreted by
rational linear forms and the relation symbols by Boolean combinations of comparisons: every formula
defines a Boolean combination of comparisons. -/
theorem cmp_formula_of_symbols (φ : L.Formula α) : Cmp fun v : α → V => φ.Realize v := by
  have hσ (i : α ⊕ Fin 0) : (fun y : α → V => (Sum.elim y default : α ⊕ Fin 0 → V) i) ∈ Fm α := by
    rcases i with a | i
    · exact coord_mem_Fm a
    · exact i.elim0
  exact ((cmp_boundedFormula_of_symbols hfun hrel φ).comp hσ).congr fun v =>
    iff_of_eq (congrArg _ (Subsingleton.elim _ _))

end Symbols

/-- The function symbols of the language `P0055.lang` are interpreted by linear forms. -/
theorem funMap_mem_Fm (n : ℕ) (f : lang.Functions n) :
    (fun x : Fin n → V => funMap f x) ∈ Fm (Fin n) := by
  cases f with
  | one => exact zero_mem _
  | inv => exact neg_mem (coord_mem_Fm 0)
  | mul => exact add_mem (coord_mem_Fm 0) (coord_mem_Fm 1)

/-- The relation symbols of the language `P0055.lang` are interpreted by comparisons. -/
theorem cmp_relMap (n : ℕ) (R : lang.Relations n) : Cmp fun x : Fin n → V => RelMap R x := by
  cases R with
  | lt => exact cmp_lt_of_mem_La (lam_mem_La (coord_mem_Fm 0)) (lam_mem_La (coord_mem_Fm 1))
  | half =>
    refine (cmp_lt_of_mem_Th (th_mem_Th (coord_mem_Fm (ι := Fin 1) 0))
      (Submodule.smul_mem _ (1 / 2 : ℚ) one_mem_Th)).congr fun v => ?_
    simp only [Pi.smul_apply, Pi.one_apply, Rat.smul_def, mul_one]
    push_cast
    rfl

/-- The terms of the language are linear forms. -/
theorem realize_mem_Fm (t : lang.Term α) : (fun x : α → V => t.realize x) ∈ Fm α :=
  realize_mem_Fm_of_symbols funMap_mem_Fm t

/-- Every formula of the language defines a Boolean combination of comparisons. This version is for
formulas with bound variables. -/
theorem cmp_boundedFormula {n : ℕ} (φ : lang.BoundedFormula α n) :
    Cmp fun v : α ⊕ Fin n → V => φ.Realize (v ∘ Sum.inl) (v ∘ Sum.inr) :=
  cmp_boundedFormula_of_symbols funMap_mem_Fm cmp_relMap φ

/-- **Quantifier elimination.** Every formula of the language defines a Boolean combination of
comparisons. -/
theorem cmp_formula (φ : lang.Formula α) : Cmp fun v : α → V => φ.Realize v :=
  cmp_formula_of_symbols funMap_mem_Fm cmp_relMap φ

end P0055
