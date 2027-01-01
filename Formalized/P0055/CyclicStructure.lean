module

public import Formalized.P0055.DpRank
import TauCeti.ModelTheory.Definability.Basic

/-!
# P0055: the structure with the cyclic order

The structure `M` of the paper is the group `ℚ²` with the linear order `λ(v) < λ(w)` and with the
cyclic order `C` of the circle. Its language `P0055.cycLang` has one symbol for the addition, one
for the linear order and one for the cyclic order. The structure `P0055.V` of the other files has
the set of all `v` with `θ(v) < 1/2` in place of `C`. By `Formalized.P0055.Cyclic`, each of the two
is definable from the other one and the group.

Both structures have the property `P0055.IsLineCircle`: the sets that are definable without
parameters are the Boolean combinations of comparisons (`P0055.isLineCircle_cycLang`,
`P0055.isLineCircle_lang`). So their theories are distal and have dp-rank `2`
(`P0055.isDistal_and_hasDpRank_cycLang`, `P0055.isDistal_and_hasDpRank_theory`). This is the first
part of Theorem 1.4 of the paper.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Set

namespace P0055

/-! ### The language with the half circle -/

/-- In the structure `P0055.V`, the sets that are definable without parameters are the Boolean
combinations of comparisons. -/
theorem isLineCircle_lang : IsLineCircle lang where
  definable_add := by
    refine empty_definable_iff.2 ⟨(mulT (.var 0) (.var 1)).equal (.var 2), ?_⟩
    ext x
    simp
  definable_lt := by
    refine empty_definable_iff.2 ⟨ltF (.var 0) (.var 1), ?_⟩
    ext x
    simp
  definable_half := by
    refine empty_definable_iff.2 ⟨halfF (.var 0), ?_⟩
    ext x
    simp
  cmp := cmp_formula

/-- **The theory of the structure `P0055.V` is distal and has dp-rank 2.** -/
theorem isDistal_and_hasDpRank_theory : theory.IsDistal ∧ theory.HasDpRank 2 :=
  ⟨isLineCircle_lang.isDistal, isLineCircle_lang.hasDpRank⟩

/-! ### The language with the cyclic order -/

/-- The homomorphism `λ(r, s) = r + s √2` from `ℚ²` to the real line. -/
noncomputable def toLine (v : ℚ × ℚ) : ℝ := v.1 + v.2 * √2

/-- The homomorphism `μ(r, s) = r √2 + s √3` from `ℚ²` to the real line. The point of the circle
`ℝ/ℤ` that belongs to `v` is `μ(v) + ℤ`. -/
noncomputable def toCircle (v : ℚ × ℚ) : ℝ := v.1 * √2 + v.2 * √3

/-- The function symbol of the language `P0055.cycLang`. -/
inductive CycFunc : ℕ → Type
  /-- The symbol for the addition. -/
  | add : CycFunc 2

/-- The relation symbols of the language `P0055.cycLang`. -/
inductive CycRel : ℕ → Type
  /-- The symbol for the linear order. -/
  | lt : CycRel 2
  /-- The symbol for the cyclic order. -/
  | cyc : CycRel 3

/-- The language of the structure of the paper: it has symbols for the addition, for the linear
order `<` and for the cyclic order `C`. -/
def cycLang : Language.{0, 0} := ⟨CycFunc, CycRel⟩

/-- The structure `M` of the paper: the set `ℚ²` with its addition, with the linear order
`λ(v) < λ(w)`, and with the cyclic order `C` that is pulled back from the circle `ℝ/ℤ` along the map
`v ↦ μ(v) + ℤ`. Here `sbtw p q r` says that the points `p`, `q` and `r` of the circle are distinct
and that one meets `q` before `r` on the way around the circle in the positive direction that starts
at `p`. -/
noncomputable instance cycStructure : cycLang.Structure (ℚ × ℚ) where
  funMap := fun {_} f => match f with
    | .add => fun v => v 0 + v 1
  RelMap := fun {_} R => match R with
    | .lt => fun v => toLine (v 0) < toLine (v 1)
    | .cyc => fun v =>
        haveI : Fact ((0 : ℝ) < 1) := ⟨Real.zero_lt_one⟩
        sbtw (toCircle (v 0) : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) (toCircle (v 1)) (toCircle (v 2))

theorem toLine_eq (v : V) : toLine v = lam v := (lam_apply v).symm

theorem toCircle_eq (v : V) : toCircle v = mu v := (mu_apply v).symm

section Symbols

variable {α : Type}

/-- The term `s + t`. -/
def addT (s t : cycLang.Term α) : cycLang.Term α := Functions.apply₂ (L := cycLang) CycFunc.add s t

@[simp]
theorem realize_addT (s t : cycLang.Term α) (v : α → V) :
    (addT s t).realize v = s.realize v + t.realize v :=
  Term.realize_functions_apply₂

/-- The formula `s < t`. -/
def ltC (s t : cycLang.Term α) : cycLang.Formula α :=
  Relations.formula₂ (L := cycLang) CycRel.lt s t

/-- The formula `C(r, s, t)`. -/
def cycF (r s t : cycLang.Term α) : cycLang.Formula α :=
  Relations.formula (L := cycLang) CycRel.cyc ![r, s, t]

@[simp]
theorem realize_ltC (s t : cycLang.Term α) (v : α → V) :
    (ltC s t).Realize v ↔ lam (s.realize v) < lam (t.realize v) := by
  rw [← toLine_eq, ← toLine_eq]
  exact Formula.realize_rel₂ (M := V)

@[simp]
theorem realize_cycF (r s t : cycLang.Term α) (v : α → V) :
    (cycF r s t).Realize v ↔ Cyc (r.realize v) (s.realize v) (t.realize v) := by
  rw [Cyc, ← toCircle_eq, ← toCircle_eq, ← toCircle_eq]
  exact Formula.realize_rel (M := V)

/-- The set of all tuples `v` such that `C(r(v), s(v), t(v))` holds is definable. -/
theorem definable_cyc_realize (r s t : cycLang.Term α) :
    (∅ : Set V).Definable cycLang {v | Cyc (r.realize v) (s.realize v) (t.realize v)} := by
  refine empty_definable_iff.2 ⟨cycF r s t, ?_⟩
  ext v
  simp

/-- The set of all tuples that satisfy an equation between terms is definable. -/
theorem definable_term_eq (s t : cycLang.Term α) :
    (∅ : Set V).Definable cycLang {v | s.realize v = t.realize v} := by
  refine empty_definable_iff.2 ⟨s.equal t, ?_⟩
  ext v
  simp [Formula.realize_equal]

end Symbols

/-- In the structure of the paper, the sets that are definable without parameters are the Boolean
combinations of comparisons. -/
theorem isLineCircle_cycLang : IsLineCircle cycLang where
  definable_add := by simpa using definable_term_eq (addT (.var 0) (.var 1)) (.var (2 : Fin 3))
  definable_lt := by
    refine empty_definable_iff.2 ⟨ltC (.var 0) (.var 1), ?_⟩
    ext x
    simp
  definable_half := by
    -- `x = 0` or `C(0, x, x + x)`, where `0` is the solution `z` of `z + z = z`
    have h₁ := definable_term_eq (addT (.var (0 : Fin 1)) (.var 0)) (.var 0)
    have h₂ := (definable_term_eq (addT (.var (.inr ())) (.var (.inr ())))
      (.var (Sum.inr () : Fin 1 ⊕ Unit))).inter
        (definable_cyc_realize (.var (.inr ())) (.var (.inl 0))
          (addT (.var (.inl 0)) (.var (.inl 0))))
    have h₃ := Definable.ofPred_exists
      (p := fun (x : Fin 1 → V) z => z + z = z ∧ Cyc z (x 0) (x 0 + x 0)) (by
        convert h₂ using 1
        ext v
        simp)
    convert h₁.union h₃ using 1
    ext x
    rw [mem_ofPred_eq, half_iff_cyc]
    simp
  cmp := cmp_formula_of_symbols
    (fun n f => by
      cases f with
      | add => exact add_mem (coord_mem_Fm 0) (coord_mem_Fm 1))
    fun n R => by
      cases R with
      | lt =>
        refine (cmp_lt_of_mem_La (lam_mem_La (coord_mem_Fm (ι := Fin 2) 0))
          (lam_mem_La (coord_mem_Fm 1))).congr fun x => ?_
        rw [← toLine_eq, ← toLine_eq]
        rfl
      | cyc =>
        have hth (i : Fin 3) := th_mem_Th (coord_mem_Fm i)
        have h (i j : Fin 3) : Cmp fun x : Fin 3 → V => th (x i) < th (x j) :=
          cmp_lt_of_mem_Th (hth i) (hth j)
        refine SD.congr (P := fun x : Fin 3 → V =>
          ¬ (¬ (th (x 0) < th (x 1) ∧ th (x 1) < th (x 2)) ∧
            ¬ (th (x 1) < th (x 2) ∧ th (x 2) < th (x 0)) ∧
              ¬ (th (x 2) < th (x 0) ∧ th (x 0) < th (x 1)))) ?_ fun x => ?_
        · exact (((h 0 1).and (h 1 2)).not.and (((h 1 2).and (h 2 0)).not.and
            ((h 2 0).and (h 0 1)).not)).not
        · have hx : RelMap (L := cycLang) CycRel.cyc x ↔ Cyc (x 0) (x 1) (x 2) := by
            rw [Cyc, ← toCircle_eq, ← toCircle_eq, ← toCircle_eq]
            rfl
          refine Iff.trans ?_ (hx.trans cyc_iff).symm
          tauto

/-- **The theory of the structure of the paper is distal and has dp-rank 2.** -/
theorem isDistal_and_hasDpRank_cycLang :
    (cycLang.completeTheory V).IsDistal ∧ (cycLang.completeTheory V).HasDpRank 2 :=
  ⟨isLineCircle_cycLang.isDistal, isLineCircle_cycLang.hasDpRank⟩

end P0055
