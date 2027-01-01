module

public import Formalized.Common.Forking
public import Formalized.P0059.Theory

/-!
# The example has the tree property of the second kind

The theory `P0059.theory` has the tree property of the second kind (TP₂), and so it is not simple.
The formula `φ(x; p, y)` says that `x` and `y` are in one component of the chart of `p` and have the
colour `0` of precision `0` there.

Every family of frames embeds into the family of a model (`P0059.Family.exists_model_embeds`), so it
suffices to find an array for `φ` in one family. We take the set of all functions `ℕ → ℕ`, without
arrows and with all positions and colours equal to `0`. Two functions `f` and `g` are in one
component of the chart of `p` if `f (p 0) = g (p 0)`. If the numbers `i` and `j` also stand for the
constant functions, then `φ(x; i, j)` says in this family that `x i = j`. So no `x` satisfies two of
the formulas `φ(x; i, 0), φ(x; i, 1), …`, but every function `f` satisfies all formulas
`φ(x; i, f i)`.
-/

@[expose] public noncomputable section

namespace P0059

open FirstOrder Language Rounded

/-- A family of frames on the set of all functions `ℕ → ℕ`: without arrows, and with all positions
and colours equal to `0`. Two functions are in one component of the chart of `p` if they have the
same value at the place `p 0`. -/
def Family.coordinates : Family line (ℕ → ℕ) where
  mv _ f := f
  chart p :=
    { mv _ f := f
      comp f g := f (p 0) = g (p 0)
      pos _ := 0
      col _ _ _ := 0
      comp_equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
      comp_of_conn := False.elim
      acyclic _ _ _ _ := rfl
      index_inj _ _ _ _ h := (h rfl).elim
      col_self _ _ := rfl
      col_symm _ _ _ _ := neg_zero.symm
      err k _ _ _ _ _ _ := by simpa using (rad_pos k).le
      err_arrow _ _ _ _ h := (h rfl).elim
      pair _ _ _ _ _ _ _ h := (h rfl).elim }
  chart_mv _ := rfl

/-- **The theory has the tree property of the second kind.** This is witnessed by the formula
`φ(x; p, y)` which says that `x` and `y` are in one component of the chart of `p` and have the
colour `0` of precision `0` there. -/
theorem hasTreePropertyTwo_theory : theory.HasTreePropertyTwo
    (Family.colourFormula (R := line) 0 0 (.var (.inr 0)) (.var (.inl 0)) (.var (.inr 1)) :
      (lang line).Formula (Fin 1 ⊕ Fin 2)) := by
  obtain ⟨M, _, _, _, E, e, hE, he⟩ := Family.coordinates.exists_model_embeds
  refine ⟨M, inferInstance, inferInstance, inferInstance, 2,
    fun i j => ![e fun _ => i, e fun _ => j], fun i J hJ => ?_, fun f m => ⟨fun _ => e f, ?_⟩⟩
  · rintro ⟨a, ha⟩
    obtain ⟨j, l, hjl, rfl⟩ := Finset.card_eq_two.1 hJ
    have hj := ((hE.realize_colour _ _ _ _).1 (ha j (by simp))).1
    have hl := ((hE.realize_colour _ _ _ _).1 (ha l (by simp))).1
    exact hjl (((he.chart _).comp _ _).1
      ((E.chart _).comp_equiv.trans ((E.chart _).comp_equiv.symm hj) hl))
  · exact fun i _ => (hE.realize_colour _ _ _ _).2
      ⟨((he.chart _).comp _ _).2 rfl, (he.chart _).col 0 _ _ rfl⟩

/-- The theory is not NTP₂. -/
theorem not_isNTP2_theory : ¬theory.IsNTP2 := fun h => h 1 2 _ hasTreePropertyTwo_theory

/-- The theory is not simple. -/
theorem not_isSimple_theory : ¬theory.IsSimple := fun h => not_isNTP2_theory h.isNTP2

end P0059
