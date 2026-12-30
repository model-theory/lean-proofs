module

public import Formalized.P0128.Language
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.CharP.Two

/-!
# P0128: twelve axioms for the case of two forms over the field with two elements

For the field with two elements and two forms the theory `P0128.theory 2 2` is axiomatized by twelve
short sentences, the elements of the set `P0128.twelveAxioms`. With `R₁(x, y)` for `B₁(x, y) = 1`
and `R₂(x, y)` for `B₂(x, y) = 1` they say the following.

* `x + (y + z) = (x + y) + z`, `x + y = y + x`, `x + 0 = x`, `x + x = 0`, and some `x` is not `0`.
* For `i = 1, 2`: `¬ Rᵢ(x, x)`; `Rᵢ(x, y) → Rᵢ(y, x)`; and `Rᵢ(x, y + z)` holds if and only if
  exactly one of `Rᵢ(x, y)` and `Rᵢ(x, z)` holds.
* If `a ≠ 0` or `b ≠ 0`, then there is an `x` such that exactly one of `R₁(x, a)` and `R₂(x, b)`
  holds.

The theorem `P0128.model_twelveAxioms_iff` shows that they have the same models as the theory
`P0128.theory 2 2`.
-/

@[expose] public section

namespace P0128

open FirstOrder Language Structure

/-- **The twelve axioms** for two alternating forms over the field with two elements. The formula
`rel 0 s t` is `R₁(s, t)`, and `rel 1 s t` is `R₂(s, t)`. The formula `∼(φ ⇔ ψ)` says that exactly
one of `φ` and `ψ` is true. -/
def twelveAxioms : (lang 2).Theory :=
  { ∀' ∀' ∀' ((&0 + (&1 + &2)) =' ((&0 + &1) + &2)),
    ∀' ∀' ((&0 + &1) =' (&1 + &0)),
    ∀' ((&0 + 0) =' &0),
    ∀' ((&0 + &0) =' 0),
    ∃' ∼(&0 =' 0),
    ∀' ∼(rel 0 &0 &0),
    ∀' ∼(rel 1 &0 &0),
    ∀' ∀' (rel 0 &0 &1 ⟹ rel 0 &1 &0),
    ∀' ∀' (rel 1 &0 &1 ⟹ rel 1 &1 &0),
    ∀' ∀' ∀' (rel 0 &0 (&1 + &2) ⇔ ∼(rel 0 &0 &1 ⇔ rel 0 &0 &2)),
    ∀' ∀' ∀' (rel 1 &0 (&1 + &2) ⇔ ∼(rel 1 &0 &1 ⇔ rel 1 &0 &2)),
    ∀' ∀' ((∼(&0 =' 0) ⊔ ∼(&1 =' 0)) ⟹ ∃' ∼(rel 0 &2 &0 ⇔ rel 1 &2 &1)) }

/-- What the twelve axioms say. -/
private theorem Interprets.model_twelveAxioms_iff {M : Type*} [Zero M] [Add M]
    [(lang 2).Structure M] {R : Fin 2 → M → M → Prop} (h : Interprets M R) :
    M ⊨ twelveAxioms ↔
      ((∀ x y z : M, x + (y + z) = x + y + z) ∧ (∀ x y : M, x + y = y + x) ∧
        (∀ x : M, x + 0 = x) ∧ (∀ x : M, x + x = 0) ∧ ∃ x : M, x ≠ 0) ∧
      (∀ i, (∀ x, ¬ R i x x) ∧ (∀ x y, R i x y → R i y x) ∧
        ∀ x y z, R i x (y + z) ↔ ¬ (R i x y ↔ R i x z)) ∧
      ∀ a b : M, a ≠ 0 ∨ b ≠ 0 → ∃ x, ¬ (R 0 x a ↔ R 1 x b) := by
  simp only [twelveAxioms, Theory.model_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, Fin.forall_fin_two]
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_not, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    h.realize_zero, h.realize_add, h.realize_rel]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ =>
      ⟨⟨h1, h2, h3, h4, h5⟩, ⟨⟨h6, h8, h10⟩, h7, h9, h11⟩, h12⟩,
    fun ⟨⟨h1, h2, h3, h4, h5⟩, ⟨⟨h6, h8, h10⟩, h7, h9, h11⟩, h12⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

private theorem eq_one_iff_of_two {a b c : ZMod 2} : a = b + c ↔ (a = 1 ↔ ¬ (b = 1 ↔ c = 1)) := by
  revert a b c; decide

private theorem add_ne_zero_iff_of_two {a b : ZMod 2} : a + b ≠ 0 ↔ ¬ (a = 1 ↔ b = 1) := by
  revert a b; decide

/-- **The twelve axioms** have the same models as the theory `P0128.theory p n` for `p = 2` and
`n = 2`. -/
theorem model_twelveAxioms_iff {M : Type*} [(lang 2).Structure M] :
    M ⊨ twelveAxioms ↔ M ⊨ theory 2 2 := by
  classical
  rw [model_theory_iff]
  constructor
  · intro hM
    obtain ⟨_, _, R, hI⟩ := exists_interprets (n := 2) M
    obtain ⟨⟨h1, h2, h3, h4, z, hz⟩, h5, h6⟩ := hI.model_twelveAxioms_iff.1 hM
    let _ : Neg M := ⟨id⟩
    let _ : AddCommGroup M :=
      { AddGroup.ofLeftAxioms (G := M) (fun x y z => (h1 x y z).symm)
          (fun x => (h2 _ _).trans (h3 x)) (fun x => h4 x) with
        add_comm := h2 }
    let _ : Module (ZMod 2) M := AddCommGroup.zmodModule fun x => (two_nsmul x).trans (h4 x)
    let f : Fin 2 → M → M → ZMod 2 := fun i x y => if R i x y then 1 else 0
    have hf : ∀ i x y, f i x y = 1 ↔ R i x y := fun i x y => by simp [f]
    have hf₂ : ∀ i x y z, f i x (y + z) = f i x y + f i x z := fun i x y z => by
      rw [eq_one_iff_of_two, hf, hf, hf]
      exact (h5 i).2.2 x y z
    have hsymm : ∀ i x y, f i x y = f i y x := fun i x y => by
      simp only [f, show R i x y ↔ R i y x from ⟨(h5 i).2.1 x y, (h5 i).2.1 y x⟩]
    have hf₁ : ∀ i x y z, f i (x + y) z = f i x z + f i y z := fun i x y z => by
      rw [hsymm i _ z, hsymm i _ z, hsymm i _ z, hf₂]
    refine ⟨inferInstance, inferInstance,
      ⟨fun i => bilin (f i) (hf₁ i) (hf₂ i), fun i x => ?_⟩,
      ⟨hI.funMap_zero, hI.funMap_add, fun i x => (hI.relMap_form i x).trans (hf i _ _).symm⟩,
      ⟨z, 0, hz⟩, fun a ha => ?_⟩
    · change f i x x = 0
      simp [f, (h5 i).1 x]
    · obtain ⟨x, hx⟩ := h6 (a 0) (a 1) (by
        by_contra! h
        exact ha (funext (Fin.forall_fin_two.2 h)))
      refine ⟨x, ?_⟩
      rw [Fin.sum_univ_two, add_ne_zero_iff_of_two]
      change ¬ (f 0 x (a 0) = 1 ↔ f 1 x (a 1) = 1)
      rwa [hf, hf]
  · rintro ⟨_, _, F, hF, _, hS⟩
    refine hF.model_twelveAxioms_iff.2 ⟨⟨fun x y z => (add_assoc x y z).symm, add_comm, add_zero,
      ZModModule.add_self, exists_ne 0⟩, fun i => ⟨fun x => ?_, fun x y h => ?_, fun x y z => ?_⟩,
      fun a b hab => ?_⟩
    · rw [F.alt]
      exact zero_ne_one
    · rw [F.swap, h]
      decide
    · exact eq_one_iff_of_two.1 (map_add _ _ _)
    · obtain ⟨x, hx⟩ := hS ![a, b] (by
        rintro h
        exact hab.elim (fun h' => h' (congrFun h 0)) fun h' => h' (congrFun h 1))
      rw [Fin.sum_univ_two, add_ne_zero_iff_of_two] at hx
      exact ⟨x, hx⟩

end P0128
