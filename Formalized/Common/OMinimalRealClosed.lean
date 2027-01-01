module

public import Formalized.Common.DefinableOver
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IsLUB
import PaperLib.FieldTheory.IsRealClosed.Basic

/-!
# O-minimal expansions of ordered fields are real closed

Let `R` be an ordered field with an o-minimal structure in which the order, the addition and the
multiplication are definable, with parameters. Then `R` is a real closed field
(`IsOMinimal.isRealClosed_of_definable`). Indeed, let `p` be a polynomial with `p(a) ≤ 0 ≤ p(b)` and
`a ≤ b`. The set of all `x` in `[a, b]` with `p(x) ≤ 0` is definable, so it has a least upper bound
`c` in `R`, and `p(c) = 0` because polynomials are continuous. An ordered field in which polynomials
have the intermediate value property is real closed.

The theorem is due to A. Pillay and C. Steinhorn, *Definable sets in ordered structures I*, Trans.
Amer. Math. Soc. 295 (1986), 565–592.
-/

@[expose] public section

open Set Polynomial

namespace FirstOrder.Language.IsOMinimal

variable {L : Language} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [L.Structure R] [L.IsOMinimal R]

/-- An ordered field with an o-minimal structure in which the order, the addition and the
multiplication are definable is a real closed field. -/
theorem isRealClosed_of_definable
    (hlt : (univ : Set R).Definable L {z : Fin 2 → R | z 0 < z 1})
    (hadd : (univ : Set R).Definable L {z : Fin 3 → R | z 0 + z 1 = z 2})
    (hmul : (univ : Set R).Definable L {z : Fin 3 → R | z 0 * z 1 = z 2}) : IsRealClosed R := by
  let _ : TopologicalSpace R := Preorder.topology R
  have _ : OrderTopology R := ⟨rfl⟩
  have hc : ∀ a : R, a ∈ L.dcl R univ := fun a => (L.dcl R).le_closure _ (mem_univ a)
  -- the functions that are given by polynomials are definable
  have key : ∀ {op : R → R → R}, (univ : Set R).Definable L {z : Fin 3 → R | op (z 0) (z 1) = z 2} →
      ∀ {f g : R → R}, L.DefinableOver (univ : Set R) f → L.DefinableOver (univ : Set R) g →
        L.DefinableOver (univ : Set R) fun x => op (f x) (g x) := by
    intro op hop f g hf hg
    exact .of_graph ((definableOver_iff_definable.2 hop).comp
      (g := fun p : R × R => ![f p.1, g p.1, p.2]) (by fun_prop))
  have hp : ∀ p : R[X], L.DefinableOver (univ : Set R) fun x => p.eval x := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa using key hadd hp hq
    | monomial n a =>
      induction n with
      | zero => simpa using DefinableOver.const (X := R) (hc a)
      | succ n ih => simpa [pow_succ, ← mul_assoc] using key hmul ih DefinableOver.id
  have hle : L.DefinableOver (univ : Set R) fun x : R × R => x.1 ≤ x.2 := by
    simpa using ((definableOver_iff_definable.2 hlt).comp (g := fun x : R × R => ![x.2, x.1])
      (by fun_prop)).not
  refine IsRealClosed.of_intermediate_value fun p a b hab ha hb => ?_
  let S : Set R := {x | (a ≤ x ∧ x ≤ b) ∧ p.eval x ≤ 0}
  have hSc : IsClosed S :=
    (isClosed_Icc (a := a) (b := b)).inter (isClosed_le p.continuous continuous_const)
  have hne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha⟩
  -- the set of the upper bounds of `S` is definable, so it is a half line with an end point
  obtain ⟨c, hcS⟩ : ∃ c, IsLUB S c := by
    have hS : L.IsDefinableSetOver (univ : Set R) S :=
      ((hle.comp ((DefinableOver.const (hc a)).prodMk .id)).and
        (hle.comp (DefinableOver.id.prodMk (.const (hc b))))).and
          (hle.comp ((hp p).prodMk (.const (hc 0))))
    have hU : L.IsDefinableSetOver (univ : Set R) (upperBounds S) := by
      have h : L.DefinableOver (univ : Set R) fun z : R × R => z.2 ∈ S → z.2 ≤ z.1 :=
        (hS.comp .snd).imp (hle.comp (DefinableOver.snd.prodMk .fst))
      exact h.forall_elem
    have hne' : upperBounds S ≠ univ := fun h => by
      have h₁ : a - 1 ∈ upperBounds S := h ▸ mem_univ _
      linarith [h₁ (show a ∈ S from ⟨⟨le_rfl, hab⟩, ha⟩)]
    rcases (isDefinableSetOver_iff_definable₁.1 hU).isFiniteUnionOfPointsAndIntervals
      |>.exists_Ici_or_Ioi_of_isUpperSet ⟨b, fun x hx => hx.1.2⟩ hne'
        (fun _ _ hu h₁ _ hx => (h₁ hx).trans hu) with ⟨c, h | h⟩
    · exact ⟨c, h ▸ self_mem_Ici, fun u hu => (h ▸ hu : u ∈ Ici c)⟩
    · exfalso
      have h₁ : c ∉ upperBounds S := by simp [h]
      simp only [upperBounds, mem_ofPred_eq, not_forall, not_le] at h₁
      obtain ⟨x, hx, hcx⟩ := h₁
      obtain ⟨y, hcy, hyx⟩ := exists_between hcx
      have h₂ : y ∈ upperBounds S := h ▸ hcy
      exact (h₂ hx).not_gt hyx
  have h₀ := hSc.isLUB_mem hcS hne
  refine ⟨c, h₀.1, le_antisymm h₀.2 ?_⟩
  -- between `c` and `b` all values of the polynomial are positive
  rcases h₀.1.2.eq_or_lt with h | h
  · rwa [h]
  · have h₁ : closure (Ioo c b) ⊆ {x | 0 ≤ p.eval x} :=
      closure_minimal (fun x hx => not_lt.1 fun h₂ =>
        (hcS.1 ⟨⟨h₀.1.1.trans hx.1.le, hx.2.le⟩, h₂.le⟩).not_gt hx.1)
        (isClosed_le continuous_const p.continuous)
    exact h₁ (by rw [closure_Ioo h.ne]; exact ⟨le_rfl, h.le⟩)

/-- An o-minimal expansion of an ordered field is a real closed field. -/
theorem isRealClosed [L.IsOrdered] [L.OrderedStructure R] [DefinableField L R] : IsRealClosed R :=
  isRealClosed_of_definable (L := L)
    (definableOver_iff_definable.1 (by fun_prop :
      L.DefinableOver (univ : Set R) fun z : Fin 2 → R => z 0 < z 1))
    (definableOver_iff_definable.1 (by fun_prop :
      L.DefinableOver (univ : Set R) fun z : Fin 3 → R => z 0 + z 1 = z 2))
    (definableOver_iff_definable.1 (by fun_prop :
      L.DefinableOver (univ : Set R) fun z : Fin 3 → R => z 0 * z 1 = z 2))

end FirstOrder.Language.IsOMinimal
