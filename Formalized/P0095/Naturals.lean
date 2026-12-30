module

public import Formalized.P0095.Defs
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.LinearCombination

/-!
# P0095: the cutting theorem and the natural numbers

Let `K` be a minimal field of characteristic zero. We derive from the cutting theorem
(`P0095.CutStatement`) that the quantifier "for all but finitely many" commutes with itself in `K`.

* `P0095.def_natCast_of_cut`: if a uniformly definable family of finite subsets of `K` is cofinal,
  that is, if every finite subset of `K` is contained in a member of the family, then the set of
  natural numbers is definable in `K`. This is proved for families with one parameter. The general
  theorem is in `Formalized.P0095.Arithmetic`.
* `P0095.not_def_natCast`: the set of natural numbers is not definable in a minimal field of
  characteristic zero.
* `P0095.symm_of_cut`: the quantifier commutes with itself. Otherwise there is a cofinal family as
  above.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Filter

universe u

namespace P0095

variable {K : Type u} [Field K] [CompatibleRing K]

/-- Let `S y`, for the elements `y` that satisfy `I`, be a definable family of finite subsets of `K`
such that every finite subset of `K` is contained in a member of the family. If the cutting theorem
holds for `K`, then the set of natural numbers is definable in `K`. -/
theorem def_natCast_of_cut [CharZero K] (hcut : CutStatement K) {I : K → Prop} {S : K → K → Prop}
    (hI : Def {v : Unit → K | I (v ())}) (hS : Def {v : Fin 2 → K | S (v 0) (v 1)})
    (hfin : ∀ y, I y → {x | S y x}.Finite) (hcof : ∀ F : Finset K, ∃ y, I y ∧ ∀ x ∈ F, S y x) :
    Def {v : Unit → K | v () ∈ Set.range (Nat.cast : ℕ → K)} := by
  classical
  -- The set of all `x` in `S y` that a fractional linear transformation maps into `S y'`. By the
  -- cutting theorem, every finite subset of `K` has this form.
  let X (y y' a b c d x : K) : Prop :=
    S y x ∧ c * x + d ≠ 0 ∧ ∃ w, w * (c * x + d) = a * x + b ∧ S y' w
  have key (m : K) : m ∈ Set.range (Nat.cast : ℕ → K) ↔ ∃ y y' a b c d, I y ∧ I y' ∧
      X y y' a b c d 0 ∧ ∀ x, X y y' a b c d x → x = m ∨ X y y' a b c d (x + 1) := by
    constructor
    · rintro ⟨m, rfl⟩
      let A : Finset K := (Finset.range (m + 1)).image Nat.cast
      obtain ⟨y, hy, hA⟩ := hcof A
      obtain ⟨D, ⟨y', hy', hD⟩, a, b, c, d, -, hpole, hiff⟩ :=
        hcut {D | ∃ y, I y ∧ ∀ x, x ∈ D ↔ S y x} (fun F => by
          obtain ⟨y, hy, hF⟩ := hcof F
          exact ⟨(hfin y hy).toFinset, ⟨y, hy, by simp⟩, fun x hx => by simpa using hF x hx⟩)
          A (hfin y hy).toFinset fun x hx => by simpa using hA x hx
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hpole hiff
      have hX (x : K) : X y y' a b c d x ↔ x ∈ A := by
        constructor
        · rintro ⟨hx, hx', w, hw, hw'⟩
          rwa [hiff x hx, ← (eq_div_iff hx').2 hw, hD]
        · intro hx
          refine ⟨hA x hx, hpole x (hA x hx), _, div_mul_cancel₀ _ (hpole x (hA x hx)), ?_⟩
          rwa [← hD, ← hiff x (hA x hx)]
      refine ⟨y, y', a, b, c, d, hy, hy', (hX _).2 ?_, fun x hx => ?_⟩
      · exact Finset.mem_image.2 ⟨0, by simp, by simp⟩
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ((hX _).1 hx)
        rcases (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).eq_or_lt with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ((hX _).2 (Finset.mem_image.2 ⟨k + 1, by simpa using hlt, by simp⟩))
    · rintro ⟨y, y', a, b, c, d, hy, -, h0, hstep⟩
      by_contra hm
      have hall (n : ℕ) : X y y' a b c d n := by
        induction n with
        | zero => simpa using h0
        | succ n ih => simpa using (hstep _ ih).resolve_left fun h => hm ⟨n, h⟩
      refine Set.infinite_range_of_injective (Nat.cast_injective (R := K))
        ((hfin y hy).subset ?_)
      rintro _ ⟨n, rfl⟩
      exact (hall n).1
  simp only [key, X]
  def_tac [hS, hI]

/-- The set of natural numbers is not definable in a minimal field of characteristic zero, because
this set and its complement are infinite. -/
theorem not_def_natCast [CharZero K] (h : Language.ring.IsMinimal K) :
    ¬Def {v : Unit → K | v () ∈ Set.range (Nat.cast : ℕ → K)} := by
  intro hN
  rcases eventually_or_finite h hN with hfin | hfin
  · refine Set.infinite_range_of_injective (f := fun n : ℕ => -((n : K) + 1))
      (fun m n hmn => by simpa using hmn) (hfin.subset ?_)
    rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
    have h1 : ((m + n + 1 : ℕ) : K) = 0 := by push_cast; linear_combination hm
    exact absurd h1 (Nat.cast_ne_zero.2 (by omega))
  · exact Set.infinite_range_of_injective (Nat.cast_injective (R := K)) hfin

/-- If the cutting theorem holds for a minimal field `K` of characteristic zero, then the quantifier
"for all but finitely many" commutes with itself in `K`. -/
theorem symm_of_cut [CharZero K] (h : Language.ring.IsMinimal K) (hcut : CutStatement K) :
    Symm K := by
  intro R hR h₁
  by_contra h₂
  have hT : Def {v : Unit → K | ∀ᶠ x in cofinite, R x (v ())} := by def_tac [hR]
  have hev : ∀ᶠ y in cofinite, ¬∀ᶠ x in cofinite, R x y := (not_eventually_iff h hT).1 h₂
  -- For all but finitely many `y`, only finitely many `x` satisfy `R x y`. We add the finitely many
  -- `x` for which `R x y` does not hold for all but finitely many `y`.
  refine not_def_natCast h (def_natCast_of_cut hcut (I := fun y => ¬∀ᶠ x in cofinite, R x y)
    (S := fun y x => (¬∀ᶠ y' in cofinite, R x y') ∨ R x y) (def_not hT) (by def_tac [hR])
    (fun y hy => ?_) fun F => ?_)
  · exact Set.Finite.union h₁ ((eventually_or_finite h (by def_tac [hR])).resolve_left hy)
  · have := h.infinite
    have hF : ∀ᶠ y in cofinite, ∀ x ∈ F, (¬∀ᶠ y' in cofinite, R x y') ∨ R x y := by
      rw [eventually_all_finset]
      intro x _
      by_cases hx : ∀ᶠ y' in cofinite, R x y'
      · exact hx.mono fun y hy => Or.inr hy
      · exact Eventually.of_forall fun y => Or.inl hx
    exact (hev.and hF).exists

end P0095
