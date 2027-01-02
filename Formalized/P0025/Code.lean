module

public import Formalized.P0025.Cert
public import Mathlib.Computability.Halting
import Formalized.P0025.Chain
import PaperLib.NumberTheory.Diophantine.DPRM
import TauCeti.Computability.Enumeration.Domain
import TauCeti.Computability.Primrec.Bitwise

/-!
# P0025: codes for recursively enumerable sets

`P0025.exists_code_of_rePred`: for every recursively enumerable set `A` there is a bounded
Diophantine relation `Θ` such that every large number `x` has a code `c` with `Θ x c`, and every
fixed binary digit of `c` tells whether its index is in `A`, provided that `x` is large enough.

Let `A` be the domain of a partial recursive function with the program `e`. A number `c` codes the
*stage* `k` of the enumeration of `A` if its binary digits with the indices `p < k` tell for which
of these `p` the computation of `e` with the input `p` halts within the bound `k`, and if the digit
with the index `k` is the leading digit of `c` (`P0025.IsStage`). Here the bound is meant in the
sense of Mathlib's function `Nat.Partrec.Code.evaln`, which restricts the numbers that occur in the
computation. This relation between `k` and `c` is computable. So, by the theorem of Matiyasevich,
Robinson, Davis and Putnam, there is a polynomial `Q` with integer coefficients such that `c` codes
the stage `k` if and only if `Q(k, y) = 0` for a tuple `y` of natural numbers whose first component
is `c`.

But we have no bound for `y` in terms of `k`. Therefore we do not fix the stage. Given `x`, we take
a number `m` that is about the iterated logarithm of `x`. For some `k` the equation `Q(k, y) = 0`
has a solution whose components are at most `m`, and the equation `Q(k + 1, y) = 0` has none: there
is such a solution for `k = 0` if `m` is large, and there is none for `k = m`, because `k < c`. Now
`Θ x c` says that `c` is the first component of such a solution `y` for a number `k` of this kind.
That there is no solution for `k + 1` is expressed by a certificate (`P0025.exists_noZeroCert`),
which is bounded by `x`. For every fixed number `S`, the equations with `k ≤ S` have solutions that
do not depend on `x`. So `k` is larger than `S` if `x` is large.
-/

@[expose] public section

namespace P0025

open Nat.Partrec (Code)
open Nat.Partrec.Code

/-! ### The stages of an enumeration -/

/-- The number `c` codes the stage `k` of the enumeration of the domain of `e`: the digit `k` is the
leading binary digit of `c`, and for `p < k` the digit `p` is `1` if and only if the computation of
`e` with the input `p` halts within the bound `k`, in the sense of `Nat.Partrec.Code.evaln`. -/
def IsStage (e : Code) (k c : ℕ) : Prop :=
  c < 2 ^ (k + 1) ∧ c.testBit k = true ∧ ∀ p < k, c.testBit p = (evaln k e p).isSome

/-- Every stage has a code. -/
theorem exists_isStage (e : Code) (k : ℕ) : ∃ c, IsStage e k c := by
  refine ⟨Nat.ofBits fun i : Fin (k + 1) => decide (i.1 = k) || (evaln k e i).isSome,
    Nat.ofBits_lt_two_pow _, ?_, fun p hp => ?_⟩
  · rw [Nat.testBit_ofBits_lt _ _ (Nat.lt_succ_self k)]
    simp
  · rw [Nat.testBit_ofBits_lt _ _ (Nat.lt_succ_of_lt hp)]
    simp [hp.ne]

/-- The code of a stage is larger than the number of the stage. -/
theorem IsStage.lt {e : Code} {k c : ℕ} (h : IsStage e k c) : k < c :=
  Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit h.2.1)

/-- Every fixed binary digit is correct from some stage on. -/
theorem exists_forall_isStage_testBit (e : Code) (p : ℕ) :
    ∃ s, ∀ k c, s ≤ k → IsStage e k c → (c.testBit p = true ↔ (e.eval p).Dom) := by
  by_cases hp : (e.eval p).Dom
  · obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hp
    obtain ⟨s, hs⟩ := evaln_complete.1 hx
    refine ⟨max s (p + 1), fun k c hk hc => iff_of_true ?_ hp⟩
    rw [hc.2.2 p (by omega), Option.isSome_iff_exists]
    exact ⟨x, evaln_mono (le_of_max_le_left hk) hs⟩
  · refine ⟨p + 1, fun k c hk hc => iff_of_false (fun h => hp ?_) hp⟩
    rw [hc.2.2 p hk, Option.isSome_iff_exists] at h
    obtain ⟨x, hx⟩ := h
    exact Part.dom_iff_mem.2 ⟨x, evaln_sound hx⟩

/-- The relation between the number of a stage and its code is primitive recursive. -/
theorem primrec_isStage (e : Code) : PrimrecPred fun q : ℕ × ℕ => IsStage e q.1 q.2 := by
  have h₁ : PrimrecPred fun q : ℕ × ℕ => q.2 < 2 ^ (q.1 + 1) :=
    Primrec.nat_lt.comp Primrec.snd
      (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.succ.comp Primrec.fst))
  have h₂ : PrimrecPred fun q : ℕ × ℕ => q.2.testBit q.1 = true :=
    Primrec.eq.comp (Primrec.nat_testBit.comp Primrec.snd Primrec.fst) (Primrec.const true)
  have h₃ : PrimrecRel fun (p : ℕ) (q : ℕ × ℕ) => q.2.testBit p = (evaln q.1 e p).isSome :=
    Primrec.eq.comp (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
      (Primrec.option_isSome.comp (primrec_evaln.comp
        (((Primrec.fst.comp Primrec.snd).pair (Primrec.const e)).pair Primrec.fst)))
  refine h₁.and (h₂.and ((h₃.forall_mem_list.comp (Primrec.list_range.comp Primrec.fst)
    Primrec.id).of_eq fun q => ?_))
  simp only [List.mem_range, id]

/-- By the theorem of Matiyasevich, Robinson, Davis and Putnam, the stages of an enumeration are
given by a Diophantine equation. -/
theorem exists_stagePoly (e : Code) : ∃ (r : ℕ) (Q : MvPolynomial (Option (Fin (r + 1))) ℤ),
    ∀ k c, IsStage e k c ↔ ∃ y : Fin (r + 1) → ℕ, y 0 = c ∧ evalAt Q k y = 0 := by
  have hre : REPred (· ∈ {v : Fin 2 → ℕ | IsStage e (v 0) (v 1)}) :=
    ((primrec_isStage e).comp ((Primrec.fin_app.comp Primrec.id (Primrec.const 0)).pair
      (Primrec.fin_app.comp Primrec.id (Primrec.const 1)))).computablePred.to_re
  obtain ⟨r, P, hP⟩ :=
    MvPolynomial.isNatDiophantine_iff.1 (MvPolynomial.isNatDiophantine_of_rePred hre)
  let Q := MvPolynomial.rename (Sum.elim ![none, some 0] fun j : Fin r => some j.succ) P
  have hQ : ∀ (k : ℕ) (y : Fin (r + 1) → ℕ), evalAt Q k y = MvPolynomial.eval
      (Sum.elim (fun i => ((![k, y 0] i : ℕ) : ℤ)) fun j => ((Fin.tail y j : ℕ) : ℤ)) P := by
    intro k y
    rw [evalAt, MvPolynomial.eval_rename]
    refine congrArg (MvPolynomial.eval · P) (funext fun i => ?_)
    rcases i with i | j
    · fin_cases i <;> rfl
    · rfl
  refine ⟨r, Q, fun k c => (hP ![k, c]).trans ⟨fun ⟨w, hw⟩ => ⟨Fin.cons c w, rfl, ?_⟩, ?_⟩⟩
  · rw [hQ]
    exact hw
  · rintro ⟨y, rfl, hy⟩
    exact ⟨Fin.tail y, (hQ k y).symm.trans hy⟩

/-! ### The relation `Θ` -/

/-- The equation `Q(k, y) = 0`, where `k` and the components of `y` are variables, is a bounded
Diophantine relation. -/
theorem bdioph_evalAt {α : Type} [Fintype α] {r : ℕ} (Q : MvPolynomial (Option (Fin r)) ℤ) (i : α)
    (f : Fin r → α) : BDioph {v : α → ℕ | evalAt Q (v i) (fun j => v (f j)) = 0} := by
  obtain ⟨p, hp⟩ := exists_poly_eval (MvPolynomial.rename (fun o : Option (Fin r) => o.elim i f) Q)
  refine (BDioph.eq_zero p).congr fun v => Eq.congr_left ((hp v).trans ?_)
  rw [MvPolynomial.eval_rename, evalAt]
  exact congrArg (MvPolynomial.eval · Q) (funext fun | none => rfl | some _ => rfl)

/-- **Codes for recursively enumerable sets.** For every recursively enumerable set `A` there is a
bounded Diophantine relation `Θ` with the following properties. Every large number `x` has a code
`c` with `Θ x c`. For every `p`, the binary digit of `c` with the index `p` tells whether `p ∈ A`,
if `x` is larger than a bound `g`, which depends on `p`. Moreover, `c` is small in comparison with
`x`: a tower of exponentials over `c` whose height `s` is given in advance is at most `x`. -/
theorem exists_code_of_rePred {A : Set ℕ} (hA : REPred (· ∈ A)) (s : ℕ) :
    ∃ (Θ : ℕ → ℕ → Prop) (X₀ : ℕ), BDioph {v : Fin 2 → ℕ | Θ (v 0) (v 1)} ∧
      (∀ x c, Θ x c → tower s (c + s) ≤ x) ∧ (∀ x, X₀ ≤ x → ∃ c, Θ x c) ∧
      ∀ p, ∃ g, ∀ x c, g ≤ x → Θ x c → (c.testBit p = true ↔ p ∈ A) := by
  obtain ⟨e, he⟩ := TauCeti.Enumeration.rePred_iff_exists_code.1 hA
  obtain ⟨r, Q, hQ⟩ := exists_stagePoly e
  obtain ⟨Cert, s₁, hC, hC₁, hC₂⟩ := exists_noZeroCert Q
  obtain ⟨L, X₁, s₂, hL, hL₁, hL₂⟩ := exists_iterLog (s + s₁ + 2)
  -- a solution for the stage `k` is larger than `k`
  have hlt : ∀ k y, evalAt Q k y = 0 → k < y 0 := fun k y hy => ((hQ k _).2 ⟨y, rfl, hy⟩).lt
  have hsol : ∀ k, ∃ y, evalAt Q k y = 0 := fun k => by
    obtain ⟨c, hc⟩ := exists_isStage e k
    obtain ⟨y, -, hy⟩ := (hQ k c).1 hc
    exact ⟨y, hy⟩
  obtain ⟨y₀, hy₀⟩ := hsol 0
  -- the number `m` with `L x m` is large if `x` is large
  have hlarge : ∀ M x m, tower s₂ (M + s₂) < x → L x m → M ≤ m := fun M x m hx hm => by
    by_contra h
    exact hx.not_ge ((hL₂ x m hm).2.trans (tower_mono (by omega)))
  -- towers over linear functions of `m` are below `x`
  have hbound : ∀ x m t, L x m → t ≤ s + s₁ → t ≤ m → tower t (2 * m + t) ≤ x := by
    intro x m t hm ht htm
    have h₁ : 2 * m + t ≤ tower 2 m := by
      have h₂ := two_mul_le_two_pow m
      have h₃ := two_mul_le_two_pow (2 ^ m)
      change _ ≤ 2 ^ 2 ^ m
      omega
    calc tower t (2 * m + t) ≤ tower t (tower 2 m) := tower_mono h₁
      _ = tower (t + 2) m := tower_tower _ _ _
      _ ≤ tower (s + s₁ + 2) m := tower_le_tower (by omega) m
      _ ≤ x := (hL₂ x m hm).1
  refine ⟨fun x c => ∃ (m k : ℕ) (y : Fin (r + 1) → ℕ), L x m ∧ s + s₁ ≤ m ∧ (∀ j, y j ≤ m) ∧
    evalAt Q k y = 0 ∧ y 0 = c ∧ Cert x m (k + 1),
    X₁ + tower s₂ (s + s₁ + ∑ j, y₀ j + s₂) + 1, ?_, ?_, ?_, ?_⟩
  · -- the relation is bounded Diophantine
    have h : BDioph {v : Fin 2 → ℕ | ∃ u : Fin 3 ⊕ Fin (r + 1) → ℕ,
        L (v 0) (u (.inl 0)) ∧ s + s₁ ≤ u (.inl 0) ∧ (∀ j, u (.inr j) ≤ u (.inl 0)) ∧
        evalAt Q (u (.inl 1)) (fun j => u (.inr j)) = 0 ∧ u (.inr 0) = v 1 ∧
        u (.inl 2) = u (.inl 1) + 1 ∧ Cert (v 0) (u (.inl 0)) (u (.inl 2))} := by
      refine BDioph.exists (R := fun (v : Fin 2 → ℕ) (u : Fin 3 ⊕ Fin (r + 1) → ℕ) =>
        L (v 0) (u (.inl 0)) ∧ s + s₁ ≤ u (.inl 0) ∧ (∀ j, u (.inr j) ≤ u (.inl 0)) ∧
        evalAt Q (u (.inl 1)) (fun j => u (.inr j)) = 0 ∧ u (.inr 0) = v 1 ∧
        u (.inl 2) = u (.inl 1) + 1 ∧ Cert (v 0) (u (.inl 0)) (u (.inl 2))) ?_ 1 1
        fun v u hu => ⟨u, ?_, hu⟩
      · have h₁ := hL.reindex (γ := Fin 2 ⊕ (Fin 3 ⊕ Fin (r + 1))) ![.inl 0, .inr (.inl 0)]
        have h₂ := hC.reindex (γ := Fin 2 ⊕ (Fin 3 ⊕ Fin (r + 1)))
          ![.inl 0, .inr (.inl 0), .inr (.inl 2)]
        have h₃ := bdioph_evalAt (α := Fin 2 ⊕ (Fin 3 ⊕ Fin (r + 1))) Q (.inr (.inl 1))
          fun j => .inr (.inr j)
        have h₄ : BDioph {v : Fin 2 ⊕ (Fin 3 ⊕ Fin (r + 1)) → ℕ |
            ∀ j, v (.inr (.inr j)) ≤ v (.inr (.inl 0))} := BDioph.forall fun j => by bdioph
        refine h₁.and (BDioph.and (by bdioph) (h₄.and (h₃.and (BDioph.and (by bdioph)
          (BDioph.and (by bdioph) h₂)))))
      · obtain ⟨hu₁, -, hu₂, hu₃, hu₄, hu₅, -⟩ := hu
        have h₁ : u (.inl 0) ≤ polyBound 1 1 v :=
          ((le_tower _ _).trans (hL₂ _ _ hu₁).1).trans (le_polyBound v 0)
        have h₂ : u (.inl 1) < u (.inr 0) := hlt _ _ hu₃
        have h₃ := hu₂ 0
        rintro (j | j)
        · fin_cases j
          · exact h₁
          · change u (.inl 1) ≤ _
            omega
          · change u (.inl 2) ≤ _
            omega
        · exact (hu₂ j).trans h₁
    refine h.congr fun v => ⟨?_, ?_⟩
    · rintro ⟨u, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
      exact ⟨_, _, _, h₁, h₂, h₃, h₄, h₅, h₆ ▸ h₇⟩
    · rintro ⟨m, k, y, h₁, h₂, h₃, h₄, h₅, h₆⟩
      exact ⟨Sum.elim ![m, k, k + 1] y, h₁, h₂, h₃, h₄, h₅, rfl, h₆⟩
  · -- the code is small
    rintro x c ⟨m, k, y, hm, hsm, hy, -, rfl, -⟩
    exact (tower_mono (by have := hy 0; omega)).trans (hbound x m s hm (by omega) (by omega))
  · -- every large number has a code
    intro x hx
    obtain ⟨m, hm⟩ := hL₁ x (by omega)
    have hmM := hlarge (s + s₁ + ∑ j, y₀ j) x m (by omega) hm
    obtain ⟨k, ⟨y, hy, hky⟩, hk⟩ : ∃ k, (∃ y, (∀ j, y j ≤ m) ∧ evalAt Q k y = 0) ∧
        ¬ ∃ y, (∀ j, y j ≤ m) ∧ evalAt Q (k + 1) y = 0 := by
      by_contra! h
      have hall : ∀ k, ∃ y, (∀ j, y j ≤ m) ∧ evalAt Q k y = 0 := fun k => by
        induction k with
        | zero =>
          refine ⟨y₀, fun j => ?_, hy₀⟩
          have := Finset.single_le_sum (fun j _ => Nat.zero_le (y₀ j)) (Finset.mem_univ j)
          omega
        | succ k ih => exact h k ih
      obtain ⟨y, hy, hy'⟩ := hall m
      exact ((hlt m y hy').trans_le (hy 0)).false
    have hkm := (hlt k y hky).trans_le (hy 0)
    exact ⟨y 0, m, k, y, hm, by omega, hy, hky, rfl, hC₂ x m (k + 1)
      ((tower_mono (by omega)).trans (hbound x m s₁ hm (by omega) (by omega)))
      fun y hy h => hk ⟨y, hy, h⟩⟩
  · -- the digits of the codes
    intro p
    obtain ⟨S, hS⟩ := exists_forall_isStage_testBit e p
    choose Y hY using hsol
    refine ⟨tower s₂ (∑ k ∈ Finset.range (S + 1), ∑ j, Y k j + s₂) + 1, ?_⟩
    rintro x c hx ⟨m, k, y, hm, -, hy, hky, hyc, hcert⟩
    have hmM := hlarge _ x m hx hm
    refine (hS k c ?_ ((hQ k c).2 ⟨y, hyc, hky⟩)).trans (he p).symm
    by_contra! hk
    refine hC₁ x m (k + 1) hcert (Y (k + 1)) (fun j => ?_) (hY (k + 1))
    calc Y (k + 1) j ≤ ∑ j, Y (k + 1) j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ ∑ k ∈ Finset.range (S + 1), ∑ j, Y k j :=
          Finset.single_le_sum (f := fun k => ∑ j, Y k j) (fun k _ => Nat.zero_le _)
            (Finset.mem_range.2 (by omega))
      _ ≤ m := hmM

end P0025
