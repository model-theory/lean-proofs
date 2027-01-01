module

public import Formalized.Vendor.AlphaCentauri.FirstOrder.Tarski.Type
public import Formalized.Vendor.AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.CraigTrick

/-!
# Recursively enumerable types

A recursively saturated structure realizes, by definition, every recursive type over finitely many
of its elements that is finitely satisfied in it. This file shows that it also realizes the types
that are only recursively enumerable (`exists_realizes_of_rePred`).

The proof is Craig's trick (`exists_isRecursive_of_rePred`). If the formula `φ` appears in the
enumeration in step `t`, then the new type contains the formula `φ ⋏ (⊤ ⋏ ⋯ ⋏ ⊤)` whose second part
codes `t` and the code of `φ` by its length. This formula is equivalent to `φ`, and the new type is
recursive, because one can read off from a formula in which step it should have appeared.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

open Encodable

/-! ### Recursively enumerable sets of numbers -/

open Nat.Partrec in
/-- A recursively enumerable set of numbers is the projection of a recursive relation. -/
lemma exists_computablePred_of_rePred {A : ℕ → Prop} (hA : REPred A) :
    ∃ R : ℕ → Prop, ComputablePred R ∧ ∀ n, A n ↔ ∃ t, R (Nat.pair n t) := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hA
  refine ⟨fun w ↦ (Code.evaln w.unpair.2 c w.unpair.1).isSome, ?_, fun n ↦ ?_⟩
  · have h : Primrec fun w : ℕ ↦ (Code.evaln w.unpair.2 c w.unpair.1).isSome :=
      Primrec.option_isSome.comp <| Code.primrec_evaln.comp <|
        ((Primrec.snd.comp .unpair).pair (.const c)).pair (Primrec.fst.comp .unpair)
    exact h.to_comp.computablePred
  · have h₁ : A n ↔ (Code.eval c n).Dom := by simp [hc, Part.assert]
    rw [h₁, Part.dom_iff_mem]
    simpa [Code.evaln_complete, Option.isSome_iff_exists] using exists_comm

/-- The image of a recursive set under a recursive function `f` with `s < f s` is recursive. -/
lemma computablePred_image_of_lt {R : ℕ → Prop} (hR : ComputablePred R) {f : ℕ → ℕ}
    (hf : Computable f) (lt : ∀ s, s < f s) : ComputablePred fun n ↦ ∃ s, R s ∧ f s = n := by
  have hR' := computablePred_iff_delta1.mp hR
  have hf' := computable_iff_sigma1.mp hf
  have h : ComputablePred fun n ↦ ∃ s < n, R s ∧ n = f s :=
    computablePred_iff_delta1.mpr (by definability)
  refine h.of_eq fun n ↦ ⟨?_, ?_⟩
  · rintro ⟨s, _, hs, rfl⟩
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, lt s, hs, rfl⟩

/-! ### Recursively enumerable types -/

variable {L : Language}

/-- Turning the last `m` variables of a formula into parameters is a computable operation. -/
lemma computable_encode_unbindParams (L : Language) [L.Encodable] [L.LORDefinable] (k m : ℕ) :
    ∃ g : ℕ → ℕ, Computable g ∧
      ∀ σ : Semisentence L (k + m), g (encode σ) = encode (Rew.unbindParams L k m ▹ σ) := by
  refine ⟨fun n ↦ subst L (matrixToVec fun i ↦
    ⌜(Fin.append (fun i ↦ #i) (fun j : Fin m ↦ &j) i : SyntacticSemiterm L k)⌝) n, ?_, fun σ ↦ ?_⟩
  · exact computable_iff_sigma1.mpr (by definability)
  · have h := encode_unbindParams (V := ℕ) σ
    simpa [Sentence.quote_eq_encode_nat] using h.symm

/-- Padding does not change the meaning of a formula. -/
lemma eval_padding_unbindParams {M : Type*} [Tarski.Structure L M] {k m : ℕ}
    (σ : Semisentence L (k + m)) (s : ℕ) (a : Fin k → M) (b : Fin m → M) :
    ((Rew.unbindParams L k m ▹ σ).padding s).Eval a b ↔ M ⊧/(Fin.append a b) σ := by
  have h := Semiformula.eval_bindParams (Rew.unbindParams L k m ▹ σ) a b
  rw [Rew.bindParams_app_unbindParams_app] at h
  have h' : ∀ s : ℕ, (List.replicate s (⊤ : Semiformula L (Fin m) k)).conj.Eval a b := by
    intro s
    induction s with
    | zero => simp
    | succ s ih => simp [List.replicate_succ]
  simp [Semiformula.padding, h, h' s]

/-- **Craig's trick.** For every recursively enumerable set `S` of formulas there is a recursive
type `p` such that every formula in `p` is equivalent to a formula in `S`, and conversely. The first
`k` variables of the formulas in `S` are the variables of the type, and the other `m` variables
stand for the parameters. -/
theorem exists_isRecursive_of_rePred [L.Encodable] [L.LORDefinable] [L.Primcodable] (M : Type*)
    [Tarski.Structure L M] {k m : ℕ} {S : Semisentence L (k + m) → Prop} (hS : REPred S) :
    ∃ p : FirstOrder.Type L (Fin m) k, p.IsRecursive ∧
      (∀ φ ∈ p, ∃ σ, S σ ∧ ∀ (a : Fin k → M) (b : Fin m → M),
        φ.Eval a b ↔ M ⊧/(Fin.append a b) σ) ∧
      ∀ σ, S σ → ∃ φ ∈ p, ∀ (a : Fin k → M) (b : Fin m → M),
        φ.Eval a b ↔ M ⊧/(Fin.append a b) σ := by
  obtain ⟨g, hg, hgσ⟩ := computable_encode_unbindParams L k m
  have hA : REPred fun n : ℕ ↦ ∃ σ, S σ ∧ encode σ = n :=
    ((hS.comp Computable.snd).and (PrimrecPred.computablePred
      (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)).to_re).projection
  obtain ⟨R, hR, hRS⟩ := exists_computablePred_of_rePred hA
  refine ⟨{φ | ∃ (σ : Semisentence L (k + m)) (t : ℕ), R (Nat.pair (encode σ) t) ∧
    φ = Semiformula.padding (Rew.unbindParams L k m ▹ σ) (Nat.pair (encode σ) t)}, ?_, ?_, ?_⟩
  · -- the code of the formula that belongs to the pair `s`
    let f : ℕ → ℕ := fun s ↦ Nat.pair 4 (Nat.pair (g s.unpair.1)
      (encode (Semiformula.weight s : Semiformula L (Fin m) k))) + 1
    have hf : Computable f := by
      have h₁ : Computable fun s : ℕ ↦ Nat.pair (g s.unpair.1)
          (encode (Semiformula.weight s : Semiformula L (Fin m) k)) :=
        Primrec₂.natPair.to_comp.comp (hg.comp (Primrec.fst.comp .unpair).to_comp)
          Semiformula.primrec_encode_weight.to_comp
      exact Computable.succ.comp (Primrec₂.natPair.to_comp.comp (Computable.const 4) h₁)
    refine (computablePred_image_of_lt hR hf ?_).of_eq ?_
    · intro s
      have h₁ := Semiformula.le_encode_weight (L := L) (ξ := Fin m) (n := k) s
      have h₂ := Nat.right_le_pair (g s.unpair.1)
        (encode (Semiformula.weight s : Semiformula L (Fin m) k))
      have h₃ := Nat.right_le_pair 4 (Nat.pair (g s.unpair.1)
        (encode (Semiformula.weight s : Semiformula L (Fin m) k)))
      exact Nat.lt_succ_of_le (h₁.trans (h₂.trans h₃))
    · intro n
      constructor
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨σ, -, hσ⟩ := (hRS s.unpair.1).mpr ⟨s.unpair.2, by simpa using hs⟩
        refine ⟨_, ⟨σ, s.unpair.2, by simpa [hσ] using hs, rfl⟩, ?_⟩
        simp [f, Semiformula.encode_padding, hσ, ← hgσ]
      · rintro ⟨_, ⟨σ, t, ht, rfl⟩, rfl⟩
        exact ⟨_, ht, by simp [f, Semiformula.encode_padding, hgσ]⟩
  · rintro φ ⟨σ, t, hR, rfl⟩
    obtain ⟨σ', hσ', e⟩ := (hRS _).mpr ⟨t, hR⟩
    obtain rfl := encode_injective e
    exact ⟨σ', hσ', eval_padding_unbindParams σ' _⟩
  · intro σ hσ
    obtain ⟨t, ht⟩ := (hRS (encode σ)).mp ⟨σ, hσ, rfl⟩
    exact ⟨_, ⟨σ, t, ht, rfl⟩, eval_padding_unbindParams σ _⟩

/-- Let `b` be a finite tuple of elements of `M`. Suppose that `M` realizes every recursive type in
`k` variables over `b` that is finitely satisfied in `M`. Then this is also true for the types that
are only recursively enumerable. -/
theorem exists_realizes_of_rePred_of_forall [L.Encodable] [L.LORDefinable] [L.Primcodable]
    {M : Type*} [Tarski.Structure L M] {k m : ℕ} {b : Fin m → M}
    (hM : ∀ p : FirstOrder.Type L (Fin m) k, p.IsRecursive → p.FinitelySatisfied M b →
      p.Realized M b) {S : Semisentence L (k + m) → Prop} (hS : REPred S)
    (h : ∀ s : Finset (Semisentence L (k + m)), (∀ σ ∈ s, S σ) →
      ∃ a : Fin k → M, ∀ σ ∈ s, M ⊧/(Fin.append a b) σ) :
    ∃ a : Fin k → M, ∀ σ, S σ → M ⊧/(Fin.append a b) σ := by
  classical
  obtain ⟨p, hp, hpS, hSp⟩ := exists_isRecursive_of_rePred M hS
  choose! F hF hFe using hpS
  obtain ⟨a, ha⟩ := hM p hp fun s hs ↦ by
    obtain ⟨a, ha⟩ := h (s.image F) fun σ hσ ↦ by
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hσ
      exact hF φ (hs hφ)
    exact ⟨a, fun φ hφ ↦ (hFe φ (hs hφ) a b).mpr (ha _ (Finset.mem_image_of_mem F hφ))⟩
  refine ⟨a, fun σ hσ ↦ ?_⟩
  obtain ⟨φ, hφ, hφσ⟩ := hSp σ hσ
  exact (hφσ a b).mp (ha φ hφ)

/-- A recursively saturated structure realizes also the types that are only recursively enumerable.
The first `k` variables of the formulas in `S` are the variables of the type, and the other `m`
variables stand for the parameters `b`. -/
theorem exists_realizes_of_rePred [L.Encodable] [L.LORDefinable] [L.Primcodable] {M : Type*}
    [Tarski.Structure L M] (hM : RecursivelySaturated L M) {k m : ℕ}
    {S : Semisentence L (k + m) → Prop} (hS : REPred S) (b : Fin m → M)
    (h : ∀ s : Finset (Semisentence L (k + m)), (∀ σ ∈ s, S σ) →
      ∃ a : Fin k → M, ∀ σ ∈ s, M ⊧/(Fin.append a b) σ) :
    ∃ a : Fin k → M, ∀ σ, S σ → M ⊧/(Fin.append a b) σ :=
  exists_realizes_of_rePred_of_forall (fun p ↦ hM k m p b) hS h

end FFL.FirstOrder
