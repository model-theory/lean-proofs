module

public import Formalized.P0063.Defs
public import Formalized.Common.NSOP1.Arrays
public import Formalized.Common.NSOP1.ForkingCalculus
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Kim-forking in two monster models

Whether a formula `φ(x; b)` Kim-divides or Kim-forks over a small tuple `c` depends only on the type
of the pair `b, c`. We prove this for two monster models that may lie in different universes, as it
is done for dividing and forking in `Formalized.Common.NSOP1.ForkingCalculus`.

* `FirstOrder.Language.IsMorleySequenceOver.of_sameType`: Morley sequences over `c`.
* `FirstOrder.Language.Formula.KimDividesOver.of_sameType`: Kim-dividing over `c`.
* `FirstOrder.Language.Formula.KimForksOver.of_sameType`: Kim-forking over `c`.
-/

@[expose] public section

universe u v w w' u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {𝕄' : Type w'} [L.Structure 𝕄']
  {ι : Type u₁} {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] {κ' : Cardinal.{w'}}
  [BigMonster L κ' 𝕄'] [RegularUncountable κ'] {c : ι → 𝕄} {c' : ι → 𝕄'}

include κ κ'

/-- Let `𝕄` and `𝕄'` be monster models, possibly in different universes, such that `s, c` in `𝕄` and
`t, c'` in `𝕄'` have the same type, where `c` and `c'` are small tuples and `s` and `t` are
sequences of small tuples. If `s` is a Morley sequence over `c`, then `t` is a Morley sequence over
`c'`. -/
theorem IsMorleySequenceOver.of_sameType [SmallerThan κ ι] [SmallerThan κ' ι] {γ : Type u₂}
    {s : ℕ → γ → 𝕄} {t : ℕ → γ → 𝕄'}
    (h : L.SameType (Sum.elim (fun p : ℕ × γ => s p.1 p.2) c)
      (Sum.elim (fun p : ℕ × γ => t p.1 p.2) c'))
    (hs : L.IsMorleySequenceOver (range c) s) : L.IsMorleySequenceOver (range c') t := by
  rw [isMorleySequenceOver_iff] at hs ⊢
  refine ⟨isIndiscernibleSeq_iff_sameTypeOver.2 fun r f f' hf hf' => ?_,
    fun i n m φ x y hx hy hφ hfork => ?_⟩
  · have key (f : Fin r → ℕ) : L.SameType (Sum.elim (fun x : Fin r × γ => s (f x.1) x.2) c)
        (Sum.elim (fun x : Fin r × γ => t (f x.1) x.2) c') :=
      h.sumElim_comp (fun x : Fin r × γ => .inl (f x.1, x.2)) Sum.inr
    exact sameTypeOver_range_iff.2 ((key f).symm.trans
      ((sameTypeOver_range_iff.1 (isIndiscernibleSeq_iff_sameTypeOver.1 hs.1 r f f' hf hf')).trans
        (key f')))
  · -- the places of `x` and `y` in the sequence and in `c'`
    choose k hk using hx
    obtain rfl : (fun j => t i (k j)) = x := funext hk
    have hq (j : Fin m) : ∃ q : (ℕ × γ) ⊕ ι,
        Sum.elim (fun p : ℕ × γ => t p.1 p.2) c' q = y j ∧
          Sum.elim (fun p : ℕ × γ => s p.1 p.2) c q ∈ range c ∪ entries s (Iio i) := by
      rcases hy j with ⟨l, hl⟩ | ⟨l, hl, k, hk⟩
      · exact ⟨.inr l, hl, .inl (mem_range_self l)⟩
      · exact ⟨.inl (l, k), hk, .inr (apply_mem_entries hl k)⟩
    choose q hqy hq using hq
    obtain rfl : Sum.elim (fun p : ℕ × γ => t p.1 p.2) c' ∘ q = y := funext hqy
    exact hs.2 i φ (fun j => s i (k j)) _ (fun j => mem_range_self _) hq
      ((h.sumElim_comp (fun j => .inl (i, k j)) q φ).2 hφ)
      (hfork.of_sameType (κ := κ') (κ' := κ) (h.symm.sumElim_comp q Sum.inr))

/-- Let `𝕄` and `𝕄'` be monster models, possibly in different universes, such that `b, c` in `𝕄` and
`b', c'` in `𝕄'` have the same type, where `c` and `c'` are small tuples. If `φ(x; b)` Kim-divides
over `c`, then `φ(x; b')` Kim-divides over `c'`. -/
theorem Formula.KimDividesOver.of_sameType [SmallerThan κ ι] [SmallerThan κ' ι] {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} {b' : Fin m → 𝕄'}
    (h : L.SameType (Sum.elim b c) (Sum.elim b' c')) (hφ : φ.KimDividesOver b (range c)) :
    φ.KimDividesOver b' (range c') := by
  obtain ⟨s, hs, rfl, hno⟩ := hφ
  -- we copy the Morley sequence into `𝕄'`
  obtain ⟨t, ht⟩ := h.exists_sumElim_of_bigMonster fun p : ℕ × Fin m => s p.1 p.2
  refine ⟨fun i k => t (i, k), hs.of_sameType (ht.sumElim_comp Sum.inr fun i => .inl (.inr i)),
    funext fun k => (ht.eq_iff (i := .inr (0, k)) (j := .inl (.inl k))).1 rfl, ?_⟩
  -- a common solution in `𝕄'` gives one in `𝕄`
  rintro ⟨a, ha⟩
  obtain ⟨x, hx⟩ := (ht.comp (Sum.inr : ℕ × Fin m → _)).symm.exists_sumElim_of_bigMonster a
  exact hno ⟨x, fun i => (hx.sumElim_comp Sum.inr (fun k => Sum.inl (i, k)) φ).1 (ha i)⟩

/-- Let `𝕄` and `𝕄'` be monster models, possibly in different universes, such that `b, c` in `𝕄` and
`b', c'` in `𝕄'` have the same type, where `c` and `c'` are small tuples. If `φ(x; b)` Kim-forks
over `c`, then `φ(x; b')` Kim-forks over `c'`. -/
theorem Formula.KimForksOver.of_sameType [SmallerThan κ ι] [SmallerThan κ' ι] {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} {b' : Fin m → 𝕄'}
    (h : L.SameType (Sum.elim b c) (Sum.elim b' c')) (hφ : φ.KimForksOver b (range c)) :
    φ.KimForksOver b' (range c') := by
  obtain ⟨r, K, ψ, d, hd, himp⟩ := hφ
  obtain ⟨t, ht⟩ := h.exists_sumElim_of_bigMonster fun p : Σ l, Fin (K l) => d p.1 p.2
  refine ⟨r, K, ψ, fun l k => t ⟨l, k⟩, fun l => (hd l).of_sameType
    (ht.sumElim_comp (fun k => .inr ⟨l, k⟩) fun i => .inl (.inr i)), fun a ha => ?_⟩
  obtain ⟨x, hx⟩ := ht.symm.exists_sumElim_of_bigMonster a
  obtain ⟨l, hl⟩ := himp x ((hx.sumElim_comp Sum.inr (fun k => .inl (.inl (.inl k))) φ).1 ha)
  exact ⟨l, (hx.sumElim_comp Sum.inr (fun k => .inl (.inr ⟨l, k⟩)) (ψ l)).2 hl⟩

end FirstOrder.Language
