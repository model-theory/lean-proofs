module

public import Formalized.P0046.Defs
public import Formalized.Common.IndependenceProperty
import Formalized.Common.IndependenceSentence
import Formalized.Common.NSOP1.Coheir
import Formalized.Common.NTP2Arrays

/-!
# Nonforking and invariant types in NIP theories

In an NIP theory a global type does not fork over a model if and only if it is invariant over the
model. This is well known; see E. Hrushovski and A. Pillay, *On NIP and invariant measures*, J. Eur.
Math. Soc. 13 (2011), 1005–1061, Section 2. One direction is true in every theory
(`FirstOrder.Language.GlobalType.IsInvariant.nonforkingOver`). Here we prove the other direction.

* `FirstOrder.Language.IsIndiscernibleSeq.exists_iff_of_isNIP`: in an NIP theory it is not possible
  that `φ(a; c₂ᵢ)` and `φ(a; c₂ᵢ₊₁)` have different truth values for all `i`, if `(cᵢ)` is an
  indiscernible sequence.
* `FirstOrder.Language.GlobalType.NonforkingOver.contains_of_isIndiscernibleSeq`: let `p` be a
  global type that does not fork over `M`, and let `(cᵢ)` be a sequence that is indiscernible over
  `M`. If `φ(x; c₀)` belongs to `p`, then `φ(x; c₁)` belongs to `p`.
* `FirstOrder.Language.GlobalType.NonforkingOver.isInvariant`: **the result**. If two tuples `b` and
  `b'` have the same type over `M`, then there is a tuple `e` such that `b, e` and `b', e` are the
  first members of two sequences that are indiscernible over `M`.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type w} [L.Structure 𝕄] {n m : ℕ}

/-- Let `(cᵢ)` be an indiscernible sequence in a model of an NIP theory, and let `a` be a tuple.
Then `φ(a; c₂ᵢ)` and `φ(a; c₂ᵢ₊₁)` have the same truth value for some `i`. -/
theorem IsIndiscernibleSeq.exists_iff_of_isNIP (hT : T.IsNIP) [Nonempty 𝕄] [𝕄 ⊨ T]
    {c : ℕ → Fin m → 𝕄} (hc : L.IsIndiscernibleSeq ∅ c) (φ : L.Formula (Fin n ⊕ Fin m))
    (a : Fin n → 𝕄) :
    ∃ i, (φ.Realize (Sum.elim a (c (2 * i))) ↔ φ.Realize (Sum.elim a (c (2 * i + 1)))) := by
  by_contra! H
  -- for all numbers `k`, every set of indices less than `k` is given by some tuple
  have key (k : ℕ) : φ.HasIndependencePropertyAt 𝕄 k := by
    refine ⟨fun i => c i, fun I => ?_⟩
    -- we choose from each pair the tuple for which the formula has the correct truth value
    have h (i : Fin k) : ∃ l : ℕ, (l = 2 * i ∨ l = 2 * i + 1) ∧
        (φ.Realize (Sum.elim a (c l)) ↔ i ∈ I) := by
      rcases H i with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> by_cases hi : i ∈ I
      · exact ⟨_, .inl rfl, by tauto⟩
      · exact ⟨_, .inr rfl, by tauto⟩
      · exact ⟨_, .inr rfl, by tauto⟩
      · exact ⟨_, .inl rfl, by tauto⟩
    choose f hf hfI using h
    have hf' : StrictMono f := fun i j hij => by
      have := hf i
      have := hf j
      have := Fin.lt_def.1 hij
      omega
    exact (isIndiscernibleSeq_empty_iff.1 hc k f (fun i => i) hf'
      Fin.val_strictMono).exists_forall_realize_iff φ I (a := a) hfI
  -- the formula has the independence property in a model of `T` in the correct universe
  refine hT n m φ fun k => ?_
  obtain ⟨N, _, f, -⟩ := exists_elementaryEmbedding_of_countable (L := L) 𝕄 countable_empty
  have hN : N ≅[L] 𝕄 := f.elementarilyEquivalent
  exact ⟨N, inferInstance, hN.nonempty_iff.2 inferInstance, hN.theory_model_iff.2 inferInstance,
    (hN.hasIndependencePropertyAt_iff φ k).2 (key k)⟩

/-- Let the global type `p` not fork over the small set `M`, let `(cᵢ)` be a sequence that is
indiscernible over `M`, and suppose that the theory is NIP. If `p` contains the formula `φ(x; c₀)`,
then it contains `φ(x; c₁)`. -/
theorem GlobalType.NonforkingOver.contains_of_isIndiscernibleSeq (hT : T.IsNIP)
    {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [Nonempty 𝕄] [𝕄 ⊨ T] {M : Set 𝕄}
    [SmallerThan κ M] {p : L.GlobalType 𝕄 (Fin n)} (hp : p.NonforkingOver M) {c : ℕ → Fin m → 𝕄}
    (hc : L.IsIndiscernibleSeq M c) {φ : L.Formula (Fin n ⊕ Fin m)} (h : p.Contains φ (c 0)) :
    p.Contains φ (c 1) := by
  by_contra h'
  -- the formula `φ(x; y) ∧ ¬ φ(x; y')`, and the sequence of the pairs `(c₂ᵢ, c₂ᵢ₊₁)`
  let ψ : L.Formula (Fin n ⊕ Fin (2 * m)) :=
    φ.relabel (Sum.map id fun j => finProdFinEquiv (0, j)) ⊓
      (φ.relabel (Sum.map id fun j => finProdFinEquiv (1, j))).not
  let d (i : ℕ) : Fin (2 * m) → 𝕄 :=
    (fun x : Fin 2 × Fin m => c (i * 2 + x.1) x.2) ∘ finProdFinEquiv.symm
  have hψ (a : Fin n → 𝕄) (i : ℕ) : ψ.Realize (Sum.elim a (d i)) ↔
      φ.Realize (Sum.elim a (c (2 * i))) ∧ ¬ φ.Realize (Sum.elim a (c (2 * i + 1))) := by
    have h (l : Fin 2) : Sum.elim a (d i) ∘ Sum.map id (fun j => finProdFinEquiv (l, j)) =
        Sum.elim a (c (2 * i + l)) := by
      rw [Sum.elim_comp_map]
      simp only [d, Function.comp_def, _root_.Equiv.symm_apply_apply, mul_comm i 2, id]
    simp only [ψ, Formula.realize_inf, Formula.realize_not, Formula.realize_relabel, h]
    rfl
  have hd : L.IsIndiscernibleSeq M d := (hc.blocks 2).comp_right _
  have hψp : p.Contains ψ (d 0) := by
    obtain ⟨a, ha⟩ := p.exists_realizes (BigMonster.isSaturated (L := L) (κ := κ))
      RegularUncountable.aleph0_lt.le (SmallerThan.lift_mk_lt κ (Fin n))
      (SmallerThan.mk_lt κ ↥(range (d 0) ∪ (range (c 0) ∪ range (c 1))))
    rw [ha.realize_iff _ _ fun i => .inl ⟨i, rfl⟩, hψ]
    rw [ha.realize_iff _ _ fun i => .inr (.inl ⟨i, rfl⟩)] at h
    rw [ha.realize_iff _ _ fun i => .inr (.inr ⟨i, rfl⟩)] at h'
    exact ⟨h, h'⟩
  -- the formula does not divide, and so all its conjugates along the sequence have a solution
  by_cases h₁ : ∃ a, ∀ i, ψ.Realize (Sum.elim a (d i))
  · obtain ⟨a, ha⟩ := h₁
    obtain ⟨i, hi⟩ := (hc.mono (empty_subset M)).exists_iff_of_isNIP hT φ a
    exact ((hψ a i).1 (ha i)).2 (hi.1 ((hψ a i).1 (ha i)).1)
  · exact hp ψ (d 0) hψp (divides_iff_exists_isIndiscernibleSeq.2 ⟨d, hd, rfl, h₁⟩).forks

/-- **Nonforking types in NIP theories.** Let `𝕄` be a monster model of the NIP theory `T`. A global
type that does not fork over the small model `M` is invariant over `M`. See E. Hrushovski and
A. Pillay, *On NIP and invariant measures*, J. Eur. Math. Soc. 13 (2011), 1005–1061, Section 2. -/
theorem GlobalType.NonforkingOver.isInvariant (hT : T.IsNIP) {κ : Cardinal.{w}} [BigMonster L κ 𝕄]
    [RegularUncountable κ] [Nonempty 𝕄] [𝕄 ⊨ T] {M : Set 𝕄} [IsModelSet L M] [SmallerThan κ M]
    {p : L.GlobalType 𝕄 (Fin n)} (hp : p.NonforkingOver M) : p.IsInvariant M := by
  intro m φ b b' hbb'
  -- conjugate tuples that start a coheir sequence
  have key {b b' : Fin m → 𝕄} (h : L.CoheirIndep M (range b') (range b)) (h' : L.ConjOver M b b') :
      p.Contains φ b ↔ p.Contains φ b' := by
    obtain ⟨c, hc, rfl, rfl⟩ := h.exists_isCoheirSeq h'
    refine ⟨hp.contains_of_isIndiscernibleSeq hT hc.isIndiscernibleSeq, fun h₁ => ?_⟩
    by_contra h₀
    exact contains_not.1 (hp.contains_of_isIndiscernibleSeq hT hc.isIndiscernibleSeq
      (contains_not.2 h₀)) h₁
  -- a third conjugate connects `b` and `b'`
  obtain ⟨𝒰, h𝒰, hb⟩ := exists_ultrafilter_of_isModelSet L M b
  obtain ⟨e, he⟩ := exists_realizesLimit L 𝒰 (M ∪ (range b ∪ range b'))
  have hbe : L.ConjOver M b e := hb.conjOver (he.mono subset_union_left)
  have hind := he.coheirIndep h𝒰
  exact (key (hind.mono_right subset_union_left) hbe).trans
    (key (hind.mono_right subset_union_right)
      ((conjOver_iff_sameTypeOver.2 hbb').symm.trans hbe)).symm

end FirstOrder.Language
