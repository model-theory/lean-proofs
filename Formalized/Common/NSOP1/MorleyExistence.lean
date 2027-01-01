module

public import Formalized.Common.NSOP1.ForkingCalculus
import Formalized.Common.NSOP1.LongSequences

/-!
# Existence of Morley sequences over arbitrary sets

Let `𝕄` be a monster model that satisfies the existence axiom: no type over a set `E` forks over
`E`. Then each small tuple `b` is the first member of a Morley sequence over each small set `E`,
that is, of a sequence that is indiscernible over `E` such that the type of each member over `E` and
the earlier ones does not fork over `E`.

The proof is the classical one with the theorem of Erdős and Rado: in a larger monster model one
finds a very long sequence of tuples with the type of `b` over `E` such that each of them is
independent from the earlier ones, and one extracts an indiscernible sequence from it such that each
finite part has the type of a finite part of the long sequence.

* `FirstOrder.Language.exists_forall_forkIndep_entries`: under the existence axiom there are
  sequences of any small length whose members have a given type over `C` and are independent over
  `C` from the earlier members.
* `FirstOrder.Language.exists_isMorleySequenceOver`: the existence of Morley sequences.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

/-! ### Morley sequences -/

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {γ : Type u₁} {κ : Cardinal.{w}}
  [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

variable (L) in
/-- Suppose that the existence axiom holds. For each small tuple `b`, each small set `C` and each
small well-ordered set `J` there is a sequence of tuples `cᵢ`, for `i ∈ J`, that are conjugate to
`b` over `C`, such that the type of `cᵢ` over `C` and all `cⱼ` for `j < i` does not fork over
`C`. -/
theorem exists_forall_forkIndep_entries [HasExistenceIn L 𝕄] (C : Set 𝕄) [SmallerThan κ C]
    [SmallerThan κ γ] (b : γ → 𝕄) (J : Type u₂) [LinearOrder J] [WellFoundedLT J]
    [SmallerThan κ J] : ∃ c : J → γ → 𝕄, (∀ i, L.ConjOver C b (c i)) ∧
      ∀ i, L.ForkIndep C (range (c i)) (entries c (Iio i)) := by
  have h (B : Set 𝕄) : ∃ x : γ → 𝕄, SmallerThan κ B →
      L.ConjOver C b x ∧ L.ForkIndep C (range x) B := by
    by_cases hB : SmallerThan κ B
    · obtain ⟨σ, hσ, hσB⟩ := exists_fixes_forkIndep L C (range b) B
      exact ⟨σ ∘ b, fun _ => ⟨⟨σ, hσ, rfl⟩, by rwa [range_comp]⟩⟩
    · exact ⟨b, fun h => (hB h).elim⟩
  choose g hg using h
  -- transfinite recursion
  let c : J → γ → 𝕄 := wellFounded_lt.fix fun i ih => g {y | ∃ j, ∃ h : j < i, ∃ k, ih j h k = y}
  have hc (i : J) : c i = g (entries c (Iio i)) := by
    refine (wellFounded_lt.fix_eq _ i).trans (congrArg g (Set.ext fun y => ?_))
    simp only [mem_entries, mem_Iio, mem_ofPred_eq, exists_prop]
    exact Iff.rfl
  exact ⟨c, fun i => hc i ▸ (hg (entries c (Iio i)) inferInstance).1,
    fun i => hc i ▸ (hg (entries c (Iio i)) inferInstance).2⟩

variable (L) in
/-- **Existence of Morley sequences.** If the existence axiom holds, then each small tuple `b` is
the first member of a Morley sequence over the small set `E`. -/
theorem exists_isMorleySequenceOver [HasExistenceIn L 𝕄] (E : Set 𝕄) [SmallerThan κ E]
    [SmallerThan κ γ] (b : γ → 𝕄) : ∃ c : ℕ → γ → 𝕄, L.IsMorleySequenceOver E c ∧ c 0 = b := by
  rcases isEmpty_or_nonempty 𝕄 with h𝕄 | h𝕄
  · refine ⟨fun _ => b, isMorleySequenceOver_iff.2 ⟨?_, fun i => ?_⟩, rfl⟩
    · exact isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' _ _ => .refl _ _
    · exact (HasExistenceIn.forkIndep_empty E _).mono_right fun x => isEmptyElim x
  -- a monster model `𝕄'` that extends `𝕄` and is larger than the length `Λ` that we need
  obtain ⟨Λ, hΛ⟩ :=
    exists_cardinal_forall_exists_isIndiscernibleSeq.{u, v, w, max u v w u₁, u₁} L γ E
  let J : Type (max u v w u₁) := Λ.ord.ToType
  let X : Type (max u v w u₁) := (J ⊕ E) ⊕ (γ ⊕ L.Symbols) ⊕ ℕ
  let κ' : Cardinal.{max u v w u₁} := Order.succ #X
  have hκ' : ℵ₀ ≤ #X := infinite_iff.1 inferInstance
  have : RegularUncountable κ' := ⟨isRegular_succ hκ', hκ'.trans_lt (Order.lt_succ _)⟩
  have hX : SmallerThan κ' X := .of_mk_lt (Order.lt_succ _)
  have : SmallerThan κ' J := .of_injective (δ := X) _ (Sum.inl_injective.comp Sum.inl_injective)
  have : SmallerThan κ' E := .of_injective (δ := X) _ (Sum.inl_injective.comp Sum.inr_injective)
  have : SmallerThan κ' γ :=
    .of_injective (δ := X) _ (Sum.inr_injective.comp (Sum.inl_injective.comp Sum.inl_injective))
  have hL : SmallerThan κ' L.Symbols :=
    .of_injective (δ := X) _ (Sum.inr_injective.comp (Sum.inl_injective.comp Sum.inr_injective))
  obtain ⟨𝕄', _, ⟨e⟩, h𝕄'⟩ := exists_isMonster.{u, v, w, u₁} (L := L) 𝕄 κ'
  have : BigMonster L κ' 𝕄' := ⟨h𝕄', hL.lift_mk_lt⟩
  have : HasExistenceIn L 𝕄' := .of_elementaryEmbedding e
  -- a long independent sequence `c` in `𝕄'`, and an indiscernible sequence `a` in `𝕄` such that the
  -- type of each finite part of `a` occurs in `c`
  obtain ⟨c, hbc, hc⟩ := exists_forall_forkIndep_entries L (e '' E) (e ∘ b) J
  obtain ⟨a, ha, hac⟩ := hΛ J (mk_ord_toType Λ).ge 𝕄' e c
  -- each `a i` is independent from the earlier members, because a formula that forks over `E` would
  -- give one that forks over the image of `E`
  have hind (i : ℕ) : L.ForkIndep E (range (a i)) (entries a (Iio i)) := by
    intro n m φ x y hx hy hφ hfork
    obtain ⟨s, hs, hsame⟩ := hac (i + 1) (fun k => k) Fin.val_strictMono
    choose k hk using hx
    obtain rfl : (fun j => a i (k j)) = x := funext hk
    -- `q j` is the place where the parameter `y j` occurs
    have hq (j : Fin m) : ∃ q : (Fin (i + 1) × γ) ⊕ E,
        Sum.elim (fun p : Fin (i + 1) × γ => a p.1 p.2) (↑) q = y j ∧
          Sum.elim (fun p : Fin (i + 1) × γ => c (s p.1) p.2) (fun x : E => e x) q ∈
            e '' E ∪ entries c (Iio (s (Fin.last i))) := by
      rcases hy j with h | ⟨l, hl, k, hk⟩
      · exact ⟨.inr ⟨y j, h⟩, rfl, .inl (mem_image_of_mem e h)⟩
      · exact ⟨.inl (⟨l, Nat.lt_succ_of_lt hl⟩, k), hk, .inr (apply_mem_entries (hs hl) k)⟩
    choose q hqy hq using hq
    obtain rfl : Sum.elim (fun p : Fin (i + 1) × γ => a p.1 p.2) (↑) ∘ q = y := funext hqy
    refine hc (s (Fin.last i)) φ (fun j => c (s (Fin.last i)) (k j)) _ (fun j => mem_range_self _)
      hq ((hsame.sumElim_comp (fun j => .inl (Fin.last i, k j)) q φ).1 hφ) ?_
    have hfork' : φ.Forks (Sum.elim (fun p : Fin (i + 1) × γ => a p.1 p.2) (↑) ∘ q)
        (range ((↑) : E → 𝕄)) := by rwa [Subtype.range_coe]
    have := hfork'.of_sameType (hsame.sumElim_comp q Sum.inr)
    rwa [show range (Sum.elim (fun p : Fin (i + 1) × γ => c (s p.1) p.2) (fun x : E => e x) ∘
      Sum.inr) = e '' E from (image_eq_range e E).symm] at this
  -- the first member has the type of `b` over `E`, and so we can move it to `b`
  obtain ⟨σ, hσ, hσb⟩ : L.ConjOver E (a 0) b := by
    refine conjOver_iff_sameTypeOver.2 ?_
    obtain ⟨s, -, hsame⟩ := hac 1 (fun k => k) Fin.val_strictMono
    have h₁ := (hbc (s 0)).sameTypeOver
    rw [image_eq_range, sameTypeOver_range_iff] at h₁
    have h₂ := e.sameType (Sum.elim b ((↑) : E → 𝕄))
    rw [Sum.comp_elim] at h₂
    exact (hsame.sumElim_comp (fun k => .inl (0, k)) Sum.inr).trans (h₁.symm.trans h₂.symm)
  exact ⟨_, (isMorleySequenceOver_iff.2 ⟨ha, hind⟩).image_of_fixes hσ, hσb⟩

end FirstOrder.Language
