module

public import Formalized.P0063.Existence
import Formalized.Common.NSOP1.LongSequences
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Morley sequences in the sense of Kim-forking

Let `𝕄` be a monster model of an NSOP₁ theory, and let `E` be a small set. Every small tuple `b` is
the first member of a Morley sequence over `E` in the sense of Kim-forking: a sequence that is
indiscernible over `E` such that the type of each member over `E` and the earlier ones does not
Kim-fork over `E` (`P0063.exists_isKimMorleySequenceOver_of_bigMonster`).

This follows from the theorem that no type over `E` Kim-forks over `E`, by the classical argument
with the theorem of Erdős and Rado. Since the formulas that Kim-fork over `E` form an ideal, types
can be extended without Kim-forking. So in a larger monster model there is a very long sequence of
tuples with the type of `b` over `E` such that the type of each of them over `E` and the earlier
ones does not Kim-fork over `E` (`P0063.exists_forall_indepOf_entries`). From this one extracts an
indiscernible sequence such that the type of each finite part occurs in the long sequence. The
proof is the one of `Formalized.Common.NSOP1.MorleyExistence`, where the same is done for forking
under the existence axiom.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set FirstOrder FirstOrder.Language

namespace P0063

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {γ : Type u₁} {κ : Cardinal.{w}}
  [BigMonster L κ 𝕄] [RegularUncountable κ] [IsNSOP1In L 𝕄]

include κ

/-- For each small tuple `b`, each small set `C` and each small well-ordered set `J` there is a
sequence of tuples `cᵢ`, for `i ∈ J`, that are conjugate to `b` over `C`, such that the type of `cᵢ`
over `C` and all `cⱼ` for `j < i` does not Kim-fork over `C`. -/
theorem exists_forall_indepOf_entries (C : Set 𝕄) [SmallerThan κ C] [SmallerThan κ γ] (b : γ → 𝕄)
    (J : Type u₂) [LinearOrder J] [WellFoundedLT J] [SmallerThan κ J] :
    ∃ c : J → γ → 𝕄, ∀ i, L.ConjOver C b (c i) ∧
      IndepOf (kimForkSmall L 𝕄) C (range (c i)) (entries c (Iio i)) := by
  classical
  have : Nonempty (γ → 𝕄) := ⟨b⟩
  refine exists_forall_of_step (fun i c => L.ConjOver C b (c i) ∧
    IndepOf (kimForkSmall L 𝕄) C (range (c i)) (entries c (Iio i))) (fun j z z' h hz => ?_)
    fun j z _ => ?_
  · have h₁ : entries z (Iio j) = entries z' (Iio j) := entries_congr fun i hi => h i hi.le
    rwa [← h j le_rfl, ← h₁]
  · obtain ⟨σ, hσ, h⟩ := (indepOf_kimForkSmall_empty (L := L) C (range b)).exists_fixes
      (kimForkSmall_isIdealAt C) (entries z (Iio j))
    have h₁ : entries (Function.update z j (σ ∘ b)) (Iio j) = entries z (Iio j) :=
      entries_congr fun i hi => Function.update_of_ne (ne_of_lt hi) _ _
    refine ⟨σ ∘ b, ?_⟩
    rw [h₁, Function.update_self, range_comp]
    exact ⟨⟨σ, hσ.mono subset_union_left, rfl⟩, h.mono_right subset_union_right⟩

/-- Every type over a small set contains a Morley sequence over this set in the sense of
Kim-forking: each small tuple `b` is the first member of such a sequence. -/
theorem exists_isKimMorleySequenceOver_of_bigMonster (E : Set 𝕄) [SmallerThan κ E] [SmallerThan κ γ]
    (b : γ → 𝕄) : ∃ c : ℕ → γ → 𝕄, L.IsKimMorleySequenceOver E c ∧ c 0 = b := by
  rcases isEmpty_or_nonempty 𝕄 with h𝕄 | h𝕄
  · refine ⟨fun _ => b, isKimMorleySequenceOver_iff.2 ⟨isIndiscernibleSeq_iff_sameTypeOver.2
      fun n f f' _ _ => .refl _ _, fun i n m φ x y _ _ hφ hf => ?_⟩, rfl⟩
    exact not_typeKimForksOver x ⟨m, φ, y, fun i => isEmptyElim (y i), hφ, hf⟩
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
  have : IsNSOP1In L 𝕄' := isNSOP1In_of_elementaryEmbedding (κ := κ) e
  -- a long independent sequence `c` in `𝕄'`, and an indiscernible sequence `a` in `𝕄` such that the
  -- type of each finite part of `a` occurs in `c`
  obtain ⟨c, hc⟩ := exists_forall_indepOf_entries (L := L) (e '' E) (e ∘ b) J
  obtain ⟨a, ha, hac⟩ := hΛ J (mk_ord_toType Λ).ge 𝕄' e c
  -- each `a i` is independent from the earlier members, because a formula that Kim-forks over `E`
  -- would give one that Kim-forks over the image of `E`
  have hind (i : ℕ) : IndepOf (kimForkSmall L 𝕄) E (range (a i)) (entries a (Iio i)) := by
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
    refine (hc (s (Fin.last i))).2 φ (fun j => c (s (Fin.last i)) (k j)) _
      (fun j => mem_range_self _) hq
      ((hsame.sumElim_comp (fun j => .inl (Fin.last i, k j)) q φ).1 hφ) ?_
    have hfork' : φ.KimForksOver (Sum.elim (fun p : Fin (i + 1) × γ => a p.1 p.2) (↑) ∘ q)
        (range ((↑) : E → 𝕄)) := by rwa [Subtype.range_coe]
    have := hfork'.of_sameType (κ := κ) (κ' := κ') (hsame.sumElim_comp q Sum.inr)
    rwa [show range (Sum.elim (fun p : Fin (i + 1) × γ => c (s p.1) p.2) (fun x : E => e x) ∘
      Sum.inr) = e '' E from (image_eq_range e E).symm] at this
  -- the first member has the type of `b` over `E`, and so we can move it to `b`
  obtain ⟨σ, hσ, hσb⟩ : L.ConjOver E (a 0) b := by
    refine conjOver_iff_sameTypeOver.2 ?_
    obtain ⟨s, -, hsame⟩ := hac 1 (fun k => k) Fin.val_strictMono
    have h₁ := (hc (s 0)).1.sameTypeOver
    rw [image_eq_range, sameTypeOver_range_iff] at h₁
    have h₂ := e.sameType (Sum.elim b ((↑) : E → 𝕄))
    rw [Sum.comp_elim] at h₂
    exact (hsame.sumElim_comp (fun k => .inl (0, k)) Sum.inr).trans (h₁.symm.trans h₂.symm)
  refine ⟨fun i => σ ∘ a i, isKimMorleySequenceOver_iff.2 ⟨?_, fun i => ?_⟩, hσb⟩
  · have := ha.image σ
    rwa [hσ.image_eq] at this
  · have := (hind i).image_of_fixes kimForkSmall_isInvariant hσ
    rwa [← range_comp, image_entries] at this

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] [IsNSOP1In L 𝕄] in
/-- Let `𝕄` be a `κ`-monster model where `κ` is uncountable and larger than the language. If the set
`A` and the type `γ` have fewer than `κ` elements, then `𝕄` is a `κ'`-monster model for a regular
uncountable cardinal `κ' ≤ κ` such that `A` and `γ` have fewer than `κ'` elements. -/
theorem exists_bigMonster_of_lt {κ : Cardinal.{w}} (h : L.IsMonster κ 𝕄) (hκ : ℵ₀ < κ)
    (hL : lift.{w} L.card < lift.{max u v} κ) {A : Set 𝕄} (hA : #A < κ)
    (hγ : lift.{w} #γ < lift.{u₁} κ) : ∃ κ' : Cardinal.{w}, RegularUncountable κ' ∧
      BigMonster L κ' 𝕄 ∧ SmallerThan κ' A ∧ SmallerThan κ' γ := by
  obtain ⟨c, hc⟩ := mem_range_lift_of_le hL.le
  obtain ⟨d, hd⟩ := mem_range_lift_of_le hγ.le
  have hμ : max (max ℵ₀ c) (max #A d) < κ := max_lt
    (max_lt hκ (lift_lt.1 (hc.trans_lt hL))) (max_lt hA (lift_lt.1 (hd.trans_lt hγ)))
  have hlt (ν : Cardinal.{w}) (hν : ν ≤ max (max ℵ₀ c) (max #A d)) :
      ν < Order.succ (max (max ℵ₀ c) (max #A d)) := Order.lt_succ_of_le hν
  have h₀ : ℵ₀ ≤ max (max ℵ₀ c) (max #A d) := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨_, ⟨isRegular_succ h₀, hlt _ h₀⟩, ⟨h.mono (Order.succ_le_of_lt hμ), ?_⟩,
    .of_mk_lt (hlt _ ((le_max_left _ _).trans (le_max_right _ _))), ⟨?_⟩⟩
  · rw [← hc, lift_lt]
    exact hlt _ ((le_max_right _ _).trans (le_max_left _ _))
  · change lift.{w} #γ < lift.{u₁} _
    rw [← hd, lift_lt]
    exact hlt _ ((le_max_right _ _).trans (le_max_right _ _))

end P0063
