module

public import Formalized.P0052.Definable

/-!
# P0052: definable sets with countably many conjugates

Let `𝕄` be a monster model, and let `δ c` be a family of definable sets that depends on a tuple `c`.
The images of a member `δ c₀` under the automorphisms that fix a set `A` of parameters are its
*conjugates* over `A`; they are members of the family, too.

* `P0052.exists_definable_finite_image`: if `δ c₀` has only countably many conjugates over a
  countable set `A`, then `c₀` satisfies a condition with parameters from `A` that describes only
  finitely many members of the family.
* `P0052.exists_formula_finite_image`: the same with a formula in place of a definable set, where
  the parameters are given by two finite tuples.

The proof is by compactness. If every condition over `A` that is satisfied by `c₀` describes
infinitely many members, then there is a tuple `c` with the same type over `A` as `c₀` such that
`δ c` is different from the countably many conjugates of `δ c₀`. But `δ c` is itself a conjugate.
-/

@[expose] public section

open Set Cardinal FirstOrder

namespace P0052

universe u v

variable {L : Language.{u, v}} {κ : Cardinal.{max u v}} {𝕄 : Type (max u v)} [L.Structure 𝕄]

/-- Let `δ` be a family of sets that is definable over the set `A` of parameters. If a member `δ c₀`
has only countably many conjugates over `A`, then some set that is definable over `A` contains `c₀`
and describes only finitely many members of the family. -/
theorem exists_definable_finite_image (h𝕄 : L.IsMonster κ 𝕄) (hκ : ℵ₀ < κ) {A : Set 𝕄}
    (hA : A.Countable) {K : Type} [Finite K] {δ : (K → 𝕄) → Set 𝕄}
    (hδ : A.Definable L {w : K ⊕ Unit → 𝕄 | w (.inr ()) ∈ δ (w ∘ .inl)}) {c₀ : K → 𝕄}
    {𝒞 : Set (Set 𝕄)} (h𝒞 : 𝒞.Countable)
    (horb : ∀ σ : 𝕄 ≃[L] 𝕄, (∀ a ∈ A, σ a = a) → σ '' δ c₀ ∈ 𝒞) :
    ∃ G : Set (K → 𝕄), A.Definable L G ∧ c₀ ∈ G ∧ (δ '' G).Finite := by
  classical
  by_contra! hinf
  have hδ' : L.DefinableMap 𝕄 δ := Language.DefinableMap.set_iff.2
    ((Language.definableMap_iff_definable.2 (hδ.mono (subset_univ A))).comp
      (g := fun x : (K → 𝕄) × 𝕄 => Sum.elim x.1 fun _ => x.2) (by fun_prop))
  -- the members of `𝒞` that belong to the family are given by countably many tuples `c C`
  choose c hc using fun C : (𝒞 ∩ range δ : Set (Set 𝕄)) => C.2.2
  have : Countable (𝒞 ∩ range δ : Set (Set 𝕄)) := (h𝒞.mono inter_subset_left).to_subtype
  -- the conditions `δ x ≠ δ (c C)` need only countably many parameters
  choose B hB hB' using fun C => Language.DefinableMap.exists_finite_definable (L := L)
    (P := fun x : K → 𝕄 => ¬ δ x = δ (c C)) (by fun_prop)
  have hA' : #(A ∪ ⋃ C, B C : Set 𝕄) < κ :=
    (hA.union (countable_iUnion fun C => (hB C).countable)).le_aleph0.trans_lt hκ
  -- a tuple `x` with the same type over `A` as `c₀` such that `δ x` does not belong to `𝒞`
  obtain ⟨x, hx⟩ := h𝕄.isSaturated.iInter_nonempty hκ.le hA' (lift_mk_lt_of_finite hκ.le)
    (X := Sum.elim (fun G : {G : Set (K → 𝕄) // A.Definable L G ∧ c₀ ∈ G} => G.1)
      fun C => {x | ¬ δ x = δ (c C)})
    (Sum.rec (fun G => G.2.1.mono subset_union_left)
      fun C => (hB' C).mono ((subset_iUnion B C).trans subset_union_right))
    fun s => by
      obtain ⟨_, ⟨x, hx, rfl⟩, hxs⟩ := (hinf (⋂ G ∈ s.toLeft, G.1)
        (definable_biInter_finset (fun G => G.2.1) s.toLeft)
        (mem_iInter₂.2 fun G _ => G.2.2)).exists_notMem_finset (s.toRight.image fun C => δ (c C))
      refine ⟨x, mem_iInter₂.2 ?_⟩
      rintro (G | C) h
      · exact mem_iInter₂.1 hx G (Finset.mem_toLeft.2 h)
      · exact fun h' => hxs (Finset.mem_image.2 ⟨C, Finset.mem_toRight.2 h, h'.symm⟩)
  rw [mem_iInter] at hx
  have htp : L.SameTypeOver A c₀ x := Language.sameTypeOver_iff_forall_definable.2 fun G hG =>
    ⟨fun h => hx (.inl ⟨G, hG, h⟩),
      fun h => by_contra fun h' => hx (.inl ⟨Gᶜ, hG.compl, h'⟩) h⟩
  -- the set `δ x` is a conjugate of `δ c₀`, so it belongs to `𝒞`
  obtain ⟨σ, hσ, hσx⟩ := (h𝕄.sameTypeOver_iff_of_finite hκ.le (hA.le_aleph0.trans_lt hκ)).1 htp
  have hσδ : σ '' δ c₀ = δ x := by
    ext y
    have h := hδ.equiv_comp_mem_iff σ hσ (Sum.elim c₀ fun _ => σ.symm y)
    have hw : σ ∘ Sum.elim c₀ (fun _ : Unit => σ.symm y) = Sum.elim x fun _ => y := by
      rw [Sum.comp_elim, show σ ∘ c₀ = x from funext hσx]
      exact congrArg _ (funext fun _ => σ.apply_symm_apply y)
    rw [hw] at h
    refine Iff.trans ⟨?_, fun hy => ⟨σ.symm y, hy, σ.apply_symm_apply y⟩⟩ h.symm
    rintro ⟨z, hz, rfl⟩
    exact (σ.symm_apply_apply z).symm ▸ hz
  let C : (𝒞 ∩ range δ : Set (Set 𝕄)) := ⟨δ x, hσδ ▸ horb σ hσ, x, rfl⟩
  exact hx (.inr C) (hc C).symm

/-- A version with a formula. The parameters are a fixed tuple `p` and a tuple `a`. -/
theorem exists_formula_finite_image (h𝕄 : L.IsMonster κ 𝕄) (hκ : ℵ₀ < κ) {N K α : Type}
    [Finite N] [Finite K] [Finite α] {p : N → 𝕄} {δ : (K → 𝕄) → Set 𝕄}
    (hδ : (range p).Definable L {w : K ⊕ Unit → 𝕄 | w (.inr ()) ∈ δ (w ∘ .inl)}) {a : α → 𝕄}
    {c₀ : K → 𝕄} {𝒞 : Set (Set 𝕄)} (h𝒞 : 𝒞.Countable)
    (horb : ∀ σ : 𝕄 ≃[L] 𝕄, (∀ i, σ (p i) = p i) → (∀ i, σ (a i) = a i) → σ '' δ c₀ ∈ 𝒞) :
    ∃ ψ : L.Formula (K ⊕ N ⊕ α), ψ.Realize (Sum.elim c₀ (Sum.elim p a)) ∧
      (δ '' {c | ψ.Realize (Sum.elim c (Sum.elim p a))}).Finite := by
  have hsub : range p ⊆ range (Sum.elim p a) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩
  obtain ⟨G, hG, hc₀, hfin⟩ := exists_definable_finite_image h𝕄 hκ (countable_range _)
    (hδ.mono hsub) h𝒞 fun σ hσ => horb σ (fun i => hσ _ ⟨.inl i, rfl⟩) fun i => hσ _ ⟨.inr i, rfl⟩
  -- replace the parameters by variables
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 hG
  choose f hf using fun x : range (Sum.elim p a) => x.2
  have key (c : K → 𝕄) : (φ.relabel (Sum.elim (fun x => .inr (f x)) .inl)).Realize
      (Sum.elim c (Sum.elim p a)) ↔ φ.Realize (Sum.elim (↑) c) := by
    rw [Language.Formula.realize_relabel]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    rcases i with i | i
    · exact hf i
    · rfl
  refine ⟨_, (key c₀).2 hc₀, ?_⟩
  simpa only [key] using hfin

end P0052
