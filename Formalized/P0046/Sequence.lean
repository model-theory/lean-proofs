module

public import Formalized.P0046.Amalgamation
public import Formalized.P0046.SmallParts

/-!
# Global types that do not fork over a model of singular size

Let `T` be an NTP₂ theory, `𝕄` a monster model of `T`, and `p` a global type that does not fork over
the small model `M`.

* `FirstOrder.Language.GlobalType.NonforkingOver.exists_conj_of_isMorleySequence`: the main step.
  Let `φ(x; b)` be a formula in `p`, and let `N` be a subset of `M` as in the next statement. A
  finite part of a Morley sequence of `p` over `M` has a conjugate over `M` such that `φ(x; b)` is
  true for prescribed members, and for all other members the type over `M`, `b` and the previous
  members does not fork over `N`. This uses the amalgamation theorem.
* `FirstOrder.Language.GlobalType.NonforkingOver.of_isMorleySequence`: whether `p` forks over a
  subset `N` of `M` can be seen on one Morley sequence of `p` over `M`. If no formula in `p` with
  parameters from `M` and the sequence forks over `N`, then `p` does not fork over `N`.
* `FirstOrder.Language.GlobalType.NonforkingOver.exists_le_nonforkingOver`: if the size of `M` is at
  most the singular cardinal `μ` and the size of `T` is less than the cofinality of `μ`, then `p`
  does not fork over an elementary submodel of `M` of size less than `μ`.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language.GlobalType

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type w} [L.Structure 𝕄] {κ μ : Cardinal.{w}}
  {n m : ℕ} {p : L.GlobalType 𝕄 (Fin n)}

/-- Let `N` be a subset of `B`, and suppose that no formula in the global type `p` with parameters
from `B` forks over `N`. If the tuple `a` realizes the restriction of `p` to `B`, then the type of
`a` over `B` does not fork over `N`. -/
theorem Realizes.forkIndep {N B : Set 𝕄} {a : Fin n → 𝕄} (ha : p.Realizes B a) (hNB : N ⊆ B)
    (h : ∀ ⦃m : ℕ⦄ (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → 𝕄), (∀ i, b i ∈ B) →
      p.Contains φ b → ¬ φ.Forks b N) : L.ForkIndep N (range a) B := by
  intro n' m φ d e hd he hφ hf
  choose f hf' using hd
  obtain rfl : a ∘ f = d := funext hf'
  have he' (i : Fin m) : e i ∈ B := union_subset hNB Subset.rfl (he i)
  refine h _ e he' ((ha.realize_iff (φ.relabel (Sum.map f id)) e he').2 ?_) (hf.relabel_left f)
  rwa [Formula.realize_relabel, Sum.elim_comp_map]

variable [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

namespace NonforkingOver

/-- Let `p` be a global type that does not fork over the small model `M` of an NTP₂ theory, let
`u₀, u₁, …` be a Morley sequence of `p` over `M`, and let `N` be a subset of `M` such that no
formula in `p` with parameters from `M` and the sequence forks over `N`. Let `φ(x; b)` be a formula
in `p`, and let `K` be a set of numbers. Then for every number `r` there are tuples `v₀, v₁, …` such
that
* the tuples `v₀, …, vᵣ₋₁` and `u₀, …, uᵣ₋₁` are conjugate over `M`;
* the type of `v₀, …, vᵣ₋₁` over `M` and `b` does not fork over `M`;
* `φ(vⱼ; b)` is true for all `j < r` in `K`;
* the type of `vⱼ` over `M`, `b` and all `vᵢ` with `i < j` does not fork over `N`, for all `j < r`
  that are not in `K`. -/
theorem exists_conj_of_isMorleySequence (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] {M N : Set 𝕄}
    [IsModelSet L M] [SmallerThan κ M] (hNM : N ⊆ M) (hp : p.NonforkingOver M)
    {u : ℕ → Fin n → 𝕄} (hu : p.IsMorleySequence M u)
    (h : ∀ ⦃m : ℕ⦄ (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → 𝕄),
      (∀ i, b i ∈ M ∪ entries u univ) → p.Contains φ b → ¬ φ.Forks b N)
    {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} (hφ : p.Contains φ b) (K : Set ℕ) (r : ℕ) :
    ∃ v : ℕ → Fin n → 𝕄, (∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes M ∧ ∀ j < r, σ ∘ u j = v j) ∧
      L.ForkIndep M (entries v (Iio r)) (range b) ∧
      (∀ j < r, j ∈ K → φ.Realize (Sum.elim (v j) b)) ∧
      ∀ j < r, j ∉ K → L.ForkIndep N (range (v j)) (M ∪ range b ∪ entries v (Iio j)) := by
  have : SmallerThan κ N := .of_subset hNM
  induction r with
  | zero =>
    refine ⟨u, ⟨.refl L 𝕄, .refl M, by simp⟩, forkIndep_of_subset ?_ _, by simp, by simp⟩
    rintro _ ⟨j, hj, -⟩
    exact absurd hj (Nat.not_lt_zero j)
  | succ r ih =>
    obtain ⟨v, ⟨σ, hσ, hσv⟩, hvb, hvK, hvN⟩ := ih
    -- it is enough to find the next tuple
    suffices h' : ∃ w : Fin n → 𝕄,
        (∃ τ : 𝕄 ≃[L] 𝕄, τ.Fixes M ∧ (∀ j < r, τ ∘ u j = v j) ∧ τ ∘ u r = w) ∧
        L.ForkIndep M (range w) (range b ∪ entries v (Iio r)) ∧
        (r ∈ K → φ.Realize (Sum.elim w b)) ∧
        (r ∉ K → L.ForkIndep N (range w) (M ∪ range b ∪ entries v (Iio r))) by
      obtain ⟨w, ⟨τ, hτ, hτv, hτw⟩, hw, hwK, hwN⟩ := h'
      refine ⟨Function.update v r w, ⟨τ, hτ, fun j hj => ?_⟩, ?_, fun j hj hjK => ?_,
        fun j hj hjK => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [Function.update_of_ne hj.ne, hτv j hj]
        · rw [Function.update_self, hτw]
      · rw [entries_update_succ]
        exact hvb.trans_left ((hw.mono_base subset_union_left
          (union_subset_union_right _ subset_union_right)).mono_right subset_union_left)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [Function.update_of_ne hj.ne]
          exact hvK j hj hjK
        · rw [Function.update_self]
          exact hwK hjK
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [Function.update_of_ne hj.ne, entries_update_of_le _ _ hj.le]
          exact hvN j hj hjK
        · rw [Function.update_self, entries_update_of_le _ _ le_rfl]
          exact hwN hjK
    have hur : p.Realizes (M ∪ entries u (Iio r)) (u r) :=
      (hu r).mono (union_subset_union_right _ fun x ⟨j, hj, k, hk⟩ => ⟨j, hj, k, hk.symm⟩)
    by_cases hr : r ∈ K
    · -- the next tuple is given by the amalgamation theorem
      obtain ⟨c, hc⟩ := p.exists_realizes (BigMonster.isSaturated (L := L) (κ := κ))
        RegularUncountable.aleph0_lt.le (SmallerThan.lift_mk_lt κ (Fin n))
        (SmallerThan.mk_lt κ ↥(M ∪ (range b ∪ entries u (Iio r))))
      have hcM := (hp.forkIndep subset_union_left hc).mono_right subset_union_right
      have huc : L.ConjOver (M ∪ entries u (Iio r)) (u r) c :=
        conjOver_iff_sameTypeOver.2 fun χ => (hur.realize_iff χ _ fun i => i.2).symm.trans
          (hc.realize_iff χ _ fun i => union_subset_union_right _ subset_union_right i.2)
      have : Finite (Iio r) := (finite_lt_nat r).to_subtype
      rw [← range_prod_eq_entries u] at hcM huc
      rw [← range_prod_eq_entries v] at hvb
      obtain ⟨w, hw, hbw, huw⟩ := ForkIndep.exists_conjOver (κ := κ) hT hcM
        (b' := fun x : Iio r × Fin n => v x.1 x.2)
        ⟨σ, hσ, funext fun x => congrFun (hσv x.1 x.1.2) x.2⟩ hvb
      obtain ⟨τ, hτ, hτw⟩ := (conjOver_sumElim_left_iff.2 huc).trans huw
      refine ⟨w, ⟨τ, hτ, fun j hj => funext fun l => congrFun hτw (.inl (⟨j, hj⟩, l)),
        funext fun l => congrFun hτw (.inr l)⟩, ?_, fun _ => ?_, fun h => absurd hr h⟩
      · rwa [range_prod_eq_entries v] at hw
      · refine ((conjOver_sumElim_left_iff.1 hbw).realize_iff φ fun i => .inr ⟨i, rfl⟩).1 ?_
        exact (hc.realize_iff φ b fun i => .inr (.inl ⟨i, rfl⟩)).1 hφ
    · -- the next tuple is given by an extension of a nonforking type
      have hN : L.ForkIndep N (range (u r)) (M ∪ entries u (Iio r)) :=
        hur.forkIndep (hNM.trans subset_union_left) fun m χ e he =>
          h χ e fun i => union_subset_union_right _ (entries_mono (subset_univ _)) (he i)
      replace hN := hN.image_of_fixes forkSmall_isInvariant (hσ.mono hNM)
      rw [image_union, hσ.image_eq, image_entries, entries_congr hσv] at hN
      obtain ⟨ρ, hρ, hρN⟩ := hN.exists_fixes (κ := κ) (forkSmall_isIdealAt N) (range b)
      rw [← range_comp, ← range_comp] at hρN
      refine ⟨ρ ∘ σ ∘ u r, ⟨ρ.comp σ, (hρ.mono ?_).comp hσ, fun j hj => ?_, rfl⟩, ?_,
        fun h => absurd h hr, fun _ => hρN.mono_right ?_⟩
      · exact subset_union_of_subset_right subset_union_left _
      · rw [Equiv.comp_comp, hσv j hj]
        exact hρ.comp_eq fun l => .inr (.inr ⟨j, hj, l, rfl⟩)
      · refine (ForkIndep.mono_base hρN hNM ?_).mono_right ?_
        · exact subset_union_of_subset_right (subset_union_of_subset_left subset_union_left _) _
        · exact union_subset subset_union_right
            (subset_union_of_subset_left subset_union_right _)
      · exact union_subset (union_subset (subset_union_of_subset_left subset_union_left _)
          subset_union_right) (subset_union_of_subset_left subset_union_right _)

/-- **One Morley sequence is enough.** Let `p` be a global type that does not fork over the small
model `M` of an NTP₂ theory, let `u₀, u₁, …` be a Morley sequence of `p` over `M`, and let `N` be a
subset of `M` such that no formula in `p` with parameters from `M` and the sequence forks over `N`.
Then `p` does not fork over `N`. -/
theorem of_isMorleySequence (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] {M N : Set 𝕄} [IsModelSet L M]
    [SmallerThan κ M] (hNM : N ⊆ M) (hp : p.NonforkingOver M) {u : ℕ → Fin n → 𝕄}
    (hu : p.IsMorleySequence M u)
    (h : ∀ ⦃m : ℕ⦄ (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → 𝕄),
      (∀ i, b i ∈ M ∪ entries u univ) → p.Contains φ b → ¬ φ.Forks b N) :
    p.NonforkingOver N := by
  have : SmallerThan κ N := .of_subset hNM
  refine (nonforkingOver_iff_forall_not_divides (κ := κ)).2 fun m φ b hφ hd => ?_
  obtain ⟨k, hk⟩ := Formula.divides_iff_exists_dividesWith.1 hd
  obtain ⟨r, hr⟩ := hT.exists_forall_not_isSetsPattern (𝕄 := 𝕄) (κ := κ) φ k
  -- for every set `K` of indices we find a conjugate of `b` over `M`
  have key (K : Set (Fin r)) : ∃ b' : Fin m → 𝕄, (∀ j ∈ K, φ.Realize (Sum.elim (u j) b')) ∧
      φ.DividesWith k b' (entries (fun j : Fin r => u j) Kᶜ) := by
    obtain ⟨v, ⟨σ, -, hσv⟩, -, hvK, hvN⟩ :=
      hp.exists_conj_of_isMorleySequence (κ := κ) hT hNM hu h hφ (Fin.val '' K) r
    have hd' := hk.union_entries (κ := κ) (a := v) (J := {j | j < r ∧ j ∉ Fin.val '' K})
      (N := fun _ => N) (fun _ _ => Subset.rfl) (fun j hj => (hvN j hj.1 hj.2).mono_right
        (union_subset_union (union_subset_union_left _ hNM) (entries_mono inter_subset_right))) r
    refine ⟨σ.symm ∘ b, fun j hj => ?_, (hd'.image σ.symm).mono ?_⟩
    · have := hvK j j.2 ⟨j, hj, rfl⟩
      rw [← hσv j j.2] at this
      exact (σ.symm.realize_sumElim_symm (u j) b).1 this
    · rintro _ ⟨j, hj, l, rfl⟩
      refine ⟨v j l, .inr ⟨j, ⟨⟨j.2, ?_⟩, j.2⟩, l, rfl⟩, ?_⟩
      · rintro ⟨i, hi, hij⟩
        exact hj (Fin.val_injective hij ▸ hi)
      · rw [← hσv j j.2]
        exact σ.symm_apply_apply _
  choose b' hb' using key
  exact hr (fun j => u j) b' hb'

/-- **Global types over models of singular size.** Let `𝕄` be a monster model of the NTP₂ theory
`T`, and let `μ` be a singular cardinal such that the size of `T` is less than the cofinality of
`μ`. If the global type `p` does not fork over the small elementary substructure `M` of size at most
`μ`, then it does not fork over some elementary substructure `N ≼ M` of size less than `μ`. -/
theorem exists_le_nonforkingOver (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] (hμ : μ.IsSingular)
    (hμ₀ : ℵ₀ < μ.ord.cof) (hL : lift.{w} L.card < lift.{max u v} μ.ord.cof)
    {M : L.ElementarySubstructure 𝕄} [SmallerThan κ (M : Set 𝕄)] (hM : #M ≤ μ)
    (hp : p.NonforkingOver M) :
    ∃ N : L.ElementarySubstructure 𝕄, N ≤ M ∧ #N < μ ∧ p.NonforkingOver N := by
  obtain ⟨u, hu⟩ := exists_isMorleySequence (BigMonster.isSaturated (L := L) (κ := κ))
    RegularUncountable.aleph0_lt (SmallerThan.mk_lt κ (M : Set 𝕄)) p
  have hA : #↥((M : Set 𝕄) ∪ entries u univ) ≤ μ := by
    refine (mk_union_le _ _).trans (add_le_of_le hμ.aleph0_le hM ?_)
    rw [entries_univ]
    exact (countable_range _).le_aleph0.trans hμ.aleph0_le
  obtain ⟨N, hNM, hN, hf⟩ := hp.exists_le_forall_not_forks (κ := κ) hT hμ hμ₀ hL hA
  have : IsModelSet L (M : Set 𝕄) := ⟨M, rfl⟩
  exact ⟨N, hNM, hN, hp.of_isMorleySequence (κ := κ) hT (SetLike.coe_subset_coe.2 hNM) hu hf⟩

end NonforkingOver

end FirstOrder.Language.GlobalType
