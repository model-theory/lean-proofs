module

public import Formalized.Common.NSOP1.ForkingCalculus
public import Formalized.Common.NSOP1.KimAmalgamation

/-!
# Kim-independence over two models

Let `𝕄` be a monster model in which no formula has the property SOP₁. We compare Kim-independence
over a small model `M` and over a larger small model `N`.

* `FirstOrder.Language.KimIndepModel.union_of_forkIndep`: if `X` is Kim-independent from `A` over
  `M` and the type of `G` over `M ∪ X ∪ A` does not fork over `M ∪ X`, then `X ∪ G` is
  Kim-independent from `A` over `M`.
* `FirstOrder.Language.KimIndepModel.exists_isLimitSeq`: if `a` is Kim-independent from `N` over
  `M`, then `a` starts a coheir sequence over `M` that is at the same time a sequence of
  Kim-independent tuples over `N` with the type of `a` over `N`.
* `FirstOrder.Language.KimIndepModel.trans`: **transitivity** for models: if `A` is Kim-independent
  from `N` over `M` and from `B` over `N`, then it is Kim-independent from `N ∪ B` over `M`.
* `FirstOrder.Language.kimSmall_iff_of_kimIndepModel_entries`: Kim-dividing is witnessed by all
  sequences of Kim-independent tuples of the same type.
* `FirstOrder.Language.kimSmall_iff_of_subset`: if `b` is Kim-independent from `N` over `M`, then
  `φ(x; b)` Kim-divides over `M` if and only if it Kim-divides over `N`.
* `FirstOrder.Language.KimIndepModel.exists_conjOver_models`: amalgamation of two types over models
  `N₀`, `N₁` that are Kim-independent over `M`, with Kim-independence over `N₀` and over `N₁`.

Transitivity is due to I. Kaplan and N. Ramsey, *Transitivity of Kim-independence*, Adv. Math. 379
(2021). As in their proof (Theorem 3.4 in arXiv:1901.07026), the main step is to find a sequence
that is generic over `M` and over `N` at the same time. The paper constructs it with trees. Here we
prove a stronger form of Lemma 3.2 of the paper
(`FirstOrder.Language.KimIndepModel.exists_realizesLimit`), in which the new tuple also realizes a
given limit type, and so no trees are needed. The theorem on sequences of Kim-independent tuples is
Theorem 5.1 of the same paper. The proof given here uses transitivity and a chain of models of
length `ω`, as in the proof of Theorem 7.7 of I. Kaplan and N. Ramsey, *On Kim-independence*
(arXiv:1702.03894v2), but not local character.
`FirstOrder.Language.KimIndepModel.union_of_forkIndep` is a version of Lemma 7.4 of that paper, with
the same proof.

The last theorem is the case of models of a theorem of B. Kim, *Weak canonical bases in NSOP₁
theories*, J. Symb. Log. 86 (2021), Theorem 2.7. The idea of its proof is the same: one amalgamates
sequences instead of single tuples (see Y. Bossut, *Looking for stabilizers in NSOP₁*, Model Theory
5 (2026), Lemma 2.15, or Lemma 15 in arXiv:2505.15573v4).
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {M N A B X G : Set 𝕄} {γ : Type u₁}
  {δ : Type u₂} {κ : Cardinal.{w}}

/-! ### Auxiliary lemmas -/

section Auxiliary

/-- **Dependent choice** in the form that is used here. Let `P n f x` be a condition on the first
`n` members of a sequence `f` and a further element `x`. If each finite sequence that satisfies
these conditions can be continued, then there is an infinite sequence that satisfies them. -/
private theorem exists_seq_of_forall_exists {β : Type*} [Nonempty β]
    (P : ℕ → (ℕ → β) → β → Prop) (hP : ∀ n f g x, (∀ i < n, f i = g i) → P n f x → P n g x)
    (h : ∀ n f, (∀ i < n, P i f (f i)) → ∃ x, P n f x) : ∃ f : ℕ → β, ∀ n, P n f (f n) := by
  classical
  choose! next hnext using h
  -- the value of `f` at `n` is chosen for a sequence that only depends on the earlier values
  let cut (n : ℕ) (f : ∀ i < n, β) (i : ℕ) : β :=
    if hi : i < n then f i hi else Classical.arbitrary β
  let f : ℕ → β := wellFounded_lt.fix fun n f => next n (cut n f)
  have hf (n : ℕ) : f n = next n (cut n fun i _ => f i) := wellFounded_lt.fix_eq _ n
  refine ⟨f, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hc (i : ℕ) (hi : i < n) : cut n (fun i _ => f i) i = f i := dite_eq_left hi
    rw [hf]
    refine hP n _ _ _ hc (hnext n _ fun i hi => ?_)
    rw [hc i hi]
    exact hP i _ _ _ (fun j hj => (hc j (hj.trans hi)).symm) (ih i hi)

end Auxiliary

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [IsNSOP1In L 𝕄] [IsModelSet L M]
  [SmallerThan κ M]

include κ

/-! ### Adding elements that are independent in the sense of nonforking -/

/-- If `X` is Kim-independent from `A` over `M` and `G` is independent from `A` over `M ∪ X` in the
sense of nonforking, then `X ∪ G` is Kim-independent from `A` over `M`. -/
theorem KimIndepModel.union_of_forkIndep [SmallerThan κ X] (h : L.KimIndepModel M X A)
    (h' : L.ForkIndep (M ∪ X) G A) : L.KimIndepModel M (X ∪ G) A := by
  refine .of_forall_finite_right fun A₀ hA₀ hfinA => .of_forall_finite_left fun Y hY hfinY => ?_
  have := hfinA.to_subtype
  have := (hfinY.inter_of_left G).to_subtype
  -- a coheir sequence that starts with `A₀` and is indiscernible over `M ∪ X`
  obtain ⟨a, ha, ha₀⟩ := exists_isCoheirSeq L M (Subtype.val : A₀ → 𝕄)
  have h₁ : L.KimIndepModel M X (range (a 0)) := by
    rw [ha₀, Subtype.range_coe]
    exact h.mono_right hA₀
  obtain ⟨σ, hσ, hσX, -⟩ := h₁.exists_fixes_isIndiscernibleSeq ha
  have hσ₀ : σ ∘ a 0 = Subtype.val :=
    (Equiv.fixes_range_iff.1 (hσ.mono subset_union_right)).trans ha₀
  -- we can also make it indiscernible over the finite part `Y ∩ G` of `G`
  have h₂ : L.ForkIndep (M ∪ X) (Y ∩ G) (range (σ ∘ a 0)) := by
    rw [hσ₀, Subtype.range_coe]
    exact (h'.mono_left inter_subset_right).mono_right hA₀
  obtain ⟨τ, hτ, hτX⟩ := h₂.exists_fixes_isIndiscernibleSeq hσX
  have hτ₀ : τ ∘ σ ∘ a 0 = Subtype.val :=
    (Equiv.fixes_range_iff.1 (hτ.mono subset_union_right)).trans hσ₀
  have key := ((ha.image_of_fixes (hσ.mono subset_union_left)).image_of_fixes
    (hτ.mono (subset_union_left.trans subset_union_left))).kimIndepModel (W := X ∪ Y ∩ G)
      (by rwa [← union_assoc]) 0
  refine key.mono (fun y hy => .inl ((hY hy).imp id fun hyG => ⟨hy, hyG⟩)) fun x hx =>
    .inr ⟨0, mem_Ici.2 le_rfl, ⟨x, hx⟩, congr_fun hτ₀ _⟩

/-- Over models nonforking implies Kim-independence. -/
theorem ForkIndep.kimIndepModel (h : L.ForkIndep M A B) : L.KimIndepModel M A B := by
  have h' : L.KimIndepModel M (∅ : Set 𝕄) B := (kimIndepModel_empty M B).symm
  have := h'.union_of_forkIndep (G := A) (by rwa [union_empty])
  rwa [empty_union] at this

variable [IsModelSet L N] [SmallerThan κ N] [SmallerThan κ γ] [SmallerThan κ δ]

/-! ### Sequences for two models -/

omit [IsModelSet L N] in
/-- The first step for the next theorem. Let `b₀, b₁, …` be a coheir sequence over `N` such that
`b₀` is Kim-independent from `N` over `M`. Then the assertion of the next theorem without its last
part is true for finitely many members of this sequence at the same time. -/
private theorem KimIndepModel.exists_realizesLimit_aux (hMN : M ⊆ N) {b : ℕ → δ → 𝕄}
    (hb : L.IsCoheirSeq N b) (hbN : L.KimIndepModel M (range (b 0)) N) {c : γ → 𝕄}
    (hc : L.KimIndepModel M (range c) N) {𝒰 : Ultrafilter (γ → 𝕄)}
    (h𝒰 : ∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ M) (hc𝒰 : L.RealizesLimit 𝒰 M c) (n : ℕ) :
    ∃ c' : γ → 𝕄, L.ConjOver N c c' ∧ ∀ j < n, L.RealizesLimit 𝒰 (M ∪ range (b j)) c' ∧
      L.KimIndepModel M (range (b j) ∪ range c') N := by
  -- each member is independent over `M` from `N` and the later members
  have hbi (i : ℕ) : L.KimIndepModel M (N ∪ entries b (Ioi i)) (range (b i)) := by
    obtain ⟨σ, hσ, hσi⟩ := hb.isIndiscernibleSeq.conjOver 0 i
    have h₁ : L.KimIndepModel M (range (b i)) N := by
      have := hbN.image_left kimSmall_isInvariant (hσ.mono (union_subset hMN Subset.rfl))
      rwa [← range_comp, hσi] at this
    refine h₁.symm.union_of_forkIndep ?_
    rw [union_eq_self_of_subset_left hMN, ← entries_singleton b i]
    exact (hb.coheirIndep_entries fun j hj k hk => by
      rw [mem_singleton_iff.1 hk]; exact hj).forkIndep
  -- we go down from `n` to `0`
  have key (k i : ℕ) (hik : i + k = n) : ∃ c' : γ → 𝕄, L.ConjOver N c c' ∧
      L.KimIndepModel M (range c') (N ∪ entries b (Ico i n)) ∧
      ∀ j ∈ Ico i n, L.RealizesLimit 𝒰 (M ∪ range (b j)) c' ∧
        L.KimIndepModel M (range (b j) ∪ range c') N := by
    induction k generalizing i with
    | zero =>
      obtain rfl : i = n := hik
      exact ⟨c, .refl _ _, by simpa using hc, by simp⟩
    | succ k ih =>
      obtain ⟨a, haN, ha, ha'⟩ := ih (i + 1) (by omega)
      obtain ⟨a', ha𝒰⟩ := FirstOrder.Language.exists_realizesLimit L 𝒰 (M ∪ range (b i))
      have haa' : L.ConjOver M a a' :=
        (haN.symm.mono hMN).trans (hc𝒰.conjOver (ha𝒰.mono subset_union_left))
      obtain ⟨a'', h₁, h₂, h₃, h₄⟩ := KimIndepModel.exists_conjOver_union haa' ha
        (ha𝒰.coheirIndep h𝒰).kimIndepModel ((hbi i).symm.mono_right
          (union_subset_union_right N (entries_mono fun j hj => hj.1)))
      have hi : Ico i n = insert i (Ico (i + 1) n) := by
        ext j
        simp only [mem_Ico, mem_insert_iff]
        omega
      refine ⟨a'', haN.trans (h₁.mono (subset_union_left.trans subset_union_right)), ?_, ?_⟩
      · rw [hi, entries_insert, union_left_comm]
        exact h₄
      · intro j hj
        rw [hi] at hj
        rcases hj with rfl | hj
        · obtain ⟨σ, hσ, rfl⟩ := h₂
          exact ⟨ha𝒰.image hσ, h₃.mono_right subset_union_left⟩
        · obtain ⟨σ, hσ, rfl⟩ := h₁
          have hσj : σ.Fixes (range (b j)) := hσ.mono ((range_subset_entries hj).trans
            (subset_union_right.trans subset_union_right))
          obtain ⟨h₅, h₆⟩ := ha' j hj
          refine ⟨h₅.image ((hσ.mono subset_union_left).union hσj), ?_⟩
          have := h₆.image_left kimSmall_isInvariant (hσ.mono (union_subset_union_right M
            subset_union_left))
          rwa [image_union, hσj.image_eq, ← range_comp] at this
  obtain ⟨c', h₁, -, h₂⟩ := key n 0 (zero_add n)
  exact ⟨c', h₁, fun j hj => h₂ j ⟨Nat.zero_le j, hj⟩⟩

/-- Let `b` and `c` be Kim-independent from `N` over `M`, and let `c` realize over `M` the limit
type of an ultrafilter `𝒰` that is concentrated on tuples from `M`. Then `c` has a conjugate `c'`
over `N` that realizes this limit type over `M` and `b`, such that `b, c'` is Kim-independent from
`N` over `M` and `c'` is Kim-independent from `b` over `N`. -/
theorem KimIndepModel.exists_realizesLimit (hMN : M ⊆ N) {b : δ → 𝕄} {c : γ → 𝕄}
    (hb : L.KimIndepModel M (range b) N) (hc : L.KimIndepModel M (range c) N)
    {𝒰 : Ultrafilter (γ → 𝕄)} (h𝒰 : ∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ M)
    (hc𝒰 : L.RealizesLimit 𝒰 M c) :
    ∃ c' : γ → 𝕄, L.ConjOver N c c' ∧ L.RealizesLimit 𝒰 (M ∪ range b) c' ∧
      L.KimIndepModel M (range b ∪ range c') N ∧ L.KimIndepModel N (range c') (range b) := by
  obtain ⟨y, hy, rfl⟩ := exists_isCoheirSeq L N b
  choose z hz hz' using KimIndepModel.exists_realizesLimit_aux hMN hy hb hc h𝒰 hc𝒰
  -- a limit of the tuples `z n` has these properties for all members of the sequence `y`
  obtain ⟨c₁, hc₁⟩ := FirstOrder.Language.exists_realizesLimit L (seqLimit z) (N ∪ entries y univ)
  have hyj (j : ℕ) : range (y j) ⊆ entries y univ := range_subset_entries (mem_univ j)
  have h₁ : L.ConjOver N c c₁ :=
    hc₁.conjOver_of_eventually subset_union_left (eventually_seqLimit 0 fun n _ => hz n)
  have h₂ (j : ℕ) : L.RealizesLimit 𝒰 (M ∪ range (y j)) c₁ :=
    hc₁.of_eventually (union_subset_union hMN (hyj j))
      (eventually_seqLimit (j + 1) fun n hn => (hz' n j hn).1)
  have h₃ (j : ℕ) : L.KimIndepModel M (range (y j) ∪ range c₁) N :=
    hc₁.indepOf_left (hMN.trans subset_union_left) ((hyj j).trans subset_union_right)
      subset_union_left fun X₀ hX₀ _ => eventually_seqLimit (j + 1) fun n hn =>
        (hz' n j hn).2.mono_left (union_subset_union_left _ hX₀)
  -- we make the sequence indiscernible over `N` and `c₁`
  obtain ⟨y', hy'⟩ := exists_isExtraction L y (N ∪ range c₁)
  have hyN (i : ℕ) : L.ConjOver N (y 0) (y i) := hy.isIndiscernibleSeq.conjOver 0 i
  have h₄ : L.ConjOver (M ∪ range c₁) (y 0) (y' 0) := hy'.conjOver (fun i =>
    (h₂ 0).conjOver_union_range (h₂ i) h𝒰 ((hyN i).mono hMN)) (union_subset_union_left _ hMN) 0
  have h₅ : L.RealizesLimit 𝒰 (M ∪ range (y' 0)) c₁ := by
    obtain ⟨τ, hτ, hτy⟩ := h₄
    have := (h₂ 0).image_of_fixes h𝒰 (hτ.mono subset_union_left)
    rwa [image_union, (hτ.mono subset_union_left).image_eq, ← range_comp, hτy,
      Equiv.fixes_range_iff.1 (hτ.mono subset_union_right)] at this
  have h₆ : L.KimIndepModel M (range c₁ ∪ range (y' 0)) N :=
    hy'.indepOf_left_apply (hMN.trans subset_union_left) subset_union_left subset_union_right
      (fun i => by rw [union_comm]; exact h₃ i) 0
  have h₇ : L.KimIndepModel N (range c₁) (range (y' 0)) :=
    ((hy.of_isExtraction hy' subset_union_left).kimIndepModel hy'.isIndiscernibleSeq 0).mono
      subset_union_left ((range_subset_entries (mem_Ici.2 le_rfl)).trans subset_union_right)
  -- finally we move the first member back to `y 0`
  have h₈ : L.ConjOver N (y 0) (y' 0) := hy'.conjOver hyN subset_union_left 0
  obtain ⟨σ, hσ, hσy⟩ := h₈.symm
  have hσM : σ.Fixes M := hσ.mono hMN
  refine ⟨σ ∘ c₁, h₁.trans ⟨σ, hσ, rfl⟩, ?_, ?_, ?_⟩
  · have := h₅.image_of_fixes h𝒰 hσM
    rwa [image_union, hσM.image_eq, ← range_comp, hσy] at this
  · have := h₆.image_of_fixes kimSmall_isInvariant hσM
    rwa [image_union, hσ.image_eq, ← range_comp, ← range_comp, hσy, union_comm] at this
  · have := h₇.image_of_fixes kimSmall_isInvariant hσ
    rwa [← range_comp, ← range_comp, hσy] at this

/-- Let `a` be Kim-independent from `N` over `M`, and let `𝒰` be an ultrafilter that is concentrated
on tuples from `M` whose limit type extends the type of `a` over `M`. Then `a` is the first member
of a Morley sequence of this limit type over `M` with the following properties. It is indiscernible
over `N`, each member is Kim-independent from the earlier ones over `N`, and all members together
are Kim-independent from `N` over `M`. -/
theorem KimIndepModel.exists_isLimitSeq (hMN : M ⊆ N) {a : γ → 𝕄}
    (ha : L.KimIndepModel M (range a) N) {𝒰 : Ultrafilter (γ → 𝕄)}
    (h𝒰 : ∀ᶠ x : γ → 𝕄 in 𝒰, ∀ i, x i ∈ M) (ha𝒰 : L.RealizesLimit 𝒰 M a) :
    ∃ c : ℕ → γ → 𝕄, L.IsLimitSeq 𝒰 M c ∧ c 0 = a ∧ L.IsIndiscernibleSeq N c ∧
      (∀ i, L.KimIndepModel N (range (c i)) (entries c (Iio i))) ∧
      L.KimIndepModel M (entries c univ) N := by
  have : Nonempty (γ → 𝕄) := ⟨a⟩
  -- we choose the members of a sequence with all properties except the indiscernibility over `N`
  obtain ⟨c, hc⟩ := exists_seq_of_forall_exists (fun n (f : ℕ → γ → 𝕄) x => L.ConjOver N a x ∧
      L.RealizesLimit 𝒰 (M ∪ entries f (Iio n)) x ∧
      L.KimIndepModel M (entries f (Iio n) ∪ range x) N ∧
      L.KimIndepModel N (range x) (entries f (Iio n))) (fun n f g x hfg h => by
    rwa [← entries_congr (s := Iio n) hfg]) fun n f hf => by
      have h₁ : L.KimIndepModel M (entries f (Iio n)) N := by
        cases n with
        | zero => exact ha.mono_left (by simp)
        | succ n =>
          rw [entries_Iio_succ]
          exact (hf n n.lt_succ_self).2.2.1
      have := KimIndepModel.exists_realizesLimit hMN (b := fun p : Iio n × γ => f p.1 p.2)
        (by rwa [range_prod_eq_entries]) ha h𝒰 ha𝒰
      rwa [range_prod_eq_entries] at this
  have hcM : L.IsLimitSeq 𝒰 M c := fun n => (hc n).2.1
  have hcN : L.KimIndepModel M (entries c univ) N := by
    rw [entries_univ_eq_iUnion]
    exact .iUnion_left (Monotone.directed_le fun i j hij => entries_mono (Iio_subset_Iio hij))
      fun n => (hc n).2.2.1.mono_left subset_union_left
  -- we make this sequence indiscernible over `N`, and we move the first member back to `a`
  obtain ⟨c', hc'⟩ := exists_isExtraction L c N
  obtain ⟨σ, hσ, hσc⟩ := hc'.exists_fixes (hcM.isIndiscernibleSeq h𝒰) hMN
  have h₂ : L.IsLimitSeq 𝒰 M c' := by
    have := hcM.image_of_fixes h𝒰 hσ
    rwa [show (fun i => σ ∘ c i) = c' from funext hσc] at this
  have h₃ (i : ℕ) : L.ConjOver N a (c' i) := hc'.conjOver (fun i => (hc i).1) Subset.rfl i
  have h₄ (i : ℕ) : L.KimIndepModel N (entries c' (Iio i)) (range (c' i)) :=
    hc'.indepOf_entries_apply kimSmall_isInvariant (fun i => (hc 0).1.symm.trans (hc i).1)
      Subset.rfl (fun i => (hc i).2.2.2.symm) i
  have h₅ : L.KimIndepModel M (∅ ∪ entries c' univ) N :=
    hc'.indepOf_left hMN Subset.rfl (empty_subset _) (by rwa [empty_union])
  rw [empty_union] at h₅
  obtain ⟨τ, hτ, hτa⟩ := (h₃ 0).symm
  refine ⟨fun i => τ ∘ c' i, h₂.image_of_fixes h𝒰 (hτ.mono hMN), hτa, ?_, fun i => ?_, ?_⟩
  · have := hc'.isIndiscernibleSeq.image τ
    rwa [hτ.image_eq] at this
  · have := (h₄ i).symm.image_of_fixes kimSmall_isInvariant hτ
    rwa [← range_comp, image_entries] at this
  · have := h₅.image_of_fixes kimSmall_isInvariant (hτ.mono hMN)
    rwa [hτ.image_eq, image_entries] at this

/-! ### Transitivity -/

/-- Let `z₀, z₁, …` be tuples of the same type over `M` such that each `zⱼ` is Kim-independent from
the earlier ones, and let `b` be Kim-independent from `z₀`. Then some tuple `b'` has together with
each `zⱼ` the type of `b` and `z₀` over `M`. -/
theorem KimIndepModel.exists_forall_conjOver {z : ℕ → γ → 𝕄} (hz : ∀ j, L.ConjOver M (z 0) (z j))
    (hz' : ∀ j, L.KimIndepModel M (range (z j)) (entries z (Iio j))) {b : δ → 𝕄}
    (hb : L.KimIndepModel M (range b) (range (z 0))) :
    ∃ b' : δ → 𝕄, ∀ j, L.ConjOver M (Sum.elim b (z 0)) (Sum.elim b' (z j)) := by
  choose σ hσ hσz using hz
  have hσb (j : ℕ) : L.ConjOver M (Sum.elim b (z 0)) (Sum.elim (σ j ∘ b) (z j)) :=
    ⟨σ j, hσ j, by rw [Sum.comp_elim, hσz]⟩
  -- by the independence theorem there is such a tuple for each finite part of the sequence
  have key (n : ℕ) : ∃ b' : δ → 𝕄, L.ConjOver M b b' ∧
      L.KimIndepModel M (range b') (entries z (Iio n)) ∧
      ∀ j < n, L.ConjOver (M ∪ range (z j)) (σ j ∘ b) b' := by
    induction n with
    | zero => exact ⟨b, .refl _ _, hb.mono_right (by simp), by simp⟩
    | succ n ih =>
      obtain ⟨b', h₁, h₂, h₃⟩ := ih
      have h₄ : L.KimIndepModel M (range (σ n ∘ b)) (range (z n)) := by
        have := hb.image_of_fixes kimSmall_isInvariant (hσ n)
        rwa [← range_comp, ← range_comp, hσz] at this
      obtain ⟨b'', h₅, h₆, h₇⟩ := KimIndepModel.exists_conjOver
        (h₁.symm.trans ⟨σ n, hσ n, rfl⟩) h₂ h₄ (hz' n).symm
      refine ⟨b'', h₁.trans (h₅.mono subset_union_left), by rwa [entries_Iio_succ], fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact (h₃ j hj).trans (h₅.mono (union_subset_union_right M (range_subset_entries hj)))
      · exact h₆
  -- we take a limit
  choose w _ _ hw using key
  obtain ⟨b', hb'⟩ := FirstOrder.Language.exists_realizesLimit L (seqLimit w) (M ∪ entries z univ)
  refine ⟨b', fun j => (hσb j).trans (conjOver_sumElim_iff.2 ?_)⟩
  exact hb'.conjOver_of_eventually
    (union_subset_union_right M (range_subset_entries (mem_univ j)))
    (eventually_seqLimit (j + 1) fun n hn => hw n j hn)

omit [IsModelSet L M] in
/-- Let `a₀, a₁, …` be a coheir sequence over `M`. If some tuple `w'` has together with each `aᵢ`
the type of `w` and `a₀` over `M`, then `w` is Kim-independent from `a₀` over `M`. -/
theorem IsCoheirSeq.kimIndepModel_of_forall_conjOver {a : ℕ → γ → 𝕄} (ha : L.IsCoheirSeq M a)
    {w w' : δ → 𝕄} (h : ∀ i, L.ConjOver M (Sum.elim (a 0) w) (Sum.elim (a i) w')) :
    L.KimIndepModel M (range w) (range (a 0)) := by
  obtain ⟨a', ha'⟩ := exists_isExtraction L a (M ∪ range w')
  have h₁ (i : ℕ) : L.ConjOver (M ∪ range w') (a 0) (a i) :=
    conjOver_sumElim_iff.1 ((h 0).symm.trans (h i))
  have h₂ : L.ConjOver (M ∪ range w') (a 0) (a' 0) := ha'.conjOver h₁ Subset.rfl 0
  have h₃ : L.KimIndepModel M (range w') (range (a' 0)) :=
    ((ha.of_isExtraction ha' subset_union_left).kimIndepModel ha'.isIndiscernibleSeq 0).mono
      subset_union_left ((range_subset_entries (mem_Ici.2 le_rfl)).trans subset_union_right)
  obtain ⟨σ, hσ, hσa⟩ := ((h 0).trans (conjOver_sumElim_iff.2 h₂)).symm
  rw [Sum.comp_elim, Sum.elim_eq_iff] at hσa
  have := h₃.image_of_fixes kimSmall_isInvariant hσ
  rwa [← range_comp, ← range_comp, hσa.1, hσa.2] at this

/-- **Transitivity** of Kim-independence for models `M ⊆ N`. -/
theorem KimIndepModel.trans (hMN : M ⊆ N) (h : L.KimIndepModel M A N) (h' : L.KimIndepModel N A B) :
    L.KimIndepModel M A (N ∪ B) := by
  refine .of_forall_finite_left fun A₀ hA₀ hfinA => .of_forall_finite_right fun Y hY hfinY => ?_
  have := hfinA.to_subtype
  have := (hfinY.inter_of_left B).to_subtype
  let a : A₀ → 𝕄 := Subtype.val
  let b : ↥(Y ∩ B) → 𝕄 := Subtype.val
  have ha : range a = A₀ := Subtype.range_coe
  have hb : range b = Y ∩ B := Subtype.range_coe
  -- a sequence that is a coheir sequence over `M` and Kim-independent over `N`
  obtain ⟨𝒰, h𝒰, ha𝒰⟩ := exists_ultrafilter_of_isModelSet L M a
  obtain ⟨c, hc, hc₀, hcN, hc', -⟩ :=
    KimIndepModel.exists_isLimitSeq hMN (by rw [ha]; exact h.mono_left hA₀) h𝒰 ha𝒰
  -- a copy of `b` that has with each member of this sequence the type of `b` and `a` over `N`
  obtain ⟨b', hb'⟩ := KimIndepModel.exists_forall_conjOver (b := b) (hcN.conjOver 0) hc' (by
    rw [hb, hc₀, ha]
    exact (h'.symm.mono_left inter_subset_right).mono_right hA₀)
  -- the elements of `N` can be added to `b`
  have key := (hc.isCoheirSeq h𝒰).kimIndepModel_of_forall_conjOver
    (w := Sum.elim (Subtype.val : N → 𝕄) b) (w' := Sum.elim Subtype.val b') fun i => by
      obtain ⟨σ, hσ, hσb⟩ := hb' i
      rw [Sum.comp_elim, Sum.elim_eq_iff] at hσb
      refine ⟨σ, hσ.mono hMN, ?_⟩
      rw [Sum.comp_elim, Sum.comp_elim, hσb.1, hσb.2, hσ.comp_eq fun i => i.2]
  rw [hc₀, ha, Sum.elim_range, Subtype.range_coe, hb] at key
  exact key.symm.mono_right fun y hy => (hY hy).imp id fun hyB => ⟨hy, hyB⟩

/-! ### Kim-dividing along sequences of Kim-independent tuples -/

/-- Let `z₀, z₁, …` be a sequence of small tuples such that each `zⱼ` is Kim-independent from the
earlier ones over `M`. Then there are small models `Q₀ ⊆ Q₁ ⊆ …` that contain `M` such that `zⱼ`
lies in `Qⱼ₊₁` and is Kim-independent from `Qⱼ` over `M`. -/
theorem exists_monotone_isModelSet {z : ℕ → γ → 𝕄}
    (hz : ∀ j, L.KimIndepModel M (range (z j)) (entries z (Iio j))) :
    ∃ Q : ℕ → Set 𝕄, Monotone Q ∧ (∀ j, IsModelSet L (Q j)) ∧ (∀ j, SmallerThan κ (Q j)) ∧
      M ⊆ Q 0 ∧ ∀ j, range (z j) ⊆ Q (j + 1) ∧ L.KimIndepModel M (range (z j)) (Q j) := by
  -- We move the sequence step by step. A state consists of an automorphism over `M` and of a small
  -- model that contains the images of the first `n` members.
  let S (n : ℕ) : Type w := {p : (𝕄 ≃[L] 𝕄) × Set 𝕄 // p.1.Fixes M ∧ IsModelSet L p.2 ∧
    SmallerThan κ p.2 ∧ M ⊆ p.2 ∧ entries (fun i => p.1 ∘ z i) (Iio n) ⊆ p.2}
  have step (n : ℕ) (p : S n) : ∃ q : S (n + 1), (∀ i < n, q.1.1 ∘ z i = p.1.1 ∘ z i) ∧
      p.1.2 ⊆ q.1.2 ∧ L.KimIndepModel M (range (q.1.1 ∘ z n)) p.1.2 := by
    obtain ⟨⟨σ, Q⟩, hσ, hQ, hQκ, hMQ, hzQ⟩ := p
    have h₁ : L.KimIndepModel M (range (σ ∘ z n)) (entries (fun i => σ ∘ z i) (Iio n)) := by
      have := (hz n).image_of_fixes kimSmall_isInvariant hσ
      rwa [← range_comp, image_entries] at this
    obtain ⟨τ, hτ, h₂⟩ := h₁.exists_fixes (kimSmall_isIdealAt M) Q
    have hτz (i : ℕ) (hi : i < n) : τ ∘ σ ∘ z i = σ ∘ z i := Equiv.fixes_range_iff.1
      (hτ.mono ((range_subset_entries (a := fun i => σ ∘ z i) hi).trans subset_union_right))
    obtain ⟨Q', hQ', hQ'κ, h₃⟩ := exists_isModelSet_superset (L := L) (Q ∪ range (τ ∘ σ ∘ z n))
    refine ⟨⟨(τ.comp σ, Q'), (hτ.mono subset_union_left).comp hσ, hQ', hQ'κ,
      (hMQ.trans subset_union_left).trans h₃, ?_⟩, hτz, subset_union_left.trans h₃, ?_⟩
    · rw [entries_Iio_succ]
      refine union_subset ?_ (subset_union_right.trans h₃)
      rw [entries_congr (a' := fun i => σ ∘ z i) hτz]
      exact hzQ.trans (subset_union_left.trans h₃)
    · rw [← range_comp] at h₂
      exact h₂.mono_right subset_union_right
  choose next h₁ h₂ h₃ using step
  let F : ∀ n, S n := fun n => Nat.rec (⟨(Equiv.refl L 𝕄, M), .refl M, inferInstance, inferInstance,
    Subset.rfl, by simp⟩ : S 0) next n
  -- the image of `z i` does not change after the step `i + 1`
  have hF (i k : ℕ) : (F (i + 1 + k)).1.1 ∘ z i = (F (i + 1)).1.1 ∘ z i := by
    induction k with
    | zero => rfl
    | succ k ih => exact (h₁ _ (F (i + 1 + k)) i (by omega)).trans ih
  obtain ⟨σ, hσ, hσz⟩ := exists_fixes_of_forall_lt (C := M) (z := z)
    (z' := fun i => (F (i + 1)).1.1 ∘ z i) fun n => ⟨(F n).1.1, (F n).2.1, fun i hi => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi
      rw [show i + k + 1 = i + 1 + k by omega, hF]⟩
  have hz' (j : ℕ) : z j = σ.symm ∘ (F (j + 1)).1.1 ∘ z j := by
    rw [← hσz, Equiv.symm_comp_comp]
  refine ⟨fun n => σ.symm '' (F n).1.2, monotone_nat_of_le_succ fun n => image_mono (h₂ n (F n)),
    fun j => ?_, fun j => ?_, hσ.symm.image_eq.symm.subset, fun j => ⟨?_, ?_⟩⟩
  · have := (F j).2.2.1
    infer_instance
  · have := (F j).2.2.2.1
    infer_instance
  · rw [hz' j, range_comp]
    exact image_mono ((range_subset_entries (a := fun i => (F (j + 1)).1.1 ∘ z i)
      (mem_Iio.2 j.lt_succ_self)).trans (F (j + 1)).2.2.2.2.2)
  · have := (h₃ j (F j)).image_of_fixes kimSmall_isInvariant hσ.symm
    rw [hz' j, range_comp]
    exact this

/-- Let `z₀, z₁, …` be a sequence of tuples of the same type over `M` such that each `zⱼ` is
Kim-independent from the earlier ones. The formula `φ(x; z₀)` Kim-divides over `M` if and only if no
tuple satisfies all formulas `φ(x; zⱼ)`. -/
theorem kimSmall_iff_of_kimIndepModel_entries {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)}
    {z : ℕ → Fin m → 𝕄} (hz : ∀ j, L.ConjOver M (z 0) (z j))
    (hz' : ∀ j, L.KimIndepModel M (range (z j)) (entries z (Iio j))) :
    kimSmall L 𝕄 M φ (z 0) ↔ ¬ ∃ a, ∀ j, φ.Realize (Sum.elim a (z j)) := by
  refine ⟨?_, fun h => by_contra fun hφ => h ?_⟩
  · rintro hφ ⟨c, hc⟩
    -- a chain of models along the sequence, with union `Q`
    obtain ⟨Q, hQ, hQm, hQκ, hMQ, hzQ⟩ := exists_monotone_isModelSet hz'
    have : IsModelSet L (⋃ j, Q j) := .iUnion_of_monotone hQ
    have hMQ' : M ⊆ ⋃ j, Q j := hMQ.trans (subset_iUnion Q 0)
    -- a limit `y` of the sequence over `Q` and `c`
    obtain ⟨y, hy⟩ := FirstOrder.Language.exists_realizesLimit L (seqLimit z)
      ((⋃ j, Q j) ∪ range c)
    have hyM : L.ConjOver M (z 0) y := hy.conjOver_of_eventually (hMQ'.trans subset_union_left)
      (eventually_seqLimit 0 fun j _ => hz j)
    have h₁ : L.KimIndepModel M (range y) (⋃ j, Q j) := .iUnion_right hQ.directed_le fun j => by
      have := hy.indepOf_left (J := kimSmall L 𝕄) (E := M) (X := ∅) (Y := Q j)
        (hMQ'.trans subset_union_left) (empty_subset _)
        ((subset_iUnion Q j).trans subset_union_left) fun X₀ hX₀ _ =>
          eventually_seqLimit j fun i hi => by
            rw [subset_empty_iff.1 hX₀, empty_union]
            exact (hzQ i).2.mono_right (hQ hi)
      rwa [empty_union] at this
    have h₂ : L.CoheirIndep (⋃ j, Q j) (range y) (range c) :=
      hy.coheirIndep (eventually_seqLimit 0 fun j _ i =>
        mem_iUnion.2 ⟨j + 1, (hzQ j).1 (mem_range_self i)⟩)
    -- by transitivity `c` is Kim-independent from `y` over `M`, but `φ(c; y)` is true
    have h₃ : L.KimIndepModel M (range c) (range y) :=
      (h₁.trans hMQ' h₂.kimIndepModel).symm.mono_left subset_union_right
    refine h₃ φ c y mem_range_self (fun i => .inr (mem_range_self i)) ?_
      ((kimSmall_isInvariant.iff_of_conjOver hyM).2 hφ)
    have := (hy.realize_iff (φ.relabel Sum.swap) (b := c)
      fun i => .inr (mem_range_self i)).2 (eventually_seqLimit 0 fun j _ => by
        rw [Formula.realize_relabel, Sum.elim_swap]
        exact hc j)
    rwa [Formula.realize_relabel, Sum.elim_swap] at this
  · obtain ⟨a, ha, ha'⟩ := (kimSmall_isIdealAt M).exists_realize hφ ∅
    obtain ⟨a', ha''⟩ := KimIndepModel.exists_forall_conjOver hz hz'
      (ha'.mono_right subset_union_left)
    exact ⟨a', fun j => ((ha'' j).realize_formula_iff φ).1 ha⟩

/-- Let `b` be Kim-independent from `N` over `M`. Then `φ(x; b)` Kim-divides over `M` if and only if
it Kim-divides over `N`. -/
theorem kimSmall_iff_of_subset (hMN : M ⊆ N) {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)}
    {b : Fin m → 𝕄} (hb : L.KimIndepModel M (range b) N) :
    kimSmall L 𝕄 M φ b ↔ kimSmall L 𝕄 N φ b := by
  obtain ⟨𝒰, h𝒰, hb𝒰⟩ := exists_ultrafilter_of_isModelSet L M b
  obtain ⟨c, hc, rfl, hcN, hc', -⟩ := KimIndepModel.exists_isLimitSeq hMN hb h𝒰 hb𝒰
  rw [kimSmall_iff_of_isCoheirSeq (hc.isCoheirSeq h𝒰),
    kimSmall_iff_of_kimIndepModel_entries (hcN.conjOver 0) hc']

/-- Let `z₀, z₁, …` be a sequence that is indiscernible over `M ∪ W` such that each `zⱼ` is
Kim-independent from the earlier ones over `M`. Then `W` is Kim-independent from `z₀` over `M`. -/
theorem KimIndepModel.of_isIndiscernibleSeq {z : ℕ → γ → 𝕄} {W : Set 𝕄}
    (hz : L.IsIndiscernibleSeq (M ∪ W) z)
    (hz' : ∀ j, L.KimIndepModel M (range (z j)) (entries z (Iio j))) :
    L.KimIndepModel M W (range (z 0)) := by
  intro n m φ a b ha hb hφ
  -- the tuple `b` is a part of `M` and `z 0`; let `d j` be the corresponding part of `M` and `z j`
  obtain ⟨g, rfl⟩ := exists_sumElim_comp_eq hb
  let d (j : ℕ) : Fin m → 𝕄 := Sum.elim (Subtype.val : M → 𝕄) (z j) ∘ g
  have hd (j : ℕ) : range (d j) ⊆ M ∪ range (z j) := range_subset_iff.2 (sumElim_comp_mem g)
  have hσ (j : ℕ) : ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (M ∪ range a) ∧ σ ∘ d 0 = d j := by
    obtain ⟨σ, hσ, hσz⟩ :=
      (hz.mono (union_subset_union_right M (range_subset_iff.2 ha))).conjOver 0 j
    refine ⟨σ, hσ, ?_⟩
    rw [← Function.comp_assoc, Sum.comp_elim, hσz,
      (hσ.mono subset_union_left).comp_eq fun i => i.2]
  rw [kimSmall_iff_of_kimIndepModel_entries (z := d), not_not]
  · refine ⟨a, fun j => ?_⟩
    obtain ⟨σ, hσ, hσd⟩ := hσ j
    rw [← hσd, ← Equiv.fixes_range_iff.1 (hσ.mono subset_union_right), ← Sum.comp_elim]
    exact (σ.sameType _ φ).1 hφ
  · exact fun j => (hσ j).imp fun σ h => ⟨h.1.mono subset_union_left, h.2⟩
  · -- by symmetry the elements of `M` may be added on the left side
    refine fun j => (KimIndepModel.symm (hz' j).symm.union_base).mono (hd j) ?_
    rintro _ ⟨i, hi, k, rfl⟩
    exact (hd i (mem_range_self k)).imp id fun h => range_subset_entries hi h

/-! ### Amalgamation -/

variable {N₀ N₁ : Set 𝕄} [IsModelSet L N₀] [IsModelSet L N₁] [SmallerThan κ N₀] [SmallerThan κ N₁]

/-- **Amalgamation over two models.** Let `N₀` and `N₁` be models that contain `M` and are
Kim-independent over `M`. Let `z₀` and `z₁` have the same type over `M`, and let `zᵢ` be
Kim-independent from `Nᵢ` over `M`. Then some tuple `z` has the type of `zᵢ` over `Nᵢ` for
`i = 0, 1`, and `z` is Kim-independent from `N₁` over `N₀` and from `N₀` over `N₁`. -/
theorem KimIndepModel.exists_conjOver_models (h₀ : M ⊆ N₀) (h₁ : M ⊆ N₁)
    (h : L.KimIndepModel M N₀ N₁) {z₀ z₁ : γ → 𝕄} (hz : L.ConjOver M z₀ z₁)
    (hz₀ : L.KimIndepModel M (range z₀) N₀) (hz₁ : L.KimIndepModel M (range z₁) N₁) :
    ∃ z : γ → 𝕄, L.ConjOver N₀ z₀ z ∧ L.ConjOver N₁ z₁ z ∧ L.KimIndepModel N₀ (range z) N₁ ∧
      L.KimIndepModel N₁ (range z) N₀ := by
  obtain ⟨𝒰, h𝒰, hz𝒰₀⟩ := exists_ultrafilter_of_isModelSet L M z₀
  have hz𝒰₁ : L.RealizesLimit 𝒰 M z₁ := by
    obtain ⟨σ, hσ, rfl⟩ := hz
    exact hz𝒰₀.image hσ
  obtain ⟨s₀, hs₀, rfl, hsN₀, hs₀', hsM₀⟩ := KimIndepModel.exists_isLimitSeq h₀ hz₀ h𝒰 hz𝒰₀
  obtain ⟨s₁, hs₁, rfl, hsN₁, hs₁', hsM₁⟩ := KimIndepModel.exists_isLimitSeq h₁ hz₁ h𝒰 hz𝒰₁
  -- the two sequences are conjugate over `M`, and we amalgamate them
  rw [entries_univ] at hsM₀ hsM₁
  obtain ⟨s, h₀s, h₁s, -⟩ := KimIndepModel.exists_conjOver (hs₀.conjOver hs₁ h𝒰) hsM₀ hsM₁ h
  obtain ⟨s', hs'⟩ := exists_isExtraction L (fun i k => s (i, k)) (N₀ ∪ N₁)
  have key {N : Set 𝕄} [IsModelSet L N] [SmallerThan κ N] {t : ℕ → γ → 𝕄} (hN : N ⊆ N₀ ∪ N₁)
      (ht : L.IsIndiscernibleSeq N t)
      (ht' : ∀ i, L.KimIndepModel N (range (t i)) (entries t (Iio i)))
      (hts : L.ConjOver N (fun p : ℕ × γ => t p.1 p.2) s) :
      L.ConjOver N (t 0) (s' 0) ∧ L.KimIndepModel N (range (s' 0)) (N₀ ∪ N₁) := by
    obtain ⟨σ, hσ, rfl⟩ := hts
    have h₂ : L.IsIndiscernibleSeq N fun i k => (σ ∘ fun p : ℕ × γ => t p.1 p.2) (i, k) := by
      have := ht.image σ
      rwa [hσ.image_eq] at this
    obtain ⟨τ, hτ, hτs⟩ := hs'.exists_fixes h₂ hN
    have h₃ (i : ℕ) : (τ.comp σ) ∘ t i = s' i := hτs i
    refine ⟨⟨τ.comp σ, hτ.comp hσ, h₃ 0⟩, KimIndepModel.symm (.of_isIndiscernibleSeq
      (hs'.isIndiscernibleSeq.mono (union_subset hN Subset.rfl)) fun j => ?_)⟩
    have := (ht' j).image_of_fixes kimSmall_isInvariant (hτ.comp hσ)
    rwa [← range_comp, image_entries, h₃, funext h₃] at this
  obtain ⟨h₂, h₃⟩ := key subset_union_left hsN₀ hs₀' (h₀s.mono subset_union_right)
  obtain ⟨h₄, h₅⟩ := key subset_union_right hsN₁ hs₁' (h₁s.mono subset_union_right)
  exact ⟨s' 0, h₂, h₄, h₃.mono_right subset_union_right, h₅.mono_right subset_union_left⟩

end FirstOrder.Language
