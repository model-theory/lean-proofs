module

public import Formalized.Common.NSOP1.MorleyExistence

/-!
# Morley sequences over a set are coheir sequences over a model

Let `𝕄` be a monster model that satisfies the existence axiom, let `E` be a small set, and let
`c₀, c₁, …` be a Morley sequence over `E`. Then there is a small model `M` that contains `E`, such
that the type of `M` over `E` and the sequence does not fork over `E`, and such that `c₀, c₁, …` is
a coheir sequence over `M`. Moreover the whole sequence is the first member of a coheir sequence
over `M`. This is the theorem that connects Kim-independence over arbitrary sets with
Kim-independence over models. The first part is due to J. Dobrowolski, B. Kim and N. Ramsey,
*Independence over arbitrary sets in NSOP₁ theories*, Ann. Pure Appl. Logic 173 (2022); it is
Lemma 2.17 in the preprint arXiv:1909.08368.

* `FirstOrder.Language.IsMorleySequenceOver.exists_isCoheirSeq`: this theorem.
* `FirstOrder.Language.IsMorleySequenceOver.exists_isModelSet`: a more general form. The sequence
  `c` is extended to a family of tuples with an arbitrary small linear order `I` as its set of
  indices, and later members of this family are independent over `M` from earlier members in the
  sense of coheirs. The first theorem is the case where `I` is the lexicographic product of `ℕ` with
  itself: the members `Y₀, Y₁, …` of the coheir sequence are the rows of the family.

The proof in the paper chooses models that are maximal with respect to a variant of the fundamental
order. The proof here is more direct. We put infinitely many increasing sequences `… < w₂ < w₁ < w₀`
after `I` and extend `c` to a family `e` that is indiscernible over `E` and has this larger order as
its set of indices. The members of `e` that belong to `wₗ` are called the block number `l`. By
recursion we find small models `P₀ ⊆ P₁ ⊆ …` that contain `E` such that `Pₗ` contains the blocks
with numbers less than `l`, such that the family of all other members is indiscernible over `Pₗ`,
and such that the type of `Pₗ` over `E` and these members does not fork over `E`. Let `M` be the
union of these models. A formula with parameters from `M` has parameters from some `Pₗ`. If it is
true for some members of the family with indices in `I`, then it remains true if the last of these
members are replaced by members of the block number `l`. These lie in `Pₗ₊₁`, and so in `M`.
-/

@[expose] public section

universe u v w u₁ u₃

open Cardinal Set

namespace FirstOrder.Language

/-! ### Auxiliary lemmas -/

/-- Each small linear order `I` can be embedded in a small linear order that contains infinitely
many increasing sequences `w 0, w 1, …` after the image of `I` such that `w (l + 1)` lies before
`w l` for each `l`. -/
private theorem exists_linearOrder_blocks (κ : Cardinal.{w}) [RegularUncountable κ] (I : Type u₃)
    [LinearOrder I] [SmallerThan κ I] :
    ∃ (I' : Type u₃) (_ : LinearOrder I') (_ : SmallerThan κ I') (u : I → I') (w : ℕ → ℕ → I'),
      StrictMono u ∧ (∀ l, StrictMono (w l)) ∧ (∀ l i j, w (l + 1) i < w l j) ∧
        ∀ x l i, u x < w l i := by
  refine ⟨I ⊕ₗ (ℕᵒᵈ ×ₗ ℕ), inferInstance, ?_, fun x => toLex (.inl x),
    fun l i => toLex (.inr (toLex (OrderDual.toDual l, i))), Sum.Lex.inl_strictMono,
    fun l i j hij => ?_, fun l i j => ?_, fun x l i => Sum.Lex.inl_lt_inr _ _⟩
  · have : Countable (ℕᵒᵈ ×ₗ ℕ) := inferInstanceAs (Countable (ℕ × ℕ))
    exact inferInstanceAs (SmallerThan κ (I ⊕ (ℕᵒᵈ ×ₗ ℕ)))
  · exact Sum.Lex.inr_lt_inr_iff.2 (Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, hij⟩))
  · exact Sum.Lex.inr_lt_inr_iff.2
      (Prod.Lex.toLex_lt_toLex.2 (.inl (OrderDual.toDual_lt_toDual.2 l.lt_succ_self)))

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {γ : Type u₁} {κ : Cardinal.{w}}
  [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

section Families

variable [SmallerThan κ γ] {I : Type u₃} [LinearOrder I] {C E : Set 𝕄} {e : I → γ → 𝕄}
  {g : ℕ → I}

/-! ### Morley sequences over linear orders -/

/-- Let the family `e` be indiscernible over `E`. If `e (g 0), e (g 1), …` is a Morley sequence over
`E` for some indices `g 0 < g 1 < …`, then the type of each member of `e` over `E` and the earlier
members does not fork over `E`. -/
theorem IsMorleySequenceOver.forkIndep_range_entries [SmallerThan κ E]
    (hc : L.IsMorleySequenceOver E fun i => e (g i)) (he : L.IsIndiscernibleSeq E e)
    (hg : StrictMono g) (x : I) : L.ForkIndep E (range (e x)) (entries e (Iio x)) := by
  refine IndepOf.entries_right fun F hF hfin => ?_
  have := hfin.to_subtype
  obtain ⟨q, hq⟩ := exists_strictMonoOn_nat (hfin.insert x)
  obtain ⟨σ, hσ, hσe⟩ := he.exists_fixes_of_strictMonoOn hg hq
  have hx := mem_insert x F
  refine (((isMorleySequenceOver_iff.1 hc).2 (q x)).image_of_fixes forkSmall_isInvariant hσ).mono ?_
    (subset_union_of_subset_right ?_ _)
  · rintro _ ⟨k, rfl⟩
    exact ⟨_, mem_range_self k, hσe x hx k⟩
  · rintro _ ⟨y, hy, k, rfl⟩
    have hy' := mem_insert_of_mem x hy
    exact ⟨_, ⟨q y, hq hy' hx (hF hy), k, rfl⟩, hσe y hy' k⟩

/-! ### The chain of models -/

variable [HasExistenceIn L 𝕄]

/-- Let the family `e` be indiscernible over the small set `C`, let `E` be a subset of `C`, and
suppose that the type of `C` over `E` and all members of `e` does not fork over `E`. Under the
existence axiom `C` is contained in a small model with the same two properties. -/
theorem IsIndiscernibleSeq.exists_isModelSet [SmallerThan κ I] [SmallerThan κ C]
    (he : L.IsIndiscernibleSeq C e) (hg : StrictMono g) (hE : E ⊆ C)
    (h : L.ForkIndep E C (entries e univ)) :
    ∃ P : Set 𝕄, IsModelSet L P ∧ SmallerThan κ P ∧ C ⊆ P ∧ L.IsIndiscernibleSeq P e ∧
      L.ForkIndep E P (entries e univ) := by
  have : SmallerThan κ E := .of_subset hE
  have hEC : E ∪ C = C := union_eq_self_of_subset_left hE
  -- There is a model `P` that is independent from `e` over `E`.
  obtain ⟨P, hP, hPκ, hCP, hPe⟩ := exists_isModelSet_forkIndep L C (entries e univ)
  have hPe : L.ForkIndep E P (entries e univ) :=
    (h.trans_left (by rwa [hEC])).mono_left subset_union_right
  -- By extraction we find a family `e'` that is indiscernible over `P` and independent from `P`.
  obtain ⟨a, ha⟩ := exists_isExtraction L (fun i => e (g i)) P
  obtain ⟨e', he', he'a⟩ := ha.isIndiscernibleSeq.exists_extend hg
  have hPa : L.ForkIndep E P (∅ ∪ entries a univ) := by
    refine ha.indepOf_right forkSmall_isInvariant ?_ (hE.trans hCP) Subset.rfl (empty_subset _) ?_
    · rw [union_empty]
      exact (he.mono hE).comp_strictMono hg
    · rw [empty_union, entries_comp]
      exact hPe.mono_right (entries_mono (subset_univ _))
  have hPe' : L.ForkIndep E P (entries e' univ) := by
    refine IndepOf.entries_right fun F _ hfin => ?_
    have := hfin.to_subtype
    obtain ⟨q, hq⟩ := exists_strictMonoOn_nat hfin
    obtain ⟨σ, hσ, hσe⟩ := he'.exists_fixes_of_strictMonoOn hg hq
    refine (hPa.image_right forkSmall_isInvariant
      (hσ.mono (union_subset (hE.trans hCP) Subset.rfl))).mono_right ?_
    rintro _ ⟨x, hx, k, rfl⟩
    exact ⟨_, .inr (apply_mem_entries (mem_univ (q x)) k), by rw [← he'a, hσe x hx]⟩
  -- The families `e` and `e'` are conjugate over `C`. So we can move `P` instead of `e`.
  obtain ⟨τ, hτ, hτa⟩ := ha.exists_fixes (he.comp_strictMono hg) hCP
  have hτe : L.IsIndiscernibleSeq C fun x => τ ∘ e x := by
    simpa only [hτ.image_eq] using he.image τ
  obtain ⟨ρ, hρ, hρe⟩ := hτe.exists_fixes_of_eq (he'.mono hCP) hg fun i =>
    (hτa i).trans (he'a i).symm
  have hσ : (ρ.comp τ).symm.Fixes C := (hρ.comp hτ).symm
  have hσe (x : I) : (ρ.comp τ).symm ∘ e' x = e x := by
    rw [← hρe x]
    exact (ρ.comp τ).symm_comp_comp (e x)
  refine ⟨(ρ.comp τ).symm '' P, .image _, inferInstance, ?_, ?_, ?_⟩
  · rw [← hσ.image_eq]
    exact image_mono hCP
  · simpa only [hσe] using he'.image (ρ.comp τ).symm
  · simpa only [image_entries, hσe] using hPe'.image_of_fixes forkSmall_isInvariant (hσ.mono hE)

/-- **The chain of models.** Suppose that the family `e` is indiscernible over `E`, and that the
type of each member over `E` and the earlier members does not fork over `E`. Let `S 0 ⊇ S 1 ⊇ …` be
sets of indices that contain the indices `g 0 < g 1 < …`, and let `W l` be a subset of `S l` whose
elements are larger than all elements of `S (l + 1)`. Then there are small models `P 0 ⊆ P 1 ⊆ …`
that contain `E` such that the members with indices in `S l` are indiscernible over `P l`, such that
the type of `P l` over `E` and these members does not fork over `E`, and such that the members with
indices in `W l` are contained in `P (l + 1)`. -/
private theorem exists_chain_isModelSet [SmallerThan κ I] [SmallerThan κ E]
    (he : L.IsIndiscernibleSeq E e)
    (hfork : ∀ x, L.ForkIndep E (range (e x)) (entries e (Iio x))) (hg : StrictMono g)
    {S W : ℕ → Set I} (hgS : ∀ l i, g i ∈ S l) (hS : ∀ l, S (l + 1) ⊆ S l) (hW : ∀ l, W l ⊆ S l)
    (hSW : ∀ l, ∀ x ∈ S (l + 1), ∀ y ∈ W l, x < y) :
    ∃ P : ℕ → Set 𝕄, (∀ l, IsModelSet L (P l) ∧ SmallerThan κ (P l) ∧ E ⊆ P l ∧
      L.IsIndiscernibleSeq (P l) (fun x : S l => e x) ∧ L.ForkIndep E (P l) (entries e (S l))) ∧
      ∀ l, P l ⊆ P (l + 1) ∧ entries e (W l) ⊆ P (l + 1) := by
  let Q (l : ℕ) (P : Set 𝕄) : Prop := IsModelSet L P ∧ SmallerThan κ P ∧ E ⊆ P ∧
    L.IsIndiscernibleSeq P (fun x : S l => e x) ∧ L.ForkIndep E P (entries e (S l))
  have key (l : ℕ) (C : Set 𝕄) [SmallerThan κ C] (hEC : E ⊆ C)
      (hC : L.IsIndiscernibleSeq C fun x : S l => e x) (h : L.ForkIndep E C (entries e (S l))) :
      ∃ P, Q l P ∧ C ⊆ P := by
    have : SmallerThan κ (S l) := .of_injective _ Subtype.val_injective
    have hentries : entries (fun x : S l => e x) univ = entries e (S l) := by
      rw [entries_comp, Subtype.coe_image_univ]
    rw [← hentries] at h
    obtain ⟨P, hP, hPκ, hCP, hPe, hPE⟩ := hC.exists_isModelSet
      (g := fun i => ⟨g i, hgS l i⟩) (fun i j hij => hg hij) hEC h
    exact ⟨P, ⟨hP, hPκ, hEC.trans hCP, hPe, hentries ▸ hPE⟩, hCP⟩
  obtain ⟨P₀, hP₀, -⟩ := key 0 E Subset.rfl (he.comp_strictMono (Subtype.val_strictMono _))
    (forkIndep_of_subset Subset.rfl _)
  have step (l : ℕ) (P : Set 𝕄) (hP : Q l P) :
      ∃ P', Q (l + 1) P' ∧ P ⊆ P' ∧ entries e (W l) ⊆ P' := by
    obtain ⟨-, hPκ, hEP, hPe, hPE⟩ := hP
    have h₁ := forkIndep_entries_of_forall_lt (fun x _ => hfork x) fun y hy x hx => hSW l x hx y hy
    have h₂ : L.ForkIndep (E ∪ entries e (W l)) P (entries e (S (l + 1))) :=
      (hPE.mono_base subset_union_left (union_subset_union_right _
        (entries_mono (hW l)))).mono_right (entries_mono (hS l))
    obtain ⟨P', hP', h⟩ := key (l + 1) (P ∪ entries e (W l)) (hEP.trans subset_union_left)
      (hPe.restrict_union_entries (hS l) (hW l) (hSW l))
      (by rw [union_comm]; exact h₁.trans_left h₂)
    exact ⟨P', hP', subset_union_left.trans h, subset_union_right.trans h⟩
  choose! N hN using step
  let P : ℕ → Set 𝕄 := fun l => Nat.rec P₀ N l
  have hP (l : ℕ) : Q l (P l) := by
    induction l with
    | zero => exact hP₀
    | succ l ih => exact (hN l _ ih).1
  exact ⟨P, hP, fun l => (hN l _ (hP l)).2⟩

/-! ### The theorem -/

/-- Let `c₀, c₁, …` be a Morley sequence over `E`, and let `g` be a strictly increasing map from the
natural numbers to a small linear order `I`. Then there are a small model `M` that contains `E` and
a family `e` of tuples with `I` as its set of indices that extends the sequence `c`, such that
* the family `e` is indiscernible over `M`;
* if all elements of `T` are smaller than all elements of `W`, then the type of the members with
  indices in `W` over `M` and the members with indices in `T` is finitely satisfiable in `M`;
* the type of `M` over `E` and all members of `e` does not fork over `E`. -/
theorem IsMorleySequenceOver.exists_isModelSet [SmallerThan κ I] [SmallerThan κ E]
    {c : ℕ → γ → 𝕄} (hc : L.IsMorleySequenceOver E c) (hg : StrictMono g) :
    ∃ (M : Set 𝕄) (e : I → γ → 𝕄), IsModelSet L M ∧ SmallerThan κ M ∧ E ⊆ M ∧
      (∀ i, e (g i) = c i) ∧ L.IsIndiscernibleSeq M e ∧
      (∀ T W : Set I, (∀ x ∈ T, ∀ y ∈ W, x < y) → L.CoheirIndep M (entries e W) (entries e T)) ∧
      L.ForkIndep E M (entries e univ) := by
  -- the blocks and the family with the larger set of indices
  obtain ⟨I', _, _, u, w, hu, hw, hww, huw⟩ := exists_linearOrder_blocks κ I
  have hug : StrictMono fun i => u (g i) := hu.comp hg
  obtain ⟨d, hd, hdc⟩ := hc.1.exists_extend hug
  let S (l : ℕ) : Set I' := {x | ∃ i, x ≤ w l i}
  have huS (l : ℕ) (x : I) : u x ∈ S l := ⟨0, (huw x l 0).le⟩
  obtain ⟨P, hP, hP'⟩ := exists_chain_isModelSet hd
    (IsMorleySequenceOver.forkIndep_range_entries (by simpa only [hdc] using hc) hd hug) hug
    (S := S) (W := fun l => range (w l)) (fun l i => huS l (g i))
    (fun l x ⟨i, hi⟩ => ⟨0, hi.trans (hww l i 0).le⟩)
    (fun l => range_subset_iff.2 fun i => ⟨i, le_rfl⟩)
    (by rintro l x ⟨i, hi⟩ _ ⟨j, rfl⟩; exact hi.trans_lt (hww l i j))
  have hmono : Monotone P := monotone_nat_of_le_succ fun l => (hP' l).1
  have := fun l => (hP l).1
  have := fun l => (hP l).2.1
  refine ⟨⋃ l, P l, fun x => d (u x), .iUnion_of_monotone hmono, inferInstance,
    (hP 0).2.2.1.trans (subset_iUnion P 0), hdc, .iUnion_of_monotone hmono fun l => ?_,
    fun T W hTW n m φ a b ha hb hφ => not_not.2 ?_, .iUnion_left hmono.directed_le fun l => ?_⟩
  · exact (hP l).2.2.2.1.comp_strictMono (e := fun x => ⟨u x, huS l x⟩) fun x y hxy => hu hxy
  · choose x hx k hk using ha
    -- the parameters are contained in some `P l` and the members with indices in `T`
    obtain ⟨l, hl⟩ : ∃ l, ∀ i, b i ∈ P l ∪ entries (fun x => d (u x)) T := by
      rw [iUnion_union] at hb
      exact exists_forall_mem_of_monotone
        (fun _ _ hkl => union_subset_union_left _ (hmono hkl)) hb
    -- we move the members that occur in `a` to the block number `l`, which lies in `P (l + 1)`
    obtain ⟨q, hq⟩ := exists_strictMonoOn_nat (finite_range x)
    have : SmallerThan κ T := .of_injective _ Subtype.val_injective
    obtain ⟨σ, hσ, hσd⟩ := (hP l).2.2.2.1.exists_fixes (J := Fin n ⊕ T)
      (e := Sum.elim (fun i => ⟨u (x i), huS l (x i)⟩) fun y => ⟨u y, huS l y⟩)
      (e' := Sum.elim (fun i => ⟨w l (q (x i)), ⟨_, le_rfl⟩⟩) fun y => ⟨u y, huS l y⟩) (by
        rintro (i | y) (j | y')
        · exact hu.lt_iff_lt.trans ((hq.lt_iff_lt (mem_range_self i) (mem_range_self j)).symm.trans
            (hw l).lt_iff_lt.symm)
        · exact iff_of_false (hu (hTW _ y'.2 _ (hx i))).not_gt (huw _ _ _).not_gt
        · exact iff_of_true (hu (hTW _ y.2 _ (hx j))) (huw _ _ _)
        · exact Iff.rfl)
    have hσb : σ ∘ b = b := funext fun i => (hl i).elim (hσ _) (by
      rintro ⟨y, hy, k, hk⟩
      rw [Function.comp_apply, ← hk]
      exact congr_fun (hσd (.inr ⟨y, hy⟩)) k)
    refine ⟨σ ∘ a, fun i => mem_iUnion.2 ⟨l + 1, (hP' l).2 ⟨_, mem_range_self (q (x i)), k i, ?_⟩⟩,
      ?_⟩
    · rw [Function.comp_apply, ← hk i]
      exact (congr_fun (hσd (.inl i)) (k i)).symm
    · have := (σ.sameType _ φ).1 hφ
      rwa [Sum.comp_elim, hσb] at this
  · refine (hP l).2.2.2.2.mono_right ?_
    rintro _ ⟨x, -, k, rfl⟩
    exact ⟨u x, huS l x, k, rfl⟩

end Families

variable [HasExistenceIn L 𝕄]

/-- Let `c₀, c₁, …` be a Morley sequence over `E`. Then there are a small model `M` that contains
`E` and a coheir sequence `Y₀, Y₁, …` over `M` such that `Y₀` is the sequence `c`, considered as one
tuple, such that `c` itself is a coheir sequence over `M`, and such that the type of `M` over `E`
and all `Yₙ` does not fork over `E`. -/
theorem IsMorleySequenceOver.exists_isCoheirSeq {E : Set 𝕄} [SmallerThan κ E] [SmallerThan κ γ]
    {c : ℕ → γ → 𝕄} (hc : L.IsMorleySequenceOver E c) :
    ∃ (M : Set 𝕄) (Y : ℕ → ℕ × γ → 𝕄), IsModelSet L M ∧ SmallerThan κ M ∧ E ⊆ M ∧
      (∀ i k, Y 0 (i, k) = c i k) ∧ L.IsCoheirSeq M Y ∧ L.IsCoheirSeq M c ∧
      L.ForkIndep E M (entries Y univ) := by
  have : SmallerThan κ (ℕ ×ₗ ℕ) := inferInstanceAs (SmallerThan κ (ℕ × ℕ))
  have hg : StrictMono fun i : ℕ => (toLex (0, i) : ℕ ×ₗ ℕ) := fun i j hij =>
    Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, hij⟩)
  obtain ⟨M, e, hM, hMκ, hEM, hec, he, hcoh, hfork⟩ := hc.exists_isModelSet hg
  -- the members of the sequence `Y` are the rows of the family `e`
  refine ⟨M, fun n p => e (toLex (n, p.1)) p.2, hM, hMκ, hEM, fun i k => congr_fun (hec i) k,
    ⟨isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' => ?_, fun n => ?_⟩, ⟨?_, fun i => ?_⟩,
    hfork.mono_right ?_⟩
  · obtain ⟨σ, hσ, hσe⟩ := he.exists_fixes (e := fun p : Fin n × ℕ => toLex (f p.1, p.2))
      (e' := fun p => toLex (f' p.1, p.2)) fun p p' => by
        simp only [Prod.Lex.toLex_lt_toLex, hf.lt_iff_lt, hf'.lt_iff_lt, hf.injective.eq_iff,
          hf'.injective.eq_iff]
    exact ConjOver.sameTypeOver ⟨σ, hσ, funext fun p => congr_fun (hσe (p.1, p.2.1)) p.2.2⟩
  · refine (hcoh {x | (ofLex x).1 < n} {x | (ofLex x).1 = n} fun x hx y hy =>
      Prod.Lex.lt_iff.2 (.inl (hx.trans_eq hy.symm))).mono ?_ (subset_union_of_subset_right ?_ _)
    · rintro _ ⟨p, rfl⟩
      exact ⟨toLex (n, p.1), rfl, p.2, rfl⟩
    · rintro _ ⟨m, hm, p, rfl⟩
      exact ⟨toLex (m, p.1), hm, p.2, rfl⟩
  · have hc' : (e ∘ fun i : ℕ => toLex (0, i)) = c := funext hec
    exact hc' ▸ he.comp_strictMono hg
  · refine (hcoh {x | x < toLex (0, i)} {toLex (0, i)} fun x hx y hy => hx.trans_eq hy.symm).mono ?_
      (subset_union_of_subset_right ?_ _)
    · rw [entries_singleton, hec]
    · rintro _ ⟨j, hj, k, rfl⟩
      exact ⟨toLex (0, j), hg hj, k, congr_fun (hec j) k⟩
  · rintro _ ⟨n, -, p, rfl⟩
    exact ⟨toLex (n, p.1), mem_univ _, p.2, rfl⟩

end FirstOrder.Language
