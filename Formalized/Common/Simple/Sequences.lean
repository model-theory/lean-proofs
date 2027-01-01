module

public import Formalized.Common.Simple.Families
public import Mathlib.Order.Sum.Order

/-!
# Indiscernible sequences in simple theories

Let `𝕄` be a monster model of a simple theory.

* `FirstOrder.Language.IsMorleySequenceOver.forkIndep_of_isIndiscernibleSeq`: a Morley sequence over
  `E` that is indiscernible over `E ∪ D` is independent from `D` over `E`.
* `FirstOrder.Language.IsIndiscernibleSeq.isMorleySequenceOver_inr`: in an indiscernible sequence of
  length `ω + ω` the second half is a Morley sequence over the first half.
* `FirstOrder.Language.IsIndiscernibleSeq.isMorleySequenceOver_inr_iff`: it is a Morley sequence
  over the base if and only if its first member is independent from the first half.
* `FirstOrder.Language.IsExtraction.forkIndep_apply`: independence of the first members passes from
  the subsequences of a sequence to an indiscernible sequence that is extracted from it.
* `FirstOrder.Language.ForkIndep.exists_fixes_isIndiscernibleSeq_entries`: if `D` is independent
  from the first member of a sequence that is indiscernible over `C`, then the sequence can be moved
  over `C` and its first member such that it becomes indiscernible over `C ∪ D` and independent from
  `D`.
* `FirstOrder.Language.IsIndiscernibleSeq.eq_of_forkIndep_self`: if the first member of an
  indiscernible sequence is independent from itself, then the sequence is constant.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {A B C D E : Set 𝕄} {γ : Type u₁}
  {c : ℕ → γ → 𝕄}

theorem entries_eq_biUnion {I : Type u₂} (a : I → γ → 𝕄) (s : Set I) :
    entries a s = ⋃ i ∈ s, range (a i) := by
  ext x
  simp [mem_entries]

/-- The entries of a sequence of pairs. -/
theorem entries_sumElim {I : Type u₃} {δ : Type u₂} (d : I → γ → 𝕄) (e : I → δ → 𝕄) (s : Set I) :
    entries (fun i => Sum.elim (d i) (e i)) s = entries d s ∪ entries e s := by
  simp only [entries_eq_biUnion, Sum.elim_range, iUnion_union_distrib]

/-- A part of the coordinates of an extracted sequence is extracted from this part of the
coordinates. -/
theorem IsExtraction.comp_right {δ : Type u₂} {p p' : ℕ → γ → 𝕄} (h : L.IsExtraction D p p')
    (g : δ → γ) :
    L.IsExtraction D (fun i => p i ∘ g) fun i => p' i ∘ g where
  isIndiscernibleSeq := h.isIndiscernibleSeq.comp_right g
  exists_realize m n φ d hd f hf hφ := by
    obtain ⟨g', hg', h'⟩ := h.exists_realize (φ.relabel (Sum.map id (Prod.map id g))) hd hf (by
      rwa [Formula.realize_relabel, Sum.elim_comp_map])
    rw [Formula.realize_relabel, Sum.elim_comp_map] at h'
    exact ⟨g', hg', h'⟩

/-- An automorphism over `C` does not change whether a member of a sequence is independent over `C`
from the earlier members. -/
theorem forkIndep_comp_iff {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes C) (i : ℕ) :
    L.ForkIndep C (range (σ ∘ c i)) (entries (fun j => σ ∘ c j) (Iio i)) ↔
      L.ForkIndep C (range (c i)) (entries c (Iio i)) := by
  have := IndepOf.image_iff (C := C) (A := range (c i)) (B := entries c (Iio i))
    (forkSmall_isInvariant (L := L)) σ
  rwa [hσ.image_eq, ← range_comp, image_entries] at this

/-- A part of the coordinates of a Morley sequence gives a Morley sequence. -/
theorem IsMorleySequenceOver.comp_right {δ : Type u₂} (hc : L.IsMorleySequenceOver E c)
    (g : δ → γ) : L.IsMorleySequenceOver E fun i => c i ∘ g := by
  rw [isMorleySequenceOver_iff] at hc ⊢
  refine ⟨hc.1.comp_right g, fun i => (hc.2 i).mono (range_comp_subset_range _ _) ?_⟩
  rintro _ ⟨j, hj, k, rfl⟩
  exact .inr (apply_mem_entries hj (g k))

/-- A subsequence of a Morley sequence is a Morley sequence. -/
theorem IsMorleySequenceOver.comp_strictMono (hc : L.IsMorleySequenceOver E c) {g : ℕ → ℕ}
    (hg : StrictMono g) : L.IsMorleySequenceOver E fun i => c (g i) := by
  rw [isMorleySequenceOver_iff] at hc ⊢
  refine ⟨hc.1.comp_strictMono hg, fun i => (hc.2 (g i)).mono_right ?_⟩
  rintro _ ⟨j, hj, k, rfl⟩
  exact apply_mem_entries (hg hj) k

/-- The first half of a sequence of length `ω + ω`, together with the base. -/
def firstHalf (C : Set 𝕄) (e : ℕ ⊕ₗ ℕ → γ → 𝕄) : Set 𝕄 :=
  C ∪ entries (fun i : ℕ => e (Sum.inlₗ i)) univ

instance SmallerThan.firstHalf {κ : Cardinal.{w}} [RegularUncountable κ] [SmallerThan κ C]
    [SmallerThan κ γ] (e : ℕ ⊕ₗ ℕ → γ → 𝕄) : SmallerThan κ ↥(firstHalf C e) := by
  unfold Language.firstHalf
  infer_instance

theorem strictMono_inlₗ : StrictMono (Sum.inlₗ : ℕ → ℕ ⊕ₗ ℕ) := fun _ _ h =>
  Sum.Lex.inl_lt_inl_iff.2 h

theorem strictMono_inrₗ : StrictMono (Sum.inrₗ : ℕ → ℕ ⊕ₗ ℕ) := fun _ _ h =>
  Sum.Lex.inr_lt_inr_iff.2 h

instance {κ : Cardinal.{w}} [RegularUncountable κ] : SmallerThan κ (ℕ ⊕ₗ ℕ) :=
  .of_injective (ofLex : ℕ ⊕ₗ ℕ → ℕ ⊕ ℕ) ofLex.injective

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ C]
  [SmallerThan κ E] [SmallerThan κ γ]

include κ

omit [SmallerThan κ E]

/-- An indiscernible sequence of length `ω + ω` that continues a given one. -/
theorem IsIndiscernibleSeq.exists_continuation (hc : L.IsIndiscernibleSeq C c) :
    ∃ e : ℕ ⊕ₗ ℕ → γ → 𝕄, L.IsIndiscernibleSeq C e ∧ ∀ i, e (Sum.inlₗ i) = c i :=
  hc.exists_extend strictMono_inlₗ

/-- An indiscernible sequence of length `ω + ω` with a given second half. -/
theorem IsIndiscernibleSeq.exists_continuation_left (hc : L.IsIndiscernibleSeq C c) :
    ∃ e : ℕ ⊕ₗ ℕ → γ → 𝕄, L.IsIndiscernibleSeq C e ∧ ∀ i, e (Sum.inrₗ i) = c i :=
  hc.exists_extend strictMono_inrₗ

/-- The first half of an indiscernible sequence of length `ω + ω` is indiscernible over the second
half. -/
theorem IsIndiscernibleSeq.inl_union_entries {e : ℕ ⊕ₗ ℕ → γ → 𝕄}
    (he : L.IsIndiscernibleSeq C e) :
    L.IsIndiscernibleSeq (C ∪ entries (fun i : ℕ => e (Sum.inrₗ i)) univ)
      fun i : ℕ => e (Sum.inlₗ i) := by
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' => ?_
  obtain ⟨σ, hσ, hσe⟩ := he.exists_fixes (J := Fin n ⊕ ℕ)
    (e := Sum.elim (fun i => Sum.inlₗ (f i)) Sum.inrₗ)
    (e' := Sum.elim (fun i => Sum.inlₗ (f' i)) Sum.inrₗ) (by
      rintro (i | i) (j | j)
      · simp [hf.lt_iff_lt, hf'.lt_iff_lt]
      · exact iff_of_true (Sum.Lex.inl_lt_inr _ _) (Sum.Lex.inl_lt_inr _ _)
      · exact iff_of_false Sum.Lex.not_inr_lt_inl Sum.Lex.not_inr_lt_inl
      · exact Iff.rfl)
  refine ConjOver.sameTypeOver ⟨σ, hσ.union ?_, funext fun p => congr_fun (hσe (.inl p.1)) p.2⟩
  rintro _ ⟨i, -, k, rfl⟩
  exact congr_fun (hσe (.inr i)) k

/-- The second half of an indiscernible sequence of length `ω + ω` is indiscernible over the first
half. -/
theorem IsIndiscernibleSeq.inr_firstHalf {e : ℕ ⊕ₗ ℕ → γ → 𝕄} (he : L.IsIndiscernibleSeq C e) :
    L.IsIndiscernibleSeq (firstHalf C e) fun i : ℕ => e (Sum.inrₗ i) := by
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' => ?_
  obtain ⟨σ, hσ, hσe⟩ := he.exists_fixes (J := Fin n ⊕ ℕ)
    (e := Sum.elim (fun i => Sum.inrₗ (f i)) Sum.inlₗ)
    (e' := Sum.elim (fun i => Sum.inrₗ (f' i)) Sum.inlₗ) (by
      rintro (i | i) (j | j)
      · simp [hf.lt_iff_lt, hf'.lt_iff_lt]
      · exact iff_of_false Sum.Lex.not_inr_lt_inl Sum.Lex.not_inr_lt_inl
      · exact iff_of_true (Sum.Lex.inl_lt_inr _ _) (Sum.Lex.inl_lt_inr _ _)
      · exact Iff.rfl)
  refine ConjOver.sameTypeOver ⟨σ, hσ.union ?_, funext fun p => congr_fun (hσe (.inl p.1)) p.2⟩
  rintro _ ⟨i, -, k, rfl⟩
  exact congr_fun (hσe (.inr i)) k

/-- Let `i` be a number such that in every subsequence of `p` the member with index `i` is
independent from the earlier ones. Then the same is true for a sequence that is extracted
from `p`. -/
theorem IsExtraction.forkIndep_apply {a : γ → 𝕄} {p p' : ℕ → γ → 𝕄} (h : L.IsExtraction D p p')
    (hCD : C ⊆ D) (hp : ∀ i, L.ConjOver C a (p i)) (i : ℕ) (hi : ∀ g : ℕ → ℕ, StrictMono g →
      L.ForkIndep C (entries p (g '' Iio i)) (range (p (g i)))) :
    L.ForkIndep C (entries p' (Iio i)) (range (p' i)) := by
  intro n m φ u b hu hb hφ hfork
  rw [← entries_singleton] at hb
  obtain ⟨g, hg, u', b', hφ', hu', hb', hσ⟩ := h.exists_realize_entries (empty_subset D) hCD
    (fun l => .inr (hu l)) hb hφ
  rw [empty_union] at hu'
  rw [image_singleton, entries_singleton] at hb'
  -- `p (g i)` and `p' i` have the same type over `C`
  obtain ⟨σ, hσC, hσp⟩ := (hp (g i)).symm.trans (h.conjOver hp hCD i)
  have hb'b : L.ConjOver C b' b := ⟨σ, hσC, hσ σ hσC (by simpa using hσp)⟩
  exact hi g hg φ u' b' hu' hb' hφ' ((forkSmall_isInvariant.iff_of_conjOver hb'b).1 hfork)

/-- If the first member of a sequence that is indiscernible over `C` is independent from itself over
`C`, then the sequence is constant. -/
theorem IsIndiscernibleSeq.eq_of_forkIndep_self (hc : L.IsIndiscernibleSeq C c)
    (h : L.ForkIndep C (range (c 0)) (range (c 0))) : c 1 = c 0 := by
  by_contra hne
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hne
  -- the elements `cᵢ(g)` are pairwise different
  have hne' {i j : ℕ} (hij : i < j) : c i g ≠ c j g := fun h' => hg (by
    obtain ⟨σ, -, hσ⟩ := hc.exists_fixes (J := Fin 2) (e := ![i, j]) (e' := ![0, 1])
      (by simp [Fin.forall_fin_two, hij, hij.le])
    have h₀ : σ (c i g) = c 0 g := congr_fun (hσ 0) g
    have h₁ : σ (c j g) = c 1 g := congr_fun (hσ 1) g
    rw [← h₀, ← h₁, h'])
  let φ : L.Formula (Fin 1 ⊕ Fin 1) := Term.equal (.var (.inl 0)) (.var (.inr 0))
  have hφ (x y : Fin 1 → 𝕄) : φ.Realize (Sum.elim x y) ↔ x 0 = y 0 := by
    simp [φ, Formula.realize_equal]
  refine h φ (fun _ => c 0 g) (fun _ => c 0 g) (fun _ => ⟨g, rfl⟩) (fun _ => .inr ⟨g, rfl⟩)
    ((hφ _ _).2 rfl) (Formula.Divides.forks (Formula.divides_iff_exists_conjOver.2
      ⟨2, fun i _ => c i g, fun i => (hc.conjOver 0 i).comp fun _ => g, ?_⟩))
  rintro s hs ⟨x, hx⟩
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hs
  have h₁ := (hφ _ _).1 (hx i (by simp))
  have h₂ := (hφ _ _).1 (hx j (by simp))
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact hne' h' (h₁.symm.trans h₂)
  · exact hne' h' (h₂.symm.trans h₁)

variable [IsSimpleIn L 𝕄] [SmallerThan κ E]

/-- The members of a Morley sequence form an independent family. -/
theorem IsMorleySequenceOver.indepFam (hc : L.IsMorleySequenceOver E c) :
    L.IndepFam E fun i => range (c i) :=
  .of_forall_lt fun i => by
    have := (isMorleySequenceOver_iff.1 hc).2 i
    rwa [entries_eq_biUnion] at this

omit [IsSimpleIn L 𝕄] in
/-- The blocks of `N` consecutive members of a Morley sequence form a Morley sequence. -/
theorem IsMorleySequenceOver.blocks (hc : L.IsMorleySequenceOver E c) (N : ℕ) :
    L.IsMorleySequenceOver E fun j (x : Fin N × γ) => c (j * N + x.1) x.2 := by
  refine isMorleySequenceOver_iff.2 ⟨(isMorleySequenceOver_iff.1 hc).1.blocks N, fun j => ?_⟩
  refine (hc.forkIndep_entries (s := Ici (j * N)) (t := Iio (j * N))
    fun i hi i' hi' => lt_of_lt_of_le hi' hi).mono ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, Nat.le_add_right _ _, _, rfl⟩
  · rintro _ ⟨i, hi, x, rfl⟩
    refine .inr ⟨_, (Nat.add_lt_add_left x.1.2 _).trans_le ?_, _, rfl⟩
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right N hi

omit [IsSimpleIn L 𝕄] in
/-- Elements of the base can be added to the members of a Morley sequence. -/
theorem IsMorleySequenceOver.sumElim_const {δ : Type u₂} (hc : L.IsMorleySequenceOver E c)
    {d : δ → 𝕄} (hd : ∀ i, d i ∈ E) : L.IsMorleySequenceOver E fun i => Sum.elim d (c i) := by
  rw [isMorleySequenceOver_iff] at hc ⊢
  refine ⟨IsIndiscernibleSeq.sumElim_const ?_, fun i => (hc.2 i).union_base_left.mono ?_ ?_⟩
  · rw [union_eq_left.2 (range_subset_iff.2 hd)]
    exact hc.1
  · rw [Sum.elim_range, union_comm]
    exact union_subset_union_right _ (range_subset_iff.2 hd)
  · rintro _ ⟨j, hj, k | k, rfl⟩
    · exact .inl (hd k)
    · exact .inr (apply_mem_entries hj k)

/-- A Morley sequence over `E` that is indiscernible over `E ∪ D` is independent from `D`
over `E`. -/
theorem IsMorleySequenceOver.forkIndep_of_isIndiscernibleSeq [SmallerThan κ D]
    (hc : L.IsMorleySequenceOver E c) (h : L.IsIndiscernibleSeq (E ∪ D) c) :
    L.ForkIndep E D (entries c univ) := by
  rw [forkIndep_iff_kimIndepSet]
  intro n m φ a b ha hb hφ
  -- the members of the tuple `b` are elements of `E` or entries of the first `N` members of `c`
  obtain ⟨N, q, rfl⟩ : ∃ (N : ℕ) (q : Fin m → E ⊕ (Fin N × γ)),
      Sum.elim (↑) (fun x : Fin N × γ => c x.1 x.2) ∘ q = b := by
    rw [entries_univ_eq_iUnion, union_iUnion] at hb
    obtain ⟨N, hN⟩ := exists_forall_mem_of_monotone (fun i j hij =>
      union_subset_union_right E (entries_mono (Iio_subset_Iio hij))) hb
    refine ⟨N, exists_sumElim_comp_eq fun p => (hN p).imp_right ?_⟩
    rintro ⟨i, hi, k, hk⟩
    exact ⟨(⟨i, hi⟩, k), hk⟩
  -- we replace the first `N` members by the later blocks of `N` members
  let B (j : ℕ) : Fin m → 𝕄 := Sum.elim (↑) (fun x : Fin N × γ => c (j * N + x.1) x.2) ∘ q
  have hB : L.IsMorleySequenceOver E B :=
    ((hc.blocks N).sumElim_const fun c : E => c.2).comp_right q
  have hB₀ : B 0 = Sum.elim (↑) (fun x : Fin N × γ => c x.1 x.2) ∘ q := by simp [B]
  change ¬ φ.KimDividesOver _ E
  rw [← hB₀, kimDividesOver_iff_of_isMorleySequenceOver hB, not_not]
  refine ⟨a, fun j => ?_⟩
  obtain ⟨σ, hσ, hσy⟩ := (h.mono (union_subset_union_right E (range_subset_iff.2 ha))).exists_fixes
    (e := fun i : Fin N => (i : ℕ)) (e' := fun i : Fin N => j * N + i) (by simp)
  have := (σ.sameType _ φ).1 hφ
  rw [Sum.comp_elim, Equiv.fixes_range_iff.1 (hσ.mono subset_union_right)] at this
  convert this using 2
  funext p
  simp only [B, Function.comp_apply]
  rcases q p with x | x
  · exact (hσ _ (.inl x.2)).symm
  · exact (congr_fun (hσy x.1) x.2).symm

omit [SmallerThan κ E] [IsSimpleIn L 𝕄] in
/-- In an indiscernible sequence of length `ω + ω` the type of a member of the second half over all
later members is finitely satisfiable in the first half. -/
theorem IsIndiscernibleSeq.coheirIndep_inr {e : ℕ ⊕ₗ ℕ → γ → 𝕄} (he : L.IsIndiscernibleSeq C e)
    (i : ℕ) : L.CoheirIndep (firstHalf C e) (range (e (Sum.inrₗ i)))
      (entries (fun j => e (Sum.inrₗ j)) (Ioi i)) := by
  intro n m φ a b ha hb hφ hno
  choose p hp using ha
  obtain rfl : e (Sum.inrₗ i) ∘ p = a := funext hp
  -- only the first `N` members of the first half occur in `b`
  obtain ⟨N, hN⟩ : ∃ N, ∀ l, b l ∈ (C ∪ entries (fun j => e (Sum.inlₗ j)) (Iio N)) ∪
      entries (fun j => e (Sum.inrₗ j)) (Ioi i) := by
    refine exists_forall_mem_of_monotone (P := fun N => (C ∪ entries (fun j => e (Sum.inlₗ j))
      (Iio N)) ∪ entries (fun j => e (Sum.inrₗ j)) (Ioi i)) (fun N N' h => ?_) fun l => ?_
    · exact union_subset_union_left _ (union_subset_union_right C
        (entries_mono (Iio_subset_Iio h)))
    · rw [← iUnion_union, ← union_iUnion, ← entries_univ_eq_iUnion]
      exact hb l
  -- we replace the member with index `ω + i` by the one with index `N`
  obtain ⟨σ, hσ, hσe⟩ := he.exists_fixes (J := Option (Fin N ⊕ Ioi i))
    (e := fun o => o.elim (Sum.inrₗ i) (Sum.elim (fun j => Sum.inlₗ j) fun j => Sum.inrₗ j))
    (e' := fun o => o.elim (Sum.inlₗ N) (Sum.elim (fun j => Sum.inlₗ j) fun j => Sum.inrₗ j)) (by
      rintro (_ | j | j) (_ | j' | j')
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · exact iff_of_false Sum.Lex.not_inr_lt_inl
          (Sum.Lex.inl_lt_inl_iff.not.2 j'.2.not_gt)
      · exact iff_of_true (Sum.Lex.inr_lt_inr_iff.2 j'.2) (Sum.Lex.inl_lt_inr _ _)
      · exact iff_of_true (Sum.Lex.inl_lt_inr _ _) (Sum.Lex.inl_lt_inl_iff.2 j.2)
      · exact Iff.rfl
      · exact Iff.rfl
      · exact iff_of_false (Sum.Lex.inr_lt_inr_iff.not.2 (not_lt_of_gt j.2))
          Sum.Lex.not_inr_lt_inl
      · exact Iff.rfl
      · exact Iff.rfl)
  have hb' : σ ∘ b = b := funext fun l => by
    rcases hN l with (hl | ⟨j, hj, k, hk⟩) | ⟨j, hj, k, hk⟩
    · exact hσ _ hl
    · rw [Function.comp_apply, ← hk]
      exact congr_fun (hσe (some (.inl ⟨j, hj⟩))) k
    · rw [Function.comp_apply, ← hk]
      exact congr_fun (hσe (some (.inr ⟨j, hj⟩))) k
  refine hno ⟨e (Sum.inlₗ N) ∘ p, fun l => .inr ⟨N, mem_univ N, p l, rfl⟩, ?_⟩
  have := (σ.sameType _ φ).1 hφ
  rw [Sum.comp_elim, hb', ← Function.comp_assoc] at this
  rwa [← show σ ∘ e (Sum.inrₗ i) = e (Sum.inlₗ N) from hσe none]

omit [SmallerThan κ E] in
/-- In an indiscernible sequence of length `ω + ω` the second half is a Morley sequence over the
first half. -/
theorem IsIndiscernibleSeq.isMorleySequenceOver_inr {e : ℕ ⊕ₗ ℕ → γ → 𝕄}
    (he : L.IsIndiscernibleSeq C e) :
    L.IsMorleySequenceOver (firstHalf C e) fun i => e (Sum.inrₗ i) := by
  refine isMorleySequenceOver_iff.2 ⟨he.inr_firstHalf, fun i => ?_⟩
  have : SmallerThan κ ℕᵒᵈ := .of_injective OrderDual.ofDual OrderDual.ofDual.injective
  -- each member is independent from the later ones, and so from the earlier ones
  have h := forkIndep_entries_of_forall_lt (L := L) (I := ℕᵒᵈ) (C := firstHalf C e)
    (a := fun j => e (Sum.inrₗ (OrderDual.ofDual j))) (s := {j | OrderDual.ofDual j < i})
    (t := {OrderDual.toDual i}) (fun j _ => (he.coheirIndep_inr _).forkIndep) (by
      rintro j hj _ rfl
      exact hj)
  rw [entries_singleton] at h
  exact ForkIndep.symm h

omit [SmallerThan κ E] in
/-- Let `e` be an indiscernible sequence of length `ω + ω`. If the members of its second half are
restricted to some of the coordinates, then we get a Morley sequence over `C` if and only if the
first one of these restrictions is independent over `C` from the first half of `e`. -/
theorem IsIndiscernibleSeq.isMorleySequenceOver_inr_iff {δ : Type u₂} [SmallerThan κ δ]
    {e : ℕ ⊕ₗ ℕ → γ → 𝕄} (he : L.IsIndiscernibleSeq C e) (g : δ → γ) :
    L.IsMorleySequenceOver C (fun n => e (Sum.inrₗ n) ∘ g) ↔
      L.ForkIndep C (range (e (Sum.inrₗ 0) ∘ g)) (firstHalf C e) := by
  have hCB : C ⊆ firstHalf C e := subset_union_left
  obtain ⟨hind, hmor⟩ := isMorleySequenceOver_iff.1 (he.isMorleySequenceOver_inr.comp_right g)
  constructor
  · intro h
    have := h.forkIndep_of_isIndiscernibleSeq (D := firstHalf C e)
      (by rwa [union_eq_right.2 hCB])
    exact (ForkIndep.symm this).mono_left
      (range_subset_entries (a := fun n => e (Sum.inrₗ n) ∘ g) (mem_univ 0))
  · refine fun h => isMorleySequenceOver_iff.2 ⟨hind.mono hCB, fun n => ?_⟩
    have h₁ := hmor n
    have h₂ : L.ForkIndep C (range (e (Sum.inrₗ n) ∘ g)) (firstHalf C e) := by
      obtain ⟨τ, hτ, hτe⟩ := hind.conjOver (κ := κ) 0 n
      have := h.image_left forkSmall_isInvariant (hτ.mono (union_subset hCB Subset.rfl))
      rwa [← range_comp, hτe] at this
    indep only [h₁, h₂, hCB]

omit [SmallerThan κ E] in
/-- If `D` is independent over `C` from the first member of a sequence that is indiscernible over
`C`, then the sequence can be moved over `C` and its first member such that it becomes indiscernible
over `C ∪ D` and independent from `D` over `C`. -/
theorem ForkIndep.exists_fixes_isIndiscernibleSeq_entries [SmallerThan κ D]
    (h : L.ForkIndep C D (range (c 0))) (hc : L.IsIndiscernibleSeq C c) :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (C ∪ range (c 0)) ∧
      L.IsIndiscernibleSeq (C ∪ D) (fun i => σ ∘ c i) ∧
        L.ForkIndep C D (entries (fun i => σ ∘ c i) univ) := by
  -- the given sequence is the second half of a longer one with the first half `B`
  obtain ⟨e, he, hec⟩ := hc.exists_continuation_left
  obtain rfl : (fun i => e (Sum.inrₗ i)) = c := funext hec
  set B := firstHalf C e with hB
  have hCB : C ⊆ B := subset_union_left
  have hmor := he.isMorleySequenceOver_inr
  -- a copy of `D` that is independent from `B`
  obtain ⟨τ, hτ, h₁⟩ := exists_fixes_forkIndep L (C ∪ range (e (Sum.inrₗ 0))) D B
  have h₂ : L.ForkIndep C (τ '' D) (range (e (Sum.inrₗ 0))) := by
    have := h.image_of_fixes forkSmall_isInvariant (hτ.mono subset_union_left)
    rwa [hτ.image_eq_of_subset (A := range (e (Sum.inrₗ 0))) subset_union_right] at this
  have h₃ : L.ForkIndep B (τ '' D) (range (e (Sum.inrₗ 0))) := by indep only [h₁, h₂, hCB]
  have h₄ : L.ForkIndep C (τ '' D) B := by indep only [h₁, h₂]
  obtain ⟨σ, hσ, h₅⟩ := h₃.exists_fixes_isIndiscernibleSeq hmor.1
  have h₆ := (hmor.image_of_fixes (hσ.mono subset_union_left)).forkIndep_of_isIndiscernibleSeq h₅
  have h₇ : L.ForkIndep C (τ '' D) (entries (fun i => σ ∘ e (Sum.inrₗ i)) univ) := by
    indep only [h₄, h₆, hCB]
  refine ⟨τ.symm.comp σ, hτ.symm.comp (hσ.mono (union_subset_union_left _ hCB)), ?_, ?_⟩
  · refine (h₅.image τ.symm).mono ?_
    rw [image_union, Equiv.symm_image_image]
    exact union_subset_union_left D
      ((hτ.symm.mono subset_union_left).image_eq.symm.subset.trans (image_mono hCB))
  · have := h₇.image_of_fixes forkSmall_isInvariant (hτ.symm.mono subset_union_left)
    rwa [Equiv.symm_image_image, image_entries] at this

end FirstOrder.Language
