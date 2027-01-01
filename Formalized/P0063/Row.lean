module

public import Formalized.P0063.Extension
public import Formalized.Common.NSOP1.ForkingCalculus
import Formalized.Common.NSOP1.HeirBase
import Mathlib.Data.Fintype.Lattice

/-!
# One more row

Let `c β` be a family of sequences of small tuples, indexed by a linear order, such that each of
them is indiscernible over a small set `A`, a tuple `e` and the later sequences. Let `I` be a Morley
sequence over `A` that starts with `e`. We show that `I` has a copy `r` over `A` that starts with
`e`, such that the other members of `r` are independent over `A` from a given small set `B` and the
earlier members, in the sense of nonforking, and such that each of the given sequences is
indiscernible over `A`, the later ones and `r` (`P0063.exists_row`).

Moreover the members of `r` except the first one have the same type over a given set `M`. For this
we extend `I` to a family whose set of indices is a well-ordered set `K` with more elements than
there are types over `M`. By transfinite recursion along `K` we find a copy `z` of this family
(`P0063.exists_family`). In each step we use the theorem of `Formalized.P0063.Extension` for one new
tuple. By the pigeonhole principle infinitely many members of `z` have the same type over `M`.

The file begins with a form of transfinite recursion and with some lemmas that say that
indiscernible sequences and conjugate families can be recognized from their finite parts.
-/

@[expose] public section

universe u v w u₁ u₂ u₃ u₄

open Cardinal Set FirstOrder FirstOrder.Language

namespace P0063

/-! ### Transfinite recursion and finite character -/

/-- **Transfinite recursion.** Let `P j z` be a condition on the values `z i` for `i ≤ j`. If each
family that satisfies the conditions with numbers less than `j` can be changed at the place `j` such
that it satisfies the condition number `j`, then some family satisfies all conditions. -/
theorem exists_forall_of_step {J : Type u₁} [LinearOrder J] [WellFoundedLT J] {X : Type u₂}
    [Nonempty X] (P : J → (J → X) → Prop)
    (hP : ∀ j z z', (∀ i ≤ j, z i = z' i) → P j z → P j z')
    (step : ∀ j z, (∀ i < j, P i z) → ∃ x, P j (Function.update z j x)) : ∃ z, ∀ j, P j z := by
  classical
  have h (j : J) (z : J → X) : ∃ x, (∀ i < j, P i z) → P j (Function.update z j x) := by
    by_cases hz : ∀ i < j, P i z
    · obtain ⟨x, hx⟩ := step j z hz
      exact ⟨x, fun _ => hx⟩
    · exact ⟨Classical.arbitrary X, fun h => (hz h).elim⟩
  choose g hg using h
  let start (z : J → X) (j : J) : J → X := fun i => if i < j then z i else Classical.arbitrary X
  let z : J → X := wellFounded_lt.fix fun j ih =>
    g j fun i => if h : i < j then ih i h else Classical.arbitrary X
  have hz (j : J) : z j = g j (start z j) := wellFounded_lt.fix_eq _ j
  refine ⟨z, fun j => ?_⟩
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hlt (i : J) (hi : i < j) : start z j i = z i := ite_eq_left hi
    refine hP j (Function.update (start z j) j (z j)) z (fun i hi => ?_) ?_
    · rcases hi.lt_or_eq with hi | rfl
      · rw [Function.update_of_ne hi.ne, hlt i hi]
      · rw [Function.update_self]
    · rw [hz j]
      exact hg j _ fun i hi => hP i z _ (fun k hk => (hlt k (hk.trans_lt hi)).symm) (ih i hi)

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {Λ : Type u₁} {γ : Type u₂}
  {I : Type u₃}

/-- A sequence is indiscernible over a set if it is indiscernible over all finite tuples from this
set. -/
theorem isIndiscernibleSeq_of_forall_tuple [LinearOrder I] {a : I → γ → 𝕄} {D : Set 𝕄}
    (h : ∀ (m : ℕ) (d : Fin m → 𝕄), (∀ i, d i ∈ D) → L.IsIndiscernibleSeq (range d) a) :
    L.IsIndiscernibleSeq D a := by
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n f f' hf hf' =>
    SameType.of_forall_imp fun φ hφ => ?_
  obtain ⟨r, m, p, d, φ', -, -, hφ'⟩ := φ.exists_fin_sum
  have key := (isIndiscernibleSeq_iff_sameTypeOver.1 (h m (fun i => d i) fun i => (d i).2) n f f'
    hf hf').realize_iff (φ'.relabel (Sum.map p id)) (fun i => (d i : 𝕄)) fun i => ⟨i, rfl⟩
  simp only [Formula.realize_relabel, Sum.elim_comp_map] at key
  rw [hφ'] at hφ ⊢
  exact key.1 hφ

/-- Let `z` be a family that is indexed by a linear order, and let `S` be a set of indices. If the
sequence `a` is indiscernible over `C`, and for each `i ∈ S` also over `C` and the members `z k`
with `k ∈ S` and `k ≤ i`, then it is indiscernible over `C` and all members `z i` with `i ∈ S`. -/
theorem isIndiscernibleSeq_union_entries {δ : Type u₄} [LinearOrder I] [LinearOrder Λ]
    {a : I → γ → 𝕄} {C : Set 𝕄} {z : Λ → δ → 𝕄} {S : Set Λ} (h₀ : L.IsIndiscernibleSeq C a)
    (h : ∀ i ∈ S, L.IsIndiscernibleSeq (C ∪ entries z (S ∩ Iic i)) a) :
    L.IsIndiscernibleSeq (C ∪ entries z S) a := by
  classical
  refine isIndiscernibleSeq_of_forall_tuple fun m d hd => ?_
  -- the parameters lie in `C` or in finitely many members of the family
  obtain ⟨t, htS, ht, hdt⟩ := exists_finite_subset_entries (X := range d \ C)
    (by rintro _ ⟨⟨i, rfl⟩, hi⟩; exact (hd i).resolve_left hi)
    ((finite_range d).subset sdiff_subset)
  have hsub : range d ⊆ C ∪ entries z t := fun y hy => by
    by_cases hyC : y ∈ C
    exacts [.inl hyC, .inr (hdt ⟨hy, hyC⟩)]
  rcases t.eq_empty_or_nonempty with rfl | hne
  · exact h₀.mono (by simpa using hsub)
  · obtain ⟨i, hi, hmax⟩ := ht.exists_maximal hne
    exact (h i (htS hi)).mono (hsub.trans (union_subset_union_right _ (entries_mono fun k hk =>
      ⟨htS hk, (le_total k i).elim id fun hik => hmax hk hik⟩)))

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ γ]

include κ

/-- **Homogeneity for families.** Let `S` be a set of indices. If for each `i ∈ S` the members of
two families with indices `k ∈ S`, `k ≤ i`, are conjugate over the small set `C`, then the members
with indices in `S` are conjugate over `C`. -/
theorem exists_fixes_of_forall_le [LinearOrder I] [SmallerThan κ I] {C : Set 𝕄} [SmallerThan κ C]
    {e z : I → γ → 𝕄} {S : Set I}
    (h : ∀ i ∈ S, ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes C ∧ ∀ k ∈ S, k ≤ i → σ ∘ e k = z k) :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes C ∧ ∀ i ∈ S, σ ∘ e i = z i := by
  have : SmallerThan κ S := .of_injective _ Subtype.val_injective
  have key : L.ConjOver C (fun p : S × γ => e p.1 p.2) fun p => z p.1 p.2 := by
    refine conjOver_of_forall_realize fun n m φ f d hd hφ => ?_
    rcases n with _ | n
    · rwa [Subsingleton.elim (_ ∘ f) ((fun p : S × γ => e p.1 p.2) ∘ f)]
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ((f i).1 : I)
    obtain ⟨σ, hσ, hσz⟩ := h (f i).1 (f i).1.2
    refine (ConjOver.realize_iff ⟨σ, hσ, funext fun k => ?_⟩ φ hd).1 hφ
    exact congr_fun (hσz (f k).1 (f k).1.2 (hi k)) (f k).2
  obtain ⟨σ, hσ, hσz⟩ := (conjOver_prod_iff (c := fun i : S => e i) (c' := fun i : S => z i)).1 key
  exact ⟨σ, hσ, fun i hi => hσz ⟨i, hi⟩⟩

/-! ### The new row -/

variable [LinearOrder Λ] [SmallerThan κ Λ] {A M : Set 𝕄} [SmallerThan κ A] {s : Set Λ}
  {c : Λ → ℕ × γ → 𝕄}

/-- Let `e` be a family of tuples with a well-ordered set `K` of indices and smallest index `o`
such that each member is independent from the earlier members over `A`. Let `c` be a family of
sequences such that each of them is indiscernible over `A`, `e o` and the later ones. Then `e` has a
copy `z` over `A` with the same first member such that all other members are independent over `A`
from a given small set `B` and the earlier members, and such that each of the sequences is
indiscernible over `A`, the later ones and `z`. -/
theorem exists_family {K : Type u₄} [LinearOrder K] [WellFoundedLT K] [SmallerThan κ K] {o : K}
    (ho : ∀ j, o ≤ j) {e : K → γ → 𝕄}
    (he : ∀ j, L.ForkIndep A (range (e j)) (entries e (Iio j)))
    (hc : ∀ β ∈ s, L.IsIndiscernibleSeq (A ∪ range (e o) ∪ entries c (s ∩ Ioi β)) (row c β))
    (B : Set 𝕄) [SmallerThan κ B] :
    ∃ z : K → γ → 𝕄, z o = e o ∧ (∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ ∀ j, σ ∘ e j = z j) ∧
      (∀ j, j ≠ o → L.ForkIndep A (range (z j)) (B ∪ entries z (Iio j))) ∧
      ∀ β ∈ s, L.IsIndiscernibleSeq (A ∪ entries z univ ∪ entries c (s ∩ Ioi β)) (row c β) := by
  classical
  have : Nonempty (γ → 𝕄) := ⟨e o⟩
  let P (j : K) (z : K → γ → 𝕄) : Prop := (j = o → z j = e o) ∧
    (j ≠ o → L.ForkIndep A (range (z j)) (B ∪ entries z (Iio j))) ∧
    (∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ ∀ i ≤ j, σ ∘ e i = z i) ∧
    ∀ β ∈ s, L.IsIndiscernibleSeq (A ∪ entries z (Iic j) ∪ entries c (s ∩ Ioi β)) (row c β)
  have hc₀ (β : Λ) (hβ : β ∈ s) : L.IsIndiscernibleSeq (A ∪ entries c (s ∩ Ioi β)) (row c β) :=
    (hc β hβ).mono (union_subset_union_left _ subset_union_left)
  -- the members with indices in `S` together
  have hsum (z : K → γ → 𝕄) (S : Set K) (hS : ∀ i ∈ S, P i z) (β : Λ) (hβ : β ∈ s) :
      L.IsIndiscernibleSeq (A ∪ entries z S ∪ entries c (s ∩ Ioi β)) (row c β) := by
    rw [union_right_comm]
    refine isIndiscernibleSeq_union_entries (hc₀ β hβ) fun i hi => ?_
    rw [union_right_comm]
    exact ((hS i hi).2.2.2 β hβ).mono (union_subset_union_left _ (union_subset_union_right _
      (entries_mono inter_subset_right)))
  have hσsum (z : K → γ → 𝕄) (S : Set K) (hS : ∀ i ∈ S, P i z) :
      ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ ∀ i ∈ S, σ ∘ e i = z i :=
    exists_fixes_of_forall_le fun i hi =>
      let ⟨σ, hσ, h⟩ := (hS i hi).2.2.1
      ⟨σ, hσ, fun k _ hk => h k hk⟩
  obtain ⟨z, hz⟩ := exists_forall_of_step P (fun j z z' h hz => by
    have h₁ : entries z (Iio j) = entries z' (Iio j) := entries_congr fun i hi => h i hi.le
    have h₂ : entries z (Iic j) = entries z' (Iic j) := entries_congr fun i hi => h i hi
    refine ⟨fun hj => h j le_rfl ▸ hz.1 hj, fun hj => ?_, ?_, fun β hβ => h₂ ▸ hz.2.2.2 β hβ⟩
    · rw [← h j le_rfl, ← h₁]
      exact hz.2.1 hj
    · obtain ⟨σ, hσ, hσz⟩ := hz.2.2.1
      exact ⟨σ, hσ, fun i hi => (hσz i hi).trans (h i hi)⟩) (fun j z hz => by
    have hIio (x : γ → 𝕄) : entries (Function.update z j x) (Iio j) = entries z (Iio j) :=
      entries_congr fun i hi => Function.update_of_ne (ne_of_lt hi) _ _
    have hIic (x : γ → 𝕄) :
        entries (Function.update z j x) (Iic j) = entries z (Iio j) ∪ range x := by
      rw [← insert_Iio, entries_insert, hIio, Function.update_self, union_comm]
    by_cases hj : j = o
    · -- the first member
      subst hj
      have hbot : Iio j = ∅ := eq_empty_of_forall_notMem fun i hi => (ho i).not_gt hi
      refine ⟨e j, fun _ => Function.update_self _ _ _, fun h => (h rfl).elim,
        ⟨.refl L 𝕄, .refl A, fun i hi => ?_⟩, fun β hβ => ?_⟩
      · obtain rfl := le_antisymm hi (ho i)
        rw [Function.update_self]
        rfl
      · rw [hIic, hbot, entries_empty, empty_union]
        exact hc β hβ
    · -- a later member
      obtain ⟨σ, hσ, hσz⟩ := hσsum z (Iio j) hz
      have hfork : L.ForkIndep A (range (σ ∘ e j)) (entries z (Iio j)) := by
        have := (he j).image_of_fixes forkSmall_isInvariant hσ
        rwa [← range_comp, image_entries, entries_congr hσz] at this
      obtain ⟨t, ⟨ρ, hρ, hρt⟩, hti, htc⟩ := exists_conjOver_rows forkSmall_isInvariant
        (forkSmall_isIdealAt A) (hsum z (Iio j) hz) hfork (B ∪ entries z (Iio j))
      refine ⟨t, fun h => (hj h).elim, fun _ => ?_, ⟨ρ.comp σ, (hρ.mono subset_union_left).comp hσ,
        fun i hi => ?_⟩, fun β hβ => ?_⟩
      · rwa [Function.update_self, hIio]
      · rw [Equiv.comp_comp]
        rcases hi.lt_or_eq with hi | rfl
        · rw [hσz i hi, Function.update_of_ne hi.ne]
          exact hρ.comp_eq fun k => .inr (apply_mem_entries hi k)
        · rw [Function.update_self, hρt]
      · rw [hIic, ← union_assoc, union_right_comm]
        exact htc β hβ)
  have hσ := hσsum z univ fun i _ => hz i
  exact ⟨z, (hz o).1 rfl, by simpa using hσ, fun j hj => (hz j).2.1 hj,
    hsum z univ fun i _ => hz i⟩

variable (L) in
/-- The linear order `J` is **long** for the set `M`: every family of `γ`-tuples with indices in `J`
has members with indices `h 0 < h 1 < …` that have the same type over `M`. -/
def IsLong (M : Set 𝕄) (γ : Type u₂) (J : Type u₄) [LinearOrder J] : Prop :=
  ∀ z : J → γ → 𝕄, ∃ h : ℕ → J, StrictMono h ∧ ∀ i, L.ConjOver M (z (h 0)) (z (h i))

/-- **The new row.** Let `I` be a Morley sequence over `A`, and let `c` be a family of sequences
such that each of them is indiscernible over `A`, the first member of `I` and the later ones. Then
`I` has a copy `r` over `A` with the same first member such that the other members are independent
over `A` from a given small set `B` and the earlier members, and have the same type over `M`, and
such that each of the sequences is indiscernible over `A`, the later ones and `r`. -/
theorem exists_row {J : Type u₄} [LinearOrder J] [WellFoundedLT J] [SmallerThan κ J]
    (hJ : IsLong L M γ J) {I : ℕ → γ → 𝕄} (hI : L.IsMorleySequenceOver A I)
    (hc : ∀ β ∈ s, L.IsIndiscernibleSeq (A ∪ range (I 0) ∪ entries c (s ∩ Ioi β)) (row c β))
    (B : Set 𝕄) [SmallerThan κ B] :
    ∃ r : ℕ → γ → 𝕄, r 0 = I 0 ∧ (∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes A ∧ ∀ i, σ ∘ I i = r i) ∧
      (∀ i, L.ConjOver M (r 1) (r (i + 1))) ∧
      (∀ i, L.ForkIndep A (range (r (i + 1))) (B ∪ entries r (Iio (i + 1)))) ∧
      ∀ β ∈ s, L.IsIndiscernibleSeq (A ∪ entries r univ ∪ entries c (s ∩ Ioi β)) (row c β) := by
  -- we extend the Morley sequence to a family with indices in `ℕ ⊕ₗ J`
  have : SmallerThan κ (ℕ ⊕ₗ J) := inferInstanceAs (SmallerThan κ (ℕ ⊕ J))
  let g : ℕ → ℕ ⊕ₗ J := fun i => toLex (.inl i)
  have hg : StrictMono g := Sum.Lex.inl_strictMono
  obtain ⟨e, he, heg⟩ := hI.1.exists_extend hg
  have hfork := IsMorleySequenceOver.forkIndep_range_entries (g := g)
    (show L.IsMorleySequenceOver A fun i => e (g i) by simpa only [heg] using hI) he hg
  have ho (j : ℕ ⊕ₗ J) : g 0 ≤ j := by
    rcases j with i | j
    · exact hg.monotone (Nat.zero_le i)
    · exact Sum.Lex.inl_le_inr _ _
  obtain ⟨z, hz₀, ⟨σ, hσ, hσz⟩, hzi, hzc⟩ := exists_family ho hfork (by rwa [heg]) B
  -- we choose members with the same type over `M`
  obtain ⟨h, hh, hM⟩ := hJ fun j => z (toLex (.inr j))
  let q : ℕ → ℕ ⊕ₗ J := fun i => i.casesOn (g 0) fun i => toLex (.inr (h i))
  have hq : StrictMono q := strictMono_nat_of_lt_succ fun i => by
    cases i with
    | zero => exact Sum.Lex.inl_lt_inr _ _
    | succ i => exact Sum.Lex.inr_strictMono (hh i.lt_succ_self)
  obtain ⟨ρ, hρ, hρe⟩ := he.exists_fixes (e := g) (e' := q) fun i j =>
    hg.lt_iff_lt.trans hq.lt_iff_lt.symm
  refine ⟨fun i => z (q i), hz₀.trans (heg 0), ⟨σ.comp ρ, hσ.comp hρ, fun i => ?_⟩, hM,
    fun i => ?_, fun β hβ => (hzc β hβ).mono ?_⟩
  · rw [Equiv.comp_comp, ← heg, hρe, hσz]
  · refine (hzi (q (i + 1)) (hq i.succ_pos).ne').mono_right (union_subset_union_right _ ?_)
    rw [entries_comp]
    exact entries_mono (image_subset_iff.2 fun k hk => hq hk)
  · refine union_subset_union_left _ (union_subset_union_right _ ?_)
    rw [entries_comp]
    exact entries_mono (subset_univ _)

end P0063
