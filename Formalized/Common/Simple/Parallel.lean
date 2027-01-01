module

public import Formalized.Common.NSOP1.Lascar
public import Formalized.Common.Simple.Sequences

/-!
# Parallel strong types in simple theories

Let `𝕄` be a monster model of a simple theory. We consider Lascar strong types over small sets. Two
of them are *parallel* if they can be connected by a finite chain of strong types such that any two
neighbours have a common nonforking extension. The canonical base of a strong type is the
hyperimaginary that belongs to its class of parallel types; see B. Hart, B. Kim and A. Pillay,
*Coordinatisation and canonical bases in simple theories*, J. Symb. Log. 65 (2000), 293–309. This
file contains the facts on parallel types that are needed for canonical bases, without
hyperimaginaries.

A strong type is given by a pair `p = (a, B)` of a tuple and a set.

* `FirstOrder.Language.HaveCommonExtension`: two strong types have a common nonforking extension.
* `FirstOrder.Language.Parallel`: two strong types are parallel.
* `FirstOrder.Language.ParallelStep`: two types over models have a common nonforking extension.
* `FirstOrder.Language.ParallelStep.exists_between_of_transGen`: two parallel types over models are
  connected by a chain with only one type in the middle. Its base can be chosen independent from
  everything that is given, over the first model.
* `FirstOrder.Language.ParallelStep.exists_image_between`: the type in the middle can also be chosen
  as a conjugate of the first type.
* `FirstOrder.Language.Parallel.forkIndep`: let the strong types of `a` over `B` and of `a'` over
  `B'` be parallel, and let `A ⊆ B ∩ B'`. If `a` is independent from `B'` over `A`, then it is
  independent from `B` over `A`.
* `FirstOrder.Language.Parallel.of_fixes`: an automorphism that fixes a model `N ⊇ B'` maps the
  strong type of `a` over `B` to a parallel type.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {A B C D E M N : Set 𝕄} {γ : Type u₁}
  {a b : γ → 𝕄} {p q r : (γ → 𝕄) × Set 𝕄} {κ : Cardinal.{w}}

/-! ### Definitions -/

variable (L) in
/-- The Lascar strong types of `p.1` over `p.2` and of `q.1` over `q.2` have a **common nonforking
extension**: there is a tuple that realizes both of them and that is independent from `p.2 ∪ q.2`
over `p.2` and over `q.2`. -/
def HaveCommonExtension (p q : (γ → 𝕄) × Set 𝕄) : Prop :=
  ∃ d : γ → 𝕄, L.SameLascarType p.2 p.1 d ∧ L.SameLascarType q.2 q.1 d ∧
    L.ForkIndep p.2 (range d) q.2 ∧ L.ForkIndep q.2 (range d) p.2

variable (L) in
/-- The Lascar strong types of `p.1` over `p.2` and of `q.1` over `q.2` are **parallel**: they are
connected by a finite chain of strong types over sets with fewer than `κ` elements such that any two
neighbours have a common nonforking extension. -/
def Parallel (κ : Cardinal.{w}) : (γ → 𝕄) × Set 𝕄 → (γ → 𝕄) × Set 𝕄 → Prop :=
  Relation.TransGen fun p q =>
    SmallerThan κ p.2 ∧ SmallerThan κ q.2 ∧ L.HaveCommonExtension p q

variable (L) in
/-- The types of `p.1` over `p.2` and of `q.1` over `q.2` have a common nonforking extension, where
`p.2` and `q.2` are small models. -/
structure ParallelStep (κ : Cardinal.{w}) (p q : (γ → 𝕄) × Set 𝕄) : Prop where
  isModelSet_left : IsModelSet L p.2
  smallerThan_left : SmallerThan κ p.2
  isModelSet_right : IsModelSet L q.2
  smallerThan_right : SmallerThan κ q.2
  exists_extension : ∃ d : γ → 𝕄, L.ConjOver p.2 p.1 d ∧ L.ConjOver q.2 q.1 d ∧
    L.ForkIndep p.2 (range d) q.2 ∧ L.ForkIndep q.2 (range d) p.2

theorem HaveCommonExtension.symm (h : L.HaveCommonExtension p q) : L.HaveCommonExtension q p := by
  obtain ⟨d, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨d, h₂, h₁, h₄, h₃⟩

theorem ParallelStep.symm (h : L.ParallelStep κ p q) : L.ParallelStep κ q p := by
  obtain ⟨_, _, _, _, d, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨‹_›, ‹_›, ‹_›, ‹_›, d, h₂, h₁, h₄, h₃⟩

/-- An automorphism maps tuples with the same strong type to tuples with the same strong type. -/
theorem SameLascarType.image_comp (h : L.SameLascarType B a b) (σ : 𝕄 ≃[L] 𝕄) :
    L.SameLascarType (σ '' B) (σ ∘ a) (σ ∘ b) := by
  induction h with
  | rel a b h =>
    obtain ⟨M, hM, hab⟩ := h
    have : IsModelSet L (M : Set 𝕄) := ⟨M, rfl⟩
    have h : IsModelSet L (σ '' (M : Set 𝕄)) := inferInstance
    obtain ⟨N, hN⟩ := h.exists_eq
    refine Relation.EqvGen.rel (σ ∘ a) (σ ∘ b) ⟨N, ?_, ?_⟩
    · rw [hN]
      exact image_mono hM
    · rw [hN]
      exact hab.image_comp σ
  | refl a => exact SameLascarType.refl _ _
  | symm a b _ ih => exact SameLascarType.symm ih
  | trans a b c _ _ ih ih' => exact SameLascarType.trans ih ih'

/-- Tuples that are conjugate over `C ∪ B` have the same relation of independence to `B`. -/
theorem ForkIndep.of_conjOver (h : L.ForkIndep C (range a) B) (hab : L.ConjOver (C ∪ B) a b) :
    L.ForkIndep C (range b) B := by
  obtain ⟨σ, hσ, rfl⟩ := hab
  rw [range_comp]
  exact h.image_left forkSmall_isInvariant hσ

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ A]
  [SmallerThan κ B] [SmallerThan κ C] [SmallerThan κ D] [SmallerThan κ E] [SmallerThan κ M]
  [SmallerThan κ N] [SmallerThan κ γ]

include κ

/-! ### Facts on sequences -/

omit [IsSimpleIn L 𝕄] [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ D] [SmallerThan κ E]
  [SmallerThan κ M] [SmallerThan κ N] in
/-- A sequence that is indiscernible over `C` is a Morley sequence over `C` if its first member is
independent over `C` from all later ones. -/
theorem IsIndiscernibleSeq.isMorleySequenceOver_of_forkIndep_Ioi [IsSimpleIn L 𝕄] {c : ℕ → γ → 𝕄}
    (hc : L.IsIndiscernibleSeq C c) (h : L.ForkIndep C (range (c 0)) (entries c (Ioi 0))) :
    L.IsMorleySequenceOver C c := by
  refine isMorleySequenceOver_iff.2 ⟨hc, fun i => ?_⟩
  have key (i : ℕ) : L.ForkIndep C (range (c i)) (entries c (Ioi i)) := by
    obtain ⟨σ, hσ, hσc⟩ := hc.exists_fixes (J := ℕ) (e := fun j => j) (e' := fun j => i + j)
      (by simp)
    have := h.image_of_fixes forkSmall_isInvariant hσ
    rw [← range_comp, image_entries, hσc 0] at this
    refine this.mono_right ?_
    rintro _ ⟨j, hj, k, rfl⟩
    refine ⟨j - i, Nat.sub_pos_of_lt hj, k, ?_⟩
    have := congr_fun (hσc (j - i)) k
    rwa [Nat.add_sub_cancel' (le_of_lt hj)] at this
  have : SmallerThan κ ℕᵒᵈ := .of_injective OrderDual.ofDual OrderDual.ofDual.injective
  have h' := forkIndep_entries_of_forall_lt (L := L) (I := ℕᵒᵈ) (C := C)
    (a := fun j => c (OrderDual.ofDual j)) (s := {j | OrderDual.ofDual j < i})
    (t := {OrderDual.toDual i}) (fun j _ => key _) (by
      rintro j hj _ rfl
      exact hj)
  rw [entries_singleton] at h'
  exact ForkIndep.symm h'

omit [IsSimpleIn L 𝕄] [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ D] [SmallerThan κ E]
  [SmallerThan κ M] [SmallerThan κ N] in
/-- The members of a sequence that is indiscernible over `C` have the same strong type over `C`. -/
theorem IsIndiscernibleSeq.sameLascarType [HasExistenceIn L 𝕄] {c : ℕ → γ → 𝕄}
    (hc : L.IsIndiscernibleSeq C c) (i j : ℕ) : L.SameLascarType C (c i) (c j) := by
  obtain ⟨P, _, _, hCP, hP, -⟩ := hc.exists_isModelSet (g := id) strictMono_id Subset.rfl
    (forkIndep_of_subset Subset.rfl _)
  obtain ⟨σ, hσ, h⟩ := hP.conjOver i j
  rw [← h]
  exact .of_fixes hCP hσ _

omit [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ C] [SmallerThan κ M] [SmallerThan κ N] in
/-- For every tuple `d` there is a sequence of length `ω + ω` that is indiscernible over `D` such
that both halves are Morley sequences over `D`, all members are conjugate to `d` over `D`, and all
members together are independent from `E` over `D`. The first member of the second half is
independent over `D` from the first half. -/
theorem exists_isIndiscernibleSeq_add (d : γ → 𝕄) (D E : Set 𝕄) [SmallerThan κ D]
    [SmallerThan κ E] : ∃ e : ℕ ⊕ₗ ℕ → γ → 𝕄, L.IsIndiscernibleSeq D e ∧
      (∀ i, L.ConjOver D d (e i)) ∧ L.IsMorleySequenceOver D (fun i : ℕ => e (Sum.inlₗ i)) ∧
        L.ForkIndep D (range (e (Sum.inrₗ 0))) (firstHalf D e) ∧
          L.ForkIndep D (entries e univ) E := by
  obtain ⟨c, hc, rfl⟩ := exists_isMorleySequenceOver L D d
  obtain ⟨e, he, hec⟩ := (isMorleySequenceOver_iff.1 hc).1.exists_continuation
  obtain rfl : (fun i => e (Sum.inlₗ i)) = c := funext hec
  obtain ⟨σ, hσ, hE⟩ := exists_fixes_forkIndep L D (entries e univ) E
  have he' := he.image σ
  rw [hσ.image_eq] at he'
  have hinl : L.IsMorleySequenceOver D fun i : ℕ => σ ∘ e (Sum.inlₗ i) := hc.image_of_fixes hσ
  refine ⟨fun i => σ ∘ e i, he', fun i => (he.conjOver _ i).trans ⟨σ, hσ, rfl⟩, hinl, ?_, ?_⟩
  · -- the second half is conjugate to the first one
    obtain ⟨τ, hτ, hτe⟩ := he'.exists_fixes (J := ℕ) (e := Sum.inlₗ) (e' := Sum.inrₗ)
      fun i j => strictMono_inlₗ.lt_iff_lt.trans strictMono_inrₗ.lt_iff_lt.symm
    refine (he'.isMorleySequenceOver_inr_iff id).1 ?_
    convert hinl.image_of_fixes hτ using 2 with i
    exact (hτe i).symm
  · rwa [← image_entries]

omit [SmallerThan κ B] [SmallerThan κ C] [SmallerThan κ E] [SmallerThan κ M] [SmallerThan κ N] in
/-- Let `e` be a sequence of length `ω + ω` that is indiscernible over `D ⊇ A`. Then the second half
is independent from `D` over `A` and the first half. -/
theorem IsIndiscernibleSeq.forkIndep_inr {e : ℕ ⊕ₗ ℕ → γ → 𝕄} (he : L.IsIndiscernibleSeq D e)
    (hAD : A ⊆ D) :
    L.ForkIndep (firstHalf A e) (entries (fun i : ℕ => e (Sum.inrₗ i)) univ) D := by
  refine ForkIndep.symm ((he.mono hAD).isMorleySequenceOver_inr.forkIndep_of_isIndiscernibleSeq ?_)
  exact he.inr_firstHalf.mono
    (union_subset (union_subset_union_left _ hAD) subset_union_left)

omit [SmallerThan κ B] [SmallerThan κ C] [SmallerThan κ D] [SmallerThan κ E] [SmallerThan κ N] in
/-- Let `k` be a Morley sequence over the model `M` that begins with a conjugate of `v`, and let `v`
be independent from `k` over `M`. If `v` is also independent from `k` over `A ⊆ M`, then `v` is
independent from `M` over `A`. In other words, the sequence `k` contains everything over which the
type of `v` over `M` does not fork. -/
theorem ForkIndep.of_isMorleySequenceOver [IsModelSet L M] {v : γ → 𝕄} {k : ℕ → γ → 𝕄}
    (hk : L.IsMorleySequenceOver M k) (hv : L.ConjOver M v (k 0)) (hAM : A ⊆ M)
    (h₁ : L.ForkIndep M (range v) (entries k univ))
    (h₂ : L.ForkIndep A (range v) (entries k univ)) : L.ForkIndep A (range v) M := by
  obtain ⟨e, he, hek⟩ := (isMorleySequenceOver_iff.1 hk).1.exists_continuation
  obtain rfl : (fun i => e (Sum.inlₗ i)) = k := funext hek
  -- the first half `K`, the next member `w`, and the later members `t`
  set K : Set 𝕄 := entries (fun i : ℕ => e (Sum.inlₗ i)) univ with hK
  set w : γ → 𝕄 := e (Sum.inrₗ 0) with hw_def
  let s : ℕ × γ → 𝕄 := fun x => e (Sum.inrₗ x.1) x.2
  let t : ℕ × γ → 𝕄 := fun x => e (Sum.inrₗ (x.1 + 1)) x.2
  have hvw : L.ConjOver M v w := hv.trans (he.conjOver _ _)
  obtain ⟨π, hπ, hπe⟩ := he.exists_fixes (J := ℕ) (e := Sum.inrₗ) (e' := fun j => Sum.inrₗ (j + 1))
    fun i j => strictMono_inrₗ.lt_iff_lt.trans
      ((Nat.add_lt_add_iff_right (k := 1)).symm.trans strictMono_inrₗ.lt_iff_lt.symm)
  have hst : L.ConjOver M s t := ⟨π, hπ, funext fun x => congr_fun (hπe x.1) x.2⟩
  have hs : L.IsMorleySequenceOver M fun i : ℕ => e (Sum.inrₗ i) := by
    obtain ⟨τ, hτ, hτe⟩ := he.exists_fixes (J := ℕ) (e := Sum.inlₗ) (e' := Sum.inrₗ)
      fun i j => strictMono_inlₗ.lt_iff_lt.trans strictMono_inrₗ.lt_iff_lt.symm
    convert hk.image_of_fixes hτ using 2 with i
    exact (hτe i).symm
  have hsS : range s = entries (fun i : ℕ => e (Sum.inrₗ i)) univ :=
    (entries_univ fun i : ℕ => e (Sum.inrₗ i)).symm
  have hsK : L.ForkIndep M (range s) K := by
    rw [hsS]
    exact hk.forkIndep_of_isIndiscernibleSeq he.inl_union_entries
  have hts : range t ⊆ range s := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(x.1 + 1, x.2), rfl⟩
  have hws : range w ⊆ range s := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(0, x), rfl⟩
  have htw : L.ForkIndep M (range t) (range w) := by
    have := hs.forkIndep_entries (s := Ici 1) (t := {0}) (by rintro i hi _ rfl; exact hi)
    rw [entries_singleton] at this
    refine this.mono_left ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x.1 + 1, Nat.le_add_left 1 x.1, x.2, rfl⟩
  -- a copy of the sequence that is independent from `K` and `v`
  obtain ⟨σ, hσ, hσe⟩ := exists_fixes_forkIndep L M (entries e univ) (K ∪ range v)
  have hKe : σ '' K ⊆ σ '' entries e univ := by
    refine image_mono ?_
    rintro _ ⟨i, -, x, rfl⟩
    exact apply_mem_entries (mem_univ _) x
  have hKσ : L.ForkIndep M K (σ '' K) := by indep only [hσe, hKe]
  -- a tuple `v'` that has the relation of `v` to `K` and the relation of `w` to the copy
  obtain ⟨v', hv₁, hv₂, hv₃⟩ := ForkIndep.exists_conjOver (C := M) (a := v) (a' := σ ∘ w)
    (hvw.trans ⟨σ, hσ, rfl⟩) h₁ (B := σ '' K) (by
      have := (hsK.mono_left hws).image_of_fixes forkSmall_isInvariant hσ
      rwa [← range_comp] at this) hKσ
  obtain ⟨τ, hτ, hτw⟩ := hv₂
  have hρ : (τ.comp σ).Fixes M := (hτ.mono subset_union_left).comp hσ
  have hρK : (τ.comp σ) '' K = σ '' K := by
    rw [Equiv.image_comp, (hτ.mono subset_union_right).image_eq]
  have hρw : (τ.comp σ) ∘ w = v' := by rw [Equiv.comp_comp, hτw]
  -- a common continuation `z` of `K` and of the copy followed by `v'`
  obtain ⟨z, hz₁, hz₂, hz₃⟩ := ForkIndep.exists_conjOver (C := M) (a := s) (a' := (τ.comp σ) ∘ t)
    (hst.trans ⟨_, hρ, rfl⟩) hsK (B := σ '' K ∪ range v') (by
      have h : L.ForkIndep M (range t) (K ∪ range w) := by indep only [hsK, htw, hts, hws]
      have := h.image_of_fixes forkSmall_isInvariant hρ
      rwa [← range_comp, image_union, hρK, ← range_comp, hρw] at this)
    (by indep only [hv₃, hKσ])
  -- so `v'` is independent from `z` over `A`
  have hzM : L.ForkIndep (A ∪ K) (range z) M := by
    have := he.forkIndep_inr hAM
    rw [← hsS] at this
    exact this.of_conjOver (hz₁.mono (union_subset (union_subset_union_left _ hAM)
      subset_union_left))
  have hvK : L.ForkIndep A (range v') K := h₂.of_conjOver (hv₁.mono (union_subset_union_left _ hAM))
  have hvz : L.ForkIndep A (range v') (range z) := by indep only [hz₃, hzM, hvK, hAM]
  -- we go back to the first sequence: `w` is independent over `A` from the later members
  obtain ⟨θ, hθ, hθz⟩ := hz₂
  have hμ : (θ.comp (τ.comp σ)).Fixes M := (hθ.mono subset_union_left).comp hρ
  have hμw : (θ.comp (τ.comp σ)) ∘ w = v' := by
    rw [Equiv.comp_comp, hρw]
    exact hθ.comp_eq fun x => .inr (.inr ⟨x, rfl⟩)
  have hμt : (θ.comp (τ.comp σ)) ∘ t = z := by rw [Equiv.comp_comp, hθz]
  have hwt : L.ForkIndep A (range w) (range t) := by
    have := hvz.image_of_fixes forkSmall_isInvariant (hμ.mono hAM).symm
    rwa [← range_comp, ← range_comp, ← hμw, ← hμt, Equiv.symm_comp_comp, Equiv.symm_comp_comp]
      at this
  -- so the second half is a Morley sequence over `A`, and it is indiscernible over `M`
  have hind := (isMorleySequenceOver_iff.1 hs).1
  have hmor := (hind.mono hAM).isMorleySequenceOver_of_forkIndep_Ioi (hwt.mono_right (by
    rintro _ ⟨i, hi, x, rfl⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hi)
    exact ⟨(j, x), rfl⟩))
  have hMw := (hmor.forkIndep_of_isIndiscernibleSeq (D := M) (by
    rwa [union_eq_right.2 hAM])).mono_right (range_subset_entries (mem_univ 0))
  exact (ForkIndep.symm hMw).of_conjOver (by
    rw [union_eq_right.2 hAM]
    exact hvw.symm)

/-! ### Types over models -/

namespace ParallelStep

omit [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ C] [SmallerThan κ D] [SmallerThan κ E]
  [SmallerThan κ M] [SmallerThan κ N] in
/-- If the bases of two types are independent over the base of a type that has common nonforking
extensions with both of them, then the two types have a common nonforking extension, too. This is
the independence theorem. -/
theorem trans (h : L.ParallelStep κ p q) (h' : L.ParallelStep κ q r)
    (hi : L.ForkIndep q.2 p.2 r.2) : L.ParallelStep κ p r := by
  obtain ⟨_, _, _, _, d₁, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨_, _, _, _, d₂, h₁', h₂', h₃', h₄'⟩ := h'
  obtain ⟨d, hd₁, hd₂, hd⟩ := ForkIndep.exists_conjOver (h₂.symm.trans h₁') h₄ h₃' hi
  have h₅ := h₃.of_conjOver (by rwa [union_comm])
  have h₆ := h₄'.of_conjOver (by rwa [union_comm])
  exact ⟨‹_›, ‹_›, ‹_›, ‹_›, d, h₁.trans (hd₁.mono subset_union_right),
    h₂'.trans (hd₂.mono subset_union_right), by indep only [hd, h₅], by indep only [hd, h₆]⟩

omit [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ C] [SmallerThan κ D] [SmallerThan κ M]
  [SmallerThan κ N] in
/-- Between two types with a common nonforking extension there is a third one, whose base is
independent from everything that is given, over both of the old bases. The new type is the type of a
member of a Morley sequence over a model that contains all earlier members. -/
theorem exists_between (h : L.ParallelStep κ p q) (E : Set 𝕄) [SmallerThan κ E] :
    ∃ r, L.ParallelStep κ p r ∧ L.ParallelStep κ r q ∧ L.ForkIndep p.2 r.2 (q.2 ∪ E) ∧
      L.ForkIndep q.2 r.2 (p.2 ∪ E) := by
  obtain ⟨_, _, _, _, d, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨e, he, hd, hinl, hw, hE⟩ := exists_isIndiscernibleSeq_add (L := L) d (p.2 ∪ q.2) E
  -- the first half `F`, and the first member `w` of the second half
  set F : Set 𝕄 := entries (fun i : ℕ => e (Sum.inlₗ i)) univ with hF
  set w := e (Sum.inrₗ 0)
  have hFe : F ⊆ entries e univ := by
    rintro _ ⟨i, -, k, rfl⟩
    exact apply_mem_entries (mem_univ _) k
  have hwe : range w ⊆ entries e univ := range_subset_entries (mem_univ _)
  have hwF : L.ForkIndep (p.2 ∪ q.2) (range w) F := hw.mono_right subset_union_right
  -- every member of the sequence is independent from both bases
  have hp (i) : L.ForkIndep p.2 (range (e i)) q.2 := h₃.of_conjOver (hd i)
  have hq (i) : L.ForkIndep q.2 (range (e i)) p.2 := h₄.of_conjOver (by
    rw [union_comm]
    exact hd i)
  have hFp : L.ForkIndep p.2 F q.2 := by
    rw [hF, entries_eq_biUnion, biUnion_univ]
    exact (hinl.indepFam.descend fun i => hp _).2
  have hFq : L.ForkIndep q.2 F p.2 := by
    rw [hF, entries_eq_biUnion, biUnion_univ]
    refine (IndepFam.descend (C := q.2) (A := p.2) ?_ fun i => hq _).2
    rw [union_comm]
    exact hinl.indepFam
  -- the first half determines the type of `w` over the two bases
  have hFw : L.ForkIndep F (range w) (p.2 ∪ q.2) := by
    have := (he.forkIndep_inr (empty_subset _)).mono_left
      (range_subset_entries (a := fun i : ℕ => e (Sum.inrₗ i)) (mem_univ 0))
    rwa [firstHalf, empty_union] at this
  obtain ⟨X, _, _, hFX, hX⟩ := exists_isModelSet_forkIndep L F (range w ∪ (p.2 ∪ q.2) ∪ E)
  have hwp := hp (Sum.inrₗ 0)
  have hwq := hq (Sum.inrₗ 0)
  have hpw := h₁.trans ((hd (Sum.inrₗ 0)).mono subset_union_left)
  have hqw := h₂.trans ((hd (Sum.inrₗ 0)).mono subset_union_right)
  exact ⟨(w, X), ⟨‹_›, ‹_›, ‹_›, ‹_›, w, hpw, .refl X w, by indep only [hwp, hwF, hX, hFX],
    by indep only [hFw, hX, hFX]⟩, ⟨‹_›, ‹_›, ‹_›, ‹_›, w, .refl X w, hqw,
      by indep only [hFw, hX, hFX], by indep only [hwq, hwF, hX, hFX]⟩,
    by indep only [hFp, hE, hX, hFX, hFe], by indep only [hFq, hE, hX, hFX, hFe]⟩

omit [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ C] [SmallerThan κ D] [SmallerThan κ M]
  [SmallerThan κ N] in
/-- Two parallel types over models are connected by a chain with only one type in the middle. The
base of this type can be chosen independent from everything that is given, over the first model. -/
theorem exists_between_of_transGen (h : Relation.TransGen (L.ParallelStep κ) p q) (E : Set 𝕄)
    [SmallerThan κ E] : ∃ r, L.ParallelStep κ p r ∧ L.ParallelStep κ r q ∧
      L.ForkIndep p.2 r.2 (q.2 ∪ E) := by
  induction h with
  | single h =>
    obtain ⟨r, h₁, h₂, h₃, -⟩ := h.exists_between E
    exact ⟨r, h₁, h₂, h₃⟩
  | @tail b c _ h' ih =>
    have := h'.smallerThan_right
    obtain ⟨x, hx₁, hx₂, -⟩ := ih
    have := hx₁.smallerThan_left
    have := hx₁.smallerThan_right
    have := hx₂.smallerThan_right
    obtain ⟨y, hy₁, hy₂, hy₃, hy₄⟩ := hx₂.exists_between (p.2 ∪ c.2)
    have := hy₁.smallerThan_right
    have h₁ := hy₂.trans h' (by indep only [hy₄])
    have h₂ := hx₁.trans hy₁ (by indep only [hy₃])
    obtain ⟨z, hz₁, hz₂, hz₃, hz₄⟩ := h₂.exists_between (c.2 ∪ E)
    have := hz₁.smallerThan_right
    exact ⟨z, hz₁, hz₂.trans h₁ (by indep only [hz₄]), by indep only [hz₃]⟩

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ A] [SmallerThan κ B]
  [SmallerThan κ C] [SmallerThan κ D] [SmallerThan κ E] [SmallerThan κ M] [SmallerThan κ N]
  [SmallerThan κ γ] in
/-- An automorphism over the base of `q` maps `p` to a type that also has a common nonforking
extension with `q`. -/
theorem image_left (h : L.ParallelStep κ p q) {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes q.2) :
    L.ParallelStep κ (σ ∘ p.1, σ '' p.2) q := by
  obtain ⟨_, _, _, _, d, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨inferInstance, inferInstance, ‹_›, ‹_›, σ ∘ d, ConjOver.image h₁ σ,
    h₂.trans ⟨σ, hσ, rfl⟩, ?_, ?_⟩
  · have := h₃.image forkSmall_isInvariant σ
    rwa [← range_comp, hσ.image_eq] at this
  · have := h₄.image forkSmall_isInvariant σ
    rwa [← range_comp, hσ.image_eq] at this

omit [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ C] [SmallerThan κ D] [SmallerThan κ E]
  [SmallerThan κ M] [SmallerThan κ N] in
/-- Between two types that are connected by a chain of common nonforking extensions there is a
conjugate of the first type that has common nonforking extensions with both of them. -/
theorem exists_image_between (h : Relation.TransGen (L.ParallelStep κ) p q) :
    ∃ σ : 𝕄 ≃[L] 𝕄, L.ParallelStep κ p (σ ∘ p.1, σ '' p.2) ∧
      L.ParallelStep κ (σ ∘ p.1, σ '' p.2) q := by
  obtain ⟨r, hpr, hrq, -⟩ := exists_between_of_transGen h ∅
  have := hpr.smallerThan_left
  have := hrq.smallerThan_left
  have := hrq.smallerThan_right
  obtain ⟨σ, hσ, hσp⟩ := exists_fixes_forkIndep L r.2 p.2 (p.2 ∪ q.2)
  have h₁ := hpr.image_left hσ
  exact ⟨σ, (h₁.trans hpr.symm (hσp.mono_right subset_union_left)).symm,
    h₁.trans hrq (hσp.mono_right subset_union_right)⟩

omit [SmallerThan κ B] [SmallerThan κ C] [SmallerThan κ D] [SmallerThan κ E] [SmallerThan κ M]
  [SmallerThan κ N] in
/-- Let the types of `p.1` over the model `p.2` and of `q.1` over the model `q.2 ⊇ A` have a common
nonforking extension. If `q.1` is independent from `p.2` over `A`, then it is independent from `q.2`
over `A`. -/
theorem forkIndep (h : L.ParallelStep κ p q) (hA : A ⊆ q.2)
    (hv : L.ForkIndep A (range q.1) p.2) : L.ForkIndep A (range q.1) q.2 := by
  obtain ⟨_, _, _, _, d, h₁, h₂, h₃, h₄⟩ := h
  -- a Morley sequence of the common extension
  obtain ⟨e, he, hd, hinl, -, hE⟩ :=
    exists_isIndiscernibleSeq_add (L := L) d (p.2 ∪ q.2) (range q.1)
  set K : Set 𝕄 := entries (fun i : ℕ => e (Sum.inlₗ i)) univ with hK
  have hKe : K ⊆ entries e univ := by
    rintro _ ⟨i, -, k, rfl⟩
    exact apply_mem_entries (mem_univ _) k
  have hKp : L.ForkIndep p.2 K q.2 := by
    rw [hK, entries_eq_biUnion, biUnion_univ]
    exact (hinl.indepFam.descend fun i => h₃.of_conjOver (hd _)).2
  have hKq := IndepFam.descend (C := q.2) (A := p.2)
    (u := fun i : ℕ => range (e (Sum.inlₗ i))) (by
      rw [union_comm]
      exact hinl.indepFam) fun i => h₄.of_conjOver (by
        rw [union_comm]
        exact hd _)
  -- it is a Morley sequence over `q.2`, too
  have hmor : L.IsMorleySequenceOver q.2 fun i : ℕ => e (Sum.inlₗ i) := by
    refine isMorleySequenceOver_iff.2
      ⟨(isMorleySequenceOver_iff.1 hinl).1.mono subset_union_right, fun i => ?_⟩
    refine hKq.1.forkIndep (s := {i}) (t := Iio i) (by simp) (by simp) ?_
    rw [entries_eq_biUnion]
    exact subset_union_right
  have hKq₂ : L.ForkIndep q.2 K p.2 := by
    rw [hK, entries_eq_biUnion, biUnion_univ]
    exact hKq.2
  exact ForkIndep.of_isMorleySequenceOver hmor
    (h₂.trans ((hd _).mono subset_union_right)) hA (by indep only [hE, hKe, hKq₂])
    (by indep only [hE, hKe, hKp, hv, hA])

omit [SmallerThan κ B] [SmallerThan κ C] [SmallerThan κ D] [SmallerThan κ E] [SmallerThan κ M]
  [SmallerThan κ N] in
/-- The same for parallel types over models. -/
theorem forkIndep_of_transGen (h : Relation.TransGen (L.ParallelStep κ) p q) (hAp : A ⊆ p.2)
    (hAq : A ⊆ q.2) (hv : L.ForkIndep A (range q.1) p.2) : L.ForkIndep A (range q.1) q.2 := by
  obtain ⟨r, h₁, h₂, h₃⟩ := exists_between_of_transGen h (range q.1)
  have := h₁.smallerThan_left
  have := h₁.smallerThan_right
  have := h₂.smallerThan_right
  exact h₂.forkIndep hAq (by indep only [h₃, hv, hAp])

end ParallelStep

/-! ### Strong types over sets -/

omit [SmallerThan κ A] [SmallerThan κ C] [SmallerThan κ D] [SmallerThan κ E] in
/-- **The independence theorem** for Lascar strong types: two realizations of one strong type over
`B` that are independent over `B` from the models `M` and `N`, where `M` and `N` are independent
over `B`, have types over `M` and `N` with a common nonforking extension. -/
theorem SameLascarType.parallelStep [IsModelSet L M] [IsModelSet L N] (h : L.SameLascarType B a b)
    (hBM : B ⊆ M) (hBN : B ⊆ N) (ha : L.ForkIndep B (range a) M) (hb : L.ForkIndep B (range b) N)
    (hMN : L.ForkIndep B M N) : L.ParallelStep κ (a, M) (b, N) := by
  simp only [forkIndep_iff_kimIndepSet] at ha hb hMN
  obtain ⟨d, hd₁, hd₂, hd⟩ := KimIndepSet.exists_conjOver h ha hb hMN
  rw [← forkIndep_iff_kimIndepSet] at hd
  exact ⟨‹_›, ‹_›, ‹_›, ‹_›, d, hd₁.mono subset_union_right, hd₂.mono subset_union_right,
    by indep only [hd, hBM, hBN], by indep only [hd, hBM, hBN]⟩

omit [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ C] [SmallerThan κ D] [SmallerThan κ E] in
/-- If two strong types have a common nonforking extension, then their nonforking extensions to
models are connected by a chain. -/
theorem HaveCommonExtension.transGen [SmallerThan κ p.2] [SmallerThan κ q.2] [IsModelSet L M]
    [IsModelSet L N] (h : L.HaveCommonExtension p q) (hpM : p.2 ⊆ M) (hqN : q.2 ⊆ N)
    (hM : L.ForkIndep p.2 (range p.1) M) (hN : L.ForkIndep q.2 (range q.1) N) :
    Relation.TransGen (L.ParallelStep κ) (p.1, M) (q.1, N) := by
  obtain ⟨d, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨M', _, _, hpM', hM'⟩ := exists_isModelSet_forkIndep L p.2 (range d ∪ q.2 ∪ M)
  obtain ⟨N', _, _, hqN', hN'⟩ := exists_isModelSet_forkIndep L q.2 (range d ∪ p.2 ∪ M' ∪ N)
  have hd : L.ParallelStep κ (d, M') (d, N') := ⟨‹_›, ‹_›, ‹_›, ‹_›, d, .refl _ d, .refl _ d,
    by indep only [h₃, hM', hN', hpM', hqN'], by indep only [h₄, hM', hN', hpM', hqN']⟩
  exact ((Relation.TransGen.single (h₁.parallelStep hpM hpM' hM (by indep only [hM'])
    (by indep only [hM']))).tail hd).tail (h₂.symm.parallelStep hqN' hqN (by indep only [hN']) hN
      (by indep only [hN']))

namespace Parallel

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ γ] in
theorem smallerThan_left (h : L.Parallel κ p q) : SmallerThan κ p.2 := by
  induction h with
  | single h => exact h.1
  | tail _ _ ih => exact ih

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ γ] in
theorem smallerThan_right (h : L.Parallel κ p q) : SmallerThan κ q.2 := by
  cases h with
  | single h => exact h.2.1
  | tail _ h => exact h.2.1

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ γ] in
theorem symm (h : L.Parallel κ p q) : L.Parallel κ q p := by
  induction h with
  | single h => exact .single ⟨h.2.1, h.1, h.2.2.symm⟩
  | tail _ h ih => exact .head ⟨h.2.1, h.1, h.2.2.symm⟩ ih

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ γ] in
theorem trans (h : L.Parallel κ p q) (h' : L.Parallel κ q r) : L.Parallel κ p r :=
  Relation.TransGen.trans h h'

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ γ] in
/-- An automorphism maps parallel types to parallel types. -/
theorem image (h : L.Parallel κ p q) (σ : 𝕄 ≃[L] 𝕄) :
    L.Parallel κ (σ ∘ p.1, σ '' p.2) (σ ∘ q.1, σ '' q.2) := by
  refine Relation.TransGen.lift (fun p : (γ → 𝕄) × Set 𝕄 => (σ ∘ p.1, σ '' p.2)) ?_ _ _ h
  rintro p q ⟨hp, hq, d, h₁, h₂, h₃, h₄⟩
  refine ⟨inferInstance, inferInstance, σ ∘ d, h₁.image_comp σ, h₂.image_comp σ, ?_, ?_⟩
  · simpa only [range_comp] using h₃.image forkSmall_isInvariant σ
  · simpa only [range_comp] using h₄.image forkSmall_isInvariant σ

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ γ] in
/-- Two tuples with the same strong type over a small set `B` have parallel types over `B`. -/
theorem of_sameLascarType (h : L.SameLascarType B a b) : L.Parallel κ (a, B) (b, B) := by
  have h₀ : HasExistenceIn L 𝕄 := inferInstance
  have h₁ : L.ForkIndep B (range b) B := (h₀.forkIndep_empty B _).mono Subset.rfl subset_union_left
  exact .single ⟨‹_›, ‹_›, b, h, .refl B b, h₁, h₁⟩

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ γ] in
/-- If `a` is independent from `C ⊇ B` over `B`, then the strong types of `a` over `B` and over `C`
are parallel. -/
theorem of_forkIndep (hBC : B ⊆ C) (h : L.ForkIndep B (range a) C) :
    L.Parallel κ (a, B) (a, C) := by
  have h₀ : HasExistenceIn L 𝕄 := inferInstance
  exact .single ⟨‹_›, ‹_›, a, .refl B a, .refl C a, h,
    (h₀.forkIndep_empty C _).mono Subset.rfl (hBC.trans subset_union_left)⟩

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ N] [SmallerThan κ γ] in
/-- Let the strong type `p` be parallel to a strong type over a subset of the model `N`. Then every
automorphism over `N` maps `p` to a parallel type. -/
theorem of_fixes [IsModelSet L N] (h : L.Parallel κ p q) (hqN : q.2 ⊆ N) {σ : 𝕄 ≃[L] 𝕄}
    (hσ : σ.Fixes N) : L.Parallel κ (σ ∘ p.1, σ '' p.2) p := by
  have := h.smallerThan_right
  have h₁ := h.image σ
  rw [(hσ.mono hqN).image_eq] at h₁
  exact (h₁.trans (of_sameLascarType (SameLascarType.of_fixes hqN hσ q.1).symm)).trans h.symm

/-- The nonforking extensions of parallel types to models are connected by a chain. -/
theorem transGen [IsModelSet L M] [IsModelSet L N] (h : L.Parallel κ p q) (hpM : p.2 ⊆ M)
    (hqN : q.2 ⊆ N) (hM : L.ForkIndep p.2 (range p.1) M) (hN : L.ForkIndep q.2 (range q.1) N) :
    Relation.TransGen (L.ParallelStep κ) (p.1, M) (q.1, N) := by
  induction h generalizing N with
  | single h =>
    have := h.1
    have := h.2.1
    exact h.2.2.transGen hpM hqN hM hN
  | @tail b c _ h ih =>
    have := h.1
    have := h.2.1
    obtain ⟨Q, _, _, hbQ, hQ⟩ := exists_isModelSet_forkIndep L b.2 (range b.1)
    exact (ih hbQ hQ.symm).trans (h.2.2.transGen hbQ hqN hQ.symm hN)

/-- Let the strong types of `p.1` over `p.2 ⊇ A` and of `q.1` over `q.2 ⊇ A` be parallel. If `q.1`
is independent from `p.2` over `A`, then it is independent from `q.2` over `A`. In terms of the
canonical base `e` of the two types, the reason is that the type of `q.1` over `q.2` does not fork
over `e`, and that `e` has only a small number of conjugates over `p.2`. -/
theorem forkIndep (h : L.Parallel κ p q) (hAp : A ⊆ p.2) (hAq : A ⊆ q.2)
    (hv : L.ForkIndep A (range q.1) p.2) : L.ForkIndep A (range q.1) q.2 := by
  have := h.smallerThan_left
  have := h.smallerThan_right
  obtain ⟨M, _, _, hpM, hM⟩ := exists_isModelSet_forkIndep L p.2 (range p.1 ∪ range q.1)
  obtain ⟨N, _, _, hqN, hN⟩ := exists_isModelSet_forkIndep L q.2 (range q.1)
  refine (ParallelStep.forkIndep_of_transGen (h.transGen hpM hqN (by indep only [hM]) hN.symm)
    (hAp.trans hpM) (hAq.trans hqN) ?_).mono_right hqN
  change L.ForkIndep A (range q.1) M
  indep only [hv, hM, hAp]

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ γ] in
/-- Types over models with a common nonforking extension are parallel. -/
theorem of_parallelStep (h : L.ParallelStep κ p q) : L.Parallel κ p q := by
  obtain ⟨_, hp, _, hq, d, ⟨σ, hσ, hσd⟩, ⟨τ, hτ, hτd⟩, h₃, h₄⟩ := h
  refine .single ⟨hp, hq, d, ?_, ?_, h₃, h₄⟩
  · rw [← hσd]
    exact .of_fixes Subset.rfl hσ _
  · rw [← hτd]
    exact .of_fixes Subset.rfl hτ _

end Parallel

end FirstOrder.Language
