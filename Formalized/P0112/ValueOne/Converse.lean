module

public import Formalized.P0112.ValueOne.Defs
public import Formalized.Common.Hyperimaginary
public import Formalized.P0112.Witness
public import Formalized.Common.Simple.FiniteRank
import Formalized.Common.ImaginaryTransfer
import Formalized.Common.NSOP1.Transfer
import Formalized.P0112.ValueOne.BoundedRank
import Formalized.P0112.ValueOne.Chain
import Formalized.P0112.ValueOne.Elimination

/-!
# Types with `F_Mb(p) = 1` have algebraic forking

Let `T` be a supersimple theory in which all types of finite tuples have finite SU-rank. We show
that a complete type `p` with `F_Mb(p) = 1` has algebraic forking, in two cases:

* `P0112.CompleteType.hasAlgebraicForking_of_fMb_eq_one`: some number bounds the SU-rank of all
  elements of models of `T`;
* `P0112.CompleteType.hasAlgebraicForking_of_fMb_eq_one_of_eliminatesHyperimaginaries`: the theory
  `T` eliminates hyperimaginaries.

Let `a` be a realization of `p` in a model that is not independent from `B` over `A`. Then this is
true for a finite part of `a` and a finite part `b` of `A ∪ B`, and one term is also enough for the
type of this part. In a monster model there is a conjugate `u` of `a` over `A` that is independent
from `b` over `A ∪ {a}` and from `a` over `A ∪ {b}`, but not from `a` over `A`. In both cases it
follows that there is an imaginary element that is algebraic over `A ∪ {a}` and over `A ∪ {b}`, but
not over `A`. It has a representative in the given model.
-/

@[expose] public section

universe u v w u₁

open Cardinal Set FirstOrder FirstOrder.Language

namespace P0112.CompleteType

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M] {A : Set M} {α : Type u₁}
  {p : CompleteType L A α}

omit [Nonempty M] in
/-- If one term is enough for `p`, then there is no `2`-witness for the type of a realization of `p`
in a monster model. -/
theorem not_hasWitness_two (h : p.IsBound 1) {𝕄 : Type (max u v w u₁)} [L.Structure 𝕄]
    {κ : Cardinal.{max u v w u₁}} [BigMonster L κ 𝕄] [RegularUncountable κ] (e : M ↪ₑ[L] 𝕄)
    {a : α → 𝕄} (ha : p.Realizes e a) : ¬ L.HasWitness 2 (e '' A) a := by
  rintro ⟨c, hc₁, hc₂, hc₃, hc₄⟩
  refine (forkIndep_range_iff.1 (hc₃ 1 one_lt_two)) ?_
  have := h 𝕄 e c (fun i => ha.of_sameTypeOver (hc₂ i).sameTypeOver) hc₁ fun h' =>
    hc₄ (isMorleySequenceOver_iff.1 h').2
  convert this using 2
  ext x
  simp [eq_comm]

/-- The part of the proof that the two cases have in common. The assumption `H` is about finite
tuples `a`, `b` and `u` in a monster model such that `u` is independent from `b` over `C ∪ {a}` and
from `a` over `C ∪ {b}`, but not from `a` over `C`. -/
theorem hasAlgebraicForking_of_exists_imaginary {T : L.Theory} (hT : T.IsSupersimple)
    (hT' : T.HasFiniteSURank) [M ⊨ T]
    (H : ∀ (𝕄 : Type (max u v w u₁)) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T]
      (κ : Cardinal.{max u v w u₁}) [BigMonster L κ 𝕄] [RegularUncountable κ] (C : Set 𝕄)
      [SmallerThan κ C] (n m : ℕ) [NeZero n] (a u : Fin n → 𝕄) (b : Fin m → 𝕄),
      L.ForkIndep (C ∪ range a) (range u) (range b) →
        L.ForkIndep (C ∪ range b) (range u) (range a) → ¬ L.ForkIndep C (range u) (range a) →
          ∃ e : Imaginary L 𝕄, e ∉ L.aclEq C ∧ e ∈ L.aclEq (C ∪ range a) ∧
            e ∈ L.aclEq (C ∪ range b))
    (h : p.fMb = 1) : p.HasAlgebraicForking := by
  intro N _ e a B ha hfork heq
  have : Nonempty N := Nonempty.map e inferInstance
  have : N ⊨ T := (e.theory_model_iff T).1 inferInstance
  obtain ⟨𝕄, _, f, κ, _, _, _, _⟩ := exists_elementaryEmbedding_bigMonster.{u, v, w, u₁} (L := L) N
    (e '' A) α
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  have : 𝕄 ⊨ T := (f.theory_model_iff T).1 inferInstance
  have := hT.isSupersimpleIn (𝕄 := 𝕄)
  have himage : (f.comp e) '' A = f '' (e '' A) := image_comp f e A
  have h₁ : p.IsBound 1 := (fMb_eq_iff (n := 1).1 h).1.2
  have h₂ := himage ▸ not_hasWitness_two h₁ (f.comp e) (ha.comp f)
  -- finite parts of `a` and `B` that depend on each other
  have h₃ : ¬ L.ForkIndep (f '' (e '' A)) (range (f ∘ a)) (f '' B) := by
    rw [range_comp, forkIndep_image_iff, forkIndep_range_iff, not_not]
    exact hfork
  simp only [IndepOf, not_forall, not_not] at h₃
  obtain ⟨n, m, φ, a₁, b₁, ha₁, hb₁, hφ, hφ'⟩ := h₃
  have h₄ : ¬ L.ForkIndep (f '' (e '' A)) (range a₁) (range b₁) := fun h =>
    h φ a₁ b₁ (fun i => ⟨i, rfl⟩) (fun i => .inr ⟨i, rfl⟩) hφ hφ'
  have : NeZero n := ⟨by
    rintro rfl
    exact h₄ (forkIndep_of_subset (by simp) _)⟩
  have h₅ : ¬ L.HasWitness 2 (f '' (e '' A)) a₁ := fun h =>
    h₂ (h.of_dominates (.of_subset (range_subset_iff.2 ha₁)))
  obtain ⟨r, hr⟩ := hT'.exists_not_forkRankGE (C := f '' (e '' A)) a₁
  obtain ⟨u, -, h₆, h₇, h₈⟩ := exists_forkIndep_of_forall_isMorleySequenceOver hr
    (fun I hI hI₀ hI₁ => by
      by_contra hI₂
      refine h₅ ⟨I, hI, fun i => hI₀ ▸ hI.conjOver 0 i, fun i hi => ?_, fun hall =>
        hI₂ (isMorleySequenceOver_iff.2 ⟨hI, hall⟩)⟩
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ForkIndep.symm (forkIndep_of_subset (by simp) _)
      · refine hI₁.mono_right ?_
        rintro _ ⟨j, hj, k, rfl⟩
        obtain rfl : j = 0 := by simpa using hj
        exact ⟨k, rfl⟩) h₄
  obtain ⟨e₁, he₁, he₂, he₃⟩ := H 𝕄 κ _ n m a₁ u b₁ h₆ h₇ h₈
  -- this imaginary element has a representative in `N`
  have he₂' : e₁ ∈ L.aclEq (f '' (e '' A ∪ range a)) := aclEq_mono (by
    rw [image_union, ← range_comp]
    exact union_subset_union_right _ (range_subset_iff.2 ha₁)) he₂
  have he₃' : e₁ ∈ L.aclEq (f '' (e '' A ∪ B)) := aclEq_mono (by
    rw [image_union]
    exact union_subset subset_union_left (range_subset_iff.2 hb₁)) he₃
  obtain ⟨x, hx⟩ := Imaginary.exists_of_eq_of_mem_aclEq f he₂'
  rw [← hx] at he₁ he₂' he₃'
  refine he₁ ((Imaginary.of_mem_aclEq_comap_iff f).1 (heq.subset ⟨?_, ?_⟩))
  · exact (Imaginary.of_mem_aclEq_comap_iff f).2 he₂'
  · exact (Imaginary.of_mem_aclEq_comap_iff f).2 he₃'

/-- **The converse direction.** Let `T` be supersimple, and let some number bound the SU-rank of all
elements of models of `T`. If `F_Mb(p) = 1`, then `p` has algebraic forking. -/
theorem hasAlgebraicForking_of_fMb_eq_one {T : L.Theory} (hT : T.IsSupersimple)
    (hT' : T.HasBoundedSURank) [M ⊨ T] (h : p.fMb = 1) : p.HasAlgebraicForking := by
  refine hasAlgebraicForking_of_exists_imaginary hT (hT'.hasFiniteSURank hT.isSimple)
    (fun 𝕄 _ _ _ κ _ _ C _ n m _ a u b h₁ h₂ h₃ => ?_) h
  have := hT.isSupersimpleIn (𝕄 := 𝕄)
  obtain ⟨r, hr⟩ := hT'.exists_forall_not_forkRankGE (𝕄 := 𝕄) (Fin n ⊕ Fin n)
  exact exists_imaginary_mem_inter h₁ h₂ h₃ definable_univ (mem_univ _) fun x _ => hr x C ‹_›

/-- **The converse direction**, for theories that eliminate hyperimaginaries. Let `T` be
supersimple, let all types of finite tuples have finite SU-rank, and let `T` eliminate
hyperimaginaries. If `F_Mb(p) = 1`, then `p` has algebraic forking. -/
theorem hasAlgebraicForking_of_fMb_eq_one_of_eliminatesHyperimaginaries {T : L.Theory}
    (hT : T.IsSupersimple) (hT' : T.HasFiniteSURank) (hE : T.EliminatesHyperimaginaries) [M ⊨ T]
    (h : p.fMb = 1) : p.HasAlgebraicForking :=
  hasAlgebraicForking_of_exists_imaginary hT hT'
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ =>
      exists_imaginary_of_theory_eliminatesHyperimaginaries hT hE h₁ h₂ h₃) h

end P0112.CompleteType
