module

public import Formalized.Common.OmegaStable
public import Formalized.Common.Simple.FiniteRank
public import Formalized.P0036.Models
import Formalized.Common.Monster.Size
import Formalized.Common.NSOP1.Transfer
import Formalized.Common.OmegaStable.Orbits
import Formalized.Common.OmegaStable.Supersimple
import Formalized.Common.Simple.OrbitRank
import Formalized.Common.Simple.RankNonforking
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# The theory of the ring of dual numbers is ω-stable of finite rank

Let `T` be the theory of the ring `ℂ[ε]` of dual numbers over the complex numbers
(`P0036.dualNumberTheory`). By `Formalized.P0036.Models` its models are the rings `K[ε]`, where `K`
is an algebraically closed field of characteristic zero.

* `P0036.isOmegaStable_dualNumberTheory`: `T` is ω-stable. Let `k` be a countable algebraically
  closed subfield of `K`. All elements `x + yε` with `x ∉ k` have the same type over `k[ε]`. The
  type of an element with `x ∈ k` and `y ∉ k` depends only on `x`. So there are only countably many
  types.
* `P0036.hasBoundedSURank_dualNumberTheory`: the elements have SU-rank at most `3` over every set.
  For each `u ∈ K` let `X_u` be the set of all elements with residue `u`. The automorphisms over
  `ε` and `uε` preserve it. Over a small set `k[ε]` with `u ∈ k`, all elements of `X_u` outside of
  `k[ε]` are conjugate. So the elements of `X_u` have rank at most `1` over every set that contains
  `ε` and `uε`. The elements `ε` and `uε` belong to `X_0`. By additivity `x + yε` has rank at most
  `3`.
* `P0036.categorical_dualNumberTheory`: `T` is categorical in all uncountable cardinals. This is a
  theorem of K.-P. Podewski and J. Reineke (1974). Here it follows from the form of the models.
-/

@[expose] public section

universe w

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Ring Set TrivSqZeroExt

namespace P0036

/-- The theory of the ring `ℂ[ε]` of dual numbers over the complex numbers. This ring is
`ℂ[x]/(x²)`. -/
noncomputable def dualNumberTheory : Language.ring.Theory :=
  Language.ring.completeTheory (DualNumber ℂ)

/-- Every model of the theory is a ring of dual numbers over an algebraically closed field of
characteristic zero. -/
theorem exists_equiv_of_model (M : Type w) [Language.ring.Structure M] [M ⊨ dualNumberTheory] :
    ∃ (K : Type w) (_ : Field K), IsAlgClosed K ∧ CharZero K ∧
      Nonempty (M ≃[Language.ring] DualNumber K) :=
  exists_equiv_dualNumber fun φ hφ =>
    Theory.realize_sentence_of_mem dualNumberTheory (φ := φ) hφ

/-! ### Countably many orbits -/

section Orbits

variable {K : Type w} [Field K] [IsAlgClosed K] [CharZero K]

/-- Over a countable set there are only countably many orbits of elements. -/
theorem exists_countable_orbits_dualNumber {A : Set (DualNumber K)} (hA : A.Countable) :
    ∃ R : Set (DualNumber K), R.Countable ∧
      ∀ z, ∃ σ : DualNumber K ≃[Language.ring] DualNumber K, σ.Fixes A ∧ σ z ∈ R := by
  let F : Set K := fst '' A ∪ snd '' A
  let k := FieldClosure.fclSubfield K F
  have hF : F ⊆ k := (FieldClosure.fcl K).le_closure F
  have hAk : A ⊆ pts k := fun z hz => ⟨hF (.inl ⟨z, hz, rfl⟩), hF (.inr ⟨z, hz, rfl⟩)⟩
  have hk : Countable k := by
    have : #k < ℵ₁ := FieldClosure.mk_fclSubfield_lt aleph0_lt_aleph_one
      (lt_aleph_one_iff.2 ((hA.image _).union (hA.image _)).le_aleph0)
    exact mk_le_aleph0_iff.1 (lt_aleph_one_iff.1 this)
  have hpts : (pts k).Countable := by
    refine Countable.to_set (Function.Injective.countable
      (f := fun z : pts k => ((⟨z.1.fst, z.2.1⟩, ⟨z.1.snd, z.2.2⟩) : k × k)) fun _ _ h => ?_)
    exact Subtype.ext (TrivSqZeroExt.ext (congrArg (fun p => (p.1 : K)) h)
      (congrArg (fun p => (p.2 : K)) h))
  have hrefl (z : DualNumber K) (hz : z ∈ pts k) (R : Set (DualNumber K)) (hR : pts k ⊆ R) :
      ∃ σ : DualNumber K ≃[Language.ring] DualNumber K, σ.Fixes A ∧ σ z ∈ R :=
    ⟨.refl _ _, fun _ _ => rfl, hR hz⟩
  by_cases h : ∃ s, s ∉ k
  · obtain ⟨s, hs⟩ := h
    refine ⟨pts k ∪ (range (fun u : k => (inl (u : K) + inr s : DualNumber K)) ∪ {inl s}),
      hpts.union ((countable_range _).union (countable_singleton _)), fun z => ?_⟩
    by_cases hz : z.fst ∈ k
    · by_cases hz' : z.snd ∈ k
      · exact hrefl z ⟨hz, hz'⟩ _ subset_union_left
      · obtain ⟨σ, hσ, hσz⟩ := exists_fixes_pts_of_snd_notMem (z' := inl z.fst + inr s) (by simp)
          hz hz' (by simpa)
        exact ⟨σ, fun a ha => hσ a (hAk ha), .inr (.inl ⟨⟨_, hz⟩, hσz.symm⟩)⟩
    · obtain ⟨σ, hσ, hσz⟩ := exists_fixes_pts_of_fst_notMem (z' := inl s) hz (by simpa)
      exact ⟨σ, fun a ha => hσ a (hAk ha), .inr (.inr hσz)⟩
  · push Not at h
    exact ⟨pts k, hpts, fun z => hrefl z ⟨h _, h _⟩ _ Subset.rfl⟩

end Orbits

/-- The theory of the ring of dual numbers is ω-stable. -/
theorem isOmegaStable_dualNumberTheory : dualNumberTheory.IsOmegaStable := by
  refine Theory.isOmegaStable_of_forall fun 𝕄 _ _ _ κ _ _ A hA => ?_
  obtain ⟨K, _, _, _, ⟨E⟩⟩ := exists_equiv_of_model 𝕄
  obtain ⟨R, hR, h⟩ := exists_countable_orbits_dualNumber (hA.image E)
  refine ⟨E.symm '' R, hR.image _, fun x => ?_⟩
  obtain ⟨σ, hσ, hx⟩ := h (E x)
  refine ⟨E.symm.comp (σ.comp E), fun a ha => ?_, ⟨σ (E x), hx, rfl⟩⟩
  change E.symm (σ (E a)) = a
  rw [hσ _ ⟨a, ha, rfl⟩, E.symm_apply_apply]

/-! ### The rank -/

section Rank

variable {K : Type w} [Field K] [IsAlgClosed K] [CharZero K] {κ : Cardinal.{w}}
  [BigMonster Language.ring κ (DualNumber K)] [RegularUncountable κ]
  [IsSimpleIn Language.ring (DualNumber K)] {A : Set (DualNumber K)} [SmallerThan κ A]

omit [CharZero K] in
/-- Let `u ∈ K`, and suppose that the automorphisms over `A` preserve the set of all elements with
residue `u`. Then these elements have SU-rank at most `1` over `A`. -/
theorem not_forkRankGE_two_of_fst_eq {u : K}
    (hA : ∀ σ : DualNumber K ≃[Language.ring] DualNumber K, σ.Fixes A →
      ∀ z : DualNumber K, z.fst = u → (σ z).fst = u) {z : DualNumber K} (hz : z.fst = u) :
    ¬ Language.ring.ForkRankGE κ 2 {z} A := by
  have hκ : ℵ₀ < κ := RegularUncountable.aleph0_lt
  have hK : κ ≤ #K := by
    have : Infinite (DualNumber K) := Infinite.of_injective inl inl_injective
    have h : κ ≤ #(DualNumber K) :=
      (BigMonster.isMonster (L := Language.ring)).isSaturated.le_mk hκ.le
    have h' : #(DualNumber K) = #K * #K := (Cardinal.mul_def K K).symm
    rwa [h', mul_eq_self (aleph0_le_mk K)] at h
  refine not_forkRankGE_two_of_orbits (X := {z | z.fst = u}) hA (fun B hB => ?_) (fun B hB => ?_)
    hz
  · by_contra! h
    refine ((SmallerThan.mk_lt κ B).trans_le hK).not_ge ?_
    refine mk_le_of_injective (f := fun y : K => (⟨inl u + inr y, h _ (by simp)⟩ : B))
      fun y y' hy => ?_
    have := congrArg (fun z : B => (z : DualNumber K).snd) hy
    simpa using this
  · let F : Set K := {u} ∪ (fst '' B ∪ snd '' B)
    let k := FieldClosure.fclSubfield K F
    have hF : F ⊆ k := (FieldClosure.fcl K).le_closure F
    have hk : #k < κ := FieldClosure.mk_fclSubfield_lt hκ (SmallerThan.mk_lt κ F)
    have hpts : #(pts k) < κ := by
      refine lt_of_le_of_lt (mk_le_of_injective
        (f := fun z : pts k => ((⟨z.1.fst, z.2.1⟩, ⟨z.1.snd, z.2.2⟩) : k × k)) fun _ _ h => ?_) ?_
      · exact Subtype.ext (TrivSqZeroExt.ext (congrArg (fun p => (p.1 : K)) h)
          (congrArg (fun p => (p.2 : K)) h))
      · rw [← Cardinal.mul_def]
        exact mul_lt_of_lt hκ.le hk hk
    refine ⟨pts k, .of_mk_lt hpts, fun z hz => ⟨hF (.inr (.inl ⟨z, hz, rfl⟩)),
      hF (.inr (.inr ⟨z, hz, rfl⟩))⟩, fun x (hx : x.fst = u) y (hy : y.fst = u) hxk hyk => ?_⟩
    have hu : u ∈ k := hF (.inl rfl)
    exact exists_fixes_pts_of_snd_notMem (hx.trans hy.symm) (hx ▸ hu)
      (fun h => hxk ⟨hx ▸ hu, h⟩) fun h => hyk ⟨hy ▸ hu, h⟩

omit [CharZero K] in
/-- All elements have SU-rank at most `3` over small sets. -/
theorem not_forkRankGE_four (z : DualNumber K) : ¬ Language.ring.ForkRankGE κ 4 {z} A := by
  intro h
  have hzero (σ : DualNumber K ≃[Language.ring] DualNumber K) (w : DualNumber K) (hw : w.fst = 0) :
      (σ w).fst = 0 := by
    have := (fst_equiv_eq_iff σ (z := w) (z' := 0)).2 hw
    rwa [equiv_zero, fst_zero] at this
  have h₁ : Language.ring.ForkRankGE κ (2 + 1 + 1) (({inr 1} ∪ {inr z.fst}) ∪ {z}) A :=
    h.mono_left subset_union_right
  rcases h₁.union with h₂ | h₂
  · have h₂ : Language.ring.ForkRankGE κ (1 + 1 + 1) ({inr 1} ∪ {inr z.fst}) A := h₂
    rcases h₂.union with h₃ | h₃
    · exact not_forkRankGE_two_of_fst_eq (fun σ _ => hzero σ) (fst_inr _ _) h₃
    · exact not_forkRankGE_two_of_fst_eq (fun σ _ => hzero σ) (fst_inr _ _) h₃
  · refine not_forkRankGE_two_of_fst_eq (u := z.fst) (fun σ hσ w hw => ?_) rfl h₂
    have h₃ : w * inr 1 = inr z.fst := by ext <;> simp [hw]
    have h₄ := congrArg σ h₃
    rw [equiv_mul, hσ _ (.inr (.inl rfl)), hσ _ (.inr (.inr rfl))] at h₄
    simpa using congrArg snd h₄

end Rank

/-- The elements of the models of the theory have SU-rank at most `3`. -/
theorem hasBoundedSURank_dualNumberTheory : dualNumberTheory.HasBoundedSURank := by
  refine ⟨4, fun M _ _ _ a h => ?_⟩
  obtain ⟨𝕄, _, f, κ, _, _, _, _⟩ :=
    exists_elementaryEmbedding_bigMonster.{0, 0, 0, 0} (L := Language.ring) M ∅ (Fin 0)
  have : Nonempty 𝕄 := Nonempty.map f inferInstance
  have : 𝕄 ⊨ dualNumberTheory := (f.theory_model_iff dualNumberTheory).1 inferInstance
  obtain ⟨K, _, _, _, ⟨E⟩⟩ := exists_equiv_of_model 𝕄
  have : DualNumber K ⊨ dualNumberTheory := StrongHomClass.theory_model E
  have : BigMonster Language.ring κ (DualNumber K) :=
    ⟨(BigMonster.isMonster (L := Language.ring)).of_equiv E, BigMonster.card_lt (𝕄 := 𝕄)⟩
  have := isOmegaStable_dualNumberTheory.isSimple.isSimpleIn (𝕄 := DualNumber K)
  let g : M ↪ₑ[Language.ring] DualNumber K := E.toElementaryEmbedding.comp f
  have h₁ := ((suRankGE_comp_iff g).2 h).forkRankGE (κ := κ)
  have h₂ : range (g ∘ a) = {g (a 0)} := by
    ext x
    simp [eq_comm]
  rw [h₂] at h₁
  exact not_forkRankGE_four _ h₁

/-! ### Categoricity -/

/-- The theory of the ring of dual numbers is categorical in all uncountable cardinals. -/
theorem categorical_dualNumberTheory {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) :
    κ.Categorical dualNumberTheory := by
  intro M N hM hN
  obtain ⟨K, _, _, _, ⟨E⟩⟩ := exists_equiv_of_model M
  obtain ⟨K', _, _, _, ⟨E'⟩⟩ := exists_equiv_of_model N
  have key (F : Type w) [Field F] [CharZero F] {X : Type w} (e : X ≃ DualNumber F) (hX : #X = κ) :
      #F = κ := by
    have h : #(DualNumber F) = #F * #F := (Cardinal.mul_def F F).symm
    rw [← hX, mk_congr e, h, mul_eq_self (aleph0_le_mk F)]
  have hK := key K E.toEquiv hM
  have hK' := key K' E'.toEquiv hN
  obtain ⟨θ⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (hK ▸ hκ)
    (Cardinal.eq.1 (hK.trans hK'.symm))
  exact ⟨E'.symm.comp ((mapEquiv θ).comp E)⟩

end P0036
