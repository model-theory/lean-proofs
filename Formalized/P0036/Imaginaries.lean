module

public import Formalized.P0036.Defs
public import Formalized.P0036.Example
import Formalized.Common.Hyperimaginary.Small
import Formalized.Common.Monster.Imaginary

/-!
# Imaginaries as hyperimaginaries

In `Formalized.P0036.Defs` independence and the U-rank are defined for imaginaries. The library has
the corresponding notions for hyperimaginaries (`Formalized.Common.Hyperimaginary`). Every imaginary
is a hyperimaginary (`P0036.toHyper`), and we show that the definitions agree.

* `P0036.independent_toHyper_iff`: independence in the sense of the library and in the sense of
  `Formalized.P0036.Defs` are the same for sets of imaginaries, over small sets.
* `P0036.exists_imaginarySet`: a small set of hyperimaginaries that are imaginaries is
  interdefinable with a small set of imaginaries in the sense of `Formalized.P0036.Defs`.
* `P0036.small_of_subset_dcl`: if `A` is a small set of imaginaries, then `dcl(A)` is small.
* `P0036.fixedByShifts_of_not_uRankGE_two`: the main step of the proof, in terms of the U-rank. Let
  `K` be an algebraically closed field of characteristic zero such that `K[ε]` is a monster model.
  If the type of the imaginary `c` over the small set `S` has U-rank at most `1`, and if the
  automorphisms over `k[ε]` fix `S`, where `k` is a small algebraically closed subfield of `K`, then
  the automorphisms that are given by derivations over `k` fix `c`.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Ring Set TrivSqZeroExt

namespace P0036

/-! ### The inclusion -/

section Inclusion

variable {L : Language.{0, 0}} {M : Type 1} [L.Structure M] {A S B : Set (Imaginary L M)}

/-- An imaginary, regarded as a hyperimaginary. -/
def toHyper (e : Imaginary L M) : Hyperimaginary.{0, 0, 1, 0} L M :=
  ⟨⟨Fin e.sort.arity, e.sort.rel, e.sort.definable.typeDefinable⟩, e.cls⟩

theorem isImaginary_toHyper (e : Imaginary L M) : (toHyper e).IsImaginary :=
  ⟨inferInstanceAs (Finite (Fin _)), e.sort.definable⟩

theorem toHyper_injective :
    Function.Injective (toHyper : Imaginary L M → Hyperimaginary.{0, 0, 1, 0} L M) := by
  rintro ⟨⟨n, r, h⟩, c⟩ ⟨⟨n', r', h'⟩, c'⟩ heq
  simp only [toHyper, Hyperimaginary.mk.injEq, HyperSort.mk.injEq] at heq
  obtain ⟨⟨hn, hr⟩, hc⟩ := heq
  obtain rfl := Fin.equiv_iff_eq.1 ⟨_root_.Equiv.cast hn⟩
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hc
  rfl

theorem toHyper_image (σ : M ≃[L] M) (e : Imaginary L M) :
    toHyper (image σ e) = (toHyper e).map σ :=
  (Hyperimaginary.map_eq_of σ (toHyper e)).symm

theorem toHyper_image_image (σ : M ≃[L] M) (A : Set (Imaginary L M)) :
    toHyper '' (image σ '' A) = Hyperimaginary.map σ '' (toHyper '' A) := by
  rw [image_image, image_image]
  exact image_congr fun e _ => toHyper_image σ e

theorem image_comp (τ σ : M ≃[L] M) (e : Imaginary L M) :
    image (τ.comp σ) e = image τ (image σ e) := toHyper_injective (by
  rw [toHyper_image, toHyper_image, toHyper_image, Hyperimaginary.map_comp])

theorem image_symm_eq_iff {σ : M ≃[L] M} {e e' : Imaginary L M} :
    image σ.symm e = e' ↔ e = image σ e' := by
  rw [← toHyper_injective.eq_iff, ← toHyper_injective.eq_iff, toHyper_image, toHyper_image,
    Hyperimaginary.map_symm_eq_iff]

theorem fixesAll_toHyper_iff {σ : M ≃[L] M} :
    Language.FixesAll σ (toHyper '' A) ↔ FixesAll σ A := by
  constructor
  · intro h e he
    exact toHyper_injective ((toHyper_image σ e).trans (h _ (mem_image_of_mem _ he)))
  · rintro h _ ⟨e, he, rfl⟩
    rw [← toHyper_image, h e he]

/-- For sets of imaginaries, "does not divide" has the same meaning in the two senses. -/
theorem notDivides_toHyper_iff :
    Language.NotDivides (toHyper '' A) (toHyper '' S) (toHyper '' B) ↔ NotDivides A S B := by
  constructor
  · intro h b hb₀ hb
    choose g hg hgb using fun x : ↥(toHyper '' B) => x.2
    obtain ⟨τ, hτ⟩ := h (fun n x => toHyper (b n ⟨g x, hg x⟩)) (fun x => by rw [hb₀, hgb])
      fun n i j => by
        obtain ⟨σ, hσ, hσb⟩ := hb n i j
        refine ⟨σ, fixesAll_toHyper_iff.2 hσ, fun m x => ?_⟩
        rw [← toHyper_image, hσb]
    refine ⟨τ, fun n => ⟨fixesAll_toHyper_iff.1 (hτ n).1, fun x => toHyper_injective ?_,
      fun e he => toHyper_injective ?_⟩⟩
    · rw [toHyper_image]
      refine ((hτ n).2.1 ⟨_, mem_image_of_mem _ x.2⟩).trans ?_
      have : (⟨g ⟨_, mem_image_of_mem _ x.2⟩, hg _⟩ : B) = x :=
        Subtype.ext (toHyper_injective (hgb ⟨_, mem_image_of_mem _ x.2⟩))
      rw [this]
    · rw [toHyper_image, toHyper_image]
      exact (hτ n).2.2 _ (mem_image_of_mem _ he)
  · intro h b hb₀ hb
    -- the members of the sequence are imaginaries, because they are conjugates of imaginaries
    have hconj (n : ℕ) : ∃ σ : M ≃[L] M, ∀ x : ↥(toHyper '' B), x.1.map σ = b n x := by
      obtain ⟨σ, -, hσb⟩ := hb 1
        (OrderEmbedding.ofStrictMono (fun _ => 0) (Subsingleton.strictMono _))
        (OrderEmbedding.ofStrictMono (fun _ => n) (Subsingleton.strictMono _))
      refine ⟨σ, fun x => ?_⟩
      have := hσb 0 x
      change (b 0 x).map σ = b n x at this
      rwa [hb₀] at this
    choose ρ hρ using hconj
    have hb' (n : ℕ) (x : B) : toHyper (image (ρ n) x) = b n ⟨_, mem_image_of_mem _ x.2⟩ := by
      rw [toHyper_image]
      exact hρ n ⟨_, mem_image_of_mem _ x.2⟩
    obtain ⟨τ, hτ⟩ := h (fun n x => image (ρ n) x) (fun x => toHyper_injective (by
      rw [hb', hb₀])) fun n i j => by
        obtain ⟨σ, hσ, hσb⟩ := hb n i j
        refine ⟨σ, fixesAll_toHyper_iff.1 hσ, fun m x => toHyper_injective ?_⟩
        rw [toHyper_image, hb', hb', hσb]
    refine ⟨τ, fun n => ⟨fixesAll_toHyper_iff.2 (hτ n).1, ?_, ?_⟩⟩
    · rintro ⟨_, x, hx, rfl⟩
      rw [← toHyper_image, (hτ n).2.1 ⟨x, hx⟩, hb']
    · rintro _ ⟨e, he, rfl⟩
      rw [← toHyper_image, ← toHyper_image, (hτ n).2.2 e he]

/-- A hyperimaginary that is an imaginary is interdefinable with an element of the type
`FirstOrder.Language.Imaginary`. -/
theorem exists_imaginary {e : Hyperimaginary.{0, 0, 1, 0} L M} (he : e.IsImaginary) :
    ∃ e' : Imaginary L M, ∀ σ : M ≃[L] M, image σ e' = e' ↔ e.map σ = e := by
  obtain ⟨hfin, hdef⟩ := he
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin e.sort.Index
  let R : ImaginarySort L M :=
    { arity := n
      rel := Setoid.comap (fun x : Fin n → M => x ∘ f) e.sort.rel
      definable := hdef.preimage_comp (Sum.map f f) }
  refine ⟨Imaginary.of R (e.rep ∘ f.symm), fun σ => ?_⟩
  have h : image σ (Imaginary.of R (e.rep ∘ f.symm)) = Imaginary.of R (σ ∘ e.rep ∘ f.symm) :=
    toHyper_injective ((toHyper_image _ _).trans rfl)
  rw [h, Imaginary.of_eq_of, Hyperimaginary.map_eq_self_iff]
  change e.sort.rel ((σ ∘ e.rep ∘ f.symm) ∘ f) ((e.rep ∘ f.symm) ∘ f) ↔ _
  have h₁ : (σ ∘ e.rep ∘ f.symm) ∘ f = σ ∘ e.rep := by
    funext i
    simp
  have h₂ : (e.rep ∘ f.symm) ∘ f = e.rep := by
    funext i
    simp
  rw [h₁, h₂]

/-- A small set of hyperimaginaries that are imaginaries is interdefinable with a small set of
elements of the type `FirstOrder.Language.Imaginary`. -/
theorem exists_imaginarySet {D : Set (Hyperimaginary.{0, 0, 1, 0} L M)} [Small.{0} D]
    (hD : ∀ e ∈ D, e.IsImaginary) : ∃ D' : Set (Imaginary L M), Small.{0} D' ∧
      ∀ σ : M ≃[L] M, FixesAll σ D' ↔ Language.FixesAll σ D := by
  choose g hg using fun e : D => exists_imaginary (hD e e.2)
  refine ⟨range g, small_range g, fun σ => ⟨fun h e he => ?_, ?_⟩⟩
  · exact (hg ⟨e, he⟩ σ).1 (h _ ⟨⟨e, he⟩, rfl⟩)
  · rintro h _ ⟨e, rfl⟩
    exact (hg e σ).2 (h e e.2)

end Inclusion

/-! ### Independence and rank in a monster model -/

section Monster

variable {L : Language.{0, 0}} {𝕄 : Type 1} [L.Structure 𝕄]
  [BigMonster L Cardinal.univ.{0, 1} 𝕄] {A B C E S : Set (Imaginary L 𝕄)}

/-- **The two notions of independence agree.** In the definition of independence for
hyperimaginaries the set `B'` consists of hyperimaginaries. It is enough to consider sets of
elements, because every hyperimaginary is fixed by the automorphisms that fix the members of a
representative. -/
theorem independent_toHyper_iff [Small.{0} S] :
    Language.Independent (toHyper '' A) (toHyper '' S) (toHyper '' B) ↔ Independent A S B := by
  constructor
  · intro h B' hB' hB
    obtain ⟨σ, hσ, hdiv⟩ := h (toHyper '' B') inferInstance (image_mono hB)
    rw [← toHyper_image_image, notDivides_toHyper_iff] at hdiv
    rw [← image_union, fixesAll_toHyper_iff] at hσ
    exact ⟨σ, hσ, hdiv⟩
  · intro h B' hB' hB
    -- a set `D` of imaginaries that is interdefinable with the elements of representatives
    let W : Set 𝕄 := ⋃ e : B', range e.1.rep
    obtain ⟨D, hD, hDW⟩ := exists_imaginarySet (D := Hyperimaginary.ofSet.{0, 0, 0} L W) (by
      rintro _ ⟨x, -, rfl⟩
      exact Hyperimaginary.isImaginary_ofElem x)
    have hDB (σ : 𝕄 ≃[L] 𝕄) (hσ : FixesAll σ D) : Language.FixesAll σ B' := fun e he =>
      (Hyperimaginary.map_congr (τ := .refl L 𝕄) fun i => fixesAll_ofSet_iff.1 ((hDW σ).1 hσ) _
        (mem_iUnion.2 ⟨⟨e, he⟩, i, rfl⟩)).trans e.map_refl
    have hBs : Small.{0} B := by
      have := small_subset hB
      exact small_of_injective (f := fun x : B => (⟨_, mem_image_of_mem toHyper x.2⟩ :
        ↥(toHyper '' B))) fun x y hxy => Subtype.ext (toHyper_injective (congrArg Subtype.val hxy))
    obtain ⟨σ, hσ, hdiv⟩ := h (B ∪ D) inferInstance subset_union_left
    refine ⟨σ, by rwa [← image_union, fixesAll_toHyper_iff], ?_⟩
    rw [← notDivides_toHyper_iff, toHyper_image_image] at hdiv
    have hdiv' := hdiv.union_right (B' := B') fun σ hσ => hDB σ
      (fixesAll_toHyper_iff.1 (hσ.mono ((image_mono subset_union_right).trans subset_union_right)))
    have : SmallerThan Cardinal.univ.{0, 1} ↥(toHyper '' S) := smallerThan_univ_iff.2 inferInstance
    have : SmallerThan Cardinal.univ.{0, 1} B' := smallerThan_univ_iff.2 hB'
    have : SmallerThan Cardinal.univ.{0, 1} ↥(toHyper '' (B ∪ D) ∪ B') :=
      smallerThan_univ_iff.2 inferInstance
    exact hdiv'.mono_right subset_union_right

/-- Automorphisms preserve independence. -/
theorem Independent.map [Small.{0} S] (h : Independent E S B) (ρ : 𝕄 ≃[L] 𝕄) :
    Independent (image ρ '' E) (image ρ '' S) (image ρ '' B) := by
  rw [← independent_toHyper_iff] at h ⊢
  simp only [toHyper_image_image]
  exact h.map ρ

/-- Automorphisms preserve the U-rank. -/
theorem URankGE.map {n : ℕ} [Small.{0} S] (h : URankGE n E S) (ρ : 𝕄 ≃[L] 𝕄) :
    URankGE n (image ρ '' E) (image ρ '' S) := by
  have hsymm (X : Set (Imaginary L 𝕄)) : image ρ.symm '' (image ρ '' X) = X := by
    rw [image_image]
    exact (image_congr fun e _ => image_symm_eq_iff.2 rfl).trans (image_id' X)
  induction n generalizing S with
  | zero => trivial
  | succ n ih =>
    obtain ⟨B, hB, hSB, hind, h⟩ := h
    refine ⟨image ρ '' B, small_image _ _, image_mono hSB, fun h' => hind ?_, ih h⟩
    have := Independent.map h' ρ.symm
    rwa [hsymm, hsymm, hsymm] at this

/-- If `A` is a small set, then every subset of its definable closure is small. -/
theorem small_of_subset_dcl [Nonempty 𝕄] [Small.{0} A] (hC : C ⊆ dcl A) : Small.{0} C := by
  have hmon : L.IsMonster Cardinal.univ.{0, 1} 𝕄 := BigMonster.isMonster
  let T (n : ℕ) : Set (HyperSort.{0, 0, 1, 0} L 𝕄) := {S | S.Index = Fin n}
  have hT (n : ℕ) : Small.{0} (T n) := HyperSort.small_setOf_index_eq (Fin n)
  let D : Set (Hyperimaginary.{0, 0, 1, 0} L 𝕄) :=
    ⋃ (n : ℕ) (S : T n), {e ∈ bdd (toHyper '' A) | e.sort = S}
  have hD : Small.{0} D := by
    have (S : HyperSort.{0, 0, 1, 0} L 𝕄) := small_setOf_mem_bdd hmon (toHyper '' A) S
    infer_instance
  refine small_of_injective (β := D) (f := fun e : C => ⟨toHyper e, mem_iUnion₂.2
    ⟨e.1.sort.arity, ⟨(toHyper e.1).sort, rfl⟩, ?_, rfl⟩⟩) fun x y hxy =>
      Subtype.ext (toHyper_injective (congrArg Subtype.val hxy))
  have : {e' | ∃ σ : 𝕄 ≃[L] 𝕄, Language.FixesAll σ (toHyper '' A) ∧ (toHyper e.1).map σ = e'} ⊆
      {toHyper e.1} := by
    rintro _ ⟨σ, hσ, rfl⟩
    rw [← toHyper_image, hC e.2 σ (fixesAll_toHyper_iff.1 hσ)]
    rfl
  exact small_subset this

end Monster

/-! ### Imaginaries of rank at most one -/

/-- **Imaginaries of rank at most one.** Let `c` be an imaginary whose type over the small set `S`
has U-rank at most `1`, and let `k` be a small algebraically closed subfield of `K` such that the
automorphisms over `k[ε]` fix `S`. Then the automorphisms that are given by derivations over `k` fix
`c`. -/
theorem fixedByShifts_of_not_uRankGE_two {K : Type 1} [Field K] [IsAlgClosed K] [CharZero K]
    [BigMonster Language.ring Cardinal.univ.{0, 1} (DualNumber K)] {k : Subfield K} [Small.{0} k]
    {c : Imaginary Language.ring (DualNumber K)} {S : Set (Imaginary Language.ring (DualNumber K))}
    [Small.{0} S] (hS : ∀ σ : DualNumber K ≃[Language.ring] DualNumber K,
      σ.Fixes (pts k) → FixesAll σ S) (h : ¬ URankGE 2 {c} S) :
    FixedByShifts k (toHyper c) := by
  by_contra hk
  obtain ⟨k₁, k₂, t, _, _, hkk, h₁, h₂⟩ := exists_of_not_fixedByShifts (isImaginary_toHyper c) hk
  have := small_pts k₁
  have := small_pts k₂
  -- sets of imaginaries that represent `k₁[ε]` with the residue of `t`, and `k₂[ε]`
  obtain ⟨P, hP, hPk⟩ := exists_imaginarySet
    (D := Hyperimaginary.ofSet.{0, 0, 0} Language.ring (pts k₁) ∪ {res (inl t)}) (by
      rintro _ (⟨x, -, rfl⟩ | rfl)
      · exact Hyperimaginary.isImaginary_ofElem x
      · exact isImaginary_res _)
  obtain ⟨Q, hQ, hQk⟩ := exists_imaginarySet
    (D := Hyperimaginary.ofSet.{0, 0, 0} Language.ring (pts k₂)) (by
      rintro _ ⟨x, -, rfl⟩
      exact Hyperimaginary.isImaginary_ofElem x)
  have hS₁ (σ : DualNumber K ≃[Language.ring] DualNumber K)
      (hσ : Language.FixesAll σ (Hyperimaginary.ofSet.{0, 0, 0} Language.ring (pts k₁))) :
      FixesAll σ S := hS σ fun x hx => fixesAll_ofSet_iff.1 hσ x (pts_mono hkk hx)
  have hsmall {X : Set (Imaginary Language.ring (DualNumber K))} [Small.{0} X] :
      SmallerThan Cardinal.univ.{0, 1} ↥(toHyper '' X) := smallerThan_univ_iff.2 inferInstance
  have h₃ : SmallerThan Cardinal.univ.{0, 1}
      ↥(Hyperimaginary.ofSet.{0, 0, 0} Language.ring (pts k₁)) :=
    smallerThan_univ_iff.2 inferInstance
  have h₄ : SmallerThan Cardinal.univ.{0, 1}
      ↥(Hyperimaginary.ofSet.{0, 0, 0} Language.ring (pts k₁) ∪ {res (inl t)}) :=
    smallerThan_univ_iff.2 inferInstance
  refine h ⟨S ∪ P, inferInstance, subset_union_left, fun hind => h₁ ?_, S ∪ P ∪ Q, inferInstance,
    subset_union_left, fun hind => h₂ ?_, trivial⟩
  · rw [← independent_toHyper_iff, image_singleton] at hind
    have h := hind.mono_base (S' := Hyperimaginary.ofSet Language.ring (pts k₁))
      (fun σ hσ => fixesAll_toHyper_iff.2 (hS₁ σ hσ)) fun σ hσ => ((hPk σ).1
        (fixesAll_toHyper_iff.1 (hσ.mono ((image_mono subset_union_right).trans
          subset_union_right)))).mono subset_union_left
    exact h.mono_right fun σ hσ => (hPk σ).1 (fixesAll_toHyper_iff.1
      (hσ.mono ((image_mono subset_union_right).trans subset_union_right)))
  · rw [← independent_toHyper_iff, image_singleton] at hind
    have h := hind.mono_base
      (S' := Hyperimaginary.ofSet Language.ring (pts k₁) ∪ {res (inl t)})
      (fun σ hσ => fixesAll_toHyper_iff.2 (fun e he => he.elim
        (fun he => hS₁ σ (hσ.mono subset_union_left) e he) fun he => (hPk σ).2 hσ e he))
      fun σ hσ => (hPk σ).1 (fixesAll_toHyper_iff.1
        (hσ.mono ((image_mono subset_union_right).trans subset_union_left)))
    exact h.mono_right fun σ hσ => (hQk σ).1 (fixesAll_toHyper_iff.1
      (hσ.mono ((image_mono subset_union_right).trans subset_union_right)))

end P0036
