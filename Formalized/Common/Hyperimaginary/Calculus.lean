module

public import Formalized.Common.Hyperimaginary.Simple

/-!
# Rules for independence of hyperimaginaries

Let `𝕄` be a monster model in `Type (l + 1)`; small sets are those that are in bijection with a type
in `Type l` (see `Formalized.Common.Hyperimaginary`). The sets `A`, `S`, `B` consist of
hyperimaginaries. The facts of this file hold in every theory.

* `FirstOrder.Language.NotDivides.map`, `FirstOrder.Language.Independent.map`: automorphisms of `𝕄`
  preserve independence.
* `FirstOrder.Language.NotDivides.union_right`: if the type of `A` over `S ∪ B` does not divide over
  `S`, then `B` can be enlarged by elements of the definable closure of `S ∪ B`.
* `FirstOrder.Language.Independent.mono_base`: if `A` is independent from `B` over `S`, then this is
  also true over every `S'` between `S` and `S ∪ B`. Here "between" refers to the definable
  closures.
* `FirstOrder.Language.IsMonster.finite_orbit_of_notDivides`: let `e` be an imaginary that belongs
  to the definable closure of `A` and to that of `S ∪ B`. If the type of `A` over `S ∪ B` does not
  divide over `S`, then `e` is algebraic over `S`.
-/

@[expose] public section

universe u v w l

open Cardinal Set

namespace FirstOrder.Language

open Hyperimaginary

/-! ### Automorphisms -/

section Map

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
  {A S S' B : Set (Hyperimaginary.{u, v, w, l} L M)}

theorem Hyperimaginary.map_comp (τ σ : M ≃[L] M) (e : Hyperimaginary.{u, v, w, l} L M) :
    e.map (τ.comp σ) = (e.map σ).map τ := (map_map σ τ e).symm

/-- If `σ` fixes the members of `S`, then a conjugate of `σ` fixes the members of the image of
`S`. -/
theorem FixesAll.conj {σ : M ≃[L] M} (h : FixesAll σ S) (ρ : M ≃[L] M) :
    FixesAll ((ρ.comp σ).comp ρ.symm) (Hyperimaginary.map ρ '' S) := by
  rintro _ ⟨e, he, rfl⟩
  rw [map_comp, map_symm_map, map_comp, h e he]

/-- If `σ` fixes the members of the image of `S`, then a conjugate of `σ` fixes the members of
`S`. -/
theorem FixesAll.conj_symm {σ ρ : M ≃[L] M} (h : FixesAll σ (Hyperimaginary.map ρ '' S)) :
    FixesAll ((ρ.symm.comp σ).comp ρ) S := fun e he => by
  rw [map_comp, map_comp, h _ (mem_image_of_mem _ he), map_symm_map]

/-- An automorphism preserves that the type of `A` over `S ∪ B` does not divide over `S`. -/
theorem NotDivides.map (h : NotDivides A S B) (ρ : M ≃[L] M) :
    NotDivides (Hyperimaginary.map ρ '' A) (Hyperimaginary.map ρ '' S)
      (Hyperimaginary.map ρ '' B) := by
  intro b hb₀ hb
  obtain ⟨τ, hτ⟩ := h (fun n x => (b n ⟨_, mem_image_of_mem _ x.2⟩).map ρ.symm)
    (fun x => by rw [hb₀, map_symm_map]) fun n i j => by
      obtain ⟨σ, hσ, hσb⟩ := hb n i j
      refine ⟨(ρ.symm.comp σ).comp ρ, hσ.conj_symm, fun m x => ?_⟩
      rw [map_comp, map_comp, map_map_symm, hσb]
  refine ⟨fun n => (ρ.comp (τ n)).comp ρ.symm, fun n => ⟨(hτ n).1.conj ρ, ?_, ?_⟩⟩
  · rintro ⟨_, x, hx, rfl⟩
    rw [map_comp, map_symm_map, map_comp, (hτ n).2.1 ⟨x, hx⟩, map_map_symm]
  · rintro _ ⟨e, he, rfl⟩
    rw [map_comp, map_symm_map, map_comp, map_comp _ _ (e.map ρ), map_symm_map, map_comp,
      (hτ n).2.2 e he]

/-- Automorphisms preserve independence. -/
theorem Independent.map (h : Independent A S B) (ρ : M ≃[L] M) :
    Independent (Hyperimaginary.map ρ '' A) (Hyperimaginary.map ρ '' S)
      (Hyperimaginary.map ρ '' B) := by
  intro B' hB' hB
  obtain ⟨σ, hσ, hdiv⟩ := h (Hyperimaginary.map ρ.symm '' B') (small_image _ _) fun x hx =>
    ⟨x.map ρ, hB (mem_image_of_mem _ hx), map_symm_map _ _⟩
  refine ⟨(ρ.comp σ).comp ρ.symm, ?_, ?_⟩
  · rw [← image_union]
    exact hσ.conj ρ
  · have := hdiv.map ρ
    rw [image_image, image_image] at this
    simp only [map_map_symm, image_id'] at this
    rw [image_image]
    convert this using 2
    rw [map_comp, map_symm_map, map_comp]

/-- If the type of `A` over `S ∪ B` does not divide over `S`, then it does not divide over any
subset `S'` of `B` that has `S` in its definable closure. -/
theorem NotDivides.mono_base (h : NotDivides A S B)
    (hS : ∀ σ : M ≃[L] M, FixesAll σ S' → FixesAll σ S) (hB : S' ⊆ B) : NotDivides A S' B := by
  intro b hb₀ hb
  obtain ⟨τ, hτ⟩ := h b hb₀ fun n i j => by
    obtain ⟨σ, hσ, hσb⟩ := hb n i j
    exact ⟨σ, hS σ hσ, hσb⟩
  refine ⟨τ, fun n => ⟨fun e he => ?_, (hτ n).2⟩⟩
  -- the members of `S'` do not change in the sequence
  obtain ⟨σ, hσ, hσb⟩ := hb 1
    (OrderEmbedding.ofStrictMono (fun _ => 0) (Subsingleton.strictMono _))
    (OrderEmbedding.ofStrictMono (fun _ => n) (Subsingleton.strictMono _))
  have := hσb 0 ⟨e, hB he⟩
  rw [(hτ n).2.1 ⟨e, hB he⟩]
  refine Eq.trans this.symm ?_
  change (b 0 _).map σ = e
  rw [hb₀]
  exact hσ e he

/-- If the type of `A` over `S ∪ B` does not divide over `S`, then this remains true if `B` is
enlarged by elements of the definable closure of `S ∪ B`. -/
theorem NotDivides.union_right {B' : Set (Hyperimaginary.{u, v, w, l} L M)} (h : NotDivides A S B)
    (hB : ∀ σ : M ≃[L] M, FixesAll σ (S ∪ B) → FixesAll σ B') : NotDivides A S (B ∪ B') := by
  intro b hb₀ hb
  obtain ⟨τ, hτ⟩ := h (fun n x => b n ⟨x, .inl x.2⟩) (fun x => hb₀ _) fun n i j => by
    obtain ⟨σ, hσ, hσb⟩ := hb n i j
    exact ⟨σ, hσ, fun m x => hσb m _⟩
  refine ⟨τ, fun n => ⟨(hτ n).1, ?_, (hτ n).2.2⟩⟩
  rintro ⟨x, hx | hx⟩
  · exact (hτ n).2.1 ⟨x, hx⟩
  · -- an automorphism over `S` maps `B ∪ B'` to the `n`-th member of the sequence
    obtain ⟨σ, hσ, hσb⟩ := hb 1
      (OrderEmbedding.ofStrictMono (fun _ => 0) (Subsingleton.strictMono _))
      (OrderEmbedding.ofStrictMono (fun _ => n) (Subsingleton.strictMono _))
    have hσb (y : ↥(B ∪ B')) : y.1.map σ = b n y := by
      have := hσb 0 y
      change (b 0 y).map σ = b n y at this
      rwa [hb₀] at this
    have := hB (σ.symm.comp (τ n)) (fixesAll_union.2 ⟨hσ.symm.comp (hτ n).1, fun y hy => by
      rw [map_comp, (hτ n).2.1 ⟨y, hy⟩, ← hσb, map_symm_map]⟩) x hx
    rw [map_comp, map_symm_eq_iff] at this
    rw [this]
    exact hσb ⟨x, .inr hx⟩

end Map

section Monster

variable {L : Language.{u, v}} {𝕄 : Type (l + 1)} [L.Structure 𝕄]
  {A S S' B : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)}
  [BigMonster L Cardinal.univ.{l, l + 1} 𝕄] [Small.{l} S']

/-- Let `S'` be a small set whose definable closure contains `S` and is contained in that of
`S ∪ B`. If `A` is independent from `B` over `S`, then this is also true over `S'`. -/
theorem Independent.mono_base (h : Independent A S B)
    (hS : ∀ σ : 𝕄 ≃[L] 𝕄, FixesAll σ S' → FixesAll σ S)
    (hS' : ∀ σ : 𝕄 ≃[L] 𝕄, FixesAll σ (S ∪ B) → FixesAll σ S') : Independent A S' B := by
  intro B' hB' hBB'
  obtain ⟨σ, hσ, hdiv⟩ := h (B' ∪ S') inferInstance (hBB'.trans subset_union_left)
  have : SmallerThan Cardinal.univ.{l, l + 1} S' := smallerThan_univ_iff.2 inferInstance
  have : SmallerThan Cardinal.univ.{l, l + 1} B' := smallerThan_univ_iff.2 inferInstance
  exact ⟨σ, fixesAll_union.2 ⟨hS' σ hσ, (fixesAll_union.1 hσ).2⟩,
    (hdiv.mono_base hS subset_union_right).mono_right subset_union_left⟩

end Monster

/-! ### Imaginaries in two definable closures -/

/-- Let `e` be an imaginary that is fixed by the automorphisms over `A` and by those over `S ∪ B`.
If the type of `A` over `S ∪ B` does not divide over `S`, then `e` has only finitely many conjugates
over `S`. Otherwise there is an indiscernible sequence of copies of `B` such that the corresponding
copies of `e` are all different. -/
theorem IsMonster.finite_orbit_of_notDivides {L : Language.{u, v}} {𝕄 : Type (l + 1)}
    [L.Structure 𝕄] {A S B : Set (Hyperimaginary.{u, v, l + 1, l} L 𝕄)}
    (h : L.IsMonster Cardinal.univ.{l, l + 1} 𝕄) [Small.{l} S] [Small.{l} B]
    (hnd : NotDivides A S B) {e : Hyperimaginary.{u, v, l + 1, l} L 𝕄} (he : e.IsImaginary)
    (hA : ∀ σ : 𝕄 ≃[L] 𝕄, FixesAll σ A → e.map σ = e)
    (hB : ∀ σ : 𝕄 ≃[L] 𝕄, FixesAll σ (S ∪ B) → e.map σ = e) :
    {e' | ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ S ∧ e.map σ = e'}.Finite := by
  by_contra hinf
  -- infinitely many conjugates `ρ 0 e, ρ 1 e, …`
  have hρ (n : ℕ) := (Set.Infinite.natEmbedding _ hinf n).2
  choose ρ hρS hρ using hρ
  have hinj : Function.Injective fun n => e.map (ρ n) := fun n m hnm =>
    (Set.Infinite.natEmbedding _ hinf).injective
      (Subtype.ext ((hρ n).symm.trans (hnm.trans (hρ m))))
  -- representatives
  let W : Set 𝕄 := ⋃ x : ↥(S ∪ B ∪ {e}), range x.1.rep
  have hW (x) (hx : x ∈ S ∪ B ∪ {e}) (i) : x.rep i ∈ W := mem_iUnion.2 ⟨⟨x, hx⟩, i, rfl⟩
  obtain ⟨s, hs₀, hsS, hind, hZ⟩ :=
    h.exists_indiscernible_equiv (W := W) (fun x hx => hW x (.inl (.inl hx))) ρ hρS
  -- the copies of `e` are different
  have hne : e.map (s 0) ≠ e.map (s 1) := by
    let r (p : Fin 2) (i : e.sort.Index) : Fin 2 × W := (p, ⟨e.rep i, hW e (.inr rfl) i⟩)
    have hdef : (∅ : Set 𝕄).TypeDefinable L
        {x : Fin 2 × W → 𝕄 | e.sort.rel (x ∘ r 0) (x ∘ r 1)}ᶜ :=
      (he.2.preimage_comp (Sum.elim (r 0) (r 1))).compl.typeDefinable
    have := hZ 2 _ hdef (fun f hf hrel => by
      refine (hf (show (0 : Fin 2) < 1 by decide)).ne (hinj ?_)
      change e.map (ρ (f 0)) = e.map (ρ (f 1))
      rw [map_eq_of, map_eq_of, of_eq_of]
      exact hrel) (fun i => i) Fin.val_strictMono
    intro h01
    refine this ?_
    rw [map_eq_of, map_eq_of, of_eq_of] at h01
    exact h01
  -- the sequence of the copies of `B`
  obtain ⟨τ, hτ⟩ := hnd (fun n x => x.1.map (s n))
    (fun x => (map_congr (τ := .refl L 𝕄) fun i => hs₀ _ (hW x.1 (.inl (.inr x.2)) i)).trans
      (map_refl _)) fun n i j => by
      obtain ⟨g, hg, hgs⟩ := hind n i j
      refine ⟨g, hg, fun m x => ?_⟩
      rw [map_map]
      exact map_congr fun k => hgs m _ (hW x.1 (.inl (.inr x.2)) k)
  have hτs (n : ℕ) : e.map (τ n) = e.map (s n) := by
    have := hB ((s n).symm.comp (τ n)) (fixesAll_union.2
      ⟨(hsS n).symm.comp (hτ n).1, fun x hx => by rw [map_comp, (hτ n).2.1 ⟨x, hx⟩, map_symm_map]⟩)
    rwa [map_comp, map_symm_eq_iff] at this
  have hττ (n : ℕ) : e.map (τ n) = e.map (τ 0) := by
    have := hA ((τ 0).symm.comp (τ n)) fun x hx => by rw [map_comp, (hτ n).2.2 x hx, map_symm_map]
    rwa [map_comp, map_symm_eq_iff] at this
  exact hne ((hτs 0).symm.trans ((hττ 1).symm.trans (hτs 1)))

end FirstOrder.Language
