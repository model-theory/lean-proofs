module

public import Formalized.Common.SortOver
import Formalized.Common.SortOverMap
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite-to-finite correspondences between a strongly minimal structure and its sorts

Let `M` be a strongly minimal structure, and let `Y` be a strongly minimal sort of `M`. We show that
there is a definable set `Z ⊆ Y × M` such that the fibres of the two projections and the complements
of their images are finite and have a bounded number of elements
(`SortOver.IsStronglyMinimal.exists_correspondence`). In the language of geometric stability theory:
`Y` and `M` are not orthogonal, and no further parameters are needed than those of `Z`.

## The proof

More generally, let `X` be a definable set of `n`-tuples, and let `f` be a definable map to `Y` such
that the image of `X` is infinite. We find a definable set `Z ⊆ Y × M` such that the two projections
have finite fibres and the image in `Y` is infinite, by induction on `n`. If for some `a ∈ M` the
set of all values `f (a, x)` is infinite, then we can fix `a` and use the induction hypothesis.
Otherwise let `Z` be the set of all pairs `(y, a)` such that `y` is a value `f (a, x)`. For every
`a` there are only finitely many such `y`. Suppose that for infinitely many `y` there are infinitely
many such `a`. Then for almost all `y` the pair `(y, a)` is in `Z` for almost all `a`. The two
quantifiers can be exchanged, and we get a contradiction. So we only have to remove finitely many
`y` from `Z`.
-/

@[expose] public section

open Set Filter

namespace FirstOrder.Language.SortOver

variable {L : Language} {M : Type*} [L.Structure M] {A : Set M} {Y : Type*} {π : SortOver L A Y}

/-- Let `Y` be a strongly minimal sort of a strongly minimal structure `M`, and let `f` be a
definable map from a definable set of tuples to `Y` with an infinite image. Then there is a
definable set `Z ⊆ Y × M` such that the two projections have finite fibres and the projection to `Y`
has an infinite image. -/
theorem IsStronglyMinimal.exists_correspondence_of_infinite_image (hM : L.IsStronglyMinimal M)
    (hπ : π.IsStronglyMinimal) : letI := π.plotSpace
    ∀ (n : ℕ) (X : Set (Fin n → M)) (f : (Fin n → M) → Y),
      L.IsDefinableSetOver (univ : Set M) X → L.DefinableOver (univ : Set M) f →
        (f '' X).Infinite → ∃ Z : Set (Y × M), L.IsDefinableSetOver (univ : Set M) Z ∧
          (∀ y, {m | (y, m) ∈ Z}.Finite) ∧ (∀ m, {y | (y, m) ∈ Z}.Finite) ∧
            {y | ∃ m, (y, m) ∈ Z}.Infinite := by
  let _ := π.plotSpace
  have _ : Infinite Y := hπ.1
  intro n
  induction n with
  | zero => exact fun X f _ _ h => (h (toFinite _)).elim
  | succ n ih =>
    intro X f hX hf hinf
    by_cases h : ∃ a : M, ((fun x : Fin n → M => f (Fin.cons a x)) ''
        {x | (Fin.cons a x : Fin (n + 1) → M) ∈ X}).Infinite
    · obtain ⟨a, ha⟩ := h
      have hcons : L.DefinableOver (univ : Set M) fun x : Fin n → M =>
          (Fin.cons a x : Fin (n + 1) → M) :=
        .finCons (.const ((L.dcl M).le_closure _ (mem_univ a))) .id
      exact ih {x | Fin.cons a x ∈ X} (fun x => f (Fin.cons a x)) (hX.comp hcons) (hf.comp hcons) ha
    · push Not at h
      -- the pairs of a value and the first coordinate
      let Z : Set (Y × M) :=
        {p | ∃ x : Fin n → M, (Fin.cons p.2 x : Fin (n + 1) → M) ∈ X ∧ f (Fin.cons p.2 x) = p.1}
      have hZ : L.DefinableOver (univ : Set M) fun p : Y × M => p ∈ Z := by
        have hcons : L.DefinableOver (univ : Set M) fun q : (Y × M) × (Fin n → M) =>
          (Fin.cons q.1.2 q.2 : Fin (n + 1) → M) := by fun_prop
        exact .exists_tuple (.and (hX.comp hcons)
          (π.definableOver_eq (hf.comp hcons) (DefinableOver.fst.comp .fst)))
      have hZfin : ∀ a, {y | (y, a) ∈ Z}.Finite := fun a => by
        refine (h a).subset ?_
        rintro y ⟨x, hx, hy⟩
        exact ⟨x, hx, hy⟩
      have hZinf : {y | ∃ a, (y, a) ∈ Z}.Infinite := by
        refine hinf.mono ?_
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨x 0, Fin.tail x, ?_, ?_⟩
        · rwa [Fin.cons_self_tail]
        · rw [Fin.cons_self_tail]
      -- for almost all `y` the fibre of `Z` over `y` is finite
      have hdef : L.DefinableOver (univ : Set M) fun y : Y => ∀ᶠ a in cofinite, (y, a) ∉ Z :=
        hM.definableOver_eventually (P := fun y a => (y, a) ∉ Z) hZ.not
      have hfin : ∀ᶠ y in cofinite, ∀ᶠ a in cofinite, (y, a) ∉ Z := by
        refine (hπ.eventually_or hdef).resolve_right fun h₁ => ?_
        have h₂ : ∀ᶠ y in cofinite, ∀ᶠ a in cofinite, (y, a) ∈ Z := by
          filter_upwards [h₁] with y hy
          have h₃ : L.DefinableOver (univ : Set M) fun a : M => (y, a) ∈ Z :=
            hZ.comp ((π.definableOver_const y).prodMk .id)
          simpa using (hM.eventually_or h₃).resolve_right hy
        have h₃ : ∀ᶠ a in cofinite, ∀ᶠ y in cofinite, (y, a) ∈ Z := by
          refine hπ.eventually_eventually (ρ := SortOver.self L A) (P := fun y a => (y, a) ∈ Z)
            ?_ h₂
          rw [SortOver.plotSpace_self]
          exact hZ
        have _ : Infinite M := hM.1
        obtain ⟨a, ha⟩ := h₃.exists
        exact infinite_univ (by simpa using (hZfin a).union ha)
      refine ⟨{p | p ∈ Z ∧ ∀ᶠ a in cofinite, (p.1, a) ∉ Z}, hZ.and (hdef.comp .fst), fun y => ?_,
        fun a => (hZfin a).subset fun y hy => hy.1, ?_⟩
      · by_cases hy : ∀ᶠ a in cofinite, (y, a) ∉ Z
        · refine Set.Finite.subset hy fun a ha => ?_
          simpa using ha.1
        · exact finite_empty.subset fun a ha => (hy ha.2).elim
      · refine (hZinf.sdiff hfin).mono ?_
        rintro y ⟨⟨a, ha⟩, hy⟩
        exact ⟨a, ha, by simpa using hy⟩

/-- Let `Y` be a strongly minimal sort of a strongly minimal structure `M`. Then there is a
definable set `Z ⊆ Y × M` such that the fibres of the two projections and the complements of their
images have a bounded number of elements. -/
theorem IsStronglyMinimal.exists_correspondence (hM : L.IsStronglyMinimal M)
    (hπ : π.IsStronglyMinimal) : letI := π.plotSpace
    ∃ (Z : Set (Y × M)) (l : ℕ), L.IsDefinableSetOver (univ : Set M) Z ∧
      (∀ y, {m | (y, m) ∈ Z}.encard ≤ l) ∧ (∀ m, {y | (y, m) ∈ Z}.encard ≤ l) ∧
        {y | ∃ m, (y, m) ∈ Z}ᶜ.encard ≤ l ∧ {m | ∃ y, (y, m) ∈ Z}ᶜ.encard ≤ l := by
  let _ := π.plotSpace
  have _ : Infinite Y := hπ.1
  have _ : Infinite M := hM.1
  have hproj := π.definableOver_proj (subset_univ A)
  obtain ⟨Z, hZ, h₁, h₂, hinf⟩ := IsStronglyMinimal.exists_correspondence_of_infinite_image hM hπ
    π.n univ π.proj (.const_prop _) hproj
      (by rw [image_univ, π.surjective.range_eq]; exact infinite_univ)
  have hZ' : L.DefinableOver (univ : Set M) fun p : Y × M => p ∈ Z := hZ
  -- in a definable family the finite sets have bounded size
  obtain ⟨k₁, hk₁⟩ := hM.exists_encard_le_or (S := fun c : Fin π.n → M => {m | (π.proj c, m) ∈ Z})
    (.ofPred (hZ'.comp ((hproj.comp .fst).prodMk .snd)))
  obtain ⟨k₂, hk₂⟩ := hπ.2 1 (fun c => {y | (y, c 0) ∈ Z})
    (.ofPred (hZ'.comp (.prodMk .snd ((DefinableOver.apply 0).comp .fst))))
  have h₃ : {y | ∃ m, (y, m) ∈ Z}ᶜ.Finite :=
    (hπ.eventually_or (DefinableOver.exists_elem hZ')).resolve_right fun h =>
      hinf (by simpa using h)
  have h₄ : {m | ∃ y, (y, m) ∈ Z}ᶜ.Finite := by
    refine (hM.eventually_or (π.definableOver_exists (subset_univ A) (P := fun m y => (y, m) ∈ Z)
      (hZ'.comp (.prodMk .snd .fst)))).resolve_right fun h => hinf ?_
    have h' : {m | ∃ y, (y, m) ∈ Z}.Finite := by simpa using h
    refine (h'.biUnion fun m _ => h₂ m).subset ?_
    rintro y ⟨m, hm⟩
    exact mem_biUnion (x := m) ⟨y, hm⟩ hm
  refine ⟨Z, k₁ + k₂ + {y | ∃ m, (y, m) ∈ Z}ᶜ.ncard + {m | ∃ y, (y, m) ∈ Z}ᶜ.ncard, hZ,
    fun y => ?_, fun m => ?_, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := π.surjective y
    refine ((hk₁ c).resolve_right fun h => ?_).trans (by exact_mod_cast (by omega))
    exact infinite_univ (by simpa using (h₁ (π.proj c)).union (finite_of_encard_le_coe h))
  · refine ((hk₂ fun _ => m).resolve_right fun h => ?_).trans (by exact_mod_cast (by omega))
    exact infinite_univ (by simpa using (h₂ m).union (finite_of_encard_le_coe h))
  · rw [← h₃.cast_ncard_eq]
    exact_mod_cast (by omega)
  · rw [← h₄.cast_ncard_eq]
    exact_mod_cast (by omega)

end FirstOrder.Language.SortOver
