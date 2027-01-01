module

public import Formalized.P0111.Dimension

/-!
# P0111: the least base of an element over a strong set

Let `S` be a good structure on a type `Ω`, let `B` be a strong set, and let `z` be an element. A
strong set `D ⊆ B` is a *base* of `z` over `B` if the closure of `D ∪ {z}` is independent from `B`
over `D` (`P0111.Str.IsBase`).

* `P0111.Str.isBase_sInter`: intersections of bases are bases. So there is a least base
  `P0111.Str.minBase S z B`.
* `P0111.Str.minBase_eq_of_isBase`: if `B` is a base of `z` over a larger set `B'`, then `z` has the
  same least base over `B` and over `B'`.
-/

@[expose] public section

namespace P0111

namespace Str

variable {Ω : Type*} {S : Str Ω} {z : Ω} {B B' D : Set Ω}

/-- The strong set `D ⊆ B` is a **base** of `z` over `B`: the closure of `D ∪ {z}` and `B` are
independent over `D`. -/
def IsBase (S : Str Ω) (z : Ω) (B D : Set Ω) : Prop := S.Ind D (S.cl (insert z D)) B

/-- The least base of `z` over `B`. -/
def minBase (S : Str Ω) (z : Ω) (B : Set Ω) : Set Ω := ⋂₀ {D | S.IsBase z B D}

theorem isBase_self (hB : S.StrongIn Set.univ B) : S.IsBase z B B := by
  have h : B ⊆ S.cl (insert z B) := (Set.subset_insert z B).trans (subset_cl _ _)
  refine ⟨strongIn_cl _ _, hB, Set.inter_eq_self_of_subset_right h, ?_, fun x hx l hl _ => .inl ?_,
    fun x _ _ y hy hy' => absurd (h hy) hy'⟩
  · rw [Set.union_eq_self_of_subset_right h]
    exact strongIn_cl _ _
  · exact ⟨hx.elim id fun hx => h hx, hl.elim id fun hl => h hl⟩

namespace IsBase

theorem subset (h : S.IsBase z B D) : D ⊆ B := h.subset_right

theorem strongIn (h : S.IsBase z B D) : S.StrongIn Set.univ D := h.base

theorem cl_union (h : S.IsBase z B D) : S.cl (insert z D) ∪ B = S.cl (insert z B) := by
  refine Set.Subset.antisymm (Set.union_subset (cl_mono (Set.insert_subset_insert h.subset)) ?_)
    (cl_subset h.union (Set.insert_subset (.inl ?_) Set.subset_union_right))
  · exact (Set.subset_insert z B).trans (subset_cl _ _)
  · exact subset_cl _ _ (Set.mem_insert z D)

/-- The closure of `D ∪ {z}` consists of `D` and of the new elements in the closure of `B ∪ {z}`. -/
theorem cl_eq (h : S.IsBase z B D) : S.cl (insert z D) = S.cl (insert z B) \ B ∪ D := by
  rw [← h.cl_union, Set.union_sdiff_right]
  have h₁ := h.inter
  ext x
  constructor
  · intro hx
    by_cases hxB : x ∈ B
    · exact .inr (h₁ ▸ ⟨hx, hxB⟩)
    · exact .inl ⟨hx, hxB⟩
  · rintro (hx | hx)
    exacts [hx.1, h.subset_left hx]

/-- A base over a base is a base. -/
theorem trans (h : S.IsBase z B D) (h' : S.IsBase z B' B) : S.IsBase z B' D := by
  unfold IsBase at h' ⊢
  rw [← cl_union h] at h'
  exact Ind.trans h h'

theorem mono (hS : S.Good Set.univ) (h : S.IsBase z B' D) (hB : S.StrongIn Set.univ B)
    (hDB : D ⊆ B) (hBB : B ⊆ B') : S.IsBase z B D :=
  Ind.mono_right hS h hB hDB hBB

end IsBase

/-- **Intersections of bases are bases.** -/
theorem isBase_sInter (hS : S.Good Set.univ) {𝓓 : Set (Set Ω)} (hne : 𝓓.Nonempty)
    (h : ∀ D ∈ 𝓓, S.IsBase z B D) : S.IsBase z B (⋂₀ 𝓓) := by
  obtain ⟨D₀, hD₀⟩ := hne
  have hB := (h D₀ hD₀).right
  set O := S.cl (insert z B) \ B with hO
  have hDst : S.StrongIn Set.univ (⋂₀ 𝓓) :=
    strongIn_sInter (fun D hD => (h D hD).strongIn) ⟨D₀, hD₀⟩
  have hDB : ⋂₀ 𝓓 ⊆ B := (Set.sInter_subset_of_mem hD₀).trans (h D₀ hD₀).subset
  have hcl : ∀ D ∈ 𝓓, S.cl (insert z D) = O ∪ D := fun D hD => (h D hD).cl_eq
  -- the intersection of the closures
  have hP : O ∪ ⋂₀ 𝓓 = ⋂₀ ((fun D => S.cl (insert z D)) '' 𝓓) := by
    ext x
    rw [Set.sInter_image, Set.mem_iInter₂]
    constructor
    · rintro (hx | hx) D hD
      · exact hcl D hD ▸ .inl hx
      · exact hcl D hD ▸ .inr (hx D hD)
    · intro hx
      by_cases hxB : x ∈ B
      · exact .inr fun D hD => (h D hD).inter ▸ ⟨hx D hD, hxB⟩
      · have := hx D₀ hD₀
        rw [hcl D₀ hD₀] at this
        exact .inl (this.resolve_right fun h' => hxB ((h D₀ hD₀).subset h'))
  have hPst : S.StrongIn Set.univ (O ∪ ⋂₀ 𝓓) := by
    rw [hP]
    refine strongIn_sInter ?_ ⟨_, D₀, hD₀, rfl⟩
    rintro _ ⟨D, -, rfl⟩
    exact strongIn_cl _ _
  have hOB : ∀ x ∈ O, x ∉ B := fun x hx => hx.2
  have hunion : O ∪ ⋂₀ 𝓓 ∪ B = S.cl (insert z B) := by
    rw [Set.union_assoc, Set.union_eq_self_of_subset_left hDB, hO, Set.sdiff_union_self]
    exact Set.union_eq_self_of_subset_right ((Set.subset_insert z B).trans (subset_cl _ _))
  -- there are no incidences between `O` and elements of `B` outside the intersection
  have key : ∀ x ∈ O, ∀ l ∈ B, (S.I x l ∨ S.I l x) → l ∈ ⋂₀ 𝓓 := by
    intro x hx l hl hxl D hD
    have hxD : x ∈ S.cl (insert z D) := hcl D hD ▸ .inl hx
    rcases hxl with hxl | hxl
    · rcases (h D hD).inc x (.inl hxD) l (.inr hl) hxl with h' | h'
      exacts [(h D hD).inter ▸ ⟨h'.2, hl⟩, absurd h'.1 (hOB x hx)]
    · rcases (h D hD).inc l (.inr hl) x (.inl hxD) hxl with h' | h'
      exacts [(h D hD).inter ▸ ⟨h'.1, hl⟩, absurd h'.2 (hOB x hx)]
  have hind : S.Ind (⋂₀ 𝓓) (O ∪ ⋂₀ 𝓓) B := by
    refine ⟨hPst, hB, ?_, hunion ▸ strongIn_cl _ _, fun x hx l hl hxl => ?_,
      fun x hx hxB y hy hyP hxy i hi => ?_⟩
    · refine Set.Subset.antisymm ?_ (Set.subset_inter Set.subset_union_right hDB)
      rintro x ⟨hx | hx, hxB⟩
      exacts [absurd hxB (hOB x hx), hx]
    · by_cases hxB : x ∈ B
      · by_cases hlB : l ∈ B
        · exact .inr ⟨hxB, hlB⟩
        · have hlP := hl.resolve_right hlB
          have hlO := hlP.resolve_right fun h' => hlB (hDB h')
          exact .inl ⟨.inr (key l hlO x hxB (.inr hxl)), hlP⟩
      · have hxP := hx.resolve_right hxB
        have hxO := hxP.resolve_right fun h' => hxB (hDB h')
        exact .inl ⟨hxP, hl.elim id fun hlB => .inr (key x hxO l hlB (.inl hxl))⟩
    · have hxO := hx.resolve_right fun h' => hxB (hDB h')
      have hyD : y ∉ ⋂₀ 𝓓 := fun h' => hyP (.inr h')
      obtain ⟨D, hD, hyD⟩ : ∃ D ∈ 𝓓, y ∉ D := by simpa using hyD
      obtain ⟨l, hl, hli, hxl, hyl⟩ := (h D hD).adj x (hcl D hD ▸ .inl hxO) hxB y hy
        (fun h' => hyD ((h D hD).inter ▸ ⟨h', hy⟩)) hxy i hi
      exact ⟨l, key x hxO l ((h D hD).subset hl) (.inl hxl), hli, hxl, hyl⟩
  refine hind.mono_left hS (strongIn_cl _ _) ((Set.subset_insert z _).trans (subset_cl _ _))
    (cl_subset hPst (Set.insert_subset ?_ Set.subset_union_right))
  rw [hP]
  rintro _ ⟨D, -, rfl⟩
  exact subset_cl _ _ (Set.mem_insert z D)

theorem isBase_minBase (hS : S.Good Set.univ) (hB : S.StrongIn Set.univ B) :
    S.IsBase z B (S.minBase z B) :=
  isBase_sInter hS ⟨B, isBase_self hB⟩ fun _ h => h

theorem minBase_subset (h : S.IsBase z B D) : S.minBase z B ⊆ D := Set.sInter_subset_of_mem h

/-- The least base does not change if `B` is replaced by a set over which `B` is a base. -/
theorem minBase_eq_of_isBase (hS : S.Good Set.univ) (h : S.IsBase z B' B) :
    S.minBase z B' = S.minBase z B := by
  have hB := h.strongIn
  refine (minBase_subset ((isBase_minBase hS hB).trans h)).antisymm (minBase_subset ?_)
  exact (isBase_minBase hS h.right).mono hS hB (minBase_subset h) h.subset

end Str

end P0111
