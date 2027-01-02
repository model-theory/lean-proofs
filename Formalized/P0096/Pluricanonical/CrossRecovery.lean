module

public import Formalized.P0096.Pluricanonical.FrameRecovery
public import Formalized.Vendor.ABC.Lib.Projective.Invariants.Bracket
public import Formalized.Vendor.ABC.Lib.Field.Adjoin

@[expose] public section

/-!
# Rational recovery with cross-ratios and a projection of finite degree

This argument needs only the projective Cramer rule and the field degree
of the projection. It does not appeal to the rigidity theorem.
-/

namespace P0096.FrameDegree

open Set IntermediateField Matrix

variable {K R L : Type} [Field K] [Field R] [Field L] [Algebra K R] [Algebra K L]
  [CharZero L] {m n r : ℕ} {ε : Fin m → R →ₐ[K] L} {ξ : Fin r → R} {z : Fin n → R}

/-- A field containing the cross-ratios and every copy of z recovers
the tuple up to a choice which is fixed by one marked point. -/
theorem cross_recovery (hs : ⨆ i, (ε i).fieldRange = ⊤) (hd : SmallDegree.Independent ε)
    (hg : adjoin K (range ξ) = ⊤) (h1 : 1 ∈ range ξ)
    (hpos : InGeneralPosition (ε · ∘ ξ)) (hz : IsTranscendenceBasis K z)
    (hr : 2*r ≤ m) (many : Module.finrank (adjoin K (range z)) R ^ (2*r) ≤ m)
    (W : Set L) (hc : range (crossRatio (ε · ∘ ξ)) ⊆ W)
    (hW : ∀ i j, ε i (z j) ∈ W) :
    ∀ i l, ((ε i).fieldRange : Set L) ⊆ adjoin K (W ∪ (ε l).fieldRange) := by
  let g := Fin.castLEEmb hr
  let P : Fin m → Fin r → L := fun i ↦ ε i ∘ ξ
  let S := range (crossRatio P) ∪ range (fun u : Fin m × Fin n ↦ ε u.1 (z u.2))
  refine recover_of_marks ε hs hd ξ hg z hz g many S W ?_ ?_ ?_ ?_
  · exact union_subset hc (range_subset_iff.mpr fun u ↦ hW u.1 u.2)
  · exact fun i j ↦ Or.inr ⟨(i, j), rfl⟩
  · intro π e he
    rintro _ (⟨u, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact Or.inl ⟨u.map π.toEmbedding, (map_crossRatio (p := P) (p' := P)
        e.toAlgHom π.toEmbedding (fun l a ↦ he l (ξ a)) u).symm⟩
    · exact Or.inr ⟨(π i, j), (he i (z j)).symm⟩
  · intro E hE H
    refine top_of_adjoin E (range (crossRatio P)) (fun _ hx ↦ hE (Or.inl hx)) ?_
    refine eq_top_mono (adjoin_le_iff.mpr (iUnion_subset fun i ↦
      (adjoin_le_iff (F := E)).mp ?_)) (adjoin_over E ε hs)
    rw [← adjoin_range_comp_of_adjoin_eq_top _ hg]
    obtain ⟨a, ha⟩ := h1
    exact hpos.adjoin_le_invariantField g (by simp)
      (fun j c ↦ ⟨⟨_, H j (ξ c)⟩, rfl⟩) ⟨a, by simp [ha]⟩

end P0096.FrameDegree
