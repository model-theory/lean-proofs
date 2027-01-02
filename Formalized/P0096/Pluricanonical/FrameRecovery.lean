module

public import Formalized.P0096.Pluricanonical.FrameDegree

@[expose] public section

/-! # From symmetric markings and a projective frame to rational recovery -/

namespace P0096.FrameDegree
open IntermediateField Set SmallDegree
variable {K R L : Type} [Field K] [Field R] [Field L] [Algebra K R] [Algebra K L]
  {m b n r : ℕ}

theorem top_of_adjoin (E : IntermediateField K L) (S : Set L)
    (hle : S ⊆ E) (htop : adjoin E S = ⊤) : E = ⊤ := by
  have hb : adjoin E S ≤ ⊥ := adjoin_le_iff.mpr fun x hx ↦
    IntermediateField.mem_bot.mpr ⟨⟨x, hle hx⟩, rfl⟩
  rw [htop] at hb
  refine top_le_iff.mp fun x _ ↦ ?_
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp
    (hb (show x ∈ (⊤ : IntermediateField E L) from trivial))
  exact y.2

theorem adjoin_over (E : IntermediateField K L) (ε : Fin m → R →ₐ[K] L)
    (hs : ⨆ i, (ε i).fieldRange = ⊤) : adjoin E (⋃ i, range (ε i)) = ⊤ := by
  let U := adjoin E (⋃ i, range (ε i))
  have ht : (⊤ : IntermediateField K L) ≤ U.restrictScalars K := by
    rw [← hs]
    refine iSup_le fun i ↦ ?_
    rintro _ ⟨x, rfl⟩
    exact subset_adjoin _ _ (mem_iUnion.mpr ⟨i, x, rfl⟩)
  exact top_le_iff.mp fun _ hx ↦ ht hx

theorem symmetric_of_permutation (ε : Fin m → R →ₐ[K] L)
    (hs : ⨆ i, (ε i).fieldRange = ⊤) (hd : Independent ε)
    (S : Set L) (he : ∀ (π : Equiv.Perm (Fin m)) (e : L ≃ₐ[K] L),
      (∀ i x, e (ε i x) = ε (π i) x) → ∀ x ∈ S, e x ∈ S) :
    Symmetric ε (adjoin K S) := by
  intro i j
  obtain ⟨e, he'⟩ := permute ε hs hd (Equiv.swap i j)
  have hmap : (adjoin K S).map e.toAlgHom ≤ adjoin K S := by
    rw [adjoin_map]
    apply adjoin.mono
    rintro _ ⟨x, hx, rfl⟩
    exact he _ e he' x hx
  exact ⟨e, fun x hx ↦ hmap ⟨x, hx, rfl⟩, he'⟩

/-- Fixing any one marked point suffices once the number of points
is at least the degree bound for a chosen frame. -/
theorem recover_of_marks [CharZero L] (ε : Fin m → R →ₐ[K] L)
    (hs : ⨆ i, (ε i).fieldRange = ⊤) (hd : Independent ε)
    (ξ : Fin r → R) (hg : adjoin K (range ξ) = ⊤)
    (z : Fin n → R) (hz : IsTranscendenceBasis K z)
    (g : Fin b → Fin m) (many : Module.finrank (adjoin K (range z)) R ^ b ≤ m)
    (S W : Set L) (hSW : S ⊆ W) (hknown : ∀ i j, ε i (z j) ∈ S)
    (he : ∀ (π : Equiv.Perm (Fin m)) (e : L ≃ₐ[K] L),
      (∀ i x, e (ε i x) = ε (π i) x) → ∀ x ∈ S, e x ∈ S)
    (frame : ∀ E : IntermediateField K L, S ⊆ E →
      (∀ j x, ε (g j) x ∈ E) → E = ⊤) :
    ∀ i l, ((ε i).fieldRange : Set L) ⊆ adjoin K (W ∪ (ε l).fieldRange) := by
  let A := adjoin K S
  have : FiniteDimensional (adjoin K (range z)) R := finite_of_basis ξ hg z hz
  have hB (i) : adjoin K (range z) ≤ A.comap (ε (g i)) := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨j, rfl⟩
    exact subset_adjoin K S (hknown (g i) j)
  obtain ⟨hfin, hdeg⟩ := degree_of_frame A (adjoin K (range z)) ε g hB
    (fun E hE ↦ frame E (fun _ hx ↦ hE (subset_adjoin K S hx)))
  intro i l
  rw [recovery ε hs A (hdeg.trans many) (symmetric_of_permutation ε hs hd S he) _
    (adjoin.mono K _ _ (hSW.trans subset_union_left)) l
    (fun _ hx ↦ subset_adjoin _ _ (Or.inr hx))]
  exact fun _ _ ↦ trivial

end P0096.FrameDegree
