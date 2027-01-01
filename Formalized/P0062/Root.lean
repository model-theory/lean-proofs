module

public import Formalized.P0062.Extension

/-!
# Generic graphs with orientations, and how to move a root

A graph with orientations on `M` is *generic* if it is the one of a model of `P0062.theory`. This is
the case if and only if every finite part of an extension has a copy in `M`
(`P0062.Orientations.isGeneric_iff`).

Let `w` be a *root*, that is, `up w = w`, and let `up v = w`. Then we can make `v` the root instead
of `w`: put `up v = v` and `up w = v`, and leave everything else as it is. This changes neither the
graph nor the orientations, only the direction in which the function `up` runs through the edge
`{v, w}`. The new graph with orientations `P0062.Orientations.moveRoot` is also generic
(`P0062.Orientations.IsGeneric.moveRoot`).
-/

@[expose] public noncomputable section

open FirstOrder Language Structure Set

namespace P0062.Orientations

variable {M N B α : Type} {F F' : Orientations M}

/-! ### Generic graphs with orientations -/

/-- The graph with orientations `F` is **generic**: the structure that belongs to it is a model of
the theory of the generic graphs with orientations. -/
def IsGeneric (F : Orientations M) : Prop :=
  letI := F.toStructure
  M ⊨ theory

/-- The formula `φ` is true at the tuple `v` in the structure that belongs to `F`. -/
def Realize (F : Orientations M) (φ : lang.Formula α) (v : α → M) : Prop :=
  letI := F.toStructure
  φ.Realize v

/-- A graph with orientations is generic if and only if it is **existentially closed**: every finite
part `S` of an extension has a copy, that is, there is a partial embedding on `S` into the graph
that does not move the old elements of `S`. -/
theorem isGeneric_iff [Nonempty M] : F.IsGeneric ↔ ∀ (N : Type) (E : Orientations N) (f : M → N),
    F.PartialOn E f univ → ∀ S : Set N, S.Finite →
      ∃ g : N → M, E.PartialOn F g S ∧ ∀ m, f m ∈ S → g (f m) = m := by
  let _ := F.toStructure
  have hF : F.Fits := F.fits_toStructure
  refine isModelCompletionOf_theory.model_iff.trans ⟨fun ⟨_, h⟩ N E f hf S hS => ?_, fun h =>
    ⟨F.isOriented_toStructure, fun N _ ⟨E, hE⟩ f =>
      Embedding.isExistentiallyClosed_of_forall_exists fun S hS => ?_⟩⟩
  · let _ := E.toStructure
    have hE : E.Fits := E.fits_toStructure
    obtain ⟨g, hg, hg'⟩ :=
      (h N E.isOriented_toStructure (hf.toEmbedding hF hE)).exists_isPartialEmbeddingOn hS
    exact ⟨g, (hE.isPartialEmbeddingOn_iff hF).1 hg, hg'⟩
  · obtain ⟨g, hg, hg'⟩ := h N E f (hF.partialOn_embedding hE f) S hS
    exact ⟨g, (hE.isPartialEmbeddingOn_iff hF).2 hg, hg'⟩

/-- Every graph with orientations embeds into a generic one. -/
theorem exists_isGeneric [Nonempty N] (E : Orientations N) :
    ∃ (M : Type) (F : Orientations M) (f : N → M), F.IsGeneric ∧ E.PartialOn F f univ := by
  let _ := E.toStructure
  obtain ⟨M, ⟨f⟩⟩ := isModelCompletionOf_theory.exists_embedding N E.isOriented_toStructure
  obtain ⟨F, hF⟩ := isModelCompletionOf_theory.of_model M
  refine ⟨M, F, f, ?_, E.fits_toStructure.partialOn_embedding hF f⟩
  rw [IsGeneric, hF.toStructure_eq]
  infer_instance

/-- If one graph with orientations embeds into two generic ones, then its images satisfy the same
formulas. -/
theorem IsGeneric.realize_iff [Nonempty M] [Nonempty N] {D : Orientations B} {E : Orientations N}
    (hF : F.IsGeneric) (hE : E.IsGeneric) {f : B → M} {g : B → N} (hf : D.PartialOn F f univ)
    (hg : D.PartialOn E g univ) (φ : lang.Formula B) : F.Realize φ f ↔ E.Realize φ g := by
  let _ := F.toStructure
  let _ := E.toStructure
  have : M ⊨ theory := hF
  have : N ⊨ theory := hE
  exact sameType_of_partialOn F.fits_toStructure E.fits_toStructure hf hg φ

/-! ### Moving a root -/

open Classical in
/-- **Moving the root from `w` to `v`.** Let `up w = w` and `up v = w`. Then `v` becomes the new
root, and the edge `{v, w}` belongs to `w`. The orientations remain the same. -/
def moveRoot (F : Orientations M) {v w : M} (hv : F.up v = w) (_ : F.up w = w) :
    Orientations M where
  up x := if x = v ∨ x = w then v else F.up x
  out := F.out
  oriented p x := by
    by_cases hx : x = v ∨ x = w
    · rw [ite_eq_left hx]
      rcases hx with rfl | rfl
      · exact .inl rfl
      · rcases F.oriented p v with h | h | h
        · exact .inl (h.symm.trans hv)
        · exact .inr (.inr (by rwa [hv] at h))
        · exact .inr (.inl (by rwa [hv] at h))
    · rw [ite_eq_right hx]
      exact F.oriented p x

section MoveRoot

variable {v w : M} (hv : F.up v = w) (hw : F.up w = w)

theorem moveRoot_up_left : (F.moveRoot hv hw).up v = v := ite_eq_left (.inl rfl)

theorem moveRoot_up_right : (F.moveRoot hv hw).up w = v := ite_eq_left (.inr rfl)

theorem moveRoot_up_of_ne {x : M} (h : x ≠ v) (h' : x ≠ w) :
    (F.moveRoot hv hw).up x = F.up x := ite_eq_right (by simp [h, h'])

/-- **If the root of a generic graph with orientations is moved, then the result is generic.** An
extension of the new graph becomes an extension of the old one if the root is moved back. So its
finite parts have copies. -/
theorem IsGeneric.moveRoot [Nonempty M] (h : F.IsGeneric) : (F.moveRoot hv hw).IsGeneric := by
  rw [isGeneric_iff] at h ⊢
  intro N E f hf S hS
  have hinj : Function.Injective f := injOn_univ.1 hf.injOn
  have h₁ : E.up (f w) = f v := by rw [← hf.up w trivial trivial, moveRoot_up_right]
  have h₂ : E.up (f v) = f v := by rw [← hf.up v trivial trivial, moveRoot_up_left]
  -- the same map into the extension where the root is moved back
  have hf' : F.PartialOn (E.moveRoot h₁ h₂) f univ := by
    refine ⟨hf.injOn, fun x _ _ => ?_, fun i p _ x _ _ => hf.out i p trivial x trivial trivial⟩
    by_cases hxv : x = v
    · rw [hxv, hv, moveRoot_up_right]
    by_cases hxw : x = w
    · rw [hxw, hw, moveRoot_up_left]
    rw [moveRoot_up_of_ne _ _ (hinj.ne hxw) (hinj.ne hxv), ← hf.up x trivial trivial,
      moveRoot_up_of_ne _ _ hxv hxw]
  obtain ⟨g, hg, hgf⟩ := h N _ f hf' (S ∪ {f v, f w}) (hS.union (by simp))
  refine ⟨g, ⟨hg.injOn.mono subset_union_left, fun x hx hux => ?_, fun i p hp x hx hT =>
    hg.out i p (.inl hp) x (.inl hx) (.inl hT)⟩, fun m hm => hgf m (.inl hm)⟩
  have hgv : g (f v) = v := hgf v (by simp)
  have hgw : g (f w) = w := hgf w (by simp)
  by_cases hxv : x = f v
  · rw [hxv, h₂, hgv, moveRoot_up_left]
  by_cases hxw : x = f w
  · rw [hxw, h₁, hgv, hgw, moveRoot_up_right]
  have hE : (E.moveRoot h₁ h₂).up x = E.up x := moveRoot_up_of_ne _ _ hxw hxv
  rw [moveRoot_up_of_ne, ← hE]
  · exact hg.up x (.inl hx) (.inl (hE ▸ hux))
  · exact fun hx' => hxv (hg.injOn (.inl hx) (by simp) (hx'.trans hgv.symm))
  · exact fun hx' => hxw (hg.injOn (.inl hx) (by simp) (hx'.trans hgw.symm))

end MoveRoot

end P0062.Orientations
