module

public import Formalized.Common.GaugedLogic.ExistentiallyClosed

/-!
# Unbounded continuous logic: model completeness and model companions

See `Formalized.Common.GaugedLogic.Basic` for the logic and for the source [BDHS].

## Main definitions

* `GaugedLogic.IsExistentiallyClosedModel T M`: the structure `M` is an existentially closed model
  of the theory `T`; `GaugedLogic.IsModelComplete Δ T`: the theory `T` is model complete
  [BDHS, Definition 12.3].
* `GaugedLogic.IsModelCompanion Δ T' T`: the theory `T'` is a model companion of `T`
  [BDHS, Definition 12.5].

The definitions depend on the moduli `Δ`, which are a part of the language in [BDHS]. All structures
are in one universe.

## Main results

* `GaugedLogic.isElementary_of_forall_isExistentiallyClosed`: if a class `𝒦` of structures is closed
  under ultrapowers and if all embeddings between its elements are existentially closed, then all
  these embeddings are elementary. The class need not be elementary, and this is used in the proofs
  below.
* `GaugedLogic.isModelComplete_iff`: a theory is model complete if and only if all its models are
  existentially closed [BDHS, Lemma 12.4].
* `GaugedLogic.IsModelCompanion.models_iff`: two model companions of a theory have the same models.
* `GaugedLogic.IsModelCompanion.isExistentiallyClosedModel_iff`: if `T'` is a model companion of `T`
  and every model of `T'` is a model of `T`, then the models of `T'` are the existentially closed
  models of `T`.
* `GaugedLogic.isModelCompanion_of_forall_isExistentiallyClosedModel_iff`: conversely, if the models
  of `T'` are the existentially closed models of `T`, and every model of `T` embeds into an
  existentially closed model, then `T'` is a model companion of `T`; compare [BDHS, Lemma 12.6].
-/

@[expose] public section

open FirstOrder Filter Topology
open scoped CompactlySupported

universe u v w w'

namespace GaugedLogic

variable {L : Language.{u, v}} {Δ : Moduli L}

/-- The structure `M` is an existentially closed model of `T`: it is a model of `T`, and it is
existentially closed in every extension that is a model of `T` [BDHS, Definition 12.3]. -/
def IsExistentiallyClosedModel (T : Theory L) (M : Str.{u, v, w} Δ) : Prop :=
  Models M T ∧ ∀ N : Str.{u, v, w} Δ, Models N T → ∀ f : Emb L M N, f.IsExistentiallyClosed

/-- The theory `T` is model complete: all embeddings between models of `T` are elementary
[BDHS, Definition 12.3]. -/
def IsModelComplete (Δ : Moduli L) (T : Theory L) : Prop :=
  ∀ M N : Str.{u, v, w} Δ, Models M T → Models N T → ∀ f : Emb L M N, f.IsElementary

/-- The theory `T'` is a model companion of the theory `T` [BDHS, Definition 12.5]: it is model
complete, every model of `T` embeds into a model of `T'`, and every model of `T'` embeds into a
model of `T`. -/
structure IsModelCompanion (Δ : Moduli L) (T' T : Theory L) : Prop where
  isModelComplete : IsModelComplete.{u, v, w} Δ T'
  exists_emb : ∀ M : Str.{u, v, w} Δ, Models M T →
    ∃ N : Str.{u, v, w} Δ, Models N T' ∧ Nonempty (Emb L M N)
  exists_emb' : ∀ M : Str.{u, v, w} Δ, Models M T' →
    ∃ N : Str.{u, v, w} Δ, Models N T ∧ Nonempty (Emb L M N)

/-- The test for elementary embeddings: if a class of structures is closed under ultrapowers and if
all embeddings between its elements are existentially closed, then all embeddings between its
elements are elementary. -/
theorem isElementary_of_forall_isExistentiallyClosed [Nonempty (L.Functions 0)]
    (𝒦 : Set (Str.{u, v, max u v w} Δ))
    (h𝒦 : ∀ M ∈ 𝒦, ∀ (I : Type (max u v w)) (D : Ultrafilter I), ultrapower M D ∈ 𝒦)
    (h : ∀ M ∈ 𝒦, ∀ N ∈ 𝒦, ∀ f : Emb L M N, f.IsExistentiallyClosed) :
    ∀ M ∈ 𝒦, ∀ N ∈ 𝒦, ∀ f : Emb L M N, f.IsElementary := by
  -- all embeddings are treated at the same time, by induction on the formula
  have key {α : Type} {n : ℕ} (φ : BoundedFormula L α n) : ∀ M ∈ 𝒦, ∀ N ∈ 𝒦, ∀ f : Emb L M N,
      ∀ (v : α → M) (x : Fin n → M), φ.value (f ∘ v) (f ∘ x) = φ.value v x := by
    induction φ with
    | eq s t =>
      exact fun M _ N _ f v x => BoundedFormula.IsQF.value_comp (φ := .eq s t) trivial f v x
    | rel R t =>
      exact fun M _ N _ f v x => BoundedFormula.IsQF.value_comp (φ := .rel R t) trivial f v x
    | ht t => exact fun M _ N _ f v x => BoundedFormula.IsQF.value_comp (φ := .ht t) trivial f v x
    | conn u φ ih =>
      intro M hM N hN f v x
      simp only [BoundedFormula.value, fun i => ih i M hM N hN f v x]
    | @sup n m F φ ih =>
      -- extension of the domain does not make a supremum smaller
      have le {M N : Str.{u, v, max u v w} Δ} (hM : M ∈ 𝒦) (hN : N ∈ 𝒦) (f : Emb L M N)
          (v : α → M) (x : Fin n → M) : (BoundedFormula.sup F φ).value v x ≤
            (BoundedFormula.sup F φ).value (f ∘ v) (f ∘ x) := by
        simp only [BoundedFormula.value]
        refine max_le (le_max_left _ _) (Real.iSup_le (fun y => ?_) (le_max_left _ _))
        have h1 := le_ciSup (BoundedFormula.bddAbove_range_mul_value N.isGauged F φ (f ∘ v) (f ∘ x))
          (f ∘ y)
        have h2 : Fin.append (f ∘ x) (f ∘ y) = f ∘ Fin.append x y := by
          funext i
          induction i using Fin.addCases <;> simp
        rw [f.tupleGauge_comp, h2, ih M hM N hN f] at h1
        exact h1.trans (le_max_right _ _)
      intro M hM N hN f v x
      refine le_antisymm ?_ (le hM hN f v x)
      obtain ⟨I, D, g, hg⟩ := (h M hM N hN f).exists_ultrapower
      have h1 := le hN (h𝒦 M hM I D) g (f ∘ v) (f ∘ x)
      have h2 {ι : Type} (z : ι → M) : g ∘ f ∘ z = diag M D ∘ z := funext fun i => hg _
      rwa [h2, h2, (isElementary_diag M D).boundedFormula_value_comp] at h1
  exact fun M hM N hN f n φ a => by
    have h1 := key φ M hM N hN f a Fin.elim0
    rwa [← Formula.value_def, ← Formula.value_def] at h1

/-- The class of the models of a theory is closed under ultrapowers. -/
theorem models_ultrapower [Nonempty (L.Functions 0)] {T : Theory L} {M : Str.{u, v, w} Δ}
    (hM : Models M T) {I : Type w'} (D : Ultrafilter I) : Models (ultrapower M D) T :=
  models_ultraproduct fun _ => hM

/-- A theory is model complete if and only if all its models are existentially closed
[BDHS, Lemma 12.4]. -/
theorem isModelComplete_iff [Nonempty (L.Functions 0)] {T : Theory L} :
    IsModelComplete.{u, v, max u v w} Δ T ↔
      ∀ M : Str.{u, v, max u v w} Δ, Models M T → IsExistentiallyClosedModel T M :=
  ⟨fun h M hM => ⟨hM, fun N hN f => (h M N hM hN f).isExistentiallyClosed N.isGauged⟩,
    fun h M N hM hN f => isElementary_of_forall_isExistentiallyClosed.{u, v, w}
      {M : Str.{u, v, max u v w} Δ | Models M T} (fun _ hM _ D => models_ultrapower hM D)
      (fun M hM N hN f => (h M hM).2 N hN f) M hM N hN f⟩

namespace IsModelCompanion

variable {T T' T₁ T₂ : Theory L}

/-- Let `T'` be a model companion of `T`. Then every model of `T'` is existentially closed in every
extension that embeds into a model of `T`. -/
theorem isExistentiallyClosed_of_models (h : IsModelCompanion.{u, v, w} Δ T' T)
    {M N P : Str.{u, v, w} Δ} (hM : Models M T') (hP : Models P T) (f : Emb L M N)
    (g : Emb L N P) : f.IsExistentiallyClosed := by
  obtain ⟨Q, hQ, ⟨k⟩⟩ := h.exists_emb P hP
  exact Emb.isExistentiallyClosed_of_isElementary Q.isGauged (k.comp g)
    (h.isModelComplete M Q hM hQ ((k.comp g).comp f))

variable [Nonempty (L.Functions 0)]

theorem models_of_models (h₁ : IsModelCompanion.{u, v, max u v w} Δ T₁ T)
    (h₂ : IsModelCompanion.{u, v, max u v w} Δ T₂ T) (M : Str.{u, v, max u v w} Δ)
    (hM : Models M T₁) : Models M T₂ := by
  -- all embeddings between models of `T₁` or `T₂` are elementary
  have key := isElementary_of_forall_isExistentiallyClosed.{u, v, w}
    {M : Str.{u, v, max u v w} Δ | Models M T₁ ∨ Models M T₂}
    (fun M hM I D => hM.imp (fun h => models_ultrapower h D) fun h => models_ultrapower h D)
    fun M hM N hN f => by
      obtain ⟨P, hP, ⟨g⟩⟩ : ∃ P : Str.{u, v, max u v w} Δ, Models P T ∧ Nonempty (Emb L N P) :=
        hN.elim (h₁.exists_emb' N) (h₂.exists_emb' N)
      exact hM.elim (fun hM => h₁.isExistentiallyClosed_of_models hM hP f g) fun hM =>
        h₂.isExistentiallyClosed_of_models hM hP f g
  obtain ⟨P, hP, ⟨f⟩⟩ := h₁.exists_emb' M hM
  obtain ⟨Q, hQ, ⟨g⟩⟩ := h₂.exists_emb P hP
  exact (key M (.inl hM) Q (.inr hQ) (g.comp f)).models_iff.1 hQ

/-- Two model companions of a theory have the same models. -/
theorem models_iff (h₁ : IsModelCompanion.{u, v, max u v w} Δ T₁ T)
    (h₂ : IsModelCompanion.{u, v, max u v w} Δ T₂ T) (M : Str.{u, v, max u v w} Δ) :
    Models M T₁ ↔ Models M T₂ :=
  ⟨models_of_models.{u, v, w} h₁ h₂ M, models_of_models.{u, v, w} h₂ h₁ M⟩

/-- Let `T'` be a model companion of `T`. Then every existentially closed model of `T` is a model of
`T'`. -/
theorem models_of_isExistentiallyClosedModel (h : IsModelCompanion.{u, v, max u v w} Δ T' T)
    {M : Str.{u, v, max u v w} Δ} (hM : IsExistentiallyClosedModel T M) : Models M T' := by
  -- the test is applied to the class of the structures that are existentially closed in a model of
  -- `T'`
  have key := isElementary_of_forall_isExistentiallyClosed.{u, v, w}
    {A : Str.{u, v, max u v w} Δ | ∃ B : Str.{u, v, max u v w} Δ, Models B T' ∧
      ∃ f : Emb L A B, f.IsExistentiallyClosed}
    (fun A ⟨B, hB, f, hf⟩ I D => ⟨ultrapower B D, models_ultrapower hB D,
      Ultraproduct.map D fun _ => f, Ultraproduct.isExistentiallyClosed_map D _ fun _ => hf⟩)
    fun A ⟨B, hB, f, hf⟩ A' ⟨N, hN, f', _⟩ g => by
      obtain ⟨I, D, k, hk⟩ := hf.exists_ultrapower
      let j : Emb L A N := f'.comp g
      let l : Emb L B (ultrapower N D) := (Ultraproduct.map D fun _ => j).comp k
      have hl : l.IsElementary := h.isModelComplete B _ hB (models_ultrapower hN D) l
      have h1 : l.comp f = (diag N D).comp j := Emb.ext fun a =>
        (congrArg _ (hk a)).trans (Ultraproduct.map_diag D j a)
      have h2 := (hl.isExistentiallyClosed (ultrapower N D).isGauged).comp hf
      rw [h1] at h2
      exact h2.of_comp.of_comp
  obtain ⟨B, hB, ⟨f⟩⟩ := h.exists_emb M hM.1
  obtain ⟨C, hC, ⟨g⟩⟩ := h.exists_emb' B hB
  exact (key M ⟨B, hB, f, (hM.2 C hC (g.comp f)).of_comp⟩ B
    ⟨B, hB, .refl L B, Emb.isExistentiallyClosed_refl⟩ f).models_iff.1 hB

/-- If `T'` is a model companion of `T` and every model of `T'` is a model of `T`, then the models
of `T'` are the existentially closed models of `T`. -/
theorem isExistentiallyClosedModel_iff (h : IsModelCompanion.{u, v, max u v w} Δ T' T)
    (hT : ∀ M : Str.{u, v, max u v w} Δ, Models M T' → Models M T)
    (M : Str.{u, v, max u v w} Δ) : IsExistentiallyClosedModel T M ↔ Models M T' :=
  ⟨models_of_isExistentiallyClosedModel.{u, v, w} h, fun hM =>
    ⟨hT M hM, fun N hN f => h.isExistentiallyClosed_of_models hM hN f (.refl L N)⟩⟩

end IsModelCompanion

/-- A criterion for model companions: if every model of `T'` is a model of `T` that is existentially
closed in all extensions that are models of `T`, and if every model of `T` embeds into a model of
`T'`, then `T'` is a model companion of `T`. -/
theorem isModelCompanion_of_forall [Nonempty (L.Functions 0)] {T T' : Theory L}
    (h : ∀ M : Str.{u, v, max u v w} Δ, Models M T' → IsExistentiallyClosedModel T M)
    (h' : ∀ M : Str.{u, v, max u v w} Δ, Models M T →
      ∃ N : Str.{u, v, max u v w} Δ, Models N T' ∧ Nonempty (Emb L M N)) :
    IsModelCompanion.{u, v, max u v w} Δ T' T where
  isModelComplete := isModelComplete_iff.{u, v, w}.2 fun M hM =>
    ⟨hM, fun N hN => (h M hM).2 N (h N hN).1⟩
  exists_emb := h'
  exists_emb' M hM := ⟨M, (h M hM).1, ⟨.refl L M⟩⟩

/-- If the models of `T'` are the existentially closed models of `T`, and if every model of `T`
embeds into an existentially closed model of `T`, then `T'` is a model companion of `T`; compare
[BDHS, Lemma 12.6]. -/
theorem isModelCompanion_of_forall_isExistentiallyClosedModel_iff [Nonempty (L.Functions 0)]
    {T T' : Theory L}
    (h : ∀ M : Str.{u, v, max u v w} Δ, IsExistentiallyClosedModel T M ↔ Models M T')
    (h' : ∀ M : Str.{u, v, max u v w} Δ, Models M T →
      ∃ N : Str.{u, v, max u v w} Δ, IsExistentiallyClosedModel T N ∧ Nonempty (Emb L M N)) :
    IsModelCompanion.{u, v, max u v w} Δ T' T :=
  isModelCompanion_of_forall.{u, v, w} (fun M => (h M).2) fun M hM => by
    obtain ⟨N, hN, f⟩ := h' M hM
    exact ⟨N, (h N).1 hN, f⟩

end GaugedLogic
