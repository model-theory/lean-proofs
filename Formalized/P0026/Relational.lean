module

public import Formalized.P0026.Partial

/-!
# P0026: the answer for the relational language

Every countable recursively saturated model `M` of `𝗣𝗔` has a full truth class with constants, for
the relational language `Lr`, that is correct for all disjunctions in which only finitely many
different constants occur (`exists_truthClass_relational`). The proof puts the other files together.

1. `M` has a partial truth class with the properties `MarkAxioms` (`Partial.lean`). These properties
   can be expressed by one sentence `markSentence` of the language `Lm`, the language of arithmetic
   with three more unary predicates.
2. By `Kernel.lean` and `Frame.lean` the partial truth class extends to a full one in some model `B`
   that is elementarily equivalent to `M` with the three predicates.
3. In `B`, the full truth class and the cut have the properties `FullAxioms`
   (`MarkAxioms.fullAxioms`). Again one sentence `fullSentence` of `Lm` expresses these properties.
4. By resplendence (`Marks.lean`) there are also subsets of `M` with the properties `FullAxioms`.
5. The properties `FullAxioms` give a full truth class on `M`, and since a cut contains all standard
   numbers, it is correct for the disjunctions with finitely many constants
   (`FullAxioms.isFullTruthClassWithConstants`, `FullAxioms.disjunctivelyCorrect`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

/-! ## The properties of the full truth class -/

section

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- `x` is a sentence with constants, and all its constants are entries of the vector `v`, which has
at most `n` entries. -/
def Few (n v x : M) : Prop :=
  len v ≤ n ∧ IsFormula Lr x ∧ ∀ a, a ∈ freeVariables Lr x → ∃ i < len v, v.[i] = a

/-- `P 0` is a full truth class with constants, and `P 1` is a cut such that `P 0` is correct for
the disjunctions whose constants can be listed by a vector with a length in the cut. As in
`MarkAxioms`, a cut is a set that contains `0` and is closed under successor. The predicate `P 2` is
not used. -/
@[mk_iff]
structure FullAxioms (P : Fin 3 → M → Prop) : Prop where
  sent {x : M} : P 0 x → IsFormula Lr x
  neg_iff {x : M} : IsFormula Lr x → (P 0 (neg Lr x) ↔ ¬P 0 x)
  pos_iff {x : M} : IsFormula Lr x → Pos x → (P 0 x ↔ ∃ y, Sub x y ∧ P 0 y)
  cut_zero : P 1 0
  cut_succ {n : M} : P 1 n → P 1 (n + 1)
  disj {n v S δ : M} : P 1 n → Few n v δ → IsDisjunctionOf S δ → (P 0 δ ↔ ∃ σ, σ ∈ S ∧ P 0 σ)

end

mk_iff_of_inductive_prop P0026.MarkAxioms P0026.markAxioms_iff

/-! ## The properties expressed by sentences -/

/-- The formula for `n = 0`. -/
noncomputable def zeroFormula : Semisentence ℒₒᵣ 1 := “n. n = 0”

/-- The formula for `m = n + 1`. -/
noncomputable def succFormula : Semisentence ℒₒᵣ 2 := “m n. m = n + 1”

/-- The formula for `x ∈ y`. -/
noncomputable def memFormula : Semisentence ℒₒᵣ 2 := “x y. x ∈ y”

/-- The formula for `Few n v x`. -/
noncomputable def fewFormula : Semisentence ℒₒᵣ 3 := “n v x.
  ∃ l, !lenDef l v ∧ l ≤ n ∧ !sentFormula x ∧ ∃ s, !(freeVariablesGraph Lr) s x ∧
    ∀ a, a ∈ s → ∃ i, i < l ∧ !nthDef a v i”

/-- The formula for "`δ` is a disjunction of the elements of `S`". -/
noncomputable def disjunctionFormula : Semisentence ℒₒᵣ 2 := “S δ.
  ∃ d, (∃ z, !pairDef z S δ ∧ z ∈ d) ∧ ∀ S' ε z, !pairDef z S' ε → z ∈ d →
    !expDef S' ε ∨ ∃ S₁ ε₁ S₂ ε₂, (∃ z₁, !pairDef z₁ S₁ ε₁ ∧ z₁ ∈ d) ∧
      (∃ z₂, !pairDef z₂ S₂ ε₂ ∧ z₂ ∈ d) ∧ !unionDef S' S₁ S₂ ∧ !qqOrDef ε ε₁ ε₂”

/-- The sentence that says `MarkAxioms`. -/
noncomputable def markSentence : Sentence Lm := “
  (∀ x, !(markAt 0 #0) x → !(sentFormula.lMap toLm) x) ∧
  (∀ x y, !(markAt 0 #0) x → !((negGraph Lr).val.lMap toLm) y x → !(markAt 0 #0) y) ∧
  (∀ x y, !(markAt 0 #0) x → !(subFormula.lMap toLm) x y → !(markAt 0 #0) y) ∧
  (∀ x y, !(markAt 0 #0) x → !((negGraph Lr).val.lMap toLm) y x →
    (!(markAt 1 #0) y ↔ ¬!(markAt 1 #0) x)) ∧
  (∀ x, !(markAt 0 #0) x → !(posFormula.lMap toLm) x →
    (!(markAt 1 #0) x ↔ ∃ y, !(subFormula.lMap toLm) x y ∧ !(markAt 1 #0) y)) ∧
  (∀ n, !(zeroFormula.lMap toLm) n → !(markAt 2 #0) n) ∧
  (∀ n m, !(markAt 2 #0) n → !(succFormula.lMap toLm) m n → !(markAt 2 #0) m) ∧
  (∀ n v x, !(markAt 2 #0) n → !(fewFormula.lMap toLm) n v x → !(markAt 0 #0) x) ∧
  (∀ S δ, !(markAt 0 #0) δ → !(disjunctionFormula.lMap toLm) S δ →
    (!(markAt 1 #0) δ ↔ ∃ σ, !(memFormula.lMap toLm) σ S ∧ !(markAt 1 #0) σ)) ∧
  (∀ S δ σ, !(markAt 0 #0) δ → !(disjunctionFormula.lMap toLm) S δ →
    !(memFormula.lMap toLm) σ S → !(markAt 0 #0) σ)”

/-- The sentence that says `FullAxioms`. -/
noncomputable def fullSentence : Sentence Lm := “
  (∀ x, !(markAt 0 #0) x → !(sentFormula.lMap toLm) x) ∧
  (∀ x y, !(sentFormula.lMap toLm) x → !((negGraph Lr).val.lMap toLm) y x →
    (!(markAt 0 #0) y ↔ ¬!(markAt 0 #0) x)) ∧
  (∀ x, !(sentFormula.lMap toLm) x → !(posFormula.lMap toLm) x →
    (!(markAt 0 #0) x ↔ ∃ y, !(subFormula.lMap toLm) x y ∧ !(markAt 0 #0) y)) ∧
  (∀ n, !(zeroFormula.lMap toLm) n → !(markAt 1 #0) n) ∧
  (∀ n m, !(markAt 1 #0) n → !(succFormula.lMap toLm) m n → !(markAt 1 #0) m) ∧
  (∀ n v S δ, !(markAt 1 #0) n → !(fewFormula.lMap toLm) n v δ →
    !(disjunctionFormula.lMap toLm) S δ →
      (!(markAt 0 #0) δ ↔ ∃ σ, !(memFormula.lMap toLm) σ S ∧ !(markAt 0 #0) σ))”

/-- The truth of a sentence in `M` with the three subsets `P` can be computed in any structure on
`M` in which the formulas `markAt i t` and the formulas of arithmetic have the right meaning. -/
lemma models_marked_iff {M : Type*} [ORingStructure M] [Nonempty M] {P : Fin 3 → M → Prop}
    {σ : Sentence Lm} {p : Prop}
    (h : ∀ [Tarski.Structure Lm M],
      (∀ {k : ℕ} (i : Fin 3) (t : Semiterm Lm Empty k) (e : Fin k → M) (ε : Empty → M),
        (markAt i t).Eval e ε ↔ P i (t.val e ε)) →
      (∀ {k : ℕ} (φ : Semisentence ℒₒᵣ k) (e : Fin k → M) (ε : Empty → M),
        (φ.lMap toLm).Eval e ε ↔ φ.Eval e ε) →
      (σ.Eval (M := M) ![] Empty.elim ↔ p)) :
    (Marked M P)↓[Lm] ⊧ σ ↔ p :=
  @h (markedStructure P) (eval_markAt P) (eval_lMap_toLm P)

section

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : Fin 3 → M → Prop}

instance zeroFormula_defined : DefinedPred (fun n : M ↦ n = 0) zeroFormula :=
  ⟨fun v ↦ by simp [zeroFormula]⟩

instance succFormula_defined : DefinedRel (fun m n : M ↦ m = n + 1) succFormula :=
  ⟨fun v ↦ by simp [succFormula]⟩

instance memFormula_defined : DefinedRel (fun x y : M ↦ x ∈ y) memFormula :=
  ⟨fun v ↦ by simp [memFormula]⟩

instance fewFormula_defined : DefinedRel₃ (Few : M → M → M → Prop) fewFormula :=
  ⟨fun v ↦ by simp [fewFormula, Few, eq_comm]⟩

instance disjunctionFormula_defined :
    DefinedRel (IsDisjunctionOf : M → M → Prop) disjunctionFormula :=
  ⟨fun v ↦ by simp [disjunctionFormula, IsDisjunctionOf, singleton_def]⟩

lemma models_markSentence_iff : (Marked M P)↓[Lm] ⊧ markSentence ↔ MarkAxioms P :=
  models_marked_iff fun h₁ h₂ ↦ by simp [markSentence, markAxioms_iff, h₁, h₂, Few]

lemma models_fullSentence_iff : (Marked M P)↓[Lm] ⊧ fullSentence ↔ FullAxioms P :=
  models_marked_iff fun h₁ h₂ ↦ by simp [fullSentence, fullAxioms_iff, h₁, h₂]

/-! ## The extension of the partial truth class -/

/-- If a set `U` extends the partial truth class `P 1` to all sentences, then the sentences in `U`
and the cut `P 2` have the properties `FullAxioms`. -/
theorem MarkAxioms.fullAxioms (h : MarkAxioms P) {U : M → Prop} (hU : (frame P).IsFullTruth U) :
    FullAxioms ![fun x ↦ IsFormula Lr x ∧ U x, P 2, P 2] where
  sent hx := hx.1
  neg_iff {x} hx := by
    have h₁ : U (neg Lr x) ↔ ¬U x := hU.neg_iff hx
    simp [hx, hx.neg, h₁]
  pos_iff {x} hx hp := by
    have h₁ : U x ↔ ∃ y, Sub x y ∧ U y := hU.pos_iff hx hp
    suffices U x ↔ ∃ y, Sub x y ∧ IsFormula Lr y ∧ U y by simpa [hx]
    rw [h₁]
    exact exists_congr fun y ↦ and_congr_right fun hy ↦
      (and_iff_right (isFormula_of_sub hx hy)).symm
  cut_zero := h.cut_zero
  cut_succ := h.cut_succ
  disj {n v S δ} hn hδ hS := by
    have hd : P 0 δ := h.few hn hδ.1 hδ.2.1 hδ.2.2
    have h₁ {x : M} (hx : P 0 x) : U x ↔ P 1 x := hU.tr_iff hx
    suffices U δ ↔ ∃ σ, σ ∈ S ∧ IsFormula Lr σ ∧ U σ by simpa [hδ.2.1]
    rw [h₁ hd, h.disj hd hS]
    refine exists_congr fun σ ↦ and_congr_right fun hσ ↦ ?_
    have hs := h.dom_disj hd hS hσ
    rw [h₁ hs, and_iff_right (h.sent hs)]

/-! ## The full truth class on `M` -/

namespace FullAxioms

/-- Tarski's clause for the sentences that are not positive. -/
lemma iff_forall (h : FullAxioms P) {x : M} (hx : IsFormula Lr x) (hp : ¬Pos x) :
    P 0 x ↔ ∀ y, Sub x y → P 0 y := by
  rw [← not_iff_not, ← h.neg_iff hx, h.pos_iff hx.neg ((pos_neg_iff hx).mpr hp)]
  push Not
  constructor
  · rintro ⟨y, hy, hPy⟩
    have hy' := isFormula_of_sub hx.neg hy
    refine ⟨neg Lr y, ?_, (h.neg_iff hy').not.mpr (not_not_intro hPy)⟩
    simpa [hx.isUFormula.neg_neg] using sub_neg_neg hx.neg hy
  · rintro ⟨y, hy, hPy⟩
    exact ⟨neg Lr y, sub_neg_neg hx hy, (h.neg_iff (isFormula_of_sub hx hy)).mpr hPy⟩

/-- The truth values of the sentences without immediate subsentences. -/
lemma iff_not_pos (h : FullAxioms P) {x : M} (hx : IsFormula Lr x) (hs : ∀ y, ¬Sub x y) :
    P 0 x ↔ ¬Pos x := by
  by_cases hp : Pos x
  · simp [h.pos_iff hx hp, hp, hs]
  · simp [h.iff_forall hx hp, hp, hs]

/-- The set `P 0` is a full truth class with constants. -/
theorem isFullTruthClassWithConstants (h : FullAxioms P) :
    IsFullTruthClassWithConstants {x | P 0 x} where
  isFormula _ hσ := h.sent hσ
  eq_iff _ _ := (h.iff_not_pos isFormula_Lr_eq fun _ ↦ not_sub_rel).trans pos_eq_iff.not_left
  add_iff _ _ _ := (h.iff_not_pos isFormula_Lr_add fun _ ↦ not_sub_rel).trans pos_add_iff.not_left
  mul_iff _ _ _ := (h.iff_not_pos isFormula_Lr_mul fun _ ↦ not_sub_rel).trans pos_mul_iff.not_left
  verum_mem := (h.iff_not_pos (by simp) fun _ ↦ not_sub_verum).mpr not_pos_verum
  neg_iff _ hσ := h.neg_iff hσ
  and_iff σ τ hσ hτ := by
    simp [h.iff_forall (IsSemiformula.and.mpr ⟨hσ, hτ⟩) not_pos_and, sub_and_iff]
  or_iff σ τ hσ hτ := by
    simp [h.pos_iff (IsSemiformula.or.mpr ⟨hσ, hτ⟩) pos_or, sub_or_iff]
  all_iff φ hφ := by
    simp [h.iff_forall (IsSemiformula.all.mpr (by simpa using hφ)) not_pos_all, sub_all_iff]
  exs_iff φ hφ := by
    simp [h.pos_iff (IsSemiformula.exs.mpr (by simpa using hφ)) pos_exs, sub_exs_iff]

/-- Every finite set of elements of `M` is listed by a vector with a length in the cut. -/
lemma exists_list (h : FullAxioms P) {s : Set M} (hs : s.Finite) :
    ∃ n v : M, P 1 n ∧ len v ≤ n ∧ ∀ a ∈ s, ∃ i < len v, v.[i] = a := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, 0, h.cut_zero, by simp, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨n, v, hn, hv, hs⟩ := ih
    refine ⟨n + 1, a ∷ v, h.cut_succ hn, by simpa using hv, ?_⟩
    rintro b (rfl | hb)
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, hvi⟩ := hs b hb
      exact ⟨i + 1, by simpa using hi, by simpa using hvi⟩

/-- The set `P 0` is correct for the disjunctions in which only finitely many different constants
occur. -/
theorem disjunctivelyCorrect (h : FullAxioms P) :
    DisjunctivelyCorrect {x | P 0 x} (FewConstants M) := by
  rintro δ ⟨hδ, hfin⟩ S hS
  obtain ⟨n, v, hn, hv, hs⟩ := h.exists_list hfin
  exact h.disj hn ⟨hv, hδ, hs⟩ hS

end FullAxioms

end

/-! ## The theorem -/

/-- Formulas define at most one frame. -/
lemma FrameSyntax.Defines.unique {L : Language} {S : FrameSyntax L} {A : Type*}
    [Tarski.Structure L A] {F G : Frame A} (hF : S.Defines F) (hG : S.Defines G) : F = G := by
  have h₁ {R R' : A → Prop} {θ : Semisentence L 1} (h : DefinedPred R θ)
      (h' : DefinedPred R' θ) : R = R' :=
    funext fun x ↦ propext ((h.iff ![x]).symm.trans (h'.iff ![x]))
  have h₂ {R R' : A → A → Prop} {θ : Semisentence L 2} (h : DefinedRel R θ)
      (h' : DefinedRel R' θ) : R = R' :=
    funext fun x ↦ funext fun y ↦ propext ((h.iff ![x, y]).symm.trans (h'.iff ![x, y]))
  have h₃ {f f' : A → A} {θ : Semisentence L 2} (h : DefinedFunction₁ f θ)
      (h' : DefinedFunction₁ f' θ) : f = f' :=
    funext fun x ↦ (h'.iff ![f x, x]).mp ((h.iff ![f x, x]).mpr rfl)
  cases F
  cases G
  rw [Frame.mk.injEq]
  exact ⟨h₁ hF.sent hG.sent, h₁ hF.pos hG.pos, h₂ hF.sub hG.sub, h₃ hF.neg hG.neg,
    h₃ hF.shape hG.shape, funext fun i ↦ h₃ (hF.kid i) (hG.kid i), h₂ hF.lt hG.lt,
    h₁ hF.dom hG.dom, h₁ hF.tr hG.tr⟩

/-- If two models with three subsets are elementarily equivalent, then so are the models. -/
lemma elementaryEquiv_of_marked {M N : Type*} [ORingStructure M] [ORingStructure N] [Nonempty M]
    [Nonempty N] {P : Fin 3 → M → Prop} {Q : Fin 3 → N → Prop}
    (h : Marked N Q ≡ₑ[Lm] Marked M P) : N ≡ₑ[ℒₒᵣ] M :=
  ⟨fun {φ} ↦ (eval_lMap_toLm Q φ _ _).symm.trans <|
    (h.models (φ := φ.lMap toLm)).trans (eval_lMap_toLm P φ _ _)⟩

/-- **Relational language: yes.** Every countable recursively saturated model of `𝗣𝗔` has a full
truth class with constants, for the relational language, that is correct for all disjunctions, also
those of nonstandard length, in which only finitely many different constants occur. -/
theorem exists_truthClass_relational {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M]
    (hM : RecursivelySaturated ℒₒᵣ M) :
    ∃ T : Set M, IsFullTruthClassWithConstants T ∧ DisjunctivelyCorrect T (FewConstants M) := by
  obtain ⟨P, hP⟩ := exists_markAxioms hM
  -- the partial truth class in the structures that are elementarily equivalent
  have hP' (B : Type) [ORingStructure B] [Nonempty B] {P' : Fin 3 → B → Prop}
      (h : Marked B P' ≡ₑ[Lm] Marked M P) : ∃ _ : B↓[ℒₒᵣ] ⊧* 𝗣𝗔, MarkAxioms P' := by
    have := (elementaryEquiv_of_marked h).modelsTheory.mpr ‹M↓[ℒₒᵣ] ⊧* 𝗣𝗔›
    exact ⟨this, models_markSentence_iff.mp (h.models.mpr (models_markSentence_iff.mpr hP))⟩
  -- a full truth class in one of them
  obtain ⟨B, _, s, _, hB, F, hF, -, U, hU⟩ :=
    exists_isFullTruth (A := Marked M P) frameSyntax fun B _ s _ hB ↦ by
      obtain ⟨_, P', rfl⟩ := exists_eq_marked B
      obtain ⟨_, h⟩ := hP' B hB
      exact ⟨frame P', frameSyntax_defines B P', good_frame h⟩
  obtain ⟨_, P', rfl⟩ := exists_eq_marked B
  obtain ⟨_, h⟩ := hP' B hB
  obtain rfl := FrameSyntax.Defines.unique (A := Marked B P') hF (frameSyntax_defines B P')
  -- a full truth class in `M`
  obtain ⟨Q, hQ⟩ := exists_marks_of_recursivelySaturated hM (elementaryEquiv_of_marked hB)
    (models_fullSentence_iff.mpr (h.fullAxioms hU))
  have hQ' := models_fullSentence_iff.mp hQ
  exact ⟨_, hQ'.isFullTruthClassWithConstants, hQ'.disjunctivelyCorrect⟩

end P0026
