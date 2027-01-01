module

public import Formalized.P0092.Overspill

/-!
# P0092: a theory that forces a new logarithm

For every countable set `Λ` of real numbers there are a real number `r` outside `Λ` and a consistent
extension `T'` of Peano arithmetic such that in *every* model `N` of `T'`, and for *every*
nonstandard `B` in `N`, the number `r` is the logarithm to the base `B` of some `y ≤ B`
(`P0092.exists_theory_realizing`).

The theory `T'` says which of the sentences `δ(0), δ(1), δ(2), …` are true and which are false, for
a fixed formula `δ(x)`. This pattern is the sequence of the digits of `r` to the base `4`, all of
which are `0` or `1`. That `r` is a logarithm in all models of `T'` is shown in
`Formalized.P0092.Overspill`. Here we find a formula `δ` with so many consistent patterns that a
countable set does not contain all of them (`P0092.exists_pattern`).

For this it is enough that no consistent extension of Peano arithmetic by one sentence `σ` decides
all sentences `δ(m)` (`P0092.exists_undecided`). This is a form of the incompleteness theorem of
Gödel and Rosser in which `δ` does not depend on `σ`. We prove it as follows.

* **Rosser's separation** (`P0092.exists_separating`): if `A₀` and `A₁` are sets of natural numbers
  that are defined by `Σ₁`-formulas, then there is a formula `δ` such that Peano arithmetic proves
  `δ(m)` for all `m ∈ A₀ \ A₁` and `¬δ(m)` for all `m ∈ A₁ \ A₀`.
* Let `δ` separate, in this way, the codes `⌜ψ⌝` of all formulas `ψ(x)` such that Peano arithmetic
  proves `¬ψ(⌜ψ⌝)` from the codes of those such that it proves `ψ(⌜ψ⌝)`. For a consistent theory
  `PA + σ`, let `ψ` separate the set of all `m` such that `PA + σ` proves `δ(m)` from the set of all
  `m` such that it proves `¬δ(m)`. Then `PA + σ` does not decide `δ(m)` for `m = ⌜ψ⌝`. For example,
  if it proves `δ(m)`, then Peano arithmetic proves `ψ(⌜ψ⌝)`, and therefore `¬δ(m)`.

The arithmetization of provability, and the theorem that primitive recursive functions have graphs
that are defined by `Σ₁`-formulas, are imported from PaperLib.

## Source of the normal form

The proof of `P0092.exists_isOrderDelta0_monotone` is adapted from PaperLib
(<https://github.com/google-deepmind/formal-papers>, Apache-2.0, authors: the PaperLib
contributors; the licence is in `Formalized/Vendor/PaperLib/LICENSE`), commit `a83cc06f`, file
`PaperLib/ModelTheory/Decidability/RosserGuard.lean`, theorem
`IsOrderSigma1.exists_isOrderDelta0_ex_nat`. Changes: the `Δ₀`-formula is also monotone in the new
variable, and for this reason most of the additional bounded quantifiers are not needed; parameters
that are free variables were left out. The statement of `P0092.peanoTheory_models` is that of a
private lemma in `PaperLib/ModelTheory/Arithmetic/Provability.lean`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula FirstOrder.Arithmetic
open FirstOrder.Arithmetic.ArithTheoryPresentation

universe u

namespace P0092

/-! ### Separation of two `Σ₁`-sets by a formula in Peano arithmetic -/

/-- Over `ℕ`, every `Σ₁`-formula `φ(x)` is equivalent to `∃ w, θ(x, w)` for some `Δ₀`-formula `θ`
that is monotone in `w`. -/
theorem exists_isOrderDelta0_monotone {k : ℕ} {φ : Lₐ.BoundedFormula Empty k}
    (hφ : φ.IsOrderSigma1) :
    ∃ θ : Lₐ.BoundedFormula Empty (k + 1), θ.IsOrderDelta0 ∧
      ∀ x : Fin k → ℕ, (∀ ⦃w w' : ℕ⦄, w ≤ w' → θ.Realize Empty.elim (Fin.snoc x w) →
        θ.Realize Empty.elim (Fin.snoc x w')) ∧
        (φ.Realize Empty.elim x ↔ ∃ w, θ.Realize Empty.elim (Fin.snoc x w)) := by
  have hrel : ∀ {k : ℕ} (t : Lₐ.Term (Empty ⊕ Fin k)) (x : Fin k → ℕ) (w : ℕ),
      (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim Empty.elim (Fin.snoc x w)) =
        t.realize (Sum.elim Empty.elim x) := fun t x w => by
    rw [Term.realize_relabel]
    exact congrArg (Term.realize · t) (funext fun | .inl e => e.elim | .inr _ => by simp)
  -- exchanges the last two variables
  let sw (k : ℕ) : Fin (k + 2) → Lₐ.Term (Empty ⊕ Fin (k + 2)) :=
    Fin.snoc (Fin.snoc (fun i : Fin k => &(i.castSucc.castSucc)) &(Fin.last (k + 1)))
      &(Fin.last k).castSucc
  have hsw : ∀ {k : ℕ} (θ : Lₐ.BoundedFormula Empty (k + 2)) (x : Fin k → ℕ) (w y : ℕ),
      (θ.substBound (sw k)).Realize Empty.elim (Fin.snoc (Fin.snoc x w : Fin (k + 1) → ℕ) y) ↔
        θ.Realize Empty.elim (Fin.snoc (Fin.snoc x y : Fin (k + 1) → ℕ) w) := by
    intro k θ x w y
    rw [realize_substBound]
    refine iff_of_eq (congrArg (θ.Realize Empty.elim) (funext fun i => ?_))
    refine Fin.lastCases (by simp [sw]) (fun j => ?_) i
    exact Fin.lastCases (by simp [sw]) (fun l => by simp [sw]) j
  induction hφ with
  | @of_isOrderDelta0 k φ h =>
    refine ⟨φ.substBound fun i => &i.castSucc, h.substBound _, fun x => ?_⟩
    have h' : ∀ w : ℕ, (φ.substBound fun i => &i.castSucc).Realize Empty.elim (Fin.snoc x w) ↔
        φ.Realize Empty.elim x := fun w => by simp
    exact ⟨fun w w' _ hw => (h' w').2 ((h' w).1 hw), fun hx => ⟨0, (h' 0).2 hx⟩,
      fun ⟨w, hw⟩ => (h' w).1 hw⟩
  | @inf k φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨θ₁, hθ₁, h₁⟩ := ih₁
    obtain ⟨θ₂, hθ₂, h₂⟩ := ih₂
    refine ⟨θ₁ ⊓ θ₂, hθ₁.inf hθ₂, fun x => ⟨fun w w' hw h => ?_, ?_⟩⟩
    · rw [BoundedFormula.realize_inf] at h ⊢
      exact ⟨(h₁ x).1 hw h.1, (h₂ x).1 hw h.2⟩
    · simp only [BoundedFormula.realize_inf, (h₁ x).2, (h₂ x).2]
      exact ⟨fun ⟨⟨w₁, hw₁⟩, w₂, hw₂⟩ => ⟨max w₁ w₂, (h₁ x).1 (le_max_left _ _) hw₁,
        (h₂ x).1 (le_max_right _ _) hw₂⟩, fun ⟨w, hw₁, hw₂⟩ => ⟨⟨w, hw₁⟩, w, hw₂⟩⟩
  | @sup k φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨θ₁, hθ₁, h₁⟩ := ih₁
    obtain ⟨θ₂, hθ₂, h₂⟩ := ih₂
    refine ⟨θ₁ ⊔ θ₂, hθ₁.sup hθ₂, fun x => ⟨fun w w' hw h => ?_, ?_⟩⟩
    · rw [BoundedFormula.realize_sup] at h ⊢
      exact h.imp (fun h => (h₁ x).1 hw h) fun h => (h₂ x).1 hw h
    · simp only [BoundedFormula.realize_sup, (h₁ x).2, (h₂ x).2, exists_or]
  | @bdAllLe k t φ _ ih =>
    obtain ⟨θ, hθ, h⟩ := ih
    refine ⟨BoundedFormula.bdAllLe (t.relabel (Sum.map id Fin.castSucc)) (θ.substBound (sw k)),
      .bdAllLe _ (hθ.substBound _), fun x => ⟨fun w w' hw H => ?_, ?_⟩⟩
    · simp only [realize_bdAllLe, hrel, hsw] at H ⊢
      exact fun y hy => (h _).1 hw (H y hy)
    · simp only [realize_bdAllLe, hrel, hsw, fun y => (h (Fin.snoc x y)).2]
      constructor
      · intro H
        choose! f hf using H
        exact ⟨(Finset.Iic (t.realize (Sum.elim Empty.elim x))).sup f, fun y hy =>
          (h _).1 (Finset.le_sup (f := f) (Finset.mem_Iic.2 hy)) (hf y hy)⟩
      · exact fun ⟨w, hw⟩ y hy => ⟨w, hw y hy⟩
  | @bdExLe k t φ _ ih =>
    obtain ⟨θ, hθ, h⟩ := ih
    refine ⟨BoundedFormula.bdExLe (t.relabel (Sum.map id Fin.castSucc)) (θ.substBound (sw k)),
      .bdExLe _ (hθ.substBound _), fun x => ⟨fun w w' hw H => ?_, ?_⟩⟩
    · simp only [realize_bdExLe, hrel, hsw] at H ⊢
      obtain ⟨y, hy, H⟩ := H
      exact ⟨y, hy, (h _).1 hw H⟩
    · simp only [realize_bdExLe, hrel, hsw, fun y => (h (Fin.snoc x y)).2]
      exact ⟨fun ⟨y, hy, w, hw⟩ => ⟨w, y, hy, hw⟩, fun ⟨w, y, hy, hw⟩ => ⟨y, hy, w, hw⟩⟩
  | @ex k φ _ ih =>
    obtain ⟨θ, hθ, h⟩ := ih
    refine ⟨BoundedFormula.bdExLe &(Fin.last k) (θ.substBound (sw k)),
      .bdExLe _ (hθ.substBound _), fun x => ⟨fun w w' hw H => ?_, ?_⟩⟩
    · simp only [realize_bdExLe, hsw] at H ⊢
      obtain ⟨y, hy, H⟩ := H
      exact ⟨y, hy.trans (by simpa using hw), (h _).1 hw H⟩
    · simp only [BoundedFormula.realize_ex, realize_bdExLe, hsw, fun y => (h (Fin.snoc x y)).2]
      exact ⟨fun ⟨y, w, hw⟩ => ⟨max y w, y, by simp, (h _).1 (le_max_right _ _) hw⟩,
        fun ⟨w, y, _, hw⟩ => ⟨y, w, hw⟩⟩

section Models

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]

/-- A `Δ₀`-formula has the same value in `ℕ` and in a model of Peano arithmetic, for standard
arguments. -/
theorem realize_natCast_iff {k : ℕ} {φ : Lₐ.BoundedFormula Empty k} (hφ : φ.IsOrderDelta0)
    (x : Fin k → ℕ) :
    φ.Realize Empty.elim (fun i => (x i : M)) ↔ φ.Realize Empty.elim x := by
  rw [← realize_isOrderDelta0_standardEmbedding_iff (M := M) hφ Empty.elim x]
  refine iff_of_eq (congr_arg₂ φ.Realize (Subsingleton.elim _ _) (funext fun i => ?_))
  simp

end Models

/-- To show that Peano arithmetic proves `σ` it suffices to look at models with the algebraic and
order structure given by the language. -/
theorem peanoTheory_models {σ : Lₐ.Sentence}
    (h : ∀ (M : Type) [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
      [M ⊨ peanoTheory], M ⊨ σ) : peanoTheory ⊨ᵇ σ :=
  Theory.models_sentence_iff.2 fun M => h M

/-- **Rosser's separation.** If the sets `A₀` and `A₁` of natural numbers are defined by
`Σ₁`-formulas, then there is a formula `δ` such that Peano arithmetic proves `δ(m)` for `m` in
`A₀ \ A₁` and refutes `δ(m)` for `m` in `A₁ \ A₀`. -/
theorem exists_separating {φ₀ φ₁ : Lₐ.BoundedFormula Empty 1} (h₀ : φ₀.IsOrderSigma1)
    (h₁ : φ₁.IsOrderSigma1) :
    ∃ δ : Lₐ.BoundedFormula Empty 1, ∀ m : ℕ,
      (φ₀.Realize Empty.elim ![m] → ¬ φ₁.Realize Empty.elim ![m] →
        peanoTheory ⊨ᵇ substNumeral δ m) ∧
      (φ₁.Realize Empty.elim ![m] → ¬ φ₀.Realize Empty.elim ![m] →
        peanoTheory ⊨ᵇ ∼(substNumeral δ m)) := by
  obtain ⟨θ₀, hθ₀, H₀⟩ := exists_isOrderDelta0_monotone h₀
  obtain ⟨θ₁, hθ₁, H₁⟩ := exists_isOrderDelta0_monotone h₁
  let ψ : Lₐ.BoundedFormula Empty 2 :=
    θ₀ ⊓ BoundedFormula.bdAllLe &1 (∼(θ₁.substBound ![&0, &2]))
  have hψ : ψ.IsOrderDelta0 := hθ₀.inf (.bdAllLe _ (hθ₁.substBound _).not)
  refine ⟨∃' ψ, fun m => ⟨fun hm hm' => ?_, fun hm hm' => ?_⟩⟩
  · obtain ⟨p, hp⟩ := (H₀ _).2.1 hm
    refine peanoTheory_models fun M _ _ _ _ => ?_
    rw [realize_substNumeral_iff, BoundedFormula.realize_ex]
    refine ⟨(p : M), ?_⟩
    have := (realize_natCast_iff (M := M) hψ ![m, p]).2 (by
      rw [BoundedFormula.realize_inf, realize_bdAllLe]
      refine ⟨by rwa [fin_snoc_1] at hp, fun q _ hq => hm' ((H₁ _).2.2 ⟨q, ?_⟩)⟩
      rw [realize_subst2_M] at hq
      rwa [fin_snoc_1])
    convert this using 1
    funext i
    fin_cases i <;> rfl
  · obtain ⟨w, hw⟩ := (H₁ _).2.1 hm
    refine peanoTheory_models fun M _ _ _ _ => ?_
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
    rw [Sentence.realize_not, realize_substNumeral_iff, BoundedFormula.realize_ex]
    rintro ⟨p, hp⟩
    rw [fin_snoc_1, BoundedFormula.realize_inf, realize_bdAllLe] at hp
    rcases le_or_gt (w : M) p with hwp | hwp
    · refine hp.2 w hwp ?_
      rw [realize_subst2_M]
      have := (realize_natCast_iff (M := M) hθ₁ ![m, w]).2 (by rwa [fin_snoc_1] at hw)
      convert this using 1
      funext i
      fin_cases i <;> rfl
    · obtain ⟨k, rfl⟩ := mem_range_natCast_of_le_natCast hwp.le
      refine hm' ((H₀ _).2.2 ⟨k, ?_⟩)
      rw [fin_snoc_1, ← realize_natCast_iff (M := M) hθ₀]
      convert hp.1 using 1
      funext i
      fin_cases i <;> rfl

/-! ### An undecided instance -/

/-- The set of all `n` such that `f n` is the code of a theorem of `P` is defined by a
`Σ₁`-formula, for every primitive recursive `f`. -/
theorem exists_isOrderSigma1_provable (P : ArithTheoryPresentation) {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ φ : Lₐ.BoundedFormula Empty 1, φ.IsOrderSigma1 ∧
      ∀ n : ℕ, φ.Realize Empty.elim ![n] ↔ P.provFormula.Realize Empty.elim ![f n] := by
  obtain ⟨γ, hγ, h⟩ := exists_isOrderSigma1_graph_of_primrec hf
  refine ⟨∃' (γ ⊓ P.provFormula.substBound ![&1]),
    (hγ.inf (P.isOrderSigma1_provFormula.substBound _)).ex, fun n => ?_⟩
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, fin_snoc_1, h,
    realize_subst1_M, realize_bvar_M]
  exact ⟨fun ⟨y, hy, hy'⟩ => by rw [hy]; exact hy', fun h => ⟨f n, rfl, h⟩⟩

/-- The code of the negation of the sentence with the code `c`. For every sentence `σ`, the number
`negCode (encodeSentence σ)` is equal to `encodeSentence (∼σ)`, by definition. -/
def negCode (c : ℕ) : ℕ := Nat.pair 3 (Nat.pair c (Nat.pair 0 0))

theorem primrec_negCode : Primrec negCode :=
  Primrec₂.natPair.comp (Primrec.const 3)
    (Primrec₂.natPair.comp Primrec.id (Primrec.const (Nat.pair 0 0)))

/-- If `T + σ` does not prove `¬τ`, then `T + (σ ∧ τ)` is consistent. -/
theorem isSatisfiable_insert_inf {T : Lₐ.Theory} {σ τ : Lₐ.Sentence}
    (h : ¬ (insert σ T) ⊨ᵇ (∼τ : Lₐ.Sentence)) :
    (insert (σ ⊓ τ) T).IsSatisfiable := by
  rw [Theory.models_sentence_iff] at h
  push Not at h
  obtain ⟨M, hM⟩ := h
  rw [Sentence.realize_not, not_not] at hM
  have hM' : ∀ ρ ∈ insert σ T, M ⊨ ρ := fun ρ hρ => Theory.realize_sentence_of_mem _ hρ
  have : M ⊨ insert (σ ⊓ τ) T := by
    rw [Theory.model_iff]
    rintro ρ (rfl | hρ)
    · exact BoundedFormula.realize_inf.2 ⟨hM' σ (Set.mem_insert _ _), hM⟩
    · exact hM' ρ (Set.mem_insert_of_mem _ hρ)
  exact Theory.Model.isSatisfiable M

/-- There is a formula `δ(x)` such that every sentence `σ` that is consistent with Peano arithmetic
leaves some instance `δ(m)` undecided. -/
theorem exists_undecided : ∃ δ : Lₐ.BoundedFormula Empty 1, ∀ σ : Lₐ.Sentence,
    (insert σ peanoTheory).IsSatisfiable → ∃ m : ℕ,
      (insert (σ ⊓ substNumeral δ m) peanoTheory).IsSatisfiable ∧
        (insert (σ ⊓ ∼(substNumeral δ m)) peanoTheory).IsSatisfiable := by
  -- `δ` separates the formulas `ψ` with `PA ⊢ ¬ψ(⌜ψ⌝)` from those with `PA ⊢ ψ(⌜ψ⌝)`
  obtain ⟨A₀, hA₀, H₀⟩ :=
    exists_isOrderSigma1_provable peanoPresentation (primrec_negCode.comp primrec_diagSub)
  obtain ⟨A₁, hA₁, H₁⟩ := exists_isOrderSigma1_provable peanoPresentation primrec_diagSub
  obtain ⟨δ, hδ⟩ := exists_separating hA₀ hA₁
  refine ⟨δ, fun σ hσ => ?_⟩
  by_contra hcon
  push Not at hcon
  -- otherwise `PA + σ` decides all sentences `δ(m)`
  have hdec : ∀ m, insert σ peanoTheory ⊨ᵇ substNumeral δ m ∨
      insert σ peanoTheory ⊨ᵇ (∼(substNumeral δ m) : Lₐ.Sentence) := by
    intro m
    by_contra h
    push Not at h
    refine hcon m (isSatisfiable_insert_inf h.2) (isSatisfiable_insert_inf fun h' => h.1 ?_)
    rw [Theory.models_sentence_iff] at h' ⊢
    exact fun M => by simpa [Sentence.realize_not] using h' M
  have hcons : ∀ {T : Lₐ.Theory}, T.IsSatisfiable → ∀ τ : Lₐ.Sentence,
      T ⊨ᵇ τ → ¬ T ⊨ᵇ (∼τ : Lₐ.Sentence) := by
    rintro T ⟨M⟩ τ h h'
    exact (Sentence.realize_not M).1 (h'.realize_sentence M) (h.realize_sentence M)
  have hPA : (peanoTheory : Lₐ.Theory).IsSatisfiable := hσ.mono (Set.subset_insert _ _)
  have hmono : ∀ {τ : Lₐ.Sentence}, peanoTheory ⊨ᵇ τ → insert σ peanoTheory ⊨ᵇ τ := by
    intro τ h
    rw [Theory.models_sentence_iff]
    intro M
    have : M ⊨ (peanoTheory : Lₐ.Theory) :=
      Theory.Model.mono (T' := insert σ peanoTheory) inferInstance (Set.subset_insert _ _)
    exact h.realize_sentence M
  -- `ψ` separates the `m` such that `PA + σ` proves `δ(m)` from those such that it proves `¬δ(m)`
  let P := peanoPresentation.addSentence σ
  have hsub : Primrec fun m => subCode (encodeFormula1 δ) m :=
    primrec₂_subCode.comp (Primrec.const _) Primrec.id
  obtain ⟨C₀, hC₀, K₀⟩ := exists_isOrderSigma1_provable P (primrec_negCode.comp hsub)
  obtain ⟨C₁, hC₁, K₁⟩ := exists_isOrderSigma1_provable P hsub
  have K₀' : ∀ m, C₀.Realize Empty.elim ![m] ↔
      insert σ peanoTheory ⊨ᵇ (∼(substNumeral δ m) : Lₐ.Sentence) := fun m =>
    (K₀ m).trans (P.realize_provFormula_iff_models (∼(substNumeral δ m)))
  have K₁' : ∀ m, C₁.Realize Empty.elim ![m] ↔ insert σ peanoTheory ⊨ᵇ substNumeral δ m :=
    fun m => (K₁ m).trans (P.realize_provFormula_iff_models (substNumeral δ m))
  obtain ⟨ψ, hψ⟩ := exists_separating hC₁ hC₀
  let e := encodeFormula1 ψ
  have H₀' : A₀.Realize Empty.elim ![e] ↔
      peanoTheory ⊨ᵇ (∼(substNumeral ψ e) : Lₐ.Sentence) :=
    (H₀ e).trans (peanoPresentation.realize_provFormula_iff_models (∼(substNumeral ψ e)))
  have H₁' : A₁.Realize Empty.elim ![e] ↔ peanoTheory ⊨ᵇ substNumeral ψ e :=
    (H₁ e).trans (peanoPresentation.realize_provFormula_iff_models (substNumeral ψ e))
  rcases hdec e with h | h
  · -- `PA ⊢ ψ(e)`, hence `PA ⊢ ¬δ(e)`
    have h₁ := (hψ e).1 ((K₁' e).2 h) fun h' => hcons hσ _ h ((K₀' e).1 h')
    have h₂ := (hδ e).2 (H₁'.2 h₁) fun h' => hcons hPA _ h₁ (H₀'.1 h')
    exact hcons hσ _ h (hmono h₂)
  · -- `PA ⊢ ¬ψ(e)`, hence `PA ⊢ δ(e)`
    have h₁ := (hψ e).2 ((K₀' e).2 h) fun h' => hcons hσ _ ((K₁' e).1 h') h
    have h₂ := (hδ e).1 (H₀'.2 h₁) fun h' => hcons hPA _ (H₁'.1 h') h₁
    exact hcons hσ _ (hmono h₂) h

/-! ### A pattern outside a given countable set -/

/-- The sentence `δ(m)` if `D m` is true, and `¬δ(m)` otherwise. -/
def patternSentence (δ : Lₐ.BoundedFormula Empty 1) (D : ℕ → Bool) (m : ℕ) : Lₐ.Sentence :=
  bif D m then substNumeral δ m else ∼(substNumeral δ m)

/-- A structure satisfies the sentence number `m` of the pattern `D` if and only if `D m` is the
truth value of `δ(m)` in it. -/
theorem realize_patternSentence {δ : Lₐ.BoundedFormula Empty 1} {D : ℕ → Bool} {m : ℕ} {M : Type*}
    [Lₐ.Structure M] : M ⊨ patternSentence δ D m ↔ (M ⊨ substNumeral δ m ↔ D m = true) := by
  cases h : D m <;> simp [patternSentence, h, Sentence.realize_not]

/-- There is a formula `δ(x)` such that for every countable set `𝒟` of patterns some pattern `D`
outside `𝒟` is consistent: Peano arithmetic is consistent with all sentences `δ(m)` for `D m = true`
and `¬δ(m)` for `D m = false`. -/
theorem exists_pattern : ∃ δ : Lₐ.BoundedFormula Empty 1, ∀ 𝒟 : Set (ℕ → Bool), 𝒟.Countable →
    ∃ D ∉ 𝒟, (peanoTheory ∪ Set.range (patternSentence δ D)).IsSatisfiable := by
  obtain ⟨δ, hδ⟩ := exists_undecided
  refine ⟨δ, fun 𝒟 h𝒟 => ?_⟩
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.1 h𝒟
  -- one step: a stronger sentence that contradicts the pattern `D`
  have hstep : ∀ (σ : {σ : Lₐ.Sentence // (insert σ peanoTheory).IsSatisfiable}) (D : ℕ → Bool),
      ∃ σ' : {σ : Lₐ.Sentence // (insert σ peanoTheory).IsSatisfiable},
        ∀ (M : Type) [Lₐ.Structure M], M ⊨ σ'.1 → M ⊨ σ.1 ∧ ∃ m, ¬ M ⊨ patternSentence δ D m := by
    rintro ⟨σ, hσ⟩ D
    obtain ⟨m, h₁, h₂⟩ := hδ σ hσ
    cases hD : D m
    · refine ⟨⟨_, h₁⟩, fun M _ hM => ?_⟩
      obtain ⟨hM, hM'⟩ := BoundedFormula.realize_inf.1 hM
      refine ⟨hM, m, fun h => ?_⟩
      rw [realize_patternSentence, hD] at h
      exact absurd (h.1 hM') (by simp)
    · refine ⟨⟨_, h₂⟩, fun M _ hM => ?_⟩
      obtain ⟨hM, hM'⟩ := BoundedFormula.realize_inf.1 hM
      refine ⟨hM, m, fun h => ?_⟩
      rw [realize_patternSentence, hD] at h
      exact BoundedFormula.realize_not.1 hM' (h.2 rfl)
  choose next hnext using hstep
  have htop : (insert (⊤ : Lₐ.Sentence) peanoTheory).IsSatisfiable := by
    have : ℕ ⊨ insert (⊤ : Lₐ.Sentence) peanoTheory := by
      rw [Theory.model_iff]
      rintro ρ (rfl | hρ)
      · exact BoundedFormula.realize_top.2 trivial
      · exact Theory.realize_sentence_of_mem _ hρ
    exact Theory.Model.isSatisfiable ℕ
  let σ : ℕ → {σ : Lₐ.Sentence // (insert σ peanoTheory).IsSatisfiable} :=
    fun k => Nat.rec ⟨⊤, htop⟩ (fun k σ => next σ (f k)) k
  have hσ : ∀ k (M : Type) [Lₐ.Structure M], M ⊨ (σ (k + 1)).1 →
      M ⊨ (σ k).1 ∧ ∃ m, ¬ M ⊨ patternSentence δ (f k) m := fun k => hnext (σ k) (f k)
  have hanti : ∀ (M : Type) [Lₐ.Structure M] (j k : ℕ), j ≤ k → M ⊨ (σ k).1 → M ⊨ (σ j).1 := by
    intro M _ j k hjk
    induction hjk with
    | refl => exact id
    | step _ ih => exact fun h => ih (hσ _ M h).1
  -- all these sentences together are consistent
  have hsat : Theory.IsSatisfiable (⋃ k, (peanoTheory ∪ {τ | ∃ j ≤ k, τ = (σ j).1})) := by
    rw [Theory.isSatisfiable_directed_union_iff]
    · intro k
      obtain ⟨M⟩ := (σ k).2
      have hM : ∀ ρ ∈ insert (σ k).1 peanoTheory, M ⊨ ρ := fun ρ hρ =>
        Theory.realize_sentence_of_mem _ hρ
      have : M ⊨ peanoTheory ∪ {τ | ∃ j ≤ k, τ = (σ j).1} := by
        rw [Theory.model_iff]
        rintro ρ (hρ | ⟨j, hj, rfl⟩)
        · exact hM ρ (Set.mem_insert_of_mem _ hρ)
        · exact hanti M j k hj (hM _ (Set.mem_insert _ _))
      exact Theory.Model.isSatisfiable M
    · refine directed_of_isDirected_le fun j k hjk => Set.union_subset_union_right _ ?_
      exact fun τ ⟨i, hi, h⟩ => ⟨i, hi.trans hjk, h⟩
  obtain ⟨M⟩ := hsat
  have hM : ∀ ρ ∈ ⋃ k, (peanoTheory ∪ {τ | ∃ j ≤ k, τ = (σ j).1}), M ⊨ ρ := fun ρ hρ =>
    Theory.realize_sentence_of_mem _ hρ
  -- `D` is the pattern of a model
  classical
  let D : ℕ → Bool := fun m => decide (M ⊨ substNumeral δ m)
  have hD : ∀ m, M ⊨ patternSentence δ D m := fun m => realize_patternSentence.2 (by simp [D])
  refine ⟨D, fun hD' => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hf hD'
    obtain ⟨m, hm⟩ := (hσ k M (hM _ (Set.mem_iUnion.2 ⟨k + 1, .inr ⟨k + 1, le_rfl, rfl⟩⟩))).2
    exact hm (hk ▸ hD m)
  · have : M ⊨ peanoTheory ∪ Set.range (patternSentence δ D) := by
      rw [Theory.model_iff]
      rintro ρ (hρ | ⟨m, rfl⟩)
      · exact hM ρ (Set.mem_iUnion.2 ⟨0, .inl hρ⟩)
      · exact hD m
    exact Theory.Model.isSatisfiable M

/-! ### The theory -/

/-- For every countable set `Λ` of real numbers there are a real number `r ∉ Λ` and a consistent
theory `T'` that contains Peano arithmetic, such that in every model `N` of `T'` and for every
nonstandard element `B` of `N` some `y ≤ B` has the logarithm `r` to the base `B`. -/
theorem exists_theory_realizing (Λ : Set ℝ) (hΛ : Λ.Countable) :
    ∃ r ∉ Λ, ∃ T' : Lₐ.Theory, peanoTheory ⊆ T' ∧ T'.IsSatisfiable ∧
      ∀ (N : Type u) [Lₐ.Structure N] [N ⊨ T'] [N ⊨ peanoTheory],
        ∀ B : N, (∀ n : ℕ, (n : N) < B) → ∃ y ≤ B, IsLog B y r := by
  obtain ⟨δ, hδ⟩ := exists_pattern
  obtain ⟨D, hD, hsat⟩ := hδ (patternReal ⁻¹' Λ) (hΛ.preimage patternReal_injective)
  refine ⟨patternReal D, hD, _, Set.subset_union_left, hsat, fun N _ _ _ B hB => ?_⟩
  refine exists_isLog_patternReal (δ := δ) (fun m => ?_) hB
  rw [← realize_substNumeral_iff, ← realize_patternSentence]
  exact Theory.realize_sentence_of_mem (peanoTheory ∪ Set.range (patternSentence δ D))
    (.inr ⟨m, rfl⟩)

end P0092
