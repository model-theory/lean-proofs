module

public import Formalized.P0026.Numerals
public import Formalized.P0026.Truth
public import Formalized.Vendor.AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Soundness

/-!
# P0026: truth predicates that satisfy induction prove the consistency of `𝗣𝗔`

Let `M` be a model of `𝗣𝗔`, and let `𝓔` be a family of predicates on `M` that satisfies induction
(`IsInductiveFamily` in `Formalized.Common.PeanoInduction`). Suppose that `𝓔` contains, for every
`c` in `M`, a predicate that satisfies Tarski's clauses for the sentences of complexity at most `c`.
Then there is no proof of `⊥` from `𝗣𝗔` in the sense of `M` (`consistent_of_isTruthUpTo`).

Let `d` be a proof in the sense of `M`, and let `Tr` satisfy the clauses up to complexity `d`.

* The formulas in a derivation have smaller codes than the derivation, and the complexity of a
  formula is at most its code. So `Tr` satisfies the clauses for all formulas that occur in `d`.
* A sequent is a finite set of formulas, which is read as a disjunction. If its free variables are
  replaced by numerals, then `Tr` holds for one of its formulas. This is proved for all
  subderivations by an induction that `𝓔` admits (`IsTruthUpTo.of_proof`).
* The axioms of `𝗣𝗔⁻` are standard sentences. For a standard formula, `Tr` agrees with the
  satisfaction relation of `M` (`IsTruthUpTo.substNumerals_quote_iff`).
* The formula `K` in an instance of the induction scheme can be nonstandard. The predicate
  "`Tr` holds for the instance of `K` by the numeral of `a`" belongs to `𝓔`. So it satisfies
  induction, and `Tr` holds for the instance of the scheme (`IsTruthUpTo.of_mem_peano`).

The proofs that the rules of the calculus preserve truth are adapted from the proof of the
corresponding theorem for the calculus without cuts and without axioms in the module
`AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Soundness` of the library
AlphaCentauri (Apache License 2.0).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral substNumerals)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ### Coded formulas -/

section Syntax

variable {f n p q : M}

/-- The complexity of a formula is at most its code. -/
private lemma formulaComplexity_le_self (p : M) : formulaComplexity ℒₒᵣ p ≤ p := by
  by_cases hp : IsUFormula ℒₒᵣ p
  · induction hp using IsUFormula.ISigma1.sigma1_succ_induction with
    | definable => definability
    | rel k r v hr hv | nrel k r v hr hv => simp [hr, hv]
    | verum | falsum => simp
    | and p q hp hq ihp ihq | or p q hp hq ihp ihq =>
      simpa [hp, hq, succ_le_iff_lt] using ⟨ihp.trans_lt (by simp), ihq.trans_lt (by simp)⟩
    | all p hp ih | exs p hp ih =>
      simpa [hp, succ_le_iff_lt] using ih.trans_lt (by simp)
  · simp [formulaComplexity_not_uformula hp]

private lemma formulaComplexity_qqAlls (hp : IsUFormula ℒₒᵣ p) (k : M) :
    formulaComplexity ℒₒᵣ (qqAlls p k) = formulaComplexity ℒₒᵣ p + k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    rw [qqAlls_succ, formulaComplexity_all (isUFormula_qqAlls.mpr hp), ih, add_assoc]

private lemma formulaComplexity_imp (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    formulaComplexity ℒₒᵣ (imp ℒₒᵣ p q) =
      max (formulaComplexity ℒₒᵣ p) (formulaComplexity ℒₒᵣ q) + 1 := by
  rw [imp, formulaComplexity_or hp.neg hq, formulaComplexity_neg hp]

private lemma termShiftVec_termFvAssignVec {k v : M} (hv : IsUTermVec ℒₒᵣ k v)
    (h : ∀ i < k, termShift ℒₒᵣ (termFvAssign f v.[i]) = termFvAssign f v.[i]) :
    termShiftVec ℒₒᵣ k (termFvAssignVec k f v) = termFvAssignVec k f v := by
  apply nth_ext' k (by simp [hv.termFvAssignVec]) (by simp [hv])
  intro i hi
  rw [nth_termShiftVec hv.termFvAssignVec hi, nth_termFvAssignVec hv hi, h i hi]

private lemma termShift_termFvAssign {t : M} (ht : IsUTerm ℒₒᵣ t) :
    termShift ℒₒᵣ (termFvAssign f t) = termFvAssign f t := by
  induction ht using IsUTerm.induction 𝚺 with
  | definable => definability
  | bvar z => simp
  | fvar x => simp [Arithmetic.numeral_shift]
  | func k g v hg hv ih =>
    rw [termFvAssign_func hg hv, termShift_func hg hv.termFvAssignVec,
      termShiftVec_termFvAssignVec hv ih]

private lemma shift_fvAssign (hp : IsUFormula ℒₒᵣ p) :
    shift ℒₒᵣ (fvAssign f p) = fvAssign f p := by
  induction hp using IsUFormula.induction1' 𝚺 with
  | definable => definability
  | rel k R v hR hv | nrel k R v hR hv =>
    simp [hR, hv, hv.termFvAssignVec, termShiftVec_termFvAssignVec hv fun i hi ↦
      termShift_termFvAssign (hv.nth hi)]
  | verum | falsum => simp
  | and p q hp hq ihp ihq | or p q hp hq ihp ihq =>
    simp [hp, hq, hp.fvAssign, hq.fvAssign, ihp, ihq]
  | all p hp ih | exs p hp ih => simp [hp, hp.fvAssign, ih]

/-- If numerals are substituted for the free variables of a term, the result has no free
variables. -/
private lemma isClosedSemiterm_termFvAssign {t : M} (ht : IsSemiterm ℒₒᵣ n t) :
    (ℒₒᵣ).IsClosedSemiterm n (termFvAssign f t) :=
  .of_termShift_eq ht.termFvAssign (termShift_termFvAssign ht.isUTerm)

/-- If numerals are substituted for the free variables of a formula, the result has no free
variables. -/
private lemma isSemisentence_fvAssign (hp : IsSemiformula ℒₒᵣ n p) :
    (ℒₒᵣ).IsSemisentence n (fvAssign f p) :=
  .of_shift_eq hp.fvAssign (shift_fvAssign hp.isUFormula)

private lemma fvAssign_imp (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q) :
    fvAssign f (imp ℒₒᵣ p q) = imp ℒₒᵣ (fvAssign f p) (fvAssign f q) := by
  rw [imp, imp, fvAssign_or hp.neg hq, fvAssign_neg hp]

/-- Every sequence has the same entries as some nonempty sequence. -/
private lemma exists_forall_nth_eq_adjoin (f : M) : ∃ b g : M, ∀ i, f.[i] = (b ∷ g).[i] := by
  rcases adjoin_cases f with rfl | ⟨b, g, rfl⟩
  · use 0, 0
    intro i
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩ <;> simp
  · exact ⟨b, g, fun _ ↦ rfl⟩

end Syntax

/-! ### Tarski's clauses for formulas with free variables

The free variables `&i` of a formula `p` are replaced by the numerals of the entries `f.[i]`. The
resulting sentence is `fvAssign f p`. -/

namespace IsTruthUpTo

variable {c f p q : M} {Tr : M → Prop}

/-- The sentence `⊥` is not true. -/
lemma not_falsum (hTr : IsTruthUpTo c Tr) : ¬Tr ^⊥ := by
  have h : Tr (neg ℒₒᵣ ^⊤) ↔ ¬Tr ^⊤ := hTr.neg_iff (by simp) (by simp)
  rw [neg_verum] at h
  exact fun hf ↦ h.mp hf hTr.verum

/-- An implication is true if and only if its conclusion is true or its premise is not. -/
lemma imp_iff (hTr : IsTruthUpTo c Tr) {σ τ : M} (hσ : (ℒₒᵣ).IsSentence σ)
    (hτ : (ℒₒᵣ).IsSentence τ) (hc : formulaComplexity ℒₒᵣ (imp ℒₒᵣ σ τ) ≤ c) :
    Tr (imp ℒₒᵣ σ τ) ↔ (Tr σ → Tr τ) := by
  have hc' := hc
  rw [formulaComplexity_imp hσ.isSemiformula.isUFormula hτ.isSemiformula.isUFormula] at hc'
  rw [imp, hTr.or_iff (by simpa using hσ) hτ hc,
    hTr.neg_iff hσ ((le_max_left _ _).trans (le_self_add.trans hc')), imp_iff_not_or]

private lemma fvAssign_neg_iff (hTr : IsTruthUpTo c Tr) (hp : IsFormula ℒₒᵣ p)
    (hc : formulaComplexity ℒₒᵣ p ≤ c) :
    Tr (fvAssign f (neg ℒₒᵣ p)) ↔ ¬Tr (fvAssign f p) := by
  rw [fvAssign_neg hp.isUFormula, hTr.neg_iff (isSemisentence_fvAssign hp)
    (by rwa [formulaComplexity_fvAssign hp.isUFormula])]

private lemma fvAssign_and_iff (hTr : IsTruthUpTo c Tr) (h : IsFormula ℒₒᵣ (p ^⋏ q))
    (hc : formulaComplexity ℒₒᵣ (p ^⋏ q) ≤ c) :
    Tr (fvAssign f (p ^⋏ q)) ↔ Tr (fvAssign f p) ∧ Tr (fvAssign f q) := by
  obtain ⟨hp, hq⟩ := IsSemiformula.and.mp h
  have e : fvAssign f (p ^⋏ q) = _ := fvAssign_and hp.isUFormula hq.isUFormula
  rw [← formulaComplexity_fvAssign (f := f) h.isUFormula, e] at hc
  rw [e, hTr.and_iff (isSemisentence_fvAssign hp) (isSemisentence_fvAssign hq) hc]

private lemma fvAssign_or_iff (hTr : IsTruthUpTo c Tr) (h : IsFormula ℒₒᵣ (p ^⋎ q))
    (hc : formulaComplexity ℒₒᵣ (p ^⋎ q) ≤ c) :
    Tr (fvAssign f (p ^⋎ q)) ↔ Tr (fvAssign f p) ∨ Tr (fvAssign f q) := by
  obtain ⟨hp, hq⟩ := IsSemiformula.or.mp h
  have e : fvAssign f (p ^⋎ q) = _ := fvAssign_or hp.isUFormula hq.isUFormula
  rw [← formulaComplexity_fvAssign (f := f) h.isUFormula, e] at hc
  rw [e, hTr.or_iff (isSemisentence_fvAssign hp) (isSemisentence_fvAssign hq) hc]

private lemma fvAssign_all_iff (hTr : IsTruthUpTo c Tr) (h : IsFormula ℒₒᵣ (^∀ p))
    (hc : formulaComplexity ℒₒᵣ (^∀ p) ≤ c) :
    Tr (fvAssign f (^∀ p)) ↔ ∀ a, Tr (fvAssign (a ∷ f) (free ℒₒᵣ p)) := by
  have hp : IsSemiformula ℒₒᵣ 1 p := by simpa using h
  have e : fvAssign f (^∀ p) = _ := fvAssign_all hp.isUFormula
  rw [← formulaComplexity_fvAssign (f := f) h.isUFormula, e] at hc
  simp only [e, hTr.all_iff (isSemisentence_fvAssign hp) hc, fvAssign_free hp]

private lemma fvAssign_exs_iff (hTr : IsTruthUpTo c Tr) (h : IsFormula ℒₒᵣ (^∃ p))
    (hc : formulaComplexity ℒₒᵣ (^∃ p) ≤ c) :
    Tr (fvAssign f (^∃ p)) ↔ ∃ a, Tr (fvAssign (a ∷ f) (free ℒₒᵣ p)) := by
  have hp : IsSemiformula ℒₒᵣ 1 p := by simpa using h
  have e : fvAssign f (^∃ p) = _ := fvAssign_exs hp.isUFormula
  rw [← formulaComplexity_fvAssign (f := f) h.isUFormula, e] at hc
  simp only [e, hTr.exs_iff (isSemisentence_fvAssign hp) hc, fvAssign_free hp]

/-- An existential formula is true if its instance by some term `t` is true. The witness is the
value of `t`. -/
private lemma fvAssign_exs_of_substs1 (hTr : IsTruthUpTo c Tr) (h : IsFormula ℒₒᵣ (^∃ p))
    (hc : formulaComplexity ℒₒᵣ (^∃ p) ≤ c) {t : M} (ht : IsTerm ℒₒᵣ t)
    (hT : Tr (fvAssign f (substs1 ℒₒᵣ t p))) : Tr (fvAssign f (^∃ p)) := by
  have hp : IsSemiformula ℒₒᵣ 1 p := by simpa using h
  rw [hTr.fvAssign_exs_iff h hc]
  use termVal 0 (termFvAssign f t)
  rw [formulaComplexity_ex hp.isUFormula] at hc
  rw [fvAssign_substs1 ht hp] at hT
  rw [fvAssign_free hp]
  refine (hTr.substs1_congr (isSemisentence_fvAssign hp) ?_ (isClosedSemiterm_termFvAssign ht)
    (.numeral 0 _) (by simp)).mp hT
  rw [formulaComplexity_fvAssign hp.isUFormula]
  exact le_self_add.trans hc

end IsTruthUpTo

/-! ### Soundness of the calculus -/

section Soundness

variable {c : M} {Tr : M → Prop} {𝓔 : Set (M → Prop)}

/-- The predicate `Tr` holds for some formula of the sequent `s` after the free variables `&i` have
been replaced by the numerals of the entries `f.[i]`. -/
private def HasTrue (Tr : M → Prop) (s f : M) : Prop := ∃ p ∈ s, Tr (fvAssign f p)

/-- If the sequent `insert p s` contains a true formula and `s` does not, then `p` is true. -/
private lemma HasTrue.of_insert {s p f : M} (h : HasTrue Tr (insert p s) f)
    (hn : ¬HasTrue Tr s f) : Tr (fvAssign f p) := by
  obtain ⟨r, hr, hrT⟩ := h
  rcases mem_bitInsert_iff.mp hr with rfl | hr
  · exact hrT
  · exact absurd ⟨r, hr, hrT⟩ hn

private lemma hasTrue_mem₂ (h𝓔 : IsInductiveFamily 𝓔) (hE : Tr ∈ 𝓔) :
    (fun z : M ↦ HasTrue Tr (fstIdx (π₁ z)) (π₂ z)) ∈ 𝓔 := by
  have hA : 𝚺ᴬ₁-Relation fun z y : M ↦ ∃ p ∈ fstIdx (π₁ z), fvAssign (π₂ z) p = y := by
    definability
  exact IsInductiveFamily.congr (h𝓔.exs (A := fun z y : M ↦
    ∃ p ∈ fstIdx (π₁ z), fvAssign (π₂ z) p = y) (definable_of_hierarchy hA) hE) fun z ↦ by
      simp [HasTrue]

/-- The statement that is proved by induction on derivations belongs to the family `𝓔`. -/
private lemma hasTrue_mem (h𝓔 : IsInductiveFamily 𝓔) (hE : Tr ∈ 𝓔) (c : M)
    (T : ArithmeticTheory) [T.Presentation 𝚺 1] :
    (fun d : M ↦ d ≤ c → Derivation T d → ∀ f, HasTrue Tr (fstIdx d) f) ∈ 𝓔 := by
  have hc : 𝚺ᴬ₁-Predicate fun d : M ↦ d ≤ c := by definability
  have hd : 𝚫ᴬ₁-Predicate fun d : M ↦ Derivation T d := by definability
  have h₁ := h𝓔.all₂ (R := fun d f ↦ HasTrue Tr (fstIdx d) f) (hasTrue_mem₂ h𝓔 hE)
  have h₂ := h𝓔.imp (h𝓔.of_definable (definable_of_hierarchy hd)) h₁
  exact h𝓔.imp (h𝓔.of_definable (definable_of_hierarchy hc)) h₂

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1]

/-- Every sequent with a derivation of code at most `c` contains a true formula, for every
replacement of the free variables by numerals. The proof is an induction on the derivation. If the
conclusion of a rule contains no true formula, then the formulas that the premises add to it are
true. By Tarski's clauses the principal formula of the rule is also true, a contradiction. -/
private theorem hasTrue_of_derivation (h𝓔 : IsInductiveFamily 𝓔) (hE : Tr ∈ 𝓔)
    (hTr : IsTruthUpTo c Tr)
    (hT : ∀ p ≤ c, (ℒₒᵣ).IsSentence p → p ∈ T.axiomClass → Tr p) :
    ∀ d : M, d ≤ c → Derivation T d → ∀ f, HasTrue Tr (fstIdx d) f := by
  refine h𝓔.strong_induction (hasTrue_mem h𝓔 hE c T) fun d ih hdc hd f ↦ ?_
  have ih' : ∀ d₀ < d, ∀ s, DerivationOf T d₀ s → ∀ g, HasTrue Tr s g := by
    rintro d₀ hd₀ s ⟨rfl, hd₀'⟩ g
    exact ih d₀ hd₀ (hd₀.le.trans hdc) hd₀' g
  have hs := hd.isFormulaSet
  have hb : ∀ r ∈ fstIdx d, formulaComplexity ℒₒᵣ r ≤ c := fun r hr ↦
    (formulaComplexity_le_self r).trans <| (lt_of_mem hr).le.trans <|
      (fstIdx_le_self d).trans hdc
  by_contra hn
  rcases hd.case.2 with (⟨s, p, rfl, hp, hnp⟩ | ⟨s, rfl, hv⟩ |
    ⟨s, p, q, dp, dq, rfl, hpq, hdp, hdq⟩ | ⟨s, p, q, d₀, rfl, hpq, hd₀⟩ |
    ⟨s, p, d₀, rfl, hp, hd₀⟩ | ⟨s, p, t, d₀, rfl, hp, ht, hd₀⟩ |
    ⟨s, d₀, rfl, hsub, hd₀⟩ | ⟨s, d₀, rfl, rfl, hd₀⟩ | ⟨s, p, d₁, d₂, rfl, hd₁, hd₂⟩ |
    ⟨s, p, w, rfl, hp, hpS, hw⟩)
  all_goals simp only [fstIdx_axL, fstIdx_verumIntro, fstIdx_andIntro, fstIdx_orIntro,
    fstIdx_allIntro, fstIdx_exsIntro, fstIdx_wkRule, fstIdx_shiftRule, fstIdx_cutRule,
    fstIdx_axm] at hs hb hn
  · exact hn ⟨_, hnp, (hTr.fvAssign_neg_iff (hs p hp) (hb p hp)).mpr fun h ↦ hn ⟨p, hp, h⟩⟩
  · exact hn ⟨_, hv, by simpa using hTr.verum⟩
  · exact hn ⟨_, hpq, (hTr.fvAssign_and_iff (hs _ hpq) (hb _ hpq)).mpr
      ⟨(ih' dp (dp_lt_andIntro _ _ _ _ _) _ hdp f).of_insert hn,
        (ih' dq (dq_lt_andIntro _ _ _ _ _) _ hdq f).of_insert hn⟩⟩
  · exact hn ⟨_, hpq, (hTr.fvAssign_or_iff (hs _ hpq) (hb _ hpq)).mpr <|
      or_iff_not_imp_right.mpr fun hq ↦
        (ih' d₀ (d_lt_orIntro _ _ _ _) _ hd₀ f).of_insert fun h ↦ hq (h.of_insert hn)⟩
  · refine hn ⟨_, hp, (hTr.fvAssign_all_iff (hs _ hp) (hb _ hp)).mpr fun a ↦
      (ih' d₀ (s_lt_allIntro _ _ _) _ hd₀ (a ∷ f)).of_insert ?_⟩
    rintro ⟨_, hr, hrT⟩
    obtain ⟨q, hq, rfl⟩ := mem_setShift_iff.mp hr
    exact hn ⟨q, hq, by rwa [fvAssign_shift (hs q hq).isUFormula] at hrT⟩
  · exact hn ⟨_, hp, hTr.fvAssign_exs_of_substs1 (hs _ hp) (hb _ hp) ht
      ((ih' d₀ (d_lt_exsIntro _ _ _ _) _ hd₀ f).of_insert hn)⟩
  · obtain ⟨r, hr, hrT⟩ := ih' d₀ (d_lt_wkRule _ _) _ ⟨rfl, hd₀⟩ f
    exact hn ⟨r, hsub hr, hrT⟩
  · obtain ⟨b, g, hfg⟩ := exists_forall_nth_eq_adjoin f
    obtain ⟨r, hr, hrT⟩ := ih' d₀ (d_lt_shiftRule _ _) _ ⟨rfl, hd₀⟩ g
    refine hn ⟨_, shift_mem_setShift hr, ?_⟩
    rwa [fvAssign_congr hfg, fvAssign_shift (hd₀.isFormulaSet r hr).isUFormula]
  · have hp : IsFormula ℒₒᵣ p := by
      have h := hd₁.2.isFormulaSet
      rw [hd₁.1] at h
      exact h p (by simp)
    exact (hTr.fvAssign_neg_iff hp ((formulaComplexity_le_self p).trans <|
      (p_lt_cutRule _ _ _ _).le.trans hdc)).mp
        ((ih' d₂ (d₂_lt_cutRule _ _ _ _) _ hd₂ f).of_insert hn)
        ((ih' d₁ (d₁_lt_cutRule _ _ _ _) _ hd₁ f).of_insert hn)
  · refine hn ⟨p, hp, ?_⟩
    rw [fvAssign_eq_self hpS]
    exact hT p ((p_lt_axm _ _ _).le.trans hdc) hpS (Theory.mem_axiomClass_iff.mpr ⟨w, hw⟩)

/-- **Soundness.** Let `Tr` satisfy Tarski's clauses up to complexity `c`, and let it belong to a
family of predicates that satisfies induction. If `Tr` holds for the axioms of `T` with codes at
most `c`, then it holds for all sentences that have a proof from `T` with code at most `c`, in the
sense of the model. -/
theorem IsTruthUpTo.of_proof (h𝓔 : IsInductiveFamily 𝓔) (hE : Tr ∈ 𝓔) (hTr : IsTruthUpTo c Tr)
    (hT : ∀ p ≤ c, (ℒₒᵣ).IsSentence p → p ∈ T.axiomClass → Tr p) {d σ : M} (hdc : d ≤ c)
    (hσ : (ℒₒᵣ).IsSentence σ) (hd : Proof T d σ) : Tr σ := by
  obtain ⟨p, hp, hpT⟩ := hasTrue_of_derivation h𝓔 hE hTr hT d hdc hd.2 0
  rw [hd.1] at hp
  obtain rfl : p = σ := by simpa using hp
  rwa [fvAssign_eq_self hσ] at hpT

end Soundness

/-! ### Standard formulas and the axioms of `𝗣𝗔⁻` -/

section Standard

variable {c : M} {Tr : M → Prop} {k : ℕ}

private lemma isSentence_substNumerals_quote (σ : ArithmeticSemisentence k) (a : Fin k → M) :
    (ℒₒᵣ).IsSentence (substNumerals (⌜σ⌝ : M) a) :=
  isSentence_substNumerals a (Language.IsSemisentence.quote σ)

private lemma formulaComplexity_substNumerals_quote (σ : ArithmeticSemisentence k)
    (a : Fin k → M) :
    formulaComplexity ℒₒᵣ (substNumerals (⌜σ⌝ : M) a) = formulaComplexity ℒₒᵣ (⌜σ⌝ : M) :=
  fomulaComplexity_substs (Sentence.quote_isSemiformula σ) (isSemitermVec_numerals a)

private lemma boundedTrue_substNumerals_iff {σ : ArithmeticSemisentence k}
    (hσ : ℬ[<, ℒₒᵣ].Closure σ) (a : Fin k → M) :
    BoundedTrue (substNumerals (⌜σ⌝ : M) a) ↔ M ⊧/a σ := by
  have h := boundedTrue_subst_quote_iff (V := M) hσ (isSemitermVec_numerals a)
  have e : (fun i : Fin k ↦ termVal 0 (matrixToVec fun i ↦ numeral (a i)).[(i : M)]) = a := by
    funext i
    simp
  rwa [e] at h

namespace IsTruthUpTo

/-- Tarski's clauses for atomic sentences, in terms of the truth predicate for bounded formulas. -/
private lemma rel_iff (hTr : IsTruthUpTo c Tr) {k R v : M} (h : (ℒₒᵣ).IsSentence (^rel k R v)) :
    Tr (^rel k R v) ↔ BoundedTrue (^rel k R v) := by
  obtain ⟨hR, hv⟩ := IsSemiformula.rel.mp h.isSemiformula
  have hsh := h.shift_eq
  rw [shift_rel hR hv.isUTerm] at hsh
  have hsv : termShiftVec ℒₒᵣ k v = v := by simpa using hsh
  have hcl {i : M} (hi : i < k) : (ℒₒᵣ).IsClosedTerm v.[i] :=
    .of_termShift_eq (hv.nth hi) (by rw [← nth_termShiftVec hv.isUTerm hi, hsv])
  rcases Arithmetic.isRel_iff_LOR.mp hR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    obtain ⟨t, u, ht, hu, rfl⟩ := IsUTermVec.two_iff.mp hv.isUTerm <;>
    have ht' := hcl (i := 0) (by simp) <;>
    have hu' := hcl (i := 1) (by simp) <;>
    simp only [nth_adjoin_zero, nth_adjoin_one] at ht' hu'
  · exact (hTr.eq_iff ht' hu').trans (BoundedSatisfied.eq_iff ht hu).symm
  · exact (hTr.lt_iff ht' hu').trans (BoundedSatisfied.lt_iff ht hu).symm

private lemma substNumerals_quote_rel_iff (hTr : IsTruthUpTo c Tr) {l : ℕ} (r : (ℒₒᵣ).Rel l)
    (v : Fin l → ClosedSemiterm ℒₒᵣ k) (a : Fin k → M) :
    Tr (substNumerals (⌜(.rel r v : ArithmeticSemisentence k)⌝ : M) a) ↔
      M ⊧/a (.rel r v : ArithmeticSemisentence k) := by
  have hs := isSentence_substNumerals_quote (.rel r v) a
  obtain ⟨j, R, u, e⟩ : ∃ j R u : M,
      substNumerals (⌜(.rel r v : ArithmeticSemisentence k)⌝ : M) a = ^rel j R u := by
    have h := Sentence.quote_isUFormula (V := M) (.rel r v)
    rw [Sentence.quote_def, Semiformula.coe_rel, Semiformula.quote_rel] at h
    obtain ⟨hR, hv⟩ := IsUFormula.rel.mp h
    exact ⟨_, _, _, substs_rel hR hv⟩
  rw [e] at hs
  rw [e, hTr.rel_iff hs, ← e, boundedTrue_substNumerals_iff (by simp)]

/-- If `Tr` satisfies Tarski's clauses up to the complexity of a standard formula, then it agrees
with the satisfaction relation of the model for this formula. -/
theorem substNumerals_quote_iff (hTr : IsTruthUpTo c Tr) (σ : ArithmeticSemisentence k)
    (hσ : formulaComplexity ℒₒᵣ (⌜σ⌝ : M) ≤ c) (a : Fin k → M) :
    Tr (substNumerals (⌜σ⌝ : M) a) ↔ M ⊧/a σ := by
  induction σ using Semiformula.rec' with
  | hrel r v => exact hTr.substNumerals_quote_rel_iff r v a
  | hnrel r v =>
    have e : substNumerals (⌜(.nrel r v : ArithmeticSemisentence _)⌝ : M) a =
        neg ℒₒᵣ (substNumerals ⌜(.rel r v : ArithmeticSemisentence _)⌝ a) := by
      rw [substNumerals, substNumerals, ← substs_neg (Sentence.quote_isSemiformula _)
        (isSemitermVec_numerals a), ← quote_neg_sentence]
      rfl
    have hs := isSentence_substNumerals_quote (.rel r v) a
    have hc := hσ
    rw [← formulaComplexity_substNumerals_quote _ a, e,
      formulaComplexity_neg hs.isSemiformula.isUFormula] at hc
    rw [e, hTr.neg_iff hs hc, hTr.substNumerals_quote_rel_iff r v a]
    simp
  | hverum => simpa [substNumerals, Sentence.quote_verum] using hTr.verum
  | hfalsum => simpa [substNumerals, Sentence.quote_falsum] using hTr.not_falsum
  | hand φ ψ ihφ ihψ =>
    have e : substNumerals (⌜φ ⋏ ψ⌝ : M) a = substNumerals ⌜φ⌝ a ^⋏ substNumerals ⌜ψ⌝ a :=
      substs_and (Sentence.quote_isUFormula φ) (Sentence.quote_isUFormula ψ)
    have hc := hσ
    rw [← formulaComplexity_substNumerals_quote _ a, e] at hc
    rw [Sentence.quote_and, formulaComplexity_and (by simp) (by simp)] at hσ
    obtain ⟨hφ, hψ⟩ := max_le_iff.mp (le_self_add.trans hσ)
    rw [e, hTr.and_iff (isSentence_substNumerals_quote φ a) (isSentence_substNumerals_quote ψ a) hc,
      ihφ hφ, ihψ hψ]
    simp
  | hor φ ψ ihφ ihψ =>
    have e : substNumerals (⌜φ ⋎ ψ⌝ : M) a = substNumerals ⌜φ⌝ a ^⋎ substNumerals ⌜ψ⌝ a :=
      substs_or (Sentence.quote_isUFormula φ) (Sentence.quote_isUFormula ψ)
    have hc := hσ
    rw [← formulaComplexity_substNumerals_quote _ a, e] at hc
    rw [Sentence.quote_or, formulaComplexity_or (by simp) (by simp)] at hσ
    obtain ⟨hφ, hψ⟩ := max_le_iff.mp (le_self_add.trans hσ)
    rw [e, hTr.or_iff (isSentence_substNumerals_quote φ a) (isSentence_substNumerals_quote ψ a) hc,
      ihφ hφ, ihψ hψ]
    simp
  | hall φ ih =>
    have e : substNumerals (⌜∀¹ φ⌝ : M) a =
        ^∀ (subst ℒₒᵣ (qVec ℒₒᵣ (matrixToVec fun i ↦ numeral (a i))) ⌜φ⌝) := by
      rw [Sentence.quote_all]
      exact substs_all (Sentence.quote_isUFormula φ)
    have hs := isSentence_substNumerals_quote (∀¹ φ) a
    have hc := hσ
    rw [← formulaComplexity_substNumerals_quote _ a, e] at hc
    rw [Sentence.quote_all, formulaComplexity_all (by simp)] at hσ
    rw [e] at hs
    rw [e, hTr.all_iff (by simpa using hs) hc, FirstOrder.Semiformula.eval_all]
    exact forall_congr' fun x ↦ by
      rw [substs1_numeral_subst_qVec, ih (le_self_add.trans hσ)]
  | hexs φ ih =>
    have e : substNumerals (⌜∃¹ φ⌝ : M) a =
        ^∃ (subst ℒₒᵣ (qVec ℒₒᵣ (matrixToVec fun i ↦ numeral (a i))) ⌜φ⌝) := by
      rw [Sentence.quote_ex]
      exact substs_ex (Sentence.quote_isUFormula φ)
    have hs := isSentence_substNumerals_quote (∃¹ φ) a
    have hc := hσ
    rw [← formulaComplexity_substNumerals_quote _ a, e] at hc
    rw [Sentence.quote_ex, formulaComplexity_ex (by simp)] at hσ
    rw [e] at hs
    rw [e, hTr.exs_iff (by simpa using hs) hc, FirstOrder.Semiformula.eval_ex]
    exact exists_congr fun x ↦ by
      rw [substs1_numeral_subst_qVec, ih (le_self_add.trans hσ)]

/-- If `Tr` satisfies Tarski's clauses up to the complexity of a standard sentence, then it holds
for this sentence if and only if the sentence is true in the model. -/
theorem quote_iff (hTr : IsTruthUpTo c Tr) (σ : ArithmeticSentence)
    (hσ : formulaComplexity ℒₒᵣ (⌜σ⌝ : M) ≤ c) : Tr (⌜σ⌝ : M) ↔ M↓[ℒₒᵣ] ⊧ σ := by
  rw [← substNumerals_quote_of_isEmpty σ ![]]
  exact hTr.substNumerals_quote_iff σ hσ ![]

/-- The axioms of `𝗣𝗔⁻` are true, if `Tr` satisfies Tarski's clauses up to their codes. -/
theorem of_mem_peanoMinus (hTr : IsTruthUpTo c Tr) {p : M} (hpc : p ≤ c)
    (hp : p ∈ (𝗣𝗔⁻ : ArithmeticTheory).axiomClass) : Tr p := by
  obtain ⟨σ, hσ, rfl⟩ := (mem_peanoMinus_axiomClass_iff p).mp hp
  rw [hTr.quote_iff σ ((formulaComplexity_le_self _).trans hpc)]
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := mod_paMinus_of_ISigma (n := 1)
  exact Semantics.ModelsSet.models _ hσ

end IsTruthUpTo

end Standard

/-! ### Universal closures -/

section Closure

variable {c : M} {Tr : M → Prop} {f q : M}

/-- The formula `q` with its bound variables `#i` replaced by the numerals of the entries `f.[i]`,
for `i < len f`. -/
private noncomputable def instantiate (f q : M) : M :=
  fvAssign f (subst ℒₒᵣ (fvarVec (len f)) q)

private lemma formulaComplexity_instantiate (hq : (ℒₒᵣ).IsSemisentence (len f) q) :
    formulaComplexity ℒₒᵣ (instantiate f q) = formulaComplexity ℒₒᵣ q := by
  have hw := isSemitermVec_fvarVec (L := ℒₒᵣ) (len f) 0
  rw [instantiate, formulaComplexity_fvAssign (hq.isSemiformula.subst hw).isUFormula,
    fomulaComplexity_substs hq.isSemiformula hw]

private lemma adjoin_termShiftVec_fvarVec (n : M) :
    ^&0 ∷ termShiftVec ℒₒᵣ n (fvarVec n) = fvarVec (n + 1) := by
  have hv := (isSemitermVec_fvarVec (L := ℒₒᵣ) n 0).isUTerm
  apply nth_ext' (n + 1) (by simp [hv]) (by simp)
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [nth_fvarVec (n + 1) 0 (by simp)]; simp
  · have hi' : i < n := by simpa using hi
    rw [nth_fvarVec (n + 1) (i + 1) hi]; simp [nth_termShiftVec hv hi', nth_fvarVec n i hi']

private lemma free_subst_qVec_fvarVec {n : M} (hq : (ℒₒᵣ).IsSemisentence (n + 1) q) :
    free ℒₒᵣ (subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec n)) q) = subst ℒₒᵣ (fvarVec (n + 1)) q := by
  have hw := isSemitermVec_fvarVec (L := ℒₒᵣ) n 0
  rw [free, shift_substs hq.isSemiformula hw.qVec, hq.shift_eq, termShift_qVec hw,
    substs1_subst_qVec hw.termShiftVec hq.isSemiformula (by simp), adjoin_termShiftVec_fvarVec]

private lemma tr_instantiate_all_iff (hTr : IsTruthUpTo c Tr)
    (hq : (ℒₒᵣ).IsSemisentence (len f + 1) q) (hc : formulaComplexity ℒₒᵣ (^∀ q) ≤ c) :
    Tr (instantiate f (^∀ q)) ↔ ∀ a, Tr (instantiate (a ∷ f) q) := by
  have hX : IsSemiformula ℒₒᵣ 1 (subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec (len f))) q) := by
    simpa using hq.isSemiformula.subst (isSemitermVec_fvarVec (len f) 0).qVec
  have e : instantiate f (^∀ q) =
      ^∀ (fvAssign f (subst ℒₒᵣ (qVec ℒₒᵣ (fvarVec (len f))) q)) := by
    rw [instantiate, substs_all hq.isSemiformula.isUFormula, fvAssign_all hX.isUFormula]
  rw [← formulaComplexity_instantiate (f := f) (by simpa using hq), e] at hc
  rw [e, hTr.all_iff (isSemisentence_fvAssign hX) hc]
  refine forall_congr' fun a ↦ ?_
  rw [← fvAssign_free hX, free_subst_qVec_fvarVec hq, instantiate, len_adjoin]

/-- A universal closure is true if all its instances by numerals are true. The number `m` of the
quantifiers can be nonstandard. The proof is an induction on the number `j` of the quantifiers that
remain after the first `m - j` variables have been replaced by numerals. -/
private lemma tr_qqAlls {𝓔 : Set (M → Prop)} (h𝓔 : IsInductiveFamily 𝓔) (hE : Tr ∈ 𝓔)
    (hTr : IsTruthUpTo c Tr) {b m : M} (hb : (ℒₒᵣ).IsSemisentence m b)
    (hc : formulaComplexity ℒₒᵣ (qqAlls b m) ≤ c)
    (h : ∀ f, Tr (fvAssign f (subst ℒₒᵣ (fvarVec m) b))) : Tr (qqAlls b m) := by
  rw [formulaComplexity_qqAlls hb.isSemiformula.isUFormula] at hc
  have key : ∀ j y : M, (∃ f, len f + j = m ∧ y = instantiate f (qqAlls b j)) → Tr y := by
    have hA : 𝚺ᴬ₁-Relation fun j y : M ↦ ∃ f, len f + j = m ∧ y = instantiate f (qqAlls b j) := by
      unfold instantiate
      definability
    refine h𝓔.induction (h𝓔.all (A := fun j y : M ↦
      ∃ f, len f + j = m ∧ y = instantiate f (qqAlls b j)) (definable_of_hierarchy hA) hE) ?_ ?_
    · rintro _ ⟨f, hf, rfl⟩
      obtain rfl : len f = m := by simpa using hf
      simpa [instantiate] using h f
    · rintro j ih _ ⟨f, hf, rfl⟩
      have hf' : len f + 1 + j = m := by rw [← hf, add_assoc, add_comm 1 j]
      have hq : (ℒₒᵣ).IsSemisentence (len f + 1) (qqAlls b j) :=
        Language.IsSemisentence.qqAlls (by rwa [hf'])
      have hcj : formulaComplexity ℒₒᵣ (^∀ (qqAlls b j)) ≤ c := by
        rw [← qqAlls_succ, formulaComplexity_qqAlls hb.isSemiformula.isUFormula]
        refine le_trans ?_ hc
        gcongr
        rw [← hf]
        exact le_add_self
      rw [qqAlls_succ, tr_instantiate_all_iff hTr hq hcj]
      exact fun a ↦ ih _ ⟨a ∷ f, by simpa using hf', rfl⟩
  have hs : (ℒₒᵣ).IsSentence (qqAlls b m) := Language.IsSemisentence.qqAlls (by rwa [zero_add])
  have e : instantiate 0 (qqAlls b m) = qqAlls b m := by
    rw [instantiate, len_nil, fvarVec_zero, subst_eq_self hs.isSemiformula (by simp) (by simp),
      fvAssign_eq_self hs]
  simpa [e] using key m _ ⟨0, by simp, rfl⟩

end Closure

/-! ### The induction scheme -/

section InductionScheme

variable {c : M} {Tr : M → Prop} {f K : M}

private lemma isSemiterm_succ : IsSemiterm ℒₒᵣ 1 (^#0 ^+ numeral 1 : M) := by
  simp [Arithmetic.qqAdd]

private lemma isSemisentence_substs1 {n t : M} (hK : (ℒₒᵣ).IsSemisentence 1 K)
    (ht : (ℒₒᵣ).IsClosedSemiterm n t) : (ℒₒᵣ).IsSemisentence n (substs1 ℒₒᵣ t K) :=
  hK.subst (IsSemitermVec.singleton.mpr ht.isSemiterm)
    (by rw [termShiftVec_cons₁ ht.isSemiterm.isUTerm, ht.termShift_eq])

private lemma isClosedTerm_numeral_succ (a : M) :
    (ℒₒᵣ).IsClosedTerm (numeral a ^+ numeral 1 : M) := by
  have hv : IsSemitermVec ℒₒᵣ 2 0 (?[numeral a, numeral 1] : M) :=
    IsSemitermVec.doubleton.mpr ⟨Arithmetic.numeral_semiterm 0 a, Arithmetic.numeral_semiterm 0 1⟩
  refine .of_termShift_eq (IsSemiterm.func.mpr ⟨by simp, hv⟩) ?_
  rw [Arithmetic.qqAdd, termShift_func (by simp) hv.isUTerm,
    termShiftVec_cons₂ (Arithmetic.numeral_uterm a) (Arithmetic.numeral_uterm 1),
    Arithmetic.numeral_shift, Arithmetic.numeral_shift]

private lemma substs1_numeral_substs1_succ (hK : IsSemiformula ℒₒᵣ 1 K) (a : M) :
    substs1 ℒₒᵣ (numeral a) (substs1 ℒₒᵣ (^#0 ^+ numeral 1) K) =
      substs1 ℒₒᵣ (numeral a ^+ numeral 1) K := by
  have ha : IsSemitermVec ℒₒᵣ 1 0 (?[numeral a] : M) := by simp
  have hs : IsSemitermVec ℒₒᵣ 1 1 (?[^#0 ^+ numeral 1] : M) :=
    IsSemitermVec.singleton.mpr isSemiterm_succ
  have hv : IsSemitermVec ℒₒᵣ 2 1 (?[^#0, numeral 1] : M) :=
    IsSemitermVec.doubleton.mpr ⟨by simp, Arithmetic.numeral_semiterm 1 1⟩
  have e : termSubst ℒₒᵣ ?[numeral a] (^#0 ^+ numeral 1 : M) = numeral a ^+ numeral 1 := by
    rw [Arithmetic.qqAdd, termSubst_func (by simp) hv.isUTerm,
      termSubstVec_cons₂ (by simp) (Arithmetic.numeral_uterm 1), termSubst_bvar, nth_adjoin_zero,
      Arithmetic.numeral_substs ha]
    rfl
  rw [substs1, substs1, substs1, substs_substs hK ha hs,
    termSubstVec_cons₁ isSemiterm_succ.isUTerm, e]

/-- The code of the induction axiom for `K` is `K(0) → ∀ x (K(x) → K(x + 1)) → ∀ x K(x)`. -/
private lemma indBodyVal_eq (K : M) : indBodyVal K =
    imp ℒₒᵣ (substs1 ℒₒᵣ (numeral 0) K)
      (imp ℒₒᵣ (^∀ (imp ℒₒᵣ K (substs1 ℒₒᵣ (^#0 ^+ numeral 1) K))) (^∀ K)) := by
  rw [indBodyVal, coe_substCode_zero, coe_substCode_succ]
  simp [substs1]

private lemma fvAssign_indBodyVal (hK : IsSemiformula ℒₒᵣ 1 K) :
    fvAssign f (indBodyVal K) = indBodyVal (fvAssign f K) := by
  have h0 : IsSemiterm ℒₒᵣ 0 (numeral 0 : M) := by simp
  have hK' := hK.isUFormula
  have h₁ : IsUFormula ℒₒᵣ (substs1 ℒₒᵣ (numeral 0) K) := (hK.substs1 h0).isUFormula
  have h₂ : IsUFormula ℒₒᵣ (substs1 ℒₒᵣ (^#0 ^+ numeral 1) K) :=
    (hK.substs1 isSemiterm_succ).isUFormula
  have h₃ := IsUFormula.imp.mpr ⟨hK', h₂⟩
  have h₄ := IsUFormula.all.mpr h₃
  have h₅ := IsUFormula.all.mpr hK'
  rw [indBodyVal_eq, indBodyVal_eq, fvAssign_imp h₁ (IsUFormula.imp.mpr ⟨h₄, h₅⟩),
    fvAssign_imp h₄ h₅, fvAssign_all h₃, fvAssign_all hK', fvAssign_imp hK' h₂,
    fvAssign_substs1 h0 hK, fvAssign_substs1 isSemiterm_succ hK, termFvAssign_numeral,
    termFvAssign_eq_self (.of_termShift_eq isSemiterm_succ termShift_succ_bvar_zero)]

variable {𝓔 : Set (M → Prop)}

/-- The induction axiom for a formula `K` with one variable is true, because the predicate that
`Tr` holds for the instance of `K` by the numeral of `a` satisfies induction. -/
private lemma tr_indBodyVal (h𝓔 : IsInductiveFamily 𝓔) (hE : Tr ∈ 𝓔) (hTr : IsTruthUpTo c Tr)
    (hK : (ℒₒᵣ).IsSemisentence 1 K) (hc : formulaComplexity ℒₒᵣ (indBodyVal K) ≤ c) :
    Tr (indBodyVal K) := by
  have hKs : (ℒₒᵣ).IsSemisentence 1 (substs1 ℒₒᵣ (^#0 ^+ numeral 1) K) :=
    isSemisentence_substs1 hK (.of_termShift_eq isSemiterm_succ termShift_succ_bvar_zero)
  have hS := Language.IsSemisentence.imp_iff.mpr ⟨hK, hKs⟩
  have h0 := hK.substs1_numeral 0
  have hA : (ℒₒᵣ).IsSentence (^∀ K) := by simpa using hK
  have hAS : (ℒₒᵣ).IsSentence (^∀ (imp ℒₒᵣ K (substs1 ℒₒᵣ (^#0 ^+ numeral 1) K))) :=
    Language.IsSemisentence.all_iff.mpr (by rwa [zero_add])
  have hI := Language.IsSemisentence.imp_iff.mpr ⟨hAS, hA⟩
  have hP : (fun a : M ↦ Tr (substs1 ℒₒᵣ (numeral a) K)) ∈ 𝓔 := by
    have hf : 𝚺ᴬ₁-Function₁ fun a : M ↦ substs1 ℒₒᵣ (numeral a) K := by definability
    exact h𝓔.comp (definable_of_hierarchy hf) hE
  rw [indBodyVal_eq] at hc ⊢
  have hc₁ := hc
  rw [formulaComplexity_imp h0.isSemiformula.isUFormula hI.isSemiformula.isUFormula] at hc₁
  replace hc₁ := (le_max_right _ _).trans (le_self_add.trans hc₁)
  have hc₂ := hc₁
  rw [formulaComplexity_imp hAS.isSemiformula.isUFormula hA.isSemiformula.isUFormula] at hc₂
  obtain ⟨hc₃, hc₄⟩ := max_le_iff.mp (le_self_add.trans hc₂)
  rw [hTr.imp_iff h0 hI hc, hTr.imp_iff hAS hA hc₁, hTr.all_iff hS hc₃, hTr.all_iff hK hc₄]
  rw [formulaComplexity_all hS.isSemiformula.isUFormula] at hc₃
  rw [formulaComplexity_all hK.isSemiformula.isUFormula] at hc₄
  refine fun hzero hsucc ↦ h𝓔.induction hP hzero fun a ha ↦ ?_
  have ht := isClosedTerm_numeral_succ a
  have ha' : IsSemitermVec ℒₒᵣ 1 0 (?[numeral a] : M) := by simp
  have e : substs1 ℒₒᵣ (numeral a) (imp ℒₒᵣ K (substs1 ℒₒᵣ (^#0 ^+ numeral 1) K)) =
      imp ℒₒᵣ (substs1 ℒₒᵣ (numeral a) K) (substs1 ℒₒᵣ (numeral a ^+ numeral 1) K) := by
    rw [← substs1_numeral_substs1_succ hK.isSemiformula a]
    exact subst_imp ha' hK.isSemiformula hKs.isSemiformula
  have hs := hsucc a
  rw [e, hTr.imp_iff (hK.substs1_numeral a) (isSemisentence_substs1 hK ht)] at hs
  · refine (hTr.substs1_congr hK (le_self_add.trans hc₄) ht (.numeral 0 _) ?_).mp (hs ha)
    rw [termVal_add (Arithmetic.numeral_uterm a) (Arithmetic.numeral_uterm 1), termVal_numeral,
      termVal_numeral, termVal_numeral]
  · rw [← e, substs1, fomulaComplexity_substs hS.isSemiformula ha']
    exact le_self_add.trans hc₃

/-- The instances of the induction scheme are true. Such an instance is the universal closure of
an induction axiom, which can have parameters. -/
private lemma tr_of_inductionR (h𝓔 : IsInductiveFamily 𝓔) (hE : Tr ∈ 𝓔) (hTr : IsTruthUpTo c Tr)
    {p : M} (hpc : p ≤ c) (hpS : (ℒₒᵣ).IsSentence p) (hp : InductionR (fun _ ↦ True) p) :
    Tr p := by
  obtain ⟨b, K, rfl, hb, hK, -, e⟩ := hp
  have hbs : (ℒₒᵣ).IsSemisentence (bv ℒₒᵣ b) b :=
    ⟨hb.isSemiformula, by simpa [hb] using hpS.freeVariables_eq⟩
  have hc := (formulaComplexity_le_self _).trans hpc
  refine tr_qqAlls h𝓔 hE hTr hbs hc fun f ↦ ?_
  rw [e, fvAssign_indBodyVal hK]
  refine tr_indBodyVal h𝓔 hE hTr (isSemisentence_fvAssign hK) ?_
  have hw := isSemitermVec_fvarVec (L := ℒₒᵣ) (bv ℒₒᵣ b) 0
  rw [← fvAssign_indBodyVal hK, ← e,
    formulaComplexity_fvAssign (hb.isSemiformula.subst hw).isUFormula,
    fomulaComplexity_substs hb.isSemiformula hw]
  rw [formulaComplexity_qqAlls hb] at hc
  exact le_self_add.trans hc

/-- Every sentence that is an axiom of `𝗣𝗔` in the sense of the model is true, if `Tr` satisfies
Tarski's clauses up to its code and belongs to a family of predicates that satisfies induction. -/
theorem IsTruthUpTo.of_mem_peano (h𝓔 : IsInductiveFamily 𝓔) (hE : Tr ∈ 𝓔)
    (hTr : IsTruthUpTo c Tr) {p : M} (hpc : p ≤ c) (hpS : (ℒₒᵣ).IsSentence p)
    (hp : p ∈ (𝗣𝗔 : ArithmeticTheory).axiomClass) : Tr p := by
  rcases Peano.mem_axiomClass_iff.mp hp with hp | hp
  · exact hTr.of_mem_peanoMinus hpc hp
  · exact tr_of_inductionR h𝓔 hE hTr hpc hpS hp

end InductionScheme

/-! ### Consistency -/

/-- Let `𝓔` be a family of predicates on a model `M` of `𝗣𝗔` that satisfies induction. If for every
`c` in `M` some predicate in `𝓔` satisfies Tarski's clauses for the sentences of complexity at most
`c`, then `𝗣𝗔` is consistent in the sense of `M`. -/
theorem consistent_of_isTruthUpTo {𝓔 : Set (M → Prop)} (h𝓔 : IsInductiveFamily 𝓔)
    (h : ∀ c : M, ∃ Tr ∈ 𝓔, IsTruthUpTo c Tr) : (𝗣𝗔 : ArithmeticTheory).Consistent M := by
  rintro ⟨d, hd⟩
  obtain ⟨Tr, hE, hTr⟩ := h d
  have hfalse := hTr.of_proof h𝓔 hE (fun p hpc hpS hp ↦ hTr.of_mem_peano h𝓔 hE hpc hpS hp) le_rfl
    (Language.IsSentence.quote _) hd
  rw [Sentence.quote_falsum] at hfalse
  exact hTr.not_falsum hfalse

end P0026
