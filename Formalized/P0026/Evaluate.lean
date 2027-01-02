module

public import Formalized.P0026.Numerals
public import Formalized.P0026.SeqInd

/-!
# P0026: the predicates that a truth class evaluates

Let `T` be a full truth class on a model `M` of `𝗣𝗔`. If `ψ` is a formula of `M` with one free
variable, possibly of nonstandard length, then the elements `a` for which the sentence `ψ(a)`
belongs to `T` form a subset of `M`. We say that `T` evaluates this set. The file contains the
closure properties of these sets and two applications.

* `T` is right about standard formulas at arbitrary elements of `M`
  (`IsFullTruthClass.subst_quote_mem_iff`). This is an induction on the formula, outside of `M`.
  Therefore `T` evaluates every definable set: the parameters of the definition are replaced by
  their numerals (`IsFullTruthClass.exists_code`).
* The sets that `T` evaluates are closed under Boolean operations and under quantifiers that are
  restricted by a definable relation (`IsFullTruthClass.exs_and_mem_iff`,
  `IsFullTruthClass.all_or_mem_iff`). If `T` is correct for the disjunctions of frugal sentences,
  then they satisfy induction, because the sentences `ψ(0), ψ(1), …` form a definable sequence
  (`isInductiveFamily_evaluated`).
* The set of the frugal sentences in `T` is not definable in `M` (`not_definable_frugal`). This is
  Tarski's argument. If the set were definable, then so would be `T`, because every sentence has a
  frugal companion. So `T` would evaluate the set of all `x` such that `x(x)` does not belong to
  `T`. Let `ψ` be a formula of `M` for this set. Then `ψ(ψ)` belongs to `T` if and only if it does
  not belong to `T`.
* So a set does not extend to a full truth class if its frugal sentences are a definable set and it
  contains, for every frugal sentence `σ`, either `σ` or `¬σ` (`not_exists_extension_of_definable`).
  A partial truth class that is constructed from a completion `C` as in Enayat's paper contains all
  frugal sentences that belong to `C`, and `C` is definable. So it does not extend
  (`not_exists_extension`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral substNumerals)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {T Δ : Set M}

/-! ## Standard formulas -/

/-- A full truth class is right about standard formulas at arbitrary elements of `M`. Here
`substNumerals p a` is the substitution of the numerals of `a 0, …, a (k - 1)` in `p`. -/
theorem IsFullTruthClass.subst_quote_mem_iff (hT : IsFullTruthClass T) {k : ℕ}
    (σ : ArithmeticSemisentence k) (a : Fin k → M) :
    substNumerals (⌜σ⌝ : M) a ∈ T ↔ M ⊧/a σ := by
  have hs {k : ℕ} (σ : ArithmeticSemisentence k) (a : Fin k → M) :
      (ℒₒᵣ).IsSentence (substNumerals (⌜σ⌝ : M) a) :=
    isSentence_substNumerals a (by simp)
  have hrel {k k' : ℕ} (R : (ℒₒᵣ).Rel k') (w : Fin k' → ClosedSemiterm ℒₒᵣ k) (a : Fin k → M) :
      substNumerals (⌜(.rel R w : ArithmeticSemisentence k)⌝ : M) a ∈ T ↔
        M ⊧/a (.rel R w : ArithmeticSemisentence k) := by
    match k', R, w with
    | _, .eq, w =>
      rw [Matrix.fun_eq_vec_two (v := w)]
      change substNumerals (⌜w 0⌝ ^= ⌜w 1⌝) a ∈ T ↔ _
      rw [substNumerals, subst_qqEQ (by simp) (by simp), hT.eq_iff _ _
        (isClosedTerm_termSubst a _) (isClosedTerm_termSubst a _), termVal_termSubst_quote,
        termVal_termSubst_quote]
      simp
    | _, .lt, w =>
      rw [Matrix.fun_eq_vec_two (v := w)]
      change substNumerals (⌜w 0⌝ ^< ⌜w 1⌝) a ∈ T ↔ _
      rw [substNumerals, subst_qqLT (by simp) (by simp), hT.lt_iff _ _
        (isClosedTerm_termSubst a _) (isClosedTerm_termSubst a _), termVal_termSubst_quote,
        termVal_termSubst_quote]
      simp
  induction σ using Semiformula.rec' with
  | hrel R w => exact hrel R w a
  | hnrel R w =>
    have e : (⌜(.nrel R w : ArithmeticSemisentence _)⌝ : M) =
        neg ℒₒᵣ ⌜(.rel R w : ArithmeticSemisentence _)⌝ := quote_neg_sentence (.rel R w)
    rw [substNumerals, e, substs_neg (Sentence.quote_isSemiformula _) (isSemitermVec_numerals a)]
    refine (hT.neg_iff _ (hs (.rel R w) a)).trans ((not_congr (hrel R w a)).trans ?_)
    simp
  | hverum => simpa [substNumerals, Sentence.quote_verum] using hT.verum_mem
  | hfalsum => simpa [substNumerals, Sentence.quote_falsum] using hT.falsum_notMem
  | hand φ ψ ihφ ihψ =>
    rw [substNumerals, Sentence.quote_and, substs_and (by simp) (by simp)]
    exact (hT.and_iff _ _ (hs φ a) (hs ψ a)).trans (by simp [ihφ, ihψ])
  | hor φ ψ ihφ ihψ =>
    rw [substNumerals, Sentence.quote_or, substs_or (by simp) (by simp)]
    exact (hT.or_iff _ _ (hs φ a) (hs ψ a)).trans (by simp [ihφ, ihψ])
  | hall φ ih =>
    have h := hs (∀¹ φ) a
    rw [substNumerals, Sentence.quote_all, substs_all (by simp)] at h ⊢
    rw [hT.all_iff _ (by simpa using h)]
    simp [substs1_numeral_subst_qVec, ih]
  | hexs φ ih =>
    have h := hs (∃¹ φ) a
    rw [substNumerals, Sentence.quote_ex, substs_ex (by simp)] at h ⊢
    rw [hT.exs_iff _ (by simpa using h)]
    simp [substs1_numeral_subst_qVec, ih]

/-- A full truth class contains exactly those standard sentences that are true in `M`. -/
theorem IsFullTruthClass.quote_mem_iff (hT : IsFullTruthClass T) (σ : ArithmeticSentence) :
    (⌜σ⌝ : M) ∈ T ↔ M↓[ℒₒᵣ] ⊧ σ := by
  have h := hT.subst_quote_mem_iff σ ![]
  rw [substNumerals_quote_of_isEmpty] at h
  exact h.trans models_iff.symm

/-! ## Boolean operations and restricted quantifiers -/

/-- The clause for negation, for the instances of a formula with one variable. -/
lemma IsFullTruthClass.substs1_neg_iff (hT : IsFullTruthClass T) {p : M}
    (hp : (ℒₒᵣ).IsSemisentence 1 p) (a : M) :
    substs1 ℒₒᵣ (numeral a) (neg ℒₒᵣ p) ∈ T ↔ substs1 ℒₒᵣ (numeral a) p ∉ T := by
  rw [substs1, substs_neg hp.isSemiformula (m := 0) (by simp)]
  exact hT.neg_iff _ (hp.substs1_numeral a)

/-- The clause for conjunction, for the instances of formulas with one variable. -/
lemma IsFullTruthClass.substs1_and_iff (hT : IsFullTruthClass T) {p q : M}
    (hp : (ℒₒᵣ).IsSemisentence 1 p) (hq : (ℒₒᵣ).IsSemisentence 1 q) (a : M) :
    substs1 ℒₒᵣ (numeral a) (p ^⋏ q) ∈ T ↔
      substs1 ℒₒᵣ (numeral a) p ∈ T ∧ substs1 ℒₒᵣ (numeral a) q ∈ T := by
  rw [substs1, substs_and hp.isSemiformula.isUFormula hq.isSemiformula.isUFormula]
  exact hT.and_iff _ _ (hp.substs1_numeral a) (hq.substs1_numeral a)

/-- The clause for disjunction, for the instances of formulas with one variable. -/
lemma IsFullTruthClass.substs1_or_iff (hT : IsFullTruthClass T) {p q : M}
    (hp : (ℒₒᵣ).IsSemisentence 1 p) (hq : (ℒₒᵣ).IsSemisentence 1 q) (a : M) :
    substs1 ℒₒᵣ (numeral a) (p ^⋎ q) ∈ T ↔
      substs1 ℒₒᵣ (numeral a) p ∈ T ∨ substs1 ℒₒᵣ (numeral a) q ∈ T := by
  rw [substs1, substs_or hp.isSemiformula.isUFormula hq.isSemiformula.isUFormula]
  exact hT.or_iff _ _ (hp.substs1_numeral a) (hq.substs1_numeral a)

/-- A formula in the one variable `#0` is also a formula in the two variables `#0` and `#1`. -/
lemma isSemisentence_two_of_one {p : M} (hp : (ℒₒᵣ).IsSemisentence 1 p) :
    (ℒₒᵣ).IsSemisentence 2 p :=
  ⟨hp.isSemiformula.weaken (by simp [← one_add_one_eq_two]), hp.freeVariables_eq⟩

private lemma substs1_subst_qVec_numeral {A : M} (hA : IsSemiformula ℒₒᵣ 2 A) (a b : M) :
    substs1 ℒₒᵣ (numeral b) (subst ℒₒᵣ (qVec ℒₒᵣ ?[numeral a]) A) =
      subst ℒₒᵣ ?[numeral b, numeral a] A :=
  substs1_subst_qVec (j := 1) (by simp) (by simpa [one_add_one_eq_two] using hA) (by simp)

private lemma substs1_subst_qVec_numeral_one {ψ : M} (hψ : (ℒₒᵣ).IsSemisentence 1 ψ) (a b : M) :
    substs1 ℒₒᵣ (numeral b) (subst ℒₒᵣ (qVec ℒₒᵣ ?[numeral a]) ψ) =
      substs1 ℒₒᵣ (numeral b) ψ := by
  rw [substs1_subst_qVec_numeral (isSemisentence_two_of_one hψ).isSemiformula, substs1]
  exact subst_congr hψ.isSemiformula (k := 2) (k' := 1) (by simp) (by simp)
    (by simp [← one_add_one_eq_two]) le_rfl fun i hi ↦ by simp [show i = 0 by simpa using hi]

/-- Let `A(y, x)` and `ψ(y)` be formulas of `M`. The sentence `∃ y, A(y, a) ∧ ψ(y)` belongs to a
full truth class if and only if there is an element `b` such that `A(b, a)` and `ψ(b)` belong to it.
In the code, `y` is the variable `#0`, and `x` is the variable `#1` of `A`. -/
theorem IsFullTruthClass.exs_and_mem_iff (hT : IsFullTruthClass T) {A ψ : M}
    (hA : (ℒₒᵣ).IsSemisentence 2 A) (hψ : (ℒₒᵣ).IsSemisentence 1 ψ) (a : M) :
    substs1 ℒₒᵣ (numeral a) (^∃ (A ^⋏ ψ)) ∈ T ↔
      ∃ b : M, subst ℒₒᵣ ?[numeral b, numeral a] A ∈ T ∧ substs1 ℒₒᵣ (numeral b) ψ ∈ T := by
  have hA' := hA.isSemiformula.isUFormula
  have hψ' := hψ.isSemiformula.isUFormula
  have h : (ℒₒᵣ).IsSentence (substs1 ℒₒᵣ (numeral a) (^∃ (A ^⋏ ψ))) :=
    Language.IsSemisentence.substs1_numeral
      (by simp [hA, isSemisentence_two_of_one hψ, one_add_one_eq_two]) a
  rw [substs1, substs_ex (by simp [hA', hψ']), substs_and hA' hψ'] at h ⊢
  obtain ⟨hp, hq⟩ := Language.IsSemisentence.and_iff.mp (Language.IsSemisentence.exs_iff.mp h)
  rw [zero_add] at hp hq
  rw [hT.exs_iff _ (Language.IsSemisentence.and_iff.mpr ⟨hp, hq⟩)]
  refine exists_congr fun b ↦ ?_
  rw [hT.substs1_and_iff hp hq, substs1_subst_qVec_numeral hA.isSemiformula,
    substs1_subst_qVec_numeral_one hψ]

/-- Let `A(y, x)` and `ψ(y)` be formulas of `M`. The sentence `∀ y, ¬A(y, a) ∨ ψ(y)` belongs to a
full truth class if and only if, for every element `b` such that `A(b, a)` belongs to it, `ψ(b)`
belongs to it, too. -/
theorem IsFullTruthClass.all_or_mem_iff (hT : IsFullTruthClass T) {A ψ : M}
    (hA : (ℒₒᵣ).IsSemisentence 2 A) (hψ : (ℒₒᵣ).IsSemisentence 1 ψ) (a : M) :
    substs1 ℒₒᵣ (numeral a) (^∀ (neg ℒₒᵣ A ^⋎ ψ)) ∈ T ↔
      ∀ b : M, subst ℒₒᵣ ?[numeral b, numeral a] A ∈ T → substs1 ℒₒᵣ (numeral b) ψ ∈ T := by
  have hA' := hA.isSemiformula.isUFormula
  have hψ' := hψ.isSemiformula.isUFormula
  have hn : (ℒₒᵣ).IsSemisentence 1 (neg ℒₒᵣ ψ) := Language.IsSemisentence.neg_iff.mpr hψ
  have e : ^∀ (neg ℒₒᵣ A ^⋎ ψ) = neg ℒₒᵣ (^∃ (A ^⋏ neg ℒₒᵣ ψ)) := by
    rw [neg_ex (by simp [hA', hψ'.neg]), neg_and hA' hψ'.neg, hψ'.neg_neg]
  rw [e, hT.substs1_neg_iff (by simp [hA, isSemisentence_two_of_one hn, one_add_one_eq_two]),
    hT.exs_and_mem_iff hA hn]
  simp [hT.substs1_neg_iff hψ]

/-! ## Definable relations -/

section parameters

variable {k m : ℕ} (σ : ArithmeticSemisentence (k + m)) (b : Fin m → M)

variable (k) in
/-- The vector `(#0, …, #(k - 1), b 0, …, b (m - 1))`, with the numerals of the elements `b j`. -/
noncomputable def paramVec : M :=
  matrixToVec (Fin.append (fun i : Fin k ↦ (^#((i : ℕ) : M) : M)) fun j ↦ numeral (b j))

private lemma isSemitermVec_paramVec :
    IsSemitermVec ℒₒᵣ ((k + m : ℕ) : M) (k : M) (paramVec k b) := by
  refine IsSemitermVec.iff.mpr ⟨by simp [paramVec], fun i hi ↦ ?_⟩
  obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
  rw [paramVec, matrixToVec_nth]
  cases i using Fin.addCases <;> simp

private lemma termShiftVec_paramVec :
    termShiftVec ℒₒᵣ ((k + m : ℕ) : M) (paramVec k b) = paramVec k b := by
  have h := (isSemitermVec_paramVec (k := k) b).isUTerm
  apply nth_ext' ((k + m : ℕ) : M) (len_termShiftVec h) (by simp [paramVec])
  intro i hi
  obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
  rw [nth_termShiftVec h hi, paramVec, matrixToVec_nth]
  cases i using Fin.addCases <;> simp

private lemma termSubstVec_paramVec (a : Fin k → M) :
    termSubstVec ℒₒᵣ ((k + m : ℕ) : M) (matrixToVec fun i ↦ numeral (a i)) (paramVec k b) =
      matrixToVec fun i ↦ numeral (Fin.append a b i) := by
  have h := (isSemitermVec_paramVec (k := k) b).isUTerm
  apply nth_ext' ((k + m : ℕ) : M) (len_termSubstVec h) (by simp)
  intro i hi
  obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
  rw [nth_termSubstVec h hi, paramVec, matrixToVec_nth, matrixToVec_nth]
  cases i using Fin.addCases <;>
    simp [Arithmetic.numeral_substs (n := (k : M)) (m := 0) (isSemitermVec_numerals a)]

/-- If the numerals of `b 0, …, b (m - 1)` are substituted for the last `m` variables of a standard
formula in `k + m` variables, then the result is a formula of `M` in `k` variables. -/
lemma isSemisentence_subst_paramVec :
    (ℒₒᵣ).IsSemisentence (k : M) (subst ℒₒᵣ (paramVec k b) ⌜σ⌝) :=
  (Language.IsSemisentence.quote σ).subst (isSemitermVec_paramVec b) (termShiftVec_paramVec b)

/-- The numerals for the last `m` variables can be substituted before the other numerals or together
with them. -/
lemma substNumerals_subst_paramVec (a : Fin k → M) :
    substNumerals (subst ℒₒᵣ (paramVec k b) ⌜σ⌝) a = substNumerals ⌜σ⌝ (Fin.append a b) := by
  rw [substNumerals, substs_substs (Sentence.quote_isSemiformula σ) (isSemitermVec_numerals a)
    (isSemitermVec_paramVec b), termSubstVec_paramVec, substNumerals]

end parameters

/-- The finitely many parameters in a definition of a relation can be separated from the formula. -/
private lemma exists_params {k : ℕ} {R : (Fin k → M) → Prop} (hR : (ℒₒᵣ).Definable R) :
    ∃ (m : ℕ) (b : Fin m → M) (σ : ArithmeticSemisentence (k + m)),
      ∀ a, M ⊧/(Fin.append a b) σ ↔ R a := by
  classical
  have : Inhabited M := Classical.inhabited_of_nonempty'
  obtain ⟨φ, hφ⟩ := hR.definable
  let n := φ.fvarList.length
  have hn (x : M) : φ.idxOfFVar x < n + 1 := Nat.lt_succ_of_le List.idxOf_le_length
  refine ⟨n + 1, fun i ↦ φ.enumerateFVar i, Rew.bindParams ℒₒᵣ k (n + 1) ▹
    Rew.rewriteMap (fun x ↦ (⟨φ.idxOfFVar x, hn x⟩ : Fin (n + 1))) ▹ φ, fun a ↦ ?_⟩
  rw [Semiformula.eval_bindParams, Semiformula.eval_rewriteMap]
  simpa [Function.comp_def] using hφ a

/-- A full truth class evaluates every relation that is definable with parameters. The formula `ψ`
arises from the definition if the parameters are replaced by their numerals. -/
theorem IsFullTruthClass.exists_code (hT : IsFullTruthClass T) {k : ℕ} {R : (Fin k → M) → Prop}
    (hR : (ℒₒᵣ).Definable R) :
    ∃ ψ : M, (ℒₒᵣ).IsSemisentence (k : M) ψ ∧ ∀ a, substNumerals ψ a ∈ T ↔ R a := by
  obtain ⟨m, b, σ, hσ⟩ := exists_params hR
  exact ⟨subst ℒₒᵣ (paramVec k b) ⌜σ⌝, isSemisentence_subst_paramVec σ b, fun a ↦ by
    rw [substNumerals_subst_paramVec, hT.subst_quote_mem_iff, hσ]⟩

/-! ## Induction -/

/-- Let `T` be a full truth class that is correct for the disjunctions of frugal sentences. Then the
predicates that `T` evaluates satisfy induction. They contain the definable predicates, and they are
closed under Boolean operations and under quantifiers that are restricted by definable relations. -/
theorem isInductiveFamily_evaluated (hT : IsFullTruthClass T) (hD : DisjunctivelyCorrect T Δ)
    (hΔ : ∀ σ : M, Lf.IsSentence σ → σ ∈ Δ) : IsInductiveFamily (Evaluated T) where
  of_definable := by
    intro P hP
    obtain ⟨ψ, hψ, h⟩ := hT.exists_code hP
    exact ⟨ψ, by simpa using hψ, fun a ↦ by simpa [substNumerals_one] using h ![a]⟩
  not := by
    rintro P ⟨ψ, hψ, h⟩
    exact ⟨neg ℒₒᵣ ψ, Language.IsSemisentence.neg_iff.mpr hψ,
      fun a ↦ by rw [hT.substs1_neg_iff hψ, h]⟩
  and := by
    rintro P Q ⟨ψ, hψ, h⟩ ⟨χ, hχ, h'⟩
    exact ⟨ψ ^⋏ χ, Language.IsSemisentence.and_iff.mpr ⟨hψ, hχ⟩,
      fun a ↦ by rw [hT.substs1_and_iff hψ hχ, h, h']⟩
  exs := by
    rintro P A hA ⟨ψ, hψ, h⟩
    obtain ⟨α, hα, h'⟩ := hT.exists_code (k := 2) (R := fun v ↦ A (v 1) (v 0))
      (hA.retraction ![1, 0])
    have hα : (ℒₒᵣ).IsSemisentence 2 α := by simpa using hα
    refine ⟨^∃ (α ^⋏ ψ), by simp [hα, isSemisentence_two_of_one hψ, one_add_one_eq_two],
      fun a ↦ ?_⟩
    rw [hT.exs_and_mem_iff hα hψ]
    refine exists_congr fun b ↦ and_congr ?_ (h b)
    simpa [substNumerals_two] using h' ![b, a]
  induction := by
    rintro P ⟨ψ, hψ, h⟩ h0 hs x
    exact (h x).mp <| hT.induction hD hΔ (φ := fun i ↦ substs1 ℒₒᵣ (numeral i) ψ)
      (by definability) hψ.substs1_numeral ((h 0).mpr h0)
      (fun i hi ↦ (h (i + 1)).mpr (hs i ((h i).mp hi))) x

/-! ## Undefinability -/

/-- **The frugal sentences in a full truth class are not a definable set**, not even with
parameters. -/
theorem not_definable_frugal (hT : IsFullTruthClass T) :
    ¬ ℒₒᵣ-predicate[M] fun σ ↦ Lf.IsSentence σ ∧ σ ∈ T := by
  intro h
  let Q (x : M) : Prop :=
    ∃ τ, Sharp (substs1 ℒₒᵣ (numeral x) x) τ ∧ (Lf.IsSentence τ ∧ τ ∈ T)
  have hQ : ℒₒᵣ-predicate Q := by
    have h' : 𝚺ᴬ₁-Relation fun τ x : M ↦ Sharp (substs1 ℒₒᵣ (numeral x) x) τ := by definability
    exact ((definable_of_hierarchy h').and (h.retraction ![0])).exs
  obtain ⟨ψ, hψ, e⟩ := hT.exists_code hQ.not
  have hs : (ℒₒᵣ).IsSentence (substs1 ℒₒᵣ (numeral ψ) ψ) :=
    Language.IsSemisentence.substs1_numeral (by simpa using hψ) ψ
  have e' : substs1 ℒₒᵣ (numeral ψ) ψ ∈ T ↔ ¬Q ψ := by simpa [substNumerals_one] using e ![ψ]
  have hQT : Q ψ ↔ substs1 ℒₒᵣ (numeral ψ) ψ ∈ T := by
    constructor
    · rintro ⟨τ, hτ, -, hτT⟩
      exact (hτ.mem_iff hT).mp hτT
    · intro hmem
      obtain ⟨τ, hτ⟩ := exists_sharp hs
      exact ⟨τ, hτ, hτ.isSentence, (hτ.mem_iff hT).mpr hmem⟩
  rw [hQT] at e'
  exact iff_not_self e'

/-- Let `S` be a set such that the frugal sentences in `S` are a definable set and `S` contains, for
every frugal sentence, the sentence or its negation. Then no full truth class contains `S`. -/
theorem not_exists_extension_of_definable {S : Set M}
    (hS : ℒₒᵣ-predicate[M] fun σ ↦ Lf.IsSentence σ ∧ σ ∈ S)
    (hneg : ∀ σ : M, Lf.IsSentence σ → σ ∈ S ∨ neg ℒₒᵣ σ ∈ S) :
    ¬ ∃ T : Set M, IsFullTruthClass T ∧ S ⊆ T := by
  rintro ⟨T, hT, hsub⟩
  refine not_definable_frugal hT (hS.of_iff fun v ↦ and_congr_right fun h ↦ ⟨fun hσ ↦ ?_, @hsub _⟩)
  exact (hneg _ h).resolve_right fun h' ↦
    (hT.neg_iff _ (isSentence_of_frugal h)).mp (hsub h') hσ

/-- **Enayat's partial truth classes never extend to full ones.** This holds for every completion
`C`, for every isomorphism `f` onto its model, and for every set `F` of formulas that contains the
frugal formulas with finitely many free variables. -/
theorem not_exists_extension {T₀ : ArithmeticTheory} [T₀.Presentation 𝚺 1] [𝗘𝗤 ℒₒᵣ ⪯ T₀]
    (C : Completion T₀ M) (f : M ≃ₛ[ℒₒᵣ] C.Model) {F : Set M} (hF : FrugOmega M ⊆ F) :
    ¬ ∃ T : Set M, IsFullTruthClass T ∧ enayatClass C f F ⊆ T := by
  rintro ⟨T, hT, hsub⟩
  have key {σ : M} (h : Lf.IsSentence σ) (hσ : σ ∈ C) : σ ∈ T := by
    have h' := isSentence_of_frugal h
    refine hsub ⟨σ, hF ⟨h.isSemiformula, by simp [h.freeVariables_eq]⟩, 0, 0, rfl, by simp,
      by simp [h'.freeVariables_eq], h'.fvSubst_eq_self.symm, ?_⟩
    rwa [h'.fvSubst_eq_self]
  have h₁ : 𝚫ᴬ₁-Predicate (Lf.IsSentence : M → Prop) := by definability
  refine not_exists_extension_of_definable (S := {σ | Lf.IsSentence σ ∧ σ ∈ C}) ?_ (fun σ h ↦ ?_)
    ⟨T, hT, fun σ hσ ↦ key hσ.1 hσ.2⟩
  · exact ((definable_of_hierarchy h₁).and (definable_of_hierarchy C.definable)).of_iff
      fun v ↦ and_self_left
  · have hneg : Lf.IsSentence (neg ℒₒᵣ σ) := by
      rw [neg_eq_of_frugal h]
      exact Language.IsSemisentence.neg_iff.mpr h
    exact (C.complete σ (isSentence_of_frugal h).isSemiformula).imp (⟨h, ·⟩) (⟨hneg, ·⟩)

end P0026
