module

public import Formalized.P0026.Evaluate
public import Formalized.Vendor.AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Normalization

/-!
# P0026: truth predicates for sentences of nonstandard complexity

Let `T` be a full truth class on a model `M` of `𝗣𝗔` that is correct for the disjunctions of frugal
sentences. This file shows that for every `c` in `M`, also for nonstandard `c`, there is a predicate
that `T` evaluates and that satisfies Tarski's clauses for all sentences of complexity at most `c`
(`exists_isTruthUpTo`). Moreover, the value of this predicate does not change if a closed term in a
sentence is replaced by another closed term with the same value. The complexity of a formula is the
height of its tree. Atomic formulas and their negations have the complexity `0`.

The method is that of Section 3 of B. Wcisło and M. Łełyk, *Notes on bounded induction for the
compositional truth predicate*, Rev. Symb. Log. 10 (2017), 455–480, but the formulas are different.

* *The formulas.* By recursion in `M` we define formulas `Θ_n` of `M` with one free variable, for
  all `n` in `M` (`levelCode`). The formula `Θ_0(x)` says that `x` is a true bounded sentence. We
  only need this for atomic sentences. The formula `Θ_(n + 1)(x)` says that there is a move from `x`
  to a sentence `y` such that `Θ_n` holds for all parts of `y`. The parts of a conjunction are its
  members, and the parts of a universal sentence are the normal forms of its instances (`IsPart`).
  If `x` is a conjunction or a universal sentence, then we stay at `x`. If `x` is a disjunction or
  an existential sentence, then we choose a member or the normal form of an instance (`IsChoice`).
  If `z` is the choice, then we move to `z ∧ z`, whose only part is `z`. There is one exception to
  these rules: if the complexity of `x` is at most `n`, then we move to `x ∧ x` (`IsMove`).
* *The predicates.* Let `X n` be the set of all `x` such that the sentence `Θ_n(x)` belongs to `T`.
  By the exception, `X (n + 1)` and `X n` agree at every sentence `x` of complexity at most `n`. The
  sentences `Θ_n(x), Θ_(n + 1)(x), …` form a definable sequence, and so do their negations. So
  induction for sequences of sentences (`IsFullTruthClass.induction`) shows that `X (n + i)` and
  `X n` agree at `x` for all `i` in `M` (`exists_isTruthHierarchy`).
* *Tarski's clauses.* Let `x` be a sentence of complexity `k + 1 ≤ m`. Then `X m` and `X (k + 1)`
  agree at `x`. The rule for `X (k + 1)` leads from `x` to sentences of complexity at most `k`, and
  `X m` and `X k` agree at these. So the rule becomes a statement about `X m` alone
  (`IsTruthHierarchy.iff_isChoice_or_isPart`), and this gives the clauses for `∧`, `∨`, `∀` and `∃`.
  The clause for the negation follows from them by induction on the complexity
  (`IsTruthHierarchy.nf_neg_iff`). The induction is possible because the predicates that `T`
  evaluates satisfy induction (`isInductiveFamily_evaluated`).
* *Closed terms.* The normal form `nf x` of a formula `x` arises from `x` if every closed term is
  replaced by the numeral of its value. The predicate in the theorem says that `nf x` belongs to
  `X c`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral substNumerals numeralGraph)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {T Δ : Set M}

/-! ## Normal forms and instances -/

private lemma isSemiterm_numeral (x : M) : IsSemiterm ℒₒᵣ 0 (numeral x) := by simp

private lemma isSemitermVec_numeral (x : M) : IsSemitermVec ℒₒᵣ 1 0 (?[numeral x] : M) := by simp

/-- A formula and its normal form have the same complexity. -/
lemma formulaComplexity_nf {p : M} (hp : IsUFormula ℒₒᵣ p) :
    formulaComplexity ℒₒᵣ (nf p) = formulaComplexity ℒₒᵣ p := by
  induction hp using IsUFormula.ISigma1.sigma1_succ_induction with
  | definable => definability
  | rel k R v hR hv => simp [hR, hv, hv.termNfVec]
  | nrel k R v hR hv => simp [hR, hv, hv.termNfVec]
  | verum => simp
  | falsum => simp
  | and p q hp hq ihp ihq => simp [hp, hq, hp.nf, hq.nf, ihp, ihq]
  | or p q hp hq ihp ihq => simp [hp, hq, hp.nf, hq.nf, ihp, ihq]
  | all p hp ih => simp [hp, hp.nf, ih]
  | exs p hp ih => simp [hp, hp.nf, ih]

private lemma formulaComplexity_substs1 {q : M} (hq : IsSemiformula ℒₒᵣ 1 q) (x : M) :
    formulaComplexity ℒₒᵣ (substs1 ℒₒᵣ (numeral x) q) = formulaComplexity ℒₒᵣ q :=
  fomulaComplexity_substs1 hq (isSemiterm_numeral x)

private lemma formulaComplexity_nf_substs1 {q : M} (hq : IsSemiformula ℒₒᵣ 1 q) (x : M) :
    formulaComplexity ℒₒᵣ (nf (substs1 ℒₒᵣ (numeral x) q)) = formulaComplexity ℒₒᵣ q := by
  rw [formulaComplexity_nf (hq.substs1 (isSemiterm_numeral x)).isUFormula,
    formulaComplexity_substs1 hq]

private lemma nf_substs1_nf {q : M} (hq : IsSemiformula ℒₒᵣ 1 q) (x : M) :
    nf (substs1 ℒₒᵣ (numeral x) (nf q)) = nf (substs1 ℒₒᵣ (numeral x) q) :=
  (nf_subst (isSemitermVec_numeral x) (isSemitermVec_numeral x) (fun _ _ ↦ rfl) hq).symm

private lemma substs1_neg {q : M} (hq : IsSemiformula ℒₒᵣ 1 q) (x : M) :
    substs1 ℒₒᵣ (numeral x) (neg ℒₒᵣ q) = neg ℒₒᵣ (substs1 ℒₒᵣ (numeral x) q) :=
  substs_neg hq (isSemitermVec_numeral x)

private lemma nf_definable : ℒₒᵣ-function₁ (nf : M → M) := by
  have h : 𝚺ᴬ₁-Function₁ (nf : M → M) := by definability
  exact definable_of_hierarchy h

/-! ## Parts, choices and moves -/

/-- `z` is a part of `y`. The parts of a conjunction are its two members, and the parts of a
universal sentence are the normal forms of its instances. Other sentences have no parts. -/
def IsPart (y z : M) : Prop :=
  (∃ p q, y = p ^⋏ q ∧ (z = p ∨ z = q)) ∨ ∃ q x, y = ^∀ q ∧ z = nf (substs1 ℒₒᵣ (numeral x) q)

/-- `z` is a choice for `x`. The choices for a disjunction are its two members, and the choices for
an existential sentence are the normal forms of its instances. For other sentences there is no
choice. -/
def IsChoice (x z : M) : Prop :=
  (∃ p q, x = p ^⋎ q ∧ (z = p ∨ z = q)) ∨ ∃ q a, x = ^∃ q ∧ z = nf (substs1 ℒₒᵣ (numeral a) q)

/-- On the level `n` there is a move from `x` to `y`. If the complexity of `x` is at most `n`, then
the only move leads to `x ∧ x`. Otherwise there is a move to `z ∧ z` for every choice `z` for `x`,
and we may stay at `x` if it has a part. -/
def IsMove (n x y : M) : Prop :=
  (formulaComplexity ℒₒᵣ x ≤ n ∧ y = x ^⋏ x) ∨
    (n < formulaComplexity ℒₒᵣ x ∧
      ((∃ z, IsChoice x z ∧ y = z ^⋏ z) ∨ (y = x ∧ ∃ z, IsPart x z)))

instance IsPart.definable : 𝚺ᴬ₁-Relation (IsPart : M → M → Prop) := by
  unfold IsPart
  definability

instance IsChoice.definable : 𝚺ᴬ₁-Relation (IsChoice : M → M → Prop) := by
  unfold IsChoice
  definability

instance IsMove.definable : 𝚺ᴬ₁-Relation₃ (IsMove : M → M → M → Prop) := by
  unfold IsMove
  definability

section

variable {p q z : M}

@[simp] lemma isPart_and_iff : IsPart (p ^⋏ q) z ↔ z = p ∨ z = q := by
  simp [IsPart, qqAnd, qqAll]

@[simp] lemma isPart_all_iff : IsPart (^∀ q) z ↔ ∃ x, z = nf (substs1 ℒₒᵣ (numeral x) q) := by
  simp [IsPart, qqAnd, qqAll]

@[simp] lemma not_isPart_or : ¬IsPart (p ^⋎ q) z := by
  simp [IsPart, qqAnd, qqAll, qqOr]

@[simp] lemma not_isPart_exs : ¬IsPart (^∃ q) z := by
  simp [IsPart, qqAnd, qqAll, qqExs]

@[simp] lemma isChoice_or_iff : IsChoice (p ^⋎ q) z ↔ z = p ∨ z = q := by
  simp [IsChoice, qqOr, qqExs]

@[simp] lemma isChoice_exs_iff :
    IsChoice (^∃ q) z ↔ ∃ x, z = nf (substs1 ℒₒᵣ (numeral x) q) := by
  simp [IsChoice, qqOr, qqExs]

@[simp] lemma not_isChoice_and : ¬IsChoice (p ^⋏ q) z := by
  simp [IsChoice, qqAnd, qqOr, qqExs]

@[simp] lemma not_isChoice_all : ¬IsChoice (^∀ q) z := by
  simp [IsChoice, qqAll, qqOr, qqExs]

end

/-! ## The formulas for the levels -/

namespace Levels

/-- The formulas for the recursion that defines `levelCode`. -/
noncomputable def blueprint : PR.Blueprint 3 where
  zero := .mkSigma “y a₀ a b. y = a₀”
  succ := .mkSigma “y ih n a₀ a b.
    ∃ m, !numeralGraph m n ∧ ∃ z₀, !qqBvarDef z₀ 0 ∧ ∃ z₁, !qqBvarDef z₁ 1 ∧
    ∃ w₁, !adjoinDef w₁ m 0 ∧ ∃ w₂, !adjoinDef w₂ z₁ w₁ ∧ ∃ w, !adjoinDef w z₀ w₂ ∧
    ∃ e, !(substsGraph ℒₒᵣ) e w a ∧ ∃ b', !(negGraph ℒₒᵣ) b' b ∧ ∃ q₁, !qqOrDef q₁ b' ih ∧
    ∃ q₂, !qqAllDef q₂ q₁ ∧ ∃ q₃, !qqAndDef q₃ e q₂ ∧ !qqExsDef y q₃”

/-- The functions for the recursion that defines `levelCode`. -/
noncomputable def construction : PR.Construction M blueprint where
  zero v := v 0
  succ v n ih := ^∃ (subst ℒₒᵣ ?[^#0, ^#1, numeral n] (v 1) ^⋏ ^∀ (neg ℒₒᵣ (v 2) ^⋎ ih))
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

end Levels

/-- The formulas `Θ_n` of `M`, by recursion on `n` in `M`. The formula `Θ_0` is `A₀`, and
`Θ_(n + 1)(x)` is `∃ y (A(y, x, n) ∧ ∀ z (B(z, y) → Θ_n(z)))`. In the application, `A₀(x)` says that
`x` is a true bounded sentence, `A(y, x, n)` that there is a move from `x` to `y` on the level `n`,
and `B(z, y)` that `z` is a part of `y`. -/
noncomputable def levelCode (A₀ A B n : M) : M := Levels.construction.result ![A₀, A, B] n

section

variable {A₀ A B : M}

@[simp] lemma levelCode_zero : levelCode A₀ A B 0 = A₀ := by
  simp [levelCode, Levels.construction]

@[simp] lemma levelCode_succ (n : M) : levelCode A₀ A B (n + 1) =
    ^∃ (subst ℒₒᵣ ?[^#0, ^#1, numeral n] A ^⋏ ^∀ (neg ℒₒᵣ B ^⋎ levelCode A₀ A B n)) := by
  simp [levelCode, Levels.construction]

instance levelCode_definable (A₀ A B : M) : 𝚺ᴬ₁-Function₁ (levelCode A₀ A B) := by
  simpa using! Bounding.HierarchySymbol.DefinableFunction.retractiont (n := 1)
    Levels.construction.result_definable ![#0, &A₀, &A, &B]

instance levelCode_definable' (A₀ A B : M) : 𝚺ᴬ_[0 + 1]-Function₁ (levelCode A₀ A B) :=
  levelCode_definable A₀ A B

private lemma isSemisentence_weaken {n m p : M} (h : (ℒₒᵣ).IsSemisentence n p) (hnm : n ≤ m) :
    (ℒₒᵣ).IsSemisentence m p := ⟨h.isSemiformula.weaken hnm, h.freeVariables_eq⟩

private lemma isSemitermVec_move (n : M) :
    IsSemitermVec ℒₒᵣ 3 2 (?[^#0, ^#1, numeral n] : M) := by
  simp

private lemma isSemisentence_move (hA : (ℒₒᵣ).IsSemisentence 3 A) (n : M) :
    (ℒₒᵣ).IsSemisentence 2 (subst ℒₒᵣ (?[^#0, ^#1, numeral n] : M) A) :=
  hA.subst (isSemitermVec_move n) (by simp [Arithmetic.numeral_shift])

variable (hA₀ : (ℒₒᵣ).IsSemisentence 1 A₀) (hA : (ℒₒᵣ).IsSemisentence 3 A)
  (hB : (ℒₒᵣ).IsSemisentence 2 B)

include hA₀ hA hB

lemma isSemisentence_levelCode (n : M) : (ℒₒᵣ).IsSemisentence 1 (levelCode A₀ A B n) := by
  induction n using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simpa using hA₀
  | succ n ih =>
    have h₂₃ : (2 : M) ≤ 2 + 1 := by simp
    have h₁₃ : (1 : M) ≤ 2 + 1 := by simp
    simp [one_add_one_eq_two, isSemisentence_move hA n, isSemisentence_weaken hB h₂₃,
      isSemisentence_weaken ih h₁₃]

/-- A full truth class treats the formula `Θ_(n + 1)` as its shape suggests. -/
lemma levelCode_succ_mem_iff (hT : IsFullTruthClass T) (n x : M) :
    substs1 ℒₒᵣ (numeral x) (levelCode A₀ A B (n + 1)) ∈ T ↔
      ∃ y, subst ℒₒᵣ (?[numeral y, numeral x, numeral n] : M) A ∈ T ∧
        ∀ z, subst ℒₒᵣ (?[numeral z, numeral y] : M) B ∈ T →
          substs1 ℒₒᵣ (numeral z) (levelCode A₀ A B n) ∈ T := by
  have hθ := isSemisentence_levelCode hA₀ hA hB n
  have hθ' : (ℒₒᵣ).IsSemisentence 1 (^∀ (neg ℒₒᵣ B ^⋎ levelCode A₀ A B n)) := by
    simp [one_add_one_eq_two, hB, isSemisentence_weaken hθ one_le_two]
  rw [levelCode_succ, hT.exs_and_mem_iff (isSemisentence_move hA n) hθ']
  refine exists_congr fun y ↦ and_congr ?_ (hT.all_or_mem_iff hB hθ y)
  have hw : IsSemitermVec ℒₒᵣ 2 0 (?[numeral y, numeral x] : M) := by simp
  rw [substs_substs hA.isSemiformula hw (isSemitermVec_move n), termSubstVec_cons₃ (by simp)
    (by simp) (by simp), termSubst_bvar, termSubst_bvar, Arithmetic.numeral_substs hw]
  simp

end

/-! ## The predicates for the levels -/

/-- A family of predicates `X n`, for `n` in `M`, which are all evaluated by `T`. The predicate
`X 0` is the truth of bounded sentences. The statement `X (n + 1) x` says that on the level `n`
there is a move from `x` to a `y` such that `X n` holds for all parts of `y`. If the complexity of
`x` is at most `n`, then `X n` and all later predicates agree at `x`. -/
structure IsTruthHierarchy (T : Set M) (X : M → M → Prop) : Prop where
  evaluated (n : M) : X n ∈ Evaluated T
  zero_iff (x : M) : X 0 x ↔ BoundedSatisfied 0 x
  succ_iff (n x : M) : X (n + 1) x ↔ ∃ y, IsMove n x y ∧ ∀ z, IsPart y z → X n z
  stable {n x : M} : formulaComplexity ℒₒᵣ x ≤ n → ∀ i, (X (n + i) x ↔ X n x)

/-- The predicates that belong to the formulas `Θ_n` have the properties in `IsTruthHierarchy`. The
stability is proved by induction for the sequences `Θ_(n + i)(x)` and `¬Θ_(n + i)(x)`. -/
theorem exists_isTruthHierarchy (hT : IsFullTruthClass T) (hD : DisjunctivelyCorrect T Δ)
    (hΔ : ∀ σ : M, Lf.IsSentence σ → σ ∈ Δ) : ∃ X : M → M → Prop, IsTruthHierarchy T X := by
  obtain ⟨A₀, hA₀, eA₀⟩ := hT.exists_code (k := 1) (R := fun v ↦ BoundedSatisfied 0 (v 0))
    (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  obtain ⟨A, hA, eA⟩ := hT.exists_code (k := 3) (R := fun v ↦ IsMove (v 2) (v 1) (v 0))
    (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  obtain ⟨B, hB, eB⟩ := hT.exists_code (k := 2) (R := fun v ↦ IsPart (v 1) (v 0))
    (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  replace hA₀ : (ℒₒᵣ).IsSemisentence 1 A₀ := by simpa using hA₀
  replace hA : (ℒₒᵣ).IsSemisentence 3 A := by simpa using hA
  replace hB : (ℒₒᵣ).IsSemisentence 2 B := by simpa using hB
  let X (n x : M) : Prop := substs1 ℒₒᵣ (numeral x) (levelCode A₀ A B n) ∈ T
  have hsucc (n x : M) : X (n + 1) x ↔ ∃ y, IsMove n x y ∧ ∀ z, IsPart y z → X n z := by
    refine (levelCode_succ_mem_iff hA₀ hA hB hT n x).trans
      (exists_congr fun y ↦ and_congr ?_ (forall_congr' fun z ↦ imp_congr ?_ Iff.rfl))
    · simpa [substNumerals_three] using eA ![y, x, n]
    · simpa [substNumerals_two] using eB ![z, y]
  have hsent (n x : M) : (ℒₒᵣ).IsSentence (substs1 ℒₒᵣ (numeral x) (levelCode A₀ A B n)) :=
    (isSemisentence_levelCode hA₀ hA hB n).substs1_numeral x
  refine ⟨X, fun n ↦ ⟨_, isSemisentence_levelCode hA₀ hA hB n, fun _ ↦ Iff.rfl⟩,
    fun x ↦ by simpa [X, substNumerals_one] using eA₀ ![x], hsucc, fun {n x} h ↦ ?_⟩
  have hstep (i : M) : X (n + (i + 1)) x ↔ X (n + i) x := by
    have hi : formulaComplexity ℒₒᵣ x ≤ n + i := h.trans le_self_add
    rw [← add_assoc, hsucc]
    simp [IsMove, hi, not_lt.mpr hi]
  by_cases h0 : X n x
  · have := hT.induction hD hΔ
      (φ := fun i ↦ substs1 ℒₒᵣ (numeral x) (levelCode A₀ A B (n + i)))
      (by definability) (fun i ↦ hsent _ x) (by simpa using h0) fun i hi ↦ (hstep i).mpr hi
    exact fun i ↦ iff_of_true (this i) h0
  · have := hT.induction hD hΔ
      (φ := fun i ↦ neg ℒₒᵣ (substs1 ℒₒᵣ (numeral x) (levelCode A₀ A B (n + i))))
      (by definability) (fun i ↦ Language.IsSemisentence.neg_iff.mpr (hsent _ x))
      ((hT.neg_iff _ (hsent _ x)).mpr (by simpa using h0))
      fun i hi ↦ (hT.neg_iff _ (hsent _ x)).mpr fun hi' ↦
        (hT.neg_iff _ (hsent _ x)).mp hi ((hstep i).mp hi')
    exact fun i ↦ iff_of_false ((hT.neg_iff _ (hsent _ x)).mp (this i)) h0

/-! ## Tarski's clauses -/

namespace IsTruthHierarchy

variable {X : M → M → Prop} (hX : IsTruthHierarchy T X) {m n p q x : M}

include hX

lemma iff_of_le (h : formulaComplexity ℒₒᵣ x ≤ n) (hnm : n ≤ m) : X m x ↔ X n x := by
  obtain ⟨i, rfl⟩ := exists_add_of_le hnm
  exact hX.stable h i

/-- The rule for the levels becomes a statement about one level. If `x` is not atomic, then it is
true if and only if some choice for `x` is true, or `x` has a part and all its parts are true. -/
lemma iff_isChoice_or_isPart (h0 : formulaComplexity ℒₒᵣ x ≠ 0)
    (h : formulaComplexity ℒₒᵣ x ≤ m)
    (hC : ∀ z, IsChoice x z ∨ IsPart x z → formulaComplexity ℒₒᵣ z < formulaComplexity ℒₒᵣ x) :
    X m x ↔ (∃ z, IsChoice x z ∧ X m z) ∨ ((∃ z, IsPart x z) ∧ ∀ z, IsPart x z → X m z) := by
  obtain ⟨k, hk⟩ : ∃ k, formulaComplexity ℒₒᵣ x = k + 1 := (zero_or_succ _).resolve_left h0
  rw [hk] at h hC
  have hz {z : M} (hz : IsChoice x z ∨ IsPart x z) : X m z ↔ X k z :=
    hX.iff_of_le (lt_succ_iff_le.mp (hC z hz)) (le_trans (by simp) h)
  rw [hX.iff_of_le hk.le h, hX.succ_iff]
  constructor
  · rintro ⟨y, ⟨h', -⟩ | ⟨-, ⟨z, hxz, rfl⟩ | ⟨rfl, hy⟩⟩, H⟩
    · simp [hk] at h'
    · exact Or.inl ⟨z, hxz, (hz (Or.inl hxz)).mpr (H z (by simp))⟩
    · exact Or.inr ⟨hy, fun z hyz ↦ (hz (Or.inr hyz)).mpr (H z hyz)⟩
  · rintro (⟨z, hxz, H⟩ | ⟨hx, H⟩)
    · refine ⟨z ^⋏ z, Or.inr ⟨by simp [hk], Or.inl ⟨z, hxz, rfl⟩⟩, fun z' h' ↦ ?_⟩
      obtain rfl : z' = z := by simpa using h'
      exact (hz (Or.inl hxz)).mp H
    · exact ⟨x, Or.inr ⟨by simp [hk], Or.inr ⟨rfl, hx⟩⟩,
        fun z hxz ↦ (hz (Or.inr hxz)).mp (H z hxz)⟩

/-! ### The clauses for normal forms -/

/-- For an atomic formula, all predicates `X m` agree with the truth of bounded formulas. -/
lemma nf_atomic_iff (hp : IsUFormula ℒₒᵣ p) (h : formulaComplexity ℒₒᵣ p = 0) :
    X m (nf p) ↔ BoundedSatisfied 0 p := by
  have h' : formulaComplexity ℒₒᵣ (nf p) ≤ 0 := by rw [formulaComplexity_nf hp, h]
  rw [hX.iff_of_le h' (by simp), hX.zero_iff,
    BoundedSatisfied.nf_iff hp (hp.isBounded_of_formulaComplexity_eq_zero h)]

lemma nf_and_iff (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q)
    (h : formulaComplexity ℒₒᵣ (p ^⋏ q) ≤ m) :
    X m (nf (p ^⋏ q)) ↔ X m (nf p) ∧ X m (nf q) := by
  rw [← formulaComplexity_nf (by simp [hp, hq]), nf_and hp hq] at h
  rw [nf_and hp hq, hX.iff_isChoice_or_isPart (by simp [hp.nf, hq.nf]) h (by simp [hp.nf, hq.nf])]
  simp

lemma nf_or_iff (hp : IsUFormula ℒₒᵣ p) (hq : IsUFormula ℒₒᵣ q)
    (h : formulaComplexity ℒₒᵣ (p ^⋎ q) ≤ m) :
    X m (nf (p ^⋎ q)) ↔ X m (nf p) ∨ X m (nf q) := by
  rw [← formulaComplexity_nf (by simp [hp, hq]), nf_or hp hq] at h
  rw [nf_or hp hq, hX.iff_isChoice_or_isPart (by simp [hp.nf, hq.nf]) h (by simp [hp.nf, hq.nf])]
  simp

lemma nf_all_iff (hq : IsSemiformula ℒₒᵣ 1 q) (h : formulaComplexity ℒₒᵣ (^∀ q) ≤ m) :
    X m (nf (^∀ q)) ↔ ∀ x, X m (nf (substs1 ℒₒᵣ (numeral x) q)) := by
  have hq' := hq.isUFormula
  rw [← formulaComplexity_nf (by simp [hq']), nf_all hq'] at h
  rw [nf_all hq', hX.iff_isChoice_or_isPart (by simp [hq'.nf]) h
    (by simp [hq'.nf, formulaComplexity_nf_substs1 hq.nf])]
  simp [nf_substs1_nf hq]

lemma nf_exs_iff (hq : IsSemiformula ℒₒᵣ 1 q) (h : formulaComplexity ℒₒᵣ (^∃ q) ≤ m) :
    X m (nf (^∃ q)) ↔ ∃ x, X m (nf (substs1 ℒₒᵣ (numeral x) q)) := by
  have hq' := hq.isUFormula
  rw [← formulaComplexity_nf (by simp [hq']), nf_exs hq'] at h
  rw [nf_exs hq', hX.iff_isChoice_or_isPart (by simp [hq'.nf]) h
    (by simp [hq'.nf, formulaComplexity_nf_substs1 hq.nf])]
  simp [nf_substs1_nf hq]

/-- The clause for the negation. The proof is an induction on the complexity. It uses that the
predicates that are evaluated by `T` satisfy induction. -/
lemma nf_neg_iff (h𝓔 : IsInductiveFamily (Evaluated T)) (hp : (ℒₒᵣ).IsSentence p)
    (h : formulaComplexity ℒₒᵣ p ≤ m) : X m (nf (neg ℒₒᵣ p)) ↔ ¬X m (nf p) := by
  suffices ∀ k p, (ℒₒᵣ).IsSentence p ∧ formulaComplexity ℒₒᵣ p = k ∧ formulaComplexity ℒₒᵣ p ≤ m →
      (X m (nf (neg ℒₒᵣ p)) ↔ ¬X m (nf p)) from this _ p ⟨hp, rfl, h⟩
  refine h𝓔.strong_induction ?_ ?_
  · have hA : 𝚺ᴬ₁-Relation fun k p : M ↦ (ℒₒᵣ).IsSentence p ∧ formulaComplexity ℒₒᵣ p = k ∧
      formulaComplexity ℒₒᵣ p ≤ m := by definability
    have hf : 𝚺ᴬ₁-Function₁ fun p : M ↦ nf (neg ℒₒᵣ p) := by definability
    exact h𝓔.all (definable_of_hierarchy hA)
      (h𝓔.iff (h𝓔.comp (definable_of_hierarchy hf) (hX.evaluated m))
        (h𝓔.not (h𝓔.comp nf_definable (hX.evaluated m))))
  · rintro _ ih p ⟨hp, rfl, h⟩
    replace ih {q : M} (hq : (ℒₒᵣ).IsSentence q)
        (hc : formulaComplexity ℒₒᵣ q < formulaComplexity ℒₒᵣ p) :
        X m (nf (neg ℒₒᵣ q)) ↔ ¬X m (nf q) := ih _ hc q ⟨hq, rfl, (hc.trans_le h).le⟩
    have hp' := hp.isSemiformula.isUFormula
    by_cases h0 : formulaComplexity ℒₒᵣ p = 0
    · rw [hX.nf_atomic_iff hp'.neg (by rwa [formulaComplexity_neg hp']), hX.nf_atomic_iff hp' h0,
        BoundedSatisfied.neg_iff (hp'.isBounded_of_formulaComplexity_eq_zero h0) hp']
    · have hc := (formulaComplexity_neg hp').le.trans h
      rcases hp'.cases_of_formulaComplexity_ne_zero h0 with
        ⟨q, r, hq, hr, rfl⟩ | ⟨q, r, hq, hr, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨hqs, hrs⟩ := Language.IsSemisentence.and_iff.mp hp
        rw [neg_and hq hr] at hc ⊢
        rw [hX.nf_or_iff hq.neg hr.neg hc, hX.nf_and_iff hq hr h, ih hqs (by simp [hq, hr]),
          ih hrs (by simp [hq, hr]), not_and_or]
      · obtain ⟨hqs, hrs⟩ := Language.IsSemisentence.or_iff.mp hp
        rw [neg_or hq hr] at hc ⊢
        rw [hX.nf_and_iff hq.neg hr.neg hc, hX.nf_or_iff hq hr h, ih hqs (by simp [hq, hr]),
          ih hrs (by simp [hq, hr]), not_or]
      · have hqs : (ℒₒᵣ).IsSemisentence 1 q := by simpa using hp
        rw [neg_all hq] at hc ⊢
        rw [hX.nf_exs_iff hqs.isSemiformula.neg hc, hX.nf_all_iff hqs.isSemiformula h, not_forall]
        refine exists_congr fun x ↦ ?_
        rw [substs1_neg hqs.isSemiformula, ih (hqs.substs1_numeral x)
          (by simp [formulaComplexity_substs1 hqs.isSemiformula, hq])]
      · have hqs : (ℒₒᵣ).IsSemisentence 1 q := by simpa using hp
        rw [neg_ex hq] at hc ⊢
        rw [hX.nf_all_iff hqs.isSemiformula.neg hc, hX.nf_exs_iff hqs.isSemiformula h, not_exists]
        refine forall_congr' fun x ↦ ?_
        rw [substs1_neg hqs.isSemiformula, ih (hqs.substs1_numeral x)
          (by simp [formulaComplexity_substs1 hqs.isSemiformula, hq])]

/-- On every level `c`, the predicate `x ↦ X c (nf x)` satisfies Tarski's clauses for the sentences
of complexity at most `c`. -/
theorem isTruthUpTo (h𝓔 : IsInductiveFamily (Evaluated T)) (c : M) :
    IsTruthUpTo c fun x ↦ X c (nf x) where
  eq_iff {s t} hs ht := by
    have hs := hs.isSemiterm.isUTerm
    have ht := ht.isSemiterm.isUTerm
    rw [hX.nf_atomic_iff (by simp [Arithmetic.qqEQ, hs, ht]) (by simp [Arithmetic.qqEQ, hs, ht]),
      BoundedSatisfied.eq_iff hs ht]
  lt_iff {s t} hs ht := by
    have hs := hs.isSemiterm.isUTerm
    have ht := ht.isSemiterm.isUTerm
    rw [hX.nf_atomic_iff (by simp [Arithmetic.qqLT, hs, ht]) (by simp [Arithmetic.qqLT, hs, ht]),
      BoundedSatisfied.lt_iff hs ht]
  verum := (hX.nf_atomic_iff (by simp) (by simp)).mpr (by simp)
  neg_iff := hX.nf_neg_iff h𝓔
  and_iff hσ hτ := hX.nf_and_iff hσ.isSemiformula.isUFormula hτ.isSemiformula.isUFormula
  or_iff hσ hτ := hX.nf_or_iff hσ.isSemiformula.isUFormula hτ.isSemiformula.isUFormula
  all_iff hφ := hX.nf_all_iff hφ.isSemiformula
  exs_iff hφ := hX.nf_exs_iff hφ.isSemiformula
  substs1_congr hφ _ hs ht h := by
    rw [nf_substs1_congr hφ.isSemiformula hs.isSemiterm ht.isSemiterm
      (by rw [termNf_of_isClosedTerm hs, termNf_of_isClosedTerm ht, h])]

end IsTruthHierarchy

/-- For every `c` in `M`, also a nonstandard one, the truth class evaluates a truth predicate for
the sentences of complexity at most `c`. -/
theorem exists_isTruthUpTo (hT : IsFullTruthClass T) (hD : DisjunctivelyCorrect T Δ)
    (hΔ : ∀ σ : M, Lf.IsSentence σ → σ ∈ Δ) (c : M) : ∃ Tr ∈ Evaluated T, IsTruthUpTo c Tr := by
  obtain ⟨X, hX⟩ := exists_isTruthHierarchy hT hD hΔ
  have h𝓔 := isInductiveFamily_evaluated hT hD hΔ
  exact ⟨_, h𝓔.comp nf_definable (hX.evaluated c), hX.isTruthUpTo h𝓔 c⟩

end P0026
