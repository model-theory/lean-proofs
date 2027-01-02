module

public import Formalized.P0026.Frugal

/-!
# P0026: induction for sequences of sentences

A full truth class `T` is not definable. So the induction axioms do not apply to the statement
`φ_i ∈ T`, where `φ_0, φ_1, …` is a definable sequence of sentences of the model. Cieśliński, Łełyk
and Wcisło found that this induction holds if `T` is correct for disjunctions of nonstandard length.
They only assume that `T` contains one of the disjuncts of every disjunction in `T`. Here we assume
that `T` is correct for the disjunctions of frugal sentences, that is, of sentences without closed
terms (`IsFullTruthClass.induction`).

Proof. Let `m` be an element of the model, and let `s_i` be a frugal companion of `φ_i` for `i ≤ m`.
Let `ψ_i` be the sentence `s_i ∨ ¬ψ_{i-1} ∨ … ∨ ¬ψ_0 ∨ ⊥`.
* Every `ψ_i` with `i ≤ m` belongs to `T` (`chainOr_mem`), and this does not need an induction:
  if `ψ_{j+1} ∉ T`, then neither `s_{j+1}`, nor `¬ψ_j`, nor `¬ψ_{j-1} ∨ … ∨ ⊥` belongs to `T`; so
  `ψ_j ∈ T`, therefore `s_j ∈ T`, and `s_{j+1} ∈ T` by the hypothesis on the sequence.
* In particular `ψ_m ∈ T`. If `s_m ∉ T`, then the disjunction `¬ψ_{m-1} ∨ … ∨ ¬ψ_0 ∨ ⊥` belongs to
  `T`. It is a disjunction of frugal sentences, hence one of its members belongs to `T`. This
  contradicts the first step.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {T Δ : Set M}

/-! ## The negation of a frugal sentence

The negation of a formula is defined by a recursion that refers to the language. For a formula
without closed terms it does not matter whether we take the language `{+, ·, =, <}` or the language
of arithmetic. -/

private lemma isUTerm_of_frugal {t : M} (h : IsUTerm Lf t) : IsUTerm ℒₒᵣ t := by
  induction h using IsUTerm.induction 𝚺 with
  | definable => definability
  | bvar z => simp
  | fvar x => simp
  | func k f v hf hv ih => exact .func (isFunc_of_frugal hf) ⟨hv.lh, ih⟩

private lemma isUTermVec_of_frugal {k v : M} (h : IsUTermVec Lf k v) : IsUTermVec ℒₒᵣ k v :=
  ⟨h.lh, fun _ hi ↦ isUTerm_of_frugal (h.nth hi)⟩

private lemma isUFormula_and_neg_eq {p : M} (h : IsUFormula Lf p) :
    IsUFormula ℒₒᵣ p ∧ neg ℒₒᵣ p = neg Lf p := by
  induction h using IsUFormula.ISigma1.sigma1_succ_induction with
  | definable => definability
  | rel k R v hR hv =>
    have hR' := isRel_frugal_iff.mp hR
    have hv' := isUTermVec_of_frugal hv
    exact ⟨by simp [hR', hv'], by rw [neg_rel hR hv, neg_rel hR' hv']⟩
  | nrel k R v hR hv =>
    have hR' := isRel_frugal_iff.mp hR
    have hv' := isUTermVec_of_frugal hv
    exact ⟨by simp [hR', hv'], by rw [neg_nrel hR hv, neg_nrel hR' hv']⟩
  | verum => simp
  | falsum => simp
  | and p q hp hq ihp ihq => simp [hp, hq, ihp, ihq]
  | or p q hp hq ihp ihq => simp [hp, hq, ihp, ihq]
  | all p hp ih => simp [hp, ih]
  | exs p hp ih => simp [hp, ih]

/-- For a frugal sentence, the negation in the sense of the language of arithmetic is the negation
in the sense of the language `{+, ·, =, <}`. This is used to see that it is frugal, too. -/
theorem neg_eq_of_frugal {σ : M} (h : Lf.IsSentence σ) : neg ℒₒᵣ σ = neg Lf σ :=
  (isUFormula_and_neg_eq h.isSemiformula.isUFormula).2

/-! ## The coded disjunction of a vector -/

/-- The coded disjunction `p₀ ∨ (p₁ ∨ (… ∨ ⊥))` is a disjunction of its entries and `⊥`. The record
of its construction consists of the pairs for the final segments of the vector and of the pairs for
the single entries. -/
theorem isDisjunctionOf_qqDisj (v : M) : ∃ S : M, IsDisjunctionOf S (^⋁ v) ∧
    ∀ x, x ∈ S ↔ x = ^⊥ ∨ ∃ i < len v, x = v.[i] := by
  refine ⟨insert ^⊥ (vecToSet v), ?_, fun x ↦ by simp [mem_vecToSet_iff]⟩
  obtain ⟨d₁, hd₁, -⟩ := sigma₁_replacement
    (f := fun k : M ↦ ⟪insert ^⊥ (vecToSet (takeLast v k)), ^⋁ (takeLast v k)⟫)
    (by definability) (under (len v + 1))
  obtain ⟨d₂, hd₂, -⟩ := sigma₁_replacement (f := fun i : M ↦ ⟪{v.[i]}, v.[i]⟫)
    (by definability) (under (len v))
  simp only [mem_under_iff, lt_succ_iff_le] at hd₁ hd₂
  have h₁ {k : M} (hk : k ≤ len v) :
      ⟪insert ^⊥ (vecToSet (takeLast v k)), ^⋁ (takeLast v k)⟫ ∈ d₁ ∪ d₂ :=
    mem_cup_iff.mpr (Or.inl ((hd₁ _).mpr ⟨k, hk, rfl⟩))
  have h₂ {i : M} (hi : i < len v) : ⟪{v.[i]}, v.[i]⟫ ∈ d₁ ∪ d₂ :=
    mem_cup_iff.mpr (Or.inr ((hd₂ _).mpr ⟨i, hi, rfl⟩))
  refine ⟨d₁ ∪ d₂, by simpa using h₁ (le_refl (len v)), fun S' ε h ↦ ?_⟩
  rcases mem_cup_iff.mp h with h | h
  · obtain ⟨k, hk, e⟩ := (hd₁ _).mp h
    obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp e
    rcases zero_or_succ k with rfl | ⟨k, rfl⟩
    · left
      simp [insert_empty_eq]
    · right
      have hk' : k < len v := succ_le_iff_lt.mp hk
      refine ⟨_, _, _, _, h₂ (i := len v - (k + 1)) (by simp [tsub_lt_iff_left hk]),
        h₁ hk'.le, ?_, ?_⟩
      · rw [takeLast_succ_of_lt hk', vecToSet_adjoin]
        apply mem_ext
        intro x
        simp only [mem_bitInsert_iff, mem_cup_iff, mem_singleton_iff]
        tauto
      · rw [takeLast_succ_of_lt hk', qqDisj_cons]
  · obtain ⟨i, -, e⟩ := (hd₂ _).mp h
    obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp e
    exact Or.inl rfl

/-! ## The sentences `ψ_i` -/

namespace NegChain

/-- The formulas for the recursion that defines `negChain`. -/
noncomputable def blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y s. y = 0”
  succ := .mkSigma “y ih i s. ∃ a, !nthDef a s i ∧ ∃ b, !qqDisjGraph b ih ∧ ∃ c, !qqOrDef c a b ∧
    ∃ e, !(negGraph ℒₒᵣ) e c ∧ !adjoinDef y e ih”

/-- The functions for the recursion that defines `negChain`. -/
noncomputable def construction : PR.Construction M blueprint where
  zero := fun _ ↦ 0
  succ := fun s i ih ↦ neg ℒₒᵣ ((s 0).[i] ^⋎ (^⋁ ih)) ∷ ih
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

end NegChain

/-- The vector `(¬ψ_{i-1}, …, ¬ψ_0)`, where `ψ_j` is the sentence
`s_j ∨ ¬ψ_{j-1} ∨ … ∨ ¬ψ_0 ∨ ⊥`. -/
noncomputable def negChain (s i : M) : M := NegChain.construction.result ![s] i

/-- The sentence `ψ_i`, that is, `s_i ∨ ¬ψ_{i-1} ∨ … ∨ ¬ψ_0 ∨ ⊥`. -/
noncomputable def chainOr (s i : M) : M := s.[i] ^⋎ (^⋁ negChain s i)

@[simp] lemma negChain_zero (s : M) : negChain s 0 = 0 := by
  simp [negChain, NegChain.construction]

@[simp] lemma negChain_succ (s i : M) :
    negChain s (i + 1) = neg ℒₒᵣ (chainOr s i) ∷ negChain s i := by
  simp [negChain, chainOr, NegChain.construction]

instance negChain_definable (s : M) : 𝚺ᴬ₁-Function₁ (negChain s) := by
  simpa using! Bounding.HierarchySymbol.DefinableFunction.retractiont (n := 1)
    NegChain.construction.result_definable ![#0, &s]

instance negChain_definable' (s : M) : 𝚺ᴬ_[0 + 1]-Function₁ (negChain s) := negChain_definable s

instance chainOr_definable (s : M) : 𝚺ᴬ₁-Function₁ (chainOr s) := by
  unfold chainOr
  definability

/-- If all `s_i` are frugal sentences, then so are the sentences `¬ψ_{i-1} ∨ … ∨ ¬ψ_0 ∨ ⊥`. -/
lemma isSentence_qqDisj_negChain {s m : M} (hs : ∀ i ≤ m, Lf.IsSentence s.[i]) :
    ∀ i ≤ m, Lf.IsSentence (^⋁ negChain s i) := by
  intro i
  induction i using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ i ih =>
    intro hi
    have hi : i < m := succ_le_iff_lt.mp hi
    have h : Lf.IsSentence (chainOr s i) :=
      Language.IsSemisentence.or_iff.mpr ⟨hs i hi.le, ih hi.le⟩
    simp [neg_eq_of_frugal h, h, ih hi.le]

/-- Every entry of the vector `(¬ψ_{i-1}, …, ¬ψ_0)` is of the form `¬ψ_j` with `j < i`. -/
lemma nth_negChain (s i : M) :
    ∀ k < len (negChain s i), ∃ j < i, (negChain s i).[k] = neg ℒₒᵣ (chainOr s j) := by
  induction i using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ i ih =>
    intro k hk
    rcases zero_or_succ k with rfl | ⟨k, rfl⟩
    · exact ⟨i, by simp, by simp⟩
    · obtain ⟨j, hj, e⟩ := ih k (by simpa using hk)
      exact ⟨j, lt_trans hj (by simp), by simpa using e⟩

/-! ## The theorem -/

/-- The sentence `⊥` does not belong to a full truth class. -/
theorem IsFullTruthClass.falsum_notMem (hT : IsFullTruthClass T) : (^⊥ : M) ∉ T := by
  have h := hT.neg_iff ^⊤ (by simp)
  rw [neg_verum] at h
  exact fun hf ↦ h.mp hf hT.verum_mem

/-- The sentences `ψ_i` belong to the truth class. No induction is used here. -/
lemma chainOr_mem (hT : IsFullTruthClass T) {s m : M} (hs : ∀ i ≤ m, Lf.IsSentence s.[i])
    (h0 : s.[0] ∈ T) (h : ∀ i < m, s.[i] ∈ T → s.[i + 1] ∈ T) : ∀ i ≤ m, chainOr s i ∈ T := by
  have hs₁ {i : M} (hi : i ≤ m) : (ℒₒᵣ).IsSentence s.[i] := isSentence_of_frugal (hs i hi)
  have hs₂ {i : M} (hi : i ≤ m) : (ℒₒᵣ).IsSentence (^⋁ negChain s i) :=
    isSentence_of_frugal (isSentence_qqDisj_negChain hs i hi)
  have hs₃ {i : M} (hi : i ≤ m) : (ℒₒᵣ).IsSentence (chainOr s i) :=
    Language.IsSemisentence.or_iff.mpr ⟨hs₁ hi, hs₂ hi⟩
  have hor {i : M} (hi : i ≤ m) : chainOr s i ∈ T ↔ s.[i] ∈ T ∨ (^⋁ negChain s i) ∈ T :=
    hT.or_iff _ _ (hs₁ hi) (hs₂ hi)
  intro i hi
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · exact (hor hi).mpr (Or.inl h0)
  · have hj : j < m := succ_le_iff_lt.mp hi
    rw [hor hi, negChain_succ, qqDisj_cons,
      hT.or_iff _ _ (Language.IsSemisentence.neg_iff.mpr (hs₃ hj.le)) (hs₂ hj.le),
      hT.neg_iff _ (hs₃ hj.le), hor hj.le]
    have := h j hj
    tauto

/-- **Induction for sequences of sentences.** A truth class that is correct for the disjunctions of
frugal sentences satisfies induction for every sequence of sentences that is defined by a
`Σ₁`-formula with parameters. For truth classes that are correct for all disjunctions this is a
theorem of Cieśliński, Łełyk and Wcisło. -/
theorem IsFullTruthClass.induction (hT : IsFullTruthClass T) (hD : DisjunctivelyCorrect T Δ)
    (hΔ : ∀ σ : M, Lf.IsSentence σ → σ ∈ Δ) {φ : M → M} (hφ : 𝚺ᴬ₁-Function₁ φ)
    (hs : ∀ i, (ℒₒᵣ).IsSentence (φ i)) (h0 : φ 0 ∈ T) (h : ∀ i, φ i ∈ T → φ (i + 1) ∈ T) :
    ∀ i, φ i ∈ T := by
  intro m
  obtain ⟨s, -, hs⟩ : ∃ s, len s = m + 1 ∧ ∀ i < m + 1, Sharp (φ i) s.[i] :=
    sigmaOne_skolem_vec (by definability) fun i _ ↦ exists_sharp (hs i)
  simp only [lt_succ_iff_le] at hs
  have hs' (i) (hi : i ≤ m) : Lf.IsSentence s.[i] := (hs i hi).isSentence
  have key : ∀ i ≤ m, chainOr s i ∈ T := by
    refine chainOr_mem hT hs' ?_ fun i hi ↦ ?_
    · exact ((hs 0 (by simp)).mem_iff hT).mpr h0
    · rw [(hs i hi.le).mem_iff hT, (hs (i + 1) (succ_le_iff_lt.mpr hi)).mem_iff hT]
      exact h i
  have hd : Lf.IsSentence (^⋁ negChain s m) := isSentence_qqDisj_negChain hs' m le_rfl
  rcases (hT.or_iff _ _ (isSentence_of_frugal (hs' m le_rfl)) (isSentence_of_frugal hd)).mp
    (key m le_rfl) with hm | hm
  · exact ((hs m le_rfl).mem_iff hT).mp hm
  · exfalso
    obtain ⟨S, hS, hmem⟩ := isDisjunctionOf_qqDisj (negChain s m)
    obtain ⟨σ, hσ, hσT⟩ := (hD _ (hΔ _ hd) S hS).mp hm
    rcases (hmem σ).mp hσ with rfl | ⟨k, hk, rfl⟩
    · exact hT.falsum_notMem hσT
    · obtain ⟨j, hj, e⟩ := nth_negChain s m k hk
      rw [e, hT.neg_iff] at hσT
      · exact hσT (key j hj.le)
      · exact Language.IsSemisentence.or_iff.mpr ⟨isSentence_of_frugal (hs' j hj.le),
          isSentence_of_frugal (isSentence_qqDisj_negChain hs' j hj.le)⟩

end P0026
