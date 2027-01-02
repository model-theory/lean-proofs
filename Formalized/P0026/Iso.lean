module

public import Formalized.Common.EnumerableTypes
public import Formalized.P0026.SatModel
public import Formalized.Vendor.AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Soundness

/-!
# P0026: a countable recursively saturated model is isomorphic to a model that is definable in it

Let `M` be a countable recursively saturated model of `𝗣𝗔`. This file proves that there is a
completion `C` of `𝗣𝗔⁻` in the sense of `M` such that `M` is isomorphic to the model `C.Model` that
belongs to `C` (`exists_completion_equiv`). The proof has three steps.

* *Coded types.* By recursive saturation, for every tuple `a` of `M` there is a `c` in `M` that
  contains the code of a standard formula `φ` if and only if `φ` holds at `a`
  (`exists_code_of_recursivelySaturated`). In particular, the theory of `M` is coded in `M`, and `M`
  is nonstandard.
* *The completion.* Finitely many standard sentences that hold in `M` are consistent with `𝗣𝗔⁻` in
  the sense of `M`, because `M` has a truth definition for the sentences of bounded complexity
  (`not_derivable_negationSet`). So by overspill the theory of `M` is contained in a theory that is
  consistent in the sense of `M`, and the arithmetized completeness theorem gives a completion `C`
  of the latter. Then `C.Model` has the same theory as `M` (`exists_completion_of_coded`).
* *Back and forth.* The types of the tuples of `C.Model` are coded in `M`, too. Both models realize
  the finitely satisfied types that are coded in `M`. So two tuples of the same type, one in each
  model, can be extended in both directions (`forth_model`, `forth_of_recursivelySaturated`). Since
  both models are countable, they are isomorphic (`nonempty_iso_of_forth`).

The definition of `negationSet` and the outline of the proof of `exists_completion_of_coded` are
taken from the library AlphaCentauri (Apache License 2.0), module
`AlphaCentauri.FirstOrder.Incompleteness.Reflection.Local.ArithmetizedCompleteness`. It contains a
similar statement on models of local reflection for `𝗣𝗔`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

/-! ## Types are coded in recursively saturated models -/

section types

variable {N k l m : ℕ}

/-- The formula in the variables `z` which says that the code of `φ` belongs to `z i` if and only if
`φ` holds at `z ∘ j`. -/
private noncomputable def codeIff (i : Fin l) (j : Fin N → Fin l) (φ : ArithmeticSemisentence N) :
    ArithmeticSemisentence l :=
  let θ : ArithmeticSemisentence l :=
    bitDef.val ⇜ ![(↑(Encodable.encode φ) : ClosedSemiterm ℒₒᵣ l), #i]
  (θ ⋏ φ ⇜ fun x ↦ #(j x)) ⋎ (∼θ ⋏ ∼(φ ⇜ fun x ↦ #(j x)))

private lemma eval_codeIff {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (i : Fin l)
    (j : Fin N → Fin l) (φ : ArithmeticSemisentence N) (z : Fin l → M) :
    M ⊧/z (codeIff i j φ) ↔ ((⌜φ⌝ : M) ∈ z i ↔ M ⊧/(z ∘ j) φ) := by
  have h₁ : M ⊧/z (bitDef.val ⇜ ![(↑(Encodable.encode φ) : ClosedSemiterm ℒₒᵣ l), #i] :
      ArithmeticSemisentence l) ↔ (⌜φ⌝ : M) ∈ z i := by
    simp [Semiformula.eval_substs, Sentence.quote_eq_encode, numeral_eq_natCast]
  have h₂ : M ⊧/z (φ ⇜ fun x ↦ #(j x) : ArithmeticSemisentence l) ↔ M ⊧/(z ∘ j) φ := by
    simp [Semiformula.eval_substs, Function.comp_def]
  rw [← h₁, ← h₂]
  simp only [codeIff, LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.or_eq,
    LogicalConnective.Prop.and_eq, LogicalConnective.Prop.neg_eq]
  tauto

/-- The function that computes the code of `codeIff i j φ` from the code of `φ`. -/
private noncomputable def codeIffCode (i : Fin l) (j : Fin N → Fin l) (n : ℕ) : ℕ :=
  let t : ℕ := subst ℒₒᵣ ?[numeral n, ^#(i : ℕ)] ⌜bitDef.val⌝
  let p : ℕ := subst ℒₒᵣ (matrixToVec fun x ↦ ^#(j x : ℕ)) n
  (t ^⋏ p) ^⋎ (neg ℒₒᵣ t ^⋏ neg ℒₒᵣ p)

private lemma codeIffCode_definable (i : Fin l) (j : Fin N → Fin l) :
    𝚺ᴬ₁-Function₁ (codeIffCode i j : ℕ → ℕ) := by
  unfold codeIffCode
  definability

private lemma quote_codeIff (i : Fin l) (j : Fin N → Fin l) (φ : ArithmeticSemisentence N) :
    (⌜codeIff i j φ⌝ : ℕ) = codeIffCode i j ⌜φ⌝ := by
  have h₁ : (⌜(bitDef.val ⇜ ![(↑(Encodable.encode φ) : ClosedSemiterm ℒₒᵣ l), #i] :
      ArithmeticSemisentence l)⌝ : ℕ) = subst ℒₒᵣ ?[numeral ⌜φ⌝, ^#(i : ℕ)] ⌜bitDef.val⌝ := by
    rw [Semisentence.quote_substs]
    simp [Matrix.vecHead, Matrix.vecTail, Sentence.quote_eq_encode]
  have h₂ : (⌜(φ ⇜ fun x ↦ #(j x) : ArithmeticSemisentence l)⌝ : ℕ) =
      subst ℒₒᵣ (matrixToVec fun x ↦ ^#(j x : ℕ)) ⌜φ⌝ := by
    simp [Semisentence.quote_substs]
  simp [codeIff, codeIffCode, quote_neg_sentence, h₁, h₂]

/-- The formulas `codeIff i j φ` form a recursively enumerable set. -/
private lemma rePred_range_codeIff (i : Fin l) (j : Fin N → Fin l) :
    REPred fun σ : ArithmeticSemisentence l ↦ ∃ φ, codeIff i j φ = σ := by
  have h : Computable (codeIff i j) :=
    computable_iff_sigma1_simulate (codeIffCode_definable i j) fun φ ↦ by
      rw [← Sentence.quote_eq_encode_nat, ← Sentence.quote_eq_encode_nat, quote_codeIff]
  exact ((PrimrecPred.computablePred Primrec.eq).to_re.comp ((h.comp .snd).pair .fst)).projection

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Let `b` be a tuple of a recursively saturated model of `𝗣𝗔`. If for finitely many formulas `φ`
there is always a tuple `a` such that `z = (a, b)` satisfies `⌜φ⌝ ∈ z i ↔ φ(z ∘ j)` for these `φ`,
then there is a tuple `a` such that `z = (a, b)` satisfies this for all `φ`. -/
private lemma exists_code_iff (hM : RecursivelySaturated ℒₒᵣ M) (i : Fin (k + m))
    (j : Fin N → Fin (k + m)) (b : Fin m → M)
    (h : ∀ s : Finset (ArithmeticSemisentence N), ∃ a : Fin k → M, ∀ φ ∈ s,
      ((⌜φ⌝ : M) ∈ (Fin.append a b : Fin (k + m) → M) i ↔ M ⊧/(Fin.append a b ∘ j) φ)) :
    ∃ a : Fin k → M, ∀ φ : ArithmeticSemisentence N,
      ((⌜φ⌝ : M) ∈ (Fin.append a b : Fin (k + m) → M) i ↔ M ⊧/(Fin.append a b ∘ j) φ) := by
  classical
  obtain ⟨a, ha⟩ := exists_realizes_of_rePred hM (rePred_range_codeIff i j) b <| by
    intro s hs
    choose! f hf using hs
    obtain ⟨a, ha⟩ := h (s.image f)
    refine ⟨a, fun σ hσ ↦ ?_⟩
    rw [← hf σ hσ]
    exact (eval_codeIff ..).mpr <| ha _ <| Finset.mem_image_of_mem f hσ
  exact ⟨a, fun φ ↦ (eval_codeIff ..).mp <| ha _ ⟨φ, rfl⟩⟩

/-- In a recursively saturated model of `𝗣𝗔`, the codes of the formulas that a tuple satisfies form
a coded set. -/
private lemma exists_code_of_recursivelySaturated (hM : RecursivelySaturated ℒₒᵣ M)
    (a : Fin k → M) : ∃ c : M, ∀ φ : ArithmeticSemisentence k, (⌜φ⌝ : M) ∈ c ↔ M ⊧/a φ := by
  classical
  obtain ⟨c, hc⟩ := exists_code_iff hM (k := 1) (Fin.castAdd k 0) (Fin.natAdd 1) a <| by
    intro s
    obtain ⟨c, hc⟩ := mem_standardSystem_of_finite (V := M)
      ((s.filter (M ⊧/a ·)).image Encodable.encode).finite_toSet
    refine ⟨fun _ ↦ c, fun φ hφ ↦ ?_⟩
    have h := Set.ext_iff.mp hc (Encodable.encode φ)
    rw [mem_codedSet, ← Sentence.quote_eq_encode] at h
    simpa [Function.comp_def, hφ] using h
  exact ⟨c 0, fun φ ↦ by simpa [Function.comp_def] using hc φ⟩

/-- A recursively saturated model of `𝗣𝗔` is nonstandard. -/
private lemma isNonstandard_of_recursivelySaturated (hM : RecursivelySaturated ℒₒᵣ M) :
    IsNonstandard M := by
  obtain ⟨c, hc⟩ := exists_code_of_recursivelySaturated hM (![] : Fin 0 → M)
  refine ⟨⟨c, fun n ↦ ?_⟩⟩
  have h := lt_of_mem <| (hc ((⊤ : ArithmeticSentence).padding n)).mpr <| by
    simp [Semiformula.padding]
  rw [Sentence.quote_eq_encode] at h
  exact lt_trans (by exact_mod_cast Semiformula.lt_encode_padding _ n) h

end types

/-! ## A definable model of the same theory -/

section completion

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The code of the finite set of the negations of the members of `l`. -/
private noncomputable def negationSet (l : List ArithmeticSentence) : M :=
  ⌜Derivation.negatedAxioms l⌝

private lemma mem_negationSet {l : List ArithmeticSentence} {x : M} :
    x ∈ (negationSet l : M) ↔ ∃ σ ∈ l, x = ⌜∼σ⌝ := by
  rw [negationSet, LK2.Derivation.Sequent.mem_quote_iff']
  simp [Derivation.negatedAxioms, Sentence.quote_def, eq_comm]

/-- Finitely many sentences that are true in `M` are consistent with `𝗣𝗔⁻` in the sense of `M`. -/
private lemma not_derivable_negationSet {l : List ArithmeticSentence}
    (hl : ∀ σ ∈ l, M↓[ℒₒᵣ] ⊧ σ) : ¬Derivable 𝗣𝗔⁻ (negationSet l : M) := by
  rintro ⟨d, hd, hd'⟩
  let l₀ : List ArithmeticSentence := PeanoMinus.finite.toFinset.toList
  obtain ⟨e, he, he'⟩ := Derivation.deduction (V := M) l₀ hd'
  rw [hd] at he'
  have hmem (r : M) (hr : r ∈ negationSet l ∪ (⌜Derivation.negatedAxioms l₀⌝ : M)) :
      ∃ σ ∈ l ++ l₀, r = ⌜∼σ⌝ := by
    rcases mem_cup_iff.mp hr with hr | hr
    · obtain ⟨σ, hσ, rfl⟩ := mem_negationSet.mp hr
      exact ⟨σ, by simp [hσ], rfl⟩
    · obtain ⟨σ, hσ, rfl⟩ := mem_negationSet.mp hr
      exact ⟨σ, by simp [hσ], rfl⟩
  let N := (l ++ l₀).toFinset.sup fun σ : ArithmeticSentence ↦ σ.complexity
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺(N + 1) := ModelsTheory.of_provably_subtheory M _ 𝗣𝗔 inferInstance
  obtain ⟨σ, hσ, hM⟩ := Derivable.exists_models (N := N) ⟨e, he', he⟩ fun r hr ↦ by
    obtain ⟨σ, hσ, rfl⟩ := hmem r hr
    have hN : σ.complexity ≤ N := Finset.le_sup (f := fun σ : ArithmeticSentence ↦ σ.complexity)
      (List.mem_toFinset.mpr hσ)
    exact ⟨∼σ, by simpa using hN, rfl⟩
  obtain ⟨τ, hτ, h⟩ := hmem _ hσ
  obtain rfl : σ = ∼τ := by simpa using h
  refine Semantics.Not.models_not.mp hM ?_
  rcases List.mem_append.mp hτ with hτ | hτ
  · exact hl τ hτ
  · exact Theory.models M 𝗣𝗔⁻ (by simpa [l₀] using hτ)

/-- If the theory of `M` is coded in `M`, then there is a completion of `𝗣𝗔⁻` in the sense of `M`
whose model has the same theory as `M`. -/
private lemma exists_completion_of_coded [IsNonstandard M] {c : M}
    (hc : ∀ σ : ArithmeticSentence, (⌜σ⌝ : M) ∈ c ↔ M↓[ℒₒᵣ] ⊧ σ) :
    ∃ C : Completion 𝗣𝗔⁻ M, ∀ σ : ArithmeticSentence, M↓[ℒₒᵣ] ⊧ σ ↔ C.Model↓[ℒₒᵣ] ⊧ σ := by
  have hQ : {e : ℕ | ∃ σ : ArithmeticSentence, (M↓[ℒₒᵣ] ⊧ σ) ∧ ⌜id σ⌝ = e} ∈
      standardSystem M := by
    simpa [Set.image, Sentence.quote_eq_encode] using image_encode_mem_standardSystem (n := 0)
      (S := {σ : ArithmeticSentence | M↓[ℒₒᵣ] ⊧ σ}) (P := (· ∈ c)) (by definability) hc
  have hR : 𝚺ᴬ_[1 + 1]-Relation fun (x e : M) ↦
      IsFormulaSet ℒₒᵣ x ∧ ¬Derivable 𝗣𝗔⁻ x ∧ neg ℒₒᵣ e ∈ x := by
    have h₁ : 𝚷ᴬ₂-Predicate (Derivable 𝗣𝗔⁻ : M → Prop) :=
      (Derivable.definable (T := 𝗣𝗔⁻)).of_lt (by simp)
    have h₂ : 𝚺ᴬ₂-Predicate (IsFormula ℒₒᵣ : M → Prop) :=
      (by definability : 𝚺ᴬ₁-Predicate (IsFormula ℒₒᵣ : M → Prop)).of_lt (by simp)
    definability
  obtain ⟨x, hx⟩ := exists_forall_of_setOf_mem_standardSystem hQ hR <| by
    intro s hs
    refine ⟨negationSet s.toList, fun σ hσ ↦ ⟨?_, ?_, ?_⟩⟩
    · intro y hy
      obtain ⟨τ, -, rfl⟩ := mem_negationSet.mp hy
      exact Sentence.quote_isSemiformula₀ _
    · exact not_derivable_negationSet fun τ hτ ↦ hs τ (Finset.mem_toList.mp hτ)
    · rw [id, ← quote_neg_sentence]
      exact mem_negationSet.mpr ⟨σ, Finset.mem_toList.mpr hσ, rfl⟩
  obtain ⟨C, hC⟩ := exists_completion (hx ⊤ (by simp)).1 (hx ⊤ (by simp)).2.1
  have h (σ : ArithmeticSentence) (hσ : M↓[ℒₒᵣ] ⊧ σ) : C.Model↓[ℒₒᵣ] ⊧ σ := by
    apply (C.models_iff σ).mpr
    have h₁ : neg ℒₒᵣ (neg ℒₒᵣ (⌜σ⌝ : M)) ∈ C := hC _ (hx σ hσ).2.2
    rwa [IsUFormula.neg_neg (Sentence.quote_isSemiformula₀ σ).isUFormula] at h₁
  refine ⟨C, fun σ ↦ ⟨h σ, fun h₁ ↦ ?_⟩⟩
  by_contra h₂
  exact Semantics.Not.models_not.mp (h (∼σ) (Semantics.Not.models_not.mpr h₂)) h₁

end completion

/-! ## Back and forth -/

section backAndForth

variable {K₁ K₂ : Type*} [ORingStructure K₁] [ORingStructure K₂] {k l : ℕ}

/-- The tuples `u` and `v` satisfy the same formulas. -/
private def SameType (u : Fin l → K₁) (v : Fin l → K₂) : Prop :=
  ∀ φ : ArithmeticSemisentence l, K₁ ⊧/u φ ↔ K₂ ⊧/v φ

private lemma SameType.symm {u : Fin l → K₁} {v : Fin l → K₂} (h : SameType u v) : SameType v u :=
  fun φ ↦ (h φ).symm

/-- Tuples of the same type remain so if their entries are rearranged by a function `j`. -/
private lemma SameType.comp {u : Fin l → K₁} {v : Fin l → K₂} (h : SameType u v)
    (j : Fin k → Fin l) : SameType (u ∘ j) (v ∘ j) := fun φ ↦ by
  simpa [Semiformula.eval_substs, Function.comp_def] using h (φ ⇜ fun i ↦ #(j i))

/-- If all formulas that hold at `u` hold at `v`, then `u` and `v` satisfy the same formulas. -/
private lemma SameType.of_forall {u : Fin l → K₁} {v : Fin l → K₂}
    (h : ∀ φ : ArithmeticSemisentence l, K₁ ⊧/u φ → K₂ ⊧/v φ) : SameType u v := by
  refine fun φ ↦ ⟨h φ, fun h₁ ↦ ?_⟩
  by_contra h₂
  simpa [h₁] using h (∼φ) (by simpa using h₂)

/-- The variables that one has to substitute to turn a formula on the tuple `Fin.append c z` into a
formula on the tuple `c 0 :> z`. -/
private def consTerm (l : ℕ) : Fin (1 + l) → ClosedSemiterm ℒₒᵣ (l + 1) :=
  Fin.append (fun _ ↦ #0) fun i ↦ #i.succ

private lemma eval_consTerm (c : Fin 1 → K₁) (z : Fin l → K₁) (φ : ArithmeticSemisentence (1 + l)) :
    K₁ ⊧/(c 0 :> z) (φ ⇜ consTerm l) ↔ K₁ ⊧/(Fin.append c z) φ := by
  have h : Semiterm.val (c 0 :> z) Empty.elim ∘ consTerm l = Fin.append c z := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [consTerm]
    | right i => simp [consTerm]
  simp [Semiformula.eval_substs, h]

/-- If `u` and `v` have the same type, then for every extension of `u` by one element there is an
extension of `v` by one element that satisfies the same formulas from a given finite set. -/
private lemma SameType.exists_finset {u : Fin l → K₁} {v : Fin l → K₂} (h : SameType u v)
    (a : Fin 1 → K₁) (s : Finset (ArithmeticSemisentence (1 + l))) :
    ∃ b : Fin 1 → K₂, ∀ φ ∈ s, K₁ ⊧/(Fin.append a u) φ ↔ K₂ ⊧/(Fin.append b v) φ := by
  classical
  let t (φ : ArithmeticSemisentence (1 + l)) : ArithmeticSemisentence (1 + l) :=
    if K₁ ⊧/(Fin.append a u) φ then φ else ∼φ
  have h₁ : K₁ ⊧/(Fin.append a u) (⩕ φ ∈ s, t φ) := by
    simp only [Finset.map_conj'_prop]
    intro φ _
    by_cases hφ : K₁ ⊧/(Fin.append a u) φ <;> simp [t, hφ]
  obtain ⟨y, hy⟩ := (Semiformula.eval_ex ..).mp <| (h (∃¹ ((⩕ φ ∈ s, t φ) ⇜ consTerm l))).mp <|
    (Semiformula.eval_ex ..).mpr ⟨a 0, (eval_consTerm a u _).mpr h₁⟩
  rw [eval_consTerm fun _ ↦ y, Finset.map_conj'_prop] at hy
  refine ⟨fun _ ↦ y, fun φ hφ ↦ ?_⟩
  have := hy φ hφ
  by_cases hφ : K₁ ⊧/(Fin.append a u) φ <;> simpa [t, hφ] using this

variable (K₁ K₂) in
/-- Whenever a tuple of `K₁` has the same type as a tuple of `K₂`, every extension of the former by
one element has the same type as some extension of the latter. -/
private def Forth : Prop :=
  ∀ {l : ℕ} {u : Fin l → K₁} {v : Fin l → K₂}, SameType u v →
    ∀ a : Fin 1 → K₁, ∃ b : Fin 1 → K₂, SameType (Fin.append a u) (Fin.append b v)

/-- The pairs in the list `L` form two tuples of the same type. -/
private def IsPartialIso (L : List (K₁ × K₂)) : Prop :=
  SameType (Prod.fst ∘ L.get) (Prod.snd ∘ L.get)

private lemma IsPartialIso.cons {L : List (K₁ × K₂)} {a : Fin 1 → K₁} {b : Fin 1 → K₂}
    (h : SameType (Fin.append a (Prod.fst ∘ L.get)) (Fin.append b (Prod.snd ∘ L.get))) :
    IsPartialIso ((a 0, b 0) :: L) := by
  have h' := h.comp (Fin.castAdd _ 0 :> Fin.natAdd 1)
  unfold IsPartialIso
  convert h' using 1 <;> (funext i; cases i using Fin.cases <;> simp)

/-- Two structures are isomorphic if there is a sequence of partial isomorphisms that exhausts both
of them. -/
private lemma nonempty_iso_of_chain {S : ℕ → List (K₁ × K₂)} (hS : ∀ n, IsPartialIso (S n))
    (hmono : ∀ n, S n ⊆ S (n + 1)) (h₁ : ∀ x, ∃ n y, (x, y) ∈ S n)
    (h₂ : ∀ y, ∃ n x, (x, y) ∈ S n) : Nonempty (K₁ ≃ₛ[ℒₒᵣ] K₂) := by
  have hmono' : Monotone fun n ↦ {p | p ∈ S n} := monotone_nat_of_le_succ hmono
  have key {m : ℕ} (z : Fin m → K₁ × K₂) (hz : ∀ i, ∃ n, z i ∈ S n) :
      SameType (Prod.fst ∘ z) (Prod.snd ∘ z) := by
    choose n hn using hz
    choose j hj using fun i ↦ List.mem_iff_get.mp <|
      hmono' (Finset.le_sup (Finset.mem_univ i)) (hn i)
    obtain rfl : (S (Finset.univ.sup n)).get ∘ j = z := funext hj
    exact (hS _).comp j
  choose f hf using fun x ↦ exists_comm.mp (h₁ x)
  have hf' {m : ℕ} (x : Fin m → K₁) : SameType x (f ∘ x) :=
    key (fun i ↦ (x i, f (x i))) fun i ↦ hf (x i)
  have hinj : Function.Injective f := fun x y h ↦ by
    simpa [h] using hf' ![x, y] “x y. x = y”
  refine ⟨{ toFun := f, func' := fun g v ↦ ?_, rel' := fun r v ↦ ?_, toFun_inj := hinj,
            rel_inv' := fun r v ↦ ?_, toFun_bij := ⟨hinj, fun y ↦ ?_⟩ }⟩
  · let φ : ArithmeticSemisentence _ := “!!(#0) = !!(Semiterm.func g fun i ↦ #i.succ)”
    simpa [φ, Function.comp_def, Matrix.comp_vecCons''] using hf' (Tarski.Structure.func g v :> v) φ
  · simpa [Function.comp_def] using (hf' v (Semiformula.rel r fun i ↦ #i)).mp
  · simpa [Function.comp_def] using (hf' v (Semiformula.rel r fun i ↦ #i)).mpr
  · obtain ⟨n, x, hx⟩ := h₂ y
    use x
    have := key ![(x, f x), (x, y)] (Fin.forall_fin_two.mpr ⟨hf x, n, hx⟩) “x y. x = y”
    simpa using this

/-- The back-and-forth argument: two countable structures with the same theory are isomorphic if
tuples of the same type can be extended in both directions. -/
private lemma nonempty_iso_of_forth [Countable K₁] [Countable K₂]
    (h : ∀ σ : ArithmeticSentence, K₁↓[ℒₒᵣ] ⊧ σ ↔ K₂↓[ℒₒᵣ] ⊧ σ)
    (h₁ : Forth K₁ K₂) (h₂ : Forth K₂ K₁) : Nonempty (K₁ ≃ₛ[ℒₒᵣ] K₂) := by
  have : Nonempty K₁ := ⟨0⟩
  have : Nonempty K₂ := ⟨0⟩
  obtain ⟨e₁, he₁⟩ := exists_surjective_nat K₁
  obtain ⟨e₂, he₂⟩ := exists_surjective_nat K₂
  have step (n : ℕ) (L : {L : List (K₁ × K₂) // IsPartialIso L}) :
      ∃ L' : {L : List (K₁ × K₂) // IsPartialIso L}, L.val ⊆ L'.val ∧
        (∃ y, (e₁ n, y) ∈ L'.val) ∧ ∃ x, (x, e₂ n) ∈ L'.val := by
    obtain ⟨b, hb⟩ := h₁ L.prop fun _ ↦ e₁ n
    obtain ⟨a, ha⟩ := h₂ (IsPartialIso.cons hb).symm fun _ ↦ e₂ n
    exact ⟨⟨_, IsPartialIso.cons ha.symm⟩, by simp +contextual, ⟨b 0, by simp⟩, ⟨a 0, by simp⟩⟩
  choose next hnext using step
  let S : ℕ → {L : List (K₁ × K₂) // IsPartialIso L} :=
    Nat.rec ⟨[], fun σ ↦ by simpa [models_iff, Matrix.empty_eq] using h σ⟩ next
  refine nonempty_iso_of_chain (S := fun n ↦ (S n).val) (fun n ↦ (S n).prop)
    (fun n ↦ (hnext n (S n)).1) (fun x ↦ ?_) fun y ↦ ?_
  · obtain ⟨n, rfl⟩ := he₁ x
    exact ⟨n + 1, (hnext n (S n)).2.1⟩
  · obtain ⟨n, rfl⟩ := he₂ y
    exact ⟨n + 1, (hnext n (S n)).2.2⟩

end backAndForth

/-! ## The isomorphism -/

section iso

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- If a tuple of `M` and a tuple of `C.Model` have the same type, then every extension of the
former by one element has the same type as some extension of the latter. -/
private lemma forth_model [IsNonstandard M] (hM : RecursivelySaturated ℒₒᵣ M)
    (C : Completion 𝗣𝗔⁻ M) : Forth M C.Model := by
  intro l u v h a
  obtain ⟨c, hc⟩ := exists_code_of_recursivelySaturated hM (Fin.append a u)
  obtain ⟨b, hb⟩ := Completion.exists_realizes C v
    {φ : ArithmeticSemisentence (1 + l) | M ⊧/(Fin.append a u) φ}
    (image_encode_mem_standardSystem (n := 0) (P := (· ∈ c)) (by definability) hc) <| by
      intro s hs
      obtain ⟨b, hb⟩ := h.exists_finset a s
      exact ⟨b, fun φ hφ ↦ (hb φ hφ).mp (hs hφ)⟩
  exact ⟨b, .of_forall hb⟩

/-- Assume that the types of the tuples of `K` are coded in the recursively saturated model `M`. If
a tuple of `K` and a tuple of `M` have the same type, then every extension of the former by one
element has the same type as some extension of the latter. -/
private lemma forth_of_recursivelySaturated {K : Type*} [ORingStructure K]
    (hM : RecursivelySaturated ℒₒᵣ M)
    (hK : ∀ {k : ℕ} (a : Fin k → K), ∃ c : M, ∀ φ : ArithmeticSemisentence k,
      (⌜φ⌝ : M) ∈ c ↔ K ⊧/a φ) : Forth K M := by
  intro l u v h a
  obtain ⟨c, hc⟩ := hK (Fin.append a u)
  let j : Fin (1 + l) → Fin (1 + (l + 1)) :=
    Fin.append (fun _ ↦ Fin.castAdd _ 0) fun i ↦ Fin.natAdd 1 i.succ
  have hj (b : Fin 1 → M) : Fin.append b (c :> v) ∘ j = Fin.append b v := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [j]
    | right i => simp [j]
  obtain ⟨b, hb⟩ := exists_code_iff hM (k := 1) (Fin.natAdd 1 0) j (c :> v) <| by
    intro s
    obtain ⟨b, hb⟩ := h.exists_finset a s
    refine ⟨b, fun φ hφ ↦ ?_⟩
    rw [hj, ← hb φ hφ]
    simpa using hc φ
  refine ⟨b, fun φ ↦ ?_⟩
  rw [← hj, ← hb φ]
  simpa using (hc φ).symm

/-- Every countable recursively saturated model `M` of `𝗣𝗔` is isomorphic to the model of some
completion of `𝗣𝗔⁻` in the sense of `M`. -/
theorem exists_completion_equiv {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M]
    (hM : RecursivelySaturated ℒₒᵣ M) :
    ∃ C : Completion 𝗣𝗔⁻ M, Nonempty (M ≃ₛ[ℒₒᵣ] C.Model) := by
  have := isNonstandard_of_recursivelySaturated hM
  obtain ⟨c, hc⟩ := exists_code_of_recursivelySaturated hM (![] : Fin 0 → M)
  obtain ⟨C, hC⟩ := exists_completion_of_coded (c := c) fun σ ↦ by
    simpa [models_iff, Matrix.empty_eq] using hc σ
  have := Completion.countable_model C
  exact ⟨C, nonempty_iso_of_forth hC (forth_model hM C)
    (forth_of_recursivelySaturated hM (Completion.exists_code C))⟩

end iso

end P0026
