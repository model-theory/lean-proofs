module

public import Formalized.P0025.Dichotomy.Defs
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
import PaperLib.ModelTheory.Decidability.EffectiveProof
import TauCeti.Computability.RecursiveIn

/-!
# P0025: complete extensions of theories from oracles of PA degree

Let `T` be a satisfiable theory with a recursively enumerable set of axioms, and let `B` be of PA
degree. Then there is a model of `T` such that the set of all sentences that are true in it is
computable from `B` (`P0025.exists_complete_model`). This is well known. A finite sequence of zeros
and ones is understood as a sequence of decisions about the truth of the first sentences. It belongs
to a certain computable tree if no initial segment of it has been refuted in `T` after `n` steps of
an enumeration of the consequences of `T`, where `n` is the length of the sequence. An infinite path
of this tree gives a complete theory that is satisfiable, by the compactness theorem.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Nat.Partrec Nat.Partrec.Code

namespace P0025

open Question

/-- A recursively enumerable property is the union of an increasing sequence of properties that are
uniformly primitive recursive. -/
theorem exists_stage {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ∃ q : ℕ → α → Prop, PrimrecRel q ∧ (∀ {k k' a}, k ≤ k' → q k a → q k' a) ∧
      ∀ a, p a ↔ ∃ k, q k a := by
  obtain ⟨c, hc⟩ := exists_code.1 hp
  have hc' (a : α) : (c.eval (Encodable.encode a)).Dom ↔ p a := by
    rw [hc]
    simp only [Encodable.encodek, Part.coe_some, Part.bind_some]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩
  refine ⟨fun k a => (evaln k c (Encodable.encode a)).isSome = true, ?_, fun {k k' a} hk h => ?_,
    fun a => ?_⟩
  · exact Primrec.eq.comp (Primrec.option_isSome.comp (primrec_evaln.comp
      ((Primrec.fst.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.snd))))
        (Primrec.const true)
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    exact Option.isSome_iff_exists.2 ⟨x, evaln_mono hk hx⟩
  · rw [← hc' a, Part.dom_iff_mem]
    simp only [evaln_complete, Option.isSome_iff_exists]
    exact ⟨fun ⟨x, k, h⟩ => ⟨k, x, h⟩, fun ⟨k, x, h⟩ => ⟨x, k, h⟩⟩

variable {L : Language.{0, 0}} [ComputableLanguage L]

/-- The decision `b` about the sentence with the number `i`: the sentence itself or its negation. If
`i` is not the number of a sentence, then the decision has no meaning, and we take the sentence that
is always true. -/
noncomputable def decision (L : Language.{0, 0}) [ComputableLanguage L] (b : Bool) (i : ℕ) :
    L.Sentence :=
  open Classical in
  if h : isSentenceCode L i then (if b = true then h.choose else h.choose.not) else ⊤

theorem encode_decision (b : Bool) (i : ℕ) [Decidable (isSentenceCode L i)] :
    encodeSentence (decision L b i) =
      if isSentenceCode L i then (if b = true then i else negCode i) else topCode := by
  by_cases h : isSentenceCode L i
  · rw [decision, dite_eq_left h, ite_eq_left h]
    cases b
    · exact (encodeBoundedFormula_not _).trans (congrArg negCode h.choose_spec)
    · exact h.choose_spec
  · rw [decision, dite_eq_right h, ite_eq_right h]
    exact encodeBoundedFormula_top

/-- The decisions that are coded by a finite sequence. -/
noncomputable def decisions (L : Language.{0, 0}) [ComputableLanguage L] (s : List Bool) :
    List L.Sentence :=
  (List.range s.length).map fun i => decision L (s.getD i false) i

/-- The sentence which says that not all decisions are true. -/
noncomputable def refutation (L : Language.{0, 0}) [ComputableLanguage L] (s : List Bool) :
    L.Sentence := (decisions L s).foldr BoundedFormula.imp ⊥

theorem computable_encode_refutation :
    Computable fun s : List Bool => encodeSentence (refutation L s) := by
  obtain ⟨_, hdec⟩ := computablePred_isSentenceCode L
  have h₁ : Computable₂ fun (s : List Bool) (i : ℕ) =>
      encodeSentence (decision L (s.getD i false) i) := by
    have h₂ : Computable fun p : List Bool × ℕ => p.1.getD p.2 false :=
      ((Primrec.list_getD false).comp Primrec.fst Primrec.snd).to_comp
    have h₃ := Computable.cond (hdec.comp Computable.snd)
      (Computable.cond h₂ Computable.snd (primrec_negCode.to_comp.comp Computable.snd))
      (Computable.const topCode)
    refine h₃.of_eq fun p => ?_
    refine Eq.trans ?_ (encode_decision (L := L) (p.1.getD p.2 false) p.2).symm
    simp only [Bool.cond_eq_ite, decide_eq_true_eq]
  have h₂ : ComputableIn₂ ∅ fun (s : List Bool) (n : ℕ) =>
      (List.range n).map fun i => encodeSentence (decision L (s.getD i false) i) :=
    ComputableIn₂.list_range_map (TauCeti.computableIn_empty_iff.2 h₁)
  have h₃ := (TauCeti.computableIn_empty_iff.1 h₂).comp
    (Primrec.id.pair Primrec.list_length).to_comp
  have h₄ : Primrec fun l : List ℕ => l.foldr impCode falsumCode :=
    Primrec.list_foldr (h := fun _ p => impCode p.1 p.2) Primrec.id (Primrec.const _)
      (primrec₂_impCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  refine (h₄.to_comp.comp h₃).of_eq fun s => ?_
  rw [refutation, encodeSentence_foldr_imp, decisions, List.map_map]
  rfl

omit [ComputableLanguage L] in
theorem realize_foldr_imp {N : Type*} [L.Structure N] (l : List L.Sentence) :
    N ⊨ (l.foldr BoundedFormula.imp ⊥ : L.Sentence) ↔ ¬ ∀ σ ∈ l, N ⊨ σ := by
  induction l with
  | nil => exact iff_of_false id fun h => h fun σ hσ => absurd hσ List.not_mem_nil
  | cons σ l ih =>
    rw [List.forall_mem_cons, not_and]
    exact imp_congr Iff.rfl ih

/-- **Complete extensions.** Let `T` be a satisfiable theory with a recursively enumerable set of
axioms, and let `B` be of PA degree. Then there is a model of `T` such that the set of all sentences
that are true in it is computable from `B`. -/
theorem exists_complete_model {T : L.Theory} (hT : T.IsRE) (hsat : T.IsSatisfiable) {B : Set ℕ}
    (hB : IsPADegree B) : ∃ f : ℕ → Bool, ComputableIn (oracle B) f ∧
      ∃ (N : Type) (_ : L.Structure N), N ⊨ T ∧
        ∀ σ : L.Sentence, N ⊨ σ ↔ f (encodeSentence σ) = true := by
  classical
  have hre : REPred fun s : List Bool => T.consequenceCodes (encodeSentence (refutation L s)) :=
    (Theory.isRE_consequenceCodes_of_isRE hT).comp computable_encode_refutation
  obtain ⟨q, hq, hmono, hq'⟩ := exists_stage hre
  have href (s : List Bool) : (∃ k, q k s) ↔ T ⊨ᵇ refutation L s := by
    rw [← hq', Theory.consequenceCodes_iff]
    exact ⟨fun ⟨σ, h, h'⟩ => encodeSentence_injective h' ▸ h, fun h => ⟨_, h, rfl⟩⟩
  -- the tree
  let D : Set (List Bool) := {s | ∀ j ∈ List.range (s.length + 1), ¬ q s.length (s.take j)}
  have hD (s : List Bool) : s ∈ D ↔ ∀ j ≤ s.length, ¬ q s.length (s.take j) := by
    simp [D]
  have htree : IsBinaryTree D := by
    intro s t hst ht
    refine (hD s).2 fun j hj h => (hD t).1 ht j (hj.trans hst.length_le) ?_
    obtain ⟨u, rfl⟩ := hst
    rw [List.take_append_of_le_length hj]
    exact hmono (by simp) h
  have hinf : D.Infinite := by
    obtain ⟨N⟩ := hsat
    let v : ℕ → Bool := fun i => decide (N ⊨ decision L true i)
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (List.range n).map v)
      (fun m n h => by simpa using congrArg List.length h) fun n => (hD _).2 fun j hj h => ?_
    have hj' : j ≤ n := by simpa using hj
    have h₁ := (Theory.models_sentence_iff.1 ((href _).1 ⟨_, h⟩)) N
    refine (realize_foldr_imp _).1 h₁ fun σ hσ => ?_
    rw [← List.map_take, List.take_range, min_eq_left hj'] at hσ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hσ
    have hi' : i < j := by simpa using hi
    have h₂ : ((List.range j).map v).getD i false = v i := by simp [List.getD, hi']
    rw [h₂]
    by_cases h₃ : N ⊨ decision L true i
    · rw [show v i = true from decide_eq_true h₃]
      exact h₃
    · rw [show v i = false from decide_eq_false h₃]
      by_cases h₄ : isSentenceCode L i
      · rw [decision, dite_eq_left h₄] at h₃ ⊢
        exact h₃
      · rw [decision, dite_eq_right h₄] at h₃
        exact absurd (Sentence.realize_top N) h₃
  have hcomp : Computable (D.indicator 1 : List Bool → ℕ) := by
    have h₁ : PrimrecRel fun (j : ℕ) (s : List Bool) => ¬ q s.length (s.take j) :=
      PrimrecPred.not (hq.comp (Primrec.list_length.comp Primrec.snd)
        (Primrec.list_take.comp Primrec.fst Primrec.snd))
    have h₂ : PrimrecPred fun s : List Bool => s ∈ D :=
      h₁.forall_mem_list.comp (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length))
        Primrec.id
    refine ((Primrec.ite h₂ (Primrec.const 1) (Primrec.const 0)).of_eq fun s => ?_).to_comp
    simp only [Set.indicator_apply, Pi.one_apply]
  obtain ⟨f, hf, hfB⟩ := hB D htree hinf hcomp
  -- the decisions along the path are consistent with the theory
  have hnot (j : ℕ) : ¬ T ⊨ᵇ refutation L ((List.range j).map f) := by
    rw [← href]
    rintro ⟨k, h⟩
    have h₁ := (hD _).1 (hf (max j k)) j (by simp)
    rw [← List.map_take, List.take_range, min_eq_left (le_max_left j k)] at h₁
    exact h₁ (hmono (by simp) h)
  let S : ℕ → L.Theory := fun j => T ∪ {σ | σ ∈ decisions L ((List.range j).map f)}
  have hS (j : ℕ) : (S j).IsSatisfiable := by
    have h₁ := hnot j
    rw [Theory.models_sentence_iff, not_forall] at h₁
    obtain ⟨N, hN⟩ := h₁
    have h₂ := not_not.1 (mt (realize_foldr_imp _).2 hN)
    have _ : N ⊨ S j := (Theory.model_iff _).2 fun σ hσ =>
      hσ.elim (fun h => N.is_model.realize_of_mem σ h) (h₂ σ)
    exact ⟨Theory.ModelType.of (S j) N⟩
  have hdec (j : ℕ) : decisions L ((List.range j).map f) =
      (List.range j).map fun i => decision L (f i) i := by
    rw [decisions, List.length_map, List.length_range]
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < j := List.mem_range.1 hi
    simp [List.getD, hi']
  have hmonoS : Monotone S := fun j k hjk σ hσ => hσ.imp id fun h => by
    simp only [Set.mem_ofPred_eq, hdec, List.mem_map, List.mem_range] at h ⊢
    obtain ⟨i, hi, h⟩ := h
    exact ⟨i, hi.trans_le hjk, h⟩
  obtain ⟨N⟩ := (Theory.isSatisfiable_directed_union_iff hmonoS.directed_le).2 hS
  refine ⟨f, hfB, N, inferInstance, Theory.Model.mono N.is_model
    (Set.subset_union_left.trans (Set.subset_iUnion S 0)), fun σ => ?_⟩
  -- the decision about `σ`
  have hcode : isSentenceCode L (encodeSentence σ) := ⟨σ, rfl⟩
  have h₁ : N ⊨ decision L (f (encodeSentence σ)) (encodeSentence σ) := by
    refine N.is_model.realize_of_mem _ (Set.mem_iUnion.2 ⟨encodeSentence σ + 1, .inr ?_⟩)
    simp only [Set.mem_ofPred_eq, hdec, List.mem_map, List.mem_range]
    exact ⟨_, Nat.lt_succ_self _, rfl⟩
  rw [decision, dite_eq_left hcode, encodeSentence_injective hcode.choose_spec] at h₁
  cases h₂ : f (encodeSentence σ) with
  | true =>
    rw [h₂] at h₁
    exact iff_of_true h₁ rfl
  | false =>
    rw [h₂] at h₁
    exact iff_of_false h₁ Bool.false_ne_true

end P0025
