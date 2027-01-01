module

public import Formalized.P0092.Main.Defs

/-!
# P0092: the consequences of an arithmetical theory

A property of natural numbers is *arithmetical* (`P0092.Main.Arith`) if it is defined in `ℕ` by a
formula of the language of arithmetic. Arithmetical properties are closed under Boolean operations,
under quantifiers, and under primitive recursive functions.

If a theory `T ⊇ PA` has a set of axioms whose Gödel numbers form an arithmetical set, then the set
of the Gödel numbers of all sentences that follow from `T` is arithmetical as well
(`P0092.Main.exists_arith_models`). Indeed, by compactness `T` proves `σ` if and only if there are
axioms `α₁, …, αₖ` of `T` such that Peano arithmetic proves `α₁ → … → αₖ → σ`. That provability in
Peano arithmetic is arithmetical is imported from PaperLib.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula FirstOrder.Arithmetic
open FirstOrder.Arithmetic.ArithTheoryPresentation Denumerable

namespace P0092.Main

/-- The property `p` of natural numbers is *arithmetical*: a formula of the language of arithmetic
defines it in `ℕ`. -/
def Arith (p : ℕ → Prop) : Prop :=
  ∃ φ : Lₐ.BoundedFormula Empty 1, ∀ x : ℕ, φ.Realize Empty.elim ![x] ↔ p x

variable {p q : ℕ → Prop}

theorem Arith.congr (hp : Arith p) (h : ∀ x, p x ↔ q x) : Arith q := by
  obtain ⟨φ, hφ⟩ := hp
  exact ⟨φ, fun x => (hφ x).trans (h x)⟩

theorem Arith.not (hp : Arith p) : Arith fun x => ¬ p x := by
  obtain ⟨φ, hφ⟩ := hp
  exact ⟨φ.not, fun x => by rw [realize_not, hφ]⟩

theorem Arith.and (hp : Arith p) (hq : Arith q) : Arith fun x => p x ∧ q x := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨ψ, hψ⟩ := hq
  exact ⟨φ ⊓ ψ, fun x => by rw [realize_inf, hφ, hψ]⟩

theorem Arith.or (hp : Arith p) (hq : Arith q) : Arith fun x => p x ∨ q x :=
  (hp.not.and hq.not).not.congr fun x => by tauto

theorem Arith.comp (hp : Arith p) {f : ℕ → ℕ} (hf : Primrec f) : Arith fun x => p (f x) := by
  obtain ⟨φ, hφ⟩ := hp
  obtain ⟨γ, -, hγ⟩ := exists_isOrderSigma1_graph_of_primrec hf
  refine ⟨∃' (γ ⊓ φ.substBound ![&1]), fun x => ?_⟩
  simp only [realize_ex, realize_inf, fin_snoc_1, hγ, realize_subst1_M, realize_bvar_M]
  exact ⟨fun ⟨y, hy, h⟩ => by rw [hy]; exact (hφ y).1 h, fun h => ⟨f x, rfl, (hφ _).2 h⟩⟩

theorem Arith.ex (hp : Arith p) : Arith fun x => ∃ y, p (Nat.pair x y) := by
  obtain ⟨φ, hφ⟩ := hp
  refine ⟨∃' ∃' (pairFormula ⊓ φ.substBound ![&2]), fun x => ?_⟩
  simp only [realize_ex, realize_inf, fin_snoc_1, fin_snoc_2, realize_pairFormula_iff,
    realize_subst1_M, realize_bvar_M]
  exact ⟨fun ⟨y, z, hz, h⟩ => ⟨y, by rw [hz]; exact (hφ z).1 h⟩,
    fun ⟨y, h⟩ => ⟨y, _, rfl, (hφ _).2 h⟩⟩

theorem Arith.all (hp : Arith p) : Arith fun x => ∀ y, p (Nat.pair x y) :=
  hp.not.ex.not.congr fun x => by simp

theorem arith_eq_zero : Arith fun x => x = 0 :=
  ⟨&0 =' 0, fun x => by simp⟩

theorem _root_.PrimrecPred.arith (hp : PrimrecPred p) : Arith p := by
  classical
  refine (arith_eq_zero.comp (Primrec.ite hp (Primrec.const 0) (Primrec.const 1))).congr fun x => ?_
  by_cases h : p x <;> simp [h]

/-! ### Provability -/

/-- The Gödel number of an implication. -/
theorem encodeSentence_imp (σ τ : Lₐ.Sentence) :
    encodeSentence (σ.imp τ) = impCode (encodeSentence σ) (encodeSentence τ) := rfl

theorem primrec₂_impCode : Primrec₂ impCode :=
  Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)

/-- The Gödel number of the sentence `α₁ → … → αₖ → σ`. -/
theorem foldr_impCode (s : List Lₐ.Sentence) (σ : Lₐ.Sentence) :
    (s.map encodeSentence).foldr impCode (encodeSentence σ) =
      encodeSentence (s.foldr BoundedFormula.imp σ) := by
  induction s with
  | nil => rfl
  | cons τ s ih => rw [List.map_cons, List.foldr_cons, ih, List.foldr_cons, encodeSentence_imp]

/-- A list of Gödel numbers of sentences in `A` comes from a list of sentences in `A`. -/
theorem exists_map_encodeSentence {A : Set Lₐ.Sentence} (l : List ℕ)
    (h : ∀ c ∈ l, c ∈ encodeSentence '' A) :
    ∃ s : List Lₐ.Sentence, (∀ τ ∈ s, τ ∈ A) ∧ s.map encodeSentence = l := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons c l ih =>
    obtain ⟨s, hs, rfl⟩ := ih fun d hd => h d (List.mem_cons_of_mem c hd)
    obtain ⟨τ, hτ, rfl⟩ := h c List.mem_cons_self
    exact ⟨τ :: s, by simpa using ⟨hτ, hs⟩, rfl⟩

/-- **The consequences of an arithmetical theory.** If `T ⊇ PA` is arithmetical, then there is an
arithmetical property that holds for the Gödel number of a sentence `σ` if and only if `σ` follows
from `T`. -/
theorem exists_arith_models {T : Lₐ.Theory} (hPA : peanoTheory ⊆ T) (hT : Arithmetical T) :
    ∃ P : ℕ → Prop, Arith P ∧ ∀ σ : Lₐ.Sentence, P (encodeSentence σ) ↔ T ⊨ᵇ σ := by
  obtain ⟨A, hA, hd⟩ := hT
  let α : ℕ → Prop := fun c => c ∈ encodeSentence '' A
  have hα : Arith α := definable₁_iff.1 hd
  let β : ℕ → Prop := fun c => peanoPresentation.provFormula.Realize Empty.elim ![c]
  have hβ : Arith β := ⟨_, fun _ => Iff.rfl⟩
  let l : ℕ → List ℕ := ofNat (List ℕ)
  have hl : Primrec l := Primrec.ofNat (List ℕ)
  refine ⟨fun y => ∃ a, (∀ i, i < (l a).length → α ((l a).getD i 0)) ∧ β ((l a).foldr impCode y),
    ?_, fun σ => ?_⟩
  · have h₁ : Arith fun u : ℕ => u.unpair.2 < (l u.unpair.1.unpair.2).length →
        α ((l u.unpair.1.unpair.2).getD u.unpair.2 0) := by
      have hu : Primrec fun u : ℕ => l u.unpair.1.unpair.2 :=
        hl.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      have hi : Primrec fun u : ℕ => u.unpair.2 := Primrec.snd.comp Primrec.unpair
      have h : PrimrecPred fun u : ℕ => u.unpair.2 < (l u.unpair.1.unpair.2).length :=
        Primrec.nat_lt.comp hi (Primrec.list_length.comp hu)
      exact (h.arith.not.or (hα.comp ((Primrec.list_getD 0).comp hu hi))).congr
        fun u => imp_iff_not_or.symm
    have h₂ : Primrec fun w : ℕ => (l w.unpair.2).foldr impCode w.unpair.1 :=
      Primrec.list_foldr (hl.comp (Primrec.snd.comp Primrec.unpair))
        (Primrec.fst.comp Primrec.unpair) (h := fun _ p => impCode p.1 p.2)
        (primrec₂_impCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    refine (h₁.all.and (hβ.comp h₂)).ex.congr fun y => ?_
    simp [l]
  · have hmem : ∀ a, (∀ i, i < (l a).length → α ((l a).getD i 0)) ↔ ∀ c ∈ l a, α c := by
      intro a
      rw [List.forall_mem_iff_getElem]
      refine forall_congr' fun i => forall_congr' fun hi => ?_
      simp [List.getD, hi]
    simp only [hmem]
    have hprov : ∀ s : List Lₐ.Sentence, β ((s.map encodeSentence).foldr impCode (encodeSentence σ))
        ↔ ∀ M : peanoTheory.ModelType, (∀ τ ∈ s, M ⊨ τ) → M ⊨ σ := by
      intro s
      rw [foldr_impCode]
      refine (peanoPresentation.realize_provFormula_iff_models _).trans ?_
      rw [peanoPresentation_def, Theory.models_sentence_iff]
      refine forall_congr' fun M => iff_of_eq ?_
      exact realize_foldr_imp s σ _ _
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨s, hs, hsl⟩ := exists_map_encodeSentence (l a) ha
      rw [← hsl, hprov] at h
      rw [Theory.models_sentence_iff]
      intro M
      have : M ⊨ peanoTheory := Theory.Model.mono (T' := T) inferInstance hPA
      exact h (Theory.ModelType.of peanoTheory M) fun τ hτ =>
        ((hA τ).1 (Theory.models_sentence_iff.2 fun _ =>
          Theory.realize_sentence_of_mem A (hs τ hτ))).realize_sentence M
    · intro h
      obtain ⟨T₀, hT₀, h⟩ := Theory.models_iff_finset_models.1 ((hA σ).2 h)
      refine ⟨Encodable.encode (T₀.toList.map encodeSentence), ?_⟩
      simp only [l, ofNat_encode, hprov]
      refine ⟨fun c hc => ?_, fun M hM => ?_⟩
      · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hc
        exact ⟨τ, hT₀ (by simpa using hτ), rfl⟩
      · have : M ⊨ (T₀ : Lₐ.Theory) := (Theory.model_iff _).2 fun τ hτ => hM τ (by simpa using hτ)
        exact h.realize_sentence M

end P0092.Main
