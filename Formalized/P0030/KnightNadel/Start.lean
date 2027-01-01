module

public import Formalized.Common.EnumerableTypes
public import Formalized.P0027.Saturation
public import Formalized.P0030.KnightNadel.Computable
public import Foundation.FirstOrder.Incompleteness.RosserProvability

/-!
# P0030: a first model

Let `X` be a Scott set. We construct a countable nonstandard model of Peano arithmetic whose
standard system is contained in `X` (`P0030.exists_start`).

Let `γ` be a sentence that is true in the standard model and not provable in Peano arithmetic. We
read a finite sequence `τ` of zeros and ones as a list of truth values for the first sentences of
arithmetic. To refute `τ` means to prove in Peano arithmetic that `γ` is true or that the first
sentences do not have these truth values. The sequences that have no short refutation form a
computable binary tree. This tree is infinite, so `X` contains an infinite path `Y`. By compactness,
`Y` is the set of the Gödel numbers of all sentences that are true in some model, and `γ` is false
in this model.

In a countably saturated elementary extension of the model we take the submodel of all elements that
are definable without parameters. Every set in its standard system is computable from `Y`. The
submodel is nonstandard, because `γ` is false in it.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0030

open P0027 Encodable

variable {X : Set (Set ℕ)}

/-! ### Truth values of the first sentences -/

/-- The sentence of arithmetic with the Gödel number `i`. -/
def sentence (i : ℕ) : ArithmeticSentence := (decode i).getD ⊤

theorem sentence_encode (σ : ArithmeticSentence) : sentence (encode σ) = σ := by simp [sentence]

/-- This sentence says that `γ` is true or that the truth values of the first `n` sentences are not
given by `p`. -/
def refutation (γ : ArithmeticSentence) (p : ℕ → Bool) (n : ℕ) : ArithmeticSentence :=
  n.rec γ fun i σ ↦ σ ⋎ bif p i then ∼sentence i else sentence i

theorem refutation_congr {γ : ArithmeticSentence} {p q : ℕ → Bool} {n : ℕ}
    (h : ∀ i < n, p i = q i) : refutation γ p n = refutation γ q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change refutation γ p n ⋎ _ = refutation γ q n ⋎ _
    rw [ih fun i hi ↦ h i (hi.trans n.lt_succ_self), h n n.lt_succ_self]

theorem not_models_refutation {M : Type*} [ORingStructure M] {γ : ArithmeticSentence}
    {p : ℕ → Bool} {n : ℕ} : ¬M↓[ℒₒᵣ] ⊧ refutation γ p n ↔
      ¬M↓[ℒₒᵣ] ⊧ γ ∧ ∀ i < n, (M↓[ℒₒᵣ] ⊧ sentence i ↔ p i = true) := by
  induction n with
  | zero => simp [refutation]
  | succ n ih =>
    have h : M↓[ℒₒᵣ] ⊧ refutation γ p (n + 1) ↔
        M↓[ℒₒᵣ] ⊧ refutation γ p n ∨ ¬(M↓[ℒₒᵣ] ⊧ sentence n ↔ p n = true) := by
      change M↓[ℒₒᵣ] ⊧ (refutation γ p n ⋎ bif p n then ∼sentence n else sentence n) ↔ _
      cases p n <;> simp
    rw [h, not_or, ih, not_not, and_assoc]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨h₁, h₂⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      exacts [h₁ i hi, h₂]
    · exact fun h ↦ ⟨fun i hi ↦ h i (hi.trans n.lt_succ_self), h n n.lt_succ_self⟩

theorem computable_neg : Computable fun σ : ArithmeticSentence ↦ ∼σ :=
  computable_iff_sigma1_simulate (f := neg ℒₒᵣ) (by definability) fun σ ↦ by
    rw [← Sentence.quote_eq_encode_nat, ← Sentence.quote_eq_encode_nat]
    simp [Sentence.quote_eq, Sentence.typed_quote_def]

theorem computable_sentence : Computable sentence :=
  Computable.option_getD Computable.decode (Computable.const ⊤)

theorem computable_refutation (γ : ArithmeticSentence) :
    Computable fun p : List Bool × ℕ ↦ refutation γ (fun i ↦ p.1.getD i false) p.2 := by
  have h₁ : Computable fun q : (List Bool × ℕ) × ℕ × ArithmeticSentence ↦
      q.1.1.getD q.2.1 false :=
    ((Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)).to_comp
  have h₂ : Computable fun q : (List Bool × ℕ) × ℕ × ArithmeticSentence ↦ sentence q.2.1 :=
    computable_sentence.comp (Computable.fst.comp Computable.snd)
  refine Computable.nat_rec Computable.snd (Computable.const γ)
    (h := fun (a : List Bool × ℕ) (q : ℕ × ArithmeticSentence) ↦
      q.2 ⋎ bif a.1.getD q.1 false then ∼sentence q.1 else sentence q.1) ?_
  exact (Semiformula.primrec₂_or (L := ℒₒᵣ) (ξ := Empty) (n := 0)).to_comp.comp
    (Computable.snd.comp Computable.snd) (Computable.cond h₁ (computable_neg.comp h₂) h₂)

/-! ### The tree -/

/-- A bounded universal quantifier over computable conditions. -/
theorem computable_forall_lt {α : Type*} [Primcodable α] {f : α → ℕ → Bool} (hf : Computable₂ f)
    {n : α → ℕ} (hn : Computable n) [∀ a, Decidable (∀ k < n a, f a k = false)] :
    Computable fun a ↦ decide (∀ k < n a, f a k = false) := by
  have h₁ : Computable fun a ↦ (List.range (n a)).map (f a) :=
    TauCeti.computableIn_empty_iff.mp ((TauCeti.computableIn₂_empty_iff.mpr hf).list_range_map.comp
      (Computable.pair Computable.id hn).computableIn)
  have h₂ : PrimrecPred fun l : List Bool ↦ ∀ b ∈ l, b = false :=
    .forall_mem_list (Primrec.eq.comp Primrec.id (Primrec.const false))
  exact (h₂.decide.to_comp.comp h₁).of_eq fun τ ↦ by simp

/-- Let `k` be the code of the pair `(n, t)`. This number is the code of the pair that consists of
the Gödel number of the sentence `refutation γ τ n` and of `t`. -/
def query (γ : ArithmeticSentence) (τ : List Bool) (k : ℕ) : ℕ :=
  Nat.pair (encode (refutation γ (fun i ↦ τ.getD i false) k.unpair.1)) k.unpair.2

theorem computable_query (γ : ArithmeticSentence) : Computable₂ (query γ) := by
  have h₁ : Computable fun p : List Bool × ℕ ↦ p.2.unpair := Computable.unpair.comp Computable.snd
  have h₂ : Computable fun p : List Bool × ℕ ↦ (p.1, p.2.unpair.1) :=
    Computable.fst.pair (Computable.fst.comp h₁)
  have h₃ := (computable_refutation γ).comp h₂
  have h₄ := Computable.encode.comp h₃
  have h₅ : Computable fun p : List Bool × ℕ ↦ p.2.unpair.2 := Computable.snd.comp h₁
  have h₆ : Computable₂ Nat.pair := Primrec₂.natPair.to_comp
  have h₇ := h₆.comp h₄ h₅
  change Computable fun p : List Bool × ℕ ↦ query γ p.1 p.2
  simp only [query]
  exact h₇

open Classical in
/-- Let `γ` be a sentence that is not provable in Peano arithmetic. Then there is a set `Y` in the
Scott set `X` such that for no `n` one can prove that `γ` is true or that the truth values of the
first `n` sentences are not given by `Y`. -/
theorem exists_completion (hX : IsScottSet X) {γ : ArithmeticSentence} (hγ : 𝗣𝗔 ⊬ γ) :
    ∃ Y ∈ X, ∀ n, 𝗣𝗔 ⊬ refutation γ (fun i ↦ decide (i ∈ Y)) n := by
  obtain ⟨R, hR, hR'⟩ := exists_computablePred_of_rePred
    (REPred.comp computable_sentence (Theory.rePred_theory (T := 𝗣𝗔)))
  classical
  have hRγ : Computable₂ fun (τ : List Bool) (k : ℕ) ↦ decide (R (query γ τ k)) :=
    hR.decide.comp (computable_query γ)
  obtain ⟨T, hTR⟩ : ∃ T : List Bool → Prop, ∀ τ, T τ ↔ ∀ k < τ.length, ¬R (query γ τ k) :=
    ⟨_, fun _ ↦ Iff.rfl⟩
  have hT : CompIn X fun τ : List Bool ↦ decide (T τ) :=
    (hX.compIn (computable_forall_lt hRγ Primrec.list_length.to_comp)).of_eq
      fun τ ↦ decide_eq_decide.mpr (by simp [hTR])
  obtain ⟨Y, hY, hYT⟩ := hX.exists_path_of_compIn (T := T) hT (fun n ↦ by
      obtain ⟨M, _, hM, hM'⟩ := exists_countermodel_of_unprovable hγ
      refine ⟨(List.range n).map fun i ↦ decide (M↓[ℒₒᵣ] ⊧ sentence i), by simp,
        (hTR _).mpr fun k hk h ↦ ?_⟩
      have h₁ : 𝗣𝗔 ⊢ sentence _ := (hR' _).mpr ⟨_, h⟩
      rw [sentence_encode] at h₁
      refine not_models_refutation.mpr ⟨hM', fun i hi ↦ ?_⟩ (models_of_provable hM h₁)
      have h₂ : i < n := hi.trans_le (k.unpair_left_le.trans (by simpa using hk.le))
      simp [List.getD_eq_getElem?_getD, h₂]) fun σ τ ⟨ρ, hρ⟩ h ↦
      (hTR _).mpr fun k hk ↦ by
    subst hρ
    have h₁ := (hTR _).mp h k (hk.trans_le (by simp))
    rwa [show query γ (σ ++ ρ) k = query γ σ k from
      congrArg (fun φ ↦ Nat.pair (encode φ) k.unpair.2) (refutation_congr fun i hi ↦ by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (hi.trans_le (k.unpair_left_le.trans hk.le))])] at h₁
  refine ⟨Y, hY, fun n hn ↦ ?_⟩
  obtain ⟨t, ht⟩ := (hR' (encode (refutation γ (fun i ↦ decide (i ∈ Y)) n))).mp
    (show 𝗣𝗔 ⊢ sentence _ by rwa [sentence_encode])
  refine (hTR _).mp (hYT (Nat.pair n t + 1)) (Nat.pair n t) (by simp) ?_
  simp only [query, Nat.unpair_pair]
  rwa [refutation_congr (q := fun i ↦ decide (i ∈ Y)) fun i hi ↦ ?_]
  have h₁ : i < Nat.pair n t + 1 := Nat.lt_succ_of_lt (hi.trans_le (Nat.left_le_pair n t))
  simp [List.getD_eq_getElem?_getD, h₁]

/-! ### The model of the path -/

open Classical in
/-- If no refutation of the truth values `Y` is provable, then `Y` is the set of the Gödel numbers
of the sentences that are true in a model in which `γ` is false. -/
theorem exists_model_of_completion {γ : ArithmeticSentence} {Y : Set ℕ}
    (h : ∀ n, 𝗣𝗔 ⊬ refutation γ (fun i ↦ decide (i ∈ Y)) n) :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔), ¬M↓[ℒₒᵣ] ⊧ γ ∧
      ∀ σ : ArithmeticSentence, M↓[ℒₒᵣ] ⊧ σ ↔ encode σ ∈ Y := by
  have h₁ (n : ℕ) : ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔), ¬M↓[ℒₒᵣ] ⊧ γ ∧
      ∀ σ : ArithmeticSentence, encode σ < n → (M↓[ℒₒᵣ] ⊧ σ ↔ encode σ ∈ Y) := by
    obtain ⟨M, _, hM, hM'⟩ := exists_countermodel_of_unprovable (h n)
    obtain ⟨h₂, h₃⟩ := not_models_refutation.mp hM'
    refine ⟨M, _, hM, h₂, fun σ hσ ↦ ?_⟩
    simpa [sentence_encode] using h₃ _ hσ
  -- the theory of the model
  let U : ArithmeticTheory := {σ | encode σ ∈ Y ∨ encode (∼σ) ∉ Y}
  have hU : Semantics.Satisfiable (Tarski.SmallStruc ℒₒᵣ) U := by
    refine compact.mpr fun u hu ↦ ?_
    obtain ⟨N, hN⟩ : ∃ N, ∀ σ ∈ u, encode σ + encode (∼σ) < N :=
      ⟨u.sup (fun σ ↦ encode σ + encode (∼σ)) + 1, fun σ hσ ↦ Nat.lt_succ_of_le
        (Finset.le_sup (f := fun σ : ArithmeticSentence ↦ encode σ + encode (∼σ)) hσ)⟩
    obtain ⟨M, _, _, _, hM⟩ := h₁ N
    refine satisfiable_intro M (models_theory_iff.mpr fun σ hσ ↦ ?_)
    have h₂ := hN σ hσ
    rcases hu hσ with h₃ | h₃
    · exact (hM σ (by omega)).mpr h₃
    · simpa using mt (hM (∼σ) (by omega)).mp h₃
  have hPA : 𝗣𝗔 ⪯ U := Entailment.WeakerThan.ofSubset fun σ hσ ↦ by
    obtain ⟨M, _, hM, _, hM'⟩ := h₁ (encode σ + 1)
    exact .inl ((hM' σ (Nat.lt_succ_self _)).mp (models_theory_iff.mp hM σ hσ))
  have hEQ : 𝗘𝗤 ℒₒᵣ ⪯ U := .trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔) hPA
  have hc : Entailment.Consistent U := Theory.satisfiable_iff_consistent.mp hU
  obtain ⟨M, _, hM, -⟩ :=
    exists_countermodel_of_unprovable (Entailment.Consistent.not_bot (𝓢 := U))
  have key (σ : ArithmeticSentence) : M↓[ℒₒᵣ] ⊧ σ ↔ encode σ ∈ Y := by
    refine ⟨fun hσ ↦ ?_, fun hσ ↦ models_theory_iff.mp hM σ (.inl hσ)⟩
    by_contra hn
    have h₂ : M↓[ℒₒᵣ] ⊧ ∼σ := models_theory_iff.mp hM (∼σ) (.inr (by simpa using hn))
    simp only [Semantics.Not.models_not] at h₂
    exact h₂ hσ
  refine ⟨M, _, models_of_subtheory hM, ?_, key⟩
  obtain ⟨M', _, _, h₂, h₃⟩ := h₁ (encode γ + 1)
  rwa [key, ← h₃ γ (Nat.lt_succ_self _)]

/-! ### The submodel of the definable elements -/

/-- A model of Peano arithmetic in which a true sentence is false has nonstandard elements. -/
theorem exists_isNonstandardElement {K : Type*} [ORingStructure K] [K↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {γ : ArithmeticSentence} (hγ : ℕ↓[ℒₒᵣ] ⊧ γ) (hK : ¬K↓[ℒₒᵣ] ⊧ γ) :
    ∃ t : K, IsNonstandardElement t := by
  by_contra! h
  have hsurj : Function.Surjective (Nat.cast : ℕ → K) := fun t ↦ by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, t ≤ n := by
      have h₁ := h t
      unfold IsNonstandardElement at h₁
      push Not at h₁
      exact h₁
    obtain ⟨m, hm⟩ := eq_nat_of_le_nat hn
    exact ⟨m, hm.symm⟩
  let I : ℕ ≃ K := .ofBijective _ ⟨Nat.cast_injective, hsurj⟩
  have h₁ : ℕ ≡ₑ[ℒₒᵣ] K := .of_equiv I (fun R v₁ v₂ hv ↦ by
    obtain rfl : (fun i ↦ I (v₁ i)) = v₂ := funext hv
    cases R
    · exact (Nat.cast_inj (R := K)).symm
    · exact (Nat.cast_lt (α := K)).symm) fun f v₁ v₂ hv ↦ by
    obtain rfl : (fun i ↦ I (v₁ i)) = v₂ := funext hv
    cases f
    · exact Nat.cast_zero (R := K)
    · exact Nat.cast_one (R := K)
    · exact Nat.cast_add (R := K) _ _
    · exact Nat.cast_mul (α := K) _ _
  exact hK (h₁.models.mp hγ)

/-- The elements that are definable without parameters form a submodel. -/
theorem exists_definable_submodel (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    ∃ K : Submodel V, (K : Set V).Countable ∧
      ∀ y ∈ K, ∃ f : (Fin 0 → V) → V, DefFun f ∧ y = f ![] := by
  refine ⟨⟨{y | ∃ f : (Fin 0 → V) → V, DefFun f ∧ y = f ![]}, fun {n} h hh v hv ↦ ?_⟩, ?_,
    fun y hy ↦ hy⟩
  · choose f hf hfv using hv
    exact ⟨fun w ↦ h fun i ↦ f i w, hh.comp hf, congrArg h (funext hfv)⟩
  · obtain ⟨g, hg⟩ := exists_enum_defFun V 0
    refine (Set.countable_range fun i ↦ g i ![]).mono ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨i, rfl⟩ := hg f hf
    exact ⟨i, rfl⟩

/-- Let `Y ∈ X` be the set of the Gödel numbers of the sentences that are true in `V`. Then `X`
contains the set of the natural numbers with a property that is definable without parameters. -/
theorem setOf_natCast_mem (hX : IsScottSet X) {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {Y : Set ℕ} (hY : Y ∈ X) (hV : ∀ σ : ArithmeticSentence, V↓[ℒₒᵣ] ⊧ σ ↔ encode σ ∈ Y)
    {P : V → Prop} (hP : DefPred fun v : Fin 1 → V ↦ P (v 0)) : {n : ℕ | P n} ∈ X := by
  classical
  obtain ⟨φ, hφ⟩ := hP
  have h₁ : Computable fun n : ℕ ↦
      encode (φ/[(↑n : ArithmeticSemiterm Empty 0)] : ArithmeticSentence) := by
    have h₂ : Computable fun n : ℕ ↦ substNumeral (⌜φ⌝ : ℕ) n :=
      computable_iff_sigma1.mpr (by definability)
    refine h₂.of_eq fun n ↦ ?_
    rw [← Sentence.quote_eq_encode_nat]
    simp [substNumeral, Sentence.quote_def, Semiformula.quote_def,
      Rewriting.emb_subst_eq_subst_coe₁]
  refine hX.mem_iff_compIn.mpr ((hX.comp (hX.mem_iff_compIn.mp hY) (hX.compIn h₁)).of_eq
    fun n ↦ decide_eq_decide.mpr ((hV _).symm.trans ?_))
  refine Iff.trans ?_ (hφ ![(n : V)])
  simp [models_iff]

/-- **The first model.** For every Scott set `X` there are a countably saturated model of Peano
arithmetic and a countable nonstandard submodel whose standard system is contained in `X`. -/
theorem exists_start (hX : IsScottSet X) :
    ∃ (V : Type) (_ : ORingStructure V) (_ : V↓[ℒₒᵣ] ⊧* 𝗣𝗔) (K : Submodel V),
      CountablySaturated V ∧ (K : Set V).Countable ∧ (∃ t ∈ K, IsNonstandardElement t) ∧
        K.standardSystem ⊆ X := by
  obtain ⟨γ, hγ, hγ'⟩ := exists_true_but_unprovable_sentence_of_RE_of_consistent 𝗣𝗔
  obtain ⟨Y, hY, hY'⟩ := exists_completion hX hγ'
  obtain ⟨M, _, _, hMγ, hM⟩ := exists_model_of_completion hY'
  obtain ⟨V, _, _, j, hj, hV⟩ := exists_saturated M
  obtain ⟨K, hK, hKd⟩ := exists_definable_submodel V
  refine ⟨V, inferInstance, inferInstance, K, hV, hK, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := exists_isNonstandardElement (K := K) hγ
      (by rwa [K.isElementary_val.models_iff, ← hj.models_iff])
    exact ⟨t, t.2, (K.isElementary_val.isNonstandardElement_iff t).mpr ht⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨f, hf, rfl⟩ := hKd y hy
    refine setOf_natCast_mem hX hY (fun σ ↦ (hj.models_iff σ).symm.trans (hM σ))
      (P := fun x ↦ x ∈ f ![]) ?_
    have h₁ : DefFun fun _ : Fin 1 → V ↦ f ![] := hf.comp (F := fun _ ↦ ![]) fun i ↦ i.elim0
    show_definable [h₁]

end P0030
