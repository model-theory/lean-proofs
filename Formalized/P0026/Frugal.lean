module

public import Formalized.P0026.Truth
public import Formalized.Vendor.AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Normalization

/-!
# P0026: every sentence has a frugal companion

A sentence of the language `Lf = {+, ·, =, <}` contains no closed terms. For every sentence `σ` of
`ℒₒᵣ` in the sense of `M` there is such a sentence `τ` that has the same truth value in every full
truth class: replace the constants `0` and `1` in `σ` by two new variables `x` and `y`; if `p(x, y)`
is the result, then `τ` is `∃ y ∃ x ((x + x = x ∧ y · y = y ∧ x ≠ y) ∧ p(x, y))`. The relation
`Sharp σ τ` says that `τ` is this companion of `σ`.

* `exists_sharp`: every sentence has a companion. Under `n` quantifiers of `σ`, the new variables
  are `#n` and `#(n + 1)`. So we show by induction on a formula `p` with the variables
  `#0, …, #(n - 1)` that `p` is `p'[#0, …, #(n - 1), 0, 1]` for a formula `p'` of `Lf`.
* `Sharp.mem_iff`: a full truth class `T` contains `τ` if and only if it contains `σ`. The first
  three conjuncts are true only for the values `x = 0` and `y = 1`.
* `mem_sent_formOmega`, `mem_sent_frugOmega`: the sentences of `Lf` belong to the two sets of
  sentences which occur in the counterexamples.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {T Δ : Set M} {σ τ : M}

/-- `x + x = x ∧ y · y = y ∧ x ≠ y`: this says that `x = 0` and `y = 1`. -/
def baseF : Semisentence Lf 2 := “x y. x + x = x ∧ y * y = y ∧ x ≠ y”

/-- `τ` is the frugal companion of the sentence `σ`: the constants `0` and `1` are replaced by
variables, and `τ` says that these variables have the values `0` and `1`. -/
def Sharp (σ τ : M) : Prop :=
  ∃ p ≤ τ, Lf.IsSemisentence 2 p ∧ σ = subst ℒₒᵣ ?[(𝟎 : M), (𝟏 : M)] p ∧ τ = ^∃ ^∃ (⌜baseF⌝ ^⋏ p)

instance Sharp.definable : 𝚺ᴬ₁-Relation (Sharp : M → M → Prop) := by
  unfold Sharp
  definability

/-! ## The language without constants -/

private lemma func_def_frugal :
    Lf.isFunc = .mkSigma “k f. (k = 2 ∧ f = 0) ∨ (k = 2 ∧ f = 1)” := rfl

private lemma rel_def_frugal :
    Lf.isRel = .mkSigma “k r. (k = 2 ∧ r = 0) ∨ (k = 2 ∧ r = 1)” := rfl

lemma isFunc_frugal_iff {k f : M} : Lf.IsFunc k f ↔
    (k = 2 ∧ f = (Arithmetic.addIndex : M)) ∨ (k = 2 ∧ f = (Arithmetic.mulIndex : M)) := by
  have h₀ : (Arithmetic.addIndex : M) = 0 := rfl
  have h₁ : (Arithmetic.mulIndex : M) = 1 := by simp [Arithmetic.mulIndex]; rfl
  rw [isFunc_def (L := Lf), func_def_frugal]
  simp [h₀, h₁]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
lemma isRel_frugal_iff {k R : M} : Lf.IsRel k R ↔ (ℒₒᵣ).IsRel k R := by
  rw [isRel_def (L := Lf), rel_def_frugal, isRel_def (L := ℒₒᵣ)]
  rfl

lemma isFunc_of_frugal {k f : M} (h : Lf.IsFunc k f) : (ℒₒᵣ).IsFunc k f := by
  rcases isFunc_frugal_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

section atomic

variable {L : Language} [L.Encodable] [L.LORDefinable] {n k R v : M}

lemma isSemisentence_rel_iff : L.IsSemisentence n (^rel k R v) ↔
    L.IsRel k R ∧ len v = k ∧ ∀ i < k, L.IsClosedSemiterm n v.[i] := by
  constructor
  · intro h
    obtain ⟨hR, hv⟩ := IsSemiformula.rel.mp h.isSemiformula
    have h' := h.freeVariables_eq
    rw [freeVariables_rel hR hv.isUTerm, termFreeVariablesVec_eq_empty_iff hv.isUTerm] at h'
    exact ⟨hR, hv.lh, fun i hi ↦ ⟨hv.nth hi, h' i hi⟩⟩
  · rintro ⟨hR, hl, h⟩
    have hv : IsSemitermVec L k n v := IsSemitermVec.iff.mpr ⟨hl, fun i hi ↦ (h i hi).isSemiterm⟩
    refine ⟨IsSemiformula.rel.mpr ⟨hR, hv⟩, ?_⟩
    rw [freeVariables_rel hR hv.isUTerm, termFreeVariablesVec_eq_empty_iff hv.isUTerm]
    exact fun i hi ↦ (h i hi).termFreeVariables_eq

lemma isSemisentence_nrel_iff : L.IsSemisentence n (^nrel k R v) ↔
    L.IsRel k R ∧ len v = k ∧ ∀ i < k, L.IsClosedSemiterm n v.[i] := by
  constructor
  · intro h
    obtain ⟨hR, hv⟩ := IsSemiformula.nrel.mp h.isSemiformula
    have h' := h.freeVariables_eq
    rw [freeVariables_nrel hR hv.isUTerm, termFreeVariablesVec_eq_empty_iff hv.isUTerm] at h'
    exact ⟨hR, hv.lh, fun i hi ↦ ⟨hv.nth hi, h' i hi⟩⟩
  · rintro ⟨hR, hl, h⟩
    have hv : IsSemitermVec L k n v := IsSemitermVec.iff.mpr ⟨hl, fun i hi ↦ (h i hi).isSemiterm⟩
    refine ⟨IsSemiformula.nrel.mpr ⟨hR, hv⟩, ?_⟩
    rw [freeVariables_nrel hR hv.isUTerm, termFreeVariablesVec_eq_empty_iff hv.isUTerm]
    exact fun i hi ↦ (h i hi).termFreeVariables_eq

end atomic

lemma isClosedSemiterm_of_frugal {n t : M} (h : Lf.IsClosedSemiterm n t) :
    (ℒₒᵣ).IsClosedSemiterm n t := by
  have ht := h.isSemiterm
  revert h
  induction ht using IsSemiterm.induction 𝚷 with
  | definable => definability
  | bvar z hz => simp
  | fvar x => exact fun h ↦ absurd h (Language.IsClosedSemiterm.not_fvar x)
  | func k f v hf hv ih =>
    intro h
    have hc := (Language.IsClosedSemiterm.func_iff hf hv.isUTerm).mp h
    have hv' : IsSemitermVec ℒₒᵣ k n v :=
      IsSemitermVec.iff.mpr ⟨hv.lh, fun i hi ↦ (ih i hi (hc i hi)).isSemiterm⟩
    exact (Language.IsClosedSemiterm.func_iff (isFunc_of_frugal hf) hv'.isUTerm).mpr
      fun i hi ↦ ih i hi (hc i hi)

/-- The formulas of `Lf` without free variables are formulas of `ℒₒᵣ`. -/
theorem isSemisentence_of_frugal {n p : M} (h : Lf.IsSemisentence n p) :
    (ℒₒᵣ).IsSemisentence n p := by
  have hp := h.isSemiformula
  revert h
  induction hp using IsSemiformula.pi1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    intro h
    obtain ⟨-, hl, hc⟩ := isSemisentence_rel_iff.mp h
    exact isSemisentence_rel_iff.mpr
      ⟨isRel_frugal_iff.mp hR, hl, fun i hi ↦ isClosedSemiterm_of_frugal (hc i hi)⟩
  | nrel n k R v hR hv =>
    intro h
    obtain ⟨-, hl, hc⟩ := isSemisentence_nrel_iff.mp h
    exact isSemisentence_nrel_iff.mpr
      ⟨isRel_frugal_iff.mp hR, hl, fun i hi ↦ isClosedSemiterm_of_frugal (hc i hi)⟩
  | verum n => simp
  | falsum n => simp
  | and n p q hp hq ihp ihq => simpa using fun hp hq ↦ ⟨ihp hp, ihq hq⟩
  | or n p q hp hq ihp ihq => simpa using fun hp hq ↦ ⟨ihp hp, ihq hq⟩
  | all n p hp ih => simpa using ih
  | exs n p hp ih => simpa using ih

theorem isSentence_of_frugal (h : Lf.IsSentence σ) : (ℒₒᵣ).IsSentence σ :=
  isSemisentence_of_frugal h

/-! ## The vectors of terms `#0, …, #(n - 1), 0, 1` -/

/-- The vector of terms `#0, …, #(n - 1), 0, 1`. -/
noncomputable def baseVec (n : M) : M := concat (concat (bvarVec 0 n) 𝟎) 𝟏

instance baseVec.definable : 𝚺ᴬ₁-Function₁ (baseVec : M → M) := by
  unfold baseVec
  definability

@[simp]
lemma len_baseVec (n : M) : len (baseVec n) = n + 2 := by
  simp [baseVec, add_assoc, one_add_one_eq_two]

lemma nth_baseVec_of_lt {n i : M} (hi : i < n) : (baseVec n).[i] = ^#i := by
  unfold baseVec
  rw [concat_nth_lt _ _ (by simpa using lt_trans hi (lt_add_one n)),
    concat_nth_lt _ _ (by simpa using hi), nth_bvarVec 0 n i hi, zero_add]

@[simp]
lemma nth_baseVec_self (n : M) : (baseVec n).[n] = 𝟎 := by
  unfold baseVec
  rw [concat_nth_lt _ _ (by simp), concat_nth_len' _ _ (by simp)]

@[simp]
lemma nth_baseVec_succ_self (n : M) : (baseVec n).[n + 1] = 𝟏 := by
  unfold baseVec
  rw [concat_nth_len' _ _ (by simp)]

lemma baseVec_zero : baseVec (0 : M) = ?[(𝟎 : M), (𝟏 : M)] := by simp [baseVec]

private lemma lt_add_two_cases {n i : M} (hi : i < n + 2) : i < n ∨ i = n ∨ i = n + 1 := by
  rw [← one_add_one_eq_two, ← add_assoc] at hi
  rcases (lt_succ_iff_le.mp hi).lt_or_eq with h | h
  · exact (lt_succ_iff_le.mp h).lt_or_eq.imp_right Or.inl
  · exact Or.inr (Or.inr h)

lemma isSemitermVec_baseVec (n : M) : IsSemitermVec ℒₒᵣ (n + 2) n (baseVec n) := by
  refine IsSemitermVec.iff.mpr ⟨by simp, fun i hi ↦ ?_⟩
  rcases lt_add_two_cases hi with h | rfl | rfl
  · simpa [nth_baseVec_of_lt h] using h
  · simp
  · simp

/-- Below a quantifier the vector for `n` becomes the vector for `n + 1`. -/
lemma qVec_baseVec (n : M) : qVec ℒₒᵣ (baseVec n) = baseVec (n + 1) := by
  have hw := (isSemitermVec_baseVec n).isUTerm
  apply nth_ext' (n + 2 + 1) (len_qVec hw) (by simp [add_right_comm])
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [nth_qVec_zero, nth_baseVec_of_lt (by simp)]
  · have hi : i < n + 2 := by simpa using hi
    rw [nth_qVec_succ hw hi]
    rcases lt_add_two_cases hi with h | rfl | rfl
    · rw [nth_baseVec_of_lt h, nth_baseVec_of_lt (by simpa using h), termBShift_bvar]
    · simp [termBShift_zero]
    · simp [termBShift_zero]

/-! ## The constants are replaced by variables -/

private lemma exists_frugal_pair {n t u : M}
    (ht : ∃ t', Lf.IsClosedSemiterm (n + 2) t' ∧ termSubst ℒₒᵣ (baseVec n) t' = t)
    (hu : ∃ u', Lf.IsClosedSemiterm (n + 2) u' ∧ termSubst ℒₒᵣ (baseVec n) u' = u) :
    ∃ v : M, IsUTermVec Lf 2 v ∧ IsUTermVec ℒₒᵣ 2 v ∧ (∀ i < 2, Lf.IsClosedSemiterm (n + 2) v.[i]) ∧
      termSubstVec ℒₒᵣ 2 (baseVec n) v = ?[t, u] := by
  obtain ⟨t', ht', rfl⟩ := ht
  obtain ⟨u', hu', rfl⟩ := hu
  have ht := (isClosedSemiterm_of_frugal ht').isSemiterm.isUTerm
  have hu := (isClosedSemiterm_of_frugal hu').isSemiterm.isUTerm
  refine ⟨?[t', u'], by simp [ht'.isSemiterm.isUTerm, hu'.isSemiterm.isUTerm], by simp [ht, hu],
    fun i hi ↦ ?_, termSubstVec_cons₂ ht hu⟩
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hi) with rfl | rfl
  · simpa using ht'
  · simpa using hu'

/-- Every term of `ℒₒᵣ` without free variables arises from a term of `Lf` if `0` and `1` are
substituted for two new variables. -/
lemma exists_frugal_term {n t : M} (h : (ℒₒᵣ).IsClosedSemiterm n t) :
    ∃ t', Lf.IsClosedSemiterm (n + 2) t' ∧ termSubst ℒₒᵣ (baseVec n) t' = t := by
  have ht := h.isSemiterm
  revert h
  induction ht using IsSemiterm.induction 𝚺 with
  | definable => definability
  | bvar z hz =>
    intro _
    exact ⟨^#z, by simpa using lt_trans hz (by simp),
      by rw [termSubst_bvar, nth_baseVec_of_lt hz]⟩
  | fvar x => exact fun h ↦ absurd h (Language.IsClosedSemiterm.not_fvar x)
  | func k f v hf hv ih =>
    intro h
    have hc := (Language.IsClosedSemiterm.func_iff hf hv.isUTerm).mp h
    have key : ∀ g : M, Lf.IsFunc 2 g → k = 2 →
        ∃ t', Lf.IsClosedSemiterm (n + 2) t' ∧ termSubst ℒₒᵣ (baseVec n) t' = ^func 2 g v := by
      rintro g hg rfl
      obtain ⟨t, u, -, -, rfl⟩ := IsUTermVec.two_iff.mp hv.isUTerm
      obtain ⟨v', hv₁, hv₂, hv₃, hv₄⟩ := exists_frugal_pair (n := n) (t := t) (u := u)
        (by simpa using ih 0 (by simp) (hc 0 (by simp)))
        (by simpa using ih 1 (by simp) (hc 1 (by simp)))
      refine ⟨^func 2 g v', (Language.IsClosedSemiterm.func_iff hg hv₁).mpr hv₃, ?_⟩
      rw [termSubst_func (isFunc_of_frugal hg) hv₂, hv₄]
    rcases Arithmetic.isFunc_iff_LOR.mp hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    · obtain rfl : v = 0 := by simpa using hv.lh
      refine ⟨^#n, by simp, ?_⟩
      rw [termSubst_bvar, nth_baseVec_self, Arithmetic.qqZero_eq_qqFunc]
      rfl
    · obtain rfl : v = 0 := by simpa using hv.lh
      refine ⟨^#(n + 1), by simp, ?_⟩
      rw [termSubst_bvar, nth_baseVec_succ_self, Arithmetic.qqOne_eq_qqFunc]
      rfl
    · obtain rfl := hk
      exact key _ (isFunc_frugal_iff.mpr (Or.inl ⟨rfl, rfl⟩)) rfl
    · obtain rfl := hk
      exact key _ (isFunc_frugal_iff.mpr (Or.inr ⟨rfl, rfl⟩)) rfl

private lemma exists_frugal_vec {n k R v : M} (hR : (ℒₒᵣ).IsRel k R)
    (hv : IsSemitermVec ℒₒᵣ k n v) (hc : ∀ i < k, (ℒₒᵣ).IsClosedSemiterm n v.[i]) :
    ∃ v' : M, IsUTermVec ℒₒᵣ k v' ∧ len v' = k ∧ (∀ i < k, Lf.IsClosedSemiterm (n + 2) v'.[i]) ∧
      termSubstVec ℒₒᵣ k (baseVec n) v' = v := by
  obtain rfl : k = 2 := by
    rcases Arithmetic.isRel_iff_LOR.mp hR with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  obtain ⟨t, u, -, -, rfl⟩ := IsUTermVec.two_iff.mp hv.isUTerm
  obtain ⟨v', -, hv₂, hv₃, hv₄⟩ := exists_frugal_pair (n := n) (t := t) (u := u)
    (by simpa using exists_frugal_term (hc 0 (by simp)))
    (by simpa using exists_frugal_term (hc 1 (by simp)))
  exact ⟨v', hv₂, hv₂.lh.symm, hv₃, hv₄⟩

/-- Every formula of `ℒₒᵣ` without free variables arises from a formula of `Lf` if `0` and `1` are
substituted for two new variables. -/
theorem exists_frugal_formula {n p : M} (h : (ℒₒᵣ).IsSemisentence n p) :
    ∃ p', Lf.IsSemisentence (n + 2) p' ∧ subst ℒₒᵣ (baseVec n) p' = p := by
  have hp := h.isSemiformula
  have huf {n p : M} (h : Lf.IsSemisentence n p) : IsUFormula ℒₒᵣ p :=
    (isSemisentence_of_frugal h).isSemiformula.isUFormula
  revert h
  induction hp using IsSemiformula.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    intro h
    obtain ⟨v', hv₁, hv₂, hv₃, rfl⟩ := exists_frugal_vec hR hv (isSemisentence_rel_iff.mp h).2.2
    exact ⟨^rel k R v', isSemisentence_rel_iff.mpr ⟨isRel_frugal_iff.mpr hR, hv₂, hv₃⟩,
      substs_rel hR hv₁⟩
  | nrel n k R v hR hv =>
    intro h
    obtain ⟨v', hv₁, hv₂, hv₃, rfl⟩ := exists_frugal_vec hR hv (isSemisentence_nrel_iff.mp h).2.2
    exact ⟨^nrel k R v', isSemisentence_nrel_iff.mpr ⟨isRel_frugal_iff.mpr hR, hv₂, hv₃⟩,
      substs_nrel hR hv₁⟩
  | verum n => exact fun _ ↦ ⟨^⊤, by simp⟩
  | falsum n => exact fun _ ↦ ⟨^⊥, by simp⟩
  | and n p q hp hq ihp ihq =>
    intro h
    obtain ⟨p', hp', rfl⟩ := ihp (Language.IsSemisentence.and_iff.mp h).1
    obtain ⟨q', hq', rfl⟩ := ihq (Language.IsSemisentence.and_iff.mp h).2
    exact ⟨p' ^⋏ q', Language.IsSemisentence.and_iff.mpr ⟨hp', hq'⟩, substs_and (huf hp') (huf hq')⟩
  | or n p q hp hq ihp ihq =>
    intro h
    obtain ⟨p', hp', rfl⟩ := ihp (Language.IsSemisentence.or_iff.mp h).1
    obtain ⟨q', hq', rfl⟩ := ihq (Language.IsSemisentence.or_iff.mp h).2
    exact ⟨p' ^⋎ q', Language.IsSemisentence.or_iff.mpr ⟨hp', hq'⟩, substs_or (huf hp') (huf hq')⟩
  | all n p hp ih =>
    intro h
    obtain ⟨p', hp', rfl⟩ := ih (Language.IsSemisentence.all_iff.mp h)
    rw [add_right_comm] at hp'
    exact ⟨^∀ p', Language.IsSemisentence.all_iff.mpr hp',
      by rw [substs_all (huf hp'), qVec_baseVec]⟩
  | exs n p hp ih =>
    intro h
    obtain ⟨p', hp', rfl⟩ := ih (Language.IsSemisentence.exs_iff.mp h)
    rw [add_right_comm] at hp'
    exact ⟨^∃ p', Language.IsSemisentence.exs_iff.mpr hp',
      by rw [substs_ex (huf hp'), qVec_baseVec]⟩

/-- Every sentence has a frugal companion. -/
theorem exists_sharp (hσ : (ℒₒᵣ).IsSentence σ) : ∃ τ, Sharp σ τ := by
  obtain ⟨p, hp, h⟩ := exists_frugal_formula hσ
  rw [zero_add] at hp
  rw [baseVec_zero] at h
  exact ⟨^∃ ^∃ (⌜baseF⌝ ^⋏ p), p,
    (lt_trans (lt_K!_right _ _) (lt_trans (lt_exists _) (lt_exists _))).le, hp, h.symm, rfl⟩

lemma isSemisentence_quote_baseF : Lf.IsSemisentence (2 : M) ⌜baseF⌝ := by
  simpa using Language.IsSemisentence.quote (V := M) baseF

theorem Sharp.isSentence (h : Sharp σ τ) : Lf.IsSentence τ := by
  obtain ⟨p, -, hp, -, rfl⟩ := h
  simpa [zero_add, one_add_one_eq_two] using ⟨isSemisentence_quote_baseF, hp⟩

/-! ## The companion has the same truth value -/

section quote

variable (t u : ClosedSemiterm Lf 2)

private lemma quote_eq_frugal : (⌜(“!!t = !!u” : Semisentence Lf 2)⌝ : M) = ⌜t⌝ ^= ⌜u⌝ := rfl

private lemma quote_ne_frugal : (⌜(“!!t ≠ !!u” : Semisentence Lf 2)⌝ : M) = ⌜t⌝ ^≠ ⌜u⌝ := rfl

private lemma quote_add_frugal : (⌜(‘!!t + !!u’ : ClosedSemiterm Lf 2)⌝ : M) = ⌜t⌝ ^+ ⌜u⌝ := rfl

private lemma quote_mul_frugal : (⌜(‘!!t * !!u’ : ClosedSemiterm Lf 2)⌝ : M) = ⌜t⌝ ^* ⌜u⌝ := rfl

end quote

lemma quote_baseF : (⌜baseF⌝ : M) =
    ((^#0 ^+ ^#0) ^= ^#0) ^⋏ (((^#1 ^* ^#1) ^= ^#1) ^⋏ (^#0 ^≠ ^#1)) := by
  unfold baseF
  rw [Sentence.quote_and, Sentence.quote_and, quote_eq_frugal, quote_eq_frugal, quote_ne_frugal,
    quote_add_frugal, quote_mul_frugal]
  simp

private lemma isSentence_subst_numeral₂ {φ : M} (hφ : (ℒₒᵣ).IsSemisentence 2 φ) (a b : M) :
    (ℒₒᵣ).IsSentence (subst ℒₒᵣ (?[numeral b, numeral a] : M) φ) :=
  hφ.subst (by simp) (by simp [Arithmetic.numeral_shift])

/-- Two existential quantifiers in front of a formula: the witness for the outer one is the second
entry of the substitution. -/
lemma IsFullTruthClass.exs_exs_mem_iff (hT : IsFullTruthClass T) {φ : M}
    (hφ : (ℒₒᵣ).IsSemisentence 2 φ) :
    ^∃ ^∃ φ ∈ T ↔ ∃ a b : M, subst ℒₒᵣ (?[numeral b, numeral a] : M) φ ∈ T := by
  have hφ' : (ℒₒᵣ).IsSemisentence (1 + 1) φ := by rwa [one_add_one_eq_two]
  have hw (a : M) : IsSemitermVec ℒₒᵣ 1 0 (?[numeral a] : M) := by simp
  rw [hT.exs_iff _ (Language.IsSemisentence.exs_iff.mpr hφ')]
  apply exists_congr
  intro a
  have hψ : (ℒₒᵣ).IsSemisentence 1 (subst ℒₒᵣ (qVec ℒₒᵣ (?[numeral a] : M)) φ) := by
    rw [qVec_closed (by simp)]
    exact hφ.subst (by simp) (by simp [Arithmetic.numeral_shift])
  rw [substs1, substs_ex hφ.isSemiformula.isUFormula, hT.exs_iff _ hψ]
  apply exists_congr
  intro b
  rw [substs1_subst_qVec (hw a) hφ'.isSemiformula (by simp)]

/-- The formula `x + x = x ∧ y · y = y ∧ x ≠ y` is true of `x = b` and `y = a` if and only if
`b = 0` and `a = 1`. -/
lemma IsFullTruthClass.baseF_mem_iff (hT : IsFullTruthClass T) (a b : M) :
    subst ℒₒᵣ (?[numeral b, numeral a] : M) ⌜baseF⌝ ∈ T ↔ b = 0 ∧ a = 1 := by
  have ha : (ℒₒᵣ).IsClosedTerm (numeral a) := .numeral 0 a
  have hb : (ℒₒᵣ).IsClosedTerm (numeral b) := .numeral 0 b
  have hadd : (ℒₒᵣ).IsClosedTerm (numeral b ^+ numeral b) := .of_termShift_eq
    (by simp [Arithmetic.qqAdd]) (by simp [Arithmetic.qqAdd, Arithmetic.numeral_shift])
  have hmul : (ℒₒᵣ).IsClosedTerm (numeral a ^* numeral a) := .of_termShift_eq
    (by simp [Arithmetic.qqMul]) (by simp [Arithmetic.qqMul, Arithmetic.numeral_shift])
  have hs : subst ℒₒᵣ (?[numeral b, numeral a] : M) ⌜baseF⌝ =
      ((numeral b ^+ numeral b) ^= numeral b) ^⋏
        (((numeral a ^* numeral a) ^= numeral a) ^⋏ (numeral b ^≠ numeral a)) := by
    rw [quote_baseF]
    simp [Arithmetic.qqAdd, Arithmetic.qqMul, Arithmetic.qqEQ, Arithmetic.qqNEQ]
  have hB := isSentence_subst_numeral₂
    (isSemisentence_of_frugal (isSemisentence_quote_baseF (M := M))) a b
  rw [hs] at hB ⊢
  obtain ⟨h₁, h₂₃⟩ := Language.IsSemisentence.and_iff.mp hB
  obtain ⟨h₂, h₃⟩ := Language.IsSemisentence.and_iff.mp h₂₃
  have hne : (numeral b ^≠ numeral a) = neg ℒₒᵣ (numeral b ^= numeral a) :=
    (Arithmetic.neg_eq hb.isSemiterm.isUTerm ha.isSemiterm.isUTerm).symm
  rw [hT.and_iff _ _ h₁ h₂₃, hT.and_iff _ _ h₂ h₃, hne,
    hT.neg_iff _ (Language.IsSemisentence.neg_iff.mp (hne ▸ h₃)), hT.eq_iff _ _ hadd hb,
    hT.eq_iff _ _ hmul ha, hT.eq_iff _ _ hb ha,
    termVal_add hb.isSemiterm.isUTerm hb.isSemiterm.isUTerm,
    termVal_mul ha.isSemiterm.isUTerm ha.isSemiterm.isUTerm, termVal_numeral, termVal_numeral]
  constructor
  · rintro ⟨h0, h1, hab⟩
    obtain rfl : b = 0 := by simpa using h0
    exact ⟨rfl, (mul_eq_left₀ (Ne.symm hab)).mp h1⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- A sentence and its frugal companion have the same truth value. -/
theorem Sharp.mem_iff (hT : IsFullTruthClass T) (h : Sharp σ τ) : τ ∈ T ↔ σ ∈ T := by
  obtain ⟨p, -, hp, rfl, rfl⟩ := h
  have hB := isSemisentence_of_frugal (isSemisentence_quote_baseF (M := M))
  have hp := isSemisentence_of_frugal hp
  have key (a b : M) : subst ℒₒᵣ (?[numeral b, numeral a] : M) (⌜baseF⌝ ^⋏ p) ∈ T ↔
      (b = 0 ∧ a = 1) ∧ subst ℒₒᵣ (?[numeral b, numeral a] : M) p ∈ T := by
    rw [substs_and hB.isSemiformula.isUFormula hp.isSemiformula.isUFormula,
      hT.and_iff _ _ (isSentence_subst_numeral₂ hB a b) (isSentence_subst_numeral₂ hp a b),
      hT.baseF_mem_iff]
  rw [hT.exs_exs_mem_iff (Language.IsSemisentence.and_iff.mpr ⟨hB, hp⟩)]
  simp only [key]
  constructor
  · rintro ⟨a, b, ⟨rfl, rfl⟩, h⟩
    simpa using h
  · intro h
    exact ⟨1, 0, ⟨rfl, rfl⟩, by simpa using h⟩

/-! ## Frugal sentences belong to the two sets of the counterexamples -/

/-- A substitution for free variables does not change a sentence. -/
lemma fvSubst_zero_of_isSentence (hσ : (ℒₒᵣ).IsSentence σ) : fvSubst ℒₒᵣ 0 σ = σ := by
  have hw : IsSemitermVec ℒₒᵣ (len (fvarVec σ)) 0 (fvarVec σ) := by
    simpa using isSemitermVec_fvarVec σ 0
  have h : fvSubst ℒₒᵣ (fvarVec σ) σ = σ :=
    fvSubst_eq_self (fun x hx ↦ ⟨by simpa using hx, nth_fvarVec σ x hx⟩) hσ.isSemiformula le_rfl
  calc fvSubst ℒₒᵣ 0 σ = fvSubst ℒₒᵣ (fvarVec σ) σ := by
        refine fvSubst_eq_of_shift_eq hw (fun x hx hc ↦ ?_) hσ.isSemiformula le_rfl
          (by rw [h, hσ.shift_eq])
        rw [termFvSubst_fvar, ite_eq_left (by simpa using hx), nth_fvarVec σ x hx,
          termShift_fvar] at hc
        simp at hc
    _ = σ := h

theorem mem_sent_formOmega (hσ : Lf.IsSentence σ) : σ ∈ Sent (FormOmega M) := by
  have h := isSentence_of_frugal hσ
  exact ⟨σ, ⟨h.isSemiformula, by simp [h.freeVariables_eq]⟩, 0, by simp,
    by simp [h.freeVariables_eq], (fvSubst_zero_of_isSentence h).symm⟩

theorem mem_sent_frugOmega (hσ : Lf.IsSentence σ) : σ ∈ Sent (FrugOmega M) := by
  have h := isSentence_of_frugal hσ
  exact ⟨σ, ⟨hσ.isSemiformula, by simp [hσ.freeVariables_eq]⟩, 0, by simp,
    by simp [h.freeVariables_eq], (fvSubst_zero_of_isSentence h).symm⟩

end P0026
