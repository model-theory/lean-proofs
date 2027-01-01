module

public import Formalized.Common.PeanoMathlib.Extension
public import Formalized.Common.PeanoMathlib.Model
public import Formalized.P0029.Defs
public import Formalized.P0029.Evaluate

/-!
# P0029: the definitions with Mathlib alone

The notions of `Formalized.P0029.Defs` agree with those of `Formalized.P0029.Syntax`. So a full
satisfaction class in the sense of `PA.IsFullSatisfactionClass` is the same as a set of sentences
with the properties that are used in `Formalized.P0029.Evaluate`
(`P0029.isFullSatisfactionClass_iff`).

* `P0029.isFormula_iff`, `P0029.isSentence_iff`: the formulas and the sentences are the same.
* `P0029.isSubstitution_sub`: there is a substitution function for every variable and every name.
* `P0029.eq_sub_of_isSubstitution`: two such functions have the same values for all formulas.
* `P0029.exists_undefinable`: every model with a full satisfaction class has an undefinable class.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0029

attribute [local instance] PA.models_peano

variable {M : Type*} [PA.Model M]

theorem pair_eq (x y : M) : PA.pair x y = ⟪x, y⟫ := by
  rw [PA.pair, Arithmetic.pair]
  by_cases h : x < y
  · rw [ite_eq_left h, ite_eq_left (show _ from h)]
  · rw [ite_eq_right h, ite_eq_right (show _ from h)]

omit [PA.Model M] in
/-- The numerals depend only on `0`, `1` and the addition. -/
theorem ofNat_congr (A B : CommSemiring M) (h₀ : A.toZero = B.toZero) (h₁ : A.toOne = B.toOne)
    (h : A.toAdd = B.toAdd) (n : ℕ) [n.AtLeastTwo] :
    (letI := A; (ofNat(n) : M)) = (letI := B; (ofNat(n) : M)) :=
  (letI := A; (Nat.cast_ofNat (R := M) (n := n)).symm).trans
    ((PA.natCast_congr A B h₀ h₁ h n).trans (letI := B; Nat.cast_ofNat (R := M) (n := n)))

/-- The numerals of `PA.Model M` and of Foundation are the same elements of `M`. -/
theorem ofNat_eq (n : ℕ) [n.AtLeastTwo] :
    (letI := PA.Model.toCommSemiring (M := M); (ofNat(n) : M)) =
      (letI := instCommSemiring_foundation (M := M); (ofNat(n) : M)) :=
  ofNat_congr PA.Model.toCommSemiring instCommSemiring_foundation rfl rfl rfl n

section

variable (i a s t u φ ψ : M)

theorem var_eq : PA.Syntax.var i = Code.var i := pair_eq 0 i

theorem name_eq : PA.Syntax.name a = Code.name a := pair_eq 1 a

theorem eq_eq : PA.Syntax.eq s t = Code.eq s t := by
  rw [PA.Syntax.eq, pair_eq, pair_eq]
  rfl

theorem add_eq : PA.Syntax.add s t u = Code.add s t u := by
  rw [PA.Syntax.add, pair_eq, pair_eq, pair_eq]
  rfl

theorem mul_eq : PA.Syntax.mul s t u = Code.mul s t u := by
  rw [PA.Syntax.mul, pair_eq, pair_eq, pair_eq, Code.mul]
  exact congrArg (⟪·, _⟫) (ofNat_eq 2)

theorem neg_eq : PA.Syntax.neg φ = Code.neg φ := by
  rw [PA.Syntax.neg, pair_eq, Code.neg]
  exact congrArg (⟪·, _⟫) (ofNat_eq 3)

theorem or_eq : PA.Syntax.or φ ψ = Code.or φ ψ := by
  rw [PA.Syntax.or, pair_eq, pair_eq, Code.or]
  exact congrArg (⟪·, _⟫) (ofNat_eq 4)

theorem ex_eq : PA.Syntax.ex i φ = Code.ex i φ := by
  rw [PA.Syntax.ex, pair_eq, pair_eq, Code.ex]
  exact congrArg (⟪·, _⟫) (ofNat_eq 5)

theorem isTerm_iff : PA.IsTerm t ↔ Term t := by
  simp only [PA.IsTerm, var_eq, name_eq, term_iff]

theorem substTerm_eq : PA.substTerm i a t = tsub i a t := by
  rw [PA.substTerm, var_eq, name_eq, tsub]
  split_ifs <;> rfl

end

/-- The formulas are the same. -/
theorem isFormula_iff {φ : M} : PA.IsFormula φ ↔ Form φ := by
  constructor
  · refine fun h ↦ h {φ | Form φ} (PA.definable₁_iff.mpr (form_definable.predicate ![])) ?_
    constructor
    · intro s t hs ht
      rw [eq_eq]
      exact form_eq.mpr ⟨(isTerm_iff s).mp hs, (isTerm_iff t).mp ht⟩
    · intro s t u hs ht hu
      rw [add_eq]
      exact form_add.mpr ⟨(isTerm_iff s).mp hs, (isTerm_iff t).mp ht, (isTerm_iff u).mp hu⟩
    · intro s t u hs ht hu
      rw [mul_eq]
      exact form_mul.mpr ⟨(isTerm_iff s).mp hs, (isTerm_iff t).mp ht, (isTerm_iff u).mp hu⟩
    · intro φ hφ
      rw [neg_eq]
      exact form_neg.mpr hφ
    · intro φ ψ hφ hψ
      rw [or_eq]
      exact form_or.mpr ⟨hφ, hψ⟩
    · intro φ i hφ
      rw [ex_eq]
      exact form_ex.mpr hφ
  · intro h D hD hD'
    refine form_induction (Q := (· ∈ D)) (PA.definable₁_iff.mp hD) (fun s t hs ht ↦ ?_)
      (fun s t u hs ht hu ↦ ?_) (fun s t u hs ht hu ↦ ?_) (fun φ _ hφ ↦ ?_)
        (fun φ ψ _ _ hφ hψ ↦ ?_) (fun i φ _ hφ ↦ ?_) φ h
    · exact eq_eq s t ▸ hD'.eq ((isTerm_iff s).mpr hs) ((isTerm_iff t).mpr ht)
    · exact add_eq s t u ▸ hD'.add ((isTerm_iff s).mpr hs) ((isTerm_iff t).mpr ht)
        ((isTerm_iff u).mpr hu)
    · exact mul_eq s t u ▸ hD'.mul ((isTerm_iff s).mpr hs) ((isTerm_iff t).mpr ht)
        ((isTerm_iff u).mpr hu)
    · exact neg_eq φ ▸ hD'.neg hφ
    · exact or_eq φ ψ ▸ hD'.or hφ hψ
    · exact ex_eq i φ ▸ hD'.ex i hφ

/-- **There is a substitution function** for every variable and every name. -/
theorem isSubstitution_sub (i a : M) : PA.IsSubstitution i a (sub i a) where
  definable := PA.definable₂_iff.mpr (DefPred.relation
    (P := fun v : Fin 4 → M ↦ sub (v 2) (v 3) (v 0) = v 1) (by show_definable) ![i, a])
  eq s t := by rw [eq_eq, eq_eq, sub_eq, substTerm_eq, substTerm_eq]
  add s t u := by rw [add_eq, add_eq, sub_add, substTerm_eq, substTerm_eq, substTerm_eq]
  mul s t u := by rw [mul_eq, mul_eq, sub_mul, substTerm_eq, substTerm_eq, substTerm_eq]
  neg φ := by rw [neg_eq, neg_eq, sub_neg]
  or φ ψ := by rw [or_eq, or_eq, sub_or]
  ex j φ := by
    rw [ex_eq, ex_eq]
    split_ifs with h
    · rw [h, sub_ex_self]
    · rw [sub_ex_of_ne h]

/-- All substitution functions for `vᵢ` and the name of `a` have the same values for formulas. -/
theorem eq_sub_of_isSubstitution {i a : M} {σ : M → M} (hσ : PA.IsSubstitution i a σ) :
    ∀ φ, Form φ → σ φ = sub i a φ := by
  have hdef : ℒₒᵣ-predicate fun φ : M ↦ σ φ = sub i a φ := by
    have h₁ := (PA.definable₂_iff.mp hσ.definable).retraction (n := 2) ![1, 0]
    have h₂ := (PA.definable₂_iff.mp (isSubstitution_sub i a).definable).retraction (n := 2) ![1, 0]
    exact (Language.Definable.exs (R := fun (v : Fin 1 → M) y ↦ σ (v 0) = y ∧ sub i a (v 0) = y)
      (h₁.and h₂)).of_iff fun v ↦ by simp [eq_comm]
  refine form_induction hdef (fun s t _ _ ↦ ?_) (fun s t u _ _ _ ↦ ?_) (fun s t u _ _ _ ↦ ?_)
    (fun φ _ h ↦ ?_) (fun φ ψ _ _ h h' ↦ ?_) fun j φ _ h ↦ ?_
  · rw [← eq_eq, hσ.eq, (isSubstitution_sub i a).eq]
  · rw [← add_eq, hσ.add, (isSubstitution_sub i a).add]
  · rw [← mul_eq, hσ.mul, (isSubstitution_sub i a).mul]
  · rw [← neg_eq, hσ.neg, (isSubstitution_sub i a).neg, h]
  · rw [← or_eq, hσ.or, (isSubstitution_sub i a).or, h, h']
  · rw [← ex_eq, hσ.ex, (isSubstitution_sub i a).ex, h]

/-- The sentences are the same. -/
theorem isSentence_iff {φ : M} : PA.IsSentence φ ↔ Sent φ := by
  rw [PA.IsSentence, isFormula_iff]
  refine and_congr_right fun hφ ↦ forall_congr' fun i ↦ forall_congr' fun a ↦ ?_
  constructor
  · rintro ⟨σ, hσ, h⟩
    rw [← eq_sub_of_isSubstitution hσ φ hφ, h]
  · exact fun h ↦ ⟨_, isSubstitution_sub i a, h⟩

/-- A full satisfaction class in the sense of `PA.IsFullSatisfactionClass` is one in the sense of
`P0029.IsSat`. -/
theorem isSat_of_isFullSatisfactionClass {S : Set M} (hS : PA.IsFullSatisfactionClass S) :
    IsSat S where
  eq_mem_iff a b := by simpa only [eq_eq, name_eq] using hS.eq_mem_iff a b
  add_mem_iff a b c := by simpa only [add_eq, name_eq] using hS.add_mem_iff a b c
  mul_mem_iff a b c := by simpa only [mul_eq, name_eq] using hS.mul_mem_iff a b c
  neg_mem_iff {φ} h := by simpa only [neg_eq] using hS.neg_mem_iff (isSentence_iff.mpr h)
  or_mem_iff {φ ψ} h h' := by
    simpa only [or_eq] using hS.or_mem_iff (isSentence_iff.mpr h) (isSentence_iff.mpr h')
  ex_mem_iff {i φ} h := by
    have h₁ := hS.ex_mem_iff (i := i) (φ := φ) (by rw [ex_eq]; exact isSentence_iff.mpr h)
    rw [ex_eq] at h₁
    refine h₁.trans (exists_congr fun a ↦ ⟨?_, fun h ↦ ⟨_, isSubstitution_sub i a, h⟩⟩)
    rintro ⟨σ, hσ, hφ⟩
    rwa [← eq_sub_of_isSubstitution hσ φ (form_ex.mp h.1)]

/-- The two notions of a full satisfaction class agree. -/
theorem isFullSatisfactionClass_iff {S : Set M} :
    PA.IsFullSatisfactionClass S ↔ IsSat S ∧ ∀ φ ∈ S, Sent φ := by
  refine ⟨fun h ↦ ⟨isSat_of_isFullSatisfactionClass h, fun φ hφ ↦
    isSentence_iff.mp (h.isSentence hφ)⟩, fun ⟨h, hS⟩ ↦ ?_⟩
  exact
    { isSentence := fun hφ ↦ isSentence_iff.mpr (hS _ hφ)
      eq_mem_iff := fun a b ↦ by simpa only [eq_eq, name_eq] using h.eq_mem_iff a b
      add_mem_iff := fun a b c ↦ by simpa only [add_eq, name_eq] using h.add_mem_iff a b c
      mul_mem_iff := fun a b c ↦ by simpa only [mul_eq, name_eq] using h.mul_mem_iff a b c
      neg_mem_iff := fun hφ ↦ by simpa only [neg_eq] using h.neg_mem_iff (isSentence_iff.mp hφ)
      or_mem_iff := fun hφ hψ ↦ by
        simpa only [or_eq] using h.or_mem_iff (isSentence_iff.mp hφ) (isSentence_iff.mp hψ)
      ex_mem_iff := fun {i φ} hφ ↦ by
        rw [ex_eq] at hφ ⊢
        have hφ' := isSentence_iff.mp hφ
        refine (h.ex_mem_iff hφ').trans (exists_congr fun a ↦
          ⟨fun h ↦ ⟨_, isSubstitution_sub i a, h⟩, ?_⟩)
        rintro ⟨σ, hσ, hσφ⟩
        rwa [← eq_sub_of_isSubstitution hσ φ (form_ex.mp hφ'.1)] }

/-! ### Fast classes -/

/-- The bounded parts of a fast class are definable with parameters. -/
theorem IsFastClass.definable_inter_Iio {X : Set M} (hX : IsFastClass X) (b : M) :
    (Set.univ : Set M).Definable₁ PA.lang (X ∩ Set.Iio b) := by
  obtain ⟨s, hs⟩ := hX.coded b
  refine PA.definable₁_iff.mpr ((DefPred.predicate (P := fun v : Fin 3 → M ↦ v 0 ∈ v 1 ∧ v 0 < v 2)
    (by show_definable) ![s, b]).of_iff fun v ↦ ?_)
  exact ⟨fun h ↦ ⟨(hs _ h.2).mpr h.1, h.2⟩, fun h ↦ ⟨(hs _ h.2).mp h.1, h.2⟩⟩

/-- A fast class is not definable with parameters. -/
theorem IsFastClass.not_definable₁ {X : Set M} (hX : IsFastClass X) :
    ¬(Set.univ : Set M).Definable₁ PA.lang X := fun h ↦ hX.not_definable (PA.definable₁_iff.mp h)

/-- **A nonstandard model with a full satisfaction class has a fast class.** -/
theorem exists_isFastClass_of_isFullSatisfactionClass (hM : PA.IsNonstandard M) {S : Set M}
    (hS : PA.IsFullSatisfactionClass S) : ∃ X : Set M, IsFastClass X := by
  obtain ⟨c, hc⟩ := hM
  exact (isSat_of_isFullSatisfactionClass hS).exists_isFastClass
    ((PA.isNonstandardElement_iff c).mpr hc)

/-! ### The standard model -/

/-- If all elements of a model are natural numbers, then every set has definable bounded parts,
because they are finite, and some set is not definable, because there are only countably many
formulas. -/
theorem exists_undefinable_of_standard {N : Type*} [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (hN : ∀ c : N, ¬IsNonstandardElement c) :
    ∃ X : Set N, (∀ b, ℒₒᵣ-predicate fun x ↦ x ∈ X ∧ x < b) ∧ ¬ℒₒᵣ-predicate fun x ↦ x ∈ X := by
  have hnat (c : N) : ∃ n : ℕ, (n : N) = c := by
    by_contra hc
    exact hN c (isNonstandardElement_iff_not_mem_range.mpr hc)
  have : Countable N := Function.Surjective.countable (f := fun n : ℕ ↦ (n : N)) hnat
  obtain ⟨X, hX⟩ : ∃ X : Set N, ¬ℒₒᵣ-predicate fun x ↦ x ∈ X := by
    by_contra! h
    have := Encodable.ofCountable N
    choose φ hφ using fun X ↦ (h X).definable
    have hinj : Function.Injective φ := fun X Y hXY ↦ Set.ext fun x ↦ by
      have h₁ := hφ X ![x]
      rw [hXY] at h₁
      exact h₁.symm.trans (hφ Y ![x])
    exact Function.cantor_injective (fun X ↦ ((Encodable.encode (φ X) : ℕ) : N))
      (Nat.cast_injective.comp (Encodable.encode_injective.comp hinj))
  refine ⟨X, fun b ↦ ?_, hX⟩
  obtain ⟨n, rfl⟩ := hnat b
  induction n with
  | zero =>
    exact (DefPred.predicate (P := fun v : Fin 1 → N ↦ v 0 < 0) (by show_definable) ![]).of_iff
      fun x ↦ by simp
  | succ n ih =>
    have h (x : N) : x < ((n + 1 : ℕ) : N) ↔ x = n ∨ x < n := by
      rw [Nat.cast_add, Nat.cast_one, lt_succ_iff_le, le_iff_eq_or_lt]
    by_cases hn : (n : N) ∈ X
    · refine (ih.or (DefPred.predicate (P := fun v : Fin 2 → N ↦ v 0 = v 1)
        (by show_definable) ![(n : N)])).of_iff fun v ↦ ?_
      change v 0 ∈ X ∧ v 0 < ((n + 1 : ℕ) : N) ↔ (v 0 ∈ X ∧ v 0 < (n : N)) ∨ v 0 = (n : N)
      rw [h]
      generalize v 0 = x
      refine ⟨fun hx ↦ hx.2.elim .inr fun h' ↦ .inl ⟨hx.1, h'⟩, ?_⟩
      rintro (hx | rfl)
      exacts [⟨hx.1, .inr hx.2⟩, ⟨hn, .inl rfl⟩]
    · refine ih.of_iff fun x ↦ ?_
      rw [h]
      exact ⟨fun hx ↦ ⟨hx.1, hx.2.resolve_left fun h' ↦ hn (h' ▸ hx.1)⟩, fun hx ↦ ⟨hx.1, .inr hx.2⟩⟩

/-- **Smith's theorem.** Every model with a full satisfaction class has an undefinable class. -/
theorem exists_undefinable {S : Set M} (hS : PA.IsFullSatisfactionClass S) :
    ∃ X : Set M, (∀ b : M, (Set.univ : Set M).Definable₁ PA.lang (X ∩ Set.Iio b)) ∧
      ¬(Set.univ : Set M).Definable₁ PA.lang X := by
  by_cases hM : PA.IsNonstandard M
  · obtain ⟨X, hX⟩ := exists_isFastClass_of_isFullSatisfactionClass hM hS
    exact ⟨X, hX.definable_inter_Iio, hX.not_definable₁⟩
  · obtain ⟨X, h, hX⟩ := exists_undefinable_of_standard (N := M) fun c hc ↦
      hM ⟨c, (PA.isNonstandardElement_iff c).mp hc⟩
    exact ⟨X, fun b ↦ PA.definable₁_iff.mpr (h b), fun h ↦ hX (PA.definable₁_iff.mp h)⟩

end P0029
