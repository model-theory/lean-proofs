module

public import Formalized.P0092.LogOrder
public import Formalized.P0092.Overspill
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# P0092: the answer follows from the three parts of the proof

The answer to Friedman's question is assembled from three statements.

* (I) If `[0, B²)` does not embed in `[0, B)`, then the order of a model determines the logarithms
  to the base `B`: `P0092.IsLog.of_orderIso`.
* (II) For every countable set `Λ` of real numbers there are a real number `r ∉ Λ` and a consistent
  theory `T' ⊇ PA` such that `r` is a logarithm to every nonstandard base in every model of `T'`:
  `P0092.LogTheorem`.
* (III) There is a model `M` of true arithmetic with a nonstandard element `B` such that `[0, B²)`
  does not embed in `[0, B)` and only countably many real numbers are logarithms to the base `B`:
  `P0092.ModelTheorem`.

In this file, (II) and (III) are hypotheses. We show that they imply the answer
(`P0092.question_of`). For this we apply (I) to models of Peano arithmetic. So we need that they
have integral roots, which is proved in `Formalized.P0092.Overspill` (`P0092.exists_integralRoot`),
and division with remainder, which is proved here (`P0092.exists_divMod`). Moreover, there are some
lemmas which show that `P0092.orderTypes` is what it should be: it does not depend on the universe
of the models (`P0092.type_mem_orderTypes`), and it is not empty if `T ⊇ PA` is consistent
(`P0092.orderTypes_nonempty`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Arithmetic

universe u v

namespace P0092

/-! ### Division with remainder, and part (I) for models of Peano arithmetic -/

section Peano

variable {M : Type u} [Lₐ.Structure M] [M ⊨ peanoTheory]

/-- Induction in a model of Peano arithmetic, for a property that is expressed by a formula without
parameters. -/
theorem peano_induction (φ : Lₐ.BoundedFormula Empty 1) {P : M → Prop}
    (hφ : ∀ x, φ.Realize default (Fin.snoc (default : Fin 0 → M) x) ↔ P x)
    (h0 : P 0) (hs : ∀ x, P x → P (x + 1)) (x : M) : P x := by
  have h : M ⊨ inductionSentence φ :=
    Theory.realize_sentence_of_mem peanoTheory (inductionSentence_mem_peanoTheory φ)
  rw [realize_inductionSentence] at h
  simpa only [hφ] using h default ⟨(hφ 0).2 h0, fun y hy => (hφ _).2 (hs y ((hφ y).1 hy))⟩ x

/-- Models of Peano arithmetic have division with remainder. -/
theorem exists_divMod (a b : M) (hb : 0 < b) : ∃ q r, a = b * q + r ∧ r < b := by
  refine peano_induction (P := fun a : M => ∀ b, 0 < b → ∃ q r, a = b * q + r ∧ r < b)
    (∀' (Term.lt 0 (&1) ⟹ ∃' ∃' ((&0 =' (&1 * &2 + &3)) ⊓ Term.lt (&3) (&1))))
    (fun x => by simp [Fin.snoc]) (fun b hb => ⟨0, 0, by simp, hb⟩) (fun a ih b hb => ?_) a b hb
  obtain ⟨q, r, rfl, hr⟩ := ih b hb
  rcases (Order.add_one_le_iff.2 hr).eq_or_lt with h | h
  · exact ⟨q + 1, 0, by rw [add_assoc, h]; ring, hb⟩
  · exact ⟨q, r + 1, by ring, h⟩

/-- Let `B` be a nonstandard element of a model `M` of Peano arithmetic such that the interval
`[0, B ^ 2)` does not embed in `[0, B)`. Let `N` be a model of Peano arithmetic in which `r` is a
logarithm to every nonstandard base. If the orders of `M` and `N` are isomorphic, then `r` is a
logarithm to the base `B` in `M`. -/
theorem exists_isLog_of_orderIso {N : Type v} [Lₐ.Structure N] [N ⊨ peanoTheory] {B : M}
    (hB : ∀ n : ℕ, (n : M) < B) (hemb : ¬ IntervalEmb (B ^ 2) B) {r : ℝ}
    (hr : ∀ C : N, (∀ n : ℕ, (n : N) < C) → ∃ y ≤ C, IsLog C y r) (e : M ≃o N) :
    ∃ y ≤ B, IsLog B y r := by
  obtain ⟨y, hy, h⟩ := hr (e B) fun n => by
    rw [← orderIso_natCast e n]
    exact e.strictMono (hB n)
  refine ⟨e.symm y, e.symm_apply_le.2 hy, ?_⟩
  refine .of_orderIso exists_divMod exists_divMod (fun b n hn _ => exists_integralRoot hn b) e hB
    hemb (e.symm_apply_le.2 hy) ?_
  rwa [e.apply_symm_apply]

end Peano

/-! ### The classes of order types -/

section OrderTypes

/-- If the order of a structure `M` is isomorphic to `α`, then it is also isomorphic to every linear
order that is isomorphic to `α`. -/
theorem HasOrder.trans {M : Type*} [Lₐ.Structure M] {α β : Type*} [LinearOrder α] [LinearOrder β]
    (h : HasOrder M α) (e : α ≃o β) : HasOrder M β := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans e.toEquiv, fun x y => (hf x y).trans e.map_rel_iff.symm⟩

/-- A larger theory has fewer models, and so it has fewer order types. -/
theorem orderTypes_anti {T T' : Lₐ.Theory} (h : T ⊆ T') : orderTypes.{u} T' ⊆ orderTypes T :=
  fun _ ⟨M, i, hM, hM'⟩ => ⟨M, i, hM.mono h, hM'⟩

/-- If some nonstandard model of `T`, in any universe, has the order `α`, then the order type of `α`
belongs to the class `𝒪_T`. -/
theorem type_mem_orderTypes {T : Lₐ.Theory} {M : Type v} [Lₐ.Structure M] (hT : M ⊨ T)
    (hM : Nonstandard M) {α : Type u} [LinearOrder α] (h : HasOrder M α) :
    OrderType.type α ∈ orderTypes T := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g⟩ := OrderType.type_eq_type.1 (OrderType.type_toType (OrderType.type α))
  let _ : Lₐ.Structure α := f.inducedStructure
  let e : M ≃[Lₐ] α := f.inducedStructureEquiv
  refine ⟨α, inferInstance, StrongHomClass.theory_model e, ⟨fun i => hM.false (e.symm.comp i)⟩,
    g.symm.toEquiv, fun x y => ?_⟩
  have h1 := e.symm.map_rel (leSymb : Lₐ.Relations 2) ![x, y]
  have h2 : (e.symm ∘ ![x, y] : Fin 2 → M) = ![f.symm x, f.symm y] := by
    ext i
    fin_cases i <;> rfl
  rw [← h1, h2, hf, f.apply_symm_apply, f.apply_symm_apply]
  exact g.symm.map_rel_iff.symm

/-- The order type of `α` belongs to the class `𝒪_T` if and only if some nonstandard model of `T`
has the order `α`. -/
theorem type_mem_orderTypes_iff {T : Lₐ.Theory} {α : Type u} [LinearOrder α] :
    OrderType.type α ∈ orderTypes T ↔
      ∃ (M : Type u) (_ : Lₐ.Structure M), M ⊨ T ∧ Nonstandard M ∧ HasOrder M α := by
  refine ⟨fun ⟨M, i, hT, hM, h⟩ => ?_, fun ⟨M, _, hT, hM, h⟩ => type_mem_orderTypes hT hM h⟩
  obtain ⟨g⟩ := OrderType.type_eq_type.1 (OrderType.type_toType (OrderType.type α))
  exact ⟨M, i, hT, hM, h.trans g⟩

/-- A consistent theory that contains Peano arithmetic has nonstandard models, and so the class
`𝒪_T` is not empty. -/
theorem orderTypes_nonempty {T : Lₐ.Theory} (hT : peanoTheory ⊆ T) (h : T.IsSatisfiable) :
    (orderTypes.{u} T).Nonempty := by
  obtain ⟨M⟩ := h
  have : M ⊨ peanoTheory := M.is_model.mono hT
  have : Infinite M := .of_injective (Nat.cast : ℕ → M) Nat.cast_injective
  obtain ⟨N, hMN, hN⟩ := exists_elementarilyEquivalent_card_eq Lₐ M (Cardinal.continuum.{u})
    Cardinal.aleph0_le_continuum (by simpa using (Cardinal.nat_lt_continuum 5).le)
  have hNT : N ⊨ T := hMN.theory_model
  have : N ⊨ peanoTheory := hNT.mono hT
  refine ⟨_, type_mem_orderTypes hNT ⟨fun i => ?_⟩ (hasOrder_iff.2 ⟨.refl N⟩)⟩
  have h1 := Cardinal.mk_congr_lift i.toEquiv
  rw [hN, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_continuum] at h1
  exact Cardinal.aleph0_lt_continuum.ne h1

end OrderTypes

/-! ### The assembly -/

/-- Statement (II), for models in the universe `u`. For every countable set `Λ` of real numbers,
there are a real number `r ∉ Λ` and a consistent theory `T' ⊇ PA` such that, in every model of `T'`,
the number `r` is the logarithm of some `y ≤ B` to the base `B`, for every nonstandard `B`. -/
def LogTheorem : Prop :=
  ∀ Λ : Set ℝ, Λ.Countable → ∃ r ∉ Λ, ∃ T' : Lₐ.Theory, peanoTheory ⊆ T' ∧ T'.IsSatisfiable ∧
    ∀ (N : Type u) [Lₐ.Structure N] [N ⊨ T'] [N ⊨ peanoTheory],
      ∀ B : N, (∀ n : ℕ, (n : N) < B) → ∃ y ≤ B, IsLog B y r

/-- Statement (III). There are a model `M` of true arithmetic and a nonstandard element `B` of `M`
such that the interval `[0, B ^ 2)` does not embed in `[0, B)` and only countably many real numbers
are the logarithm of some `y ≤ B` to the base `B`. -/
def ModelTheorem : Prop :=
  ∃ (M : Type) (_ : Lₐ.Structure M) (_ : M ⊨ Lₐ.completeTheory ℕ) (_ : M ⊨ peanoTheory) (B : M),
    (∀ n : ℕ, (n : M) < B) ∧ ¬ IntervalEmb (B ^ 2) B ∧ {r : ℝ | ∃ y ≤ B, IsLog B y r}.Countable

/-- Statements (II) and (III) imply that there are a complete theory `T' ⊇ PA` and a linear order
`α` such that `α` is the order of a nonstandard model of true arithmetic, but not the order of any
model of `T'`. -/
theorem true_arithmetic_of (h₂ : LogTheorem.{u}) (h₃ : ModelTheorem) :
    ∃ (T' : Lₐ.Theory) (α : Type) (_ : LinearOrder α), peanoTheory ⊆ T' ∧ T'.IsComplete ∧
      (∃ (M : Type) (_ : Lₐ.Structure M),
        M ⊨ Lₐ.completeTheory ℕ ∧ Nonstandard M ∧ HasOrder M α) ∧
      ∀ (N : Type u) [Lₐ.Structure N], N ⊨ T' → ¬ HasOrder N α := by
  obtain ⟨M, _, hMN, hMP, B, hB, hemb, hcount⟩ := h₃
  obtain ⟨r, hr, T', hT', ⟨K⟩, h⟩ := h₂ _ hcount
  -- we replace `T'` by the complete theory of one of its models
  have hT'K : T' ⊆ Lₐ.completeTheory K := fun φ hφ =>
    mem_completeTheory.2 (Theory.realize_sentence_of_mem T' hφ)
  refine ⟨Lₐ.completeTheory K, M, inferInstance, hT'.trans hT'K,
    (completeTheory.isMaximal Lₐ K).isComplete,
    ⟨M, inferInstance, hMN, nonstandard_iff.2 ⟨B, hB⟩, hasOrder_iff.2 ⟨.refl M⟩⟩,
    fun N _ hN hNM => ?_⟩
  have hNT' : N ⊨ T' := hN.mono hT'K
  have : N ⊨ peanoTheory := hNT'.mono hT'
  obtain ⟨e⟩ := hasOrder_iff.1 hNM
  exact hr (exists_isLog_of_orderIso hB hemb (h N) e.symm)

/-- Statements (II) and (III) imply that there is a complete theory `T' ⊇ PA` such that the class
`𝒪_T` is not contained in `𝒪_{T'}`, for every theory `T` that is true in `ℕ`. -/
theorem complete_theories_of (h₂ : LogTheorem.{u}) (h₃ : ModelTheorem) :
    ∃ T' : Lₐ.Theory, peanoTheory ⊆ T' ∧ T'.IsComplete ∧
      ∀ T ⊆ Lₐ.completeTheory ℕ, ¬ orderTypes.{u} T ⊆ orderTypes.{u} T' := by
  obtain ⟨T', α, _, hT', hc, ⟨M, _, hM, hM', hα⟩, h⟩ := true_arithmetic_of h₂ h₃
  refine ⟨T', hT', hc, fun T hT hsub => ?_⟩
  obtain ⟨N, _, hN, -, hNα⟩ := type_mem_orderTypes_iff.1
    (hsub (type_mem_orderTypes (hM.mono hT) hM' (hα.trans ULift.orderIso.{u}.symm)))
  exact h N hN (hNα.trans ULift.orderIso)

/-- **The answer to Friedman's question follows from (II) and (III).** There are consistent theories
`T, T' ⊇ PA` with `𝒪_T ≠ 𝒪_{T'}`. -/
theorem question_of (h₂ : LogTheorem.{u}) (h₃ : ModelTheorem) :
    ∃ T T' : Lₐ.Theory, peanoTheory ⊆ T ∧ T.IsSatisfiable ∧ peanoTheory ⊆ T' ∧ T'.IsSatisfiable ∧
      orderTypes.{u} T ≠ orderTypes.{u} T' := by
  obtain ⟨T', hT', hc, h⟩ := complete_theories_of h₂ h₃
  exact ⟨Lₐ.completeTheory ℕ, T', peanoTheory_subset_completeTheory,
    (completeTheory.isMaximal Lₐ ℕ).isComplete.1, hT', hc.1, fun h' => h _ subset_rfl h'.subset⟩

end P0092
