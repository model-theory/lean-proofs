module

public import Formalized.Vendor.AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.ArithmetizedCompleteness
public import Formalized.Vendor.AlphaCentauri.FirstOrder.Arithmetic.Model.Saturation
public import Foundation.FirstOrder.Tarski.Skolemization
public import Foundation.FirstOrder.Arithmetic.TA.Nonstandard
public import Foundation.FirstOrder.Incompleteness.Second

/-!
# P0026: a countable recursively saturated model of `𝗣𝗔 + ¬Con(𝗣𝗔)`

Let `V` be a nonstandard model of `𝗣𝗔`, and let `C` be a completion of a theory `T` in the sense of
`V`. The arithmetized completeness theorem gives a model `C.Model` of `T`. The truth of standard
formulas in this model is definable in `V`. So overspill in `V` shows that `C.Model` realizes every
finitely satisfied type whose set of codes belongs to the standard system of `V`
(`Completion.exists_realizes`). All recursive sets belong to the standard system. Therefore
`C.Model` is recursively saturated (`Completion.recursivelySaturated`). In the same way, the type of
every tuple of `C.Model` is coded in `V` (`Completion.exists_code`).

For the existence theorem we take a countable nonstandard model `V` of true arithmetic, and
`T = 𝗣𝗔 + ¬Con(𝗣𝗔)`. By Gödel's second incompleteness theorem, `T` is consistent. This is a true
sentence of arithmetic, and so `V` satisfies it. Hence `T` has a completion in the sense of `V`. Its
model is countable, because its elements are elements of `V`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

universe u

/-! ## Coded sets of formulas -/

/-- A set of formulas belongs to the standard system of `V` if a definable predicate of `V` holds
for the codes of its members and for the codes of no other formulas. -/
lemma image_encode_mem_standardSystem {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    [IsNonstandard V] {k n : ℕ} {S : Set (ArithmeticSemisentence k)} {P : V → Prop}
    (hP : 𝚺ᴬ_[n + 1]-Predicate P) (h : ∀ φ : ArithmeticSemisentence k, P ⌜φ⌝ ↔ φ ∈ S) :
    Encodable.encode '' S ∈ standardSystem V := by
  apply Set.mem_of_eq_of_mem _ <| setOf_mem_standardSystem (m := n)
    (P := fun e ↦ (ℒₒᵣ).IsSemisentence (k : V) e ∧ P e) (by definability)
  ext e
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    rw [Set.mem_ofPred, ← Sentence.quote_eq_encode]
    exact ⟨.quote φ, (h φ).mpr hφ⟩
  · rintro ⟨he, hP⟩
    obtain ⟨φ, rfl⟩ := he.sound_natCast
    rw [Sentence.coe_quote_eq_quote] at hP
    exact ⟨φ, (h φ).mp hP, (Sentence.quote_eq_encode_nat φ).symm⟩

/-! ## Types over the model of a completion -/

section

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1]
  {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {k m : ℕ}

/-- The code of the vector `(&x₀, …, &xₖ₋₁, &b₀, …, &bₘ₋₁)` of free variables, where `xᵢ` is the
`i`-th entry of the sequence that is coded by `x`. -/
private noncomputable def nameVec (k : ℕ) (b : Fin m → V) (x : V) : V :=
  matrixToVec (Fin.append (fun i : Fin k ↦ (^&x.[((i : ℕ) : V)] : V)) fun j ↦ ^&(b j))

private lemma nameVec_definable (b : Fin m → V) : 𝚺ᴬ₁-Function₁[V] nameVec k b := by
  apply matrixToVec_definable (m := 0)
  intro i
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    definability
  | right j =>
    simp only [Fin.append_right]
    definability

variable (C : Completion T V)

private lemma satisfied_definable (b : Fin m → V) :
    𝚺ᴬ_[1 + 1]-Relation[V] fun x e ↦ subst ℒₒᵣ (nameVec k b x) e ∈ C := by
  have := nameVec_definable (k := k) b
  have h : 𝚺ᴬ₁-Function₂[V] fun x e ↦ subst ℒₒᵣ (nameVec k b x) e := by definability
  exact C.definable.comp₁ (h.of_lt (by simp))

variable [𝗘𝗤 ℒₒᵣ ⪯ T] {C}

/-- The truth of standard formulas in the model of a completion is definable. -/
private lemma subst_nameVec_mem_iff {a : Fin k → C.Model} {b : Fin m → C.Model} {x : V}
    (h : ∀ i, C.Equal (a i).val x.[((i : ℕ) : V)]) (φ : ArithmeticSemisentence (k + m)) :
    subst ℒₒᵣ (nameVec k (fun j ↦ (b j).val) x) ⌜φ⌝ ∈ C ↔ C.Model ⊧/(Fin.append a b) φ := by
  let u : Fin (k + m) → V := Fin.append (fun i ↦ x.[((i : ℕ) : V)]) fun j ↦ (b j).val
  have hu : ∀ i, C.Equal (Fin.append a b i).val (u i) := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa [u] using h i
    | right j => simpa [u] using Completion.Equal.refl C (b j).val
  rw [Completion.Model.truth φ hu]
  have hw : nameVec k (fun j ↦ (b j).val) x =
      SemitermVec.val (fun i ↦ Semiterm.fvar (u i) : SemitermVec V ℒₒᵣ (k + m) 0) := by
    apply congrArg matrixToVec
    funext i
    induction i using Fin.addCases with
    | left i => simp [u]
    | right j => simp [u]
  rw [hw]
  exact Iff.rfl

end

/-- A type that is coded in the standard system of `V` is realized in the model of a completion that
is definable in `V`. -/
theorem Completion.exists_realizes {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗘𝗤 ℒₒᵣ ⪯ T]
    {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] [IsNonstandard V] (C : Completion T V)
    {k m : ℕ} (b : Fin m → C.Model) (S : Set (ArithmeticSemisentence (k + m)))
    (hS : Encodable.encode '' S ∈ standardSystem V)
    (h : ∀ s : Finset (ArithmeticSemisentence (k + m)), ↑s ⊆ S →
      ∃ a : Fin k → C.Model, ∀ φ ∈ s, C.Model ⊧/(Fin.append a b) φ) :
    ∃ a : Fin k → C.Model, ∀ φ ∈ S, C.Model ⊧/(Fin.append a b) φ := by
  obtain ⟨x, hx⟩ := exists_forall_of_setOf_mem_standardSystem (q := id) (Q := (· ∈ S))
    (R := fun x e ↦ subst ℒₒᵣ (nameVec k (fun j ↦ (b j).val) x) e ∈ C)
    (by simpa [Set.image, Sentence.quote_eq_encode] using hS)
    (satisfied_definable C fun j ↦ (b j).val) <| by
      intro s hs
      obtain ⟨a, ha⟩ := h s hs
      use matrixToVec fun i ↦ (a i).val
      intro φ hφ
      exact (subst_nameVec_mem_iff (fun i ↦ by simpa using Completion.Equal.refl C _) φ).mpr
        (ha φ hφ)
  choose a ha using fun i : Fin k ↦ Completion.Model.exists_equal C x.[((i : ℕ) : V)]
  use a
  intro φ hφ
  exact (subst_nameVec_mem_iff ha φ).mp (hx φ hφ)

/-- The codes of the formulas that a tuple satisfies in the model of a completion form a coded
set. -/
theorem Completion.exists_code {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗘𝗤 ℒₒᵣ ⪯ T]
    {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] [IsNonstandard V] (C : Completion T V)
    {k : ℕ} (a : Fin k → C.Model) :
    ∃ c : V, ∀ φ : ArithmeticSemisentence k, (⌜φ⌝ : V) ∈ c ↔ C.Model ⊧/a φ := by
  let x : V := matrixToVec fun i ↦ (a i).val
  let b : Fin 0 → C.Model := ![]
  have hx (φ : ArithmeticSemisentence (k + 0)) :
      subst ℒₒᵣ (nameVec k (fun j ↦ (b j).val) x) ⌜φ⌝ ∈ C ↔ C.Model ⊧/(Fin.append a b) φ :=
    subst_nameVec_mem_iff (fun i ↦ by simpa [x] using Completion.Equal.refl C _) φ
  obtain ⟨c, hc⟩ := setOf_mem_standardSystem (m := 1)
    (P := fun e ↦ subst ℒₒᵣ (nameVec k (fun j ↦ (b j).val) x) e ∈ C) <|
      (satisfied_definable C fun j ↦ (b j).val).comp₂ (.const x) (.var 0)
  use c
  intro φ
  have h := Set.ext_iff.mp hc (Encodable.encode φ)
  rwa [mem_codedSet, Set.mem_ofPred, ← Sentence.quote_eq_encode, hx φ,
    show Fin.append a b = a from Fin.append_right_nil a b rfl] at h

/-- If the formulas of a type form a coded set, then so do the formulas that arise from them when
the parameters are replaced by variables. The argument is taken from the proof of
`Type.realized_of_mem_standardSystem` in AlphaCentauri. -/
private lemma image_unbindParams_mem_standardSystem {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] [IsNonstandard V] {k m : ℕ} {p : FirstOrder.Type ℒₒᵣ (Fin m) k}
    (hp : Encodable.encode '' p ∈ standardSystem V) :
    Encodable.encode '' {σ : ArithmeticSemisentence (k + m) | Rew.unbindParams ℒₒᵣ k m ▹ σ ∈ p} ∈
      standardSystem V := by
  obtain ⟨c, hc⟩ := hp
  let w : V := matrixToVec fun i ↦
    ⌜(Fin.append (fun i ↦ #i) (fun j : Fin m ↦ &j) i : SyntacticSemiterm ℒₒᵣ k)⌝
  refine image_encode_mem_standardSystem (n := 0) (P := fun e ↦ subst ℒₒᵣ w e ∈ c)
    (by definability) fun σ ↦ ?_
  rw [← encode_unbindParams, ← mem_codedSet, hc]
  simp

/-- The model of a completion that is definable in a nonstandard model of `𝗣𝗔` is recursively
saturated. -/
theorem Completion.recursivelySaturated {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗘𝗤 ℒₒᵣ ⪯ T]
    {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] [IsNonstandard V] (C : Completion T V) :
    RecursivelySaturated ℒₒᵣ C.Model := by
  classical
  intro k m p b hp hf
  have hU (a : Fin k → C.Model) (σ : ArithmeticSemisentence (k + m)) :
      C.Model ⊧/(Fin.append a b) σ ↔ (Rew.unbindParams ℒₒᵣ k m ▹ σ).Eval a b := by
    rw [← Semiformula.eval_bindParams, Rew.bindParams_app_unbindParams_app]
  obtain ⟨a, ha⟩ := Completion.exists_realizes C b {σ | Rew.unbindParams ℒₒᵣ k m ▹ σ ∈ p}
    (image_unbindParams_mem_standardSystem (mem_standardSystem_of_computablePred hp)) <| by
      intro s hs
      obtain ⟨a, ha⟩ := hf (s.image (Rew.unbindParams ℒₒᵣ k m ▹ ·)) <| by
        simpa [Set.subset_def] using hs
      exact ⟨a, fun σ hσ ↦ (hU a σ).mpr <| ha _ <| by
        simpa using Finset.mem_image_of_mem _ hσ⟩
  use a
  intro φ hφ
  have h := (hU a (Rew.bindParams ℒₒᵣ k m ▹ φ)).mp (ha _ (by simpa using hφ))
  rwa [Rew.unbindParams_app_bindParams_app] at h

/-- The elements of the model of a completion are elements of `V`. So it is countable if `V` is
countable. -/
lemma Completion.countable_model {T : ArithmeticTheory} [T.Presentation 𝚺 1] {V : Type*}
    [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable V] (C : Completion T V) : Countable C.Model :=
  Function.Injective.countable (f := Completion.Model.val) fun _ _ h ↦ Completion.Model.ext h

/-! ## A countable nonstandard model of true arithmetic -/

open Tarski.Structure in
/-- Every element `c` of an arithmetical structure belongs to a countable elementary substructure,
the Skolem hull of `{c}`. -/
private lemma exists_countable_elementary {N : Type u} [ORingStructure N] [Nonempty N] (c : N) :
    ∃ (V : Type u) (_ : ORingStructure V) (f : V → N), Countable V ∧ c ∈ Set.range f ∧
      ∀ {n : ℕ} (φ : ArithmeticSemisentence n) (e : Fin n → V), V ⊧/e φ ↔ N ⊧/(f ∘ e) φ := by
  let V : Set N := SkolemHull ℒₒᵣ {c}
  have h₀ (g : (ℒₒᵣ).Func 0) : (standardModel N).func g ![] ∈ V :=
    SkolemHull.closed_func fun i ↦ i.elim0
  have h₂ (g : (ℒₒᵣ).Func 2) (a b : V) : (standardModel N).func g ![(a : N), b] ∈ V :=
    SkolemHull.closed_func (Fin.forall_fin_two.mpr ⟨a.prop, b.prop⟩)
  let i : ORingStructure V := {
    zero := ⟨0, h₀ Language.Zero.zero⟩
    one := ⟨1, h₀ Language.One.one⟩
    add := fun a b ↦ ⟨a + b, h₂ Language.Add.add a b⟩
    mul := fun a b ↦ ⟨a * b, h₂ Language.Mul.mul a b⟩
    lt := fun a b ↦ (a : N) < b }
  have hs : SkolemHull.str (standardModel N) {c} = standardModel V := by
    apply Tarski.Structure.ext
    · funext k f v
      cases f <;> rfl
    · funext k r v
      cases r with
      | eq => exact propext Subtype.ext_iff.symm
      | lt => rfl
  refine ⟨V, i, Subtype.val, SkolemHull.countable (by simp),
    ⟨⟨c, SkolemHull.subset (by simp)⟩, rfl⟩, fun φ e ↦ ?_⟩
  have h := SkolemHull.str_eval (𝓼 := standardModel N) (s := {c}) (φ := φ) (b := e)
  rw [hs] at h
  exact h

/-- True arithmetic has a countable nonstandard model. -/
private lemma exists_countable_nonstandard :
    ∃ (V : Type) (_ : ORingStructure V) (_ : V↓[ℒₒᵣ] ⊧* 𝗣𝗔),
      Countable V ∧ IsNonstandard V ∧ ∀ σ : ArithmeticSentence, V↓[ℒₒᵣ] ⊧ σ ↔ ℕ↓[ℒₒᵣ] ⊧ σ := by
  obtain ⟨V, i, f, hV, ⟨c, hc⟩, h⟩ := exists_countable_elementary Nonstandard.star
  have : Nonempty V := ⟨c⟩
  have hTA (σ : ArithmeticSentence) (hσ : ℕ↓[ℒₒᵣ] ⊧ σ) : V↓[ℒₒᵣ] ⊧ σ := by
    apply (h σ ![]).mpr
    simpa [models_iff, Matrix.empty_eq] using Theory.models ℕ⋆ 𝗧𝗔 hσ
  have hσ (σ : ArithmeticSentence) : V↓[ℒₒᵣ] ⊧ σ ↔ ℕ↓[ℒₒᵣ] ⊧ σ := by
    refine ⟨fun h₁ ↦ ?_, hTA σ⟩
    by_contra h₂
    exact Semantics.Not.models_not.mp (hTA (∼σ) (Semantics.Not.models_not.mpr h₂)) h₁
  have hPA : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_theory_iff.mpr fun σ h₁ ↦
    hTA σ (Theory.models ℕ 𝗣𝗔 h₁)
  refine ⟨V, i, hPA, hV, ⟨⟨c, fun n ↦ ?_⟩⟩, hσ⟩
  have h₁ := (h (“x. ↑n < x” : ArithmeticSemisentence 1) ![c]).mpr
  simpa [numeral_eq_natCast, hc, Nonstandard.star_unbounded] using h₁

/-! ## The existence theorem -/

/-- There is a countable recursively saturated model of `𝗣𝗔 + ¬Con(𝗣𝗔)`. -/
theorem exists_saturated_model_not_consistent :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔),
      Countable M ∧ RecursivelySaturated ℒₒᵣ M ∧ ¬ (𝗣𝗔 : ArithmeticTheory).Consistent M := by
  let T : ArithmeticTheory := insert (∼(𝗣𝗔 : ArithmeticTheory).consistent.val) 𝗣𝗔
  have hPA : 𝗣𝗔 ⪯ T := Entailment.WeakerThan.ofSubset (Set.subset_insert _ _)
  have hR : 𝗥₀ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance inferInstance
  have hE : 𝗘𝗤 ℒₒᵣ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔) inferInstance inferInstance
  have hT : Entailment.Consistent T :=
    Entailment.unprovable_iff_consistent_adjoin.mp (consistent_unprovable 𝗣𝗔)
  obtain ⟨V, _, _, _, _, hV⟩ := exists_countable_nonstandard
  have hTV : T.Consistent V :=
    (consistent.defined T).mp <| (hV T.consistent.val).mpr <|
      (consistent.defined T).mpr <| (standard_consistent T).mpr hT
  have hTV' : ¬Derivable T (∅ : V) := fun h ↦ hTV <|
    Derivable.toProvable <| h.wk (by simp) (by intro x hx; simp at hx)
  obtain ⟨C, -⟩ := exists_completion (c := (∅ : V)) (by simp) hTV'
  have hC : C.Model↓[ℒₒᵣ] ⊧* T := inferInstance
  have hC' : C.Model↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_ss hC (Set.subset_insert _ _)
  refine ⟨C.Model, inferInstance, hC', Completion.countable_model C,
    Completion.recursivelySaturated C, fun h ↦ ?_⟩
  exact Semantics.Not.models_not.mp (Theory.models C.Model T (Set.mem_insert _ _))
    ((consistent.defined 𝗣𝗔).mpr h)

end P0026
