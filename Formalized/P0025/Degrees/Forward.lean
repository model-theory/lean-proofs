module

public import Formalized.P0025
public import Formalized.P0025.ParameterFree.Main
public import Formalized.P0025.Tennenbaum.Main
public import TauCeti.Computability.Jump.Basic
import Formalized.P0025.Sentences.Axioms
import TauCeti.Computability.Hierarchy.Post

/-!
# P0025: the oracles that compute an operation of a nonstandard model

Let `M` be a nonstandard model with the universe `ℕ`, and suppose that the addition or the
multiplication of `M` is computable from the set `B`.

* If `M` is a model of `IE₁⁻`, then `B` is of PA degree (`P0025.isPADegree_of_model`).
* If `M` is a model of `∀E₁(ℕ)`, then `B` is of PA degree over the halting problem
  (`P0025.isPADegreeOver_of_model`).

In both cases `M` has a nonstandard initial segment `J` that satisfies Peano arithmetic, and
`P0025.exists_path` gives an infinite path of an infinite binary tree `D` if `D` is defined in `J`
by a bounded formula with a nonstandard parameter `K`. If `D` is computable from the halting
problem, then `D` and its complement are of the form `{s | ∃ w, ∀ v, ¬ δ(s, w, v)}`, where `δ` is a
bounded existential formula. For standard `s` and `w` the statement `∀ v ≤ K, ¬ δ(s, w, v)` is true
in `J` if and only if `∀ v, ¬ δ(s, w, v)` is true in `ℕ`, because `M` satisfies all true universal
sentences.
-/

@[expose] public section

open FirstOrder FirstOrder.Language TauCeti.ArithmeticalHierarchy

universe u

namespace P0025

open Question

/-! ### Trees that are computable from the halting problem -/

/-- What is computable from the halting problem is computable from the Turing jump of `∅`. -/
theorem computableIn_jump_of_haltingSet {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β}
    (hf : ComputableIn (oracle haltingSet) f) :
    ComputableIn {((∅ : Set ℕ).jump).oracle} f := by
  refine RecursiveIn.subst hf ?_
  rintro g rfl
  have h := Set.turingReducible_jump_of_rePred ∅ (A := haltingSet) rePred_haltingSet
  rw [Set.oracle_eq_indicator] at h
  exact h

/-- A set of finite sequences that is computable from the halting problem, and its complement, are
of the form `{s | ∃ w, ∀ v, ¬ δ(s, w, v)}` with bounded existential formulas `δ`. The sequence `s`
of length `n` is given by `n` and by the number `r` with the binary digits `s`. -/
theorem exists_fml_of_computableIn_haltingSet {D : Set (List Bool)}
    (hD : ComputableIn (oracle haltingSet) (D.indicator 1 : List Bool → ℕ)) :
    ∃ δ₁ δ₀ : Fml (Option (Fin 3)), δ₁.sg true ∧ δ₀.sg true ∧
      (∀ n r : ℕ, digits n r ∈ D ↔ ∃ w, ∀ v, ¬ δ₁.Holds (push v ![n, r, w])) ∧
      ∀ n r : ℕ, ¬ digits n r ∈ D ↔ ∃ w, ∀ v, ¬ δ₀.Holds (push v ![n, r, w]) := by
  have hind (s : List Bool) : (D.indicator 1 s : ℕ) = 1 ↔ s ∈ D := by
    by_cases h : s ∈ D <;> simp [h]
  -- the relation is `Δ₂`
  have h₁ : IsSigma (∅ : Set ℕ).jump 0 fun q : ℕ × ℕ => digits q.1 q.2 ∈ D := by
    refine isSigma_zero_iff.2 ⟨fun q => (D.indicator 1 (digits q.1 q.2) : ℕ) == 1, ?_, fun q => ?_⟩
    · have h₂ : Primrec fun m : ℕ => (m == 1 : Bool) :=
        Primrec.beq.comp Primrec.id (Primrec.const 1)
      exact h₂.computableIn.comp
        ((computableIn_jump_of_haltingSet hD).comp primrec_digits.computableIn)
    · rw [beq_iff_eq, hind]
  obtain ⟨h₂, h₃⟩ := isDelta_iff.1 (isDelta_two_iff_isSigma_zero_jump.2 h₁)
  -- a `Σ₂` relation has the required form
  have key {p : ℕ × ℕ → Prop} (hp : IsSigma ∅ 2 p) : ∃ δ : Fml (Option (Fin 3)), δ.sg true ∧
      ∀ n r : ℕ, p (n, r) ↔ ∃ w, ∀ v, ¬ δ.Holds (push v ![n, r, w]) := by
    obtain ⟨q, hq, hpq⟩ := isSigma_succ_iff.1 hp
    have hre : REPred (· ∈ {u : Fin 3 → ℕ | ¬ q ((u 0, u 1), u 2)}) :=
      (isSigma_one_empty_iff_rePred.1 (isSigma_not_iff.2 hq)).comp
        ((((Primrec.fin_app.comp Primrec.id (Primrec.const 0)).pair
          (Primrec.fin_app.comp Primrec.id (Primrec.const 1))).pair
            (Primrec.fin_app.comp Primrec.id (Primrec.const 2))).to_comp)
    obtain ⟨δ, hδ, hδ'⟩ := exists_fml_of_rePred hre
    refine ⟨δ, hδ, fun n r => (hpq (n, r)).trans (exists_congr fun w => ?_)⟩
    rw [← not_exists, ← hδ' ![n, r, w] ]
    exact not_not.symm
  obtain ⟨δ₁, h₄, h₅⟩ := key h₂
  obtain ⟨δ₀, h₆, h₇⟩ := key (isSigma_not_iff.2 h₃)
  exact ⟨δ₁, δ₀, h₄, h₆, h₅, h₇⟩

/-! ### Models of `∀E₁(ℕ)` -/

variable {M : Type u} [PAMinus M]

/-- If a bounded existential formula `δ(v, x)` is false in `ℕ` for some natural numbers `x` and all
`v`, then the same is true in every model of `∀E₁(ℕ)`. -/
theorem not_holds_of_models (hM : @Theory.Model lang M (lstr M) Question.trueForallE₁) {k : ℕ}
    {δ : Fml (Option (Fin k))} (hδ : δ.sg true) {x : Fin k → ℕ}
    (h : ∀ v : ℕ, ¬ δ.Holds (push v x)) (v : M) :
    ¬ δ.Holds (push v fun i => ((x i : ℕ) : M)) := by
  let _ := lstr M
  let φ : Fml (Option (Fin k)) :=
    .and (.conj fun j : Fin k => .eq (.var (some j)) (.num (x j))) δ
  have hφ : φ.sg true := by
    simp only [φ, Fml.sg, hδ, Bool.and_true]
    exact Fml.sg_conj fun _ => rfl
  have hnat (u : Option (Fin k) → ℕ) : ¬ φ.Holds u := by
    rintro ⟨h₁, h₂⟩
    have h₃ := (Fml.holds_conj u).1 h₁
    refine h (u none) ?_
    convert h₂ using 1
    funext o
    cases o with
    | none => rfl
    | some j => exact (h₃ j).symm
  have h₁ := (Fact.holds_ofFalse (M := M) hφ hnat).1 (Fact.models_sentence.1
    (hM.realize_of_mem _ (Fact.sentence_mem _)))
  exact fun h₂ => h₁ (push v fun i => ((x i : ℕ) : M)) ⟨(Fml.holds_conj _).2 fun j => rfl, h₂⟩

/-- **Trees that are computable from the halting problem.** Let `M` be a nonstandard model of
`∀E₁(ℕ)`, and suppose that the addition or the multiplication of `M` is computable with the oracles
`O`. Then every infinite binary tree that is computable from the halting problem has an infinite
path that is computable with the oracles `O`. -/
theorem exists_path_of_computableIn_haltingSet [Primcodable M]
    (hM : @Theory.Model lang M (lstr M) Question.trueForallE₁)
    (hseg : @HasPASegment M (lstr M)) {D : Set (List Bool)} (hD : IsBinaryTree D)
    (hinf : D.Infinite) (hcomp : ComputableIn (oracle haltingSet) (D.indicator 1 : List Bool → ℕ))
    {O : Set (ℕ →. ℕ)}
    (h : ComputableIn₂ O (fun x y : M => x + y) ∨ ComputableIn₂ O fun x y : M => x * y) :
    ∃ f : ℕ → Bool, IsPath D f ∧ ComputableIn O f := by
  obtain ⟨J, hJ, ⟨x, hx, hx'⟩, hind⟩ := hasPASegment_iff.1 hseg
  obtain ⟨δ₁, δ₀, h₁, h₀, hD₁, hD₀⟩ := exists_fml_of_computableIn_haltingSet hcomp
  let _ := paMinusSubsemiring J hJ
  have hK : ∀ k : ℕ, (k : J) < ⟨x, hx⟩ := fun k => hx' k
  generalize (⟨x, hx⟩ : J) = K at hK
  let e : Option (Fin 3) → Option (Option (Fin 3)) := fun o =>
    o.elim none ![some (some 0), some (some 1), some none]
  let ε (δ : Fml (Option (Fin 3))) : Fml (Option (Fin 3)) :=
    .ball (.var (some 2)) (.not (δ.map e))
  -- the formula `ε δ` has the right meaning in `J` for standard elements
  have key {δ : Fml (Option (Fin 3))} (hδ : δ.sg true) (n r w : ℕ) :
      (ε δ).Holds (push (w : J) ![(n : J), (r : J), K]) ↔
        ∀ v, ¬ δ.Holds (push v ![n, r, w]) := by
    have h₂ (v : J) : (δ.map e).Holds (push v (push (w : J) ![(n : J), (r : J), K])) ↔
        δ.Holds (push v ![(n : J), (r : J), (w : J)]) := by
      rw [Fml.holds_map]
      refine iff_of_eq (congrArg δ.Holds (funext fun o => ?_))
      match o with
      | none => rfl
      | some 0 => rfl
      | some 1 => rfl
      | some 2 => rfl
    have h₃ : ![(n : J), (r : J), (w : J)] = fun i => ((![n, r, w] i : ℕ) : J) := by
      funext i; fin_cases i <;> rfl
    constructor
    · intro h₄ v hv
      refine h₄ (v : J) (hK v).le ((h₂ v).2 ?_)
      have h₅ := Fml.holds_natCast (M := J) hδ hv
      convert h₅ using 1
      funext o
      match o with
      | none => rfl
      | some 0 => rfl
      | some 1 => rfl
      | some 2 => rfl
    · intro h₄ v _ hv
      have h₅ := (h₂ v).1 hv
      rw [h₃] at h₅
      refine not_holds_of_models hM hδ h₄ (v : M) ?_
      have h₆ := (Fml.holds_comp_iff (isInitial_subtype J hJ) δ _).2 h₅
      convert h₆ using 1
      funext o
      cases o <;> rfl
  exact exists_path J hJ hind hD hinf (omegaFml (ε δ₁) (ε δ₀)) hK
    (fun n r _ => holds_omegaFml hK (key h₁ n r) (key h₀ n r) (hD₁ n r) (hD₀ n r)) h

/-! ### The degrees of the oracles -/

section Degrees

variable {M : Type} [lang.Structure M]

/-- If the addition or the multiplication of a nonstandard model of `IE₁⁻` with the universe `ℕ` is
computable from `B`, then `B` is of PA degree. -/
theorem isPADegree_of_model (hM : IsModelIE₁Minus M) (hns : IsNonstandard M) (e : M ≃ ℕ)
    {B : Set ℕ} (h : AddComputableFrom e B ∨ MulComputableFrom e B) : IsPADegree B := by
  obtain ⟨i, rfl⟩ := exists_paMinus hM.paMinus
  obtain ⟨y, hy⟩ := (isNonstandard_iff M).1 hns
  have hseg := hasPASegment_of_freeInduction (freeInduction_of_isModelIE₁Minus hM) hy
  let _ := Primcodable.ofEquiv ℕ e
  intro D hD hinf hcomp
  exact exists_path_of_computable hseg hD hinf hcomp
    (h.imp (computableIn₂_of_equiv e) (computableIn₂_of_equiv e))

/-- If the addition or the multiplication of a nonstandard model of `∀E₁(ℕ)` with the universe `ℕ`
is computable from `B`, then `B` is of PA degree over the halting problem. -/
theorem isPADegreeOver_of_model (hM : M ⊨ Question.trueForallE₁) (hns : IsNonstandard M)
    (e : M ≃ ℕ) {B : Set ℕ} (h : AddComputableFrom e B ∨ MulComputableFrom e B) :
    IsPADegreeOver B haltingSet := by
  have hseg := hasPASegment_of_tau M (isModelPAMinus_of_trueForallE₁ hM)
    (hM.realize_of_mem _ tau_mem) hns
  obtain ⟨i, rfl⟩ := exists_paMinus (isModelPAMinus_of_trueForallE₁ hM)
  let _ := Primcodable.ofEquiv ℕ e
  intro D hD hinf hcomp
  exact exists_path_of_computableIn_haltingSet hM hseg hD hinf hcomp
    (h.imp (computableIn₂_of_equiv e) (computableIn₂_of_equiv e))

end Degrees

end P0025
