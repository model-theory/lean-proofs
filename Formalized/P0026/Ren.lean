module

public import Formalized.P0026.Defs

/-!
# P0026: translation of relational formulas into arithmetical formulas

A formula of the relational language `Lr` is translated into a formula of `ℒₒᵣ`: the atomic
formulas `add(x, y, z)` and `mul(x, y, z)` become `x + y = z` and `x · y = z`, and the constant
`^&a` becomes the constant `^&g.[a]`, where `g` is a coded vector. The translation `ren g` is
defined by recursion on formulas in the sense of the model `M`.

The file proves that `ren g` commutes with the connectives, the quantifiers, negation and
substitution, and that `ren g p` depends only on the values of `g` at the constants which occur in
`p`. The proofs are inductions on formulas in the sense of `M`. They are easy because the terms of
`Lr` are variables. The last theorem says which constants can occur in a formula after a
substitution.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {g g' p q n m w a t : M}

/-! ## Symbols and terms of the relational language -/

lemma quote_Lr_eq : (⌜Lr.eq⌝ : M) = 0 := Nat.cast_zero

lemma quote_Lr_add : (⌜Lr.add⌝ : M) = 0 := Nat.cast_zero

lemma quote_Lr_mul : (⌜Lr.mul⌝ : M) = 1 := Nat.cast_one

/-- The language `Lr` has, also in the sense of `M`, only the three relation symbols `eq`, `add` and
`mul`. -/
theorem isRel_Lr_iff {k R : M} : Lr.IsRel k R ↔
    (k = 2 ∧ R = ⌜Lr.eq⌝) ∨ (k = 3 ∧ R = ⌜Lr.add⌝) ∨ (k = 3 ∧ R = ⌜Lr.mul⌝) := by
  rw [quote_Lr_eq, quote_Lr_add, quote_Lr_mul, isRel_def]
  simp [Language.isRel, Language.LORDefinable.rel]

@[simp] lemma isRel_Lr_eq : Lr.IsRel (2 : M) ⌜Lr.eq⌝ := isRel_Lr_iff.mpr (.inl ⟨rfl, rfl⟩)

@[simp] lemma isRel_Lr_add : Lr.IsRel (3 : M) ⌜Lr.add⌝ := isRel_Lr_iff.mpr (.inr (.inl ⟨rfl, rfl⟩))

@[simp] lemma isRel_Lr_mul : Lr.IsRel (3 : M) ⌜Lr.mul⌝ := isRel_Lr_iff.mpr (.inr (.inr ⟨rfl, rfl⟩))

/-- The language `Lr` has no function symbols, also in the sense of `M`. -/
theorem not_isFunc_Lr {k f : M} : ¬Lr.IsFunc k f := by
  rw [isFunc_def]
  simp only [Language.isFunc, Language.LORDefinable.func]
  rintro h
  have h : k = 0 ∧ k = 1 := by simpa using h
  exact zero_ne_one (h.1.symm.trans h.2)

/-- The terms of `Lr` are the variables. -/
theorem isUTerm_Lr_iff : IsUTerm Lr t ↔ (∃ z, t = ^#z) ∨ ∃ x, t = ^&x := by
  constructor
  · intro ht
    rcases ht.case with h | h | ⟨k, f, v, hf, -⟩
    · exact .inl h
    · exact .inr h
    · exact absurd hf not_isFunc_Lr
  · rintro (⟨z, rfl⟩ | ⟨x, rfl⟩) <;> simp

lemma isUTermVec_const {b c : M} : IsUTermVec Lr 3 (?[^&a, ^&b, ^&c] : M) := by
  rw [show (3 : M) = 2 + 1 by norm_num]
  simp

/-! ## Renaming the constants in terms -/

namespace Ren

/-- Blueprint of the renaming of the constants in a term of `Lr`. -/
def termBlueprint : Language.TermRec.Blueprint 1 where
  bvar := .mkSigma “y z g. !qqBvarDef y z”
  fvar := .mkSigma “y x g. ∃ b, !nthDef b g x ∧ !qqFvarDef y b”
  func := .mkSigma “y k f v v' g. y = 0”

/-- The recursion that renames the constants in a term of `Lr`. -/
noncomputable def termConstruction : Language.TermRec.Construction M termBlueprint where
  bvar (_ z) := ^#z
  fvar (param x) := ^&((param 0).[x])
  func (_ _ _ _ _) := 0
  bvar_defined := .mk fun v ↦ by simp [termBlueprint]
  fvar_defined := .mk fun v ↦ by simp [termBlueprint]
  func_defined := .mk fun v ↦ by simp [termBlueprint]

end Ren

/-- `renTerm g t` arises from the term `t` of `Lr` if the constant `^&a` is replaced by
`^&g.[a]`. -/
noncomputable def renTerm (g t : M) : M := Ren.termConstruction.result Lr ![g] t

/-- `renTermVec g k v` arises from the vector `v` of length `k` if `renTerm g` is applied to all its
entries. -/
noncomputable def renTermVec (g k v : M) : M := Ren.termConstruction.resultVec Lr ![g] k v

/-- The defining formula of `renTerm`, with the argument order `(y, g, t)`. -/
noncomputable def renTermGraph : 𝚺ᴬ₁.Semisentence 3 :=
  (Ren.termBlueprint.result Lr).rew <| Rew.subst ![#0, #2, #1]

/-- The defining formula of `renTermVec`, with the argument order `(y, g, k, v)`. -/
noncomputable def renTermVecGraph : 𝚺ᴬ₁.Semisentence 4 :=
  (Ren.termBlueprint.resultVec Lr).rew <| Rew.subst ![#0, #2, #3, #1]

section

variable {Γ : SigmaPiDelta} {i : ℕ}

instance renTerm.defined : 𝚺ᴬ₁-Function₂ (renTerm : M → M → M) via renTermGraph := .mk fun v ↦ by
  simpa [renTermGraph, renTerm, Matrix.constant_eq_singleton, Matrix.comp_vecCons']
    using Ren.termConstruction.result_defined.defined ![v 0, v 2, v 1]

instance renTerm.definable : 𝚺ᴬ₁-Function₂ (renTerm : M → M → M) := renTerm.defined.to_definable

instance renTerm.definable' : Γᴬ_[i + 1]-Function₂ (renTerm : M → M → M) :=
  renTerm.definable.of_sigmaOne

instance renTermVec.defined :
    𝚺ᴬ₁-Function₃ (renTermVec : M → M → M → M) via renTermVecGraph := .mk fun v ↦ by
  simpa [renTermVecGraph, renTermVec, Matrix.constant_eq_singleton, Matrix.comp_vecCons']
    using Ren.termConstruction.resultVec_defined.defined ![v 0, v 2, v 3, v 1]

instance renTermVec.definable : 𝚺ᴬ₁-Function₃ (renTermVec : M → M → M → M) :=
  renTermVec.defined.to_definable

instance renTermVec.definable' : Γᴬ_[i + 1]-Function₃ (renTermVec : M → M → M → M) :=
  renTermVec.definable.of_sigmaOne

end

@[simp] lemma renTerm_bvar (z : M) : renTerm g ^#z = ^#z := by
  simp [renTerm, Ren.termConstruction]

@[simp] lemma renTerm_fvar (x : M) : renTerm g ^&x = ^&(g.[x]) := by
  simp [renTerm, Ren.termConstruction]

lemma isSemiterm_renTerm (ht : IsSemiterm Lr n t) : IsSemiterm ℒₒᵣ n (renTerm g t) := by
  rcases isUTerm_Lr_iff.mp ht.isUTerm with ⟨z, rfl⟩ | ⟨x, rfl⟩
  · simpa using ht
  · simp

lemma isUTerm_renTerm (ht : IsUTerm Lr t) : IsUTerm ℒₒᵣ (renTerm g t) := by
  rcases isUTerm_Lr_iff.mp ht with ⟨z, rfl⟩ | ⟨x, rfl⟩ <;> simp

lemma renTerm_termBShift (ht : IsUTerm Lr t) :
    renTerm g (termBShift Lr t) = termBShift ℒₒᵣ (renTerm g t) := by
  rcases isUTerm_Lr_iff.mp ht with ⟨z, rfl⟩ | ⟨x, rfl⟩ <;> simp

lemma renTerm_congr (ht : IsUTerm Lr t)
    (h : ∀ a, a ∈ termFreeVariables Lr t → g.[a] = g'.[a]) : renTerm g t = renTerm g' t := by
  rcases isUTerm_Lr_iff.mp ht with ⟨z, rfl⟩ | ⟨x, rfl⟩
  · simp
  · simp [h x (by simp)]

lemma len_renTermVec {k v : M} (hv : IsUTermVec Lr k v) : len (renTermVec g k v) = k :=
  Ren.termConstruction.resultVec_lh Lr _ hv

lemma nth_renTermVec {k v i : M} (hv : IsUTermVec Lr k v) (hi : i < k) :
    (renTermVec g k v).[i] = renTerm g v.[i] :=
  Ren.termConstruction.nth_resultVec Lr _ hv hi

lemma isSemitermVec_renTermVec {k v : M} (hv : IsSemitermVec Lr k n v) :
    IsSemitermVec ℒₒᵣ k n (renTermVec g k v) :=
  IsSemitermVec.iff.mpr ⟨len_renTermVec hv.isUTerm, fun i hi ↦ by
    rw [nth_renTermVec hv.isUTerm hi]
    exact isSemiterm_renTerm (hv.nth hi)⟩

lemma renTermVec_qVec (hw : IsSemitermVec Lr n m w) :
    renTermVec g (n + 1) (qVec Lr w) = qVec ℒₒᵣ (renTermVec g n w) := by
  have hw' : IsSemitermVec ℒₒᵣ n m (renTermVec g n w) := isSemitermVec_renTermVec hw
  apply nth_ext' (n + 1) (len_renTermVec hw.qVec.isUTerm) hw'.qVec.lh
  intro i hi
  rw [nth_renTermVec hw.qVec.isUTerm hi]
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simp
  · have hi : i < n := by simpa using hi
    rw [nth_qVec_succ hw.isUTerm hi, nth_qVec_succ hw'.isUTerm hi, nth_renTermVec hw.isUTerm hi,
      renTerm_termBShift (hw.isUTerm.nth hi)]

lemma renTerm_termSubst (hw : IsSemitermVec Lr n m w) (ht : IsSemiterm Lr n t) :
    renTerm g (termSubst Lr w t) = termSubst ℒₒᵣ (renTermVec g n w) (renTerm g t) := by
  rcases isUTerm_Lr_iff.mp ht.isUTerm with ⟨z, rfl⟩ | ⟨x, rfl⟩
  · have hz : z < n := by simpa using ht
    simp [nth_renTermVec hw.isUTerm hz]
  · simp

/-! ## The translation of formulas -/

/-- The left side of the equation into which `ren g` translates an atomic formula. -/
noncomputable def renLhs (g k R v : M) : M :=
  if k = 2 then renTerm g v.[0]
  else if R = 0 then renTerm g v.[0] ^+ renTerm g v.[1]
  else renTerm g v.[0] ^* renTerm g v.[1]

/-- The right side of the equation into which `ren g` translates an atomic formula. -/
noncomputable def renRhs (g k v : M) : M := if k = 2 then renTerm g v.[1] else renTerm g v.[2]

lemma renLhs_eq {R v : M} : renLhs g 2 R v = renTerm g v.[0] := ite_eq_left rfl

lemma renLhs_add {v : M} : renLhs g 3 ⌜Lr.add⌝ v = renTerm g v.[0] ^+ renTerm g v.[1] := by
  rw [renLhs, ite_eq_right (by simp), ite_eq_left quote_Lr_add]

lemma renLhs_mul {v : M} : renLhs g 3 ⌜Lr.mul⌝ v = renTerm g v.[0] ^* renTerm g v.[1] := by
  rw [renLhs, ite_eq_right (by simp), ite_eq_right (by rw [quote_Lr_mul]; simp)]

lemma renRhs_two {v : M} : renRhs g 2 v = renTerm g v.[1] := ite_eq_left rfl

lemma renRhs_three {v : M} : renRhs g 3 v = renTerm g v.[2] := ite_eq_right (by simp)

section

variable {k R v : M} (hR : Lr.IsRel k R) (hv : IsSemitermVec Lr k n v)

include hR hv

lemma isSemiterm_renLhs : IsSemiterm ℒₒᵣ n (renLhs g k R v) := by
  rcases isRel_Lr_iff.mp hR with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [renLhs_eq]
    exact isSemiterm_renTerm (hv.nth (by simp))
  · rw [renLhs_add]
    simp [qqAdd, isSemiterm_renTerm (hv.nth (i := 0) (by simp)),
      isSemiterm_renTerm (hv.nth (i := 1) (by simp))]
  · rw [renLhs_mul]
    simp [qqMul, isSemiterm_renTerm (hv.nth (i := 0) (by simp)),
      isSemiterm_renTerm (hv.nth (i := 1) (by simp))]

lemma isSemiterm_renRhs : IsSemiterm ℒₒᵣ n (renRhs g k v) := by
  rcases isRel_Lr_iff.mp hR with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [renRhs_two]
    exact isSemiterm_renTerm (hv.nth (by simp))
  all_goals
    rw [renRhs_three]
    exact isSemiterm_renTerm (hv.nth (by norm_num))

lemma renLhs_termSubstVec (hw : IsSemitermVec Lr n m w) :
    renLhs g k R (termSubstVec Lr k w v) = termSubst ℒₒᵣ (renTermVec g n w) (renLhs g k R v) := by
  have h (i : M) (hi : i < k) : renTerm g (termSubstVec Lr k w v).[i] =
      termSubst ℒₒᵣ (renTermVec g n w) (renTerm g v.[i]) := by
    rw [nth_termSubstVec hv.isUTerm hi, renTerm_termSubst hw (hv.nth hi)]
  have h' (i : M) (hi : i < k) : IsUTerm ℒₒᵣ (renTerm g v.[i]) :=
    isUTerm_renTerm (hv.nth hi).isUTerm
  rcases isRel_Lr_iff.mp hR with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [renLhs_eq, renLhs_eq, h 0 (by simp)]
  · rw [renLhs_add, renLhs_add, h 0 (by simp), h 1 (by simp)]
    simp [qqAdd, h' 0 (by simp), h' 1 (by simp)]
  · rw [renLhs_mul, renLhs_mul, h 0 (by simp), h 1 (by simp)]
    simp [qqMul, h' 0 (by simp), h' 1 (by simp)]

lemma renRhs_termSubstVec (hw : IsSemitermVec Lr n m w) :
    renRhs g k (termSubstVec Lr k w v) = termSubst ℒₒᵣ (renTermVec g n w) (renRhs g k v) := by
  have h (i : M) (hi : i < k) : renTerm g (termSubstVec Lr k w v).[i] =
      termSubst ℒₒᵣ (renTermVec g n w) (renTerm g v.[i]) := by
    rw [nth_termSubstVec hv.isUTerm hi, renTerm_termSubst hw (hv.nth hi)]
  rcases isRel_Lr_iff.mp hR with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [renRhs_two, renRhs_two, h 1 (by simp)]
  all_goals rw [renRhs_three, renRhs_three, h 2 (by norm_num)]

omit hv in
lemma renLhs_congr (hv : IsUTermVec Lr k v)
    (h : ∀ a, (∃ i < k, a ∈ termFreeVariables Lr v.[i]) → g.[a] = g'.[a]) :
    renLhs g k R v = renLhs g' k R v := by
  have h' (i : M) (hi : i < k) : renTerm g v.[i] = renTerm g' v.[i] :=
    renTerm_congr (hv.nth hi) fun a ha ↦ h a ⟨i, hi, ha⟩
  rcases isRel_Lr_iff.mp hR with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [renLhs_eq, renLhs_eq, h' 0 (by simp)]
  · rw [renLhs_add, renLhs_add, h' 0 (by simp), h' 1 (by simp)]
  · rw [renLhs_mul, renLhs_mul, h' 0 (by simp), h' 1 (by simp)]

omit hv in
lemma renRhs_congr (hv : IsUTermVec Lr k v)
    (h : ∀ a, (∃ i < k, a ∈ termFreeVariables Lr v.[i]) → g.[a] = g'.[a]) :
    renRhs g k v = renRhs g' k v := by
  have h' (i : M) (hi : i < k) : renTerm g v.[i] = renTerm g' v.[i] :=
    renTerm_congr (hv.nth hi) fun a ha ↦ h a ⟨i, hi, ha⟩
  rcases isRel_Lr_iff.mp hR with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · rw [renRhs_two, renRhs_two, h' 1 (by simp)]
  all_goals rw [renRhs_three, renRhs_three, h' 2 (by norm_num)]

end

/-- The defining formula of `renLhs`, with the argument order `(y, g, k, R, v)`. -/
noncomputable def renLhsGraph : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “y g k R v. ∃ a, !nthDef a v 0 ∧ ∃ b, !nthDef b v 1 ∧
    ∃ a', !renTermGraph a' g a ∧ ∃ b', !renTermGraph b' g b ∧
    (k = 2 → y = a') ∧ (k ≠ 2 → R = 0 → !qqAddGraph y a' b') ∧
    (k ≠ 2 → R ≠ 0 → !qqMulGraph y a' b')”

/-- The defining formula of `renRhs`, with the argument order `(y, g, k, v)`. -/
noncomputable def renRhsGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y g k v. ∃ b, !nthDef b v 1 ∧ ∃ c, !nthDef c v 2 ∧
    (k = 2 → !renTermGraph y g b) ∧ (k ≠ 2 → !renTermGraph y g c)”

instance renLhs.defined : 𝚺ᴬ₁-Function₄ (renLhs : M → M → M → M → M) via renLhsGraph :=
  .mk fun v ↦ by
    by_cases hk : v 2 = 2 <;> by_cases hR : v 3 = 0 <;> simp [renLhsGraph, renLhs, hk, hR]

instance renRhs.defined : 𝚺ᴬ₁-Function₃ (renRhs : M → M → M → M) via renRhsGraph :=
  .mk fun v ↦ by by_cases hk : v 2 = 2 <;> simp [renRhsGraph, renRhs, hk]

namespace Ren

/-- Blueprint of `ren`. -/
noncomputable def blueprint : UformulaRec1.Blueprint where
  rel := .mkSigma
    “y g k R v. ∃ s, !renLhsGraph s g k R v ∧ ∃ t, !renRhsGraph t g k v ∧ !qqEQDef y s t”
  nrel := .mkSigma
    “y g k R v. ∃ s, !renLhsGraph s g k R v ∧ ∃ t, !renRhsGraph t g k v ∧ !qqNEQDef y s t”
  verum := .mkSigma “y g. !qqVerumDef y”
  falsum := .mkSigma “y g. !qqFalsumDef y”
  and := .mkSigma “y g p₁ p₂ y₁ y₂. !qqAndDef y y₁ y₂”
  or := .mkSigma “y g p₁ p₂ y₁ y₂. !qqOrDef y y₁ y₂”
  all := .mkSigma “y g p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqAllDef y y₁”
  exs := .mkSigma “y g p₁ ys. ∃ y₁, !nthDef y₁ ys 0 ∧ !qqExsDef y y₁”

/-- The recursion that defines `ren`. -/
noncomputable def construction : UformulaRec1.Construction M blueprint where
  rel g := fun k R v ↦ renLhs g k R v ^= renRhs g k v
  nrel g := fun k R v ↦ renLhs g k R v ^≠ renRhs g k v
  verum _ := ^⊤
  falsum _ := ^⊥
  and _ := fun _ _ y₁ y₂ ↦ y₁ ^⋏ y₂
  or _ := fun _ _ y₁ y₂ ↦ y₁ ^⋎ y₂
  all _ := fun _ ys ↦ ^∀ ys.[0]
  exs _ := fun _ ys ↦ ^∃ ys.[0]
  rel_defined := .mk fun v ↦ by simp [blueprint]
  nrel_defined := .mk fun v ↦ by simp [blueprint]
  verum_defined := .mk fun v ↦ by simp [blueprint]
  falsum_defined := .mk fun v ↦ by simp [blueprint]
  and_defined := .mk fun v ↦ by simp [blueprint]
  or_defined := .mk fun v ↦ by simp [blueprint]
  all_defined := .mk fun v ↦ by simp [blueprint]
  exs_defined := .mk fun v ↦ by simp [blueprint]

end Ren

/-- The defining formula of `ren`, with the argument order `(y, g, p)`. -/
noncomputable def renGraph : 𝚺ᴬ₁.Semisentence 3 := Ren.blueprint.result Lr

/-- `ren g p` is the formula of `ℒₒᵣ` that arises from the formula `p` of `Lr` if `x + y = z` and
`x · y = z` are written for the graphs of addition and multiplication, and if the constant `^&a` is
replaced by `^&g.[a]`. -/
noncomputable def ren (g p : M) : M := Ren.construction.result Lr g p

instance ren.defined : 𝚺ᴬ₁-Function₂ (ren : M → M → M) via renGraph :=
  Ren.construction.result_defined

instance ren.definable : 𝚺ᴬ₁-Function₂ (ren : M → M → M) := ren.defined.to_definable

instance ren.definable' {Γ : SigmaPiDelta} {i : ℕ} : Γᴬ_[i + 1]-Function₂ (ren : M → M → M) :=
  ren.definable.of_sigmaOne

lemma ren_rel {k R v : M} (hR : Lr.IsRel k R) (hv : IsUTermVec Lr k v) :
    ren g (^rel k R v) = (renLhs g k R v ^= renRhs g k v) := by
  simp [ren, Ren.construction, hR, hv]

lemma ren_nrel {k R v : M} (hR : Lr.IsRel k R) (hv : IsUTermVec Lr k v) :
    ren g (^nrel k R v) = (renLhs g k R v ^≠ renRhs g k v) := by
  simp [ren, Ren.construction, hR, hv]

section constants

variable {b c : M}

/-- The sentence `a = b` is translated into `g(a) = g(b)`. -/
theorem ren_const_eq : ren g (^rel 2 ⌜Lr.eq⌝ ?[^&a, ^&b]) = (^&(g.[a]) ^= ^&(g.[b])) := by
  rw [ren_rel isRel_Lr_eq (by simp), renLhs_eq, renRhs_two]
  simp

/-- The sentence `a ≠ b` is translated into `g(a) ≠ g(b)`. -/
theorem ren_const_neq : ren g (^nrel 2 ⌜Lr.eq⌝ ?[^&a, ^&b]) = (^&(g.[a]) ^≠ ^&(g.[b])) := by
  rw [ren_nrel isRel_Lr_eq (by simp), renLhs_eq, renRhs_two]
  simp

/-- The sentence `add(a, b, c)` is translated into `g(a) + g(b) = g(c)`. -/
theorem ren_const_add : ren g (^rel 3 ⌜Lr.add⌝ ?[^&a, ^&b, ^&c]) =
    (^&(g.[a]) ^+ ^&(g.[b]) ^= ^&(g.[c])) := by
  rw [ren_rel isRel_Lr_add isUTermVec_const, renLhs_add, renRhs_three]
  simp

/-- The sentence `¬add(a, b, c)` is translated into `g(a) + g(b) ≠ g(c)`. -/
theorem ren_const_nadd : ren g (^nrel 3 ⌜Lr.add⌝ ?[^&a, ^&b, ^&c]) =
    (^&(g.[a]) ^+ ^&(g.[b]) ^≠ ^&(g.[c])) := by
  rw [ren_nrel isRel_Lr_add isUTermVec_const, renLhs_add, renRhs_three]
  simp

/-- The sentence `mul(a, b, c)` is translated into `g(a) · g(b) = g(c)`. -/
theorem ren_const_mul : ren g (^rel 3 ⌜Lr.mul⌝ ?[^&a, ^&b, ^&c]) =
    (^&(g.[a]) ^* ^&(g.[b]) ^= ^&(g.[c])) := by
  rw [ren_rel isRel_Lr_mul isUTermVec_const, renLhs_mul, renRhs_three]
  simp

/-- The sentence `¬mul(a, b, c)` is translated into `g(a) · g(b) ≠ g(c)`. -/
theorem ren_const_nmul : ren g (^nrel 3 ⌜Lr.mul⌝ ?[^&a, ^&b, ^&c]) =
    (^&(g.[a]) ^* ^&(g.[b]) ^≠ ^&(g.[c])) := by
  rw [ren_nrel isRel_Lr_mul isUTermVec_const, renLhs_mul, renRhs_three]
  simp

end constants

theorem ren_verum : ren g ^⊤ = ^⊤ := by simp [ren, Ren.construction]

theorem ren_falsum : ren g ^⊥ = ^⊥ := by simp [ren, Ren.construction]

theorem ren_and (hp : IsUFormula Lr p) (hq : IsUFormula Lr q) :
    ren g (p ^⋏ q) = ren g p ^⋏ ren g q := by simp [ren, Ren.construction, hp, hq]

theorem ren_or (hp : IsUFormula Lr p) (hq : IsUFormula Lr q) :
    ren g (p ^⋎ q) = ren g p ^⋎ ren g q := by simp [ren, Ren.construction, hp, hq]

theorem ren_all (hp : IsUFormula Lr p) : ren g (^∀ p) = ^∀ (ren g p) := by
  simp [ren, Ren.construction, hp]

theorem ren_exs (hp : IsUFormula Lr p) : ren g (^∃ p) = ^∃ (ren g p) := by
  simp [ren, Ren.construction, hp]

/-! ## The translation of formulas and the syntactical operations -/

/-- The translation of a formula of `Lr` is a formula of `ℒₒᵣ`. -/
theorem isSemiformula_ren (hp : IsSemiformula Lr n p) : IsSemiformula ℒₒᵣ n (ren g p) := by
  induction hp using IsSemiformula.sigma1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    simp [ren_rel hR hv.isUTerm, qqEQ, isSemiterm_renLhs hR hv, isSemiterm_renRhs hR hv]
  | nrel n k R v hR hv =>
    simp [ren_nrel hR hv.isUTerm, qqNEQ, isSemiterm_renLhs hR hv, isSemiterm_renRhs hR hv]
  | verum n => simp [ren_verum]
  | falsum n => simp [ren_falsum]
  | and n p q hp hq ihp ihq => simp [ren_and hp.isUFormula hq.isUFormula, ihp, ihq]
  | or n p q hp hq ihp ihq => simp [ren_or hp.isUFormula hq.isUFormula, ihp, ihq]
  | all n p hp ih => simp [ren_all hp.isUFormula, ih]
  | exs n p hp ih => simp [ren_exs hp.isUFormula, ih]

lemma isUFormula_ren (hp : IsUFormula Lr p) : IsUFormula ℒₒᵣ (ren g p) :=
  (isSemiformula_ren hp.isSemiformula).isUFormula

/-- The translation commutes with negation. -/
theorem ren_neg (hp : IsUFormula Lr p) : ren g (neg Lr p) = neg ℒₒᵣ (ren g p) := by
  induction hp using IsUFormula.ISigma1.sigma1_succ_induction with
  | definable => definability
  | rel k R v hR hv =>
    rw [neg_rel hR hv, ren_rel hR hv, ren_nrel hR hv,
      neg_eq (isSemiterm_renLhs hR hv.isSemitermVec).isUTerm
        (isSemiterm_renRhs hR hv.isSemitermVec).isUTerm]
  | nrel k R v hR hv =>
    rw [neg_nrel hR hv, ren_rel hR hv, ren_nrel hR hv,
      neg_neq (isSemiterm_renLhs hR hv.isSemitermVec).isUTerm
        (isSemiterm_renRhs hR hv.isSemitermVec).isUTerm]
  | verum => simp [ren_verum, ren_falsum]
  | falsum => simp [ren_verum, ren_falsum]
  | and p q hp hq ihp ihq =>
    rw [neg_and hp hq, ren_or hp.neg hq.neg, ren_and hp hq,
      neg_and (isUFormula_ren hp) (isUFormula_ren hq), ihp, ihq]
  | or p q hp hq ihp ihq =>
    rw [neg_or hp hq, ren_and hp.neg hq.neg, ren_or hp hq,
      neg_or (isUFormula_ren hp) (isUFormula_ren hq), ihp, ihq]
  | all p hp ih => rw [neg_all hp, ren_exs hp.neg, ren_all hp, neg_all (isUFormula_ren hp), ih]
  | exs p hp ih => rw [neg_ex hp, ren_all hp.neg, ren_exs hp, neg_ex (isUFormula_ren hp), ih]

/-- The translation commutes with the substitution of terms for the variables that are not bound in
the formula. -/
theorem ren_subst (hp : IsSemiformula Lr n p) (hw : IsSemitermVec Lr n m w) :
    ren g (subst Lr w p) = subst ℒₒᵣ (renTermVec g n w) (ren g p) := by
  revert m w
  induction hp using IsSemiformula.pi1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    intro m w hw
    rw [substs_rel hR hv.isUTerm, ren_rel hR (hw.termSubstVec hv).isUTerm, ren_rel hR hv.isUTerm,
      subst_qqEQ (isSemiterm_renLhs hR hv).isUTerm (isSemiterm_renRhs hR hv).isUTerm,
      renLhs_termSubstVec hR hv hw, renRhs_termSubstVec hR hv hw]
  | nrel n k R v hR hv =>
    intro m w hw
    rw [substs_nrel hR hv.isUTerm, ren_nrel hR (hw.termSubstVec hv).isUTerm, ren_nrel hR hv.isUTerm,
      subst_qqNEQ (isSemiterm_renLhs hR hv).isUTerm (isSemiterm_renRhs hR hv).isUTerm,
      renLhs_termSubstVec hR hv hw, renRhs_termSubstVec hR hv hw]
  | verum n => intro m w hw; simp [ren_verum]
  | falsum n => intro m w hw; simp [ren_falsum]
  | and n p q hp hq ihp ihq =>
    intro m w hw
    rw [substs_and hp.isUFormula hq.isUFormula,
      ren_and (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      ren_and hp.isUFormula hq.isUFormula,
      substs_and (isUFormula_ren hp.isUFormula) (isUFormula_ren hq.isUFormula), ihp hw, ihq hw]
  | or n p q hp hq ihp ihq =>
    intro m w hw
    rw [substs_or hp.isUFormula hq.isUFormula,
      ren_or (hp.subst hw).isUFormula (hq.subst hw).isUFormula,
      ren_or hp.isUFormula hq.isUFormula,
      substs_or (isUFormula_ren hp.isUFormula) (isUFormula_ren hq.isUFormula), ihp hw, ihq hw]
  | all n p hp ih =>
    intro m w hw
    rw [substs_all hp.isUFormula, ren_all (hp.subst hw.qVec).isUFormula, ren_all hp.isUFormula,
      substs_all (isUFormula_ren hp.isUFormula), ih hw.qVec, renTermVec_qVec hw]
  | exs n p hp ih =>
    intro m w hw
    rw [substs_ex hp.isUFormula, ren_exs (hp.subst hw.qVec).isUFormula, ren_exs hp.isUFormula,
      substs_ex (isUFormula_ren hp.isUFormula), ih hw.qVec, renTermVec_qVec hw]

/-- The translation commutes with the substitution of a constant. -/
theorem ren_substs1 (hp : IsSemiformula Lr 1 p) :
    ren g (substs1 Lr (^&a) p) = substs1 ℒₒᵣ (^&(g.[a])) (ren g p) := by
  have hw : IsSemitermVec Lr 1 0 (?[^&a] : M) := by simp
  have h : renTermVec g 1 (?[^&a] : M) = ?[^&(g.[a])] := by
    apply nth_ext' 1 (len_renTermVec hw.isUTerm) (by simp)
    intro i hi
    obtain rfl : i = 0 := lt_one_iff_eq_zero.mp hi
    rw [nth_renTermVec hw.isUTerm hi]
    simp
  rw [substs1, substs1, ren_subst hp hw, h]

/-! ## The constants which occur in a formula -/

lemma mem_listUnion_termFreeVariablesVec {k v b : M} (hv : IsUTermVec Lr k v) :
    b ∈ listUnion (termFreeVariablesVec Lr k v) ↔ ∃ i < k, b ∈ termFreeVariables Lr v.[i] := by
  rw [mem_listUnion_iff, len_termFreeVariablesVec hv]
  exact exists_congr fun i ↦ and_congr_right fun hi ↦ by rw [nth_termFreeVariablesVec hv hi]

/-- The translation of a formula depends only on the values at the constants which occur in it. -/
theorem ren_congr (hp : IsUFormula Lr p)
    (h : ∀ a, a ∈ freeVariables Lr p → g.[a] = g'.[a]) : ren g p = ren g' p := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = freeVariables Lr p := ⟨_, rfl⟩
  rw [← hZ] at h
  suffices H : ∀ q, IsUFormula Lr q → freeVariables Lr q ⊆ Z → ren g q = ren g' q from
    H p hp fun a ha ↦ hZ ▸ ha
  clear hZ hp
  intro q hq
  induction hq using IsUFormula.ISigma1.sigma1_succ_induction with
  | definable => definability
  | rel k R v hR hv =>
    intro hZ
    rw [freeVariables_rel hR hv] at hZ
    have h' (a : M) (ha : ∃ i < k, a ∈ termFreeVariables Lr v.[i]) : g.[a] = g'.[a] :=
      h a (hZ ((mem_listUnion_termFreeVariablesVec hv).mpr ha))
    rw [ren_rel hR hv, ren_rel hR hv, renLhs_congr hR hv h', renRhs_congr hR hv h']
  | nrel k R v hR hv =>
    intro hZ
    rw [freeVariables_nrel hR hv] at hZ
    have h' (a : M) (ha : ∃ i < k, a ∈ termFreeVariables Lr v.[i]) : g.[a] = g'.[a] :=
      h a (hZ ((mem_listUnion_termFreeVariablesVec hv).mpr ha))
    rw [ren_nrel hR hv, ren_nrel hR hv, renLhs_congr hR hv h', renRhs_congr hR hv h']
  | verum => simp [ren_verum]
  | falsum => simp [ren_falsum]
  | and p q hp hq ihp ihq =>
    intro hZ
    rw [freeVariables_and hp hq] at hZ
    rw [ren_and hp hq, ren_and hp hq, ihp fun a ha ↦ hZ (by simp [ha]),
      ihq fun a ha ↦ hZ (by simp [ha])]
  | or p q hp hq ihp ihq =>
    intro hZ
    rw [freeVariables_or hp hq] at hZ
    rw [ren_or hp hq, ren_or hp hq, ihp fun a ha ↦ hZ (by simp [ha]),
      ihq fun a ha ↦ hZ (by simp [ha])]
  | all p hp ih =>
    intro hZ
    rw [freeVariables_all hp] at hZ
    rw [ren_all hp, ren_all hp, ih hZ]
  | exs p hp ih =>
    intro hZ
    rw [freeVariables_exs hp] at hZ
    rw [ren_exs hp, ren_exs hp, ih hZ]

lemma mem_termFreeVariables_termSubst {b : M} (ht : IsSemiterm Lr n t)
    (hb : b ∈ termFreeVariables Lr (termSubst Lr w t)) :
    b ∈ termFreeVariables Lr t ∨ ∃ i < n, b ∈ termFreeVariables Lr w.[i] := by
  rcases isUTerm_Lr_iff.mp ht.isUTerm with ⟨z, rfl⟩ | ⟨x, rfl⟩
  · exact .inr ⟨z, by simpa using ht, by simpa using hb⟩
  · exact .inl (by simpa using hb)

lemma mem_termFreeVariables_qVec {b : M} (hw : IsSemitermVec Lr n m w)
    (hb : ∃ i < n + 1, b ∈ termFreeVariables Lr (qVec Lr w).[i]) :
    ∃ i < n, b ∈ termFreeVariables Lr w.[i] := by
  obtain ⟨i, hi, hb⟩ := hb
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · simp at hb
  · have hi : i < n := by simpa using hi
    refine ⟨i, hi, ?_⟩
    rw [nth_qVec_succ hw.isUTerm hi] at hb
    rcases isUTerm_Lr_iff.mp (hw.nth hi).isUTerm with ⟨z, hz⟩ | ⟨x, hx⟩
    · simp [hz] at hb
    · simpa [hx] using hb

/-- A constant which occurs in a formula after a substitution occurs in the formula itself or in one
of the terms that are substituted. -/
theorem mem_freeVariables_subst {b : M} (hp : IsSemiformula Lr n p) (hw : IsSemitermVec Lr n m w)
    (hb : b ∈ freeVariables Lr (subst Lr w p)) :
    b ∈ freeVariables Lr p ∨ ∃ i < n, b ∈ termFreeVariables Lr w.[i] := by
  have hatom {n m w k v : M} (hv : IsSemitermVec Lr k n v) (hw : IsSemitermVec Lr n m w)
      (hb : b ∈ listUnion (termFreeVariablesVec Lr k (termSubstVec Lr k w v))) :
      b ∈ listUnion (termFreeVariablesVec Lr k v) ∨ ∃ i < n, b ∈ termFreeVariables Lr w.[i] := by
    obtain ⟨i, hi, hb⟩ :=
      (mem_listUnion_termFreeVariablesVec (hw.termSubstVec hv).isUTerm).mp hb
    rw [nth_termSubstVec hv.isUTerm hi] at hb
    exact (mem_termFreeVariables_termSubst (hv.nth hi) hb).imp_left fun h ↦
      (mem_listUnion_termFreeVariablesVec hv.isUTerm).mpr ⟨i, hi, h⟩
  revert m w
  induction hp using IsSemiformula.pi1_structural_induction with
  | definable => definability
  | rel n k R v hR hv =>
    intro m w hw hb
    rw [substs_rel hR hv.isUTerm, freeVariables_rel hR (hw.termSubstVec hv).isUTerm] at hb
    rw [freeVariables_rel hR hv.isUTerm]
    exact hatom hv hw hb
  | nrel n k R v hR hv =>
    intro m w hw hb
    rw [substs_nrel hR hv.isUTerm, freeVariables_nrel hR (hw.termSubstVec hv).isUTerm] at hb
    rw [freeVariables_nrel hR hv.isUTerm]
    exact hatom hv hw hb
  | verum n => intro m w hw hb; simp at hb
  | falsum n => intro m w hw hb; simp at hb
  | and n p q hp hq ihp ihq =>
    intro m w hw hb
    rw [substs_and hp.isUFormula hq.isUFormula,
      freeVariables_and (hp.subst hw).isUFormula (hq.subst hw).isUFormula, mem_cup_iff] at hb
    rw [freeVariables_and hp.isUFormula hq.isUFormula, mem_cup_iff]
    rcases hb with hb | hb
    · exact (ihp hw hb).imp_left .inl
    · exact (ihq hw hb).imp_left .inr
  | or n p q hp hq ihp ihq =>
    intro m w hw hb
    rw [substs_or hp.isUFormula hq.isUFormula,
      freeVariables_or (hp.subst hw).isUFormula (hq.subst hw).isUFormula, mem_cup_iff] at hb
    rw [freeVariables_or hp.isUFormula hq.isUFormula, mem_cup_iff]
    rcases hb with hb | hb
    · exact (ihp hw hb).imp_left .inl
    · exact (ihq hw hb).imp_left .inr
  | all n p hp ih =>
    intro m w hw hb
    rw [substs_all hp.isUFormula, freeVariables_all (hp.subst hw.qVec).isUFormula] at hb
    rw [freeVariables_all hp.isUFormula]
    exact (ih hw.qVec hb).imp_right (mem_termFreeVariables_qVec hw)
  | exs n p hp ih =>
    intro m w hw hb
    rw [substs_ex hp.isUFormula, freeVariables_exs (hp.subst hw.qVec).isUFormula] at hb
    rw [freeVariables_exs hp.isUFormula]
    exact (ih hw.qVec hb).imp_right (mem_termFreeVariables_qVec hw)

/-- A constant which occurs in `p(b)` occurs in `p` or is `b`. -/
theorem mem_freeVariables_substs1 {b : M} (hp : IsSemiformula Lr 1 p)
    (ha : a ∈ freeVariables Lr (substs1 Lr (^&b) p)) : a = b ∨ a ∈ freeVariables Lr p := by
  have hw : IsSemitermVec Lr 1 0 (?[^&b] : M) := by simp
  rcases mem_freeVariables_subst hp hw ha with h | ⟨i, hi, h⟩
  · exact .inr h
  · obtain rfl : i = 0 := lt_one_iff_eq_zero.mp hi
    exact .inl (by simpa using h)

end P0026
