module

public import Formalized.Common.PeanoMathlib.Code
public import Formalized.Common.PeanoMathlib.Model
public import Formalized.Common.OneVariableTypes

/-!
# Recursive saturation in Mathlib and in Foundation

This file shows that `PA.IsRecursivelySaturated M` says the same as the definition of recursive
saturation in Foundation, for every model `M` of Peano arithmetic
(`PA.isRecursivelySaturated_iff`). The recursive types in one variable correspond to each other:

* `PA.exists_computable_type`: for every recursive set `p` of formulas of Foundation there is a
  recursive set `q` of formulas of Mathlib such that every formula in `p` is equivalent to a formula
  in `q`, and conversely.
* `PA.exists_isRecursive_type`: the same with Mathlib and Foundation exchanged.

In the first theorem, the translations of the formulas in `p` need not form a recursive set, because
the Gödel number of the translation can be small. So we take the formulas `χ → φ'`, where `φ'` is
the translation of `φ`, and `χ` is a true sentence whose Gödel number is not smaller than that of
`φ`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open FFL.FirstOrder (Semiterm Semiformula RecursivelySaturated)
open FFL (ORingStructure)
open Encodable

namespace PA

/-! ### True sentences with large Gödel numbers -/

/-- A true sentence whose Gödel number is at least `s`: `⊥ → (⊥ → … (⊥ → ⊥))`. -/
def pad {ξ : Type*} {n : ℕ} : ℕ → lang.BoundedFormula ξ n
  | 0 => .imp .falsum .falsum
  | s + 1 => .imp .falsum (pad s)

theorem realize_pad {ξ M : Type*} [lang.Structure M] {n : ℕ} (s : ℕ) (a : ξ → M) (x : Fin n → M) :
    (pad s : lang.BoundedFormula ξ n).Realize a x := by
  cases s <;> exact False.elim

theorem le_code_pad (m n s : ℕ) : s ≤ code (pad s : lang.BoundedFormula (Fin m) n) := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    have h₁ := Nat.add_le_pair 3
      (Nat.pair (Nat.pair 0 0) (code (pad s : lang.BoundedFormula (Fin m) n)))
    have h₂ := Nat.right_le_pair (Nat.pair 0 0) (code (pad s : lang.BoundedFormula (Fin m) n))
    simp only [pad, code]
    omega

theorem primrec_code_pad (m n : ℕ) :
    Primrec fun s => code (pad s : lang.BoundedFormula (Fin m) n) := by
  refine (Primrec.nat_rec₁ (code (pad 0 : lang.BoundedFormula (Fin m) n))
    (f := fun _ c => Nat.pair 3 (Nat.pair (Nat.pair 0 0) c)) ?_).of_eq fun s => ?_
  · primrec
  · induction s with
    | zero => rfl
    | succ s ih => simp only [pad, code, ← ih]

/-! ### Recursive types -/

section

variable {m : ℕ} (M : Type*) [ORingStructure M]

/-- For every recursive set `p` of formulas of Foundation in one variable there is a recursive set
`q` of formulas of Mathlib such that every formula in `p` is equivalent to a formula in `q`, and
conversely. -/
theorem exists_computable_type {p : FFL.FirstOrder.Type ℒₒᵣ (Fin m) 1} (hp : p.IsRecursive) :
    ∃ q : Set (lang.BoundedFormula (Fin m) 1), ComputablePred (fun c : ℕ => ∃ χ ∈ q, code χ = c) ∧
      (∀ χ ∈ q, ∃ φ ∈ p, ∀ (a : Fin m → M) (x : Fin 1 → M), χ.Realize a x ↔ φ.Eval x a) ∧
      ∀ φ ∈ p, ∃ χ ∈ q, ∀ (a : Fin m → M) (x : Fin 1 → M), χ.Realize a x ↔ φ.Eval x a := by
  obtain ⟨f, hf, hfc⟩ := exists_primrec_code 1
  let T (φ : Semiformula ℒₒᵣ (Fin m) 1) : lang.BoundedFormula (Fin m) 1 :=
    .imp (pad (encode φ)) (toFormula φ true)
  have hT (φ : Semiformula ℒₒᵣ (Fin m) 1) (a : Fin m → M) (x : Fin 1 → M) :
      (T φ).Realize a x ↔ φ.Eval x a := by
    have h := realize_toFormula_true φ a x
    rw [show x ∘ Fin.rev = x from funext fun i => congrArg x (Subsingleton.elim _ _)] at h
    exact ⟨fun hx => h.mp (hx (realize_pad _ _ _)), fun hx _ => h.mpr hx⟩
  let g (s : ℕ) : ℕ :=
    Nat.pair 3 (Nat.pair (code (pad s : lang.BoundedFormula (Fin m) 1)) (f s))
  have hg : Primrec g := Primrec₂.natPair.comp (Primrec.const 3)
    (Primrec₂.natPair.comp (primrec_code_pad m 1) hf)
  have hgT (φ : Semiformula ℒₒᵣ (Fin m) 1) : g (encode φ) = code (T φ) := by
    simp only [g, T, code, hfc]
  have lt_g (s : ℕ) : s < g s := by
    have h₁ := le_code_pad m 1 s
    have h₂ := Nat.left_le_pair (code (pad s : lang.BoundedFormula (Fin m) 1)) (f s)
    have h₃ := Nat.add_le_pair 3 (Nat.pair (code (pad s : lang.BoundedFormula (Fin m) 1)) (f s))
    change s < Nat.pair 3 _
    omega
  refine ⟨T '' p, (FFL.FirstOrder.computablePred_image_of_lt hp hg.to_comp lt_g).of_eq fun c => ?_,
    ?_, fun φ hφ => ⟨T φ, ⟨φ, hφ, rfl⟩, hT φ⟩⟩
  · constructor
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      exact ⟨T φ, ⟨φ, hφ, rfl⟩, (hgT φ).symm⟩
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      exact ⟨encode φ, ⟨φ, hφ, rfl⟩, hgT φ⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    exact ⟨φ, hφ, hT φ⟩

/-- For every recursive set `q` of formulas of Mathlib in one variable there is a recursive set `p`
of formulas of Foundation such that every formula in `q` is equivalent to a formula in `p`, and
conversely. -/
theorem exists_isRecursive_type {q : Set (lang.BoundedFormula (Fin m) 1)}
    (hq : ComputablePred fun c : ℕ => ∃ χ ∈ q, code χ = c) :
    ∃ p : FFL.FirstOrder.Type ℒₒᵣ (Fin m) 1, p.IsRecursive ∧
      (∀ φ ∈ p, ∃ χ ∈ q, ∀ (a : Fin m → M) (x : Fin 1 → M), χ.Realize a x ↔ φ.Eval x a) ∧
      ∀ χ ∈ q, ∃ φ ∈ p, ∀ (a : Fin m → M) (x : Fin 1 → M), χ.Realize a x ↔ φ.Eval x a := by
  obtain ⟨f, hf, hfc⟩ := exists_primrec_code 1
  have hT (φ : Semiformula ℒₒᵣ (Fin m) 1) (a : Fin m → M) (x : Fin 1 → M) :
      (toFormula φ true).Realize a x ↔ φ.Eval x a := by
    have h := realize_toFormula_true φ a x
    rwa [show x ∘ Fin.rev = x from funext fun i => congrArg x (Subsingleton.elim _ _)] at h
  refine ⟨{φ | toFormula φ true ∈ q}, ?_, fun φ hφ => ⟨_, hφ, hT φ⟩, fun χ hχ => ?_⟩
  · classical
    obtain ⟨d, hd, hdq⟩ := ComputablePred.computable_iff.mp hq
    have h₁ : ComputablePred fun c : ℕ => c ∈ Set.range (encode : Semiformula ℒₒᵣ (Fin m) 1 → ℕ) :=
      Primcodable.mem_range_encode.computablePred
    have h₂ : ComputablePred fun c : ℕ => ∃ χ ∈ q, code χ = f c :=
      ComputablePred.computable_iff.mpr ⟨fun c => d (f c), hd.comp hf.to_comp,
        funext fun c => congrFun hdq (f c)⟩
    refine (h₁.and h₂).of_eq fun c => ?_
    constructor
    · rintro ⟨⟨φ, rfl⟩, χ, hχ, h⟩
      rw [hfc] at h
      exact ⟨φ, by rwa [Set.mem_ofPred_eq, ← code_injective h], rfl⟩
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨⟨φ, rfl⟩, _, hφ, (hfc φ).symm⟩
  · obtain ⟨φ, rfl⟩ := toFormula_surjective χ
    exact ⟨φ, hχ, hT φ⟩

end

/-! ### Recursive saturation -/

/-- **Recursive saturation.** A model of Peano arithmetic is recursively saturated in the sense of
`PA.IsRecursivelySaturated` if and only if it is so in the sense of Foundation, where formulas in
any finite number of variables are allowed. -/
theorem isRecursivelySaturated_iff (M : Type*) [Model M] :
    IsRecursivelySaturated M ↔ RecursivelySaturated ℒₒᵣ M := by
  classical
  have := models_peano M
  rw [FFL.FirstOrder.Arithmetic.recursivelySaturated_iff_one_variable]
  constructor
  · intro h m p a hp hfin
    obtain ⟨q, hq, hqp, hpq⟩ := exists_computable_type M hp
    choose! F hF hFe using hqp
    obtain ⟨x, hx⟩ := h m a q hq fun s hs => by
      obtain ⟨x, hx⟩ := hfin (s.image F) fun φ hφ => by
        obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hφ
        exact hF χ (hs hχ)
      refine ⟨x 0, fun χ hχ => (hFe χ (hs hχ) a _).mpr ?_⟩
      rw [← Matrix.fun_eq_vec_one (v := x)]
      exact hx _ (Finset.mem_image_of_mem F hχ)
    refine ⟨![x], fun φ hφ => ?_⟩
    obtain ⟨χ, hχ, e⟩ := hpq φ hφ
    exact (e a _).mp (hx χ hχ)
  · intro h m a q hq hfin
    obtain ⟨p, hp, hpq, hqp⟩ := exists_isRecursive_type M hq
    choose! F hF hFe using hpq
    obtain ⟨x, hx⟩ := h m p a hp fun s hs => by
      obtain ⟨x, hx⟩ := hfin (s.image F) fun χ hχ => by
        obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hχ
        exact hF φ (hs hφ)
      exact ⟨![x], fun φ hφ => (hFe φ (hs hφ) a _).mp (hx _ (Finset.mem_image_of_mem F hφ))⟩
    refine ⟨x 0, fun χ hχ => ?_⟩
    obtain ⟨φ, hφ, e⟩ := hqp χ hχ
    rw [← Matrix.fun_eq_vec_one (v := x)]
    exact (e a x).mpr (hx φ hφ)

end PA
