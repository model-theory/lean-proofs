module

public import Mathlib.ModelTheory.Definability
public import Mathlib.Data.Nat.Prime.Basic

/-!
# The language of addition and primality

Basic definability lemmas for zero, one, numerals and order. No parameters
or extra function and relation symbols are needed.
-/

@[expose] public section

namespace P0151
open FirstOrder FirstOrder.Language

/-- The single function symbol is binary addition. -/
inductive Fn : ℕ → Type
  | add : Fn 2

/-- The single relation symbol is unary primality. -/
inductive Pred : ℕ → Type
  | prime : Pred 1

/-- First-order language with addition and primality as its two symbols. -/
def primeLanguage : FirstOrder.Language.{0, 0} := ⟨Fn, Pred⟩

instance : primeLanguage.Structure ℕ where
  funMap {n} f t := match n, f, t with
    | _, .add, x => x 0 + x 1
  RelMap {n} r t := match n, r, t with
    | _, .prime, x => (x 0).Prime

namespace PrimeDef

variable {α : Type} {u v : (α → ℕ) → ℕ}

abbrev DefFun (f : (α → ℕ) → ℕ) := (∅ : Set ℕ).DefinableFun primeLanguage f
abbrev DefSet (s : Set (α → ℕ)) := (∅ : Set ℕ).Definable primeLanguage s

theorem coordinate (i : α) : DefFun (fun x => x i) := Set.DefinableFun.proj _

theorem sum_def (a : DefFun u) (b : DefFun v) :
    DefFun (fun x => u x + v x) := by
  have h : (∅ : Set ℕ).DefinableMap primeLanguage (fun x => ![u x, v x]) := by
    exact Fin.forall_fin_two.mpr ⟨a, b⟩
  exact Set.DefinableFun.comp h (Set.DefinableFun.fun_symbol (L := primeLanguage) .add)

theorem prime_def (a : DefFun u) :
    DefSet {x | Nat.Prime (u x)} := by
  have h : DefSet {x : Fin 1 → ℕ | Nat.Prime (x 0)} := by
    refine Set.empty_definable_iff.mpr
      ⟨Relations.formula₁ (L := primeLanguage) .prime (Term.var 0), Set.ext fun x => ?_⟩
    exact (Formula.realize_rel₁ (L := primeLanguage) (M := ℕ) (R := .prime)
      (t := Term.var (0 : Fin 1)) (v := x)).symm
  exact Set.Definable.preimage_map (F := fun x (_ : Fin 1) => u x) (fun _ => a) h

/-- Zero is the unique additively idempotent natural number. -/
theorem zero_def : DefFun (fun _ : α → ℕ => 0) := by
  have x := coordinate (none : Option α)
  have h := Set.DefinableFun.ofPred_eq (sum_def x x) x
  change DefSet {w : Option α → ℕ | 0 = w none}
  convert h using 1
  ext w
  simp only [Set.mem_ofPred]
  omega

/-- One is the unique number whose double is prime. -/
theorem one_def : DefFun (fun _ : α → ℕ => 1) := by
  have x := coordinate (none : Option α)
  change DefSet {w : Option α → ℕ | 1 = w none}
  convert prime_def (sum_def x x) using 1
  ext w
  simp only [Set.mem_ofPred]
  constructor
  · intro e
    rw [← e]
    exact Nat.prime_two
  · intro hp
    have t := (hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp ⟨w none, by omega⟩
    omega

theorem numeral_def (k : ℕ) : DefFun (fun _ : α → ℕ => k) := by
  induction k with
  | zero => exact zero_def
  | succ _ ih => exact sum_def ih one_def

/-- The order test s ≤ t says that s plus some natural number equals t. -/
theorem le_def [Finite α] (a : DefFun u) (b : DefFun v) :
    DefSet {x | u x ≤ v x} := by
  have h : (∅ : Set ℕ).DefinableMap primeLanguage
      (fun x : α ⊕ Unit → ℕ => x ∘ Sum.inl) := fun i => coordinate (Sum.inl i)
  have e := Set.DefinableFun.ofPred_eq (sum_def (Set.DefinableFun.comp h a)
    (coordinate (Sum.inr ()))) (Set.DefinableFun.comp h b)
  convert Set.Definable.exists_of_finite e using 1
  ext x
  change u x ≤ v x ↔ ∃ y : Unit → ℕ, u x + y () = v x
  constructor
  · intro l
    exact ⟨fun _ => v x - u x, Nat.add_sub_of_le l⟩
  · rintro ⟨y, hy⟩
    exact hy ▸ Nat.le_add_right _ _

end PrimeDef
end P0151
