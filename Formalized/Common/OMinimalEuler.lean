module

public import Formalized.Common.OMinimalEulerIntegral
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# The Euler characteristic of definable sets

Let `S` be an o-minimal structure on a nonempty dense linear order `R` without endpoints. The *Euler
characteristic* of a definable set `A ⊆ Rⁿ` is the integral of its characteristic function
(`TauCeti.eulerChar`), see `Formalized.Common.OMinimalEulerIntegral`. If `A` is the disjoint union
of cells `C` of dimensions `d(C)`, then it is the sum of the numbers `(-1) ^ d(C)`.

* `TauCeti.OMinimalStructure.IsConstructible.eulerIntegral_comm`: Fubini's theorem. One can exchange
  two blocks of variables.
* `TauCeti.OMinimalStructure.mul_eulerChar_eq_mul_eulerChar`: double counting. Let `Γ` be a
  definable relation between `A` and `B`. If `{y | Γ x y}` has the Euler characteristic `e` for all
  `x ∈ A`, and `{x | Γ x y}` has the Euler characteristic `e'` for all `y ∈ B`, then
  `e χ(A) = e' χ(B)`. For the graph of a definable map this says that the Euler characteristic is
  invariant under definable bijections and multiplicative on fibres.

## References

L. van den Dries, *Tame Topology and o-minimal Structures*, London Mathematical Society Lecture
Note Series 248, Cambridge University Press, 1998, Chapter 4, §2.
-/

@[expose] public section

-- All statements are about dense linear orders without endpoints.
set_option linter.unusedSectionVars false

open Set

namespace TauCeti

variable {R : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R] [DenselyOrdered R]
  [NoMinOrder R] [NoMaxOrder R] [Nonempty R] {n m : ℕ}

namespace OMinimalStructure

variable {S : OMinimalStructure R}

/-- One can substitute variables and constants for the variables of a constructible function. -/
theorem IsConstructible.comp_of_forall {φ : (Fin n → R) → ℤ} (h : S.IsConstructible φ)
    {F : (Fin m → R) → Fin n → R}
    (hF : ∀ i, (∃ j, ∀ x, F x i = x j) ∨ ∃ c, ∀ x, F x i = c) :
    S.IsConstructible fun x => φ (F x) := by
  have hF' : S.DefinableMapOn F univ := by
    refine (definableMapOn_iff_forall_definableFunOn (S.definable_univ m)).2 fun i => ?_
    obtain ⟨j, hj⟩ | ⟨c, hc⟩ := hF i
    · simpa only [hj] using definableFunOn_apply (S.definable_univ m) j
    · simpa only [hc] using definableFunOn_const (S.definable_univ m) c
  let N : Submodule ℤ ((Fin n → R) → ℤ) :=
    { carrier := {φ | S.IsConstructible fun x => φ (F x)}
      add_mem' := fun h h' => h.add h'
      zero_mem' := .zero
      smul_mem' := fun c _ h => h.smul c }
  refine (Submodule.span_le (p := N)).2 ?_ h
  rintro _ ⟨A, hA, rfl⟩
  have h₁ := hF'.definable_inter_preimage hA
  rw [univ_inter] at h₁
  exact h₁.isConstructible

/-- Exchanging the integral over one variable with the integral over the others. -/
theorem IsConstructible.lineIntegral_eulerIntegral {φ : (Fin (n + 1) → R) → ℤ}
    (h : S.IsConstructible φ) :
    (lineIntegral fun t => eulerIntegral n fun x => φ (Fin.cons t x)) =
      eulerIntegral n fun x => lineIntegral fun t => φ (Fin.cons t x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    -- Integrate over the second variable first.
    have h₁ : S.IsConstructible fun z : Fin (n + 1) → R =>
        lineIntegral fun s => φ (Fin.cons (z 0) (Fin.cons s (Fin.tail z))) := by
      refine (h.comp_of_forall (F := fun w : Fin (n + 2) → R =>
        Fin.cons (w 1) (Fin.cons (w 0) (Fin.tail (Fin.tail w)))) ?_).isTameLine_and_lineIntegral.2
      refine Fin.cases (.inl ⟨1, fun x => rfl⟩) (Fin.cases (.inl ⟨0, fun x => rfl⟩) fun i => ?_)
      exact .inl ⟨i.succ.succ, fun x => rfl⟩
    refine (ih h₁).trans (congrArg _ (funext fun y => ?_))
    -- Exchange the two variables.
    have h₂ : S.IsConstructible fun x : Fin 2 → R => φ (Fin.cons (x 0) (Fin.cons (x 1) y)) := by
      refine h.comp_of_forall
        (Fin.cases (.inl ⟨0, fun x => rfl⟩) (Fin.cases (.inl ⟨1, fun x => rfl⟩) fun i => ?_))
      exact .inr ⟨y i, fun x => rfl⟩
    exact h₂.swapEq.symm

/-- **Fubini's theorem** for constructible functions: one can exchange two blocks of variables. -/
theorem IsConstructible.eulerIntegral_comm {φ : (Fin m → R) → (Fin n → R) → ℤ}
    (h : S.IsConstructible fun z : Fin (m + n) → R => φ (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd m)) :
    (eulerIntegral m fun x => eulerIntegral n fun y => φ x y) =
      eulerIntegral n fun y => eulerIntegral m fun x => φ x y := by
  -- It is convenient to allow arbitrary substitutions of variables.
  have h' : ∀ (k : ℕ) (a : Fin m → Fin k) (b : Fin n → Fin k),
      S.IsConstructible fun z : Fin k → R => φ (z ∘ a) (z ∘ b) := fun k a b => by
    have h₁ := h.comp (Fin.append a b)
    have h₂ (z : Fin k → R) : (z ∘ Fin.append a b) ∘ Fin.castAdd n = z ∘ a := by
      ext i
      simp
    have h₃ (z : Fin k → R) : (z ∘ Fin.append a b) ∘ Fin.natAdd m = z ∘ b := by
      ext i
      simp
    simpa only [h₂, h₃] using h₁
  clear h
  induction m with
  | zero => rfl
  | succ m ih =>
    -- Integrate over the first variable of the first block.
    have h₁ : ∀ (k : ℕ) (a : Fin m → Fin k) (b : Fin n → Fin k), S.IsConstructible
        fun z : Fin k → R => lineIntegral fun t => φ (Fin.cons t (z ∘ a)) (z ∘ b) := by
      intro k a b
      have h₂ := (h' (k + 1) (Fin.cons 0 (Fin.succ ∘ a))
        (Fin.succ ∘ b)).isTameLine_and_lineIntegral.2
      have h₃ (t : R) (z : Fin k → R) : (Fin.cons t z : Fin (k + 1) → R) ∘
          (Fin.cons 0 (Fin.succ ∘ a) : Fin (m + 1) → Fin (k + 1)) = Fin.cons t (z ∘ a) := by
        rw [Fin.comp_cons]
        rfl
      have h₄ (t : R) (z : Fin k → R) :
          (Fin.cons t z : Fin (k + 1) → R) ∘ Fin.succ ∘ b = z ∘ b := rfl
      simpa only [h₃, h₄] using h₂
    refine Eq.trans (congrArg (eulerIntegral m) (funext fun x => ?_)) (ih h₁)
    -- Exchange this variable with the second block, for a fixed value `x` of the other variables.
    have h₂ : S.IsConstructible fun z : Fin (n + 1) → R =>
        φ (Fin.cons (z 0) x) (Fin.tail z) := by
      have h₃ := (h' (m + 1 + n) (Fin.castAdd n) (Fin.natAdd (m + 1))).comp_of_forall
        (F := fun z : Fin (n + 1) → R =>
          Fin.append (Fin.cons (z 0) x : Fin (m + 1) → R) (Fin.tail z)) (by
            refine Fin.addCases (fun i => ?_) fun i => ?_
            · refine Fin.cases ?_ (fun i => ?_) i
              · exact .inl ⟨0, fun z => by simp⟩
              · exact .inr ⟨x i, fun z => by simp⟩
            · exact .inl ⟨i.succ, fun z => by simp [Fin.tail]⟩)
      have h₄ (z : Fin (n + 1) → R) : Fin.append (Fin.cons (z 0) x : Fin (m + 1) → R)
          (Fin.tail z) ∘ Fin.castAdd n = Fin.cons (z 0) x := by
        ext i
        simp
      have h₅ (z : Fin (n + 1) → R) : Fin.append (Fin.cons (z 0) x : Fin (m + 1) → R)
          (Fin.tail z) ∘ Fin.natAdd (m + 1) = Fin.tail z := by
        ext i
        simp
      simpa only [h₄, h₅] using h₃
    exact h₂.lineIntegral_eulerIntegral

end OMinimalStructure

/-! ### The Euler characteristic -/

/-- The **Euler characteristic** of a subset of `Rⁿ`. It is only meaningful for definable sets: for
a disjoint union of cells `C` of dimensions `d(C)`, it is the sum of the numbers `(-1) ^ d(C)`. -/
noncomputable def eulerChar (A : Set (Fin n → R)) : ℤ := eulerIntegral n (A.indicator 1)

theorem eulerIntegral_zero : ∀ n, eulerIntegral n (0 : (Fin n → R) → ℤ) = 0
  | 0 => rfl
  | n + 1 => by
    rw [eulerIntegral, ← eulerIntegral_zero n]
    exact congrArg _ (funext fun x => lineIntegral_zero)

theorem eulerChar_empty : eulerChar (∅ : Set (Fin n → R)) = 0 := by
  rw [eulerChar, indicator_empty']
  exact eulerIntegral_zero n

/-- The Euler characteristic of a point is `1`. -/
theorem eulerChar_singleton (a : Fin n → R) : eulerChar ({a} : Set (Fin n → R)) = 1 := by
  induction n with
  | zero =>
    rw [eulerChar, eulerIntegral, indicator_of_mem (Subsingleton.elim _ _), Pi.one_apply]
  | succ n ih =>
    rw [← ih (Fin.tail a), eulerChar, eulerIntegral, eulerChar]
    refine congrArg _ (funext fun x => ?_)
    by_cases hx : x = Fin.tail a
    · have h : (fun t => ({a} : Set (Fin (n + 1) → R)).indicator (1 : (Fin (n + 1) → R) → ℤ)
          (Fin.cons t x)) = ({a 0} : Set R).indicator 1 := by
        ext t
        by_cases ht : t = a 0
        · rw [indicator_of_mem (show t ∈ ({a 0} : Set R) from ht), indicator_of_mem (by
            rw [hx, ht, Fin.cons_self_tail, mem_singleton_iff])]
          rfl
        · rw [indicator_of_notMem (show t ∉ ({a 0} : Set R) from ht), indicator_of_notMem fun h =>
            ht (congrFun h 0)]
      rw [h, lineIntegral_indicator_singleton, hx, indicator_of_mem (mem_singleton _), Pi.one_apply]
    · rw [indicator_of_notMem (show x ∉ ({Fin.tail a} : Set (Fin n → R)) from hx),
        ← lineIntegral_zero (R := R)]
      refine congrArg _ (funext fun t => indicator_of_notMem (fun h => hx ?_) _)
      rw [← show Fin.cons t x = a from h, Fin.tail_cons]

namespace OMinimalStructure

variable {S : OMinimalStructure R}

/-- The Euler characteristic of a cell of dimension `d` is `(-1) ^ d`. -/
theorem IsCell.eulerChar_eq {d : ℕ} {C : Set (Fin n → R)} (hC : S.IsCell n d C) :
    eulerChar C = (-1) ^ d := hC.eulerIntegral_indicator

/-- The Euler characteristic is additive. -/
theorem eulerChar_union {A B : Set (Fin n → R)} (hA : S.Definable n A) (hB : S.Definable n B)
    (hAB : Disjoint A B) : eulerChar (A ∪ B) = eulerChar A + eulerChar B := by
  rw [eulerChar, indicator_union_of_disjoint hAB]
  exact hA.isConstructible.eulerIntegral_add hB.isConstructible

/-- **Double counting.** Let `Γ` be a definable relation between `A ⊆ Rᵐ` and `B ⊆ Rⁿ`. If the sets
`{y | Γ x y}` for `x ∈ A` have the Euler characteristic `e`, and the sets `{x | Γ x y}` for `y ∈ B`
have the Euler characteristic `e'`, then `e χ(A) = e' χ(B)`. -/
theorem mul_eulerChar_eq_mul_eulerChar {Γ : (Fin m → R) → (Fin n → R) → Prop}
    (hΓ : S.Definable (m + n) {z | Γ (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd m)})
    {A : Set (Fin m → R)} (hA : S.Definable m A) {B : Set (Fin n → R)} (hB : S.Definable n B)
    (h : ∀ x y, Γ x y → x ∈ A ∧ y ∈ B) {e e' : ℤ} (he : ∀ x ∈ A, eulerChar {y | Γ x y} = e)
    (he' : ∀ y ∈ B, eulerChar {x | Γ x y} = e') : e * eulerChar A = e' * eulerChar B := by
  classical
  have h₁ := (hΓ.isConstructible.eulerIntegral_comm (m := m) (n := n)
    (φ := fun x y => ({p : (Fin m → R) × (Fin n → R) | Γ p.1 p.2}.indicator 1 (x, y) : ℤ)))
  have h₂ : (fun x : Fin m → R => eulerIntegral n fun y =>
      ({p : (Fin m → R) × (Fin n → R) | Γ p.1 p.2}.indicator 1 (x, y) : ℤ)) =
        e • A.indicator 1 := by
    ext x
    by_cases hx : x ∈ A
    · rw [Pi.smul_apply, indicator_of_mem hx, Pi.one_apply, smul_eq_mul, mul_one, ← he x hx]
      rfl
    · rw [Pi.smul_apply, indicator_of_notMem hx, smul_zero, ← eulerChar_empty (R := R) (n := n)]
      refine congrArg (eulerIntegral n) (funext fun y => ?_)
      rw [indicator_of_notMem (show (x, y) ∉ {p : (Fin m → R) × (Fin n → R) | Γ p.1 p.2} from
        fun hxy => hx (h x y hxy).1), indicator_empty]
  have h₃ : (fun y : Fin n → R => eulerIntegral m fun x =>
      ({p : (Fin m → R) × (Fin n → R) | Γ p.1 p.2}.indicator 1 (x, y) : ℤ)) =
        e' • B.indicator 1 := by
    ext y
    by_cases hy : y ∈ B
    · rw [Pi.smul_apply, indicator_of_mem hy, Pi.one_apply, smul_eq_mul, mul_one, ← he' y hy]
      rfl
    · rw [Pi.smul_apply, indicator_of_notMem hy, smul_zero, ← eulerChar_empty (R := R) (n := m)]
      refine congrArg (eulerIntegral m) (funext fun x => ?_)
      rw [indicator_of_notMem (show (x, y) ∉ {p : (Fin m → R) × (Fin n → R) | Γ p.1 p.2} from
        fun hxy => hy (h x y hxy).2), indicator_empty]
  rw [h₂, h₃, hA.isConstructible.eulerIntegral_smul, hB.isConstructible.eulerIntegral_smul] at h₁
  exact h₁

end OMinimalStructure

end TauCeti
