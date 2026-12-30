module

public import Formalized.P0095.DefTools

/-!
# P0095: the notions of the proof in characteristic zero

The proof that minimal fields `K` of characteristic zero are algebraically closed has three steps.

* The cutting theorem (`P0095.CutStatement`) is a statement about cofinal families of finite subsets
  of `K`. Definability plays no role in it.
* It implies that the quantifier "for all but finitely many" commutes with itself in `K`
  (`P0095.Symm`).
* This implies that `K` is algebraically closed. The proof uses a notion of dimension for definable
  sets of tuples (`P0095.HasDimGE`), and in particular the sets of full dimension (`P0095.Gen`).

In the last step, tuples are represented by lists, and a set of `m`-tuples is a condition on lists,
of which only the lists of length `m` matter (`P0095.DefL`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Filter

universe u

namespace P0095

/-- The statement of the cutting theorem for the field `K`. Let `𝒟` be a family of finite subsets of
`K` such that every finite subset of `K` is contained in a member of `𝒟`. Then for all finite sets
`A ⊆ B` there are a set `D` in `𝒟` and a fractional linear transformation `g` without pole in `B`
such that `A` is the set of all `x` in `B` with `g x ∈ D`.

The paper has an equivalent statement without families: for every finite set `B` there is a finite
set `Ω` such that, for all `A ⊆ B` and for every finite set `D` that contains `Ω`, there is such a
transformation `g`. -/
def CutStatement (K : Type u) [Field K] : Prop :=
  ∀ 𝒟 : Set (Finset K), (∀ F : Finset K, ∃ D ∈ 𝒟, F ⊆ D) → ∀ A B : Finset K, A ⊆ B →
    ∃ D ∈ 𝒟, ∃ a b c d : K, a * d - b * c ≠ 0 ∧ (∀ x ∈ B, c * x + d ≠ 0) ∧
      ∀ x ∈ B, (x ∈ A ↔ (a * x + b) / (c * x + d) ∈ D)

/-- The quantifier "for all but finitely many" commutes with itself in `K`, for all binary relations
that are definable with parameters. -/
def Symm (K : Type u) [Field K] [CompatibleRing K] : Prop :=
  ∀ R : K → K → Prop, Def {v : Fin 2 → K | R (v 0) (v 1)} →
    (∀ᶠ x in cofinite, ∀ᶠ y in cofinite, R x y) → ∀ᶠ y in cofinite, ∀ᶠ x in cofinite, R x y

/-- The set of all lists of length `m` that satisfy `P` is definable, as a set of `m`-tuples. -/
def DefL {K : Type u} [Field K] [CompatibleRing K] (m : ℕ) (P : List K → Prop) : Prop :=
  Def {v : Fin m → K | P (List.ofFn v)}

/-- The set `Y` of all lists of length `m` that satisfy `P` has dimension at least `d`.

The dimension of a definable set `Y` of `m`-tuples is the largest number of quantifiers "for all but
finitely many" in a true sentence `θ₁ x₁, …, θₘ xₘ, (x₁, …, xₘ) ∈ Y`, where each `θᵢ` is this
quantifier or the quantifier `∃`. In the definition here, the two possibilities for the first
quantifier are considered, and the others are treated by recursion. If the first quantifier is "for
all but finitely many", then `d - 1` further ones of this kind are needed; for `d = 0`, this is the
natural number `0 - 1 = 0`. The further quantifiers may depend on `x₁`. For definable sets in a
minimal field this makes no difference, because there are only finitely many possibilities, and so
one of them is right for all but finitely many `x₁`. -/
def HasDimGE {K : Type u} : ℕ → ℕ → (List K → Prop) → Prop
  | 0, d, P => d = 0 ∧ P []
  | m + 1, d, P => (∀ᶠ x in cofinite, HasDimGE m (d - 1) fun l => P (x :: l)) ∨
      ∃ x, HasDimGE m d fun l => P (x :: l)

/-- The condition `P` holds for generic lists of length `m`: for all but finitely many `x₁`, for all
but finitely many `x₂`, and so on, the list `[x₁, …, xₘ]` satisfies `P`. In the paper, the set of
all tuples that satisfy `P` is then called *large*. -/
def Gen {K : Type u} : ℕ → (List K → Prop) → Prop
  | 0, P => P []
  | m + 1, P => ∀ᶠ x in cofinite, Gen m fun l => P (x :: l)

/-! ### Generic lists -/

section Gen

variable {K : Type u} {m : ℕ} {P Q : List K → Prop}

theorem Gen.mono (hP : Gen m P) (h : ∀ l, l.length = m → P l → Q l) : Gen m Q := by
  induction m generalizing P Q with
  | zero => exact h [] rfl hP
  | succ m ih =>
    exact Eventually.mono hP fun x hx => ih hx fun l hl => h (x :: l) (by simp [hl])

theorem Gen.of_forall (h : ∀ l, l.length = m → P l) : Gen m P := by
  induction m generalizing P with
  | zero => exact h [] rfl
  | succ m ih => exact Eventually.of_forall fun x => ih fun l hl => h (x :: l) (by simp [hl])

theorem Gen.and (hP : Gen m P) (hQ : Gen m Q) : Gen m fun l => P l ∧ Q l := by
  induction m generalizing P Q with
  | zero => exact ⟨hP, hQ⟩
  | succ m ih => exact (Eventually.and hP hQ).mono fun x hx => ih hx.1 hx.2

theorem Gen.exists [Infinite K] (hP : Gen m P) : ∃ l, l.length = m ∧ P l := by
  induction m generalizing P with
  | zero => exact ⟨[], rfl, hP⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ := Eventually.exists hP
    obtain ⟨l, hl, hxl⟩ := ih hx
    exact ⟨x :: l, by simp [hl], hxl⟩

/-- Two conditions that hold for generic lists are satisfied by a common list. -/
theorem Gen.exists_and [Infinite K] (hP : Gen m P) (hQ : Gen m Q) :
    ∃ l, l.length = m ∧ P l ∧ Q l :=
  (hP.and hQ).exists

/-- If for all `x₁, …, xₘ` the condition holds for all but finitely many values of the last entry,
then it holds for generic lists of length `m + 1`. -/
theorem Gen.of_forall_append (h : ∀ c, c.length = m → ∀ᶠ x in cofinite, P (c ++ [x])) :
    Gen (m + 1) P := by
  induction m generalizing P with
  | zero => exact h [] rfl
  | succ m ih => exact Eventually.of_forall fun x => ih fun c hc => h (x :: c) (by simp [hc])

end Gen

end P0095
