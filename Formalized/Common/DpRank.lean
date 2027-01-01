module

public import Formalized.Common.VCMinimalBasic
public import Mathlib.Data.Fintype.BigOperators

/-!
# VC-density and dp-rank of a partial type

A *partial type* `p(x)` in a theory `T`, where `x` is a tuple of variables, is given by a set
`p : Set (L.Formula α)` of formulas without parameters whose free variables are in `x`. The empty
set stands for the partial type `x = x`. A partial type with parameters is a partial type without
parameters in the language with new constants for the parameters.

* `FirstOrder.Language.Formula.typesOver`: the set `S_φ(B) ∩ [p]` of all types over a finite set `B`
  of tuples in the formula `φ(x; y)` that are consistent with `p(x)`.
* `FirstOrder.Language.Theory.HasVCDensityLEOn`: the formula `φ(x; y)` has VC-density at most `n`
  with respect to `p(x)`: there is a constant `K` such that `|S_φ(B) ∩ [p]| ≤ K * |B| ^ n` for all
  finite nonempty sets `B`. See V. Guingona and C. D. Hill, *On Vapnik–Chervonenkis density over
  indiscernible sequences*, Math. Log. Q. 60 (2014), 59–65, Definition 1.1. This is stronger than
  the condition that the infimum of the possible exponents is at most `n`, which other authors use.
  For the partial type `x = x` this is `FirstOrder.Language.Theory.HasVCDensityLE`
  (`FirstOrder.Language.Theory.hasVCDensityLEOn_empty`).
* `FirstOrder.Language.Theory.DpRankLE`: the partial type `p(x)` has dp-rank at most `n`: there is
  no pattern of `n + 1` formulas and `n + 1` infinite rows of parameters in which one can prescribe,
  by a realization of `p`, the only true instance in every row. Such patterns are called
  *ICT-patterns* of depth `n + 1`. A theory is dp-minimal if and only if the partial type `x = x` in
  a single variable `x` has dp-rank at most one
  (`FirstOrder.Language.Theory.isDpMinimal_iff_dpRankLE`).
* `FirstOrder.Language.Theory.dpRankLE_of_hasVCDensityLEOn`: if every formula has VC-density at most
  `n` with respect to `p(x)`, then `p(x)` has dp-rank at most `n`. The converse is false, see
  `Formalized.P0050`.

These notions are usually defined in a monster model of a complete theory. Here the conditions are
required in every model of the theory in the universe of the language. For a complete theory this is
the same. A type over a finite set in one formula is consistent with `p` if and only if it is
consistent with every finite part of `p`, and this can be seen in every model that contains the
finite set. A pattern as above consists of countably many tuples, so by the Löwenheim–Skolem theorem
it exists in one of these models if it exists in a monster model. The file `Formalized.P0050.Source`
proves that both conditions agree with the definitions of Guingona and Hill in a monster model.
-/

@[expose] public section

universe u v w

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-! ### Types over a finite set that are consistent with a partial type -/

namespace Formula

variable {α β : Type*} {M : Type w} [L.Structure M]

/-- The set `S_φ(B) ∩ [p]` of all types over the finite set `B` in the formula `φ(x; y)` that are
consistent with the partial type `p(x)`. As in `FirstOrder.Language.Formula.typeOver`, a type is
given by the set `S` of all tuples `b` in `B` for which the formula `φ(x; b)`, and not its negation,
belongs to the type. It is consistent with `p` if for every finite part `p₀` of `p` some tuple of
the structure satisfies `p₀` and has the type `S` over `B`. -/
def typesOver (φ : L.Formula (α ⊕ β)) (p : Set (L.Formula α)) (B : Finset (β → M)) :
    Set (Set (β → M)) :=
  {S | ∀ p₀ : Finset (L.Formula α), ↑p₀ ⊆ p →
    ∃ a : α → M, (∀ χ ∈ p₀, χ.Realize a) ∧ φ.typeOver B a = S}

variable (φ : L.Formula (α ⊕ β)) (p : Set (L.Formula α)) (B : Finset (β → M))

/-- Every type over a finite set in one formula is realized in the structure. -/
theorem typesOver_subset : φ.typesOver p B ⊆ Set.range (φ.typeOver (M := M) B) := fun _ hS =>
  let ⟨a, _, ha⟩ := hS ∅ (by simp)
  ⟨a, ha⟩

/-- Over a finite set there are only finitely many types in one formula. So the number of types in
`FirstOrder.Language.Theory.HasVCDensityLEOn` is a natural number. -/
theorem finite_typesOver : (φ.typesOver p B).Finite :=
  (φ.finite_range_typeOver B.finite_toSet).subset (φ.typesOver_subset p B)

/-- All types over `B` are consistent with the partial type `x = x`. -/
theorem typesOver_empty : φ.typesOver ∅ B = Set.range (φ.typeOver (M := M) B) := by
  refine (φ.typesOver_subset ∅ B).antisymm ?_
  rintro _ ⟨a, rfl⟩ p₀ hp₀
  exact ⟨a, fun χ hχ => (hp₀ hχ).elim, rfl⟩

variable {p}

/-- The type of a realization of `p` is consistent with `p`. -/
theorem typeOver_mem_typesOver {a : α → M} (ha : ∀ χ ∈ p, χ.Realize a) :
    φ.typeOver B a ∈ φ.typesOver p B :=
  fun _ hp₀ => ⟨a, fun χ hχ => ha χ (hp₀ hχ), rfl⟩

end Formula

/-! ### VC-density and dp-rank -/

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)` has **VC-density at most `n` with respect to the partial type `p(x)`** in
the theory `T`: there is a constant `K` such that for every finite nonempty set `B` of tuples in a
model of `T` there are at most `K * |B| ^ n` types over `B` in the formula `φ` that are consistent
with `p`. The empty set is left out because there is one type over it if `p` is consistent, but
`|∅| ^ n = 0` for `n ≥ 1`.

Here the constant `K` belongs to the exponent `n` itself. This is stronger than the condition that
the infimum of the possible exponents is at most `n`, which other authors use. -/
def HasVCDensityLEOn {α β : Type} (p : Set (L.Formula α)) (φ : L.Formula (α ⊕ β)) (n : ℕ) : Prop :=
  ∃ K : ℕ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (B : Finset (β → M)),
    B.Nonempty → (φ.typesOver p B).ncard ≤ K * B.card ^ n

/-- The partial type `p(x)` has **dp-rank at most `n`** in the theory `T`: there are no formulas
`φ₀(x; y₀), …, φₙ(x; yₙ)` and tuples `bᵢⱼ` in a model of `T`, for `i ≤ n` and `j < ω`, with the
following property: for every function `η` from `{0, …, n}` to `ω` there is a realization `a` of `p`
such that, for all `i` and `j`, the formula `φᵢ(a; bᵢⱼ)` holds if and only if `j = η i`. Such
formulas and tuples are called an *ICT-pattern* of depth `n + 1`. -/
def DpRankLE {α : Type} (p : Set (L.Formula α)) (n : ℕ) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m : Fin (n + 1) → ℕ)
    (φ : ∀ i, L.Formula (α ⊕ Fin (m i))) (b : ∀ i, ℕ → Fin (m i) → M),
    ¬ ∀ η : Fin (n + 1) → ℕ, ∃ a : α → M, (∀ χ ∈ p, χ.Realize a) ∧
      ∀ i j, (φ i).Realize (Sum.elim a (b i j)) ↔ j = η i

variable {T}

/-- The VC-density with respect to the partial type `x = x` is the usual VC-density. -/
theorem hasVCDensityLEOn_empty {α β : Type} {φ : L.Formula (α ⊕ β)} {n : ℕ} :
    T.HasVCDensityLEOn ∅ φ n ↔ T.HasVCDensityLE φ n := by
  simp only [HasVCDensityLEOn, HasVCDensityLE, Formula.typesOver_empty]

/-- A theory is dp-minimal if and only if the partial type `x = x`, where `x` is a single variable,
has dp-rank at most one. -/
theorem isDpMinimal_iff_dpRankLE : T.IsDpMinimal ↔ T.DpRankLE (α := Fin 1) ∅ 1 := by
  have key : ∀ (M : Type (max u v)) (a : Fin 1 → M), a = ![a 0] := fun M a =>
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  constructor
  · intro h M _ _ _ m φ b H
    refine h M (m 0) (m 1) (φ 0) (φ 1) (b 0) (b 1) fun i j => ?_
    obtain ⟨a, -, ha⟩ := H ![i, j]
    refine ⟨a 0, fun k => ?_, fun l => ?_⟩
    · rw [Formula.mem_unarySet, ← key]
      exact ha 0 k
    · rw [Formula.mem_unarySet, ← key]
      exact ha 1 l
  · intro h M _ _ _ m n φ ψ b c H
    refine h M ![m, n] (Fin.cons φ (Fin.cons ψ finZeroElim))
      (Fin.cons b (Fin.cons c finZeroElim)) fun η => ?_
    obtain ⟨a, hb, hc⟩ := H (η 0) (η 1)
    refine ⟨![a], fun _ h => h.elim, fun i j => ?_⟩
    match i with
    | 0 => exact hb j
    | 1 => exact hc j

/-- **The implication that is always true.** If every formula `φ(x; y)` has VC-density at most `n`
with respect to the partial type `p(x)`, then `p` has dp-rank at most `n`. This is Proposition 1.4
of the paper of Guingona and Hill. For dp-minimal theories it goes back to A. Dolich, J. Goodrick
and D. Lippel, *Dp-minimality: basic facts and examples*, Notre Dame J. Formal Logic 52 (2011),
Proposition 3.2.

Suppose that the formulas `φ₀(x; y₀), …, φₙ(x; yₙ)` and the tuples `b i j` form a pattern, and let
`a η` be a realization of `p` that satisfies `φᵢ(x; b i j)` exactly for `j = η i`. Let
`θ(x; y₀, …, yₙ)` be the disjunction of the formulas `φᵢ(x; yᵢ)`. For `N ≥ 1` we consider the
`(n + 1) * N` tuples that arise from `(b 0 N, …, b n N)` if one component `b i N` is replaced by
`b i j` with `j < N`. The `N ^ (n + 1)` tuples `a η` for which all values of `η` are less than `N`
have pairwise different types over them in the formula `θ`. This is too much for large `N`. -/
theorem dpRankLE_of_hasVCDensityLEOn {α : Type} {p : Set (L.Formula α)} {n : ℕ}
    (h : ∀ (m : ℕ) (φ : L.Formula (α ⊕ Fin m)), T.HasVCDensityLEOn p φ n) : T.DpRankLE p n := by
  classical
  intro M _ _ _ m φ b H
  choose a hap ha using H
  -- One formula `θ` for all the formulas `φ i`.
  let e : (Σ i, Fin (m i)) ≃ Fin (Fintype.card (Σ i, Fin (m i))) := Fintype.equivFin _
  let θ : L.Formula (α ⊕ Fin (Fintype.card (Σ i, Fin (m i)))) :=
    Formula.iSup fun i => (φ i).relabel (Sum.map id fun u => e ⟨i, u⟩)
  let d : (Fin (n + 1) → ℕ) → Fin (Fintype.card (Σ i, Fin (m i))) → M := fun f t =>
    b (e.symm t).1 (f (e.symm t).1) (e.symm t).2
  have hθ : ∀ η f, θ.Realize (Sum.elim (a η) (d f)) ↔ ∃ i, f i = η i := by
    intro η f
    have hd : ∀ i, (d f ∘ fun u => e ⟨i, u⟩) = b i (f i) := fun i => funext fun u =>
      congrArg (fun s : Σ i, Fin (m i) => b s.1 (f s.1) s.2) (e.symm_apply_apply ⟨i, u⟩)
    simp only [θ, Formula.realize_iSup, Formula.realize_relabel, Sum.elim_comp_map, hd,
      Function.comp_id, ha]
  obtain ⟨K, hK⟩ := h _ θ
  let N := K * (n + 1) ^ n + 1
  let g : Fin (n + 1) × Fin N → Fin (n + 1) → ℕ := fun q => Function.update (fun _ => N) q.1 q.2
  have hg : ∀ (η : Fin (n + 1) → Fin N) i j, θ.Realize (Sum.elim (a fun i => η i) (d (g (i, j)))) ↔
      j = η i := by
    intro η i j
    rw [hθ, Fin.ext_iff]
    constructor
    · rintro ⟨i', hi'⟩
      by_cases hii : i' = i
      · subst hii
        simpa [g] using hi'
      · simp only [g, Function.update_of_ne hii] at hi'
        exact absurd hi' (η i').2.ne'
    · exact fun h => ⟨i, by simpa [g] using h⟩
  let B : Finset (Fin (Fintype.card (Σ i, Fin (m i))) → M) := Finset.univ.image (d ∘ g)
  have hB : B.card ≤ (n + 1) * N := by
    refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hmem : ∀ q, d (g q) ∈ B := fun q => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  -- The tuples `a η` have different types over `B`.
  have hinj : Function.Injective fun η : Fin (n + 1) → Fin N => θ.typeOver B (a fun i => η i) := by
    intro η η' hη
    funext i
    have h₁ : d (g (i, η i)) ∈ θ.typeOver B (a fun i => η i) := ⟨hmem _, (hg η i _).2 rfl⟩
    exact (hg η' i _).1 ((Set.ext_iff.1 hη _).1 h₁).2
  have h₁ : N ^ (n + 1) ≤ (θ.typesOver p B).ncard := by
    calc N ^ (n + 1) = Nat.card (Fin (n + 1) → Fin N) := by simp
      _ = _ := (Set.ncard_range_of_injective hinj).symm
      _ ≤ _ := Set.ncard_le_ncard
        (Set.range_subset_iff.2 fun η => θ.typeOver_mem_typesOver B (hap _))
        (θ.finite_typesOver p B)
  have h₂ : N * N ^ n ≤ K * (n + 1) ^ n * N ^ n := by
    calc N * N ^ n = N ^ (n + 1) := by ring
      _ ≤ K * B.card ^ n := h₁.trans (hK M B ⟨_, hmem (0, 0)⟩)
      _ ≤ K * ((n + 1) * N) ^ n := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hB n)
      _ = _ := by rw [mul_pow, mul_assoc]
  exact absurd (Nat.le_of_mul_le_mul_right h₂ (by positivity)) (by omega)

end Theory

end FirstOrder.Language
