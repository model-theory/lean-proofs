module

public import Formalized.Common.Forking
public import Formalized.Common.NSOP1.Entries
import Formalized.Common.NSOP1.Sequences

/-!
# Uniform local character over finite sets

The definitions of A. Chernikov and C. Jiang, *Fractional Helly property and combinatorics of
forking in NTP₂ theories*, 2026 (arXiv:2605.18123v1), Definitions 9.1–9.4 and 9.10.

Let `φ(x; y)` be a formula, where `x` and `y` are finite tuples of variables. Sets of parameters for
`φ` are sets `B` of tuples `b` like `y`. (The definitions make sense for infinite tuples, too.)

* `FirstOrder.Language.SequenceFormula`: a formula `θ(y₁, …, yᵣ; z₁, …, zₛ)`, where `y₁, …, yᵣ` are
  copies of the tuple `y`, and `z₁, …, zₛ` are variables for parameters.
* `FirstOrder.Language.IsIndiscernibleFor`: a sequence of tuples is `Δ(C)`-indiscernible for a
  finite set `Δ` of such formulas and a set `C` of parameters.
* `FirstOrder.Language.Formula.DividesInside`: the formula `φ(x; b)` `(Δ, n, k)`-divides over `C`
  inside `B`.
* `FirstOrder.Language.Theory.HasULCFSFor`, `FirstOrder.Language.Theory.HasStrongULCFSFor`: the
  formula `φ(x; y)` has **uniform local character over finite sets** (ULCFS) for the number `k`, or
  the strong form of this property.
* `FirstOrder.Language.Theory.HasULCFS`, `FirstOrder.Language.Theory.HasStrongULCFS`: all formulas
  in finitely many variables have these properties for all `k`.
* `FirstOrder.Language.Theory.IsResilientFor`, `FirstOrder.Language.Theory.IsResilient`: resilient
  formulas and theories.
* `FirstOrder.Language.Formula.conjCopies`: the formula `φ(x; y₁) ∧ … ∧ φ(x; yₜ)`.

In the literature `Δ(C)` is the set of all formulas that we get from the formulas in `Δ` if we
replace some of their variables by elements of `C`. Here every formula in `Δ` comes with the
information which of its variables are replaced, and which of the others belong to the same tuple.
A formula has only finitely many variables, so a finite set in one sense gives a finite set in the
other sense. In the definition of ULCFS the set `Δ` can be chosen freely, and so there is no
difference.

As in the source, one number `n` is the bound for the size of `C` and the length of the sequences.
This is no restriction, and neither is the condition `n ≥ 1`: if `Δ` and `n` have the property in
the definition of ULCFS, then so have all finite sets `Δ' ⊇ Δ` and all numbers `n' ≥ n`.

A complete `φ`-type `p` over a finite set `B` is given by a tuple `a` that realizes it: the formula
`φ(x; b)`, for `b ∈ B`, belongs to `p` if `φ(a; b)` is true. Since `B` is finite, every consistent
type of this kind is realized in every model that contains `B`. All models of `T` are considered,
with the same `Δ` and `n`. For given `Δ` and `n` and a given size of `B` the property is expressed
by a sentence. So for a complete theory it is the same to consider one model, for example a monster
model.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-! ### Indiscernibility for finitely many formulas -/

variable (L β) in
/-- A formula `θ(y₁, …, yᵣ; z₁, …, zₛ)`, where `y₁, …, yᵣ` are tuples of variables that are indexed
by `β`, and `z₁, …, zₛ` are single variables, which stand for parameters. -/
abbrev SequenceFormula : Type (max u v u₂) :=
  Σ r s : ℕ, L.Formula ((Fin r × β) ⊕ Fin s)

section Structure

variable {M : Type w} [L.Structure M]

/-- Let `Δ` be a finite set of formulas and `C` a set of parameters. The sequence of the tuples
`b i` is **`Δ(C)`-indiscernible** if for every formula `θ(y₁, …, yᵣ; z)` in `Δ` and all parameters
`c` in `C` the truth value of `θ(b i₁, …, b iᵣ; c)` is the same for all `i₁ < … < iᵣ`. -/
def IsIndiscernibleFor (Δ : Finset (SequenceFormula L β)) (C : Set M) {I : Type u₃}
    [LinearOrder I] (b : I → β → M) : Prop :=
  ∀ θ ∈ Δ, ∀ c : Fin θ.2.1 → M, (∀ l, c l ∈ C) →
    ∀ f g : Fin θ.1 → I, StrictMono f → StrictMono g →
      (θ.2.2.Realize (Sum.elim (fun p => b (f p.1) p.2) c) ↔
        θ.2.2.Realize (Sum.elim (fun p => b (g p.1) p.2) c))

/-! ### Dividing for finitely many formulas -/

/-- The set of all entries of the tuples in `C`. -/
def tupleEntries (C : Set (β → M)) : Set M := {x | ∃ c ∈ C, ∃ l, c l = x}

/-- The formula `φ(x; b)` **`(Δ, n, k)`-divides over `C` inside `B`**: there is a
`Δ(C)`-indiscernible sequence `c₀, …, cₙ₋₁` of tuples in `B` with `c₀ = b` such that no `k` of the
formulas `φ(x; c₀), …, φ(x; cₙ₋₁)` have a common solution. If `B` is the set of all tuples, then
`φ(x; b)` `(Δ, n, k)`-divides over `C`. -/
def Formula.DividesInside (φ : L.Formula (α ⊕ β)) (Δ : Finset (SequenceFormula L β)) (n k : ℕ)
    (b : β → M) (C : Set M) (B : Set (β → M)) : Prop :=
  ∃ c : Fin n → β → M, IsIndiscernibleFor Δ C c ∧ (∀ i, c i ∈ B) ∧ (∀ h : 0 < n, c ⟨0, h⟩ = b) ∧
    ∀ s : Finset (Fin n), s.card = k → ¬ ∃ a : α → M, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

end Structure

/-! ### Uniform local character over finite sets -/

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)` has **ULCFS** (uniform local character over finite sets) for `k` in the
theory `T`: there are a finite set `Δ` of formulas and a number `n ≥ 1` with the following property.
For every finite set `B` of tuples in a model of `T` and every complete `φ`-type `p` over `B`, given
by a realization `a`, there is a subset `C` of `B` with at most `n` elements such that no formula
`φ(x; b)` in `p` `(Δ, n, k)`-divides over `C` inside `B`. -/
def HasULCFSFor (φ : L.Formula (α ⊕ β)) (k : ℕ) : Prop :=
  ∃ (Δ : Finset (SequenceFormula L β)) (n : ℕ), 1 ≤ n ∧
    ∀ (M : Type (max u v u₁ u₂)) [L.Structure M] [Nonempty M] [M ⊨ T]
      (B : Finset (β → M)) (a : α → M), ∃ C ⊆ B, C.card ≤ n ∧
        ∀ b ∈ B, φ.Realize (Sum.elim a b) →
          ¬ φ.DividesInside Δ n k b (tupleEntries (C : Set (β → M))) B

/-- The formula `φ(x; y)` has **strong ULCFS** for `k` in the theory `T`: there are a finite set `Δ`
of formulas and a number `n ≥ 1` with the following property. For every finite set `B` of tuples in
a model of `T` and every complete `φ`-type `p` over `B`, given by a realization `a`, there is a
subset `C` of `B` with at most `n` elements such that no formula `φ(x; b)` in `p`
`(Δ, n, k)`-divides over `C`. -/
def HasStrongULCFSFor (φ : L.Formula (α ⊕ β)) (k : ℕ) : Prop :=
  ∃ (Δ : Finset (SequenceFormula L β)) (n : ℕ), 1 ≤ n ∧
    ∀ (M : Type (max u v u₁ u₂)) [L.Structure M] [Nonempty M] [M ⊨ T]
      (B : Finset (β → M)) (a : α → M), ∃ C ⊆ B, C.card ≤ n ∧
        ∀ b ∈ B, φ.Realize (Sum.elim a b) →
          ¬ φ.DividesInside Δ n k b (tupleEntries (C : Set (β → M))) univ

/-- The theory `T` has **ULCFS**: every formula `φ(x; y)` in finitely many variables has ULCFS for
every number `k`. -/
def HasULCFS : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (k : ℕ), T.HasULCFSFor φ k

/-- The theory `T` has **strong ULCFS**: every formula `φ(x; y)` in finitely many variables has
strong ULCFS for every number `k`. -/
def HasStrongULCFS : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (k : ℕ), T.HasStrongULCFSFor φ k

/-! ### Resilience -/

/-- The formula `φ(x; y)` is **resilient** in the theory `T`. Let `(a i)`, for `i ∈ ℤ`, be an
indiscernible sequence of tuples in a model of `T`, and let `(b j)`, for `j ∈ ℕ`, be a sequence with
`b 0 = a 0` that is indiscernible over the entries of all `a i` with `i ≠ 0`. If the set of the
formulas `φ(x; a i)` is consistent, then the set of the formulas `φ(x; b j)` is consistent. Here a
set of formulas is consistent if any finitely many of them have a common solution. -/
def IsResilientFor (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ (M : Type (max u v u₁ u₂)) [L.Structure M] [Nonempty M] [M ⊨ T]
    (a : ℤ → β → M) (b : ℕ → β → M), b 0 = a 0 → L.IsIndiscernibleSeq ∅ a →
      L.IsIndiscernibleSeq (entries a {0}ᶜ) b →
      (∀ s : Finset ℤ, ∃ x : α → M, ∀ i ∈ s, φ.Realize (Sum.elim x (a i))) →
        ∀ s : Finset ℕ, ∃ x : α → M, ∀ j ∈ s, φ.Realize (Sum.elim x (b j))

/-- The theory `T` is **resilient**: every formula `φ(x; y)` in finitely many variables is resilient
in `T`. -/
def IsResilient : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.IsResilientFor φ

end Theory

/-! ### Conjunctions -/

/-- The formula `φ(x; y₁) ∧ … ∧ φ(x; yₜ)`. The tuples `yᵢ` are indexed by a finite type `ι`. -/
noncomputable def Formula.conjCopies (φ : L.Formula (α ⊕ β)) (ι : Type u₃) [Finite ι] :
    L.Formula (α ⊕ (ι × β)) :=
  Formula.iInf fun i : ι => φ.relabel (Sum.map id fun y => (i, y))

@[simp] theorem Formula.realize_conjCopies {φ : L.Formula (α ⊕ β)} {ι : Type u₃} [Finite ι]
    {M : Type w} [L.Structure M] {a : α → M} {b : ι × β → M} :
    (φ.conjCopies ι).Realize (Sum.elim a b) ↔
      ∀ i, φ.Realize (Sum.elim a fun y => b (i, y)) := by
  simp only [conjCopies, Formula.realize_iInf, Formula.realize_relabel, Sum.elim_comp_map,
    Function.comp_id]
  rfl

/-! ### First facts -/

section Lemmas

variable {M : Type w} [L.Structure M]

theorem tupleEntries_mono {C D : Set (β → M)} (h : C ⊆ D) : tupleEntries C ⊆ tupleEntries D :=
  fun _ ⟨c, hc, l, hl⟩ => ⟨c, h hc, l, hl⟩

theorem tupleEntries_image {I : Type u₃} (b : I → β → M) (s : Set I) :
    tupleEntries (b '' s) = entries b s := by
  ext x
  simp [tupleEntries, entries]

variable {Δ Δ' : Finset (SequenceFormula L β)} {C C' : Set M}

theorem IsIndiscernibleFor.mono {I : Type u₃} [LinearOrder I] {b : I → β → M}
    (h : IsIndiscernibleFor Δ' C' b) (hΔ : Δ ⊆ Δ') (hC : C ⊆ C') : IsIndiscernibleFor Δ C b :=
  fun θ hθ c hc => h θ (hΔ hθ) c fun l => hC (hc l)

theorem IsIndiscernibleFor.comp {I J : Type*} [LinearOrder I] [LinearOrder J] {b : I → β → M}
    (h : IsIndiscernibleFor Δ C b) {e : J → I} (he : StrictMono e) :
    IsIndiscernibleFor Δ C fun j => b (e j) :=
  fun θ hθ c hc f g hf hg => h θ hθ c hc (e ∘ f) (e ∘ g) (he.comp hf) (he.comp hg)

/-- An indiscernible sequence is indiscernible for all finite sets of formulas. -/
theorem IsIndiscernibleSeq.isIndiscernibleFor {I : Type u₃} [LinearOrder I] {b : I → β → M}
    (h : L.IsIndiscernibleSeq C b) (Δ : Finset (SequenceFormula L β)) :
    IsIndiscernibleFor Δ C b :=
  fun θ _ c hc f g hf hg =>
    (isIndiscernibleSeq_iff_sameTypeOver.1 h _ f g hf hg).realize_iff θ.2.2 c hc

/-- Dividing for finitely many formulas is inherited if we make `Δ`, `n` and the base `C` smaller
and the set `B` larger. -/
theorem Formula.DividesInside.mono {φ : L.Formula (α ⊕ β)} {n n' k : ℕ} {b : β → M}
    {B B' : Set (β → M)} (h : φ.DividesInside Δ' n' k b C' B') (hΔ : Δ ⊆ Δ') (hn : n ≤ n')
    (hC : C ⊆ C') (hB : B' ⊆ B) : φ.DividesInside Δ n k b C B := by
  obtain ⟨c, hc, hcB, h₀, hk⟩ := h
  refine ⟨fun i => c (Fin.castLE hn i), (hc.mono hΔ hC).comp (Fin.strictMono_castLE hn),
    fun i => hB (hcB _), fun h => h₀ (h.trans_le hn), fun s hs => ?_⟩
  simpa using hk (s.map (Fin.castLEEmb hn)) (by rwa [Finset.card_map])

/-- Automorphisms preserve indiscernibility for finitely many formulas. -/
theorem IsIndiscernibleFor.image {I : Type u₃} [LinearOrder I] {b : I → β → M}
    (h : IsIndiscernibleFor Δ C b) (σ : M ≃[L] M) :
    IsIndiscernibleFor Δ (σ '' C) fun i => σ ∘ b i := by
  intro θ hθ c hc f g hf hg
  choose d hd hdc using hc
  have key (f : Fin θ.1 → I) : Sum.elim (fun p : Fin θ.1 × β => (σ ∘ b (f p.1)) p.2) c =
      σ ∘ Sum.elim (fun p : Fin θ.1 × β => b (f p.1) p.2) d := by
    rw [Sum.comp_elim, show σ ∘ d = c from funext hdc]
    rfl
  rw [key f, key g, StrongHomClass.realize_formula, StrongHomClass.realize_formula]
  exact h θ hθ d hd f g hf hg

end Lemmas

namespace Theory

variable {T : L.Theory} {φ : L.Formula (α ⊕ β)} {k : ℕ}

/-- Strong ULCFS implies ULCFS. -/
theorem HasStrongULCFSFor.hasULCFSFor (h : T.HasStrongULCFSFor φ k) : T.HasULCFSFor φ k := by
  obtain ⟨Δ, n, hn, h⟩ := h
  refine ⟨Δ, n, hn, fun M _ _ _ B a => ?_⟩
  obtain ⟨C, hCB, hC, h⟩ := h M B a
  exact ⟨C, hCB, hC, fun b hb hφ hd =>
    h b hb hφ (hd.mono Subset.rfl le_rfl Subset.rfl (subset_univ _))⟩

/-- For `k ≤ 1` every formula has strong ULCFS, because the formulas in a type are consistent. -/
theorem hasStrongULCFSFor_of_le_one (φ : L.Formula (α ⊕ β)) (hk : k ≤ 1) :
    T.HasStrongULCFSFor φ k := by
  refine ⟨∅, 1, le_rfl, fun M _ _ _ B a => ⟨∅, by simp, by simp, fun b _ hφ => ?_⟩⟩
  rintro ⟨c, -, -, h₀, hc⟩
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact hc ∅ rfl ⟨a, by simp⟩
  · refine hc {0} rfl ⟨a, fun i hi => ?_⟩
    obtain rfl := Finset.mem_singleton.1 hi
    rwa [show c 0 = b from h₀ one_pos]

theorem HasStrongULCFS.hasULCFS (h : T.HasStrongULCFS) : T.HasULCFS :=
  fun m n φ k => (h m n φ k).hasULCFSFor

/-- If a formula `φ(x; y₁) ∧ … ∧ φ(x; yₜ)` with `t ≥ 1` is resilient, then so is `φ(x; y)`. -/
theorem IsResilientFor.of_conjCopies {ι : Type} [Finite ι] [Nonempty ι]
    (h : T.IsResilientFor (φ.conjCopies ι)) : T.IsResilientFor φ := by
  intro M _ _ _ a b h₀ ha hb hcons s
  have hab : entries (fun i (p : ι × β) => a i p.2) {0}ᶜ ⊆ entries a {0}ᶜ :=
    fun _ ⟨i, hi, p, hp⟩ => ⟨i, hi, p.2, hp⟩
  obtain ⟨x, hx⟩ := h M (fun i p => a i p.2) (fun j p => b j p.2) (by rw [h₀])
    (ha.comp_right Prod.snd) ((hb.mono hab).comp_right Prod.snd)
    (fun s => (hcons s).imp fun x hx i hi => Formula.realize_conjCopies.2 fun _ => hx i hi) s
  exact ⟨x, fun j hj => Formula.realize_conjCopies.1 (hx j hj) (Classical.arbitrary ι)⟩

end Theory

end FirstOrder.Language
