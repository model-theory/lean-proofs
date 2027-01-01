module

public import Formalized.P0009.Defs

/-!
# SOP₂ with trees that branch infinitely often

In `Formalized.P0009.Defs` the property SOP₂ of a formula is defined with tuples `bₛ` for the finite
sequences `s` of zeros and ones, as in M. Džamonja and S. Shelah, *On ◁\*-maximality*, Ann. Pure
Appl. Logic 125 (2004), Definition 2.2. Other authors use the finite sequences of arbitrary natural
numbers, for example A. Chernikov, *SOP₂ = SOP₃*, arXiv:2608.13291, Definition 2.1. Here we show
that both definitions say the same, for every formula and in every structure.

* `FirstOrder.Language.Formula.hasSOPTwoIn_iff_nat`: this statement.

A sequence `n₀, n₁, …` of natural numbers is written as `n₀` ones and a zero, `n₁` ones and a zero,
and so on. Then one sequence is an initial segment of another one if and only if this is true for
their codes. So a tree of tuples for the sequences of zeros and ones gives one for the sequences of
natural numbers. For the other direction it is enough to restrict the tree.
-/

@[expose] public section

universe u v w u₁ u₂

namespace P0009

/-- The code of a finite sequence of natural numbers: the number `n` is written as `n` ones and a
zero. -/
def code : List ℕ → List Bool
  | [] => []
  | n :: s => List.replicate n true ++ false :: code s

theorem replicate_append_prefix_iff {m n : ℕ} {s t : List Bool} :
    List.replicate m true ++ false :: s <+: List.replicate n true ++ false :: t ↔
      m = n ∧ s <+: t := by
  induction m generalizing n with
  | zero => cases n <;> simp [List.replicate_succ]
  | succ m ih => cases n with
    | zero => simp [List.replicate_succ]
    | succ n => simpa [List.replicate_succ] using ih

theorem code_prefix_code_iff {s t : List ℕ} : code s <+: code t ↔ s <+: t := by
  induction s generalizing t with
  | nil => simp [code]
  | cons m s ih => cases t with
    | nil => simp [code]
    | cons n t => rw [code, code, replicate_append_prefix_iff, ih, List.cons_prefix_cons]

end P0009

namespace FirstOrder.Language.Formula

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- **SOP₂ with sequences of natural numbers.** The formula `φ(x; y)` has the property SOP₂ in `M`
if and only if there are tuples `bₛ` for all finite sequences `s` of natural numbers such that for
every `s` some tuple satisfies the formulas `φ(x; bₜ)` for all initial segments `t` of `s`, but no
tuple satisfies both `φ(x; bₛ)` and `φ(x; bₜ)` if none of the sequences `s` and `t` is an initial
segment of the other. -/
theorem hasSOPTwoIn_iff_nat {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] :
    φ.HasSOPTwoIn M ↔ ∃ b : List ℕ → β → M,
      (∀ s : List ℕ, ∃ a : α → M, ∀ t, t <+: s → φ.Realize (Sum.elim a (b t))) ∧
      ∀ s t : List ℕ, ¬ s <+: t → ¬ t <+: s →
        ¬ ∃ a : α → M, φ.Realize (Sum.elim a (b s)) ∧ φ.Realize (Sum.elim a (b t)) := by
  constructor
  · rintro ⟨b, h, h'⟩
    refine ⟨fun s => b (P0009.code s), fun s => ?_, fun s t hst hts => h' _ _ ?_ ?_⟩
    · obtain ⟨a, ha⟩ := h (P0009.code s)
      exact ⟨a, fun t ht => ha _ (P0009.code_prefix_code_iff.2 ht)⟩
    · rwa [P0009.code_prefix_code_iff]
    · rwa [P0009.code_prefix_code_iff]
  · rintro ⟨b, h, h'⟩
    have key {s t : List Bool} (hst : ¬ s <+: t) : ¬ s.map Bool.toNat <+: t.map Bool.toNat :=
      fun H => hst (by
        have := H.map (fun n => n == 1)
        have e : (fun n => n == 1) ∘ Bool.toNat = id := funext fun x => by cases x <;> rfl
        rwa [List.map_map, List.map_map, e, List.map_id, List.map_id] at this)
    refine ⟨fun s => b (s.map Bool.toNat), fun s => ?_, fun s t hst hts => h' _ _ (key hst)
      (key hts)⟩
    obtain ⟨a, ha⟩ := h (s.map Bool.toNat)
    exact ⟨a, fun t ht => ha _ (ht.map _)⟩

end FirstOrder.Language.Formula
