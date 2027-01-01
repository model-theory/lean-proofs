module

public import Formalized.P0030.Defs
public import TauCeti.Computability.Join
public import TauCeti.Computability.RecursiveIn
public import Mathlib.Data.Set.Finite.Lattice

/-!
# P0030: functions that are computable from a member of a Scott set

Let `X` be a Scott set. A function between types with a computable coding by natural numbers is
*computable in `X`* if it is computable relative to some set in `X` (`P0030.CompIn`). These
functions are closed under composition and under pairs, and a set belongs to `X` if and only if its
characteristic function is computable in `X`. So one can show that a set belongs to `X` without
naming an oracle.

`P0030.IsScottSet.exists_path_of_compIn` is the third property of Scott sets for a binary tree that
is given by a predicate.
-/

@[expose] public section

open Encodable

namespace P0030

variable {X : Set (Set ℕ)} {α β γ δ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
  [Primcodable δ]

/-- The function `f` is *computable in the family `X`*: it is computable relative to a set in
`X`. -/
def CompIn (X : Set (Set ℕ)) (f : α → β) : Prop := ∃ A ∈ X, ComputableIn {charFun A} f

theorem charFun_eq_oracle (A : Set ℕ) : charFun A = A.oracle :=
  funext fun n ↦ (A.oracle_apply n).symm

theorem join_eq (A B : Set ℕ) : join A B = A.join B := by
  ext n
  rw [Set.mem_join]
  constructor
  · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact .inl ⟨by simp, by simpa using hm⟩
    · exact .inr ⟨by simp, by simpa [show (2 * m + 1) / 2 = m by omega] using hm⟩
  · rintro (⟨h, hm⟩ | ⟨h, hm⟩)
    · exact .inl ⟨_, hm, by simp; omega⟩
    · exact .inr ⟨_, hm, by simp; omega⟩

theorem CompIn.of_eq {f g : α → β} (hf : CompIn X f) (h : ∀ a, f a = g a) : CompIn X g :=
  (funext h : f = g) ▸ hf

namespace IsScottSet

variable (hX : IsScottSet X)

include hX

theorem compIn {f : α → β} (hf : Computable f) : CompIn X f :=
  let ⟨A, hA⟩ := hX.nonempty
  ⟨A, hA, hf.computableIn⟩

/-- Two functions that are computable in `X` are computable relative to the same set in `X`. -/
theorem exists_common {f : α → β} {g : γ → δ} (hf : CompIn X f) (hg : CompIn X g) :
    ∃ A ∈ X, ComputableIn {charFun A} f ∧ ComputableIn {charFun A} g := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  refine ⟨join A B, hX.join_mem A hA B hB, hf.subst ?_, hg.subst ?_⟩
  · rintro _ rfl
    rw [charFun_eq_oracle, charFun_eq_oracle, join_eq]
    exact Set.turingReducible_join_left
  · rintro _ rfl
    rw [charFun_eq_oracle, charFun_eq_oracle, join_eq]
    exact Set.turingReducible_join_right

theorem comp {g : β → γ} {f : α → β} (hg : CompIn X g) (hf : CompIn X f) :
    CompIn X fun a ↦ g (f a) :=
  let ⟨A, hA, hg, hf⟩ := hX.exists_common hg hf
  ⟨A, hA, hg.comp hf⟩

theorem pair {f : α → β} {g : α → γ} (hf : CompIn X f) (hg : CompIn X g) :
    CompIn X fun a ↦ (f a, g a) :=
  let ⟨A, hA, hf, hg⟩ := hX.exists_common hf hg
  ⟨A, hA, hf.pair hg⟩

omit hX in
/-- The list of the first `n` values of a sequence. -/
theorem list_range_map {f : ℕ → β} (hf : CompIn X f) :
    CompIn X fun n ↦ (List.range n).map f := by
  obtain ⟨A, hA, hf⟩ := hf
  have h : ComputableIn₂ {charFun A} fun (_ : Unit) n ↦ f n := hf.comp .snd
  exact ⟨A, hA, h.list_range_map.comp ((ComputableIn.const ()).pair .id)⟩

open Classical in
/-- A set belongs to `X` if and only if its characteristic function is computable in `X`. -/
theorem mem_iff_compIn {A : Set ℕ} : A ∈ X ↔ CompIn X fun n ↦ decide (n ∈ A) := by
  have h₁ : Computable fun n : ℕ ↦ decide (n = 1) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 1)).decide.to_comp
  have h₂ : Computable fun b : Bool ↦ bif b then 1 else 0 :=
    Computable.cond Computable.id (Computable.const 1) (Computable.const 0)
  constructor
  · intro hA
    have h₃ := A.computableIn_indicator
    rw [← charFun_eq_oracle] at h₃
    refine CompIn.of_eq ⟨A, hA, h₁.computableIn.comp h₃⟩ fun n ↦ ?_
    by_cases hn : n ∈ A <;> simp [hn]
  · rintro ⟨B, hB, h⟩
    refine hX.mem_of_turingReducible B hB A ((h₂.computableIn.comp h).of_eq fun n ↦ ?_)
    by_cases hn : n ∈ A <;> simp [hn, charFun]

open Classical in
/-- Let `T` be a property of finite sequences of zeros and ones that is computable in `X`, is
inherited by initial segments, and is true for sequences of every length. Then there is a set in `X`
all of whose initial segments have the property. -/
theorem exists_path_of_compIn {T : List Bool → Prop} (hT : CompIn X fun τ ↦ decide (T τ))
    (hlen : ∀ n, ∃ τ : List Bool, n ≤ τ.length ∧ T τ)
    (hpre : ∀ σ τ : List Bool, σ <+: τ → T τ → T σ) :
    ∃ Y ∈ X, ∀ n, T ((List.range n).map fun i ↦ decide (i ∈ Y)) := by
  have h₁ : encode '' {τ | T τ} ∈ X := by
    refine hX.mem_iff_compIn.mpr ?_
    have h₂ : CompIn X fun n : ℕ ↦ (decode n : Option (List Bool)) :=
      hX.compIn Computable.decode
    have h₃ : CompIn X fun n : ℕ ↦ ((decode n : Option (List Bool)).map fun τ ↦ decide (T τ)) := by
      obtain ⟨A, hA, h₂, hT⟩ := hX.exists_common h₂ hT
      exact ⟨A, hA, h₂.option_map (hT.comp .snd)⟩
    have h₄ : Computable fun o : Option Bool ↦ o.getD false :=
      (Primrec.option_getD.comp Primrec.id (Primrec.const false)).to_comp
    have h₅ : Computable fun p : ℕ × Option (List Bool) ↦ decide (p.2.map encode = some p.1) :=
      (Primrec.eq.comp (Primrec.option_map Primrec.snd (Primrec.encode.comp Primrec.snd).to₂)
        (Primrec.option_some.comp Primrec.fst)).decide.to_comp
    have h₆ := hX.comp (hX.compIn (Primrec.and.comp Primrec.fst Primrec.snd).to_comp)
      (hX.pair (hX.comp (hX.compIn h₄) h₃)
        (hX.comp (hX.compIn h₅) (hX.pair (hX.compIn Computable.id) h₂)))
    refine h₆.of_eq fun n ↦ ?_
    rw [Bool.eq_iff_iff]
    cases h : (decode n : Option (List Bool)) with
    | none =>
      simp only [Option.map_none, Option.getD_none, Bool.false_and, Bool.false_eq_true,
        false_iff, decide_eq_true_eq]
      rintro ⟨τ, -, rfl⟩
      simp at h
    | some τ =>
      simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq,
        Option.some.injEq]
      constructor
      · rintro ⟨h₁, rfl⟩
        exact ⟨τ, h₁, rfl⟩
      · rintro ⟨σ, hσ, rfl⟩
        rw [encodek, Option.some.injEq] at h
        exact ⟨h ▸ hσ, h ▸ rfl⟩
  obtain ⟨f, hf, hf'⟩ := hX.exists_path {τ | T τ} h₁ (fun hfin ↦ by
    obtain ⟨n, hn⟩ := Set.Finite.bddAbove (hfin.image List.length)
    obtain ⟨τ, hτ, hT⟩ := hlen (n + 1)
    exact absurd (hn ⟨τ, hT, rfl⟩) (by omega)) hpre
  refine ⟨_, hf, fun n ↦ ?_⟩
  simpa using hf' n

end IsScottSet

end P0030
