module

public import Formalized.P0032.Closure
public import Formalized.P0032.CutTable

/-!
# P0032: the standard numbers are a good cut in a saturated model

Let `N` be a countably saturated model of Peano arithmetic with a predicate `T` for the truth sets
up to a nonstandard number (`P0032.IsTruth`). Then the set of the standard numbers is a good cut of
`N` with the tables `cutTable T` (`P0032.IsTruth.isGoodCut`). The only property that has to be
assumed is that the function in `P0032.RankCoded` is coded, because it is about nonstandard numbers.

This is the part of the proof of Lemma 7.2 of the paper that is about the saturated model. The
sequences in the property `P0032.HasClosure` are constructed in `Formalized.P0032.Closure`.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0032

variable {N : Type} [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem exists_natCast_exp (n : ℕ) : ∃ k : ℕ, Exp.exp (n : N) = k := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨2 * k, ?_⟩
    push_cast
    rw [exp_succ, hk]

/-- In a countably saturated model the set of the standard numbers is strong. -/
theorem CountablySaturated.exists_bound (hsat : CountablySaturated N) (f : N) :
    ∃ b ∉ Set.range (Nat.cast : ℕ → N), ∀ i ∈ Set.range (Nat.cast : ℕ → N),
      entry f i ∈ Set.range (Nat.cast : ℕ → N) ∨ b < entry f i := by
  classical
  obtain ⟨b, hb⟩ := hsat (fun j b ↦ (j : N) < b ∧
      (entry f j ∈ Set.range (Nat.cast : ℕ → N) ∨ b < entry f j)) (fun j ↦ by
      by_cases h : entry f j ∈ Set.range (Nat.cast : ℕ → N)
      · simpa [h] using DefPred.predicate (P := fun q : Fin 1 → N ↦ (j : N) < q 0)
          (by show_definable) ![]
      · simpa [h] using DefPred.predicate (P := fun q : Fin 2 → N ↦ (j : N) < q 0 ∧ q 0 < q 1)
          (by show_definable) ![entry f j]) fun j ↦ by
    refine ⟨((j + 1 : ℕ) : N), fun i hi ↦ ⟨by exact_mod_cast Nat.lt_succ_of_le hi, ?_⟩⟩
    by_cases h : entry f i ∈ Set.range (Nat.cast : ℕ → N)
    · exact .inl h
    · refine .inr (lt_of_not_ge fun h' ↦ h ?_)
      obtain ⟨k, hk⟩ := eq_nat_of_le_nat h'
      exact ⟨k, hk.symm⟩
  refine ⟨b, ?_, ?_⟩
  · rintro ⟨n, rfl⟩
    exact absurd (hb n).1 (by simp)
  · rintro _ ⟨i, rfl⟩
    exact (hb i).2

/-- The property `HasSolution` is definable for standard numbers. -/
theorem StdTables.defPred_hasSolution {c : N → N → N} (hc : StdTables c) (n m i D s : ℕ) :
    DefPred fun v : Fin 1 → N ↦ HasSolution n c m i D s (v 0) := by
  refine .congr (P := fun v : Fin 1 → N ↦ ∃ X,
    (∀ k : Fin n, c s ⟪nth (v 0) 0, nth X 0⟫ =
      c s ⟪nth (v 0) ((k : ℕ) + 1), nth X ((k : ℕ) + 1)⟫) ∧
      c m ⟪⟪tup (nth X 0) fun k : Fin n ↦ nth X ((k : ℕ) + 1),
        tup (entry (nth (v 0) 0) 0) fun k : Fin n ↦ entry (nth (v 0) ((k : ℕ) + 1)) 0⟫,
          (i : N)⟫ ∈ (D : N)) (by show_definable [(hc.defFun s).app₁, (hc.defFun m).app₁])
    fun v ↦ ⟨fun ⟨X, h₁, h₂⟩ ↦ ⟨_, _, h₁, h₂⟩, ?_⟩
  rintro ⟨x, y, h₁, h₂⟩
  exact ⟨tup x y, by simpa only [nth_tup_zero, nth_tup_succ] using h₁,
    by simpa only [nth_tup_zero, nth_tup_succ] using h₂⟩

namespace IsTruth

variable {T : N → Prop} {e : N} (h : IsTruth T e)

include h

theorem stdTables : StdTables (cutTable T) where
  defFun := h.defFun
  lt m := by
    obtain ⟨k, hk⟩ := exists_natCast_exp (N := N) ⟪m, m⟫
    refine ⟨k, fun u ↦ ?_⟩
    have := h.lt_exp (h.nonstandard m).le u
    rwa [← nat_cast_pair, hk] at this
  mono hm _ _ := h.mono (by exact_mod_cast hm) (h.nonstandard _).le
  decides := h.decides

/-- **The standard cut is good** in a countably saturated model. -/
theorem isGoodCut (hsat : CountablySaturated N) (hrank : ∀ n, RankCoded e (cutTable T) n) :
    IsGoodCut (Set.range (Nat.cast : ℕ → N)) e (cutTable T) where
  lt_mem := by
    rintro x _ ⟨n, rfl⟩ hx
    obtain ⟨k, rfl⟩ := eq_nat_of_lt_nat hx
    exact ⟨k, rfl⟩
  exp_mem := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨k, hk⟩ := exists_natCast_exp (N := N) n
    exact ⟨k, hk.symm⟩
  pair_mem := by
    rintro _ _ ⟨n, rfl⟩ ⟨k, rfl⟩
    exact ⟨⟪n, k⟫, by simp [nat_cast_pair]⟩
  natCast_mem n := ⟨n, rfl⟩
  notMem := by
    rintro ⟨n, hn⟩
    exact absurd (h.nonstandard n) (by simp [hn])
  exists_bound := CountablySaturated.exists_bound hsat
  eval_iff φ := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨φ', hφ'⟩ : DefPred fun v : Fin 1 → N ↦ N ⊧/![v 0, (i : N)] φ := by show_definable
    obtain ⟨m, hm⟩ := h.decides φ'
    refine ⟨m, ⟨m, rfl⟩, fun u u' h ↦ ?_⟩
    have h₁ := hm u u' h
    rwa [hφ', hφ'] at h₁
  eval_iff_nat := h.decides
  invariant := h.defFun
  exists_lt := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨K, hK⟩ := h.stdTables.lt s
    exact ⟨K, ⟨K, rfl⟩, hK⟩
  mono := h.mono
  exists_code := by
    rintro _ ⟨s, rfl⟩ b
    obtain ⟨f, -, -, hf⟩ := (h.defFun s).exists_code ![] b
    exact ⟨f, hf⟩
  exists_rank := hrank
  exists_decides n := by
    rintro _ ⟨m, rfl⟩ _ ⟨i, rfl⟩ _ ⟨D, rfl⟩ _ ⟨s, rfl⟩
    obtain ⟨φ, hφ⟩ := h.stdTables.defPred_hasSolution n m i D s
    obtain ⟨q, hq⟩ := h.decides φ
    refine ⟨q, ⟨q, rfl⟩, fun z z' h ↦ ?_⟩
    have h₁ := hq z z' h
    rwa [hφ, hφ] at h₁
  exists_closed := h.stdTables.hasClosure hsat

end IsTruth

end P0032
