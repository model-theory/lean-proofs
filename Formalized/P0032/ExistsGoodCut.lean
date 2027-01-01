module

public import Formalized.P0032.CutSentence
public import Formalized.P0032.StandardCut
public import Formalized.Common.Resplendent
public import Formalized.Common.PeanoElementary

/-!
# P0032: good cuts below every nonstandard element

Let `M` be a countable recursively saturated model of Peano arithmetic, and let `d` be a nonstandard
element of `M`. Then there is a good cut of `M` that does not contain `d`
(`P0032.exists_isGoodCut`). This is Lemma 7.2 of the paper.

The proof has three steps. We expand `M` by the set of the standard numbers and by all truth sets
with standard numbers. A countably saturated elementary extension `N` of this structure contains
truth sets up to a nonstandard number `e`, and so the set of the standard numbers is a good cut of
`N`. This is one first-order property of two subsets of `N`, the set of the standard numbers and the
truth sets. Since `M` is resplendent, `M` has two subsets with the same property.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0032

open P0028.Simple

/-! ### The truth sets with standard numbers -/

section

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable (M) in
/-- The set of all pairs `⟪k, z⟫` such that `k` is a standard number and `z` belongs to the truth
set with the number `k`. -/
def stdTruth (x : M) : Prop := ∃ (k : ℕ) (z : M), x = ⟪(k : M), z⟫ ∧ M ⊧/![z] (truthFormula k)

theorem stdTruth_iff (k : ℕ) (z : M) : stdTruth M ⟪(k : M), z⟫ ↔ M ⊧/![z] (truthFormula k) := by
  constructor
  · rintro ⟨k', z', h, hz⟩
    obtain ⟨h₁, rfl⟩ := pair_ext_iff.mp h
    have h₂ : k = k' := by exact_mod_cast h₁
    exact h₂ ▸ hz
  · exact fun h ↦ ⟨k, z, rfl, h⟩

/-- The tables with standard numbers exist. -/
theorem exists_isTable_stdTruth (s : ℕ) (u : M) : ∃ D, IsTable (stdTruth M) s u D := by
  obtain ⟨D, hD⟩ := DefPred.exists_code (P := fun v : Fin 2 → M ↦ π₂ (v 0) < s ∧
    ∃ k : Fin s, π₁ (v 0) = ((k : ℕ) : M) ∧ M ⊧/![place (v 1) (v 0)] (truthFormula (2 * k + 1)))
      (by show_definable) ![u] ⟪(s : M), s⟫
  have h₁ (k : ℕ) (z : M) : stdTruth M ⟪2 * (k : M) + 1, z⟫ ↔
      M ⊧/![z] (truthFormula (2 * k + 1)) := by
    rw [← stdTruth_iff]
    push_cast
    rfl
  refine ⟨D, fun p ↦ (hD p).trans ⟨?_, ?_⟩⟩
  · rintro ⟨-, hp, k, hk, h⟩
    rw [show π₁ p = ((k : ℕ) : M) from hk]
    exact ⟨by exact_mod_cast k.2, hp, (h₁ k _).mpr h⟩
  · rintro ⟨hk, hp, h⟩
    obtain ⟨k, hk'⟩ := eq_nat_of_lt_nat hk
    refine ⟨?_, hp, ⟨k, by rw [hk'] at hk; exact_mod_cast hk⟩, hk', (h₁ k _).mp (hk' ▸ h)⟩
    rw [← pair_unpair p]
    exact pair_lt_pair hk hp

/-- For standard `e` the function in `RankCoded` has finitely many values, and so it is coded. -/
theorem rankCoded_stdTruth (e n : ℕ) : RankCoded (e : M) (cutTable (stdTruth M)) n := by
  classical
  intro a b
  set c := cutTable (stdTruth M)
  have hmono {s s' : ℕ} (hs : s ≤ s') {u u' : M} : c s' u = c s' u' → c s u = c s u' :=
    cutTable_eq_of_le (by exact_mod_cast hs) (exists_isTable_stdTruth s)
      (exists_isTable_stdTruth s')
  let Q (m s : ℕ) : Prop := ∃ (x : M) (y : Fin n → M), (∀ k, c s x = c s (y k)) ∧
    ∀ i < (s : M), c m ⟪tup x y, i⟫ = c m ⟪tup a b, i⟫
  have hQ0 (m : ℕ) : Q m 0 := by
    refine ⟨a, b, fun k ↦ mem_ext fun p ↦ ?_, by simp⟩
    rw [isTable_cutTable (exists_isTable_stdTruth 0 _),
      isTable_cutTable (exists_isTable_stdTruth 0 _)]
    simp
  have hQ {m s s' : ℕ} (hs : s ≤ s') : Q m s' → Q m s := fun ⟨x, y, h₁, h₂⟩ ↦
    ⟨x, y, fun k ↦ hmono hs (h₁ k), fun i hi ↦ h₂ i (hi.trans_le (by exact_mod_cast hs))⟩
  let g (m : ℕ) : ℕ := Nat.findGreatest (Q m) e
  obtain ⟨f, -, -, hf⟩ := exists_code_nat (e + 1) fun m ↦ (g m : M)
  refine ⟨f, fun m hm ↦ ?_⟩
  obtain ⟨m, rfl⟩ := eq_nat_of_le_nat hm
  have hm' : m < e + 1 := Nat.lt_succ_of_le (by exact_mod_cast hm)
  rw [entry, hf m hm']
  refine ⟨by exact_mod_cast Nat.findGreatest_le e, fun s hs ↦ ?_⟩
  obtain ⟨s, rfl⟩ := eq_nat_of_le_nat hs
  have hs' : s ≤ e := by exact_mod_cast hs
  change _ ↔ Q m s
  rw [Nat.cast_le]
  exact ⟨fun h ↦ hQ h (Nat.findGreatest_spec (P := Q m) (Nat.zero_le e) (hQ0 m)),
    fun h ↦ Nat.le_findGreatest hs' h⟩

end

/-! ### A saturated extension -/

/-- The standard cut of a saturated model, as an internal good cut. -/
theorem IsTruth.isInternalGoodCut {N : Type} [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] {T : N → Prop}
    {e : N} (h : IsTruth T e) (hsat : CountablySaturated N)
    (hrank : ∀ n, RankCoded e (cutTable T) n) :
    IsInternalGoodCut (· ∈ Set.range (Nat.cast : ℕ → N)) T e := by
  have hg := h.isGoodCut hsat hrank
  exact
    { lt_mem := fun _ _ ↦ hg.lt_mem
      exp_mem := fun _ ↦ hg.exp_mem
      pair_mem := fun _ _ ↦ hg.pair_mem
      zero_mem := ⟨0, by simp⟩
      succ_mem := by
        rintro _ ⟨n, rfl⟩
        exact ⟨n + 1, by simp⟩
      notMem := hg.notMem
      exists_bound := hg.exists_bound
      truth_zero := by simpa using h.eval 0
      truth_succ := by
        rintro _ ⟨k, rfl⟩ z
        have h₁ := h.eval (k + 1) z
        push_cast at h₁
        rw [h₁, eval_truthFormula_succ]
        simp only [eval_stepFormula, h.eval]
      exists_table := fun _ hs ↦ h.exists_table hs
      exists_code := fun _ ↦ hg.exists_code
      rank := by
        rintro _ ⟨n, rfl⟩
        exact (rankCoded_iff n).mpr (hg.exists_rank n)
      decide := by
        rintro _ ⟨n, rfl⟩
        exact (tablesDecide_iff n).mpr (hg.exists_decides n)
      closure := by
        rintro _ ⟨n, rfl⟩
        exact (hasClosure_iff n).mpr (hg.exists_closed n) }

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Every model of Peano arithmetic has an elementary extension in which the standard numbers are an
internal good cut. -/
theorem exists_isInternalGoodCut_extension (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    ∃ (N : Type) (_ : ORingStructure N) (_ : N↓[ℒₒᵣ] ⊧* 𝗣𝗔) (j : M → N), P0028.IsElementary j ∧
      ∃ (T : N → Prop) (e : N), IsInternalGoodCut (· ∈ Set.range (Nat.cast : ℕ → N)) T e := by
  let K : MarkedModel := ⟨M, ![fun _ ↦ False, stdTruth M, (· ∈ Set.range (Nat.cast : ℕ → M))]⟩
  obtain ⟨N, j, hj, hsat, hsat'⟩ := K.exists_countablySaturated
  -- the properties of the subsets of `M` that we transfer to `N`
  have h₁ (n : ℕ) : N.mark 2 n :=
    (hj (R := fun K _ ↦ K.mark 2 (n : K)) (by show_definable) ![]).mpr ⟨n, rfl⟩
  have h₂ : ∀ x y, N.mark 2 y → x ≤ y → N.mark 2 x :=
    (hj (R := fun K _ ↦ ∀ x y, K.mark 2 y → x ≤ y → K.mark 2 x) (by show_definable) ![]).mpr (by
      rintro x _ ⟨n, rfl⟩ hx
      obtain ⟨m, rfl⟩ := eq_nat_of_le_nat hx
      exact ⟨m, rfl⟩)
  have h₃ (k : ℕ) : ∀ z, N.mark 1 ⟪(k : N), z⟫ ↔ N ⊧/![z] (truthFormula k) :=
    (hj (R := fun K _ ↦ ∀ z, K.mark 1 ⟪(k : K), z⟫ ↔ K ⊧/![z] (truthFormula k))
      (by show_definable) ![]).mpr fun z ↦ stdTruth_iff k z
  have h₄ : ∀ s, N.mark 2 s → ∀ u, ∃ D, IsTable (N.mark 1) s u D :=
    (hj (R := fun K _ ↦ ∀ s, K.mark 2 s → ∀ u, ∃ D, IsTable (K.mark 1) s u D)
      (by show_definable [IsTable, place]) ![]).mpr (by
        rintro _ ⟨s, rfl⟩ u
        exact exists_isTable_stdTruth s u)
  have h₅ : ∀ e, N.mark 2 e → ∀ n, N.mark 2 n → InternalRank e (cutTable (N.mark 1)) n :=
    (hj (R := fun K _ ↦ ∀ e, K.mark 2 e → ∀ n, K.mark 2 n →
      InternalRank e (cutTable (K.mark 1)) n) (by show_definable [InternalRank]) ![]).mpr (by
        rintro _ ⟨e, rfl⟩ _ ⟨n, rfl⟩
        exact (rankCoded_iff n).mpr (rankCoded_stdTruth e n))
  -- a nonstandard number up to which there are truth sets
  obtain ⟨e, he⟩ := hsat' (fun i K v ↦ K.mark 2 (v 0) ∧ (i : K) < v 0)
    (fun i ↦ by show_definable) fun n ↦ ⟨((n + 1 : ℕ) : N), fun i hi ↦
      ⟨h₁ (n + 1), Nat.cast_lt.mpr (Nat.lt_succ_of_le hi)⟩⟩
  have hT : IsTruth (N.mark 1) e :=
    ⟨fun n ↦ (he n).2, h₃, fun hs ↦ h₄ _ (h₂ _ e (he 0).1 hs)⟩
  refine ⟨N, inferInstance, inferInstance, j, fun n φ v ↦ (hj (.of_formula φ) v).symm,
    N.mark 1, e, hT.isInternalGoodCut hsat fun n ↦ (rankCoded_iff n).mp (h₅ e (he 0).1 n (h₁ n))⟩

/-- **Good cuts** exist below every nonstandard element of a countable recursively saturated model.
This is Lemma 7.2 of the paper. -/
theorem exists_isGoodCut [Countable M] (hM : RecursivelySaturated ℒₒᵣ M) {d : M}
    (hd : IsNonstandardElement d) :
    ∃ (I : Set M) (e : M) (c : M → M → M), IsGoodCut I e c ∧ d ∉ I := by
  obtain ⟨N, _, _, j, hj, T, e, h⟩ := exists_isInternalGoodCut_extension M
  obtain ⟨Q, e, hQ, hQd⟩ := exists_marks_of_expressible hM (R := fun K (v : Fin 1 → K) ↦
      ∃ e, IsInternalGoodCut (K.mark 0) (K.mark 1) e ∧ ¬K.mark 0 (v 0))
    (by show_definable) ![d] hj ![(· ∈ Set.range (Nat.cast : ℕ → N)), T, fun _ ↦ False] ⟨e, h, by
      rintro ⟨n, hn⟩
      exact absurd ((hj.isNonstandardElement_iff d).mpr hd n) (not_lt.mpr hn.ge)⟩
  exact ⟨{x | Q 0 x}, e, _, hQ.isGoodCut, hQd⟩

end P0032
