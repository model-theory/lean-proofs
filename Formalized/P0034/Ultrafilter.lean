module

public import Formalized.Common.PeanoCoding
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# P0034: an ultrafilter on the standard numbers

Let `M` be a countable model of Peano arithmetic in which the set of the standard numbers is a
strong cut. We construct an ultrafilter `D` on `ℕ` such that `M` knows its restriction to every
coded family of sets.

* `P0034.IsStrong M`: the standard numbers form a strong cut of `M`.
* `P0034.exists_cohesive`: let `z` be the code of an infinite set of standard numbers, and let `s`
  be the code of a sequence of sets. Then there is an infinite coded subset of the first set that is
  almost contained in every set of the sequence or almost disjoint from it, and the set of those
  indices for which it is almost contained is coded, too.
* `P0034.IsCodedUltrafilter D`, `P0034.exists_isCodedUltrafilter`: there is a nonprincipal
  ultrafilter `D` on `ℕ` such that for every coded sequence of sets the indices of the sets in `D`
  form a coded set.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0034

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The set of the standard numbers is a **strong cut** of `M`: for every function `f` that is
definable with parameters there is an element `c` above all standard numbers such that every value
`f n` with `n` in `ℕ` is either a standard number or larger than `c`. -/
def IsStrong (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Prop :=
  ∀ f : M → M, (ℒₒᵣ-function₁ f) →
    ∃ c : M, IsNonstandardElement c ∧ ∀ n : ℕ, (∃ m : ℕ, f n = m) ∨ c < f n

/-- The bound for a function that is definable without parameters, after the substitution of
parameters. -/
theorem IsStrong.exists_bound (hS : IsStrong M) {k : ℕ} {F : (Fin (k + 1) → M) → M}
    (hF : DefFun F) (p : Fin k → M) : ∃ c : M, IsNonstandardElement c ∧
      ∀ n : ℕ, (∃ m : ℕ, F ((n : M) :> p) = m) ∨ c < F ((n : M) :> p) :=
  hS (fun x ↦ F (x :> p)) ((hF.toPred.relation p).of_iff fun v ↦ by simp [Function.comp_def])

theorem exists_natCast_exp (n : ℕ) : ∃ k : ℕ, Exp.exp (n : M) = k := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨2 * k, ?_⟩
    push_cast
    rw [exp_succ, hk]

/-- Every definable set of numbers below a standard number has a standard code. -/
theorem exists_natCast_code {k : ℕ} {P : (Fin (k + 1) → M) → Prop} (hP : DefPred P)
    (p : Fin k → M) (n : ℕ) : ∃ w : ℕ, ∀ x : M, x ∈ (w : M) ↔ x < n ∧ P (x :> p) := by
  obtain ⟨w, hw⟩ := hP.exists_code p (n : M)
  obtain ⟨e, he⟩ := exists_natCast_exp (M := M) n
  have hwe : w < e := he ▸ lt_exp_iff.mpr fun j hj ↦ ((hw j).mp hj).1
  obtain ⟨w', rfl⟩ := eq_nat_of_le_nat hwe.le
  exact ⟨w', hw⟩

/-- **Cohesive sets.** Let `z` be the code of an infinite set `Z` of standard numbers, and let `s`
be the code of a sequence of sets `{m | ⟪j, m⟫ ∈ s}`. Then there are an infinite subset `Z'` of `Z`
with a code `z'` and an element `t` such that for every standard `j` almost all elements `m` of `Z'`
satisfy `⟪j, m⟫ ∈ s` if `j ∈ t`, and almost none does if not. -/
theorem exists_cohesive (hS : IsStrong M) (z s : M) (hz : ∀ n : ℕ, ∃ m > n, (m : M) ∈ z) :
    ∃ z' t : M, (∀ n : ℕ, ∃ m > n, (m : M) ∈ z') ∧ (∀ m : ℕ, (m : M) ∈ z' → (m : M) ∈ z) ∧
      ∀ j : ℕ, ∃ N : ℕ, ∀ m > N, (m : M) ∈ z' → (⟪(j : M), (m : M)⟫ ∈ s ↔ (j : M) ∈ t) := by
  -- the least element of `z` above `i` such that the first `i` sets contain it or not as `w` says
  obtain ⟨g, hg, hg'⟩ := exists_least (M := M) (P := fun v : Fin 4 → M ↦ π₁ (v 1) < v 0 ∧
    v 0 ∈ v 2 ∧ ∀ j, j < π₁ (v 1) → (⟪j, v 0⟫ ∈ v 3 ↔ j ∈ π₂ (v 1))) (by show_definable)
  obtain ⟨c, hc, hgc⟩ := hS.exists_bound hg ![z, s]
  -- a nonstandard element of `z` below the bound
  obtain ⟨e₀, he₀c, he₀, e, he₀e, hec, hez⟩ := DefPred.exists_nonstandard (M := M)
    (P := fun v : Fin 3 → M ↦ ∃ m, v 0 < m ∧ m ≤ v 1 ∧ m ∈ v 2) (by show_definable) ![c, z] hc
      fun n ↦ by
        obtain ⟨m, hm, hmz⟩ := hz n
        exact ⟨m, by simpa using hm, (hc m).le, hmz⟩
  have hes : IsNonstandardElement e := fun n ↦ (he₀ n).trans he₀e
  -- the least element of `z` above `i` such that the first `i` sets contain it or `e`, or none
  obtain ⟨y, hy, hy'⟩ := exists_least (M := M) (P := fun v : Fin 5 → M ↦ v 1 < v 0 ∧
    v 0 ∈ v 2 ∧ ∀ j, j < v 1 → (⟪j, v 0⟫ ∈ v 3 ↔ ⟪j, v 4⟫ ∈ v 3)) (by show_definable)
  let Y (i : M) : M := y ![i, z, s, e]
  have hY (i : ℕ) : ∃ m : ℕ, Y i = m ∧ i < m ∧ (m : M) ∈ z ∧
      ∀ j < i, (⟪(j : M), (m : M)⟫ ∈ s ↔ ⟪(j : M), e⟫ ∈ s) := by
    obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := hy' ![(i : M), z, s, e] ⟨e, hes i, hez, fun j _ ↦ Iff.rfl⟩
    obtain ⟨w, hw⟩ := exists_natCast_code (M := M) (P := fun v : Fin 3 → M ↦ ⟪v 0, v 1⟫ ∈ v 2)
      (by show_definable) ![e, s] i
    have hw' (j : M) (hj : j < i) : j ∈ (w : M) ↔ ⟪j, e⟫ ∈ s :=
      (hw j).trans (and_iff_right hj)
    -- the function `g` takes the same value at the standard number `⟪i, w⟫`
    have hx (x : M) : (π₁ (⟪(i : M), (w : M)⟫) < x ∧ x ∈ z ∧ ∀ j, j < π₁ (⟪(i : M), (w : M)⟫) →
        (⟪j, x⟫ ∈ s ↔ j ∈ π₂ (⟪(i : M), (w : M)⟫))) ↔
        (i : M) < x ∧ x ∈ z ∧ ∀ j, j < (i : M) → (⟪j, x⟫ ∈ s ↔ ⟪j, e⟫ ∈ s) := by
      rw [pi₁_pair, pi₂_pair]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ by
        rw [hw' j hj]
    obtain ⟨k₁, k₂⟩ := hg' ![⟪(i : M), (w : M)⟫, z, s]
      ⟨e, (hx e).mpr ⟨hes i, hez, fun j _ ↦ Iff.rfl⟩⟩
    have hYg : Y i = g ![⟪(i : M), (w : M)⟫, z, s] := by
      refine le_antisymm (not_lt.mp fun h ↦ h₄ _ h ((hx _).mp k₁)) (not_lt.mp fun h ↦ ?_)
      exact k₂ _ h ((hx _).mpr ⟨h₁, h₂, h₃⟩)
    have hle : Y i ≤ c := (not_lt.mp fun h ↦ h₄ e h ⟨hes i, hez, fun j _ ↦ Iff.rfl⟩).trans hec
    obtain ⟨m, hm⟩ : ∃ m : ℕ, Y i = m := by
      have h₅ := hgc (Nat.pair i w)
      rw [coe_pair_eq_pair_coe] at h₅
      change (∃ m : ℕ, g ![⟪(i : M), (w : M)⟫, z, s] = m) ∨ c < g ![⟪(i : M), (w : M)⟫, z, s] at h₅
      rw [← hYg] at h₅
      exact h₅.resolve_right hle.not_gt
    refine ⟨m, hm, ?_, hm ▸ h₂, fun j hj ↦
      hm ▸ h₃ j (show (j : M) < i by exact_mod_cast hj)⟩
    have h₆ : (i : M) < Y i := h₁
    rw [hm] at h₆
    exact_mod_cast h₆
  choose m hm him hmz hms using hY
  obtain ⟨t, ht⟩ := DefPred.exists_code (M := M) (P := fun v : Fin 3 → M ↦ ⟪v 0, v 1⟫ ∈ v 2)
    (by show_definable) ![e, s] c
  obtain ⟨z', hz'⟩ := DefPred.exists_code (M := M) (P := fun v : Fin 4 → M ↦
    ∃ i, i < v 0 ∧ v 0 = y ![i, v 1, v 2, v 3]) (by show_definable [hy.comp]) ![z, s, e] c
  have hz'' (n : ℕ) : (n : M) ∈ z' ↔ ∃ i, n = m i := by
    refine (hz' n).trans ⟨?_, ?_⟩
    · rintro ⟨-, i, hi, h⟩
      obtain ⟨i, rfl⟩ := eq_nat_of_le_nat (show i ≤ (n : M) from hi.le)
      exact ⟨i, by exact_mod_cast (show (n : M) = Y i from h).trans (hm i)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨hc _, i, show (i : M) < m i by exact_mod_cast him i, (hm i).symm⟩
  refine ⟨z', t, fun n ↦ ⟨m n, him n, (hz'' _).mpr ⟨n, rfl⟩⟩, fun n hn ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := (hz'' n).mp hn
    exact hmz i
  · refine ⟨(Finset.range (j + 1)).sup m, fun n hn hnz ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (hz'' n).mp hnz
    have hji : j < i := by
      by_contra h
      exact hn.not_ge (Finset.le_sup (Finset.mem_range.mpr (by omega)))
    exact (hms i j hji).trans ((ht j).trans (and_iff_right (hc j))).symm

/-- The ultrafilter `D` on `ℕ` is not principal, and for every element `s` of `M`, read as the code
of the sequence of the sets `{m | ⟪j, m⟫ ∈ s}`, the set of all standard `j` for which this set
belongs to `D` is coded in `M`. -/
structure IsCodedUltrafilter (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (D : Ultrafilter ℕ) :
    Prop where
  eventually_lt (n : ℕ) : ∀ᶠ m in D, n < m
  exists_code (s : M) :
    ∃ t : M, ∀ j : ℕ, (j : M) ∈ t ↔ ∀ᶠ m : ℕ in D, ⟪(j : M), (m : M)⟫ ∈ s

/-- If the standard numbers form a strong cut of the countable model `M`, then there is an
ultrafilter on `ℕ` whose restriction to every coded sequence of sets is coded. -/
theorem exists_isCodedUltrafilter [Countable M] (hS : IsStrong M) :
    ∃ D : Ultrafilter ℕ, IsCodedUltrafilter M D := by
  have : Nonempty M := ⟨0⟩
  obtain ⟨en, hen⟩ := exists_surjective_nat M
  obtain ⟨c, hc, -⟩ := hS.exists_bound (F := fun v : Fin 1 → M ↦ v 0) (.proj 0) ![]
  obtain ⟨z₀, hz₀⟩ := DefPred.exists_code (M := M) (P := fun _ : Fin 1 → M ↦ (0 : M) = 0)
    (by show_definable) ![] c
  let I := {z : M // ∀ n : ℕ, ∃ m > n, (m : M) ∈ z}
  have step (z : I) (n : ℕ) : ∃ z' : I, (∀ m : ℕ, (m : M) ∈ z'.1 → (m : M) ∈ z.1) ∧ ∃ t : M,
      ∀ j : ℕ, ∃ N : ℕ, ∀ m > N, (m : M) ∈ z'.1 → (⟪(j : M), (m : M)⟫ ∈ en n ↔ (j : M) ∈ t) := by
    obtain ⟨z', t, h₁, h₂, h₃⟩ := exists_cohesive hS z.1 (en n) z.2
    exact ⟨⟨z', h₁⟩, h₂, t, h₃⟩
  choose next hsub t ht using step
  let Z (n : ℕ) : I :=
    Nat.rec ⟨z₀, fun n ↦ ⟨n + 1, by simp, (hz₀ _).mpr ⟨hc _, rfl⟩⟩⟩ (fun n z ↦ next z n) n
  let S (n : ℕ) : Set ℕ := {m | n < m ∧ (m : M) ∈ (Z n).1}
  have hS' : Antitone S := antitone_nat_of_succ_le fun n m hm ↦
    ⟨(Nat.lt_succ_self n).trans hm.1, hsub _ _ m hm.2⟩
  let F : Filter ℕ := ⨅ n, Filter.principal (S n)
  have hF : F.NeBot := Filter.iInf_neBot_of_directed
    (fun i j ↦ ⟨max i j, Filter.principal_mono.mpr (hS' (le_max_left i j)),
      Filter.principal_mono.mpr (hS' (le_max_right i j))⟩) fun n ↦ by
        obtain ⟨m, hm, hmz⟩ := (Z n).2 n
        exact Filter.principal_neBot_iff.mpr ⟨m, hm, hmz⟩
  have hD (n : ℕ) : ∀ᶠ m in (Ultrafilter.of F : Filter ℕ), m ∈ S n :=
    Ultrafilter.of_le F (Filter.mem_iInf_of_mem n (Filter.mem_principal_self _))
  refine ⟨Ultrafilter.of F, fun n ↦ (hD n).mono fun m hm ↦ hm.1, fun s ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hen s
  refine ⟨t (Z n) n, fun j ↦ ?_⟩
  obtain ⟨N, hN⟩ := ht (Z n) n j
  refine Iff.trans ?_ (Filter.eventually_congr (((hD (n + 1)).and (hD N)).mono
    fun m hm ↦ (hN m hm.2.1 hm.1.2).symm))
  exact Filter.eventually_const.symm

end P0034
