module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Basic.Countable.Basic

/-!
# P0086: orthogonal bases of normed vector spaces over a valued field

Let `K` be a field with a valuation `v`, and let `E` be a vector space over `K` with a norm `ν`,
that is, `ν (x + y) ≤ max (ν x) (ν y)` and `ν (c • x) = v c * ν x`. A finite family `e` of nonzero
vectors is *orthogonal* if `ν (∑ cᵢ • eᵢ)` is the maximum of the values `v cᵢ * ν eᵢ`.

* `IsNorm.exists_isOrthogonal`: a finite-dimensional space has an orthogonal basis if best
  approximations exist.
* `IsNorm.exists_forall_le_of_countable`: best approximations exist if `K` is countably spherically
  complete and the norm has only countably many values.
* `IsNorm.exists_isOrthogonal_of_le_span`: a subspace of a space with an orthogonal basis has an
  orthogonal basis.
-/

@[expose] public section

open Module

namespace P0086.Tame

variable {K E Γ₀ ι : Type*} [Field K] [AddCommGroup E] [Module K E]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {ν : E → Γ₀}

/-- An ultrametric norm on a vector space over a valued field, with values in the same group. -/
structure IsNorm (v : Valuation K Γ₀) (ν : E → Γ₀) : Prop where
  eq_zero (x : E) : ν x = 0 → x = 0
  smul (c : K) (x : E) : ν (c • x) = v c * ν x
  add_le (x y : E) : ν (x + y) ≤ max (ν x) (ν y)

variable (v ν) in
/-- Orthogonal families of nonzero vectors. -/
def IsOrthogonal [Fintype ι] (e : ι → E) : Prop :=
  (∀ i, e i ≠ 0) ∧ ∀ (c : ι → K) (i : ι), v (c i) * ν (e i) ≤ ν (∑ j, c j • e j)

namespace IsNorm

theorem map_zero (h : IsNorm v ν) : ν 0 = 0 := by
  have h1 := h.smul 0 0
  rwa [zero_smul, _root_.map_zero, zero_mul] at h1

theorem ne_zero (h : IsNorm v ν) {x : E} (hx : x ≠ 0) : ν x ≠ 0 := fun h0 => hx (h.eq_zero x h0)

theorem map_neg (h : IsNorm v ν) (x : E) : ν (-x) = ν x := by
  have h1 := h.smul (-1) x
  rwa [neg_smul, one_smul, Valuation.map_neg, _root_.map_one, one_mul] at h1

theorem sub_le (h : IsNorm v ν) (x y : E) : ν (x - y) ≤ max (ν x) (ν y) := by
  rw [sub_eq_add_neg, ← h.map_neg y]
  exact h.add_le _ _

theorem sum_le (h : IsNorm v ν) {s : Finset ι} {f : ι → E} {r : Γ₀} (hr : ∀ i ∈ s, ν (f i) ≤ r) :
    ν (∑ i ∈ s, f i) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, h.map_zero]
    exact zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h.add_le _ _).trans (max_le (hr a (Finset.mem_insert_self a s))
      (ih fun i hi => hr i (Finset.mem_insert_of_mem hi)))

/-- The value of a combination of an orthogonal family is at most `r` if and only if the values of
all its terms are at most `r`. -/
theorem sum_smul_le_iff [Fintype ι] (h : IsNorm v ν) {e : ι → E} (he : IsOrthogonal v ν e)
    (c : ι → K) {r : Γ₀} : ν (∑ i, c i • e i) ≤ r ↔ ∀ i, v (c i) * ν (e i) ≤ r :=
  ⟨fun h1 i => (he.2 c i).trans h1, fun h1 => h.sum_le fun i _ => (h.smul _ _).trans_le (h1 i)⟩

end IsNorm

theorem IsOrthogonal.linearIndependent [Fintype ι] (h : IsNorm v ν) {e : ι → E}
    (he : IsOrthogonal v ν e) : LinearIndependent K e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h1 := he.2 c i
  rw [hc, h.map_zero, nonpos_iff_eq_zero, mul_eq_zero, or_iff_left (h.ne_zero (he.1 i))] at h1
  exact (map_eq_zero v).1 h1

/-- A subfamily of an orthogonal family is orthogonal. -/
theorem IsOrthogonal.comp [Fintype ι] {ι' : Type*} [Fintype ι'] {e : ι → E}
    (he : IsOrthogonal v ν e) {g : ι' → ι} (hg : Function.Injective g) :
    IsOrthogonal v ν (e ∘ g) := by
  refine ⟨fun i => he.1 _, fun c i => ?_⟩
  have h1 := he.2 (Function.extend g c 0) (g i)
  rw [hg.extend_apply] at h1
  refine h1.trans_eq (congrArg ν ?_)
  symm
  refine Fintype.sum_of_injective g hg _ _ (fun j hj => ?_) fun j => ?_
  · rw [Function.extend_apply' _ _ _ hj, Pi.zero_apply, zero_smul]
  · rw [hg.extend_apply]
    rfl

/-- An orthogonal family can be extended by a vector that has `0` as a best approximation in the
span of the family. -/
theorem IsOrthogonal.snoc (h : IsNorm v ν) {k : ℕ} {e : Fin k → E} (he : IsOrthogonal v ν e)
    {y : E} (hy0 : y ≠ 0) (hy : ∀ x ∈ Submodule.span K (Set.range e), ν y ≤ ν (y - x)) :
    IsOrthogonal v ν (Fin.snoc e y : Fin (k + 1) → E) := by
  refine ⟨fun i => ?_, fun c i => ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · rwa [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      exact he.1 j
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  set z := ∑ j : Fin k, c j.castSucc • e j with hz
  have hzmem : z ∈ Submodule.span K (Set.range e) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- the term with `y`
  have h1 : v (c (Fin.last k)) * ν y ≤ ν (z + c (Fin.last k) • y) := by
    by_cases hc : c (Fin.last k) = 0
    · rw [hc, _root_.map_zero, zero_mul]
      exact zero_le
    · have h2 : z + c (Fin.last k) • y =
          c (Fin.last k) • (y - -((c (Fin.last k))⁻¹ • z)) := by
        rw [sub_neg_eq_add, smul_add, smul_inv_smul₀ hc, add_comm]
      rw [h2, h.smul]
      exact mul_le_mul_right (hy _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ hzmem))) _
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using h1
  · simp only [Fin.snoc_castSucc]
    refine (he.2 (fun j => c j.castSucc) j).trans ?_
    have h2 := h.sub_le (z + c (Fin.last k) • y) (c (Fin.last k) • y)
    rw [add_sub_cancel_right, h.smul, max_eq_left h1] at h2
    exact h2

/-- **Orthogonal bases.** A finite-dimensional subspace has an orthogonal basis if its vectors have
best approximations in the spans of the orthogonal families. -/
theorem IsNorm.exists_isOrthogonal (h : IsNorm v ν) (Z : Submodule K E) [FiniteDimensional K Z]
    (hbest : ∀ (k : ℕ) (e : Fin k → E), (∀ i, e i ∈ Z) → IsOrthogonal v ν e → ∀ y ∈ Z,
      ∃ x ∈ Submodule.span K (Set.range e), ∀ x' ∈ Submodule.span K (Set.range e),
        ν (y - x) ≤ ν (y - x')) :
    ∃ e : Fin (finrank K Z) → E, (∀ i, e i ∈ Z) ∧ IsOrthogonal v ν e := by
  have key : ∀ k ≤ finrank K Z, ∃ e : Fin k → E, (∀ i, e i ∈ Z) ∧ IsOrthogonal v ν e := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨e, heZ, he⟩ := ih (Nat.le_of_succ_le hk)
      have hle : Submodule.span K (Set.range e) ≤ Z :=
        Submodule.span_le.2 (Set.range_subset_iff.2 heZ)
      obtain ⟨y, hyZ, hy⟩ : ∃ y ∈ Z, y ∉ Submodule.span K (Set.range e) := by
        by_contra! h1
        have h2 : Submodule.span K (Set.range e) = Z := le_antisymm hle h1
        have h3 := finrank_range_le_card (R := K) e
        rw [Set.finrank, h2, Fintype.card_fin] at h3
        omega
      obtain ⟨x, hx, hmin⟩ := hbest k e heZ he y hyZ
      refine ⟨Fin.snoc e (y - x), fun i => ?_, he.snoc h ?_ fun x' hx' => ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]
          exact Z.sub_mem hyZ (hle hx)
        · rw [Fin.snoc_castSucc]
          exact heZ j
      · intro h0
        exact hy (sub_eq_zero.1 h0 ▸ hx)
      · rw [sub_sub]
        exact hmin _ (Submodule.add_mem _ hx hx')
  exact key _ le_rfl

/-- **Best approximations over a countably spherically complete field**, if the norm has only
countably many values. -/
theorem IsNorm.exists_forall_le_of_countable [Fintype ι] (h : IsNorm v ν)
    (hK : ∀ (a : ℕ → K) (r : ℕ → Γ₀), (∀ n m, n ≤ m → v (a n - a m) ≤ r n) →
      ∃ c, ∀ n, v (c - a n) ≤ r n) {e : ι → E} (he : IsOrthogonal v ν e) (y : E)
    (hy : {r | ∃ x ∈ Submodule.span K (Set.range e), ν (y - x) = r}.Countable) :
    ∃ x ∈ Submodule.span K (Set.range e), ∀ x' ∈ Submodule.span K (Set.range e),
      ν (y - x) ≤ ν (y - x') := by
  classical
  obtain ⟨g, hg⟩ := hy.exists_eq_range ⟨_, 0, Submodule.zero_mem _, rfl⟩
  have hg' (n : ℕ) : ∃ x ∈ Submodule.span K (Set.range e), ν (y - x) = g n := by
    have h1 : g n ∈ {r | ∃ x ∈ Submodule.span K (Set.range e), ν (y - x) = r} := hg ▸ ⟨n, rfl⟩
    exact h1
  choose z hzmem hz using hg'
  -- a sequence of better and better approximations
  let x : ℕ → E := fun n => Nat.rec (z 0)
    (fun n x => if ν (y - z (n + 1)) ≤ ν (y - x) then z (n + 1) else x) n
  have hx (n : ℕ) : x (n + 1) = if ν (y - z (n + 1)) ≤ ν (y - x n) then z (n + 1) else x n := rfl
  have hxmem (n : ℕ) : x n ∈ Submodule.span K (Set.range e) := by
    induction n with
    | zero => exact hzmem 0
    | succ n ih =>
      rw [hx]
      split_ifs
      · exact hzmem _
      · exact ih
  have hanti : Antitone fun n => ν (y - x n) := antitone_nat_of_succ_le fun n => by
    rw [hx]
    split_ifs with h1
    · exact h1
    · exact le_rfl
  have hle (n : ℕ) : ν (y - x n) ≤ g n := by
    cases n with
    | zero => exact (hz 0).le
    | succ n =>
      rw [hx, ← hz]
      split_ifs with h1
      · exact le_rfl
      · exact (not_le.1 h1).le
  -- the limits of the coordinates
  have hcoord (n : ℕ) : ∃ c : ι → K, ∑ i, c i • e i = x n :=
    (Submodule.mem_span_range_iff_exists_fun K).1 (hxmem n)
  choose a ha using hcoord
  have hlim (i : ι) : ∃ c, ∀ n, v (c - a n i) ≤ ν (y - x n) / ν (e i) := by
    refine hK (fun n => a n i) _ fun n m hnm => ?_
    rw [le_div_iff₀ (pos_iff_ne_zero.2 (h.ne_zero (he.1 i)))]
    have h1 := he.2 (fun i => a n i - a m i) i
    refine h1.trans ?_
    have h2 : ∑ i, (a n i - a m i) • e i = (y - x m) - (y - x n) := by
      simp only [sub_smul, Finset.sum_sub_distrib, ha]
      abel
    rw [h2]
    exact (h.sub_le _ _).trans (max_le (hanti hnm) le_rfl)
  choose c hc using hlim
  refine ⟨∑ i, c i • e i, Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), fun x' hx' => ?_⟩
  have h1 (n : ℕ) : ν (y - ∑ i, c i • e i) ≤ ν (y - x n) := by
    have h2 : y - ∑ i, c i • e i = (y - x n) - ∑ i, (c i - a n i) • e i := by
      simp only [sub_smul, Finset.sum_sub_distrib, ha]
      abel
    rw [h2]
    refine (h.sub_le _ _).trans (max_le le_rfl ((h.sum_smul_le_iff he _).2 fun i => ?_))
    exact (le_div_iff₀ (pos_iff_ne_zero.2 (h.ne_zero (he.1 i)))).1 (hc i n)
  obtain ⟨n, hn⟩ : ν (y - x') ∈ Set.range g := hg ▸ ⟨x', hx', rfl⟩
  rw [← hn]
  exact (h1 n).trans (hle n)

/-- **Subspaces.** A subspace of a space with a finite orthogonal basis has an orthogonal basis. -/
theorem IsNorm.exists_isOrthogonal_of_le_span (h : IsNorm v ν) {n : ℕ} {e : Fin n → E}
    (he : IsOrthogonal v ν e) (Z : Submodule K E) (hZ : Z ≤ Submodule.span K (Set.range e)) :
    ∃ (k : ℕ) (f : Fin k → E), IsOrthogonal v ν f ∧ Submodule.span K (Set.range f) = Z := by
  induction n generalizing Z with
  | zero =>
    refine ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun _ i => i.elim0⟩, ?_⟩
    rw [Set.range_eq_empty, Submodule.span_empty] at hZ ⊢
    exact (le_bot_iff.1 hZ).symm
  | succ n ih =>
    by_cases hbot : Z = ⊥
    · exact ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun _ i => i.elim0⟩, by
        rw [Set.range_eq_empty, Submodule.span_empty, hbot]⟩
    obtain ⟨x, hxZ, hx0⟩ := Z.ne_bot_iff.1 hbot
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hZ hxZ)
    -- a coordinate with the greatest value
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun i => v (c i) * ν (e i))
      ⟨0, Finset.mem_univ _⟩
    have hxi : ν x = v (c i) * ν (e i) := by
      refine le_antisymm ?_ (hc ▸ he.2 c i)
      rw [← hc]
      exact (h.sum_smul_le_iff he c).2 fun j => hi j (Finset.mem_univ j)
    have hci : c i ≠ 0 := by
      intro h0
      rw [h0, _root_.map_zero, zero_mul] at hxi
      exact h.ne_zero hx0 hxi
    -- the vectors whose coordinate at `i` is `0`
    let e' : Fin n → E := fun j => e (i.succAbove j)
    have hsum (d : Fin (n + 1) → K) :
        ∑ j, d j • e j = d i • e i + ∑ j, d (i.succAbove j) • e' j := Fin.sum_univ_succAbove _ i
    have he' : IsOrthogonal v ν e' := by
      refine ⟨fun j => he.1 _, fun d j => ?_⟩
      have h1 := he.2 (i.insertNth 0 d) (i.succAbove j)
      rw [hsum] at h1
      simpa using h1
    let Z' : Submodule K E := Z ⊓ Submodule.span K (Set.range e')
    obtain ⟨k, f, hf, hfZ⟩ := ih he' Z' inf_le_right
    refine ⟨k + 1, Fin.snoc f x, hf.snoc h hx0 fun z hz => ?_, le_antisymm ?_ fun z hz => ?_⟩
    · rw [hfZ] at hz
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hz.2
      have h1 : x - z = ∑ j, (c - i.insertNth (0 : K) d : Fin (n + 1) → K) j • e j := by
        simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hc]
        rw [hsum (i.insertNth (0 : K) d)]
        simp [hd]
      have h2 := he.2 (c - i.insertNth (0 : K) d) i
      rw [← h1] at h2
      rw [hxi]
      simpa using h2
    · rw [Submodule.span_le, Set.range_subset_iff]
      refine fun j => Fin.lastCases ?_ (fun j => ?_) j
      · rwa [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
        exact (hfZ ▸ Submodule.subset_span ⟨j, rfl⟩ : f j ∈ Z').1
    · obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hZ hz)
      have hle : Submodule.span K (Set.range f) ≤
          Submodule.span K (Set.range (Fin.snoc f x : Fin (k + 1) → E)) := by
        refine Submodule.span_mono (Set.range_subset_iff.2 fun j => ⟨j.castSucc, ?_⟩)
        rw [Fin.snoc_castSucc]
      have hxmem : x ∈ Submodule.span K (Set.range (Fin.snoc f x : Fin (k + 1) → E)) :=
        Submodule.subset_span ⟨Fin.last k, by rw [Fin.snoc_last]⟩
      have h1 : z - (d i / c i) • x ∈ Z' := by
        refine ⟨Z.sub_mem hz (Z.smul_mem _ hxZ), ?_⟩
        have h2 : z - (d i / c i) • x =
            ∑ j, (d (i.succAbove j) - d i / c i * c (i.succAbove j)) • e' j := by
          rw [← hd, ← hc, hsum d, hsum c]
          simp only [sub_smul, Finset.sum_sub_distrib, smul_add, smul_smul, Finset.smul_sum,
            div_mul_cancel₀ _ hci]
          abel
        rw [h2]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [← sub_add_cancel z ((d i / c i) • x)]
      exact Submodule.add_mem _ (hle (hfZ ▸ h1)) (Submodule.smul_mem _ _ hxmem)

end P0086.Tame
