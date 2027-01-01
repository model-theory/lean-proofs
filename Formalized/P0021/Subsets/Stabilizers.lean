module

public import Formalized.P0021.Subsets.Correspondences
public import Mathlib.Order.Filter.Cofinite
import Formalized.Common.SortOver

/-!
# Almost stabilizers of subsets of the square of a group

Let `V` be a commutative group and `X` a subset of `V × V`. The *almost stabilizer* of `X`
(`P0021.Correspondence.stab`) consists of the elements `h` of `V × V` such that for almost all `x`
the multiplications by `h` and by its inverse map all points of `X` over `x` to points of `X`. It is
a subgroup of `V × V`.

Now let `E` be a subset of `V × V` that contains a subgroup `Q`, and suppose that `E` does not
contain `N + 1` disjoint infinite sets of the form
`{p ∈ E | q₀ * p ∈ E, …, qᵢ₋₁ * p ∈ E, qᵢ * p ∉ E}` with `qᵢ ∈ Q`. Then there are `N` elements `qᵢ`
of `Q` such that `Q` is contained in the almost stabilizer of the intersection of `E` and the
sets `qᵢ⁻¹ * E` (`P0021.Correspondence.exists_le_stab`). So the almost stabilizers of these
intersections form one family with finitely many parameters.

If the fibres of `X` over the first coordinate have at most `N` elements and infinitely many of them
are not empty, then the almost stabilizer of `X` has at most `N` values at `1`
(`P0021.Correspondence.encard_stab_le`).
-/

@[expose] public section

open Set Filter

universe u

namespace P0021.Correspondence

variable {V : Type u} [CommGroup V] {X E : Set (V × V)} {N : ℕ}

/-- The almost stabilizer of `X`: the elements `h` of `V × V` such that for almost all `x` the
multiplications by `h` and by its inverse map the points of `X` over `x` to points of `X`. -/
def stab (X : Set (V × V)) : Subgroup (V × V) where
  carrier := {h | ∀ᶠ x in cofinite, ∀ y, (x, y) ∈ X → h * (x, y) ∈ X ∧ h⁻¹ * (x, y) ∈ X}
  mul_mem' := by
    intro h h' hh hh'
    filter_upwards [hh, hh', (mul_right_injective h'.1).tendsto_cofinite.eventually hh,
      (mul_right_injective h⁻¹.1).tendsto_cofinite.eventually hh'] with x h₁ h₂ h₃ h₄ y hy
    refine ⟨?_, ?_⟩
    · rw [mul_assoc]
      exact (h₃ (h'.2 * y) (h₂ y hy).1).1
    · rw [mul_inv_rev, mul_assoc]
      exact (h₄ (h⁻¹.2 * y) (h₁ y hy).2).2
  one_mem' := by
    change ∀ᶠ x in cofinite, ∀ y, (x, y) ∈ X → 1 * (x, y) ∈ X ∧ 1⁻¹ * (x, y) ∈ X
    simp
  inv_mem' := by
    intro h hh
    change ∀ᶠ x in cofinite, ∀ y, (x, y) ∈ X → h⁻¹ * (x, y) ∈ X ∧ h⁻¹⁻¹ * (x, y) ∈ X
    filter_upwards [hh] with x h₁ y hy
    rw [inv_inv]
    exact (h₁ y hy).symm

theorem mem_stab {h : V × V} :
    h ∈ stab X ↔ ∀ᶠ x in cofinite, ∀ y, (x, y) ∈ X → h * (x, y) ∈ X ∧ h⁻¹ * (x, y) ∈ X := by
  rfl

/-- If the fibres of `X` have at most `N` elements and infinitely many of them are not empty, then
the almost stabilizer of `X` has at most `N` values at `1`. -/
theorem encard_stab_le (hN : ∀ x, {y | (x, y) ∈ X}.encard ≤ N)
    (hX : {x | ∃ y, (x, y) ∈ X}.Infinite) : {y | (1, y) ∈ stab X}.encard ≤ N := by
  by_contra h
  obtain ⟨y, hy, hy'⟩ := Set.encard_gt_iff_exists_fin.1 h
  have h₁ : ∀ᶠ x in cofinite, ∀ i, ∀ z, (x, z) ∈ X → (x, y i * z) ∈ X :=
    eventually_all.2 fun i => (mem_stab.1 (hy' i)).mono fun x hx z hz => by
      simpa using (hx z hz).1
  obtain ⟨x, ⟨z, hz⟩, hx⟩ := ((frequently_cofinite_iff_infinite.2 hX).and_eventually h₁).exists
  exact Set.encard_gt_iff_exists_fin.2 ⟨fun i => y i * z, fun i j hij h => hy i j hij
    (mul_right_cancel h), fun i => hx i z hz⟩ (hN x)

/-- The intersection of `E` and the translates of `E` by the inverses of the elements `q i`. -/
def inter (E : Set (V × V)) (q : Fin N → V × V) : Set (V × V) := {p | p ∈ E ∧ ∀ i, q i * p ∈ E}

theorem inter_subset (E : Set (V × V)) (q : Fin N → V × V) : inter E q ⊆ E := fun _ hp => hp.1

/-- If `E` contains the subgroup `Q` and the elements `q i` belong to `Q`, then the intersection of
the translates of `E` contains `Q`. -/
theorem subset_inter {Q : Subgroup (V × V)} (hQ : (Q : Set (V × V)) ⊆ E) {q : Fin N → V × V}
    (hq : ∀ i, q i ∈ Q) : (Q : Set (V × V)) ⊆ inter E q := fun _ hp =>
  ⟨hQ hp, fun i => hQ (Q.mul_mem (hq i) hp)⟩

/-- **A minimal intersection of translates.** Suppose that `E` does not contain `N + 1` disjoint
infinite sets of the form `{p ∈ E | q₀ * p ∈ E, …, qᵢ₋₁ * p ∈ E, qᵢ * p ∉ E}` with `qᵢ ∈ Q`. Then
`Q` is contained in the almost stabilizer of an intersection of `E` and `N` translates of `E` by
elements of `Q`. -/
theorem exists_le_stab (Q : Subgroup (V × V))
    (hE : ¬ ∃ u : ℕ → V × V, (∀ i, u i ∈ Q) ∧
      ∀ i ≤ N, {p | p ∈ E ∧ (∀ j < i, u j * p ∈ E) ∧ u i * p ∉ E}.Infinite) :
    ∃ q : Fin N → V × V, (∀ i, q i ∈ Q) ∧ Q ≤ stab (inter E q) := by
  classical
  -- a longest sequence with this property
  let P (k : ℕ) : Prop := ∃ u : ℕ → V × V, (∀ i, u i ∈ Q) ∧
    ∀ i < k, {p | p ∈ E ∧ (∀ j < i, u j * p ∈ E) ∧ u i * p ∉ E}.Infinite
  obtain ⟨k, hk, ⟨u, huQ, hu⟩, hk'⟩ : ∃ k ≤ N, P k ∧ ¬ P (k + 1) := by
    by_contra! h
    have h₁ : ∀ k ≤ N + 1, P k := fun k => by
      induction k with
      | zero =>
        exact fun _ => ⟨fun _ => 1, fun _ => Q.one_mem, fun i hi => (Nat.not_lt_zero i hi).elim⟩
      | succ k ih => exact fun hk => h k (Nat.le_of_succ_le_succ hk) (ih (Nat.le_of_succ_le hk))
    obtain ⟨u, hu, hu'⟩ := h₁ (N + 1) le_rfl
    exact hE ⟨u, hu, fun i hi => hu' i (Nat.lt_succ_of_le hi)⟩
  -- the drops after this sequence are finite
  have hfin : ∀ q ∈ Q, {p | p ∈ E ∧ (∀ j < k, u j * p ∈ E) ∧ q * p ∉ E}.Finite := by
    intro q hq
    by_contra hinf
    refine hk' ⟨Function.update u k q, fun i => ?_, fun i hi => ?_⟩
    · rcases eq_or_ne i k with rfl | hik
      · simpa using hq
      · simpa [hik] using huQ i
    · have h₁ : ∀ j < i, Function.update u k q j = u j := fun j hj =>
        Function.update_of_ne (by lia) _ _
      rcases eq_or_ne i k with rfl | hik
      · rw [Function.update_self]
        refine Set.Infinite.mono ?_ hinf
        rintro p ⟨h₂, h₃, h₄⟩
        exact ⟨h₂, fun j hj => by rw [h₁ j hj]; exact h₃ j hj, h₄⟩
      · rw [Function.update_of_ne hik]
        refine (hu i (by lia)).mono ?_
        rintro p ⟨h₂, h₃, h₄⟩
        exact ⟨h₂, fun j hj => by rw [h₁ j hj]; exact h₃ j hj, h₄⟩
  let q (i : Fin N) : V × V := if (i : ℕ) < k then u i else 1
  have hq {p : V × V} : p ∈ inter E q ↔ p ∈ E ∧ ∀ j < k, u j * p ∈ E := by
    refine and_congr_right fun hp => ⟨fun h j hj => ?_, fun h i => ?_⟩
    · simpa [q, hj] using h ⟨j, hj.trans_le hk⟩
    · by_cases hi : (i : ℕ) < k
      · simpa [q, hi] using h i hi
      · simpa [q, hi] using hp
  refine ⟨q, fun i => ?_, fun g hg => ?_⟩
  · by_cases hi : (i : ℕ) < k
    · simpa [q, hi] using huQ i
    · simp [q, hi]
  -- almost no points of the intersection leave it if we multiply with an element of `Q`
  have key : ∀ g ∈ Q, ∀ᶠ x in cofinite, ∀ y, (x, y) ∈ inter E q → g * (x, y) ∈ inter E q := by
    intro g hg
    have h₁ : ((⋃ j ∈ Finset.range k, {p | p ∈ E ∧ (∀ j < k, u j * p ∈ E) ∧ (u j * g) * p ∉ E}) ∪
        {p | p ∈ E ∧ (∀ j < k, u j * p ∈ E) ∧ g * p ∉ E}).Finite :=
      ((Finset.range k).finite_toSet.biUnion fun j _ => hfin _ (Q.mul_mem (huQ j) hg)).union
        (hfin g hg)
    filter_upwards [(h₁.image Prod.fst).compl_mem_cofinite] with x hx y hy
    have hy' := hq.1 hy
    refine hq.2 ⟨?_, fun j hj => ?_⟩
    · by_contra h₂
      exact hx ⟨(x, y), .inr ⟨hy'.1, hy'.2, h₂⟩, rfl⟩
    · by_contra h₂
      rw [← mul_assoc] at h₂
      exact hx ⟨(x, y), .inl (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hj))
        ⟨hy'.1, hy'.2, h₂⟩), rfl⟩
  exact mem_stab.2 (((key g hg).and (key g⁻¹ (Q.inv_mem hg))).mono fun x hx y hy =>
    ⟨hx.1 y hy, hx.2 y hy⟩)

end P0021.Correspondence
