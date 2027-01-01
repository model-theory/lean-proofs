module

public import Formalized.P0158.Monomials
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# From few pairs to few traces

Let `R` be a relation between a linearly ordered set `X` and a set `Y`. For finite sets `S ⊆ X`
and `T ⊆ Y` such that the elements of `T` have different traces on `S`, let `members R S T` be the
family `P0158.basic` of subsets of `S` for the relation `R` between `S` and `T`. It has as many
elements as `T`.

Suppose that no set with more than `d` elements is shattered, and that for a number `0 < ξ < 1`
and a constant `C` the family `members R S T` always contains at most `C * |S| ^ (2 - ξ)` pairs.
Then `|T| ≤ C' * |S| ^ (1 / ξ)` for a constant `C'` (`P0158.exists_card_le_rpow`). So few pairs
in these families give few traces.

The proof bounds the number of the members with `k` elements by induction on `k`. Some element `a`
of `S` belongs to few pairs. A member with `k` elements that contains `a` consists of `a` and a
member with `k - 1` elements inside the small set of the neighbours of `a`, and the other members
are members for `S` without `a`.
-/

@[expose] public section

open Finset

namespace P0158

variable {X Y : Type*} [LinearOrder X] (R : X → Y → Prop)

/-- The elements of `T` have different traces on `S`. -/
def DistinctOn (S : Finset X) (T : Finset Y) : Prop :=
  ∀ w ∈ T, ∀ w' ∈ T, (∀ a ∈ S, R a w ↔ R a w') → w = w'

/-- The family `P0158.basic` for the relation `R` between `S` and the finite set `T`. -/
noncomputable def members (S : Finset X) (T : Finset Y) : Finset (Finset X) :=
  basic (fun (a : X) (w : T) => R a w.1) S

/-- The number of the members with `k` elements. -/
noncomputable def cnt (k : ℕ) (S : Finset X) (T : Finset Y) : ℕ :=
  ((members R S T).filter fun B => B.card = k).card

variable {R} {S S' B B' : Finset X} {T T' : Finset Y}

theorem subset_of_mem_members (hB : B ∈ members R S T) : B ⊆ S := (mem_basic.1 hB).1

theorem card_members (h : DistinctOn R S T) : (members R S T).card = T.card := by
  rw [members, card_basic fun w w' hw => Subtype.ext (h w.1 w.2 w'.1 w'.2 hw), Fintype.card_coe]

theorem subset_mem_members (hB : B ∈ members R S T) (h : B' ⊆ B) : B' ∈ members R S T :=
  subset_mem_basic hB h

theorem exists_trace_eq_of_mem_members (hB : B ∈ members R S T) {D : Finset X} (hD : D ⊆ B) :
    ∃ w ∈ T, ∀ a ∈ B, R a w ↔ a ∈ D := by
  obtain ⟨w, hw⟩ := exists_trace_eq hB hD
  exact ⟨w.1, w.2, hw⟩

/-- Locality: a member for `S` and `T` that is contained in `S' ⊆ S` is a member for `S'` and
every set `T'` that represents all traces of elements of `T` on `S'`. -/
theorem mem_members_of_subset (hS : S' ⊆ S)
    (hrep : ∀ w ∈ T, ∃ w' ∈ T', ∀ a ∈ S', R a w ↔ R a w') (hB : B ∈ members R S T)
    (hBS : B ⊆ S') : B ∈ members R S' T' := by
  choose f hf hf' using hrep
  exact mem_basic_of_map hS (fun w : T => (⟨f w.1 w.2, hf w.1 w.2⟩ : T'))
    (fun w a ha => hf' w.1 w.2 a ha) hB hBS

omit [LinearOrder X] in
/-- Every finite set `T` contains a set of representatives of the traces on `S`. -/
theorem exists_representatives (R : X → Y → Prop) (S : Finset X) (T : Finset Y) :
    ∃ T' ⊆ T, DistinctOn R S T' ∧ ∀ w ∈ T, ∃ w' ∈ T', ∀ a ∈ S, R a w ↔ R a w' := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, fun w hw => absurd hw (notMem_empty w),
      fun w hw => absurd hw (notMem_empty w)⟩
  | insert w T _ ih =>
    obtain ⟨T', hT', hd, hrep⟩ := ih
    by_cases h : ∃ w' ∈ T', ∀ a ∈ S, R a w ↔ R a w'
    · refine ⟨T', hT'.trans (subset_insert w T), hd, fun v hv => ?_⟩
      rcases mem_insert.1 hv with rfl | hv
      · exact h
      · exact hrep v hv
    · refine ⟨insert w T', insert_subset_insert w hT', fun v hv v' hv' hvv' => ?_, fun v hv => ?_⟩
      · rcases mem_insert.1 hv with hvw | hvT
        · rcases mem_insert.1 hv' with hvw' | hvT'
          · exact hvw.trans hvw'.symm
          · exact absurd ⟨v', hvT', fun a ha => hvw ▸ hvv' a ha⟩ h
        · rcases mem_insert.1 hv' with hvw' | hvT'
          · exact absurd ⟨v, hvT, fun a ha => hvw' ▸ (hvv' a ha).symm⟩ h
          · exact hd v hvT v' hvT' hvv'
      · rcases mem_insert.1 hv with rfl | hv
        · exact ⟨v, mem_insert_self v T', fun a _ => Iff.rfl⟩
        · obtain ⟨w', hw', h'⟩ := hrep v hv
          exact ⟨w', mem_insert_of_mem hw', h'⟩

/-! ### Neighbours -/

variable (R) in
open Classical in
/-- The neighbours of `a`: the elements `x ≠ a` of `S` such that the pair `{a, x}` is a member. -/
noncomputable def nbr (a : X) (S : Finset X) (T : Finset Y) : Finset X :=
  (S.erase a).filter fun x => {a, x} ∈ members R S T

theorem nbr_subset (a : X) : nbr R a S T ⊆ S := by
  classical
  exact (filter_subset _ _).trans (erase_subset _ _)

/-- Some element of a nonempty set `S` has at most `2 * cnt 2 / |S|` neighbours. -/
theorem exists_card_nbr_mul_le (hS : S.Nonempty) :
    ∃ a ∈ S, (nbr R a S T).card * S.card ≤ 2 * cnt R 2 S T := by
  classical
  obtain ⟨a, ha, hmin⟩ := exists_min_image S (fun a => (nbr R a S T).card) hS
  refine ⟨a, ha, ?_⟩
  let pairs := (members R S T).filter fun B => B.card = 2
  have h1 : ∀ x ∈ S, (nbr R x S T).card ≤ (pairs.bipartiteAbove (fun x B => x ∈ B) x).card := by
    intro x _
    refine card_le_card_of_injOn (fun y => {x, y}) (fun y hy => ?_) fun y hy y' hy' h => ?_
    · obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      have hne : x ≠ y := (ne_of_mem_erase hy1).symm
      exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨hy2, card_pair hne⟩, mem_insert_self _ _⟩)
    · have hne : y ≠ x := ne_of_mem_erase (mem_filter.1 hy).1
      have hne' : y' ≠ x := ne_of_mem_erase (mem_filter.1 hy').1
      have h2 : y ∈ ({x, y'} : Finset X) := by
        have : y ∈ ({x, y} : Finset X) := by simp
        exact (show ({x, y} : Finset X) = {x, y'} from h) ▸ this
      rcases mem_insert.1 h2 with h2 | h2
      · exact absurd h2 hne
      · exact mem_singleton.1 h2
  have h2 : ∀ B ∈ pairs, (S.bipartiteBelow (fun x B => x ∈ B) B).card = 2 := by
    intro B hB
    obtain ⟨hB1, hB2⟩ := mem_filter.1 hB
    have : S.bipartiteBelow (fun x B => x ∈ B) B = B := by
      ext x
      simp only [bipartiteBelow, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨subset_of_mem_members hB1 h, h⟩⟩
    rw [this, hB2]
  calc (nbr R a S T).card * S.card = S.card • (nbr R a S T).card := by rw [smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ S, (nbr R x S T).card := card_nsmul_le_sum _ _ _ hmin
    _ ≤ ∑ x ∈ S, (pairs.bipartiteAbove (fun x B => x ∈ B) x).card := sum_le_sum h1
    _ = ∑ B ∈ pairs, (S.bipartiteBelow (fun x B => x ∈ B) B).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ = ∑ B ∈ pairs, 2 := sum_congr rfl h2
    _ = 2 * cnt R 2 S T := by rw [sum_const, smul_eq_mul, mul_comm, cnt]

/-- The members with `k + 1` elements that contain `a` come from members with `k` elements inside
the set of the neighbours of `a`. -/
theorem card_filter_mem_le {k : ℕ} (a : X)
    (hrep : ∀ w ∈ T, ∃ w' ∈ T', ∀ x ∈ nbr R a S T, R x w ↔ R x w') :
    ((members R S T).filter fun B => B.card = k + 1 ∧ a ∈ B).card ≤ cnt R k (nbr R a S T) T' := by
  classical
  refine card_le_card_of_injOn (fun B => B.erase a) (fun B hB => ?_) fun B hB B' hB' h => ?_
  · obtain ⟨hB1, hB2, hB3⟩ := mem_filter.1 hB
    simp only [coe_filter, Set.mem_ofPred_eq]
    refine ⟨mem_members_of_subset (nbr_subset a) hrep (subset_mem_members hB1 (erase_subset a B))
      fun x hx => ?_, by rw [card_erase_of_mem hB3, hB2, Nat.add_sub_cancel]⟩
    refine mem_filter.2 ⟨mem_erase.2 ⟨ne_of_mem_erase hx, subset_of_mem_members hB1
      (mem_of_mem_erase hx)⟩, subset_mem_members hB1 fun y hy => ?_⟩
    rcases mem_insert.1 hy with rfl | hy
    · exact hB3
    · exact (mem_singleton.1 hy) ▸ mem_of_mem_erase hx
  · have h1 := (mem_filter.1 hB).2.2
    have h2 := (mem_filter.1 hB').2.2
    rw [← insert_erase h1, ← insert_erase h2]
    exact congrArg (insert a) h

/-- The members that do not contain `a` are members for `S` without `a`. -/
theorem card_filter_notMem_le {k : ℕ} (a : X)
    (hrep : ∀ w ∈ T, ∃ w' ∈ T', ∀ x ∈ S.erase a, R x w ↔ R x w') :
    ((members R S T).filter fun B => B.card = k ∧ a ∉ B).card ≤ cnt R k (S.erase a) T' := by
  classical
  refine card_le_card fun B hB => ?_
  obtain ⟨hB1, hB2, hB3⟩ := mem_filter.1 hB
  refine mem_filter.2 ⟨mem_members_of_subset (erase_subset a S) hrep hB1 fun x hx => ?_, hB2⟩
  exact mem_erase.2 ⟨fun h => hB3 (h ▸ hx), subset_of_mem_members hB1 hx⟩

/-! ### The induction -/

theorem cnt_succ_empty (k : ℕ) (T : Finset Y) : cnt R (k + 1) ∅ T = 0 := by
  classical
  rw [cnt, card_eq_zero, filter_eq_empty_iff]
  intro B hB hcard
  rw [subset_empty.1 (subset_of_mem_members hB), card_empty] at hcard
  exact absurd hcard (Nat.succ_ne_zero k).symm

/-- **The step of the induction.** A bound for the number of the members with `k` elements gives
a bound for the number of the members with `k + 1` elements. -/
theorem cnt_succ_le {ξ C K e : ℝ} (hξ1 : ξ < 1) (hC : 0 ≤ C) (hK : 0 ≤ K) (he : 0 ≤ e) {k : ℕ}
    (hpairs : ∀ S T, DistinctOn R S T → (cnt R 2 S T : ℝ) ≤ C * (S.card : ℝ) ^ (2 - ξ))
    (hk : ∀ S T, DistinctOn R S T → (cnt R k S T : ℝ) ≤ K * (S.card : ℝ) ^ e) :
    ∀ S T, DistinctOn R S T →
      (cnt R (k + 1) S T : ℝ) ≤ K * (2 * C) ^ e * (S.card : ℝ) ^ (1 + (1 - ξ) * e) := by
  classical
  have hγ : 0 ≤ (1 - ξ) * e := mul_nonneg (by linarith) he
  have hK₂ : 0 ≤ K * (2 * C) ^ e := mul_nonneg hK (Real.rpow_nonneg (by linarith) _)
  have main : ∀ s : ℕ, ∀ S T, S.card = s → DistinctOn R S T →
      (cnt R (k + 1) S T : ℝ) ≤ K * (2 * C) ^ e * s * (s : ℝ) ^ ((1 - ξ) * e) := by
    intro s
    induction s with
    | zero =>
      intro S T hS _
      rw [card_eq_zero.1 hS, cnt_succ_empty]
      simp
    | succ s ih =>
      intro S T hS hd
      have hne : S.Nonempty := card_pos.1 (hS ▸ Nat.succ_pos s)
      obtain ⟨a, ha, hnbr⟩ := exists_card_nbr_mul_le (R := R) (T := T) hne
      obtain ⟨T₁, -, hd₁, hrep₁⟩ := exists_representatives R (nbr R a S T) T
      obtain ⟨T₂, -, hd₂, hrep₂⟩ := exists_representatives R (S.erase a) T
      have hs1 : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
      -- the number of the neighbours of `a`
      have hn : ((nbr R a S T).card : ℝ) ≤ 2 * C * ((s + 1 : ℕ) : ℝ) ^ (1 - ξ) := by
        have h1 : ((nbr R a S T).card : ℝ) * ((s + 1 : ℕ) : ℝ) ≤ 2 * (cnt R 2 S T : ℝ) := by
          rw [← hS]
          exact_mod_cast hnbr
        have h2 := hpairs S T hd
        rw [hS, show (2 : ℝ) - ξ = (1 - ξ) + 1 by ring, Real.rpow_add_one hs1.ne'] at h2
        refine le_of_mul_le_mul_right ?_ hs1
        linarith
      have hb1 : (cnt R k (nbr R a S T) T₁ : ℝ) ≤
          K * (2 * C) ^ e * ((s + 1 : ℕ) : ℝ) ^ ((1 - ξ) * e) := by
        refine (hk _ _ hd₁).trans ?_
        rw [mul_assoc, Real.rpow_mul hs1.le, ← Real.mul_rpow (by linarith)
          (Real.rpow_nonneg hs1.le _)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hn he) hK
      have hb2 : (cnt R (k + 1) (S.erase a) T₂ : ℝ) ≤
          K * (2 * C) ^ e * s * ((s + 1 : ℕ) : ℝ) ^ ((1 - ξ) * e) := by
        refine (ih _ _ (by rw [card_erase_of_mem ha, hS, Nat.add_sub_cancel]) hd₂).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hγ)
          (mul_nonneg hK₂ (Nat.cast_nonneg _))
        exact_mod_cast Nat.le_succ s
      have hsplit : cnt R (k + 1) S T =
          ((members R S T).filter fun B => B.card = k + 1 ∧ a ∈ B).card +
          ((members R S T).filter fun B => B.card = k + 1 ∧ a ∉ B).card := by
        rw [cnt, ← card_filter_add_card_filter_not (fun B => a ∈ B), filter_filter, filter_filter]
      have h1 := card_filter_mem_le (k := k) a hrep₁
      have h2 := card_filter_notMem_le (k := k + 1) a hrep₂
      have h3 : (cnt R (k + 1) S T : ℝ) ≤
          (cnt R k (nbr R a S T) T₁ : ℝ) + (cnt R (k + 1) (S.erase a) T₂ : ℝ) := by
        rw [hsplit]
        exact_mod_cast Nat.add_le_add h1 h2
      refine h3.trans ((add_le_add hb1 hb2).trans (le_of_eq ?_))
      push_cast
      ring
  intro S T hd
  have := main S.card S T rfl hd
  rwa [mul_assoc, ← Real.rpow_one_add' (Nat.cast_nonneg _) (by linarith)] at this

/-- For every `k ≥ 1` the number of the members with `k` elements is at most `K * |S| ^ e` with
an exponent `e < 1 / ξ`. -/
theorem exists_cnt_le {ξ C : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hC : 0 ≤ C)
    (hpairs : ∀ S T, DistinctOn R S T → (cnt R 2 S T : ℝ) ≤ C * (S.card : ℝ) ^ (2 - ξ))
    (k : ℕ) (hk : 1 ≤ k) : ∃ K e : ℝ, 0 ≤ K ∧ 1 ≤ e ∧ e < 1 / ξ ∧
      ∀ S T, DistinctOn R S T → (cnt R k S T : ℝ) ≤ K * (S.card : ℝ) ^ e := by
  classical
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨1, 1, zero_le_one, le_rfl, by rw [lt_div_iff₀ hξ0]; linarith, fun S T _ => ?_⟩
    rw [one_mul, Real.rpow_one]
    have : cnt R 1 S T ≤ S.card := by
      rw [cnt]
      refine (card_le_card fun B hB => ?_).trans (card_image_le (s := S) (f := fun a => {a}))
      obtain ⟨hB1, hB2⟩ := mem_filter.1 hB
      obtain ⟨a, rfl⟩ := card_eq_one.1 hB2
      exact mem_image.2 ⟨a, subset_of_mem_members hB1 (mem_singleton_self a), rfl⟩
    exact_mod_cast this
  | succ k _ ih =>
    obtain ⟨K, e, hK, he1, he, h⟩ := ih
    refine ⟨K * (2 * C) ^ e, 1 + (1 - ξ) * e, mul_nonneg hK (Real.rpow_nonneg (by linarith) _),
      ?_, ?_, cnt_succ_le hξ1 hC hK (by linarith) hpairs h⟩
    · have : 0 ≤ (1 - ξ) * e := mul_nonneg (by linarith) (by linarith)
      linarith
    · have h1 : (1 - ξ) * e < (1 - ξ) * (1 / ξ) := mul_lt_mul_of_pos_left he (by linarith)
      have h2 : 1 + (1 - ξ) * (1 / ξ) = 1 / ξ := by
        field_simp
        ring
      linarith

/-- **Few pairs give few traces.** Let `0 < ξ < 1`. Suppose that no set with more than `d`
elements is shattered by the relation `R`, and that the number of the pairs among the members is
at most `C * |S| ^ (2 - ξ)` for all finite sets `S` and `T` such that the elements of `T` have
different traces on `S`. Then there is a constant `C'` such that `|T| ≤ C' * |S| ^ (1 / ξ)` for
all such sets with `S ≠ ∅`. -/
theorem exists_card_le_rpow {ξ C : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hC : 0 ≤ C) (d : ℕ)
    (hd : ∀ B : Finset X, (∀ D ⊆ B, ∃ w, ∀ a ∈ B, R a w ↔ a ∈ D) → B.card ≤ d)
    (hpairs : ∀ S T, DistinctOn R S T → (cnt R 2 S T : ℝ) ≤ C * (S.card : ℝ) ^ (2 - ξ)) :
    ∃ C' : ℝ, ∀ (S : Finset X) (T : Finset Y), S.Nonempty → DistinctOn R S T →
      (T.card : ℝ) ≤ C' * (S.card : ℝ) ^ (1 / ξ) := by
  classical
  choose K e hK he1 he hKe using exists_cnt_le hξ0 hξ1 hC hpairs
  refine ⟨∑ k ∈ range (d + 1), if h : 1 ≤ k then K k h else 1, fun S T hS hdist => ?_⟩
  have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hcard : T.card = ∑ k ∈ range (d + 1), cnt R k S T := by
    rw [← card_members hdist]
    refine card_eq_sum_card_fiberwise fun B hB => mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le ?_))
    refine hd B fun D hD => ?_
    obtain ⟨w, -, hw⟩ := exists_trace_eq_of_mem_members hB hD
    exact ⟨w, hw⟩
  rw [hcard, sum_mul]
  push_cast
  refine sum_le_sum fun k _ => ?_
  by_cases hk : 1 ≤ k
  · rw [dite_eq_left hk]
    refine (hKe k hk S T hdist).trans (mul_le_mul_of_nonneg_left ?_ (hK k hk))
    exact Real.rpow_le_rpow_of_exponent_le hS1 (he k hk).le
  · rw [dite_eq_right hk, one_mul]
    have hk0 : k = 0 := by omega
    subst hk0
    have h1 : cnt R 0 S T ≤ 1 := by
      rw [cnt]
      refine (card_le_card fun B hB => ?_).trans (card_singleton (∅ : Finset X)).le
      exact mem_singleton.2 (card_eq_zero.1 (mem_filter.1 hB).2)
    exact (Nat.cast_le.2 h1).trans (by
      simpa using Real.one_le_rpow hS1 (one_div_pos.2 hξ0).le)

end P0158
