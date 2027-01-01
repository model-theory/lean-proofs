module

public import Formalized.P0027.OneBranch
public import Formalized.P0027.TreeMaps
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Nat.Nth

/-!
# P0027: covering the sparse values of a name

This file contains the *covering lemma* `P0027.exists_cover`. Let `R` be an arithmetically closed
family, let `G` be a name in `R`, let `e ∈ R` be an infinite set with `0 ∈ e`, and let `j` be a
number. Then there are a tree map `φ` in `R` and a set `B ∈ R` that is sparse along `e` such that
the following holds for every branch `x`: if the value of `G` at the branch `hat φ x` is `j`-sparse
along `e`, then it is contained in `B`.

For the proof, let `E 0 < E 1 < ⋯` be the elements of `e`. For `m > 0` let `φ m` be a child of
`φ (par m)` that is not smaller than `E m`, and let `H m = G (φ m)`. Then `H m` and `H (par m)` have
the same elements below `E m`. It follows that for every branch `x` and every `n` there is an
`m ≤ n` such that the value of `H` at `x` has the same elements below `E n` as `H m`
(`P0027.exists_trace`). So there are only `n + 1` possibilities for the part of the value below
`E n`. Let `B` be the union of all sets `{v ∈ H m | E n ≤ v < E (n + 1)}` with `m ≤ n + 1` that have
at most `(E n + 2) ^ j` elements (`P0027.coverSet`). Then `B` has at most
`(n + 2) * (E n + 2) ^ j ≤ (E n + 2) ^ (j + 1)` elements between `E n` and `E (n + 1)`.
-/

@[expose] public section

open Set

namespace P0027

/-! ### Enumerations -/

section

variable {R : Set (Set ℕ)} [PrimrecClosed R]

/-- The increasing enumeration of a set in `R` belongs to `R`. -/
theorem inF_nth {e : Set ℕ} (he : e ∈ R) : InF R (Nat.nth (· ∈ e)) := by
  let g : List ℕ → ℕ := fun s => sInf {y | y ∈ e ∧ ∀ i, i < s.length → s.getD i 0 < y}
  have hg : InF R g :=
    InF.least (C := fun (s : List ℕ) y => y ∈ e ∧ ∀ i, i < s.length → s.getD i 0 < y) (by belongs)
  have h : ∀ m, g (hist g m) = Nat.nth (· ∈ e) m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rw [Nat.nth_eq_sInf]
      refine congrArg sInf (Set.ext fun y => and_congr_right fun _ => ?_)
      rw [hist_length]
      exact forall₂_congr fun i hi => by rw [hist_getD g hi, ih i hi]
  exact funext h ▸ InF.recursion hg

/-- An infinite set in `R` that contains `0` is the range of a strictly increasing function in `R`
with the value `0` at `0`. -/
theorem exists_enum {e : Set ℕ} (he : e ∈ R) (hinf : e.Infinite) (h0 : 0 ∈ e) :
    ∃ E : ℕ → ℕ, InF R E ∧ E 0 = 0 ∧ StrictMono E ∧ range E = e :=
  ⟨Nat.nth (· ∈ e), inF_nth he, Nat.nth_zero_of_zero h0, Nat.nth_strictMono hinf,
    Nat.range_nth_of_infinite hinf⟩

end

/-- Every number lies in one of the intervals between the values of a strictly increasing
function. -/
theorem exists_le_lt {E : ℕ → ℕ} (hE : StrictMono E) (h0 : E 0 = 0) (v : ℕ) :
    ∃ n, E n ≤ v ∧ v < E (n + 1) := by
  classical
  have hex : ∃ k, v < E k := ⟨v + 1, (Nat.lt_succ_self v).trans_le hE.le_apply⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := Nat.find_spec hex
    rw [h, h0] at this
    exact Nat.not_lt_zero _ this
  exact ⟨n, not_lt.1 (Nat.find_min hex (by omega)), hn ▸ Nat.find_spec hex⟩

/-! ### The covering set -/

/-- A set has at most `N` elements if and only if all its elements belong to a list of length at
most `N`. -/
theorem encard_le_iff_exists_list {S : Set ℕ} {N : ℕ} :
    S.encard ≤ (N : ℕ∞) ↔ ∃ l : List ℕ, l.length ≤ N ∧ ∀ v ∈ S, v ∈ l := by
  classical
  constructor
  · intro h
    have hfin : S.Finite := finite_of_encard_le_coe h
    refine ⟨hfin.toFinset.toList, ?_, fun v hv => by simpa using hv⟩
    rw [Finset.length_toList]
    rw [hfin.encard_eq_coe_toFinset_card] at h
    exact_mod_cast h
  · rintro ⟨l, hl, h⟩
    have : S ⊆ (l.toFinset : Set ℕ) := fun v hv => by simpa using h v hv
    refine (encard_le_encard this).trans ?_
    rw [encard_coe_eq_coe_finsetCard]
    exact_mod_cast (List.toFinset_card_le l).trans hl

/-- The set `H m` has at most `(E n + 2) ^ j` elements `v` with `E n ≤ v < E (n + 1)`. -/
def Few (E : ℕ → ℕ) (H : ℕ → Set ℕ) (j n m : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ (E n + 2) ^ j ∧ ∀ v, v ∈ H m → E n ≤ v → v < E (n + 1) → v ∈ l

/-- The union of all sets `{v ∈ H m | E n ≤ v < E (n + 1)}` with `m ≤ n + 1` that have at most
`(E n + 2) ^ j` elements. -/
def coverSet (E : ℕ → ℕ) (H : ℕ → Set ℕ) (j : ℕ) : Set ℕ :=
  {v | ∃ n, E n ≤ v ∧ v < E (n + 1) ∧ ∃ m, m ≤ n + 1 ∧ v ∈ H m ∧ Few E H j n m}

/-- If `E` and `H` belong to `R`, then so does the covering set. -/
theorem coverSet_mem {R : Set (Set ℕ)} [PrimrecClosed R] {E : ℕ → ℕ} (hE : InF R E)
    {H : ℕ → Set ℕ} (hH : InS R H) (j : ℕ) : coverSet E H j ∈ R := by
  have h : In R fun p : ℕ × ℕ => Few E H j p.1 p.2 := by
    unfold Few
    belongs
  refine in_mem.1 ?_
  simp only [coverSet, mem_ofPred_eq]
  belongs

/-- The covering set is `(j + 1)`-sparse along the range of `E`. -/
theorem isSparseWith_coverSet {E : ℕ → ℕ} (hE : StrictMono E) (H : ℕ → Set ℕ) (j : ℕ) :
    IsSparseWith (j + 1) (range E) (coverSet E H j) := by
  classical
  refine (isSparseWith_range hE).2 fun n => encard_le_iff_exists_list.2 ?_
  let l (m : ℕ) : List ℕ := if h : Few E H j n m then h.choose else []
  have hl1 (m : ℕ) : (l m).length ≤ (E n + 2) ^ j := by
    simp only [l]; split_ifs with h
    · exact h.choose_spec.1
    · exact Nat.zero_le _
  refine ⟨(List.range (n + 2)).flatMap l, ?_, ?_⟩
  · have h1 : ((List.range (n + 2)).flatMap l).length ≤ (n + 2) * (E n + 2) ^ j := by
      rw [List.length_flatMap]
      refine (List.sum_le_length_nsmul _ ((E n + 2) ^ j) ?_).trans (by simp)
      intro k hk
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hk
      exact hl1 m
    refine h1.trans ?_
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hE.le_apply 2)
  · rintro v ⟨⟨n', h1, h2, m, hm, hv, hsm⟩, h3, h4⟩
    obtain rfl : n' = n := by
      have h5 := hE.lt_iff_lt.1 (h1.trans_lt h4)
      have h6 := hE.lt_iff_lt.1 (h3.trans_lt h2)
      omega
    refine List.mem_flatMap.2 ⟨m, List.mem_range.2 (by omega), ?_⟩
    simp only [l, hsm, dite_true]
    exact hsm.choose_spec.2 v hv h1 h2

/-! ### The covering lemma -/

/-- Let `H` be a name such that `H m` and `H (par m)` have the same elements below `E m`, for all
`m > 0`. Then for every branch `x` and every `n` there is an `m ≤ n` such that the value of `H` at
`x` has the same elements below `E n` as `H m`. -/
theorem exists_trace {E : ℕ → ℕ} (hE : StrictMono E) {H : ℕ → Set ℕ} (hH : IsName H)
    (hcov : ∀ m, 0 < m → ∀ v < E m, (v ∈ H m ↔ v ∈ H (par m))) {x : Set ℕ} (hx : IsBranch x)
    (n : ℕ) : ∃ m ≤ n, ∀ v < E n, (v ∈ val H x ↔ v ∈ H m) := by
  -- the largest element of `x` that is at most `n`
  obtain ⟨m, ⟨hm, hmn⟩, hmax⟩ := ((finite_le_nat n).inter_of_right x).exists_maximalFor id _
    ⟨0, hx.zero, Nat.zero_le n⟩
  refine ⟨m, hmn, fun v hv => ?_⟩
  have aux {p : ℕ} (hp : Below m p) : p ∈ x → (v ∈ H p ↔ v ∈ H m) := by
    induction hp with
    | refl => exact fun _ => Iff.rfl
    | @step p hp0 hb ih =>
      intro hpx
      have hnp : n < p := by
        by_contra! hpn
        have := hmax ⟨hpx, hpn⟩ (hb.le.trans (par_lt hp0).le)
        exact absurd (hb.le.trans_lt (par_lt hp0)) (not_lt.2 this)
      exact (hcov p hp0 v (hv.trans (hE hnp))).trans (ih (hx.par_mem p hpx hp0))
  obtain ⟨p, hp, hpv⟩ := hx.exists_gt (max v m)
  exact (mem_val hH hx hp ((le_max_left _ _).trans_lt hpv)).trans
    (aux (hx.chain m hm p hp ((le_max_right _ _).trans hpv.le)) hp)

/-- **The covering lemma.** Let `G` be a name in `R`, let `e ∈ R` be an infinite set with `0 ∈ e`,
and let `j` be a number. Then there are a tree map `φ` in `R` and a set `B ∈ R` that is sparse along
`e` such that for every branch `x` the value of `G` at the branch `hat φ x` is contained in `B`, if
it is `j`-sparse along `e`. -/
theorem exists_cover {R : Set (Set ℕ)} [PrimrecClosed R] {G : ℕ → Set ℕ} (hG : G ∈ Names R)
    {e : Set ℕ} (he : e ∈ R) (hinf : e.Infinite) (h0 : 0 ∈ e) (j : ℕ) :
    ∃ φ ∈ TreeMaps R, ∃ B ∈ R, IsSparse e B ∧
      ∀ x, IsBranch x → IsSparseWith j e (val G (hat φ x)) → val G (hat φ x) ⊆ B := by
  obtain ⟨E, hER, hE0, hE, rfl⟩ := exists_enum he hinf h0
  obtain ⟨φ, hφ, -, h⟩ := exists_treeMap (R := R)
    (C := fun s y => par y = s.getD (par s.length) 0 ∧ 0 < y ∧ E s.length ≤ y) (by belongs) 0
    (fun s _ => by
      obtain ⟨y, h1, h2, h3⟩ := exists_child (s.getD (par s.length) 0) (E s.length)
      exact ⟨y, h3, h2, h1.le⟩)
    (fun s y _ ⟨h1, h2, h3⟩ => ⟨y, h2, h1, hE.le_apply.trans h3, .refl _⟩)
  have key (m : ℕ) (hm : 0 < m) : 0 < φ m ∧ par (φ m) = φ (par m) ∧ E m ≤ φ m := by
    obtain ⟨s, hs, hsi, h1, h2, h3⟩ := h m hm
    rw [hs] at h1 h3
    exact ⟨h2, by rw [h1, hsi _ (par_lt hm)], h3⟩
  have hcov (m : ℕ) (hm : 0 < m) (v : ℕ) (hv : v < E m) :
      v ∈ G (φ m) ↔ v ∈ G (φ (par m)) := by
    obtain ⟨h1, h2, h3⟩ := key m hm
    rw [hG.1 _ h1 v (hv.trans_le h3), h2]
  have hH : InS R fun m => G (φ m) := by
    have := hφ.2
    unfold InS
    belongs
  refine ⟨φ, hφ, coverSet E (fun m => G (φ m)) j, coverSet_mem hER hH j,
    ⟨j + 1, isSparseWith_coverSet hE _ j⟩, fun x hx hs => ?_⟩
  rw [← val_comp hG.1 hφ.1 hx] at hs ⊢
  intro v hv
  obtain ⟨n, hv1, hv2⟩ := exists_le_lt hE hE0 v
  obtain ⟨m, hm, htr⟩ := exists_trace hE (hG.1.comp hφ.1) hcov hx (n + 1)
  refine ⟨n, hv1, hv2, m, hm, (htr v hv2).1 hv, ?_⟩
  obtain ⟨l, hl, hl'⟩ := encard_le_iff_exists_list.1 ((isSparseWith_range hE).1 hs n)
  exact ⟨l, hl, fun w hw h1 h2 => hl' w ⟨(htr w h2).2 hw, h1, h2⟩⟩

end P0027
