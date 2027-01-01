module

public import Formalized.P0111.PathCost

/-!
# P0111: the graph of the points determines the lines

Let `S` be a rich structure. An automorphism of the graph of its points does not mention the lines,
but it preserves them: it extends to a unique automorphism of `S`.

* `P0111.Str.IsGraphAut.exists_line_iff`: the image of the set of the points on a line is the set of
  the points on a line of the same level.
* `P0111.Rich.exists_autFix_of_isGraphAut`: every automorphism of the graph of the points extends to
  an automorphism of `S`.
* `P0111.Rich.eq_of_eq_on_points`: an automorphism of `S` is determined by its values on the points.

For the proof one shows that flags with the levels `1, …, q` and `m` are preserved, by induction on
`m - q`; the case `q = m - 1` is `P0111.Str.IsGraphAut.exists_flag_iff`. Consider two flags `E₁`,
`E₂` with the levels `1, …, q + 1` and `m` that differ only in the line of level `q + 1`. If their
images had different lines of level `m`, then one could put a long path of new points alternately on
`E₁` and `E₂`, whose edges are cheap because of the common line of level `m`. In the image these
edges are more expensive, and the path would contradict the strength of a finite set
(`P0111.Str.Good.path_le`).
-/

@[expose] public section

namespace P0111

open Finset Str

variable {S : Str ℕ} {g : Equiv.Perm ℕ}

/-! ### Two flags with a common line of level `m` -/

theorem levels_mono {q q' m : ℕ} (h : q ≤ q') : levels q m ⊆ levels q' m :=
  insert_subset_insert m (Icc_subset_Icc_right h)

theorem levels_succ (q : ℕ) : levels q (q + 1) = Icc 1 (q + 1) := by
  ext i
  simp only [levels, mem_insert, mem_Icc]
  omega

section Lines

variable {Ω : Type*} {S : Str Ω} [DecidableEq Ω]

open scoped Classical in
/-- The lines in `X` through `x` that do not belong to the set `F`. -/
noncomputable def Str.others (S : Str Ω) (X F : Finset Ω) (x : Ω) : Finset Ω :=
  {l ∈ X | S.I x l ∧ l ∉ F}

theorem Str.mem_others {X F : Finset Ω} {x l : Ω} :
    l ∈ S.others X F x ↔ l ∈ X ∧ S.I x l ∧ l ∉ F := by simp [Str.others]

/-- The load is the sum of the prices for the given lines and for the others. -/
theorem Str.load_eq_add_others {X F : Finset Ω} {x : Ω} (hF : F ⊆ X) (hx : ∀ l ∈ F, S.I x l) :
    S.load X x = ∑ l ∈ F, c (S.lev l) + ∑ l ∈ S.others X F x, c (S.lev l) := by
  have h₁ : Disjoint F (S.others X F x) :=
    disjoint_left.2 fun l hl hl' => (Str.mem_others.1 hl').2.2 hl
  have h₂ : F ∪ S.others X F x ⊆ X := union_subset hF fun l hl => (Str.mem_others.1 hl).1
  rw [← sum_union h₁, load, ← sum_subset h₂ fun l hl hl' => inc_eq_zero fun h => hl' ?_]
  · refine sum_congr rfl fun l hl => inc_eq ?_
    exact (mem_union.1 hl).elim (hx l) fun h => (Str.mem_others.1 h).2.1
  · by_cases hlF : l ∈ F
    exacts [mem_union_left _ hlF, mem_union_right _ (Str.mem_others.2 ⟨hl, h, hlF⟩)]

omit [DecidableEq Ω] in
/-- An upper bound for the support: it is enough to have a set that contains all common lines. -/
theorem Str.support_le_sum {X T : Finset Ω} {x y : Ω}
    (h : ∀ l ∈ X, S.I x l → S.I y l → l ∈ T) : S.support X x y ≤ ∑ l ∈ T, ε (S.lev l) := by
  classical
  rw [support_eq]
  refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => (ε_pos _).le
  obtain ⟨h₁, h₂, h₃⟩ := mem_filter.1 hl
  exact h l h₁ h₂ h₃

/-- Let `X` be a closed set, and let `v 0, …, v (n - 1)` be a path of new points such that no point
of `X` is adjacent to two of them. Then every line outside `X ∪ {v 0, …, v (n - 1)}` carries only
few edges. -/
theorem Str.light_path {X : Finset Ω} (hX : S.ClosedIn Set.univ (X : Set Ω)) {v : ℕ → Ω}
    {A : ℕ → Finset Ω} {n : ℕ} (hdisj : ∀ k k', k ≠ k' → Disjoint (A k) (A k'))
    (hadj : ∀ k < n, ∀ y ∈ X, S.R (v k) y ↔ y ∈ A k)
    (hpath : ∀ k < n, ∀ j < n, S.R (v k) (v j) ↔ j + 1 = k ∨ k + 1 = j) :
    S.Light Set.univ (X ∪ (range n).image v) := by
  classical
  intro l _ hl
  rw [mem_union, not_or] at hl
  have hlX := (closedIn_coe_iff.1 hX).2.1 l (Set.mem_univ l) hl.1
  have hN := N_pos (S.lev l)
  set P := S.ptsOn (X ∪ (range n).image v) l with hP
  have h₁ : S.pairsOn (X ∪ (range n).image v) l = ∑ x ∈ P, #{y ∈ P | S.R x y} := by
    rw [pairsOn, card_filter, sum_product]
    exact sum_congr rfl fun x _ => (card_filter _ _).symm
  have h₂ : ∀ x ∈ P, #{y ∈ P | S.R x y} ≤ 2 * N (S.lev l) := fun x hx => by
    obtain ⟨hx, hxl⟩ := mem_ptsOn.1 hx
    -- the neighbours in `X` and the new neighbours
    suffices h : ∃ Q : Finset Ω, #Q ≤ 2 ∧ ∀ y ∈ P, S.R x y → y ∈ S.ptsOn X l ∪ Q by
      obtain ⟨Q, hQ, h⟩ := h
      have h₃ := card_le_card fun y (hy : y ∈ {y ∈ P | S.R x y}) =>
        h y (mem_filter.1 hy).1 (mem_filter.1 hy).2
      have h₄ := card_union_le (S.ptsOn X l) Q
      omega
    have hmem : ∀ y ∈ P, y ∈ X → y ∈ S.ptsOn X l := fun y hy hyX =>
      mem_ptsOn.2 ⟨hyX, (mem_ptsOn.1 hy).2⟩
    obtain hxX | hx := mem_union.1 hx
    · by_cases h : ∃ k < n, x ∈ A k
      · obtain ⟨k, hk, hxk⟩ := h
        refine ⟨{v k}, by simp, fun y hy hxy => ?_⟩
        obtain hyX | hy' := mem_union.1 (mem_ptsOn.1 hy).1
        · exact mem_union_left _ (hmem y hy hyX)
        · obtain ⟨j, hj, rfl⟩ := mem_image.1 hy'
          have hj := mem_range.1 hj
          have hxj := (hadj j hj x hxX).1 (S.R_symm hxy)
          obtain rfl : j = k := by
            by_contra hne
            exact disjoint_left.1 (hdisj j k hne) hxj hxk
          exact mem_union_right _ (mem_singleton_self _)
      · refine ⟨∅, by simp, fun y hy hxy => ?_⟩
        obtain hyX | hy' := mem_union.1 (mem_ptsOn.1 hy).1
        · exact mem_union_left _ (hmem y hy hyX)
        · obtain ⟨j, hj, rfl⟩ := mem_image.1 hy'
          have hj := mem_range.1 hj
          exact absurd ⟨j, hj, (hadj j hj x hxX).1 (S.R_symm hxy)⟩ h
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
      have hk := mem_range.1 hk
      refine ⟨{v (k - 1), v (k + 1)}, card_le_two, fun y hy hxy => ?_⟩
      obtain hyX | hy' := mem_union.1 (mem_ptsOn.1 hy).1
      · exact mem_union_left _ (hmem y hy hyX)
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hy'
        have hj := mem_range.1 hj
        refine mem_union_right _ (mem_insert.2 ?_)
        obtain h | h := (hpath k hk j hj).1 hxy
        · exact .inl (by rw [show k - 1 = j by omega])
        · exact .inr (by rw [mem_singleton, h])
  rw [h₁]
  refine (sum_le_card_nsmul P _ _ h₂).trans ?_
  rw [smul_eq_mul, mul_comm]

/-- **The path is too expensive.** Let `X` be a finite strong set that contains the lines of the
flags `D 0, D 1, …` with the levels `1, …, q + 1` and `m`, and suppose that only lines of level at
most `q` belong to two consecutive flags. Let `v 0, …, v (n - 1)` be a path of new points, where
`v k` lies on the flag `D k`, and suppose that the lines in `X` through a neighbour of `v k` in `X`
belong to the flag `D (k + 1)`. Then the number of the edges is bounded. -/
theorem Str.Good.path_le (hV : S.Good Set.univ) {q m n : ℕ} (hqm : q + 1 < m) {X : Finset Ω}
    (hX : S.StrongIn Set.univ (X : Set Ω)) {D : ℕ → ℕ → Ω}
    (hD : ∀ k, S.IsFlag (levels (q + 1) m) (D k)) (hDX : ∀ k, ∀ i ∈ levels (q + 1) m, D k i ∈ X)
    (hDD : ∀ k, ∀ i ∈ levels (q + 1) m, D k i = D (k + 1) i → i ≤ q) {v : ℕ → Ω}
    {A : ℕ → Finset Ω} (hinj : ∀ j < n, ∀ k < n, v j = v k → j = k) (hvX : ∀ k < n, v k ∉ X)
    (hvD : ∀ k < n, S.OnFlag (levels (q + 1) m) (D k) (v k)) (hA : ∀ k < n, A k ⊆ X)
    (hdisj : ∀ k k', k ≠ k' → Disjoint (A k) (A k'))
    (hadj : ∀ k < n, ∀ y ∈ X, S.R (v k) y ↔ y ∈ A k)
    (hpath : ∀ k < n, ∀ j < n, S.R (v k) (v j) ↔ j + 1 = k ∨ k + 1 = j)
    (hAD : ∀ k < n, ∀ y ∈ A k, ∀ l ∈ X, S.I y l → l ∈ (levels (q + 1) m).image (D (k + 1)))
    (hcard : ∀ k < n, (#(A k) : ℝ) + 2 ≤ N (q + 2)) (hn : 0 < n) :
    (∑ k ∈ range n, (#(A k) : ℝ) + (n - 1)) * θ (q + 1) ≤
      n * (a - ∑ i ∈ levels (q + 1) m, c i) := by
  classical
  set I := levels (q + 1) m with hI
  set w := a - ∑ i ∈ I, c i with hw
  obtain ⟨-, -, hwc, -⟩ := levels_estimate hqm
  have hcl := closedIn_coe_iff.1 hX.closed
  set F : ℕ → Finset Ω := fun k => I.image (D k) with hF
  set O : ℕ → Finset Ω := fun k => S.others X (F k) (v k) with hO
  set Λ : ℕ → ℝ := fun k => ∑ l ∈ O k, ε (S.lev l) with hΛ
  set Γ : ℕ → ℝ := fun k => ∑ l ∈ O k, c (S.lev l) with hΓ
  have hFX : ∀ k, F k ⊆ X := fun k l hl => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
    exact hDX k i hi
  have hFv : ∀ k < n, ∀ l ∈ F k, S.I (v k) l := fun k hk l hl => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
    exact (hvD k hk).2 i hi
  have hΛ0 : ∀ k, 0 ≤ Λ k := fun k => sum_nonneg fun l _ => (ε_pos _).le
  -- the loads
  have hload : ∀ k < n, S.load X (v k) = ∑ i ∈ I, c i + Γ k := fun k hk => by
    rw [Str.load_eq_add_others (hFX k) (hFv k hk), (hD k).sum_image]
  have hΓw : ∀ k < n, Γ k ≤ w := fun k hk => by
    have := hcl.2.2 _ (Set.mem_univ _) (hvX k hk)
    rw [hload k hk] at this
    linarith
  have hΛΓ : ∀ k < n, N (q + 2) * Λ k ≤ Γ k := fun k hk => by
    rw [mul_sum]
    refine sum_le_sum fun l hl => ?_
    have h₁ : c (S.lev l) ≤ Γ k :=
      single_le_sum (f := fun l => c (S.lev l)) (fun l _ => (c_pos _).le) hl
    have h₂ : q + 1 < S.lev l := by
      by_contra! h
      have := c_anti h
      linarith [hΓw k hk]
    have h₃ := sq_N_mul_ε_le (show S.lev l ≠ 0 by omega)
    have h₄ : (N (q + 2) : ℝ) ≤ N (S.lev l) := by exact_mod_cast N_mono h₂
    have h₅ : (1 : ℝ) ≤ N (S.lev l) := by exact_mod_cast N_pos _
    have h₆ := ε_pos (S.lev l)
    have h₇ : (N (q + 2) : ℝ) * ε (S.lev l) ≤ (N (S.lev l) : ℝ) ^ 2 * ε (S.lev l) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h₆.le
    nlinarith [mul_pos (pow_pos (zero_lt_one.trans_le h₅) 2) h₆]
  -- the common lines of two consecutive flags
  set T : ℕ → Finset Ω := fun k => (Icc 1 q).image (D k) with hT
  have hsub : Icc 1 q ⊆ I := (Icc_subset_Icc_right (Nat.le_succ q)).trans (subset_insert _ _)
  have hcommon : ∀ k, ∀ l ∈ F k, l ∈ F (k + 1) → l ∈ T k := fun k l hl hl' => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
    obtain ⟨j, hj, e⟩ := mem_image.1 hl'
    obtain rfl : j = i := by rw [← (hD (k + 1) j hj).2, e, (hD k i hi).2]
    have h₁ := hDD k j hi e.symm
    have h₂ := (hD k j hi).1
    exact mem_image_of_mem _ (mem_Icc.2 ⟨by omega, h₁⟩)
  have hTsum : ∀ k, ∑ l ∈ T k, ε (S.lev l) = θ 1 - θ (q + 1) := fun k => by
    rw [((hD k).mono hsub).sum_image, sum_ε]
  have hunion : ∀ P Q : Finset Ω, ∑ l ∈ P ∪ Q, ε (S.lev l) ≤
      ∑ l ∈ P, ε (S.lev l) + ∑ l ∈ Q, ε (S.lev l) := fun P Q => by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun l _ => (ε_pos _).le)
  have hsupp₁ : ∀ k < n, ∀ y ∈ A k, θ (q + 1) - Λ k ≤ θ 1 - S.support X (v k) y := by
    intro k hk y hy
    have h₁ : S.support X (v k) y ≤ ∑ l ∈ T k ∪ O k, ε (S.lev l) :=
      Str.support_le_sum fun l hl hvl hyl => by
        by_cases h : l ∈ F k
        · exact mem_union_left _ (hcommon k l h (hAD k hk y hy l hl hyl))
        · exact mem_union_right _ (Str.mem_others.2 ⟨hl, hvl, h⟩)
    have h₂ := hunion (T k) (O k)
    rw [hTsum] at h₂
    linarith
  have hsupp₂ : ∀ k, k + 1 < n →
      θ (q + 1) - (Λ (k + 1) + Λ k) ≤ θ 1 - S.support X (v (k + 1)) (v k) := by
    intro k hk
    have h₁ : S.support X (v (k + 1)) (v k) ≤
        ∑ l ∈ T k ∪ (O (k + 1) ∪ O k), ε (S.lev l) :=
      Str.support_le_sum fun l hl hvl hyl => by
        by_cases h : l ∈ F (k + 1)
        · by_cases h' : l ∈ F k
          · exact mem_union_left _ (hcommon k l h' h)
          · exact mem_union_right _ (mem_union_right _ (Str.mem_others.2 ⟨hl, hyl, h'⟩))
        · exact mem_union_right _ (mem_union_left _ (Str.mem_others.2 ⟨hl, hvl, h⟩))
    have h₂ := hunion (T k) (O (k + 1) ∪ O k)
    have h₃ := hunion (O (k + 1)) (O k)
    rw [hTsum] at h₂
    linarith
  -- the predimension cannot decrease
  have hδ : S.δ X ≤ S.δ (X ∪ (range n).image v) := by
    obtain ⟨Z₁, hZ₁, hZ₁'⟩ := hV.exists_closed (X ∪ (range n).image v) (Set.subset_univ _)
    obtain ⟨Z, h₁, -, h₂, h₃⟩ := (Str.light_path hX.closed hdisj hadj hpath).exists_closed_le
      hV.sparse_four hZ₁' hZ₁
    have h₄ : cut Z X = X := by
      ext x
      rw [mem_cut, mem_coe]
      exact ⟨And.right, fun hx => ⟨h₁ (mem_union_left _ hx), hx⟩⟩
    have h₅ := hX.δ_cut_le h₂
    rw [h₄] at h₅
    exact h₅.trans h₃
  rw [δ_path hinj hvX (fun k hk => (hvD k hk).1) hA hadj hpath] at hδ
  have h₁ : ∑ k ∈ range n, (a - S.load X (v k) - ∑ y ∈ A k, (θ 1 - S.support X (v k) y)) ≤
      ∑ k ∈ range n, (w - Γ k - #(A k) * (θ (q + 1) - Λ k)) := by
    refine sum_le_sum fun k hk => ?_
    have hk := mem_range.1 hk
    have h₂ : (#(A k) : ℝ) * (θ (q + 1) - Λ k) ≤ ∑ y ∈ A k, (θ 1 - S.support X (v k) y) := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ (hsupp₁ k hk)
    rw [hload k hk]
    linarith
  have h₂ : ∑ k ∈ range (n - 1), (θ (q + 1) - (Λ (k + 1) + Λ k)) ≤
      ∑ k ∈ range (n - 1), (θ 1 - S.support X (v (k + 1)) (v k)) :=
    sum_le_sum fun k hk => hsupp₂ k (by have := mem_range.1 hk; omega)
  have h₃ : ∑ k ∈ range (n - 1), (Λ (k + 1) + Λ k) ≤ 2 * ∑ k ∈ range n, Λ k := by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, sum_add_distrib]
    have h₄ := sum_range_succ Λ n
    have h₅ := sum_range_succ' Λ n
    linarith [hΛ0 0, hΛ0 n]
  have h₄ : ∑ k ∈ range n, ((#(A k) : ℝ) + 2) * Λ k ≤ ∑ k ∈ range n, Γ k :=
    sum_le_sum fun k hk => (mul_le_mul_of_nonneg_right (hcard k (mem_range.1 hk)) (hΛ0 k)).trans
      (hΛΓ k (mem_range.1 hk))
  have h₅ : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, h₅] at h₂
  have h₆ : ∑ k ∈ range n, (w - Γ k - #(A k) * (θ (q + 1) - Λ k)) =
      n * w - ∑ k ∈ range n, Γ k - (∑ k ∈ range n, (#(A k) : ℝ)) * θ (q + 1) +
        ∑ k ∈ range n, #(A k) * Λ k := by
    simp only [mul_sub, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_mul]
    ring
  have h₇ : ∑ k ∈ range n, ((#(A k) : ℝ) + 2) * Λ k =
      ∑ k ∈ range n, #(A k) * Λ k + 2 * ∑ k ∈ range n, Λ k := by
    simp only [add_mul, sum_add_distrib, mul_sum]
  rw [add_mul]
  linarith

end Lines

/-- **Two sequences of flags.** Let `E 0, E 1, …` be flags with the levels `1, …, q + 1` and `m`
that have the lines of the levels `1, …, q` and `m` in common. Let the automorphism `g` of the graph
map the set of the points on `E k` onto the set of the points on `D k`. Then it is impossible that
consecutive flags `D k` and `D (k + 1)` have only lines of levels at most `q` in common. -/
theorem Str.IsGraphAut.false_of_flags (hg : S.IsGraphAut g) (hS : Rich S) {q m : ℕ}
    (hqm : q + 1 < m) {E D : ℕ → ℕ → ℕ} (hE : ∀ k, S.IsFlag (levels (q + 1) m) (E k))
    (hD : ∀ k, S.IsFlag (levels (q + 1) m) (D k)) {B : Finset ℕ}
    (hEB : ∀ k, ∀ i ∈ levels (q + 1) m, E k i ∈ B) (hDB : ∀ k, ∀ i ∈ levels (q + 1) m, D k i ∈ B)
    (hED : ∀ k x, S.OnFlag (levels (q + 1) m) (D k) (g x) ↔ S.OnFlag (levels (q + 1) m) (E k) x)
    {E₀ : ℕ → ℕ} (hE₀ : ∀ k, ∀ i ∈ levels q m, E k i = E₀ i)
    (hDD : ∀ k, ∀ i ∈ levels (q + 1) m, D k i = D (k + 1) i → i ≤ q) : False := by
  set I := levels (q + 1) m with hI
  set I₀ := levels q m with hI₀
  have hsub : I₀ ⊆ I := levels_mono (Nat.le_succ q)
  obtain ⟨hp, h4, -, hwN⟩ := levels_estimate hqm
  rw [← hI] at h4 hwN
  set w := a - ∑ i ∈ I, c i with hw
  set p := θ (q + 1) - ε m with hp'
  have hw0 : 0 < w := by linarith
  have hε := ε_pos m
  have hpI₀ : θ 1 - ∑ i ∈ I₀, ε i = p := price_levels (by omega)
  have hpI : 4 * (θ 1 - ∑ i ∈ I, ε i) ≤ w := by
    have h₁ : ∑ i ∈ I₀, ε i ≤ ∑ i ∈ I, ε i :=
      sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (ε_pos i).le
    linarith
  -- the numbers of the neighbours and the length of the path
  have hr : 1 ≤ w / p := by
    rw [one_le_div hp]
    linarith
  obtain ⟨s, hs₁, hs₂, hs₃⟩ := exists_balanced hr
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * p * θ (q + 1) / (w * ε m))
  rw [div_lt_iff₀ (mul_pos hw0 hε)] at hn
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [Nat.cast_zero, zero_mul] at hn
      have := mul_pos (mul_pos two_pos hp) (θ_pos (q + 1))
      linarith
    · exact h
  -- the points on the image flags
  obtain ⟨X, A, hBX, hXs, hA₁, hA₂, hAX, hAdisj, hA₃⟩ :=
    hS.exists_points_on_flags (L := fun k => D (k + 1)) (fun k => hD (k + 1)) hpI hw0
      (fun k => hDB (k + 1)) s n
  -- the path over the preimage
  set Y := S.hull Set.univ (B ∪ X.image g.symm) with hY
  have hYs := hS.good.strongIn_hull (X := B ∪ X.image g.symm) (Set.subset_univ _)
  have hYsub : B ∪ X.image g.symm ⊆ Y := hS.good.subset_hull (Set.subset_univ _)
  have hE₀f : S.IsFlag I₀ E₀ := ((hE 0).mono hsub).congr (hE₀ 0)
  have hAE : ∀ k, ∀ y ∈ (A k).image g.symm, S.OnFlag I (E (k + 1)) y := fun k y hy => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [← hED, g.apply_symm_apply]
    exact (hA₃ k x hx).1
  let P : PathData S Y :=
    { n := n
      F := fun k => I.image (E k)
      A := fun k => (A k).image g.symm
      D := I₀.image E₀
      w := w
      F_subset := fun k l hl => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
        exact hYsub (mem_union_left _ (hEB k i hi))
      lev_F := fun k l hl => (hE k).lev_ne hl
      injOn_F := fun k => (hE k).injOn_lev
      sum_F := fun k => by rw [(hE k).sum_image, hw, sub_sub_cancel]
      A_subset := fun k => (image_subset_image (hAX k)).trans (subset_union_right.trans hYsub)
      lev_A := fun k y hy => (hAE k y hy).1
      D_subset := fun k l hl => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
        exact mem_image.2 ⟨i, hsub hi, hE₀ k i hi⟩
      I_D := fun k y hy l hl => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
        rw [← hE₀ (k + 1) i hi]
        exact (hAE k y hy).2 i (hsub hi)
      disjoint := fun k k' hkk' => (disjoint_image g.symm.injective).2 (hAdisj k k' hkk')
      small := by rw [hE₀f.sum_image, hpI₀]; exact h4
      path := fun i j hij hj => by
        rw [hE₀f.sum_image, hpI₀]
        have h₁ : ∑ k ∈ Icc i j, (#((A k).image g.symm) : ℝ) = ∑ k ∈ Icc i j, (s k : ℝ) :=
          sum_congr rfl fun k hk => by
            rw [card_image_of_injective _ g.symm.injective,
              hA₁ k ((mem_Icc.1 hk).2.trans_lt hj)]
        have h₂ := mul_lt_mul_of_pos_right (hs₁ i j hij) hp
        rw [h₁]
        rwa [mul_assoc, div_mul_cancel₀ _ hp.ne'] at h₂ }
  obtain ⟨v, hinj, hv, -⟩ := hS.exists_path_points hYs P
  have hvE : ∀ k < n, S.OnFlag I (E k) (v k) := fun k hk =>
    ⟨(hv k hk).2.1, fun i hi => ((hv k hk).2.2.1 _ (hYsub (mem_union_left _ (hEB k i hi)))).2
      (mem_image_of_mem _ hi)⟩
  -- the image of the path is too expensive
  have hgY : ∀ x ∈ X, g.symm x ∈ Y := fun x hx =>
    hYsub (mem_union_right _ (mem_image_of_mem _ hx))
  have h₁ := hS.good.path_le (n := n) hqm hXs hD (fun k i hi => hBX (hDB k i hi)) hDD
    (v := fun k => g (v k)) (A := A) (fun j hj k hk e => hinj j hj k hk (g.injective e))
    (fun k hk h => (hv k hk).1 (by simpa using hgY _ h)) (fun k hk => (hED k _).2 (hvE k hk))
    (fun k _ => hAX k) hAdisj (fun k hk y hy => by
      have h₂ := (hv k hk).2.2.2.1 (g.symm y) (hgY y hy)
      have h₃ := hg.adj (v k) (g.symm y)
      rw [g.apply_symm_apply] at h₃
      rw [h₃, h₂]
      exact ⟨fun h => by
        obtain ⟨y', hy', e⟩ := mem_image.1 h
        rwa [← g.symm.injective e], fun h => mem_image_of_mem _ h⟩)
    (fun k hk j hj => (hg.adj _ _).trans ((hv k hk).2.2.2.2 j hj))
    (fun k _ y hy l hl h => ((hA₃ k y hy).2 l hl).1 h) (fun k hk => by
      rw [hA₁ k hk]
      have h₂ := hs₂ k
      have h₃ : w / p ≤ N (q + 2) - 3 := (div_le_iff₀ hp).2 hwN
      linarith) hn0
  have h₂ : ∑ k ∈ range n, (#(A k) : ℝ) = ∑ k ∈ range n, (s k : ℝ) :=
    sum_congr rfl fun k hk => by rw [hA₁ k (mem_range.1 hk)]
  have h₃ := hs₃ n
  rw [h₂, ← hw] at h₁
  have h₄ : (n * (w / p) - 2) * θ (q + 1) < n * w := by
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ (θ_pos (q + 1))) h₁
    linarith
  have h₅ : (n * w - 2 * p) * θ (q + 1) < n * w * p := by
    have h₆ := mul_lt_mul_of_pos_right h₄ hp
    have h₇ : (n * (w / p) - 2) * θ (q + 1) * p = (n * w - 2 * p) * θ (q + 1) := by
      field_simp
    rwa [h₇] at h₆
  have h₆ : p = θ (q + 1) - ε m := hp'
  nlinarith

/-! ### Flags with fewer levels -/

/-- On every flag with the levels `1, …, q` and `m` there is a point outside a given finite set `B`
that lies on no other lines in `B`. -/
theorem Rich.exists_generic (hS : Rich S) {q m : ℕ} (hqm : q < m) {E : ℕ → ℕ}
    (hE : S.IsFlag (levels q m) E) (B : Finset ℕ) :
    ∃ v ∉ B, S.OnFlag (levels q m) E v ∧ ∀ l ∈ B, S.I v l → l ∈ (levels q m).image E := by
  have hw : 4 * (θ 1 - ∑ i ∈ levels q m, ε i) ≤ a - ∑ i ∈ levels q m, c i ∧
      0 < a - ∑ i ∈ levels q m, c i := by
    obtain hqm' | rfl := Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hqm)
    · obtain ⟨hp, h4, -, -⟩ := levels_estimate hqm'
      have h₁ : ∑ i ∈ levels q m, c i ≤ ∑ i ∈ levels (q + 1) m, c i :=
        sum_le_sum_of_subset_of_nonneg (levels_mono (Nat.le_succ q)) fun i _ _ => (c_pos i).le
      rw [price_levels hqm]
      constructor <;> linarith
    · rw [levels_succ, sum_ε_flag]
      have h₁ := four_mul_θ_lt (q + 1)
      have h₂ := θ_pos (q + 1 + 1)
      constructor <;> linarith
  have hB := hS.good.subset_hull (X := (levels q m).image E ∪ B) (Set.subset_univ _)
  obtain ⟨v, hv, hvE, hvl, -⟩ := hS.exists_point_on_flag hE hw.1
    (hS.good.strongIn_hull (X := (levels q m).image E ∪ B) (Set.subset_univ _))
    (fun i hi => hB (mem_union_left _ (mem_image_of_mem E hi))) (empty_subset _) (by simp)
    (by rw [card_empty, Nat.cast_zero, zero_mul]; exact hw.2)
  exact ⟨v, fun h => hv (hB (mem_union_right _ h)), hvE, fun l hl =>
    (hvl l (hB (mem_union_right _ hl))).1⟩

/-- A flag with the levels `1, …, q` and `m` is determined by the points on it. -/
theorem Rich.levels_unique (hS : Rich S) {q m : ℕ} (hqm : q < m) {E E' : ℕ → ℕ}
    (hE : S.IsFlag (levels q m) E) (hE' : S.IsFlag (levels q m) E')
    (h : ∀ x, S.OnFlag (levels q m) E x → S.OnFlag (levels q m) E' x) :
    ∀ i ∈ levels q m, E i = E' i := by
  obtain ⟨v, -, hvE, hvl⟩ := hS.exists_generic hqm hE ((levels q m).image E')
  intro i hi
  obtain ⟨j, hj, e⟩ := mem_image.1 (hvl _ (mem_image_of_mem E' hi) ((h v hvE).2 i hi))
  obtain rfl : j = i := by rw [← (hE j hj).2, e, (hE' i hi).2]
  exact e

/-- There are infinitely many points on a flag with the levels `1, …, q` and `m`. -/
theorem Rich.infinite_onFlag_levels (hS : Rich S) {q m : ℕ} (hqm : q < m) {L : ℕ → ℕ}
    (hL : S.IsFlag (levels q m) L) : {x | S.OnFlag (levels q m) L x}.Infinite := fun hfin => by
  obtain ⟨v, hv, hvL, -⟩ := hS.exists_generic hqm hL hfin.toFinset
  exact hv (hfin.mem_toFinset.2 hvL)

/-- Let `E₁`, `E₂` be flags with the levels `1, …, q + 1` and `m`, and let `D₁`, `D₂` be their
images under an automorphism of the graph. If `E₁` and `E₂` have the lines of the levels `1, …, j`
in common, where `j ≤ q + 1`, then so do `D₁` and `D₂`. -/
theorem Str.IsGraphAut.agree_initial (hg : S.IsGraphAut g) (hS : Rich S) {q m j : ℕ}
    (hqm : q + 1 < m) (hj : j ≤ q + 1) {E₁ E₂ D₁ D₂ : ℕ → ℕ}
    (hE₁ : S.IsFlag (levels (q + 1) m) E₁) (hE₂ : S.IsFlag (levels (q + 1) m) E₂)
    (hD₁ : S.IsFlag (levels (q + 1) m) D₁) (hD₂ : S.IsFlag (levels (q + 1) m) D₂)
    (h₁ : ∀ x, S.OnFlag (levels (q + 1) m) D₁ (g x) ↔ S.OnFlag (levels (q + 1) m) E₁ x)
    (h₂ : ∀ x, S.OnFlag (levels (q + 1) m) D₂ (g x) ↔ S.OnFlag (levels (q + 1) m) E₂ x)
    (h : ∀ i ∈ Icc 1 j, E₁ i = E₂ i) : ∀ i ∈ Icc 1 j, D₁ i = D₂ i := by
  have hsub : Icc 1 j ⊆ levels (q + 1) m :=
    (Icc_subset_Icc_right hj).trans (subset_insert _ _)
  obtain ⟨G, hG, hG'⟩ := hg.exists_flag_iff hS (hE₁.mono hsub)
  have key : ∀ E D : ℕ → ℕ, S.IsFlag (levels (q + 1) m) E → S.IsFlag (levels (q + 1) m) D →
      (∀ x, S.OnFlag (levels (q + 1) m) D (g x) ↔ S.OnFlag (levels (q + 1) m) E x) →
      (∀ i ∈ Icc 1 j, E₁ i = E i) → ∀ i ∈ Icc 1 j, D i = G i := fun E D hE hD hED hEE => by
    refine hS.flag_unique (hD.mono hsub) hG
      ((hS.infinite_onFlag_levels hqm hE).image g.injective.injOn) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨((hED x).2 hx).mono hsub,
      (hG' x).2 ((OnFlag.mono hx hsub).congr fun i hi => (hEE i hi).symm)⟩
  intro i hi
  rw [key E₁ D₁ hE₁ hD₁ h₁ (fun _ _ => rfl) i hi, key E₂ D₂ hE₂ hD₂ h₂ h i hi]

/-- Let `E₁`, `E₂` be flags with the levels `1, …, q + 1` and `m`, and let `D₁`, `D₂` be their
images under an automorphism of the graph. If `E₁` and `E₂` have the lines of the levels `1, …, q`
and `m` in common, then so do `D₁` and `D₂`. -/
theorem Str.IsGraphAut.agree (hg : S.IsGraphAut g) (hS : Rich S) {q m : ℕ} (hqm : q + 1 < m)
    {E₁ E₂ D₁ D₂ : ℕ → ℕ} (hE₁ : S.IsFlag (levels (q + 1) m) E₁)
    (hE₂ : S.IsFlag (levels (q + 1) m) E₂) (hD₁ : S.IsFlag (levels (q + 1) m) D₁)
    (hD₂ : S.IsFlag (levels (q + 1) m) D₂)
    (h₁ : ∀ x, S.OnFlag (levels (q + 1) m) D₁ (g x) ↔ S.OnFlag (levels (q + 1) m) E₁ x)
    (h₂ : ∀ x, S.OnFlag (levels (q + 1) m) D₂ (g x) ↔ S.OnFlag (levels (q + 1) m) E₂ x)
    (h : ∀ i ∈ levels q m, E₁ i = E₂ i) : ∀ i ∈ levels q m, D₁ i = D₂ i := by
  have hinit := hg.agree_initial hS hqm (Nat.le_succ q) hE₁ hE₂ hD₁ hD₂ h₁ h₂
    fun i hi => h i (mem_insert_of_mem hi)
  suffices hm : D₁ m = D₂ m from fun i hi =>
    (mem_insert.1 hi).elim (fun e => e ▸ hm) (hinit i)
  by_contra hne
  -- the lines of level `q + 1` are different
  have hne' : D₁ (q + 1) ≠ D₂ (q + 1) := fun e => by
    have h₃ : ∀ i ∈ Icc 1 (q + 1), D₁ i = D₂ i := fun i hi => by
      by_cases hiq : i = q + 1
      · rw [hiq, e]
      · have := mem_Icc.1 hi
        exact hinit i (mem_Icc.2 ⟨this.1, by omega⟩)
    have h₄ := hg.symm.agree_initial hS hqm le_rfl hD₁ hD₂ hE₁ hE₂
      (fun x => by rw [← h₁, g.apply_symm_apply]) (fun x => by rw [← h₂, g.apply_symm_apply]) h₃
    have h₅ : ∀ i ∈ levels (q + 1) m, E₁ i = E₂ i := fun i hi =>
      (mem_insert.1 hi).elim (fun e => e ▸ h m (mem_insert_self _ _)) (h₄ i)
    -- then the flags are equal, and so are their images
    refine hne (hS.levels_unique hqm hD₁ hD₂ (fun x hx => ?_) m (mem_insert_self _ _))
    rw [← g.apply_symm_apply x, h₁] at hx
    rw [← g.apply_symm_apply x, h₂]
    exact hx.congr h₅
  -- two sequences of flags
  set E : ℕ → ℕ → ℕ := fun k => if Even k then E₁ else E₂ with hE
  set D : ℕ → ℕ → ℕ := fun k => if Even k then D₁ else D₂ with hD
  have hcase : ∀ P : (ℕ → ℕ) → (ℕ → ℕ) → Prop, P E₁ D₁ → P E₂ D₂ → ∀ k, P (E k) (D k) :=
    fun P h₁ h₂ k => by
      simp only [hE, hD]
      split_ifs
      exacts [h₁, h₂]
  set I := levels (q + 1) m with hI
  refine hg.false_of_flags hS hqm (E := E) (D := D)
    (B := (I.image E₁ ∪ I.image E₂) ∪ (I.image D₁ ∪ I.image D₂))
    (hcase (fun E _ => S.IsFlag I E) hE₁ hE₂) (hcase (fun _ D => S.IsFlag I D) hD₁ hD₂)
    (fun k i hi => mem_union_left _ (hcase (fun E _ => E i ∈ I.image E₁ ∪ I.image E₂)
      (mem_union_left _ (mem_image_of_mem _ hi)) (mem_union_right _ (mem_image_of_mem _ hi)) k))
    (fun k i hi => mem_union_right _ (hcase (fun _ D => D i ∈ I.image D₁ ∪ I.image D₂)
      (mem_union_left _ (mem_image_of_mem _ hi)) (mem_union_right _ (mem_image_of_mem _ hi)) k))
    (hcase (fun E D => ∀ x, S.OnFlag I D (g x) ↔ S.OnFlag I E x) h₁ h₂) (E₀ := E₁)
    (fun k i hi => hcase (fun E _ => E i = E₁ i) rfl (h i hi).symm k) fun k i hi e => ?_
  have h₃ : D₁ i = D₂ i := by
    simp only [hD, Nat.even_add_one] at e
    by_cases hk : Even k
    · simpa [hk] using e
    · simpa [hk] using e.symm
  by_contra! hiq
  obtain rfl | hi := mem_insert.1 hi
  · exact hne h₃
  · obtain rfl : i = q + 1 := by have := (mem_Icc.1 hi).2; omega
    exact hne' h₃

/-- **Flags with the levels `1, …, q` and `m` are preserved** by the automorphisms of the graph. -/
theorem Rich.exists_levels (hS : Rich S) {m : ℕ} (k : ℕ) : ∀ q, q + k + 1 = m →
    ∀ g : Equiv.Perm ℕ, S.IsGraphAut g → ∀ E : ℕ → ℕ, S.IsFlag (levels q m) E →
      ∃ D : ℕ → ℕ, S.IsFlag (levels q m) D ∧
        ∀ x, S.OnFlag (levels q m) D (g x) ↔ S.OnFlag (levels q m) E x := by
  induction k with
  | zero =>
    rintro q rfl g hg E hE
    rw [add_zero, levels_succ] at hE ⊢
    exact hg.exists_flag_iff hS hE
  | succ k ih =>
    intro q hqm g hg E hE
    have hqm' : q + 1 < m := by omega
    have hsub : levels q m ⊆ levels (q + 1) m := levels_mono (Nat.le_succ q)
    have hq : q + 1 ∉ levels q m := by
      simp only [levels, mem_insert, mem_Icc, not_or]
      omega
    -- one inclusion
    have half : ∀ g : Equiv.Perm ℕ, S.IsGraphAut g → ∀ E : ℕ → ℕ, S.IsFlag (levels q m) E →
        ∃ D : ℕ → ℕ, S.IsFlag (levels q m) D ∧
          ∀ x, S.OnFlag (levels q m) E x → S.OnFlag (levels q m) D (g x) := by
      intro g hg E hE
      have hup : ∀ l, S.lev l = q + 1 → S.IsFlag (levels (q + 1) m) (Function.update E (q + 1) l) :=
        fun l hl i hi => by
          by_cases e : i = q + 1
          · rw [e, Function.update_self]
            exact ⟨Nat.succ_ne_zero q, hl⟩
          · rw [Function.update_of_ne e]
            refine hE i ?_
            simp only [levels, mem_insert, mem_Icc] at hi ⊢
            omega
      have hupE : ∀ l, ∀ i ∈ levels q m, Function.update E (q + 1) l i = E i := fun l i hi =>
        Function.update_of_ne (fun e : i = q + 1 => hq (e ▸ hi)) l E
      obtain ⟨z, hz⟩ := (hS.infinite_onFlag (m := 0) (L := E) fun i hi => by simp at hi).nonempty
      obtain ⟨l₀, hl₀, -⟩ := hS.exists_line hz.1 (Nat.succ_ne_zero q)
      obtain ⟨D₀, hD₀, h₀⟩ := ih (q + 1) (by omega) g hg _ (hup l₀ hl₀)
      refine ⟨D₀, hD₀.mono hsub, fun x hx => ?_⟩
      obtain ⟨l, hl, hxl⟩ := hS.exists_line hx.1 (Nat.succ_ne_zero q)
      obtain ⟨D, hD, h₁⟩ := ih (q + 1) (by omega) g hg _ (hup l hl)
      have h₂ := hg.agree hS hqm' (hup l hl) (hup l₀ hl₀) hD hD₀ h₁ h₀ fun i hi => by
        rw [hupE l i hi, hupE l₀ i hi]
      refine OnFlag.congr (((h₁ x).2 ⟨hx.1, fun i hi => ?_⟩).mono hsub) h₂
      by_cases e : i = q + 1
      · rwa [e, Function.update_self]
      · rw [Function.update_of_ne e]
        refine hx.2 i ?_
        simp only [levels, mem_insert, mem_Icc] at hi ⊢
        omega
    obtain ⟨D, hD, h₁⟩ := half g hg E hE
    obtain ⟨E', hE', h₂⟩ := half g.symm hg.symm D hD
    have h₃ : ∀ x, S.OnFlag (levels q m) D (g x) → S.OnFlag (levels q m) E' x := fun x hx => by
      simpa using h₂ _ hx
    have h₄ := hS.levels_unique (by omega) hE hE' fun x hx => h₃ x (h₁ x hx)
    exact ⟨D, hD, fun x => ⟨fun hx => (h₃ x hx).congr fun i hi => (h₄ i hi).symm, h₁ x⟩⟩

/-! ### Lines -/

theorem onFlag_levels_zero {l x : ℕ} :
    S.OnFlag (levels 0 (S.lev l)) (fun _ => l) x ↔ S.I x l :=
  ⟨fun h => h.2 (S.lev l) (mem_insert_self _ _), fun h => ⟨S.I_left h, fun _ _ => h⟩⟩

theorem isFlag_levels_zero {l : ℕ} (hl : S.lev l ≠ 0) :
    S.IsFlag (levels 0 (S.lev l)) fun _ => l := fun i hi => by
  obtain rfl : i = S.lev l := by simpa [levels] using hi
  exact ⟨hl, rfl⟩

/-- Lines of the same level are equal if all points on the first line lie on the second one. -/
theorem Rich.line_unique (hS : Rich S) {l l' : ℕ} (hl : S.lev l ≠ 0) (hl' : S.lev l' = S.lev l)
    (h : ∀ x, S.I x l → S.I x l') : l = l' := by
  have h₁ : S.IsFlag (levels 0 (S.lev l)) fun _ => l' := by
    rw [← hl']
    exact isFlag_levels_zero (hl'.trans_ne hl)
  exact hS.levels_unique (Nat.pos_of_ne_zero hl) (isFlag_levels_zero hl) h₁
    (fun x hx => ⟨hx.1, fun _ _ => h x (onFlag_levels_zero.1 hx)⟩) (S.lev l)
    (mem_insert_self _ _)

/-- **Lines are preserved.** An automorphism of the graph maps the set of the points on a line onto
the set of the points on a line of the same level. -/
theorem Str.IsGraphAut.exists_line_iff (hg : S.IsGraphAut g) (hS : Rich S) {l : ℕ}
    (hl : S.lev l ≠ 0) : ∃ l', S.lev l' = S.lev l ∧ ∀ x, S.I (g x) l' ↔ S.I x l := by
  obtain ⟨D, hD, h⟩ := hS.exists_levels (S.lev l - 1) 0 (by omega) g hg _ (isFlag_levels_zero hl)
  have hm : S.lev l ∈ levels 0 (S.lev l) := mem_insert_self _ _
  refine ⟨D (S.lev l), (hD _ hm).2, fun x => ?_⟩
  rw [← onFlag_levels_zero (l := l), ← h]
  refine ⟨fun hx => ⟨S.I_left hx, fun i hi => ?_⟩, fun hx => hx.2 _ hm⟩
  obtain rfl : i = S.lev l := by simpa [levels] using hi
  exact hx

/-- **The graph of the points determines the lines.** Every automorphism of the graph of the points
extends to an automorphism of the rich structure `S`. -/
theorem Rich.exists_autFix_of_isGraphAut (hS : Rich S) (hg : S.IsGraphAut g) :
    ∃ σ ∈ S.autFix ∅, ∀ x, S.lev x = 0 → σ x = g x := by
  classical
  have key : ∀ g : Equiv.Perm ℕ, S.IsGraphAut g → ∃ f : ℕ → ℕ, (∀ x, S.lev x = 0 → f x = g x) ∧
      (∀ x, S.lev (f x) = S.lev x) ∧ ∀ l, S.lev l ≠ 0 → ∀ x, S.I (g x) (f l) ↔ S.I x l := by
    intro g hg
    have h : ∀ l, ∃ l', (S.lev l = 0 → l' = g l) ∧ S.lev l' = S.lev l ∧
        (S.lev l ≠ 0 → ∀ x, S.I (g x) l' ↔ S.I x l) := fun l => by
      by_cases hl : S.lev l = 0
      · exact ⟨g l, fun _ => rfl, by rw [hl, hg.lev, hl], fun h => absurd hl h⟩
      · obtain ⟨l', h₁, h₂⟩ := hg.exists_line_iff hS hl
        exact ⟨l', fun h => absurd h hl, h₁, fun _ => h₂⟩
    choose f hf using h
    exact ⟨f, fun x => (hf x).1, fun x => (hf x).2.1, fun l => (hf l).2.2⟩
  have inv : ∀ (g : Equiv.Perm ℕ) (f f' : ℕ → ℕ), S.IsGraphAut g →
      (∀ x, S.lev x = 0 → f x = g x) → (∀ x, S.lev (f x) = S.lev x) →
      (∀ l, S.lev l ≠ 0 → ∀ x, S.I (g x) (f l) ↔ S.I x l) →
      (∀ x, S.lev x = 0 → f' x = g.symm x) → (∀ x, S.lev (f' x) = S.lev x) →
      (∀ l, S.lev l ≠ 0 → ∀ x, S.I (g.symm x) (f' l) ↔ S.I x l) → ∀ x, f' (f x) = x := by
    intro g f f' hg h₁ h₂ h₃ h₁' h₂' h₃' x
    by_cases hx : S.lev x = 0
    · rw [h₁' _ ((h₂ x).trans hx), h₁ x hx, g.symm_apply_apply]
    · refine (hS.line_unique hx ((h₂' _).trans (h₂ x)) fun y hy => ?_).symm
      have h₄ := (h₃' (f x) ((h₂ x).trans_ne hx) (g y)).2 ((h₃ x hx y).2 hy)
      rwa [g.symm_apply_apply] at h₄
  obtain ⟨f, h₁, h₂, h₃⟩ := key g hg
  obtain ⟨f', h₁', h₂', h₃'⟩ := key g.symm hg.symm
  refine ⟨⟨f, f', inv g f f' hg h₁ h₂ h₃ h₁' h₂' h₃',
    inv g.symm f' f hg.symm h₁' h₂' h₃' h₁ h₂ h₃⟩, ⟨h₂, fun x l => ?_, fun x y => ?_, by simp⟩, h₁⟩
  · change S.I (f x) (f l) ↔ S.I x l
    by_cases hx : S.lev x = 0
    · by_cases hl : S.lev l = 0
      · exact iff_of_false (fun h => S.I_right h ((h₂ l).trans hl)) fun h => S.I_right h hl
      · rw [h₁ x hx]
        exact h₃ l hl x
    · exact iff_of_false (fun h => hx ((h₂ x).symm.trans (S.I_left h))) fun h => hx (S.I_left h)
  · change S.R (f x) (f y) ↔ S.R x y
    by_cases hx : S.lev x = 0
    · by_cases hy : S.lev y = 0
      · rw [h₁ x hx, h₁ y hy, hg.adj]
      · exact iff_of_false (fun h => hy ((h₂ y).symm.trans (S.R_left (S.R_symm h))))
          fun h => hy (S.R_left (S.R_symm h))
    · exact iff_of_false (fun h => hx ((h₂ x).symm.trans (S.R_left h))) fun h => hx (S.R_left h)

/-- An automorphism of a rich structure is determined by its values on the points. -/
theorem Rich.eq_of_eq_on_points (hS : Rich S) {σ τ : Equiv.Perm ℕ} (hσ : σ ∈ S.autFix ∅)
    (hτ : τ ∈ S.autFix ∅) (h : ∀ x, S.lev x = 0 → σ x = τ x) : σ = τ := by
  refine Equiv.ext fun l => ?_
  by_cases hl : S.lev l = 0
  · exact h l hl
  · have h₁ := hσ.1 l
    have h₂ := hτ.1 l
    refine hS.line_unique (h₁.trans_ne hl) (h₂.trans h₁.symm) fun y hy => ?_
    obtain ⟨x, rfl⟩ := σ.surjective y
    have hx : S.lev x = 0 := (hσ.1 x).symm.trans (S.I_left hy)
    rw [h x hx]
    exact (hτ.2.1 x l).2 ((hσ.2.1 x l).1 hy)

end P0111
