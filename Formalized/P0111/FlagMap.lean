module

public import Formalized.P0111.Flags

/-!
# P0111: automorphisms of the graph preserve flags

Let `S` be a rich structure, and let `g` be an automorphism of the graph of its points. For every
flag with the levels `1, …, m`, the image of the set of the points on this flag is the set of the
points on another flag with the same levels.

* `P0111.Rich.exists_point_on_flag`: new points on a flag with given neighbours.
* `P0111.Str.IsGraphAut`: automorphisms of the graph of the points.
* `P0111.Str.IsGraphAut.exists_flag_iff`: flags with the levels `1, …, m` are preserved.

The idea is the following. A point that is adjacent to many points of a strong set lies on a flag in
this set, and so do almost all of its neighbours, because other edges are too expensive. Any large,
but not too large set of points on a flag has infinitely many common neighbours. Hence almost all
points of the image of a flag lie on one flag. If a point `z` has infinitely many neighbours on a
flag with the levels `1, …, n`, where `n` is large compared with `m`, then `z` lies on the lines of
this flag with the levels `1, …, m`. This is used to get rid of the exceptions.
-/

@[expose] public section

namespace P0111

open Finset Str

variable {S : Str ℕ}

/-! ### New points on a flag -/

/-- Let `H` be a finite strong subset of a rich structure that contains the lines of a flag, and let
`K ⊆ H` be a set of points on this flag. If a point on the flag can pay for the edges to the points
in `K`, then there is a new point `v` on the flag that is adjacent to the points in `K` and has no
other relations with `H`, and `H ∪ {v}` is strong. -/
theorem Rich.exists_point_on_flag (hS : Rich S) {I : Finset ℕ} {L : ℕ → ℕ} (hL : S.IsFlag I L)
    (hw : 4 * (θ 1 - ∑ i ∈ I, ε i) ≤ a - ∑ i ∈ I, c i) {H : Finset ℕ}
    (hH : S.StrongIn Set.univ (H : Set ℕ)) (hLH : ∀ i ∈ I, L i ∈ H) {K : Finset ℕ} (hKH : K ⊆ H)
    (hK : ∀ y ∈ K, S.OnFlag I L y) (hcard : #K * (θ 1 - ∑ i ∈ I, ε i) < a - ∑ i ∈ I, c i) :
    ∃ v ∉ H, S.OnFlag I L v ∧ (∀ l ∈ H, S.I v l ↔ l ∈ I.image L) ∧
      (∀ y ∈ H, S.R v y ↔ y ∈ K) ∧ S.StrongIn Set.univ (insert v H : Finset ℕ) := by
  have hsub : I.image L ⊆ H := fun l hl => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
    exact hLH i hi
  let P : PathData S H :=
    { n := 1
      F := fun _ => I.image L
      A := fun k => if k = 0 then K else ∅
      D := I.image L
      w := a - ∑ i ∈ I, c i
      F_subset := fun _ => hsub
      lev_F := fun _ l hl => hL.lev_ne hl
      injOn_F := fun _ => hL.injOn_lev
      sum_F := fun _ => by rw [hL.sum_image, sub_sub_cancel]
      A_subset := fun k => by split_ifs; exacts [hKH, empty_subset H]
      lev_A := fun k y hy => by split_ifs at hy; exacts [(hK y hy).1, absurd hy (notMem_empty y)]
      D_subset := fun _ => subset_rfl
      I_D := fun k y hy l hl => by
        split_ifs at hy
        · obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
          exact (hK y hy).2 i hi
        · exact absurd hy (notMem_empty y)
      disjoint := fun k k' h => by
        split_ifs with h₁ h₂
        exacts [absurd (h₁.trans h₂.symm) h, disjoint_empty_right _, disjoint_empty_left _,
          disjoint_empty_left _]
      small := by rw [hL.sum_image]; exact hw
      path := fun i j hij hj => by
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
        rw [hL.sum_image]
        simpa using hcard }
  obtain ⟨v, -, h₁, h₂⟩ := hS.exists_path_points hH P
  obtain ⟨h₃, h₄, h₅, h₆, -⟩ := h₁ 0 one_pos
  refine ⟨v 0, h₃, ⟨h₄, fun i hi => (h₅ _ (hLH i hi)).2 (mem_image_of_mem L hi)⟩, h₅, h₆, ?_⟩
  have : H ∪ (range P.n).image v = insert (v 0) H := by
    rw [show P.n = 1 from rfl, range_one, image_singleton, union_comm, insert_eq]
  rwa [this] at h₂

theorem sum_ε_flag (m : ℕ) : θ 1 - ∑ i ∈ Icc 1 m, ε i = θ (m + 1) := by
  rw [sum_ε, sub_sub_cancel]

/-- A set of at most `4 * N (m + 1)` points on a flag with the levels `1, …, m` has common
neighbours on this flag outside every finite set. -/
theorem Rich.exists_common_neighbour_on_flag (hS : Rich S) {m : ℕ} {L : ℕ → ℕ}
    (hL : S.IsFlag (Icc 1 m) L) {K : Finset ℕ} (hK : ∀ y ∈ K, S.OnFlag (Icc 1 m) L y)
    (hcard : #K ≤ 4 * N (m + 1)) (B : Finset ℕ) :
    ∃ v ∉ B, S.OnFlag (Icc 1 m) L v ∧ ∀ y ∈ K, S.R v y := by
  set X := (Icc 1 m).image L ∪ K ∪ B
  have hX : (X : Set ℕ) ⊆ Set.univ := Set.subset_univ _
  have hsub := hS.good.subset_hull hX
  obtain ⟨v, h₁, h₂, -, h₃, -⟩ := hS.exists_point_on_flag hL
    (by rw [sum_ε_flag]; exact (four_mul_θ_lt m).le) (hS.good.strongIn_hull hX)
    (fun i hi => hsub (mem_union_left _ (mem_union_left _ (mem_image_of_mem L hi))))
    (fun y hy => hsub (mem_union_left _ (mem_union_right _ hy))) hK
    (by rw [sum_ε_flag]; exact mul_θ_lt' hcard)
  exact ⟨v, fun h => h₁ (hsub (mem_union_right _ h)), h₂, fun y hy =>
    (h₃ y (hsub (mem_union_left _ (mem_union_right _ hy)))).2 hy⟩

/-- There are infinitely many points on a flag with the levels `1, …, m`. -/
theorem Rich.infinite_onFlag (hS : Rich S) {m : ℕ} {L : ℕ → ℕ} (hL : S.IsFlag (Icc 1 m) L) :
    {x | S.OnFlag (Icc 1 m) L x}.Infinite := fun hfin => by
  obtain ⟨v, h₁, h₂, -⟩ := hS.exists_common_neighbour_on_flag hL (K := ∅) (by simp) (by simp)
    hfin.toFinset
  exact h₁ (hfin.mem_toFinset.2 h₂)

/-! ### Automorphisms of the graph and flags -/

/-- The permutation `g` restricts to an automorphism of the graph of the points: it maps points to
points, and it preserves the edges. -/
structure Str.IsGraphAut (S : Str ℕ) (g : Equiv.Perm ℕ) : Prop where
  lev : ∀ x, S.lev (g x) = 0 ↔ S.lev x = 0
  adj : ∀ x y, S.R (g x) (g y) ↔ S.R x y

variable {g : Equiv.Perm ℕ}

theorem Str.IsGraphAut.symm (hg : S.IsGraphAut g) : S.IsGraphAut g.symm :=
  ⟨fun x => by rw [← hg.lev, g.apply_symm_apply],
    fun x y => by rw [← hg.adj, g.apply_symm_apply, g.apply_symm_apply]⟩

/-- Let `K` be a set of points on a flag with the levels `1, …, m` that is large, but not too large.
Then almost all points of `g K` lie on one flag with these levels. -/
theorem Str.IsGraphAut.exists_flag_of_card (hg : S.IsGraphAut g) (hS : Rich S) {m : ℕ}
    {L : ℕ → ℕ} (hL : S.IsFlag (Icc 1 m) L) {K : Finset ℕ}
    (hK : ∀ y ∈ K, S.OnFlag (Icc 1 m) L y) (h₁ : N (m + 1) ≤ #K) (h₂ : #K ≤ 4 * N (m + 1)) :
    ∃ G : ℕ → ℕ, S.IsFlag (Icc 1 m) G ∧ ∀ K' ⊆ K, (∀ y ∈ K', ¬ S.OnFlag (Icc 1 m) G (g y)) →
      #K' < N (m + 1) := by
  set A := S.hull Set.univ (K.image g) with hA
  have hAst := hS.good.strongIn_hull (X := K.image g) (Set.subset_univ _)
  have hKA : K.image g ⊆ A := hS.good.subset_hull (Set.subset_univ _)
  obtain ⟨v, hv, hvL, hvK⟩ := hS.exists_common_neighbour_on_flag hL hK h₂ (A.image g.symm)
  have hvA : g v ∉ A := fun h => hv (mem_image.2 ⟨g v, h, g.symm_apply_apply v⟩)
  have hadj : ∀ u ∈ K.image g, S.R (g v) u := fun u hu => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
    exact (hg.adj v y).2 (hvK y hy)
  have hN := two_le_N_mul_ε m
  have hε := ε_pos m
  obtain ⟨G, hG, hGA, hGv⟩ := hS.good.exists_flag (m := m) hAst (Set.mem_univ _) hvA hKA hadj
    ((hg.lev v).2 hvL.1) (by
      rw [card_image_of_injective K g.injective]
      exact hN.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) hε.le))
  refine ⟨G, hG, fun K' hK' hno => ?_⟩
  have h₃ := hS.good.card_notOnFlag_lt hAst (Set.mem_univ _) hvA hG hGA hGv le_rfl
    (K := K'.image g) ((image_subset_image hK').trans hKA) fun u hu => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
      exact ⟨hadj _ (mem_image_of_mem g (hK' hy)), hno y hy⟩
  rw [card_image_of_injective K' g.injective] at h₃
  have h₄ : 0 ≤ ∑ i ∈ Icc 1 m, c i := sum_nonneg fun i _ => (c_pos i).le
  have h₅ := a_lt_one
  have h₆ : (#K' : ℝ) < N (m + 1) := by nlinarith
  exact_mod_cast h₆

/-- Two flags with the levels `1, …, m` on which infinitely many common points lie are equal. -/
theorem Rich.flag_unique (hS : Rich S) {m : ℕ} {L L' : ℕ → ℕ} (hL : S.IsFlag (Icc 1 m) L)
    (hL' : S.IsFlag (Icc 1 m) L') {X : Set ℕ} (hX : X.Infinite)
    (h : ∀ x ∈ X, S.OnFlag (Icc 1 m) L x ∧ S.OnFlag (Icc 1 m) L' x) :
    ∀ i ∈ Icc 1 m, L i = L' i := by
  obtain ⟨T, hT, hT'⟩ := hX.exists_subset_card_eq (N (m + 1))
  exact hS.good.flag_unique hL hL' (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
    (Set.subset_univ _) (fun x hx => h x (hT (mem_coe.2 hx))) hT'.ge

/-- **Almost all points on a flag are mapped to one flag.** -/
theorem Str.IsGraphAut.exists_flag_finite (hg : S.IsGraphAut g) (hS : Rich S) {m : ℕ}
    {L : ℕ → ℕ} (hL : S.IsFlag (Icc 1 m) L) : ∃ G : ℕ → ℕ, S.IsFlag (Icc 1 m) G ∧
      {x | S.OnFlag (Icc 1 m) L x ∧ ¬ S.OnFlag (Icc 1 m) G (g x)}.Finite := by
  have hN := N_pos (m + 1)
  obtain ⟨K₀, hK₀, hc₀⟩ := (hS.infinite_onFlag hL).exists_subset_card_eq (3 * N (m + 1))
  obtain ⟨G₀, hG₀, hG₀'⟩ := hg.exists_flag_of_card hS hL (K := K₀) (fun y hy => hK₀ hy)
    (by omega) (by omega)
  refine ⟨G₀, hG₀, ?_⟩
  by_contra hinf
  obtain ⟨K₁, hK₁, hc₁⟩ := (show Set.Infinite _ from hinf).exists_subset_card_eq (N (m + 1))
  obtain ⟨G₁, hG₁, hG₁'⟩ := hg.exists_flag_of_card hS hL (K := K₀ ∪ K₁)
    (fun y hy => (mem_union.1 hy).elim (fun h => hK₀ h) fun h => (hK₁ h).1)
    (by have := card_le_card (subset_union_left (s₁ := K₀) (s₂ := K₁)); omega)
    (by have := card_union_le K₀ K₁; omega)
  classical
  -- many points are mapped to both flags
  set T := {y ∈ K₀ | S.OnFlag (Icc 1 m) G₀ (g y) ∧ S.OnFlag (Icc 1 m) G₁ (g y)} with hT
  have hTc : N (m + 1) ≤ #(T.image g) := by
    rw [card_image_of_injective T g.injective]
    have h₁ := hG₀' {y ∈ K₀ | ¬ S.OnFlag (Icc 1 m) G₀ (g y)} (filter_subset _ _)
      fun y hy => (mem_filter.1 hy).2
    have h₂ := hG₁' {y ∈ K₀ | ¬ S.OnFlag (Icc 1 m) G₁ (g y)}
      ((filter_subset _ _).trans subset_union_left) fun y hy => (mem_filter.1 hy).2
    have h₃ : K₀ ⊆ T ∪ ({y ∈ K₀ | ¬ S.OnFlag (Icc 1 m) G₀ (g y)} ∪
        {y ∈ K₀ | ¬ S.OnFlag (Icc 1 m) G₁ (g y)}) := fun y hy => by
      simp only [hT, mem_union, mem_filter]
      tauto
    have h₄ := (card_le_card h₃).trans (card_union_le _ _)
    have h₅ := card_union_le {y ∈ K₀ | ¬ S.OnFlag (Icc 1 m) G₀ (g y)}
      {y ∈ K₀ | ¬ S.OnFlag (Icc 1 m) G₁ (g y)}
    omega
  have heq := hS.good.flag_unique hG₀ hG₁ (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
    (Set.subset_univ _) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      exact (mem_filter.1 hy).2) hTc
  have := hG₁' K₁ subset_union_right fun y hy h => (hK₁ hy).2 (h.congr fun i hi => (heq i hi).symm)
  omega

/-- **Flags are preserved.** An automorphism of the graph maps the set of the points on a flag with
the levels `1, …, m` into the set of the points on such a flag. -/
theorem Str.IsGraphAut.exists_flag_le (hg : S.IsGraphAut g) (hS : Rich S) {m : ℕ} {L : ℕ → ℕ}
    (hL : S.IsFlag (Icc 1 m) L) : ∃ G : ℕ → ℕ, S.IsFlag (Icc 1 m) G ∧
      ∀ x, S.OnFlag (Icc 1 m) L x → S.OnFlag (Icc 1 m) G (g x) := by
  obtain ⟨G, hG, hfin⟩ := hg.exists_flag_finite hS hL
  refine ⟨G, hG, fun z hz => ?_⟩
  -- a longer flag through `z`
  obtain ⟨n, hmn, hn⟩ := exists_sub_sum_c_le m (half_pos (ε_pos m))
  have hlines : ∀ i, ∃ l, i ≠ 0 → S.lev l = i ∧ S.I z l := fun i => by
    by_cases hi : i = 0
    · exact ⟨0, fun h => absurd hi h⟩
    · exact (hS.exists_line hz.1 hi).imp fun l hl _ => hl
  choose l hl using hlines
  set L' : ℕ → ℕ := fun i => if i ≤ m then L i else l i with hL'
  have hLL' : ∀ i ∈ Icc 1 m, L' i = L i := fun i hi => ite_eq_left (mem_Icc.1 hi).2
  have hsub : Icc 1 m ⊆ Icc 1 n := Icc_subset_Icc_right hmn
  have h₁ : ∀ i ∈ Icc 1 n, (i ≠ 0 ∧ S.lev (L' i) = i) ∧ S.I z (L' i) := fun i hi => by
    have hi0 : i ≠ 0 := by have := (mem_Icc.1 hi).1; omega
    simp only [hL']
    split_ifs with him
    · have him' := mem_Icc.2 ⟨(mem_Icc.1 hi).1, him⟩
      exact ⟨hL i him', hz.2 i him'⟩
    · exact ⟨⟨hi0, (hl i hi0).1⟩, (hl i hi0).2⟩
  have hL'f : S.IsFlag (Icc 1 n) L' := fun i hi => (h₁ i hi).1
  have hL'z : S.OnFlag (Icc 1 n) L' z := ⟨hz.1, fun i hi => (h₁ i hi).2⟩
  have hL'L : ∀ x, S.OnFlag (Icc 1 n) L' x → S.OnFlag (Icc 1 m) L x := fun x hx =>
    (hx.mono hsub).congr hLL'
  obtain ⟨G', hG', hfin'⟩ := hg.exists_flag_finite hS hL'f
  -- its image extends `G`
  have hGG' : ∀ i ∈ Icc 1 m, G' i = G i := by
    refine hS.flag_unique (hG'.mono hsub) hG (X := g '' ({x | S.OnFlag (Icc 1 n) L' x} \
      ({x | S.OnFlag (Icc 1 m) L x ∧ ¬ S.OnFlag (Icc 1 m) G (g x)} ∪
        {x | S.OnFlag (Icc 1 n) L' x ∧ ¬ S.OnFlag (Icc 1 n) G' (g x)}))) ?_ ?_
    · exact ((hS.infinite_onFlag hL'f).sdiff (hfin.union hfin')).image g.injective.injOn
    · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hx hx'
      exact ⟨(hx'.2 hx).mono hsub, hx'.1 (hL'L x hx)⟩
  -- a neighbour of `z` on the longer flag
  set A := S.hull Set.univ ({g z} ∪ (Icc 1 n).image G')
  have hAst := hS.good.strongIn_hull (X := {g z} ∪ (Icc 1 n).image G') (Set.subset_univ _)
  have hA : {g z} ∪ (Icc 1 n).image G' ⊆ A := hS.good.subset_hull (Set.subset_univ _)
  obtain ⟨v, hv, hvL, hvz⟩ := hS.exists_common_neighbour_on_flag hL'f (K := {z})
    (by simpa using hL'z) (by have := N_pos (n + 1); rw [card_singleton]; omega)
    (A.image g.symm ∪ hfin'.toFinset)
  rw [mem_union, not_or] at hv
  have hvA : g v ∉ A := fun h => hv.1 (mem_image.2 ⟨g v, h, g.symm_apply_apply v⟩)
  have hvG : S.OnFlag (Icc 1 n) G' (g v) := by
    by_contra h
    exact hv.2 (hfin'.mem_toFinset.2 ⟨hvL, h⟩)
  have hadj : S.R (g v) (g z) := (hg.adj v z).2 (hvz z (mem_singleton_self z))
  by_contra hno
  have h₂ := hS.good.card_notOnFlag_lt hAst (Set.mem_univ _) hvA hG'
    (fun i hi => hA (mem_union_right _ (mem_image_of_mem G' hi))) hvG hmn (K := {g z})
    (subset_union_left.trans hA) fun u hu => by
      rw [mem_singleton.1 hu]
      exact ⟨hadj, fun h => hno (h.congr hGG')⟩
  rw [card_singleton, Nat.cast_one, one_mul] at h₂
  linarith

/-- An automorphism of the graph maps the set of the points on a flag with the levels `1, …, m` onto
the set of the points on such a flag. -/
theorem Str.IsGraphAut.exists_flag_iff (hg : S.IsGraphAut g) (hS : Rich S) {m : ℕ} {L : ℕ → ℕ}
    (hL : S.IsFlag (Icc 1 m) L) : ∃ G : ℕ → ℕ, S.IsFlag (Icc 1 m) G ∧
      ∀ x, S.OnFlag (Icc 1 m) G (g x) ↔ S.OnFlag (Icc 1 m) L x := by
  obtain ⟨G, hG, h₁⟩ := hg.exists_flag_le hS hL
  obtain ⟨L', hL', h₂⟩ := hg.symm.exists_flag_le hS hG
  have h₃ : ∀ x, S.OnFlag (Icc 1 m) G (g x) → S.OnFlag (Icc 1 m) L' x := fun x hx => by
    simpa using h₂ _ hx
  have h₄ := hS.flag_unique hL' hL (hS.infinite_onFlag hL) fun x hx => ⟨h₃ x (h₁ x hx), hx⟩
  exact ⟨G, hG, fun x => ⟨fun hx => (h₃ x hx).congr h₄, h₁ x⟩⟩

end P0111
