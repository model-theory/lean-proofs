module

public import Formalized.P0021.Description

/-!
# Definable sets in one variable

Let `K` be an algebraically closed field with a nontrivial valuation. We collect what quantifier
elimination says about definable subsets of `K`, of the value group, of the residue field, and of
the quotient `K/O`. All statements are uniform in definable families, and no saturation is needed.

* `P0021.exists_roots`: there are at most `N` elements `r` such that membership of `x` in the set
  depends only on the values `v (x - r)`.
* `P0021.exists_ball_K`, `P0021.exists_ball_D`: a definable subset of `K` or of `K/O` has at most
  `N` elements or contains a ball. This is Lemma 2.2 (a) of the paper for `K/O`.
* `P0021.exists_encard_nontrivial_cosets_le`: a definable subset of `K` contains or misses all but
  at most `N` cosets of the valuation ring.
* `P0021.exists_encard_le_k`: a definable subset of the residue field or its complement has at most
  `N` elements.
* `P0021.exists_thresholds`: the value group is o-minimal. There are at most `N` elements of the
  value group such that membership of `γ` depends only on the position of `γ` among them. Hence a
  definable set has at most `N` elements or contains an interval (`P0021.exists_interval_Γ`).
* `P0021.exists_radii`, `P0021.exists_annulus`, `P0021.exists_annulus_top`: a definable subset of
  `K` contains or misses all elements whose distance from a point `a` is smaller than `g` and close
  to `g`, and all elements of a sufficiently large value.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K]

/-! ### Values -/

theorem v_ne_zero {x : K} (hx : x ≠ 0) : v x ≠ 0 := (map_ne_zero _).2 hx

theorem v_pos {x : K} (hx : x ≠ 0) : 0 < v x := pos_iff_ne_zero.2 (v_ne_zero hx)

/-- If `y` is closer to `x` than `r`, then `x` and `y` have the same distance from `r`. -/
theorem v_sub_eq_of_lt {x y r : K} (h : v (y - x) < v (x - r)) : v (y - r) = v (x - r) := by
  have h₁ : y - r = (x - r) + (y - x) := by ring
  rw [h₁, v.map_add_eq_of_lt_left h]

/-- There are elements of the value group that are larger than `1`. -/
theorem exists_one_lt : ∃ γ : Γ K, 1 < γ := by
  obtain ⟨c, hc⟩ := (O K).exists_lt_valuation ValuedField.ne_top 1
  exact ⟨v c, by simpa using hc⟩

/-- A finite set of elements of the value group that are different from zero has a lower bound that
is different from zero. -/
theorem exists_ne_zero_forall_le {s : Set (Γ K)} (hs : s.Finite) (h : ∀ γ ∈ s, γ ≠ 0) :
    ∃ ρ : Γ K, ρ ≠ 0 ∧ ∀ γ ∈ s, ρ ≤ γ := by
  obtain ⟨ρ, hρ, h'⟩ := Set.exists_min_image (insert 1 s) id (hs.insert 1) ⟨1, mem_insert _ _⟩
  refine ⟨ρ, ?_, fun γ hγ => h' γ (mem_insert_of_mem _ hγ)⟩
  rcases hρ with rfl | hρ
  · exact one_ne_zero
  · exact h ρ hρ

/-- A finite set of elements of the value group that are larger than `1` has a lower bound that is
larger than `1`. -/
theorem exists_one_lt_forall_le {s : Set (Γ K)} (hs : s.Finite) (h : ∀ γ ∈ s, 1 < γ) :
    ∃ ρ : Γ K, 1 < ρ ∧ ∀ γ ∈ s, ρ ≤ γ := by
  obtain ⟨γ₀, hγ₀⟩ := exists_one_lt (K := K)
  obtain ⟨ρ, hρ, h'⟩ := Set.exists_min_image (insert γ₀ s) id (hs.insert γ₀) ⟨γ₀, mem_insert _ _⟩
  refine ⟨ρ, ?_, fun γ hγ => h' γ (mem_insert_of_mem _ hγ)⟩
  rcases hρ with rfl | hρ
  · exact hγ₀
  · exact h ρ hρ

/-- For finitely many elements of the value group and `g ≠ 0` there is a `ρ < g` that is not smaller
than those of them that are smaller than `g`. -/
theorem exists_lt_forall_le {s : Set (Γ K)} (hs : s.Finite) {g : Γ K} (hg : g ≠ 0) :
    ∃ ρ < g, ∀ γ ∈ s, γ < g → γ ≤ ρ := by
  obtain ⟨ρ, ⟨-, hρ⟩, h⟩ := Set.exists_max_image {γ | γ ∈ insert 0 s ∧ γ < g} id
    ((hs.insert 0).subset fun γ hγ => hγ.1) ⟨0, mem_insert _ _, pos_iff_ne_zero.2 hg⟩
  exact ⟨ρ, hρ, fun γ hγ h' => h γ ⟨mem_insert_of_mem _ hγ, h'⟩⟩

section AlgClosed

variable [IsAlgClosed K]

/-- The value group is dense. -/
theorem exists_between_Γ {γ γ' : Γ K} (h : γ < γ') : ∃ δ, γ < δ ∧ δ < γ' := by
  obtain ⟨x, rfl⟩ := v_surjective γ
  obtain ⟨y, rfl⟩ := v_surjective γ'
  obtain ⟨c, h₁, h₂⟩ := (O K).exists_valuation_between ValuedField.ne_top h
  exact ⟨v c, h₁, h₂⟩

instance : DenselyOrdered (Γ K) := ⟨fun _ _ => exists_between_Γ⟩

/-- A ball is infinite. -/
theorem infinite_ball (x : K) {ρ : Γ K} (hρ : ρ ≠ 0) : {y : K | v (y - x) < ρ}.Infinite := by
  have h : (Iio ρ).Infinite := (Ioo_infinite (pos_iff_ne_zero.2 hρ)).mono Ioo_subset_Iio_self
  refine fun hfin => h ((hfin.image fun y => v (y - x)).subset fun γ hγ => ?_)
  obtain ⟨y, rfl⟩ := v_surjective γ
  exact ⟨y + x, by simpa using hγ, by simp⟩

/-! ### Subsets of `K` -/

variable {X : Type*} [PlotSpace valLang K X] [IsSort valLang K X]

/-- For a definable family of subsets of `K` there is a number `N` such that for every member `S` of
the family there are at most `N` elements `r` such that membership of `x` in `S` depends only on the
values of the differences `x - r`. -/
theorem exists_roots {S : X → Set K} (hS : Def[K] S) :
    ∃ N : ℕ, ∀ c, ∃ R : Finset K, R.card ≤ N ∧
      ∀ x y, (∀ r ∈ R, v (x - r) = v (y - r)) → (x ∈ S c ↔ y ∈ S c) := by
  classical
  obtain ⟨n, π, hπ, hπ'⟩ := IsSort.exists_param valLang K X
  obtain ⟨q, d, P, Q, θ, -, -, h⟩ := exists_description₁ (hS.comp hπ')
  let p (R : Fin (d + 1) → (Fin n → K) → K) (c : Fin n → K) : Polynomial K :=
    ∑ j, Polynomial.C (R j c) * Polynomial.X ^ (j : ℕ)
  have hp (R : Fin (d + 1) → (Fin n → K) → K) (c : Fin n → K) (x : K) :
      (p R c).eval x = ∑ j, R j c * x ^ (j : ℕ) := by
    simp [p, Polynomial.eval_finsetSum]
  have hdeg (R : Fin (d + 1) → (Fin n → K) → K) (c : Fin n → K) :
      (p R c).roots.toFinset.card ≤ d := by
    refine ((p R c).roots.toFinset_card_le).trans ((p R c).card_roots'.trans ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.2)
  have hval (F : Polynomial K) {x y : K} (hxy : ∀ r ∈ F.roots, v (x - r) = v (y - r)) :
      v (F.eval x) = v (F.eval y) := by
    have h₁ (z : K) : v (F.eval z) = v F.leadingCoeff * (F.roots.map fun r => v (z - r)).prod :=
      ValuationSubring.valuation_eval₂_eq_prod (O K) (RingHom.id K) F z
    rw [h₁, h₁, Multiset.map_congr rfl hxy]
  refine ⟨∑ _i : Fin q, (d + d), fun c => ?_⟩
  obtain ⟨c, rfl⟩ := hπ c
  refine ⟨Finset.univ.biUnion fun i => (p (P i) c).roots.toFinset ∪ (p (Q i) c).roots.toFinset,
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ =>
      (Finset.card_union_le _ _).trans (add_le_add (hdeg _ _) (hdeg _ _))), fun x y hxy => ?_⟩
  rw [h c x, h c y]
  refine iff_of_eq (congrArg θ (Set.ext fun i => ?_))
  have h₁ : v ((p (P i) c).eval x) = v ((p (P i) c).eval y) := hval _ fun r hr =>
    hxy r (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_left _ (by simpa using hr)⟩)
  have h₂ : v ((p (Q i) c).eval x) = v ((p (Q i) c).eval y) := hval _ fun r hr =>
    hxy r (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_right _
      (by simpa using hr)⟩)
  rw [hp, hp] at h₁ h₂
  rw [mem_ofPred_eq, mem_ofPred_eq, h₁, h₂]

omit [Field K] [ValuedField K] [IsAlgClosed K] in
/-- A set with more elements than a finite set `R` has an element outside of the image of `R`. -/
theorem exists_mem_notMem_of_lt_encard {Y : Type*} {S : Set Y} {R : Finset K} {N : ℕ}
    (hR : R.card ≤ N) (f : K → Y) (hS : ¬ S.encard ≤ N) : ∃ y ∈ S, ∀ r ∈ R, f r ≠ y := by
  classical
  by_contra! h
  refine hS ?_
  calc S.encard ≤ (f '' (R : Set K)).encard := encard_le_encard fun y hy => by
        obtain ⟨r, hr, h'⟩ := h y hy
        exact ⟨r, hr, h'⟩
    _ ≤ (R : Set K).encard := encard_image_le f _
    _ ≤ N := by rw [encard_coe_eq_coe_finsetCard]; exact_mod_cast hR

/-- In a definable family of subsets of `K` every member has at most `N` elements or contains a
ball. -/
theorem exists_ball_K {S : X → Set K} (hS : Def[K] S) : ∃ N : ℕ, ∀ c, (S c).encard ≤ N ∨
    ∃ x ∈ S c, ∃ ρ : Γ K, ρ ≠ 0 ∧ ∀ y, v (y - x) < ρ → y ∈ S c := by
  obtain ⟨N, hN⟩ := exists_roots hS
  refine ⟨N, fun c => or_iff_not_imp_left.2 fun hc => ?_⟩
  obtain ⟨R, hR, hRS⟩ := hN c
  obtain ⟨x, hx, hxR⟩ := exists_mem_notMem_of_lt_encard hR id hc
  obtain ⟨ρ, hρ, hρ'⟩ := exists_ne_zero_forall_le (R.finite_toSet.image fun r => v (x - r)) (by
    rintro _ ⟨r, hr, rfl⟩
    exact v_ne_zero (sub_ne_zero.2 (Ne.symm (hxR r hr))))
  refine ⟨x, hx, ρ, hρ, fun y hy => (hRS x y fun r hr => ?_).1 hx⟩
  exact (v_sub_eq_of_lt (hy.trans_le (hρ' _ ⟨r, hr, rfl⟩))).symm

/-- In a definable family of subsets of `K/O` every member has at most `N` elements or contains a
ball. -/
theorem exists_ball_D {S : X → Set (D K)} (hS : Def[K] S) : ∃ N : ℕ, ∀ c, (S c).encard ≤ N ∨
    ∃ x : K, ∃ ρ : Γ K, 1 < ρ ∧ ∀ y, v (y - x) < ρ → mkD y ∈ S c := by
  obtain ⟨N, hN⟩ := exists_roots (S := fun c => {y | mkD y ∈ S c}) (by fun_prop)
  refine ⟨N, fun c => or_iff_not_imp_left.2 fun hc => ?_⟩
  obtain ⟨R, hR, hRS⟩ := hN c
  obtain ⟨b, hb, hbR⟩ := exists_mem_notMem_of_lt_encard hR mkD hc
  obtain ⟨x, rfl⟩ := mkD_surjective b
  obtain ⟨ρ, hρ, hρ'⟩ := exists_one_lt_forall_le (R.finite_toSet.image fun r => v (x - r)) (by
    rintro _ ⟨r, hr, rfl⟩
    exact not_le.1 (mkD_eq_mkD.not.1 (Ne.symm (hbR r hr))))
  refine ⟨x, ρ, hρ, fun y hy => (hRS x y fun r hr => ?_).1 hb⟩
  exact (v_sub_eq_of_lt (hy.trans_le (hρ' _ ⟨r, hr, rfl⟩))).symm

/-- In a definable family of subsets of `K` every member contains or misses all but at most `N`
cosets of the valuation ring. -/
theorem exists_encard_nontrivial_cosets_le {S : X → Set K} (hS : Def[K] S) : ∃ N : ℕ, ∀ c,
    {b : D K | ∃ x y, mkD x = b ∧ mkD y = b ∧ x ∈ S c ∧ y ∉ S c}.encard ≤ N := by
  obtain ⟨N, hN⟩ := exists_roots hS
  refine ⟨N, fun c => ?_⟩
  obtain ⟨R, hR, hRS⟩ := hN c
  by_contra hc
  obtain ⟨b, ⟨x, y, hx, hy, hxS, hyS⟩, hbR⟩ := exists_mem_notMem_of_lt_encard hR mkD hc
  refine hyS ((hRS x y fun r hr => ?_).1 hxS)
  have h₁ : v (y - x) ≤ 1 := mkD_eq_mkD.1 (hy.trans hx.symm)
  have h₂ : 1 < v (x - r) := not_le.1 (mkD_eq_mkD.not.1 fun h => hbR r hr (h.symm.trans hx))
  exact (v_sub_eq_of_lt (h₁.trans_lt h₂)).symm

/-- In a definable family of subsets of the residue field every member has at most `N` elements or a
complement with at most `N` elements. -/
theorem exists_encard_le_k {S : X → Set (k K)} (hS : Def[K] S) : ∃ N : ℕ, ∀ c,
    (S c).encard ≤ N ∨ (S c)ᶜ.encard ≤ N := by
  obtain ⟨N, hN⟩ := exists_roots (S := fun c => {y | rs y ∈ S c}) (by fun_prop)
  refine ⟨N, fun c => or_iff_not_imp_left.2 fun hc => ?_⟩
  obtain ⟨R, hR, hRS⟩ := hN c
  obtain ⟨α, hα, hαR⟩ := exists_mem_notMem_of_lt_encard hR rs hc
  by_contra hc'
  obtain ⟨β, hβ, hβR⟩ := exists_mem_notMem_of_lt_encard hR rs hc'
  obtain ⟨x, hx, rfl⟩ := exists_rs_eq α
  obtain ⟨y, hy, rfl⟩ := exists_rs_eq β
  refine hβ ((hRS x y fun r hr => ?_).1 hα)
  rcases le_or_gt (v r) 1 with hr' | hr'
  · have key (z : K) (hz : v z ≤ 1) (h : rs r ≠ rs z) : v (z - r) = 1 :=
      le_antisymm ((v.map_sub z r).trans (max_le hz hr'))
        (not_lt.1 fun h' => h ((rs_eq_rs hz hr').2 h').symm)
    rw [key x hx (hαR r hr), key y hy (hβR r hr)]
  · rw [v.map_sub_eq_of_lt_right (hx.trans_lt hr'), v.map_sub_eq_of_lt_right (hy.trans_lt hr')]

/-! ### Subsets of the value group -/

/-- For a comparison of two monomials in an element `γ` of the value group there is an element `g`
such that only the position of `γ` with respect to `g` matters. -/
theorem exists_threshold (a b : Γ K) (m m' : ℕ) : ∃ g : Γ K, ∀ γ γ' : Γ K, γ ≠ 0 → γ' ≠ 0 →
    (g ≤ γ ↔ g ≤ γ') → (γ ≤ g ↔ γ' ≤ g) →
      (a * γ ^ m ≤ b * γ ^ m' ↔ a * γ' ^ m ≤ b * γ' ^ m') := by
  obtain ⟨a, rfl⟩ := v_surjective a
  obtain ⟨b, rfl⟩ := v_surjective b
  obtain ⟨g, hg⟩ := ValuationSubring.exists_threshold (V := O K) (W := O K) (ι := RingHom.id K)
    (ψ := RingHom.id K) (fun _ _ => Iff.rfl) a b m m'
  refine ⟨v g, fun γ γ' hγ hγ' h₁ h₂ => ?_⟩
  obtain ⟨x, rfl⟩ := v_surjective γ
  obtain ⟨y, rfl⟩ := v_surjective γ'
  exact hg x y ((map_ne_zero _).1 hγ) ((map_ne_zero _).1 hγ') ⟨h₁, h₂⟩

omit [IsAlgClosed K] in
/-- The comparison of two maxima. -/
theorem sup_le_sup_iff {I : Type*} [Fintype I] [Nonempty I] {f g : I → Γ K} :
    Finset.univ.sup f ≤ Finset.univ.sup g ↔ ∀ i, ∃ j, f i ≤ g j := by
  constructor
  · intro h i
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g
    exact ⟨j, hj ▸ (Finset.le_sup (Finset.mem_univ i)).trans h⟩
  · exact fun h => Finset.sup_le fun i _ => (h i).elim fun j hj =>
      hj.trans (Finset.le_sup (Finset.mem_univ j))

/-- **The value group is o-minimal.** For a definable family of subsets of the value group there is
a number `N` such that for every member `S` of the family there are at most `N` elements of the
value group such that membership of `γ` in `S` depends only on the position of `γ` with respect to
these elements. -/
theorem exists_thresholds {S : X → Set (Γ K)} (hS : Def[K] S) :
    ∃ N : ℕ, ∀ c, ∃ G : Finset (Γ K), G.card ≤ N ∧ ∀ γ γ',
      (∀ g ∈ G, (g ≤ γ ↔ g ≤ γ') ∧ (γ ≤ g ↔ γ' ≤ g)) → (γ ∈ S c ↔ γ' ∈ S c) := by
  classical
  obtain ⟨n, π, hπ, hπ'⟩ := IsSort.exists_param valLang K X
  have hS' : Def[K] fun c => {x : K | v x ∈ S (π c)} := by
    have := hS.comp hπ'
    fun_prop
  obtain ⟨q, d, P, Q, θ, -, -, h⟩ := exists_description₁ hS'
  let I := Fin q × Fin (d + 1) × Fin (d + 1)
  refine ⟨Fintype.card I + 1, fun c => ?_⟩
  obtain ⟨c, rfl⟩ := hπ c
  -- the condition `γ ∈ S c` in terms of monomials in `γ`
  have h₁ (γ : Γ K) : γ ∈ S (π c) ↔ θ {i | ∀ j, ∃ j', v (P i j c) * γ ^ (j : ℕ) ≤
      v (Q i j' c) * γ ^ (j' : ℕ)} := by
    obtain ⟨a, rfl⟩ := v_surjective γ
    obtain ⟨x, hx, hx'⟩ := exists_v_sum_eq (d := d) (Sum.elim (fun i j => P i j c) fun i j =>
      Q i j c) a
    rw [← hx]
    refine (h c x).trans (iff_of_eq (congrArg θ (Set.ext fun i => ?_)))
    have hP := hx' (.inl i)
    have hQ := hx' (.inr i)
    simp only [Sum.elim_inl, Sum.elim_inr] at hP hQ
    rw [mem_ofPred_eq, mem_ofPred_eq, hP, hQ, sup_le_sup_iff, hx]
  choose g hg using fun x : I =>
    exists_threshold (v (P x.1 x.2.1 c)) (v (Q x.1 x.2.2 c)) (x.2.1 : ℕ) (x.2.2 : ℕ)
  refine ⟨insert 0 (Finset.univ.image g), (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans (Finset.card_univ).le) 1),
    fun γ γ' hγ => ?_⟩
  have h₀ : γ = 0 ↔ γ' = 0 := by simpa using (hγ 0 (Finset.mem_insert_self _ _)).2
  by_cases hγ₀ : γ = 0
  · rw [hγ₀, h₀.1 hγ₀]
  rw [h₁, h₁]
  refine iff_of_eq (congrArg θ (Set.ext fun i => forall_congr' fun j => exists_congr fun j' => ?_))
  have h₂ := hγ (g (i, j, j')) (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  exact hg (i, j, j') γ γ' hγ₀ (h₀.not.1 hγ₀) h₂.1 h₂.2

/-- In a definable family of subsets of the value group every member has at most `N` elements or
contains an interval. -/
theorem exists_interval_Γ {S : X → Set (Γ K)} (hS : Def[K] S) : ∃ N : ℕ, ∀ c,
    (S c).encard ≤ N ∨ ∃ γ γ', γ < γ' ∧ Icc γ γ' ⊆ S c := by
  classical
  obtain ⟨N, hN⟩ := exists_thresholds hS
  refine ⟨(N + 1) * (N + 1), fun c => or_iff_not_imp_left.2 fun hc => ?_⟩
  obtain ⟨G, hG, hGS⟩ := hN c
  -- two elements with the same number of elements of `G` below them
  let f (γ : Γ K) : Fin (N + 1) × Fin (N + 1) :=
    (⟨(G.filter (· ≤ γ)).card, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hG)⟩,
      ⟨(G.filter (· < γ)).card, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hG)⟩)
  obtain ⟨γ, hγ, γ', hγ', hne, hf⟩ : ∃ γ ∈ S c, ∃ γ' ∈ S c, γ ≠ γ' ∧ f γ = f γ' := by
    by_contra! h
    refine hc ?_
    have h₁ : (f '' S c).encard = (S c).encard := InjOn.encard_image fun γ hγ γ' hγ' h' =>
      by_contra fun h₂ => h γ hγ γ' hγ' h₂ h'
    rw [← h₁]
    refine (encard_le_encard (subset_univ _)).trans ?_
    rw [encard_univ]
    simp
  wlog hlt : γ < γ' generalizing γ γ'
  · exact this γ' hγ' γ hγ hne.symm hf.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  refine ⟨γ, γ', hlt, fun δ hδ => (hGS γ δ fun g hg => ?_).1 hγ⟩
  have h₁ : G.filter (· ≤ γ) = G.filter (· ≤ γ') := Finset.eq_of_subset_of_card_le
    (fun g hg => by
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨hg.1, hg.2.trans hlt.le⟩) (Fin.ext_iff.1 (congrArg Prod.fst hf)).ge
  have h₂ : G.filter (· < γ) = G.filter (· < γ') := Finset.eq_of_subset_of_card_le
    (fun g hg => by
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨hg.1, hg.2.trans hlt⟩) (Fin.ext_iff.1 (congrArg Prod.snd hf)).ge
  have h₁' : g ≤ γ ↔ g ≤ γ' := by
    simpa [hg] using Finset.ext_iff.1 h₁ g
  have h₂' : g < γ ↔ g < γ' := by
    simpa [hg] using Finset.ext_iff.1 h₂ g
  refine ⟨⟨fun h => h.trans hδ.1, fun h => h₁'.2 (h.trans hδ.2)⟩, ?_⟩
  rw [← not_lt, ← not_lt]
  exact not_congr ⟨fun h => h.trans_le hδ.1, fun h => h₂'.2 (h.trans_le hδ.2)⟩

/-! ### Annuli -/

/-- For a definable subset `S` of `K` and a point `a` there are finitely many radii such that for
all `x` whose distance from `a` is none of them, membership in `S` depends only on the position of
the distance with respect to them. -/
theorem exists_radii {S : Set K} (hS : DefSet[K] S) (a : K) : ∃ s : Set (Γ K), s.Finite ∧
    ∀ x y, v (x - a) ∉ s → (∀ γ ∈ s, (γ < v (x - a) ↔ γ < v (y - a)) ∧
      (v (x - a) < γ ↔ v (y - a) < γ)) → (x ∈ S ↔ y ∈ S) := by
  classical
  obtain ⟨N, hN⟩ := exists_roots (X := K) (S := fun _ => S) (by fun_prop (disch := assumption))
  obtain ⟨R, -, hR⟩ := hN 0
  obtain ⟨N', hN'⟩ := exists_thresholds (X := K)
    (S := fun _ => {γ : Γ K | ∃ x, v (x - a) = γ ∧ x ∈ S}) (by fun_prop (disch := assumption))
  obtain ⟨G, -, hG⟩ := hN' 0
  let s : Set (Γ K) := (fun r => v (r - a)) '' R ∪ G
  -- membership in `S` depends only on the distance from `a`
  have key (z : K) (hz : v (z - a) ∉ s) (r : K) (hr : r ∈ R) :
      v (z - r) = max (v (z - a)) (v (r - a)) := by
    have h₂ : z - r = (z - a) - (r - a) := by ring
    rcases lt_trichotomy (v (r - a)) (v (z - a)) with h₃ | h₃ | h₃
    · rw [h₂, v.map_sub_eq_of_lt_left h₃, max_eq_left h₃.le]
    · exact (hz (.inl ⟨r, hr, h₃⟩)).elim
    · rw [h₂, v.map_sub_eq_of_lt_right h₃, max_eq_right h₃.le]
  have h₁ (x y : K) (hx : v (x - a) ∉ s) (hxy : v (x - a) = v (y - a)) : x ∈ S ↔ y ∈ S :=
    hR x y fun r hr => by rw [key x hx r hr, key y (hxy ▸ hx) r hr, hxy]
  refine ⟨s, (R.finite_toSet.image _).union G.finite_toSet, fun x y hx hxy => ?_⟩
  have hy : v (y - a) ∉ s := fun h => by
    rcases lt_trichotomy (v (x - a)) (v (y - a)) with h' | h' | h'
    · exact lt_irrefl _ ((hxy _ h).2.1 h')
    · exact hx (h' ▸ h)
    · exact lt_irrefl _ ((hxy _ h).1.1 h')
  have h₂ : v (x - a) ∈ {γ : Γ K | ∃ x, v (x - a) = γ ∧ x ∈ S} ↔
      v (y - a) ∈ {γ : Γ K | ∃ x, v (x - a) = γ ∧ x ∈ S} := by
    refine hG _ _ fun γ hγ => ?_
    have h₃ := hxy γ (.inr hγ)
    exact ⟨by rw [← not_lt, ← not_lt, h₃.2], by rw [← not_lt, ← not_lt, h₃.1]⟩
  constructor
  · intro h
    obtain ⟨z, hz, hzS⟩ := h₂.1 ⟨x, rfl, h⟩
    exact (h₁ y z hy hz.symm).2 hzS
  · intro h
    obtain ⟨z, hz, hzS⟩ := h₂.2 ⟨y, rfl, h⟩
    exact (h₁ x z hx hz.symm).2 hzS

/-- A definable subset of `K` contains or misses all elements whose distance from `a` is smaller
than `g` and larger than some `ρ < g`. -/
theorem exists_annulus {S : Set K} (hS : DefSet[K] S) (a : K) {g : Γ K} (hg : g ≠ 0) :
    ∃ ρ < g, (∀ x, ρ < v (x - a) → v (x - a) < g → x ∈ S) ∨
      ∀ x, ρ < v (x - a) → v (x - a) < g → x ∉ S := by
  obtain ⟨s, hs, h⟩ := exists_radii hS a
  obtain ⟨ρ, hρ, h'⟩ := exists_lt_forall_le hs hg
  refine ⟨ρ, hρ, ?_⟩
  by_contra! hcon
  obtain ⟨⟨x, hx, hx', hxS⟩, y, hy, hy', hyS⟩ := hcon
  refine hxS ((h x y (fun hxs => (h' _ hxs hx').not_gt hx) fun γ hγ => ?_).2 hyS)
  rcases lt_or_ge γ g with h₃ | h₃
  · have h₄ := h' _ hγ h₃
    exact ⟨iff_of_true (h₄.trans_lt hx) (h₄.trans_lt hy),
      iff_of_false (h₄.trans hx.le).not_gt (h₄.trans hy.le).not_gt⟩
  · exact ⟨iff_of_false (hx'.le.trans h₃).not_gt (hy'.le.trans h₃).not_gt,
      iff_of_true (hx'.trans_le h₃) (hy'.trans_le h₃)⟩

/-- A definable subset of `K` contains or misses all elements of a sufficiently large value. -/
theorem exists_annulus_top {S : Set K} (hS : DefSet[K] S) :
    ∃ ρ : Γ K, (∀ x, ρ < v x → x ∈ S) ∨ ∀ x, ρ < v x → x ∉ S := by
  obtain ⟨s, hs, h⟩ := exists_radii hS 0
  obtain ⟨ρ, -, h'⟩ := Set.exists_max_image (insert 0 s) id (hs.insert 0) ⟨0, mem_insert _ _⟩
  have h'' (γ) (hγ : γ ∈ s) : γ ≤ ρ := h' γ (mem_insert_of_mem _ hγ)
  refine ⟨ρ, ?_⟩
  by_contra! hcon
  obtain ⟨⟨x, hx, hxS⟩, y, hy, hyS⟩ := hcon
  refine hxS ((h x y (fun hxs => (h'' _ hxs).not_gt (by simpa using hx)) fun γ hγ => ?_).2 hyS)
  rw [sub_zero, sub_zero]
  have h₄ := h'' _ hγ
  exact ⟨iff_of_true (h₄.trans_lt hx) (h₄.trans_lt hy),
    iff_of_false (h₄.trans hx.le).not_gt (h₄.trans hy.le).not_gt⟩

end AlgClosed

end P0021
