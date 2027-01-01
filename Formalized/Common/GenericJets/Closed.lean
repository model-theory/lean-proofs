module

public import Formalized.Common.GenericJets.Defs

/-!
# Closed sets and minimal sets of points

This file is about an arbitrary pregeometry `c` on a type `α` and an arbitrary map `x` that assigns
to every point `P` a sequence `x P 0, x P 1, …` of elements of `α`, its coordinates. It uses only
the rules for ranks from `Formalized.Common.PregeometryRank`. For the application see
`Formalized.Common.GenericJets.Defs`.

Suppose that every finite set `Y` of points has for every `h` at least the rank `h * #Y`
(`IsGenericGeometry`). For a finite set `C` the numbers `rk (jets h Y / C) - h * #Y` are bounded
below by `- #C`. The pairs `(h, Y)` where the minimum is taken (`IsMin`) have simple properties: `h`
may be replaced by a larger number, and for a fixed `h` the sets `Y` are closed under unions. The
least closed set `hull C` consists of the elements of `α` that are in the closure of `C` and the
coordinates of such a set `Y` (`mem_hull_iff_isMin`).

For a closed set `A` and an element `e` outside of `A` the same is true over `A ∪ {e}` with the good
sets of points (`IsGood`) in place of the minimal sets (`mem_hull_iff_isGood`).
-/

@[expose] public section

open Set

namespace GenericJets

variable {α Pt : Type*}

/-! ### Coordinates -/

theorem jets_finite (x : Pt → ℕ → α) (o : Pt → ℕ) (Y : Finset Pt) : (jets x o Y).Finite := by
  refine (Y.finite_toSet.biUnion fun P _ => (finite_Iic (o P)).image (x P)).subset ?_
  rintro a ⟨P, hP, i, hi, rfl⟩
  exact mem_biUnion hP ⟨i, hi, rfl⟩

@[simp] theorem jets_empty (x : Pt → ℕ → α) (o : Pt → ℕ) : jets x o ∅ = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, hP, _⟩ => Finset.notMem_empty _ hP

theorem jets_union [DecidableEq Pt] (x : Pt → ℕ → α) (o : Pt → ℕ) (Y Z : Finset Pt) :
    jets x o (Y ∪ Z) = jets x o Y ∪ jets x o Z := by
  ext a
  simp only [jets, Finset.mem_union, or_and_right, exists_or, mem_ofPred_eq, mem_union]

theorem jets_mono {x : Pt → ℕ → α} {o o' : Pt → ℕ} {Y Z : Finset Pt} (hY : Y ⊆ Z)
    (ho : ∀ P ∈ Y, o P ≤ o' P) : jets x o Y ⊆ jets x o' Z := by
  rintro a ⟨P, hP, i, hi, rfl⟩
  exact ⟨P, hY hP, i, hi.trans (ho P hP), rfl⟩

theorem mem_jets {x : Pt → ℕ → α} {o : Pt → ℕ} {Y : Finset Pt} {P : Pt} (hP : P ∈ Y) {i : ℕ}
    (hi : i ≤ o P) : x P i ∈ jets x o Y :=
  ⟨P, hP, i, hi, rfl⟩

/-! ### Closed sets -/

variable {c : ClosureOperator (Set α)} {x : Pt → ℕ → α}

/-- The coordinates of points of a closed set are in this set. -/
theorem IsJetClosed.jets_subset {A : Set α} (hA : IsJetClosed c x A) {Y : Finset Pt}
    (hY : ∀ P ∈ Y, x P 0 ∈ A) (o : Pt → ℕ) : jets x o Y ⊆ A := by
  rintro a ⟨P, hP, i, -, rfl⟩
  exact hA.jet_mem P (hY P hP) i

theorem subset_hull (A : Set α) : A ⊆ hull c x A := fun _ ha _ hB => hB.2 ha

theorem hull_min {A B : Set α} (hB : IsJetClosed c x B) (h : A ⊆ B) : hull c x A ⊆ B :=
  sInter_subset_of_mem ⟨hB, h⟩

theorem hull_mono {A B : Set α} (h : A ⊆ B) : hull c x A ⊆ hull c x B :=
  fun _ ha D hD => ha D ⟨hD.1, h.trans hD.2⟩

theorem IsJetClosed.hull_eq {A : Set α} (hA : IsJetClosed c x A) : hull c x A = A :=
  (hull_min hA subset_rfl).antisymm (subset_hull A)

section

variable (hc : c.IsPregeometry)

include hc

/-- The hull is closed: the intersection of closed sets is closed. -/
theorem isJetClosed_hull (A : Set α) : IsJetClosed c x (hull c x A) := by
  classical
  refine ⟨fun a ha B hB => hB.1.closure_subset (c.monotone (hull_min hB.1 hB.2) ha),
    fun P hP i B hB => hB.1.jet_mem P (hP B hB) i, fun Y h => ?_⟩
  induction Y using Finset.strongInduction with
  | H Y ih =>
    intro ⟨P, hP⟩ hY
    -- a closed set `B` that does not contain the point `P`
    obtain ⟨B, hB, hPB⟩ : ∃ B, (IsJetClosed c x B ∧ A ⊆ B) ∧ x P 0 ∉ B := by
      by_contra! hcon
      exact hY P hP fun B hB => hcon B hB
    have hf (Z : Finset Pt) : (jets x (fun _ => h) Z).Finite := jets_finite _ _ _
    have h1 := hB.1.lt_rk {Q ∈ Y | x Q 0 ∉ B} h ⟨P, Finset.mem_filter.2 ⟨hP, hPB⟩⟩
      fun Q hQ => (Finset.mem_filter.1 hQ).2
    have h2 : {Q ∈ Y | x Q 0 ∈ B}.card * h ≤
        c.rk (hull c x A) (jets x (fun _ => h) {Q ∈ Y | x Q 0 ∈ B}) := by
      rcases Finset.eq_empty_or_nonempty {Q ∈ Y | x Q 0 ∈ B} with h0 | h0
      · simp [h0]
      · exact (ih _ (Finset.filter_ssubset.2 ⟨P, hP, hPB⟩) h0
          fun Q hQ => hY Q (Finset.mem_of_mem_filter Q hQ)).le
    have h3 := hc.rk_union (A := hull c x A) (hf {Q ∈ Y | x Q 0 ∈ B}) (hf {Q ∈ Y | x Q 0 ∉ B})
    rw [← jets_union, Finset.filter_union_filter_not_eq] at h3
    have h4 := hc.rk_anti (A := hull c x A ∪ jets x (fun _ => h) {Q ∈ Y | x Q 0 ∈ B}) (B := B)
      (hf {Q ∈ Y | x Q 0 ∉ B}) ((union_subset (hull_min hB.1 hB.2)
        (hB.1.jets_subset (fun Q hQ => (Finset.mem_filter.1 hQ).2) fun _ => h)).trans
          (c.le_closure B))
    have h5 := Finset.card_filter_add_card_filter_not (s := Y) fun Q => x Q 0 ∈ B
    rw [← h5, add_mul, h3]
    omega

/-- A finite set `S` has over a finite subset of `K`, and over all sets between this subset and `K`,
the same rank as over `K`. -/
theorem exists_finite_base (K : Set α) {S : Set α} (hS : S.Finite) :
    ∃ K₀ ⊆ K, K₀.Finite ∧ ∀ K', K₀ ⊆ K' → c.rk K' S ≤ c.rk K S := by
  obtain ⟨I, hI⟩ := hc.exists_isBasisOver K S
  have hIf : I.Finite := hS.subset hI.subset
  have h (s : α) (hs : s ∈ S) : ∃ F ⊆ K, F.Finite ∧ s ∈ c (F ∪ I) := by
    obtain ⟨F, hF, hFf, hsF⟩ := hc.isFinitary _ (hI.subset_closure hs)
    refine ⟨F ∩ K, inter_subset_right, hFf.inter_of_left K, c.monotone (fun a ha => ?_) hsF⟩
    exact (hF ha).imp (fun h => ⟨ha, h⟩) _root_.id
  choose! F hF hFf hsF using h
  refine ⟨⋃ s ∈ S, F s, iUnion₂_subset hF, hS.biUnion hFf, fun K' hK' => ?_⟩
  rw [hc.rk_eq_ncard hIf hI]
  refine (hc.rk_mono hIf fun s hs => ?_).trans (ClosureOperator.rk_le_ncard hIf)
  exact c.monotone (union_subset_union_left I ((subset_iUnion₂ s hs).trans hK')) (hsF s hs)

/-- The rank is submodular. -/
theorem rk_union_add_le {A S T U : Set α} (hS : S.Finite) (hT : T.Finite) (hUS : U ⊆ S)
    (hUT : U ⊆ T) : c.rk A (S ∪ T) + c.rk A U ≤ c.rk A S + c.rk A T := by
  have h1 := hc.rk_union (A := A) hS hT
  have h2 := hc.rk_union (A := A) (hT.subset hUT) hT
  rw [union_eq_self_of_subset_left hUT] at h2
  have h3 := hc.rk_anti (A := A ∪ U) (B := A ∪ S) hT
    ((union_subset_union_right A hUS).trans (c.le_closure _))
  omega

/-- If `h` is replaced by a larger number for the points of `Y`, then the rank increases by at most
one for every new coordinate. -/
theorem rk_union_jets_le {K S : Set α} (hS : S.Finite) {Y : Finset Pt} {o o' : Pt → ℕ}
    (h : ∀ P ∈ Y, o P ≤ o' P) :
    c.rk K (S ∪ jets x o' Y) + ∑ P ∈ Y, o P ≤ c.rk K (S ∪ jets x o Y) + ∑ P ∈ Y, o' P := by
  classical
  -- the new coordinates
  let N : Finset α := (Y.sigma fun P => Finset.Ioc (o P) (o' P)).image fun s => x s.1 s.2
  have hN : N.card ≤ ∑ P ∈ Y, (o' P - o P) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_sigma]
    exact (Finset.sum_congr rfl fun P _ => Nat.card_Ioc _ _).le
  have hsum : ∑ P ∈ Y, (o' P - o P) + ∑ P ∈ Y, o P = ∑ P ∈ Y, o' P := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P hP => Nat.sub_add_cancel (h P hP)
  have hf := hS.union (jets_finite x o Y)
  have h1 : c.rk K (S ∪ jets x o' Y) ≤ c.rk K (S ∪ jets x o Y ∪ N) := by
    refine hc.rk_mono (hf.union N.finite_toSet) (Subset.trans ?_
      (subset_union_right.trans (c.le_closure _)))
    refine union_subset (subset_union_left.trans subset_union_left) ?_
    rintro a ⟨P, hP, i, hi, rfl⟩
    rcases le_or_gt i (o P) with h2 | h2
    · exact .inl (.inr ⟨P, hP, i, h2, rfl⟩)
    · exact .inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨P, i⟩,
        Finset.mem_sigma.2 ⟨hP, Finset.mem_Ioc.2 ⟨h2, hi⟩⟩, rfl⟩))
  have h2 := hc.rk_union (A := K) hf N.finite_toSet
  have h3 := ClosureOperator.rk_le_ncard (c := c) (A := K ∪ (S ∪ jets x o Y)) N.finite_toSet
  rw [ncard_coe_finset] at h3
  omega

/-- The case of constant orders. -/
theorem rk_jets_le {K S : Set α} (hS : S.Finite) (Y : Finset Pt) {h h' : ℕ} (hh : h ≤ h') :
    c.rk K (S ∪ jets x (fun _ => h') Y) + Y.card * h ≤
      c.rk K (S ∪ jets x (fun _ => h) Y) + Y.card * h' := by
  simpa only [Finset.sum_const, smul_eq_mul] using
    rk_union_jets_le hc (K := K) hS (o := fun _ => h) (o' := fun _ => h') fun _ _ => hh

/-- Points outside of a closed set `A` and an element `e` outside of `A`: the rank over `A`, for
orders that may depend on the point. -/
theorem IsJetClosed.lt_rk_insert {A : Set α} (hA : IsJetClosed c x A) {e : α} (he : e ∉ A)
    {Y : Finset Pt} (hY : ∀ P ∈ Y, x P 0 ∉ A) (o : Pt → ℕ) :
    ∑ P ∈ Y, o P < c.rk A ({e} ∪ jets x o Y) := by
  have he' : e ∉ c A := fun h => he (hA.closure_subset h)
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · rw [jets_empty, union_empty, hc.rk_singleton_of_notMem he']
    simp
  · have h1 := hA.lt_rk Y (Y.sup o) hne hY
    have h2 := rk_union_jets_le hc (K := A) (S := {e}) (finite_singleton e) (x := x) (Y := Y)
      (o := o) (o' := fun _ => Y.sup o) fun P hP => Finset.le_sup hP
    have h3 : c.rk A (jets x (fun _ => Y.sup o) Y) ≤
        c.rk A ({e} ∪ jets x (fun _ => Y.sup o) Y) :=
      hc.rk_mono ((finite_singleton e).union (jets_finite _ _ _))
        ((subset_union_right.trans subset_union_right).trans (c.le_closure _))
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega

/-! ### Minimal sets -/

variable {C : Set α} {h : ℕ} {Y Y' : Finset Pt}

theorem IsMin.mono_order (hY : IsMin c x C h Y) {h' : ℕ} (hh : h ≤ h') : IsMin c x C h' Y := by
  intro h₁ Y₁
  have h1 := rk_jets_le hc (K := C) (S := ∅) (x := x) finite_empty Y hh
  have h2 := hY h₁ Y₁
  rw [empty_union, empty_union] at h1
  omega

theorem IsMin.union [DecidableEq Pt] (hY : IsMin c x C h Y) (hY' : IsMin c x C h Y') :
    IsMin c x C h (Y ∪ Y') := by
  intro h₁ Y₁
  have h1 := hY h₁ Y₁
  have h2 := hY' h (Y ∩ Y')
  have h3 := rk_union_add_le hc (A := C) (jets_finite x (fun _ => h) Y)
    (jets_finite x (fun _ => h) Y') (U := jets x (fun _ => h) (Y ∩ Y'))
    (jets_mono Finset.inter_subset_left fun _ _ => le_rfl)
    (jets_mono Finset.inter_subset_right fun _ _ => le_rfl)
  have h4 := congrArg (· * h) (Finset.card_union_add_card_inter Y Y')
  simp only [add_mul] at h4
  rw [jets_union]
  omega

theorem IsMin.insert [DecidableEq Pt] (hY : IsMin c x C h Y) {P : Pt}
    (hP : x P 0 ∈ c (C ∪ jets x (fun _ => h) Y)) : IsMin c x C h (insert P Y) := by
  classical
  by_cases hPY : P ∈ Y
  · rwa [Finset.insert_eq_of_mem hPY]
  intro h₁ Y₁
  have h1 := hY h₁ Y₁
  -- the other coordinates of `P`
  let N : Finset α := (Finset.Ioc 0 h).image (x P)
  have hN : N.card ≤ h := Finset.card_image_le.trans (by simp)
  have hf := jets_finite x (fun _ => h) Y
  have h2 : c.rk C (jets x (fun _ => h) (Insert.insert P Y)) ≤
      c.rk C (jets x (fun _ => h) Y ∪ N) := by
    refine hc.rk_mono (hf.union N.finite_toSet) ?_
    rintro a ⟨Q, hQ, i, hi, rfl⟩
    rcases Finset.mem_insert.1 hQ with rfl | hQ
    · rcases i.eq_zero_or_pos with rfl | hi0
      · exact c.monotone (union_subset_union_right C subset_union_left) hP
      · exact c.le_closure _ (.inr (.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _
          (Finset.mem_Ioc.2 ⟨hi0, hi⟩)))))
    · exact c.le_closure _ (.inr (.inl ⟨Q, hQ, i, hi, rfl⟩))
  have h3 := hc.rk_union (A := C) hf N.finite_toSet
  have h4 := ClosureOperator.rk_le_ncard (c := c) (A := C ∪ jets x (fun _ => h) Y) N.finite_toSet
  rw [ncard_coe_finset] at h4
  rw [Finset.card_insert_of_notMem hPY, add_mul, one_mul]
  omega

omit hc in
theorem IsMin.of_rk_le (hY : IsMin c x C h Y) (hcard : Y'.card = Y.card)
    (hrk : c.rk C (jets x (fun _ => h) Y') ≤ c.rk C (jets x (fun _ => h) Y)) :
    IsMin c x C h Y' := by
  intro h₁ Y₁
  have h1 := hY h₁ Y₁
  rw [hcard]
  omega

omit hc in
/-- The least value of `rk (jets h Y / C) - h * #Y` is not positive. -/
theorem IsMin.rk_le (hY : IsMin c x C h Y) :
    c.rk C (jets x (fun _ => h) Y) ≤ Y.card * h := by
  have h1 := hY 0 ∅
  have h2 := ClosureOperator.rk_le_ncard (c := c) (A := C) (jets_finite x (fun _ => 0) ∅)
  rw [jets_empty, ncard_empty] at h2
  rw [jets_empty] at h1
  omega

/-- The rank of a minimal set, for orders that may depend on the point. -/
theorem IsMin.rk_add_le (hY : IsMin c x C h Y) (o : Pt → ℕ) :
    c.rk C (jets x (fun _ => h) Y) + ∑ P ∈ Y, o P ≤ c.rk C (jets x o Y) + Y.card * h := by
  have h1 := hY (Y.sup o) Y
  have h2 := rk_union_jets_le hc (K := C) (S := ∅) finite_empty (x := x) (Y := Y) (o := o)
    (o' := fun _ => Y.sup o) fun P hP => Finset.le_sup hP
  rw [Finset.sum_const, smul_eq_mul, empty_union, empty_union] at h2
  omega

/-- The points of a minimal set are in every closed set that contains `C`. -/
theorem IsMin.mem_of_isJetClosed (hY : IsMin c x C h Y) {A : Set α} (hA : IsJetClosed c x A)
    (hCA : C ⊆ A) : ∀ P ∈ Y, x P 0 ∈ A := by
  classical
  by_contra! hcon
  obtain ⟨P, hP, hPA⟩ := hcon
  have hf (Z : Finset Pt) : (jets x (fun _ => h) Z).Finite := jets_finite _ _ _
  have h1 := hA.lt_rk {Q ∈ Y | x Q 0 ∉ A} h ⟨P, Finset.mem_filter.2 ⟨hP, hPA⟩⟩
    fun Q hQ => (Finset.mem_filter.1 hQ).2
  have h2 := hY h {Q ∈ Y | x Q 0 ∈ A}
  have h3 := hc.rk_union (A := C) (hf {Q ∈ Y | x Q 0 ∈ A}) (hf {Q ∈ Y | x Q 0 ∉ A})
  rw [← jets_union, Finset.filter_union_filter_not_eq] at h3
  have h4 := hc.rk_anti (A := C ∪ jets x (fun _ => h) {Q ∈ Y | x Q 0 ∈ A}) (B := A)
    (hf {Q ∈ Y | x Q 0 ∉ A}) ((union_subset hCA (hA.jets_subset
      (fun Q hQ => (Finset.mem_filter.1 hQ).2) fun _ => h)).trans (c.le_closure A))
  have h5 := congrArg (· * h) (Finset.card_filter_add_card_filter_not (s := Y) fun Q => x Q 0 ∈ A)
  simp only [add_mul] at h5
  omega

/-- For a finite set `C` there is a minimal set, and it may contain given points in `C`. -/
theorem exists_isMin (hG : IsGenericGeometry c x) (hC : C.Finite) (Z : Finset Pt)
    (hZ : ∀ P ∈ Z, x P 0 ∈ C) : ∃ h Y, IsMin c x C h Y ∧ Z ⊆ Y := by
  classical
  -- the numbers `rk (jets h Y / C) - h * #Y` are bounded below
  have hb (h : ℕ) (Y : Finset Pt) :
      Y.card * h ≤ c.rk C (jets x (fun _ => h) Y) + c.rk ∅ C := by
    have h1 := hc.rk_union (A := ∅) hC (jets_finite x (fun _ => h) Y)
    have h2 := hc.rk_mono (A := ∅) (S := jets x (fun _ => h) Y)
      (hC.union (jets_finite x (fun _ => h) Y))
      ((subset_union_right.trans subset_union_right).trans (c.le_closure _))
    have h3 := hG Y h
    rw [empty_union] at h1
    omega
  let f : ℕ × Finset Pt → ℕ := fun p =>
    c.rk C (jets x (fun _ => p.1) p.2) + c.rk ∅ C - p.2.card * p.1
  obtain ⟨⟨h, Y⟩, hmin⟩ : ∃ p, ∀ q, f p ≤ f q := ⟨Function.argmin f, fun q =>
    Function.argmin_le f q⟩
  have hY : IsMin c x C h Y := fun h' Y' => by
    have h1 := hmin (h', Y')
    have h2 := hb h Y
    have h3 := hb h' Y'
    simp only [f] at h1
    omega
  clear hmin
  -- add the given points
  refine ⟨h, Y ∪ Z, ?_, Finset.subset_union_right⟩
  induction Z using Finset.induction_on with
  | empty => rwa [Finset.union_empty]
  | insert P Z _ ih =>
    rw [Finset.union_insert]
    exact (ih fun Q hQ => hZ Q (Finset.mem_insert_of_mem hQ)).insert hc
      (c.le_closure _ (.inl (hZ P (Finset.mem_insert_self P Z))))

/-- Finitely many elements that are in the closure of `C` and minimal sets are in the closure of `C`
and one minimal set. -/
theorem exists_isMin_of_finite (hG : IsGenericGeometry c x) (hC : C.Finite) {K : Set α}
    (hK : K.Finite) (h : ∀ a ∈ K, ∃ h Y, IsMin c x C h Y ∧ a ∈ c (C ∪ jets x (fun _ => h) Y)) :
    ∃ h Y, IsMin c x C h Y ∧ K ⊆ c (C ∪ jets x (fun _ => h) Y) := by
  classical
  induction K, hK using Set.Finite.induction_on with
  | empty =>
    obtain ⟨h, Y, hY, -⟩ := exists_isMin hc hG hC ∅ (by simp)
    exact ⟨h, Y, hY, empty_subset _⟩
  | insert _ _ ih =>
    obtain ⟨h₁, Y₁, hY₁, h1⟩ := ih fun a ha => h a (mem_insert_of_mem _ ha)
    obtain ⟨h₂, Y₂, hY₂, h2⟩ := h _ (mem_insert _ _)
    refine ⟨max h₁ h₂, Y₁ ∪ Y₂, (hY₁.mono_order hc (le_max_left _ _)).union hc
      (hY₂.mono_order hc (le_max_right _ _)), insert_subset ?_ (h1.trans ?_)⟩
    · exact c.monotone (union_subset_union_right C (jets_mono Finset.subset_union_right
        fun _ _ => le_max_right _ _)) h2
    · exact c.monotone (union_subset_union_right C (jets_mono Finset.subset_union_left
        fun _ _ => le_max_left _ _))

/-- The hull of a finite set. -/
theorem mem_hull_iff_isMin (hG : IsGenericGeometry c x) (hC : C.Finite) {a : α} :
    a ∈ hull c x C ↔ ∃ h Y, IsMin c x C h Y ∧ a ∈ c (C ∪ jets x (fun _ => h) Y) := by
  classical
  constructor
  swap
  · rintro ⟨h, Y, hY, ha⟩
    have hH := isJetClosed_hull (x := x) hc C
    exact hH.closure_subset (c.monotone (union_subset (subset_hull C)
      (hH.jets_subset (hY.mem_of_isJetClosed hc hH (subset_hull C)) _)) ha)
  let H : Set α := {a | ∃ h Y, IsMin c x C h Y ∧ a ∈ c (C ∪ jets x (fun _ => h) Y)}
  have hCH : C ⊆ H := fun a ha => by
    obtain ⟨h, Y, hY, -⟩ := exists_isMin hc hG hC ∅ (by simp)
    exact ⟨h, Y, hY, c.le_closure _ (.inl ha)⟩
  suffices hH : IsJetClosed c x H from fun ha => hull_min hH hCH ha
  refine ⟨fun a ha => ?_, ?_, fun Z h hZ hZH => ?_⟩
  · obtain ⟨F, hF, hFf, haF⟩ := hc.isFinitary _ ha
    obtain ⟨h, Y, hY, hFY⟩ := exists_isMin_of_finite hc hG hC hFf hF
    exact ⟨h, Y, hY, ClosureOperator.mem_closure_trans hFY haF⟩
  · rintro P ⟨h, Y, hY, hP⟩ i
    exact ⟨max h i, insert P Y, (hY.insert hc hP).mono_order hc (le_max_left _ _),
      c.le_closure _ (.inr ⟨P, Finset.mem_insert_self P Y, i, le_max_right _ _, rfl⟩)⟩
  · by_contra! hcon
    have hf (h : ℕ) (Y : Finset Pt) : (jets x (fun _ => h) Y).Finite := jets_finite _ _ _
    obtain ⟨K, hK, hKf, hKrk⟩ := exists_finite_base hc H (hf h Z)
    obtain ⟨h₂, Y, hY, hKY⟩ := exists_isMin_of_finite hc hG hC hKf hK
    -- the set `Y ∪ Z` is minimal, too
    have hY' := hY.mono_order hc (le_max_right h h₂)
    have h1 := hc.rk_anti (B := C ∪ jets x (fun _ => max h h₂) Y) (hf h Z)
      (hKY.trans (c.monotone (union_subset_union_right C (jets_mono subset_rfl
        fun _ _ => le_max_right _ _))))
    have h2 := rk_jets_le hc (K := C ∪ jets x (fun _ => max h h₂) Y) (S := ∅) (x := x) finite_empty
      Z (le_max_left h h₂)
    have h3 := hc.rk_union (A := C) (hf (max h h₂) Y) (hf (max h h₂) Z)
    have h4 := hKrk K subset_rfl
    rw [empty_union, empty_union] at h2
    rw [← jets_union] at h3
    have hd : Disjoint Y Z := Finset.disjoint_left.2 fun P hPY hPZ => hZH P hPZ
      ⟨h₂, Y, hY, c.le_closure _ (.inr (mem_jets (x := x) (o := fun _ => h₂) hPY (Nat.zero_le _)))⟩
    have hU : IsMin c x C (max h h₂) (Y ∪ Z) := fun h' Y' => by
      have h5 := hY' h' Y'
      rw [Finset.card_union_of_disjoint hd, add_mul]
      omega
    obtain ⟨P, hP⟩ := hZ
    exact hZH P hP ⟨_, _, hU, c.le_closure _ (.inr (mem_jets (x := x) (o := fun _ => max h h₂)
      (Finset.mem_union_right Y hP) (Nat.zero_le _)))⟩

/-- The hull is finitary. -/
theorem mem_hull_iff_finite {A : Set α} {a : α} :
    a ∈ hull c x A ↔ ∃ C ⊆ A, C.Finite ∧ a ∈ hull c x C := by
  constructor
  swap
  · rintro ⟨C, hCA, -, ha⟩
    exact hull_mono hCA ha
  let H : Set α := {a | ∃ C ⊆ A, C.Finite ∧ a ∈ hull c x C}
  -- finitely many elements are in one hull
  have hfin {K : Set α} (hK : K.Finite) (hKH : K ⊆ H) : ∃ C ⊆ A, C.Finite ∧ K ⊆ hull c x C := by
    induction K, hK using Set.Finite.induction_on with
    | empty => exact ⟨∅, empty_subset _, finite_empty, empty_subset _⟩
    | insert _ _ ih =>
      obtain ⟨C₁, h1, h2, h3⟩ := ih ((subset_insert _ _).trans hKH)
      obtain ⟨C₂, h4, h5, h6⟩ := hKH (mem_insert _ _)
      exact ⟨C₁ ∪ C₂, union_subset h1 h4, h2.union h5, insert_subset
        (hull_mono subset_union_right h6) (h3.trans (hull_mono subset_union_left))⟩
  have hcl (C : Set α) := isJetClosed_hull (c := c) (x := x) hc C
  suffices hH : IsJetClosed c x H from fun ha => hull_min hH (fun b hb =>
    ⟨{b}, singleton_subset_iff.2 hb, finite_singleton b, subset_hull _ rfl⟩) ha
  refine ⟨fun a ha => ?_, ?_, fun Z h hZ hZH => ?_⟩
  · obtain ⟨F, hF, hFf, haF⟩ := hc.isFinitary _ ha
    obtain ⟨C, h1, h2, h3⟩ := hfin hFf hF
    exact ⟨C, h1, h2, (hcl C).closure_subset (c.monotone h3 haF)⟩
  · rintro P ⟨C, h1, h2, h3⟩ i
    exact ⟨C, h1, h2, (hcl C).jet_mem P h3 i⟩
  · obtain ⟨K, hK, hKf, hKrk⟩ := exists_finite_base hc H (jets_finite x (fun _ => h) Z)
    obtain ⟨C, h1, h2, h3⟩ := hfin hKf hK
    exact ((hcl C).lt_rk Z h hZ fun P hP hPC => hZH P hP ⟨C, h1, h2, hPC⟩).trans_le (hKrk _ h3)

/-! ### Good sets -/

variable {A : Set α} {e : α}

theorem IsGood.mono_order (hY : IsGood c x A e h Y) {h' : ℕ} (hh : h ≤ h') :
    IsGood c x A e h' Y := by
  refine ⟨hY.notMem, ?_⟩
  have h1 := rk_jets_le hc (K := A) (S := {e}) (x := x) (finite_singleton e) Y hh
  have h2 := hY.rk_le
  omega

/-- For good sets the rank is known. -/
theorem IsGood.rk_eq (hA : IsJetClosed c x A) (he : e ∉ A) (hY : IsGood c x A e h Y) {h' : ℕ}
    (hh : h ≤ h') : c.rk A ({e} ∪ jets x (fun _ => h') Y) = Y.card * h' + 1 := by
  have h1 := hA.lt_rk_insert hc he hY.notMem fun _ => h'
  rw [Finset.sum_const, smul_eq_mul] at h1
  exact le_antisymm (hY.mono_order hc hh).rk_le h1

theorem IsGood.union [DecidableEq Pt] (hA : IsJetClosed c x A) (he : e ∉ A)
    (hY : IsGood c x A e h Y) (hY' : IsGood c x A e h Y') : IsGood c x A e h (Y ∪ Y') := by
  refine ⟨fun P hP => (Finset.mem_union.1 hP).elim (hY.notMem P) (hY'.notMem P), ?_⟩
  have hf (Z : Finset Pt) : ({e} ∪ jets x (fun _ => h) Z).Finite :=
    (finite_singleton e).union (jets_finite _ _ _)
  have h1 := rk_union_add_le hc (A := A) (hf Y) (hf Y') (U := {e} ∪ jets x (fun _ => h) (Y ∩ Y'))
    (union_subset_union_right _ (jets_mono Finset.inter_subset_left fun _ _ => le_rfl))
    (union_subset_union_right _ (jets_mono Finset.inter_subset_right fun _ _ => le_rfl))
  have h2 := hA.lt_rk_insert hc he (Y := Y ∩ Y')
    (fun P hP => hY.notMem P (Finset.mem_of_mem_inter_left hP)) fun _ => h
  have h3 := hY.rk_le
  have h4 := hY'.rk_le
  have h5 := congrArg (· * h) (Finset.card_union_add_card_inter Y Y')
  simp only [add_mul] at h5
  rw [Finset.sum_const, smul_eq_mul] at h2
  rw [← union_union_distrib_left, ← jets_union] at h1
  omega

/-- The points of a good set are in the hull. -/
theorem IsGood.mem_hull (hA : IsJetClosed c x A) (he : e ∉ A) (hY : IsGood c x A e h Y) :
    ∀ P ∈ Y, x P 0 ∈ hull c x (A ∪ {e}) := by
  classical
  by_contra! hcon
  obtain ⟨P, hP, hPB⟩ := hcon
  have hB := isJetClosed_hull (x := x) hc (A ∪ {e})
  have hAB : A ∪ {e} ⊆ hull c x (A ∪ {e}) := subset_hull _
  set B := hull c x (A ∪ {e})
  have hf (Z : Finset Pt) : (jets x (fun _ => h) Z).Finite := jets_finite _ _ _
  have h1 := hB.lt_rk {Q ∈ Y | x Q 0 ∉ B} h ⟨P, Finset.mem_filter.2 ⟨hP, hPB⟩⟩
    fun Q hQ => (Finset.mem_filter.1 hQ).2
  have h2 := hA.lt_rk_insert hc he (Y := {Q ∈ Y | x Q 0 ∈ B})
    (fun Q hQ => hY.notMem Q (Finset.mem_of_mem_filter Q hQ)) fun _ => h
  have h3 := hc.rk_union (A := A) ((finite_singleton e).union (hf {Q ∈ Y | x Q 0 ∈ B}))
    (hf {Q ∈ Y | x Q 0 ∉ B})
  rw [union_assoc, ← jets_union, Finset.filter_union_filter_not_eq] at h3
  have h4 := hc.rk_anti (A := A ∪ ({e} ∪ jets x (fun _ => h) {Q ∈ Y | x Q 0 ∈ B})) (B := B)
    (hf {Q ∈ Y | x Q 0 ∉ B}) ((union_subset (subset_union_left.trans hAB) (union_subset
      (subset_union_right.trans hAB) (hB.jets_subset (fun Q hQ => (Finset.mem_filter.1 hQ).2)
        fun _ => h))).trans (c.le_closure B))
  have h5 := congrArg (· * h) (Finset.card_filter_add_card_filter_not (s := Y) fun Q => x Q 0 ∈ B)
  have h6 := hY.rk_le
  simp only [add_mul] at h5
  rw [Finset.sum_const, smul_eq_mul] at h2
  omega

/-- Let `Y` be a minimal set for the union of a finite subset `C` of `A` and `{e}`. Then the points
of `Y` outside of `A` form a good set. -/
theorem IsMin.isGood [DecidablePred fun P => x P 0 ∈ A] (hA : IsJetClosed c x A) (hCA : C ⊆ A)
    (hY : IsMin c x (C ∪ {e}) h Y) : IsGood c x A e h {P ∈ Y | x P 0 ∉ A} := by
  classical
  refine ⟨fun P hP => (Finset.mem_filter.1 hP).2, ?_⟩
  have hf (Z : Finset Pt) : (jets x (fun _ => h) Z).Finite := jets_finite _ _ _
  have h1 := hY h {P ∈ Y | x P 0 ∈ A}
  have h2 := hc.rk_union (A := C ∪ {e}) (hf {P ∈ Y | x P 0 ∈ A}) (hf {P ∈ Y | x P 0 ∉ A})
  rw [← jets_union, Finset.filter_union_filter_not_eq] at h2
  have h3 := hc.rk_anti (A := C ∪ {e} ∪ jets x (fun _ => h) {P ∈ Y | x P 0 ∈ A}) (B := A ∪ {e})
    (hf {P ∈ Y | x P 0 ∉ A}) ((union_subset (union_subset_union_left _ hCA)
      ((hA.jets_subset (fun Q hQ => (Finset.mem_filter.1 hQ).2) fun _ => h).trans
        subset_union_left)).trans (c.le_closure _))
  have h4 := hc.rk_union (A := A) (finite_singleton e) (hf {P ∈ Y | x P 0 ∉ A})
  have h5 := ClosureOperator.rk_le_ncard (c := c) (A := A) (finite_singleton e)
  have h6 := congrArg (· * h) (Finset.card_filter_add_card_filter_not (s := Y) fun Q => x Q 0 ∈ A)
  simp only [add_mul] at h6
  rw [ncard_singleton] at h5
  omega

/-- A finite subset of `A ∪ {e}` is contained in the union of a finite subset of `A` and `{e}`. -/
theorem exists_mem_hull_union_singleton {a : α} (ha : a ∈ hull c x (A ∪ {e})) :
    ∃ C ⊆ A, C.Finite ∧ a ∈ hull c x (C ∪ {e}) := by
  obtain ⟨C, hC, hCf, haC⟩ := (mem_hull_iff_finite hc).1 ha
  refine ⟨C ∩ A, inter_subset_right, hCf.inter_of_left A, hull_mono (fun b hb => ?_) haC⟩
  exact (hC hb).imp (fun h => ⟨hb, h⟩) _root_.id

/-- Finitely many points of the hull that are outside of `A` are in one good set. -/
theorem exists_isGood (hG : IsGenericGeometry c x) (hA : IsJetClosed c x A) (he : e ∉ A)
    (Z : Finset Pt) (hZ : ∀ P ∈ Z, x P 0 ∈ hull c x (A ∪ {e}) ∧ x P 0 ∉ A) :
    ∃ h Y, IsGood c x A e h Y ∧ Z ⊆ Y := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    refine ⟨0, ∅, ⟨by simp, ?_⟩, subset_rfl⟩
    rw [jets_empty, union_empty]
    exact (ClosureOperator.rk_le_ncard (finite_singleton e)).trans (by simp)
  | insert P Z _ ih =>
    obtain ⟨h₁, Y₁, hY₁, hZY⟩ := ih fun Q hQ => hZ Q (Finset.mem_insert_of_mem hQ)
    obtain ⟨hP, hPA⟩ := hZ P (Finset.mem_insert_self P Z)
    obtain ⟨C, hCA, hC, hPC⟩ := exists_mem_hull_union_singleton hc hP
    obtain ⟨h₂, Y₂, hY₂, hPY⟩ :=
      (mem_hull_iff_isMin hc hG (hC.union (finite_singleton e))).1 hPC
    have h1 := ((hY₂.insert hc hPY).isGood hc hA hCA).mono_order hc (le_max_right h₁ h₂)
    refine ⟨max h₁ h₂, _, (hY₁.mono_order hc (le_max_left h₁ h₂)).union hc hA he h1,
      Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨Finset.mem_insert_self P Y₂, hPA⟩)) (hZY.trans Finset.subset_union_left)⟩

/-- The hull of a closed set and one more element. -/
theorem mem_hull_iff_isGood (hG : IsGenericGeometry c x) (hA : IsJetClosed c x A) (he : e ∉ A)
    {a : α} : a ∈ hull c x (A ∪ {e}) ↔
      ∃ h Y, IsGood c x A e h Y ∧ a ∈ c (A ∪ ({e} ∪ jets x (fun _ => h) Y)) := by
  classical
  constructor
  · intro ha
    obtain ⟨C, hCA, hC, haC⟩ := exists_mem_hull_union_singleton hc ha
    obtain ⟨h, Y, hY, haY⟩ := (mem_hull_iff_isMin hc hG (hC.union (finite_singleton e))).1 haC
    refine ⟨h, _, hY.isGood hc hA hCA, c.monotone ?_ haY⟩
    refine union_subset (union_subset (hCA.trans subset_union_left)
      (subset_union_left.trans subset_union_right)) ?_
    rintro b ⟨P, hP, i, hi, rfl⟩
    by_cases hPA : x P 0 ∈ A
    · exact .inl (hA.jet_mem P hPA i)
    · exact .inr (.inr ⟨P, Finset.mem_filter.2 ⟨hP, hPA⟩, i, hi, rfl⟩)
  · rintro ⟨h, Y, hY, haY⟩
    have hB := isJetClosed_hull (x := x) hc (A ∪ {e})
    refine hB.closure_subset (c.monotone (union_subset ?_ (union_subset ?_ ?_)) haY)
    · exact subset_union_left.trans (subset_hull _)
    · exact subset_union_right.trans (subset_hull _)
    · exact hB.jets_subset (hY.mem_hull hc hA he) _

end

end GenericJets
