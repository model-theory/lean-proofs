module

public import Formalized.P0010.General.MaxBox
import Formalized.Common.OMinimalChoice
import Formalized.Common.OMinimalFiniteFibers
import Formalized.P0109.General.Field.IntervalLemmas
import Formalized.P0109.General.OMinimal.Dimension

/-!
# A family of functions that is nowhere coherent

Let `U` be an o-minimal expansion of a dense linear order without endpoints, and let `M` be a
strongly minimal structure that is a reduct of a structure interpreted in `U`. Suppose that there is
a definable family of plane curves in `M` such that there is a curve through almost any two points
and two curves have a finite intersection, with few exceptions. We show that there is a definable
family of functions of one variable in `U` that is nowhere coherent: on no smaller box and interval
is it true that two functions of the family that have the same value at a point are equal to the
right of this point (`P0010.MaxBox.exists_isNowhereCoherent`). The interval on which these functions
are defined has an injective definable map to `M`. This gives a definable real closed field, see
`Formalized.P0010.General.DenseCover`.

In the language of the trichotomy theorem of Y. Peterzil and S. Starchenko: some interval is neither
trivial, nor does its structure come from an ordered vector space.

## The proof

Let `f` be a map with finite fibres from a box `B` in `U ^ r` to `M`, where `r` is maximal. For
four points `w` of `B` there is a curve `C_t`, `t = t w`, through the two points of the plane that
are given by `w`, and the set `E t` of all pairs of points of `B` that give a point of `C_t` is
infinite (`MaxBox.exists_box_curves₂`). Choose a point `Z w x` of `E t` that has a given coordinate
`x`, for `w` in a smaller box and `x` in an interval. The other coordinates of `Z w x` are families
of functions of `x`. Suppose that all of them are coherent on a smaller box. Fix `x₀`. If
`Z w x₀ = Z w' x₀`, then `Z w x = Z w' x` for infinitely many `x`, and so the curves that belong to
`w` and `w'` have an infinite intersection. For a given `w` only finitely many curves have this
property, and for each curve the set of all `w'` that belong to it has dimension at most `2 r`. But
`w'` varies in a box of dimension `4 r`, and `Z w' x₀` has only `2 r - 1` coordinates that can vary.
This is a contradiction.
-/

@[expose] public section

open Set Filter Topology FirstOrder FirstOrder.Language P0109.General

universe u v u' v' w w'

namespace P0010

namespace MaxBox

variable {L : Language.{u, v}} {U : Type w} [LinearOrder U] [DenselyOrdered U] [NoMinOrder U]
  [NoMaxOrder U] [Nonempty U] [L.IsOrdered] [L.Structure U] [L.OrderedStructure U] [L.IsOMinimal U]
  {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M] [PlotSpace L U M] [IsSort L U M]
  {J : Set U} (S : MaxBox L M J) {T : P0021.PlaneFamily L' M}

/-- The dimension of a finite union of definable sets is at most the largest of their dimensions. -/
theorem _root_.P0010.dimension_biUnion_le {Y : Type*} [PlotSpace L U Y] [IsSort L U Y]
    [HasCoordinates L U Y] {ι : Type*} {s : ι → Set Y}
    (hs : ∀ i, L.IsDefinableSetOver (univ : Set U) (s i)) {e : WithBot ℕ∞} (F : Finset ι)
    (h : ∀ i ∈ F, L.dimension U (s i) ≤ e) : L.dimension U (⋃ i ∈ F, s i) ≤ e := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [dimension_eq_bot_iff.2 (by simp)]
    exact bot_le
  | insert i F _ ih =>
    rw [Finset.set_biUnion_insert, dimension_union (hs i)]
    exact max_le (h i (Finset.mem_insert_self i F))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- For a given curve, the set of all pairs `(z, z')` of elements of `E t` has dimension at most
`2 r`. -/
theorem dimension_pairs_le (hT : L.IsDefinableSetOver (univ : Set U) T.I) (t : M × M) :
    L.IsDefinableSetOver (univ : Set U) {w : Fin ((S.r + S.r) + (S.r + S.r)) → U |
      (halves w).1 ∈ S.E T t ∧ (halves w).2 ∈ S.E T t} ∧
    L.dimension U {w : Fin ((S.r + S.r) + (S.r + S.r)) → U |
      (halves w).1 ∈ S.E T t ∧ (halves w).2 ∈ S.E T t} ≤ (S.r + S.r : ℕ) := by
  have hE : L.IsDefinableSetOver (univ : Set U) (S.E T t) :=
    (S.definable_E hT).isDefinableSetOver (.const_sort t)
  have hD : L.IsDefinableSetOver (univ : Set U) {w : Fin ((S.r + S.r) + (S.r + S.r)) → U |
      (halves w).1 ∈ S.E T t ∧ (halves w).2 ∈ S.E T t} :=
    .and (DefinableOver.comp hE (.comp .fst definableOver_halves))
      (DefinableOver.comp hE (.comp .snd definableOver_halves))
  refine ⟨hD, ?_⟩
  -- an element of `E t` is determined by its first half, up to finitely many possibilities
  have hfin : ∀ x : Fin S.r → U, {z | z ∈ S.E T t ∧ (halves z).1 = x}.Finite := by
    intro x
    refine Set.Finite.of_finite_image (f := fun z => (halves z).2)
      (((finite_of_encard_le_coe (T.encard_y_le (S.f x) t)).biUnion fun y _ =>
        S.finite_fibres y).subset ?_) ?_
    · rintro _ ⟨z, ⟨hz, rfl⟩, rfl⟩
      exact mem_biUnion (x := S.f (halves z).2) hz.2 ⟨(S.mem_box₂_iff.1 hz.1).2, rfl⟩
    · rintro z ⟨-, hz⟩ z' ⟨-, hz'⟩ h
      exact injective_halves (Prod.ext (hz.trans hz'.symm) h)
  let g : (Fin ((S.r + S.r) + (S.r + S.r)) → U) → Fin (S.r + S.r) → U := fun w =>
    Fin.append (halves (halves w).1).1 (halves (halves w).2).1
  have hg : L.DefinableOver (univ : Set U) g := by
    refine .pi fun i => ?_
    induction i using Fin.addCases with
    | left i =>
      simp only [g, Fin.append_left]
      exact .apply _
    | right i =>
      simp only [g, Fin.append_right]
      exact .apply _
  have h := dimension_le_dimension_image_add (L := L) (M := U) hg hD (e := 0) fun y => by
    refine dimension_le_zero_of_finite ?_
    refine Set.Finite.of_finite_image (((hfin (halves y).1).prod (hfin (halves y).2)).subset ?_)
      injective_halves.injOn
    rintro _ ⟨w, ⟨⟨h₁, h₂⟩, rfl⟩, rfl⟩
    exact ⟨⟨h₁, by simp only [g, halves_append]⟩, h₂, by simp only [g, halves_append]⟩
  refine h.trans ?_
  rw [Nat.cast_zero, add_zero]
  exact (dimension_mono (subset_univ _)).trans (dimension_le_natCast isDefinableSetOver_univ)

include S in
/-- **A family of functions that is nowhere coherent.** There are an interval `(p, q)` with an
injective definable map to `M` and a definable family of functions of one variable that is nowhere
coherent on `(p, q)`. -/
theorem exists_isNowhereCoherent [TopologicalSpace U] [OrderTopology U]
    (hT : L.IsDefinableSetOver (univ : Set U) T.I) :
    ∃ (e : U → M) (p q : U) (n : ℕ) (Φ : (Fin n → U) → U → U) (a b : Fin n → U),
      L.DefinableOver (univ : Set U) e ∧ p < q ∧ InjOn e (Ioo p q) ∧
        L.DefinableOver (univ : Set U) (fun y : (Fin n → U) × U => Φ y.1 y.2) ∧
          (∀ i, a i < b i) ∧ IsNowhereCoherent Φ a b p q := by
  classical
  obtain ⟨c, d, hcd, hcurve⟩ := S.exists_box_curves₂ hT
  -- choose a curve through the two points that belong to `w`
  obtain ⟨w₀, hw₀⟩ := nonempty_box hcd.lt
  obtain ⟨t₀, -⟩ := (hcurve w₀ hw₀).1.1
  have hB : L.DefinableOver (univ : Set U)
      fun w : Fin ((S.r + S.r) + (S.r + S.r)) → U => w ∈ box c d := isDefinableSetOver_box
  have hT' : L.DefinableOver (univ : Set U)
      fun p : (Fin ((S.r + S.r) + (S.r + S.r)) → U) × (M × M) =>
        p.2 ∈ T.through (S.pt (halves p.1).1) (S.pt (halves p.1).2) :=
    .and (DefinableOver.comp hT (.prodMk ((S.definable_pt.comp (.comp .fst
      definableOver_halves)).comp .fst) .snd)) (DefinableOver.comp hT (.prodMk
        ((S.definable_pt.comp (.comp .snd definableOver_halves)).comp .fst) .snd))
  let F : (Fin ((S.r + S.r) + (S.r + S.r)) → U) → Set (M × M) := fun w =>
    {t | (w ∈ box c d ∧ t ∈ T.through (S.pt (halves w).1) (S.pt (halves w).2)) ∨
      (w ∉ box c d ∧ t = t₀)}
  have hF : L.DefinableOver (univ : Set U) F :=
    .ofPred (.or (.and (hB.comp .fst) hT') (.and (.not (hB.comp .fst))
      (.eq_sort .snd (.const_sort t₀))))
  obtain ⟨τ, hτ, hτF, -⟩ := hF.exists_choice_of_finite (fun w => by
    by_cases hw : w ∈ box c d
    · exact (finite_of_encard_le_coe (hcurve w hw).1.2).subset fun t ht =>
        ht.elim (fun h => h.2) fun h => (h.1 hw).elim
    · exact (finite_singleton t₀).subset fun t ht =>
        ht.elim (fun h => (hw h.1).elim) fun h => h.2) fun w => by
    by_cases hw : w ∈ box c d
    · exact (hcurve w hw).1.1.imp fun t ht => .inl ⟨hw, ht⟩
    · exact ⟨t₀, .inr ⟨hw, rfl⟩⟩
  have hτ' : ∀ w ∈ box c d, τ w ∈ T.through (S.pt (halves w).1) (S.pt (halves w).2) :=
    fun w hw => (hτF w).elim (fun h => h.2) fun h => (h.1 hw).elim
  -- choose a point of `E (τ w)` with a given coordinate
  obtain ⟨c₁, d₁, i, p₀, q₀, Z, hsub₁, hpq₀, hZ, hZE⟩ := exists_box_curve (L := L)
    (E := fun w => S.E T (τ w)) ((S.definable_E hT).comp hτ) hcd.lt fun w hw =>
      (hcurve w hw).2 _ (hτ' w hw)
  obtain ⟨w₁, hw₁⟩ := nonempty_box hsub₁.lt
  have hZw : L.DefinableOver (univ : Set U) (Z w₁) :=
    hZ.comp (g := fun t : U => (w₁, t)) (.prodMk (.const_sort w₁) .id)
  -- the interval is mapped to `M`
  obtain ⟨e, he, heinj⟩ : ∃ e : U → M, L.DefinableOver (univ : Set U) e ∧
      ∀ m, {t | t ∈ Ioo p₀ q₀ ∧ e t = m}.Finite := by
    have hmem : ∀ t ∈ Ioo p₀ q₀, (halves (Z w₁ t)).1 ∈ box S.a S.b ∧
        (halves (Z w₁ t)).2 ∈ box S.a S.b ∧ Z w₁ t i = t := fun t ht => by
      have h := hZE w₁ hw₁ t ht
      have h' := S.mem_box₂_iff.1 h.1.1
      exact ⟨h'.1, h'.2, h.2⟩
    induction i using Fin.addCases with
    | left i =>
      refine ⟨fun t => S.f (halves (Z w₁ t)).1, S.definable.comp (.comp .fst
        (definableOver_halves.comp hZw)), fun m => ((S.finite_fibres m).image fun x =>
          x i).subset ?_⟩
      rintro t ⟨ht, ht'⟩
      exact ⟨_, ⟨(hmem t ht).1, ht'⟩, (hmem t ht).2.2⟩
    | right i =>
      refine ⟨fun t => S.f (halves (Z w₁ t)).2, S.definable.comp (.comp .snd
        (definableOver_halves.comp hZw)), fun m => ((S.finite_fibres m).image fun x =>
          x i).subset ?_⟩
      rintro t ⟨ht, ht'⟩
      exact ⟨_, ⟨(hmem t ht).2.1, ht'⟩, (hmem t ht).2.2⟩
  obtain ⟨p₁, q₁, hp₁, hpq₁, hq₁, hinj⟩ := exists_Ioo_injOn he hpq₀ heinj
  by_contra hno
  have hZj (j) : L.DefinableOver (univ : Set U)
      fun y : (Fin ((S.r + S.r) + (S.r + S.r)) → U) × U => Z y.1 y.2 j :=
    (DefinableOver.apply j).comp hZ
  obtain ⟨c₂, d₂, p₂, q₂, hsub₂, hp₂, hpq₂, hq₂, hcoh⟩ := exists_box_forall_isCoherent
    (Φ := fun j w x => Z w x j) hsub₁.lt hpq₁ fun j a' b' p' q' h₁ h₂ h₃ h₄ h₅ =>
      hno ⟨e, p', q', _, _, a', b', he, h₃, hinj.mono (Ioo_subset_Ioo h₂ h₄), hZj j, h₁.lt, h₅⟩
  obtain ⟨x₀, hx₀⟩ := nonempty_Ioo.2 hpq₂
  have hsub₀ : Ioo p₂ q₂ ⊆ Ioo p₀ q₀ := Ioo_subset_Ioo (hp₁.trans hp₂) (hq₂.trans hq₁)
  have hsub₃ := hsub₁.trans hsub₂
  -- if `Z w x₀` and `Z w' x₀` are equal, then the curves that belong to `w` and `w'` have an
  -- infinite intersection
  have hinf : ∀ w ∈ box c₂ d₂, ∀ w' ∈ box c₂ d₂, Z w x₀ = Z w' x₀ →
      {P | (P, τ w) ∈ T.I ∧ (P, τ w') ∈ T.I}.Infinite := by
    intro w hw w' hw' h
    have h₁ : ∀ᶠ t in 𝓝[>] x₀, Z w t = Z w' t := by
      have h₂ := (eventually_all (ι := Fin (S.r + S.r))).2 fun j =>
        hcoh j w hw w' hw' x₀ hx₀ (congrFun h j)
      exact h₂.mono fun t ht => funext ht
    obtain ⟨ε, hε, hε'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (h₁.and (Ioo_mem_nhdsGT hx₀.2))
    have h₂ : ∀ t ∈ Ioo x₀ ε, t ∈ Ioo p₀ q₀ := fun t ht =>
      hsub₀ ⟨hx₀.1.trans ht.1, (hε' ht).2.2⟩
    have h₃ : (Z w '' Ioo x₀ ε).Infinite := by
      refine (Ioo_infinite hε).image fun t ht t' ht' htt' => ?_
      have h₄ := (hZE w (hsub₂.subset hw) t (h₂ t ht)).2
      have h₅ := (hZE w (hsub₂.subset hw) t' (h₂ t' ht')).2
      rw [← h₄, ← h₅, htt']
    refine (S.infinite_image_pt (A := Z w '' Ioo x₀ ε) ?_ h₃).mono ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact (hZE w (hsub₂.subset hw) t (h₂ t ht)).1.1
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨(hZE w (hsub₂.subset hw) t (h₂ t ht)).1.2, ?_⟩
      have h₄ := (hZE w' (hsub₂.subset hw') t (h₂ t ht)).1.2
      rwa [← (hε' ht).1] at h₄
  -- the coordinates of `Z w x₀` other than the `i`-th
  have hpos := S.pos
  obtain ⟨n, hn⟩ : ∃ n, S.r + S.r = n + 1 := ⟨S.r + S.r - 1, by omega⟩
  let σ : Fin n ≃ {j // j ≠ i} := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique, hn]
    rfl)).symm
  have hA : L.IsDefinableSetOver (univ : Set U) (box c₂ d₂) := isDefinableSetOver_box
  have hg : L.DefinableOver (univ : Set U)
      fun (w : Fin ((S.r + S.r) + (S.r + S.r)) → U) k => Z w x₀ (σ k) :=
    .pi fun k => (hZj (σ k)).comp (g := fun w => (w, x₀)) (.prodMk .id (.const_sort x₀))
  have hdim := dimension_le_dimension_image_add (L := L) (M := U) hg hA (e := S.r + S.r)
    fun y => by
      obtain h | ⟨w, hw, rfl⟩ :=
        {w | w ∈ box c₂ d₂ ∧ (fun k => Z w x₀ (σ k)) = y}.eq_empty_or_nonempty
      · rw [h, dimension_eq_bot_iff.2 rfl]
        exact bot_le
      have hfin : {s | {P | (P, τ w) ∈ T.I ∧ (P, s) ∈ T.I}.Infinite}.Finite :=
        finite_of_encard_le_coe (T.encard_curves_le (τ w))
      have hle := dimension_biUnion_le (L := L) (U := U) (s := fun s =>
        {w : Fin ((S.r + S.r) + (S.r + S.r)) → U |
          (halves w).1 ∈ S.E T s ∧ (halves w).2 ∈ S.E T s})
        (fun s => (S.dimension_pairs_le hT s).1) hfin.toFinset fun s _ =>
          (S.dimension_pairs_le hT s).2
      refine (dimension_mono ?_).trans hle
      rintro w' ⟨hw', h⟩
      have h₁ : Z w x₀ = Z w' x₀ := by
        funext j
        by_cases hj : j = i
        · rw [hj, (hZE w (hsub₂.subset hw) x₀ (hsub₀ hx₀)).2,
            (hZE w' (hsub₂.subset hw') x₀ (hsub₀ hx₀)).2]
        · simpa using (congrFun h (σ.symm ⟨j, hj⟩)).symm
      have h₂ := hτ' w' (hsub₃.subset hw')
      have h₃ := halves_mem_iff.2 ((hcd.trans hsub₃).subset hw')
      rw [halves_append, halves_append] at h₃
      exact mem_biUnion (x := τ w') (hfin.mem_toFinset.2 (hinf w hw w' hw' h₁))
        ⟨⟨h₃.1, h₂.1⟩, h₃.2, h₂.2⟩
  have h₁ : L.dimension U (box c₂ d₂) = ((S.r + S.r) + (S.r + S.r) : ℕ) := dimension_box hsub₂.lt
  have h₂ : L.dimension U ((fun (w : Fin ((S.r + S.r) + (S.r + S.r)) → U) k => Z w x₀ (σ k)) ''
      box c₂ d₂) ≤ n := (dimension_mono (subset_univ _)).trans
    (dimension_le_natCast isDefinableSetOver_univ)
  have h₃ := hdim.trans (add_le_add h₂ le_rfl)
  rw [h₁] at h₃
  have h₄ : (S.r + S.r) + (S.r + S.r) ≤ n + (S.r + S.r) := by exact_mod_cast h₃
  omega

end MaxBox

end P0010
