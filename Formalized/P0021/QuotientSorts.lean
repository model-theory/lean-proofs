module

public import Formalized.P0021.Germs
public import Formalized.P0021.Planes
import Formalized.Common.EncardUnion
import Mathlib.Combinatorics.Pigeonhole

/-!
# The quotient `K/O` and the value group

Let `K` be an algebraically closed field with a nontrivial valuation, and let `M` be a sort of `K`
with a definable family of plane curves as in `P0021.PlaneFamily`. This file shows that no infinite
definable subset of `M` is in a finite-to-finite correspondence with a subset of a power of `K/O` or
of a power of the value group (`P0021.not_corr_of_infinite`).

The proof is the same for both sorts `S`. Suppose that there is such a set, and let `X` be a large
one. A curve in `M × M` gives a subset of a power of `S`. By Lemma 2.2 (c) of the paper it has only
a bounded number of isolated points. So there is a point `x` of `X × X` with infinitely many curves
through `x` such that the corresponding points in the power of `S` are not isolated
(`P0021.IsLarge.exists_curves`). The germ of a curve at `x` depends only on a point of a power of
the residue field, and only a bounded number of curves have the same germ, since two of them would
have an infinite intersection. Hence there is an infinite definable set of curves that is covered by
the residue field. It follows that `M` is covered by the residue field (`P0021.cov_univ`), and so is
an infinite definable subset of `S`. This is impossible.

In the paper this is the first statement of Fact 7.2 (b) together with Proposition 7.3 and the
paragraph on the value group after it. The paper derives Proposition 7.3 from the local linearity
of `K/O` (Theorem 5.3). Here the statement on germs (Proposition 4.1 of the paper) is sufficient.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K]

section Class

variable {S M : Type*} [PlotSpace valLang K S] [PlotSpace valLang K M] [IsSort valLang K M]

/-- The relation between the points of the plane `M × M` and the points of a power of `S` that is
given by a relation between `M` and a power of `S`. -/
def squareRel {ι : Type} (G : Set (M × (ι → S))) : Set ((M × M) × (ι ⊕ ι → S)) :=
  {p | (p.1.1, fun i => p.2 (.inl i)) ∈ G ∧ (p.1.2, fun i => p.2 (.inr i)) ∈ G}

omit [IsSort valLang K M] in
theorem def_squareRel {ι : Type} {G : Set (M × (ι → S))} (hG : DefSet[K] G) :
    DefSet[K] (squareRel G) := by
  refine .and ?_ ?_
  · exact hG.comp (g := fun p : (M × M) × (ι ⊕ ι → S) => (p.1.1, fun i => p.2 (.inl i)))
      (by fun_prop)
  · exact hG.comp (g := fun p : (M × M) × (ι ⊕ ι → S) => (p.1.2, fun i => p.2 (.inr i)))
      (by fun_prop)

omit [Field K] [ValuedField K] [PlotSpace valLang K S] [PlotSpace valLang K M]
  [IsSort valLang K M] in
theorem encard_squareRel_right_le {ι : Type} {G : Set (M × (ι → S))} {N : ℕ}
    (hG : ∀ a, {y | (a, y) ∈ G}.encard ≤ N) (x : M × M) :
    {w | (x, w) ∈ squareRel G}.encard ≤ (N * N : ℕ) := by
  have h₁ : Function.Injective fun w : ι ⊕ ι → S => (fun i => w (.inl i), fun i => w (.inr i)) := by
    intro w w' h
    ext (i | i)
    · exact congrFun (congrArg Prod.fst h) i
    · exact congrFun (congrArg Prod.snd h) i
  rw [← h₁.encard_image, Nat.cast_mul]
  refine le_trans (encard_le_encard ?_)
    ((encard_prod (s := {y | (x.1, y) ∈ G}) (t := {y | (x.2, y) ∈ G})).trans_le
      (mul_le_mul' (hG _) (hG _)))
  rintro _ ⟨w, hw, rfl⟩
  exact hw

omit [Field K] [ValuedField K] [PlotSpace valLang K S] [PlotSpace valLang K M]
  [IsSort valLang K M] in
theorem encard_squareRel_left_le {ι : Type} {G : Set (M × (ι → S))} {N : ℕ}
    (hG : ∀ y, {a | (a, y) ∈ G}.encard ≤ N) (w : ι ⊕ ι → S) :
    {x | (x, w) ∈ squareRel G}.encard ≤ (N * N : ℕ) := by
  rw [Nat.cast_mul]
  refine le_trans (encard_le_encard ?_)
    ((encard_prod (s := {a | (a, fun i => w (.inl i)) ∈ G})
      (t := {a | (a, fun i => w (.inr i)) ∈ G})).trans_le (mul_le_mul' (hG _) (hG _)))
  exact fun x hx => hx

/-- The class of the sets that are in a finite-to-finite correspondence with a subset of a power of
`S` is closed under finite-to-finite correspondences. -/
theorem isClosedClass_corr : IsClosedClass K fun A : Set M => Corr K S A := by
  rintro X A G N ⟨ι, _, N₀, G₀, hG₀, h₁, h₂, h₃⟩ _ hG hN hN' h
  have hR := def_squareRel hG₀
  refine ⟨ι ⊕ ι, inferInstance, N * (N₀ * N₀) + N₀ * N₀ * N,
    {p | ∃ y, (p.1, y) ∈ G ∧ (y, p.2) ∈ squareRel G₀}, by def_set, fun a => ?_, fun w => ?_,
    fun a ha => ?_⟩
  · have h₄ : {w | ∃ y, (a, y) ∈ G ∧ (y, w) ∈ squareRel G₀} =
        ⋃ y ∈ {y | (a, y) ∈ G}, {w | (y, w) ∈ squareRel G₀} := by ext w; simp
    refine (congrArg encard h₄).trans_le ((encard_biUnion_le_mul (hN a)
      fun y _ => encard_squareRel_right_le h₁ y).trans ?_)
    exact_mod_cast Nat.le_add_right _ _
  · have h₄ : {a | ∃ y, (a, y) ∈ G ∧ (y, w) ∈ squareRel G₀} =
        ⋃ y ∈ {y | (y, w) ∈ squareRel G₀}, {a | (a, y) ∈ G} := by ext a; simp [and_comm]
    refine (congrArg encard h₄).trans_le ((encard_biUnion_le_mul (encard_squareRel_left_le h₂ w)
      fun y _ => hN' y).trans ?_)
    exact_mod_cast Nat.le_add_left _ _
  · obtain ⟨y, hy, hay⟩ := h a ha
    obtain ⟨w₁, hw₁⟩ := h₃ y.1 hy.1
    obtain ⟨w₂, hw₂⟩ := h₃ y.2 hy.2
    exact ⟨Sum.elim w₁ w₂, y, hay, hw₁, hw₂⟩

end Class

/-! ### Curves with the same germ -/

/-- Let `t 0`, …, `t n` be different curves such that infinitely many points `w` correspond to a
point on each of these curves. Then `n` is bounded, because two of many curves have an infinite
intersection. -/
theorem encard_le_of_infinite {L' : Language} {M W : Type*} [L'.Structure M]
    (E : PlaneFamily L' M) {R : Set ((M × M) × W)} {N₁ : ℕ}
    (hR₁ : ∀ x, {w | (x, w) ∈ R}.encard ≤ N₁) (hR₂ : ∀ w, {x | (x, w) ∈ R}.encard ≤ N₁) {n : ℕ}
    {t : Fin n → M × M} (ht : Function.Injective t) {Q : Set W} (hQ : Q.Infinite)
    (h : ∀ w ∈ Q, ∀ i, ∃ x, (x, t i) ∈ E.I ∧ (x, w) ∈ R) : n ≤ E.N * N₁ := by
  classical
  by_contra! hn
  choose x hx hx' using h
  -- for every `w` more than `N` of the curves have the same point that corresponds to `w`
  have h₁ (w : W) (hw : w ∈ Q) : ∃ J : Finset (Fin n), E.N < J.card ∧ ∃ x₀, (x₀, w) ∈ R ∧
      ∀ i ∈ J, (x₀, t i) ∈ E.I := by
    have hfin := finite_of_encard_le_coe (hR₂ w)
    obtain ⟨x₀, hx₀, h₂⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := Finset.univ) (t := hfin.toFinset) (f := fun i => x w hw i) (n := E.N)
      (fun i _ => hfin.mem_toFinset.2 (hx' w hw i)) (by
        rw [Finset.card_univ, Fintype.card_fin]
        refine lt_of_le_of_lt ?_ hn
        rw [mul_comm]
        refine Nat.mul_le_mul_left _ ?_
        have h₃ := hR₂ w
        rw [← hfin.coe_toFinset, encard_coe_eq_coe_finsetCard] at h₃
        exact_mod_cast h₃)
    refine ⟨_, h₂, x₀, hfin.mem_toFinset.1 hx₀, fun i hi => ?_⟩
    rw [← (Finset.mem_filter.1 hi).2]
    exact hx w hw i
  choose! J hJ x₀ hx₀ hJ' using h₁
  -- the same set of curves appears for infinitely many `w`
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀, {w | w ∈ Q ∧ J w = J₀}.Infinite := by
    by_contra! h₂
    refine hQ ((finite_iUnion h₂).subset fun w hw => mem_iUnion.2 ⟨J w, hw, rfl⟩)
  have hJ₁ : E.N < J₀.card := by
    obtain ⟨w, hw, rfl⟩ := hJ₀.nonempty
    exact hJ w hw
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 (Nat.zero_le _ |>.trans_lt hJ₁)
  -- hence the curves in this set have infinite intersections
  have h₃ (i) (hi : i ∈ J₀) : {P | (P, t i₀) ∈ E.I ∧ (P, t i) ∈ E.I}.Infinite := by
    intro hfin
    refine hJ₀ ((hfin.biUnion fun P _ => finite_of_encard_le_coe (hR₁ P)).subset ?_)
    rintro w ⟨hw, rfl⟩
    exact mem_biUnion (show x₀ w hw ∈ {P | (P, t i₀) ∈ E.I ∧ (P, t i) ∈ E.I} from
      ⟨hJ' w hw _ hi₀, hJ' w hw _ hi⟩) (hx₀ w hw)
  have h₄ : t '' J₀ ⊆ {t' | {P | (P, t i₀) ∈ E.I ∧ (P, t') ∈ E.I}.Infinite} := by
    rintro _ ⟨i, hi, rfl⟩
    exact h₃ i hi
  have h₅ := (encard_le_encard h₄).trans (E.encard_curves_le (t i₀))
  rw [ht.encard_image, encard_coe_eq_coe_finsetCard] at h₅
  exact hJ₁.not_ge (by exact_mod_cast h₅)

/-! ### The theorem -/

/-- **There are no correspondences with the quotient and the value group.** Let `S` be the quotient
`K/O` or the value group. No infinite definable subset of `M` is in a finite-to-finite
correspondence with a subset of a power of `S`. -/
theorem not_corr_of_infinite [IsAlgClosed K] {S M : Type*} [PlotSpace valLang K S]
    [IsSort valLang K S] [GermSort K S] [PlotSpace valLang K M] [IsSort valLang K M]
    {L' : Language} [L'.Structure M] (E : PlaneFamily L' M) (hE : DefSet[K] E.I) {A : Set M}
    (hA : DefSet[K] A) (hinf : A.Infinite) : ¬ Corr K S A := by
  intro hcorr
  obtain ⟨β, X, h⟩ := exists_isLarge (P := fun A => Corr K S A) hA hinf hcorr
  obtain ⟨ι, _, N₁, G, hG, hG₁, hG₂, hXG⟩ := h.mem
  have hX := h.definable
  have hR := def_squareRel hG
  have hR₁ := encard_squareRel_right_le hG₁
  have hR₂ := encard_squareRel_left_le hG₂
  -- the subset of the power of `S` that corresponds to a curve
  let W (t : M × M) : Set (ι ⊕ ι → S) := {w | ∃ x, (x, t) ∈ E.I ∧ (x, w) ∈ squareRel G}
  have hW : Def[K] W := by fun_prop (disch := assumption)
  -- the points that correspond to an isolated point of this subset
  obtain ⟨N₂, hN₂⟩ := GermSort.exists_encard_isol_le hW
  let Bad : Set ((M × M) × (M × M)) :=
    {p | ∃ w, w ∈ GermSort.isol (K := K) (W p.2) ∧ (p.1, w) ∈ squareRel G}
  have hBad : DefSet[K] Bad := by
    change Def[K] fun p : (M × M) × (M × M) =>
      ∃ w, w ∈ GermSort.isol (K := K) (W p.2) ∧ (p.1, w) ∈ squareRel G
    fun_prop (disch := assumption)
  have hBad' (t : M × M) : {x | (x, t) ∈ Bad ∧ x ∈ X ×ˢ X}.encard ≤ (N₂ * (N₁ * N₁) : ℕ) := by
    have h₁ : {x | (x, t) ∈ Bad ∧ x ∈ X ×ˢ X} ⊆ ⋃ w ∈ GermSort.isol (K := K) (W t),
        {x | (x, w) ∈ squareRel G} := by
      rintro x ⟨⟨w, hw, hxw⟩, -⟩
      exact mem_biUnion hw hxw
    refine (encard_le_encard h₁).trans ?_
    rw [Nat.cast_mul]
    exact encard_biUnion_le_mul (hN₂ t) fun w _ => hR₂ w
  -- the germs of these subsets are described by points of a power of the residue field
  obtain ⟨l, τ, hτ, hτ'⟩ := IsSort.exists_param valLang K (M × M)
  obtain ⟨r, z, hz, hgerm⟩ := GermSort.exists_germ (K := K) (hW.comp hτ')
  let Z (c : (M × M) × (ι ⊕ ι → K)) (ζ : Fin r → k K) : Set (M × M) :=
    {t | ((c.1, fun i => GermSort.param (c.2 i)) ∈ squareRel G ∧ (c.1, t) ∈ E.I ∧ (c.1, t) ∉ Bad) ∧
      ∃ s, τ s = t ∧ z c.2 s = ζ}
  have hZ : Def[K] fun p : ((M × M) × (ι ⊕ ι → K)) × (Fin r → k K) => Z p.1 p.2 := by
    have hparam := GermSort.def_param (K := K) (S := S)
    have hz' : Def[K] fun q : (((M × M) × (ι ⊕ ι → K)) × (Fin r → k K)) × (M × M) × (Fin l → K) =>
        z q.1.1.2 q.2.2 := hz.comp (g := fun q : (((M × M) × (ι ⊕ ι → K)) × (Fin r → k K)) ×
          (M × M) × (Fin l → K) => (q.1.1.2, q.2.2)) (by fun_prop)
    have h₁ : Def[K] fun q : (((M × M) × (ι ⊕ ι → K)) × (Fin r → k K)) × (M × M) =>
        ∃ s, τ s = q.2 ∧ z q.1.1.2 s = q.1.2 :=
      .exists_sort (.and (.eq_sort (by fun_prop) (by fun_prop)) (.eq_sort
        (hz'.comp (g := fun q : ((((M × M) × (ι ⊕ ι → K)) × (Fin r → k K)) × (M × M)) ×
          (Fin l → K) => (q.1.1, q.1.2, q.2)) (by fun_prop)) (by fun_prop)))
    exact .ofPred (.and (by fun_prop (disch := assumption)) h₁)
  have hZN (c : (M × M) × (ι ⊕ ι → K)) (ζ : Fin r → k K) :
      (Z c ζ).encard ≤ (E.N * (N₁ * N₁) : ℕ) := by
    by_contra hc
    obtain ⟨t, ht, htinj⟩ := (le_encard_iff_exists_fin_injective _
      (E.N * (N₁ * N₁) + 1)).1 (by
        rw [Nat.cast_add, Nat.cast_one]
        exact Order.add_one_le_of_lt (not_le.1 hc))
    choose s hs hs' using fun i => (ht i).2
    -- the point `w` corresponds to `c.1`, and it is not isolated
    let w : ι ⊕ ι → S := fun i => GermSort.param (c.2 i)
    have hw (i) : w ∈ W (t i) := ⟨c.1, (ht i).1.2.1, (ht i).1.1⟩
    have hw₀ : w ∉ GermSort.isol (K := K) (W (t 0)) := fun h =>
      (ht 0).1.2.2 ⟨w, h, (ht 0).1.1⟩
    -- the sets that correspond to the curves agree near `w`
    choose ρ hρ hρ' using fun i => hgerm c.2 (s 0) (s i) ((hs' 0).trans (hs' i).symm)
    obtain ⟨ρ₀, hρ₀, h₀⟩ := exists_one_lt_forall_le (finite_range ρ) (by
      rintro _ ⟨i, rfl⟩
      exact hρ i)
    have hQ := GermSort.infinite_near_of_notMem_isol (hw 0) hw₀ hρ₀
    refine absurd (encard_le_of_infinite E hR₁ hR₂ htinj hQ fun y hy i => ?_)
      (Nat.not_succ_le_self _)
    have h₁ := (hρ' i y fun j => GermSort.near_mono hρ₀ (h₀ _ (mem_range_self i)) (hy.2 j)).1 (by
      rw [hs]
      exact hy.1)
    change y ∈ W (τ (s i)) at h₁
    rw [hs] at h₁
    exact h₁
  -- there is a point of `X × X` with infinitely many curves through it such that the corresponding
  -- points are not isolated
  obtain ⟨N₄, hN₄⟩ := exists_encard_iUnion_le hZ hZN
  obtain ⟨x, hx, hxN⟩ := IsLarge.exists_curves E hE isClosedClass_corr h hBad hBad' N₄
  obtain ⟨w₁, hw₁⟩ := hXG x.1 hx.1
  obtain ⟨w₂, hw₂⟩ := hXG x.2 hx.2
  choose a ha using fun i => GermSort.param_surjective (K := K) (Sum.elim w₁ w₂ i)
  have hxa : (x, fun i => GermSort.param (a i)) ∈ squareRel G := by
    rw [funext ha]
    exact ⟨hw₁, hw₂⟩
  let T : Set (M × M) := {t | (x, t) ∈ E.I ∧ (x, t) ∉ Bad}
  have hT : (⋃ ζ, Z (x, a) ζ) = T := by
    ext t
    simp only [mem_iUnion]
    constructor
    · rintro ⟨ζ, h, -⟩
      exact h.2
    · intro ht
      obtain ⟨s, hs⟩ := hτ t
      exact ⟨z a s, ⟨hxa, ht⟩, s, hs, rfl⟩
  have hTinf : T.Infinite := fun hfin => by
    have h₁ := hN₄ (x, a)
    rw [hT] at h₁
    exact hxN (h₁ hfin)
  have hTdef : DefSet[K] T := by
    change Def[K] fun t => (x, t) ∈ E.I ∧ (x, t) ∉ Bad
    fun_prop (disch := assumption)
  have hTcov : Cov K T :=
    ⟨r, _, Z (x, a), hZ.comp (g := fun ζ => ((x, a), ζ)) (by fun_prop), hZN _, hT.ge⟩
  -- so `M` is covered by the residue field
  have hM : Cov K (univ : Set M) := by
    refine cov_univ E hE (A := Prod.fst '' T) ?_ (fun hfin => hTinf ?_) (hTcov.image .fst)
    · change Def[K] fun t₁ => ∃ t, t ∈ T ∧ t.1 = t₁
      fun_prop (disch := assumption)
    · refine (hfin.biUnion fun t₁ _ => (finite_of_encard_le_coe
        (E.encard_snd_le x t₁)).image fun t₂ => (t₁, t₂)).subset fun t ht => ?_
      exact mem_biUnion (x := t.1) ⟨t, ht, rfl⟩ ⟨t.2, ht.1, rfl⟩
  -- hence an infinite definable subset of `S` is covered by the residue field
  let Y : Set (ι → S) := {y | ∃ a, a ∈ X ∧ (a, y) ∈ G}
  have hY : DefSet[K] Y := by
    change Def[K] fun y => ∃ a, a ∈ X ∧ (a, y) ∈ G
    fun_prop (disch := assumption)
  have hYcov : Cov K Y := by
    refine (hM.mono (subset_univ X)).of_relation (G := {p | (p.2, p.1) ∈ G}) (by def_set) hG₁ ?_
    exact fun y hy => hy
  have hYinf : Y.Infinite := by
    refine fun hfin => h.infinite ((hfin.biUnion fun y _ =>
      finite_of_encard_le_coe (hG₂ y)).subset fun a ha => ?_)
    obtain ⟨y, hy⟩ := hXG a ha
    exact mem_biUnion (x := y) ⟨a, ha, hy⟩ hy
  refine hYinf ((Finite.pi' fun i => GermSort.finite_of_cov (K := K)
    (A := (fun y : ι → S => y i) '' Y) ?_ (hYcov.image (by fun_prop))).subset
      fun y hy i => ⟨y, hy, rfl⟩)
  change Def[K] fun b => ∃ y, y ∈ Y ∧ y i = b
  fun_prop (disch := assumption)

end P0021
