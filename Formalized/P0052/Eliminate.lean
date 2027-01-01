module

public import Formalized.P0052.Reconstruct
public import Formalized.P0052.Splittings
import Formalized.Common.EncardUnion

/-!
# P0052: elimination of one variable, the combinatorial part

Let `𝓑` be a family of balls on a set `X`, and for every point `u` of `X` let `f u` be a list of `q`
subsets of a set `I`. Suppose that there are sets `D i` of at most `m` balls, for `i ∈ I`, that
control the traces of the entries of the lists on *small* sets: if two points lie in the same
members of `D i` for all `i` in a set `S` with at most `2 * q - 1` elements, then the entries of
their lists have the same traces on `S` (`P0052.IsControl`). In this file we describe the traces of
the entries on *all* finite sets by balls and by a bounded number of subsets of `I` for every ball.

* `P0052.IsNear`: the ball `B` has a splitting with at most `k` members, one of which is in `D i`.
* `P0052.enlarge`: the members of `D i` and the children of the balls that are near `i`. There are
  at most `m + m * k * k` of them (`P0052.IsControl.encard_enlarge_le`).
* `P0052.IsGood`: a property of a subset `Z` of `I` and a ball `B`. For every ball there are at most
  `q` good sets (`P0052.IsControl.encard_isGood_le`).
* `P0052.IsControl.exists_codedSet`: for every nonempty finite subset `J` of `I` and every entry
  `f u j` there are a ball `B` in the enlarged set for some element of `J` and a good set for `B`
  that has the same trace on `J` as `f u j`.

## The proof

We assume that `k` is at least `(2 * q - 1) * m`. A point of a ball `B` is *generic* for `i` if it
does not lie in any member of `D i` that is properly contained in `B` (`P0052.IsGeneric`). Let `S`
be a set of at most `2 * q - 1` elements that are not near `B`. Then `B` has points that are generic
for all elements of `S`, because otherwise at most `k` smaller balls from the sets `D i` with
`i ∈ S` would cover `B`, and some of them would form a splitting of `B`
(`P0052.IsControl.exists_isGeneric`). All these points lie in the same members of `D i` for `i ∈ S`,
so the entries of their lists have the same traces on `S` (`P0052.IsControl.exists_trace_eq`). There
are at most `q` of these traces, and they are compatible for different sets `S`. In other words,
they form a pattern system (`P0052.IsControl.isPatternSystem`), and the good sets for `B` are the
sets that are realized by this system. The rest follows from the theorems on pattern systems in
`Formalized.P0052.Reconstruct`.
-/

@[expose] public section

namespace P0052

variable {X I : Type*} {q : ℕ}

/-- The sets `D i` consist of at most `m` balls, one of which is the whole set. If two points `u`
and `u'` lie in the same members of the sets `D i` with `i ∈ S`, where `S` has at most `2 * q - 1`
elements, then every entry of the list `f u` has the same trace on `S` as some entry of `f u'`. -/
structure IsControl (𝓑 : Set (Set X)) (f : X → Fin q → Set I) (m : ℕ) (D : I → Set (Set X)) :
    Prop where
  subset : ∀ i, D i ⊆ 𝓑
  univ_mem : ∀ i, Set.univ ∈ D i
  encard_le : ∀ i, (D i).encard ≤ m
  trace : ∀ S : Finset I, S.card ≤ 2 * q - 1 → ∀ u u', (∀ i ∈ S, ∀ B ∈ D i, u ∈ B ↔ u' ∈ B) →
    ∀ j, ∃ j', ∀ i ∈ S, i ∈ f u j ↔ i ∈ f u' j'

/-- The ball `B` has a splitting with at most `k` members, one of which belongs to `D i`. -/
def IsNear (𝓑 : Set (Set X)) (D : I → Set (Set X)) (k : ℕ) (i : I) (B : Set X) : Prop :=
  ∃ C ∈ D i, ∃ 𝒞, IsSplitting 𝓑 B 𝒞 ∧ C ∈ 𝒞 ∧ 𝒞.card ≤ k

/-- The members of `D i` and the children of all balls that are near `i`. -/
def enlarge (𝓑 : Set (Set X)) (D : I → Set (Set X)) (k : ℕ) (i : I) : Set (Set X) :=
  D i ∪ {C | ∃ B ∈ 𝓑, IsNear 𝓑 D k i B ∧ IsChild 𝓑 C B}

/-- The point `u` of `B` does not lie in any member of `D i` that is properly contained in `B`. -/
def IsGeneric (D : I → Set (Set X)) (B : Set X) (i : I) (u : X) : Prop :=
  ∀ C ∈ D i, C ⊂ B → u ∉ C

/-- For some point `u` of `B` that is generic for all `s l`, some entry of the list `f u` contains
exactly those `s l` for which `b l` holds. -/
def Shows (f : X → Fin q → Set I) (D : I → Set (Set X)) (B : Set X) {κ : Type*} (s : κ → I)
    (b : κ → Prop) : Prop :=
  ∃ u ∈ B, (∀ l, IsGeneric D B (s l) u) ∧ ∃ j, ∀ l, s l ∈ f u j ↔ b l

/-- The set `Z` consists of elements that are not near `B`, and all its traces on `q` elements that
are not near `B` occur at generic points of `B`. -/
def IsGood (𝓑 : Set (Set X)) (f : X → Fin q → Set I) (D : I → Set (Set X)) (k : ℕ) (B : Set X)
    (Z : Set I) : Prop :=
  (∀ i ∈ Z, ¬ IsNear 𝓑 D k i B) ∧ ∀ s : Fin q → I, (∀ l, ¬ IsNear 𝓑 D k (s l) B) →
    Shows f D B s fun l => s l ∈ Z

/-- The set of all `i` that are not near `B` such that the pattern `b` on `s` together with `i`
occurs at a generic point of `B`. -/
def codedSet (𝓑 : Set (Set X)) (f : X → Fin q → Set I) (D : I → Set (Set X)) (k : ℕ) (B : Set X)
    {r : ℕ} (s : Fin r → I) (b : Fin r → Prop) : Set I :=
  {i | ¬ IsNear 𝓑 D k i B ∧ ∃ u ∈ B, (∀ l, IsGeneric D B (s l) u) ∧ IsGeneric D B i u ∧
    ∃ j, (∀ l, s l ∈ f u j ↔ b l) ∧ i ∈ f u j}

variable {𝓑 : Set (Set X)} {f : X → Fin q → Set I} {m : ℕ} {D : I → Set (Set X)}

/-! ### The enlarged sets of balls -/

/-- The members of the enlarged sets are balls. -/
theorem IsControl.enlarge_subset (h : IsControl 𝓑 f m D) (k : ℕ) (i : I) : enlarge 𝓑 D k i ⊆ 𝓑 := by
  rintro C (hC | ⟨B, -, -, hC⟩)
  exacts [h.subset i hC, hC.1]

/-- The enlarged set for `i` has at most `m + m * k * k` members. For every member `C` of `D i`
there are at most `k` balls with a splitting that contains `C` and has at most `k` members, and each
of these balls has at most `k` children. -/
theorem IsControl.encard_enlarge_le (h𝓑 : IsBallFamily 𝓑) (h : IsControl 𝓑 f m D) (k : ℕ) (i : I) :
    (enlarge 𝓑 D k i).encard ≤ (m + m * k * k : ℕ) := by
  have h₁ : {B ∈ 𝓑 | IsNear 𝓑 D k i B}.encard ≤ m * k := by
    refine (Set.encard_le_encard ?_).trans
      (Set.encard_biUnion_le_mul (h.encard_le i) fun C _ => h𝓑.encard_isSplitting_le C k)
    rintro B ⟨hB, C, hC, h'⟩
    exact Set.mem_biUnion hC ⟨hB, h'⟩
  have h₂ : {C | ∃ B ∈ 𝓑, IsNear 𝓑 D k i B ∧ IsChild 𝓑 C B}.encard ≤ m * k * k := by
    refine (Set.encard_le_encard ?_).trans
      (Set.encard_biUnion_le_mul (t := fun B => {C | IsChild 𝓑 C B}) h₁ fun B hB => ?_)
    · rintro C ⟨B, hB, hnear, hC⟩
      exact Set.mem_biUnion (show B ∈ {B ∈ 𝓑 | IsNear 𝓑 D k i B} from ⟨hB, hnear⟩) hC
    · obtain ⟨hB, C, -, 𝒞, h𝒞, -, hcard⟩ := hB
      exact (h𝓑.encard_isChild_le h𝒞).trans (Nat.cast_le.2 hcard)
  push_cast
  exact (Set.encard_union_le _ _).trans (add_le_add (h.encard_le i) h₂)

/-! ### Generic points -/

/-- If a set `S` of at most `2 * q - 1` elements contains no element that is near `B`, then `B` has
a point that is generic for all elements of `S`. Otherwise `B` would be covered by at most
`(2 * q - 1) * m` smaller balls from the sets `D i` with `i ∈ S`, and some of them would form a
splitting of `B`. -/
theorem IsControl.exists_isGeneric (h𝓑 : IsBallFamily 𝓑) (h : IsControl 𝓑 f m D) {k : ℕ}
    (hk : (2 * q - 1) * m ≤ k) {B : Set X} (hB : B ∈ 𝓑) {S : Finset I}
    (hS : ∀ i ∈ S, ¬ IsNear 𝓑 D k i B) (hcard : S.card ≤ 2 * q - 1) :
    ∃ u ∈ B, ∀ i ∈ S, IsGeneric D B i u := by
  classical
  by_contra! H
  have hfin (i : I) : (D i).Finite := Set.finite_of_encard_le_coe (h.encard_le i)
  let 𝓖 : Finset (Set X) := (S.biUnion fun i => (hfin i).toFinset).filter (· ⊂ B)
  have hmem (C : Set X) : C ∈ 𝓖 ↔ (∃ i ∈ S, C ∈ D i) ∧ C ⊂ B := by simp [𝓖]
  obtain ⟨𝒞, h𝒞𝓖, h𝒞, C, hC⟩ := h𝓑.exists_isSplitting hB (𝓖 := 𝓖)
    (fun C hC => by
      obtain ⟨⟨i, -, hCi⟩, hCB⟩ := (hmem C).1 hC
      exact ⟨h.subset i hCi, hCB⟩) fun u hu => by
      obtain ⟨i, hi, hu'⟩ := H u hu
      simp only [IsGeneric, not_forall, not_not] at hu'
      obtain ⟨C, hC, hCB, huC⟩ := hu'
      exact ⟨C, (hmem C).2 ⟨⟨i, hi, hC⟩, hCB⟩, huC⟩
  obtain ⟨⟨i, hi, hCi⟩, -⟩ := (hmem C).1 (h𝒞𝓖 hC)
  refine hS i hi ⟨C, hCi, 𝒞, h𝒞, hC, ?_⟩
  calc 𝒞.card ≤ 𝓖.card := Finset.card_le_card h𝒞𝓖
    _ ≤ (S.biUnion fun i => (hfin i).toFinset).card := Finset.card_filter_le _ _
    _ ≤ S.card * m := Finset.card_biUnion_le_card_mul _ _ _ fun i _ => by
      have := h.encard_le i
      rwa [(hfin i).encard_eq_coe_toFinset_card, Nat.cast_le] at this
    _ ≤ (2 * q - 1) * m := Nat.mul_le_mul_right m hcard
    _ ≤ k := hk

/-- If two points of `B` are generic for all elements of `S`, then the entries of their lists have
the same traces on `S`. -/
theorem IsControl.exists_trace_eq (h𝓑 : IsBallFamily 𝓑) (h : IsControl 𝓑 f m D) {B : Set X}
    (hB : B ∈ 𝓑) {S : Finset I} (hcard : S.card ≤ 2 * q - 1) {u u' : X} (hu : u ∈ B) (hu' : u' ∈ B)
    (hgu : ∀ i ∈ S, IsGeneric D B i u) (hgu' : ∀ i ∈ S, IsGeneric D B i u') (j : Fin q) :
    ∃ j', ∀ i ∈ S, i ∈ f u j ↔ i ∈ f u' j' := by
  refine h.trace S hcard u u' (fun i hi C hC => ?_) j
  -- A member of `D i` that contains a generic point of `B` contains `B`.
  have key {v v' : X} (hv : v ∈ B) (hv' : v' ∈ B) (hgv : IsGeneric D B i v) (hvC : v ∈ C) :
      v' ∈ C := by
    rcases h𝓑.subset_or_subset (h.subset i hC) hB hvC hv with hCB | hBC
    · rcases hCB.eq_or_ssubset with rfl | hss
      · exact hv'
      · exact absurd hvC (hgv C hC hss)
    · exact hBC hv'
  exact ⟨key hu hu' (hgu i hi), key hu' hu (hgu' i hi)⟩

/-! ### The pattern system of a ball -/

/-- The *patterns* on `S` at the ball `B` are the sets `{i ∈ S | i ∈ f u j}`, where `u` is a point
of `B` that is generic for all elements of `S`, and `f u j` is an entry of the list `f u`. -/
def patterns (f : X → Fin q → Set I) (D : I → Set (Set X)) (B : Set X) (S : Finset I) :
    Set (Finset I) :=
  {α | α ⊆ S ∧ ∃ u ∈ B, (∀ i ∈ S, IsGeneric D B i u) ∧ ∃ j, ∀ i ∈ S, i ∈ α ↔ i ∈ f u j}

/-- The patterns at `B` on sets of elements that are not near `B` form a pattern system: all of them
come from the `q` entries of the list at one generic point. -/
theorem IsControl.isPatternSystem (h𝓑 : IsBallFamily 𝓑) (h : IsControl 𝓑 f m D) (hq : 1 ≤ q) {k : ℕ}
    (hk : (2 * q - 1) * m ≤ k) {B : Set X} (hB : B ∈ 𝓑) :
    IsPatternSystem q {i | ¬ IsNear 𝓑 D k i B} (patterns f D B) := by
  classical
  have hgen {S : Finset I} (hS : ↑S ⊆ {i | ¬ IsNear 𝓑 D k i B}) (hcard : S.card ≤ 2 * q - 1) :
      ∃ u ∈ B, ∀ i ∈ S, IsGeneric D B i u :=
    h.exists_isGeneric h𝓑 hk hB (fun i hi => hS hi) hcard
  refine ⟨fun S _ _ α hα => hα.1, fun S hS hcard => ?_, fun S hS hcard => ?_,
    fun S S' hS hcard hS' α' => ⟨?_, ?_⟩⟩
  · obtain ⟨u, hu, hgu⟩ := hgen hS hcard
    exact ⟨S.filter (· ∈ f u ⟨0, hq⟩), Finset.filter_subset _ _, u, hu, hgu, ⟨0, hq⟩,
      fun i hi => by simp [hi]⟩
  · obtain ⟨u, hu, hgu⟩ := hgen hS hcard
    have : patterns f D B S ⊆ Set.range fun j : Fin q => S.filter (· ∈ f u j) := by
      rintro α ⟨hα, u', hu', hgu', j', hj'⟩
      obtain ⟨j, hj⟩ := h.exists_trace_eq h𝓑 hB hcard hu' hu hgu' hgu j'
      refine ⟨j, Finset.ext fun i => ?_⟩
      simp only [Finset.mem_filter]
      exact ⟨fun hi => (hj' i hi.1).2 ((hj i hi.1).2 hi.2),
        fun hi => ⟨hα hi, (hj i (hα hi)).1 ((hj' i (hα hi)).1 hi)⟩⟩
    refine (Set.encard_le_encard this).trans ?_
    rw [← Set.image_univ]
    refine (Set.encard_image_le _ _).trans ?_
    simp
  · rintro ⟨hα', u', hu', hgu', j', hj'⟩
    obtain ⟨u, hu, hgu⟩ := hgen hS hcard
    obtain ⟨j, hj⟩ := h.exists_trace_eq h𝓑 hB ((Finset.card_le_card hS').trans hcard) hu' hu hgu'
      (fun i hi => hgu i (hS' hi)) j'
    refine ⟨S.filter (· ∈ f u j), ⟨Finset.filter_subset _ _, u, hu, hgu, j,
      fun i hi => by simp [hi]⟩, fun i => ?_⟩
    simp only [Finset.mem_filter]
    exact ⟨fun hi => ⟨hα' hi, hS' (hα' hi), (hj i (hα' hi)).1 ((hj' i (hα' hi)).1 hi)⟩,
      fun hi => (hj' i hi.1).2 ((hj i hi.1).2 hi.2.2)⟩
  · rintro ⟨α, ⟨hα, u, hu, hgu, j, hj⟩, hα'⟩
    exact ⟨fun i hi => ((hα' i).1 hi).1, u, hu, fun i hi => hgu i (hS' hi), j, fun i hi =>
      ⟨fun hi' => (hj i (hS' hi)).1 ((hα' i).1 hi').2, fun hi' =>
        (hα' i).2 ⟨hi, (hj i (hS' hi)).2 hi'⟩⟩⟩

/-- A nonempty finite set with at most `n` elements is the range of an `n`-tuple. For `n = 0` this
is also true for the empty set. -/
theorem exists_tuple_range_eq {S : Finset I} {n : ℕ} (hS : S.Nonempty ∨ n = 0) (hn : S.card ≤ n) :
    ∃ s : Fin n → I, Set.range s = S := by
  rcases hS with hS | rfl
  · have : Nonempty S := hS.to_subtype
    obtain ⟨e⟩ : Nonempty (S ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
    refine ⟨fun l => ((Function.invFun e l : S) : I), ?_⟩
    ext i
    refine ⟨?_, fun hi => ?_⟩
    · rintro ⟨l, rfl⟩
      exact (Function.invFun e l : S).2
    · obtain ⟨l, hl⟩ := Function.invFun_surjective e.injective ⟨i, hi⟩
      exact ⟨l, congrArg Subtype.val hl⟩
  · obtain rfl : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    exact ⟨Fin.elim0, by simp⟩

/-- The good sets for `B` are the sets that are realized by the pattern system of `B`. -/
theorem IsControl.isGood_iff (h𝓑 : IsBallFamily 𝓑) (h : IsControl 𝓑 f m D) (hq : 1 ≤ q) {k : ℕ}
    (hk : (2 * q - 1) * m ≤ k) {B : Set X} (hB : B ∈ 𝓑) {Z : Set I} :
    IsGood 𝓑 f D k B Z ↔ IsRealized q {i | ¬ IsNear 𝓑 D k i B} (patterns f D B) Z := by
  classical
  refine and_congr Iff.rfl ⟨fun hZ S hS hcard => ?_, fun hZ s hs => ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨α, hα⟩ := (h.isPatternSystem h𝓑 hq hk hB).nonempty ∅ (by simp) (by simp)
      exact ⟨α, hα, by simp⟩
    · obtain ⟨s, hs⟩ := exists_tuple_range_eq (.inl hne) hcard
      have hsS (l : Fin q) : s l ∈ S := by
        rw [← Finset.mem_coe, ← hs]
        exact ⟨l, rfl⟩
      obtain ⟨u, hu, hgu, j, hj⟩ := hZ s fun l => hS (hsS l)
      have hS' (i : I) (hi : i ∈ S) : ∃ l, s l = i := by
        rwa [← Finset.mem_coe, ← hs] at hi
      refine ⟨S.filter (· ∈ Z), ⟨Finset.filter_subset _ _, u, hu, fun i hi => ?_, j,
        fun i hi => ?_⟩, fun i hi => by simp [hi]⟩
      · obtain ⟨l, rfl⟩ := hS' i hi
        exact hgu l
      · obtain ⟨l, rfl⟩ := hS' i hi
        simpa [hi] using (hj l).symm
  · obtain ⟨α, ⟨-, u, hu, hgu, j, hj⟩, hα⟩ := hZ (Finset.univ.image s)
      (by simpa [Set.subset_def] using hs) (Finset.card_image_le.trans (by simp))
    have hs' (l : Fin q) : s l ∈ Finset.univ.image s :=
      Finset.mem_image_of_mem s (Finset.mem_univ l)
    exact ⟨u, hu, fun l => hgu _ (hs' l), j, fun l => (hj _ (hs' l)).symm.trans (hα _ (hs' l))⟩

/-- For every ball `B` there are at most `q` good sets. -/
theorem IsControl.encard_isGood_le (h𝓑 : IsBallFamily 𝓑) (h : IsControl 𝓑 f m D) (hq : 1 ≤ q)
    {k : ℕ} (hk : (2 * q - 1) * m ≤ k) {B : Set X} (hB : B ∈ 𝓑) :
    {Z | IsGood 𝓑 f D k B Z}.encard ≤ q := by
  simp only [h.isGood_iff h𝓑 hq hk hB]
  exact (h.isPatternSystem h𝓑 hq hk hB).encard_isRealized_le hq

/-- **The traces of the entries on finite sets.** Let `J` be a nonempty finite subset of `I`, let
`u` be a point, and let `f u j` be an entry of the list `f u`. Then there are an element `i` of `J`,
a ball `B` in the enlarged set for `i` and a good set for `B` that has the same trace on `J` as
`f u j`. The good set is of the form `P0052.codedSet`, so it is determined by `B`, a tuple `s` of
`q - 1` elements of `I` and a pattern `b` on this tuple.

The ball `B` is the smallest ball that contains `u` and belongs to the enlarged set for some element
of `J`. Then no element of `J` is near `B`, and `u` is generic for all elements of `J`. -/
theorem IsControl.exists_codedSet (h𝓑 : IsBallFamily 𝓑) (h : IsControl 𝓑 f m D) {k : ℕ}
    (hk : (2 * q - 1) * m ≤ k) {J : Finset I} (hJ : J.Nonempty) (u : X) (j : Fin q) :
    ∃ i ∈ J, ∃ B ∈ enlarge 𝓑 D k i, ∃ (s : Fin (q - 1) → I) (b : Fin (q - 1) → Prop),
      IsGood 𝓑 f D k B (codedSet 𝓑 f D k B s b) ∧
        ∀ i ∈ J, i ∈ codedSet 𝓑 f D k B s b ↔ i ∈ f u j := by
  classical
  have hq : 1 ≤ q := j.pos
  -- the smallest ball `B` that contains `u` and belongs to one of the enlarged sets
  let 𝓔 : Set (Set X) := {B | (∃ i ∈ J, B ∈ enlarge 𝓑 D k i) ∧ u ∈ B}
  have hfin : 𝓔.Finite := by
    refine (J.finite_toSet.biUnion fun i _ =>
      Set.finite_of_encard_le_coe (h.encard_enlarge_le h𝓑 k i)).subset ?_
    rintro B ⟨⟨i, hi, hB⟩, -⟩
    exact Set.mem_biUnion hi hB
  obtain ⟨i₀, hi₀⟩ := hJ
  obtain ⟨B, hBmin⟩ := hfin.exists_minimal
    ⟨Set.univ, ⟨i₀, hi₀, Or.inl (h.univ_mem i₀)⟩, Set.mem_univ u⟩
  obtain ⟨⟨i₁, hi₁, hBi₁⟩, huB⟩ := hBmin.prop
  have hB : B ∈ 𝓑 := h.enlarge_subset k i₁ hBi₁
  have hmin (i : I) (hi : i ∈ J) (C : Set X) (hC : C ∈ enlarge 𝓑 D k i) (hCB : C ⊂ B) : u ∉ C :=
    fun huC => hBmin.not_lt ⟨⟨i, hi, hC⟩, huC⟩ hCB
  -- No element of `J` is near `B`, because otherwise a child of `B` would be a smaller such ball.
  have hnear (i : I) (hi : i ∈ J) : ¬ IsNear 𝓑 D k i B := fun hiB => by
    obtain ⟨-, -, 𝒞, h𝒞, -, -⟩ := id hiB
    obtain ⟨C, hC, huC⟩ : ∃ C ∈ 𝒞, u ∈ C := by simpa [← h𝒞.sUnion_eq] using huB
    obtain ⟨C', hC', hCC'⟩ := h𝓑.exists_isChild hB h𝒞 (h𝒞.mem C hC) (h𝒞.ssubset C hC)
    exact hmin i hi C' (Or.inr ⟨B, hB, hiB, hC'⟩) hC'.2.1 (hCC' huC)
  have hgen (i : I) (hi : i ∈ J) : IsGeneric D B i u := fun C hC => hmin i hi C (Or.inl hC)
  -- So the trace of `f u j` on `J` is the trace of a set that is realized by the pattern system.
  have hP := h.isPatternSystem h𝓑 hq hk hB
  obtain ⟨S₀, α, -, hcard, hS₀, -, hreal, hJY⟩ := hP.exists_extensionSet hq (J := (J : Set I))
    (fun i hi => hnear i hi) ⟨i₀, hi₀⟩ (Y := f u j) fun S hS _ =>
      ⟨S.filter (· ∈ f u j), ⟨Finset.filter_subset _ _, u, huB, fun i hi => hgen i (hS hi), j,
        fun i hi => by simp [hi]⟩, fun i hi => by simp [hi]⟩
  obtain ⟨s, hs⟩ := exists_tuple_range_eq (S := S₀) (n := q - 1) (hS₀.imp_right (by omega))
    (by omega)
  have hs' (i : I) : i ∈ S₀ ↔ ∃ l, s l = i := by
    rw [← Finset.mem_coe, ← hs]
    rfl
  have hcoded : codedSet 𝓑 f D k B s (fun l => s l ∈ α) =
      extensionSet {i | ¬ IsNear 𝓑 D k i B} (patterns f D B) S₀ α := by
    ext i
    constructor
    · rintro ⟨hi, u', hu', hgs, hgi, j', hj', hij'⟩
      refine ⟨hi, (insert i S₀).filter (· ∈ f u' j'), ⟨Finset.filter_subset _ _, u', hu',
        fun i' hi' => ?_, j', fun i' hi' => by simp only [Finset.mem_filter, hi', true_and]⟩,
        fun i' hi' => ?_, by simp [hij']⟩
      · rcases Finset.mem_insert.1 hi' with rfl | hi'
        · exact hgi
        · obtain ⟨l, rfl⟩ := (hs' i').1 hi'
          exact hgs l
      · obtain ⟨l, rfl⟩ := (hs' i').1 hi'
        simp only [Finset.mem_filter, Finset.mem_insert_of_mem hi', true_and, hj' l]
    · rintro ⟨hi, β, ⟨-, u', hu', hgu', j', hj'⟩, hβα, hiβ⟩
      have hl (l : Fin (q - 1)) : s l ∈ S₀ := (hs' _).2 ⟨l, rfl⟩
      exact ⟨hi, u', hu', fun l => hgu' _ (Finset.mem_insert_of_mem (hl l)),
        hgu' i (Finset.mem_insert_self _ _), j',
        fun l => (hj' _ (Finset.mem_insert_of_mem (hl l))).symm.trans (hβα _ (hl l)),
        (hj' i (Finset.mem_insert_self _ _)).1 hiβ⟩
  refine ⟨i₁, hi₁, B, hBi₁, s, fun l => s l ∈ α, ?_, fun i hi => ?_⟩
  · rw [hcoded, h.isGood_iff h𝓑 hq hk hB]
    exact hreal
  · rw [hcoded]
    exact hJY i hi

end P0052
