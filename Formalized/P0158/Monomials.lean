module

public import Mathlib.Combinatorics.Colex
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-!
# Monomials that are not combinations of smaller monomials

Let `R` be a relation between a linearly ordered set `V` and a finite set `W`. For `a : V` let
`χ_a : W → ℝ` be the function with the value `1` at `w` if `R a w` and `0` otherwise, and for a
finite set `B` of elements of `V` let `χ_B` be the product of the functions `χ_a` with `a ∈ B`.
We order the finite subsets of `V` colexicographically: `B' < B` if the largest element of the
symmetric difference belongs to `B`. For a finite set `S` let `basic R S` be the set of all
`B ⊆ S` such that `χ_B` is not a linear combination of the functions `χ_B'` with `B' ⊆ S` and
`B' < B`.

In the application `W` is a finite set of parameters with different traces on `S`, and
`R a w` says that a formula is true for `a` and `w`. The set `basic R S` has as many elements as
`W`, it is closed under subsets, and its members are shattered. So it plays the role of the family
of the shattered sets in the lemma of Sauer and Shelah, with additional properties for pairs.

* `P0158.chi`, `P0158.lowerSpan`, `P0158.basic`: the definitions.
* `P0158.subset_mem_basic`: subsets of members are members.
* `P0158.mem_basic_of_map`: the set `basic R S` can only grow if `S` gets smaller and the elements
  of `W` are replaced by representatives of their traces.
* `P0158.card_basic`: the number of members is the number of elements of `W`.
* `P0158.exists_trace_eq`: members are shattered.
* `P0158.exists_distinguish`: a property of the pairs that are members.
* `P0158.card_bad_le`: if `W` is covered by `n` sets, then a set `A` contains at most
  `n * (|A| + 1)` pairs that are members and are not shattered by one of the `n` sets alone.
-/

@[expose] public section

open Finset

namespace P0158

variable {V W W' : Type*} (R : V → W → Prop) (R' : V → W' → Prop)

open Classical in
/-- The function `χ_B`: its value at `w` is `1` if `R a w` for all `a ∈ B`, and `0` otherwise. -/
noncomputable def chi (B : Finset V) : W → ℝ := fun w => if ∀ a ∈ B, R a w then 1 else 0

theorem chi_empty : chi R ∅ = 1 := by
  funext w
  simp [chi]

variable [LinearOrder V]

theorem chi_union (B E : Finset V) : chi R (B ∪ E) = chi R B * chi R E := by
  classical
  funext w
  have h : (∀ a ∈ B ∪ E, R a w) ↔ (∀ a ∈ B, R a w) ∧ ∀ a ∈ E, R a w := by
    simp only [mem_union]
    exact ⟨fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩,
      fun h a ha => ha.elim (h.1 a) (h.2 a)⟩
  simp only [chi, Pi.mul_apply, h]
  by_cases h1 : ∀ a ∈ B, R a w
  · by_cases h2 : ∀ a ∈ E, R a w
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2, mul_one]
    · rw [ite_eq_right fun h => h2 h.2, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right fun h => h1 h.1, ite_eq_right h1, zero_mul]

/-- The space of the linear combinations of the functions `χ_B'` with `B' ⊆ S` and `B' < B`. -/
noncomputable def lowerSpan (S B : Finset V) : Submodule ℝ (W → ℝ) :=
  Submodule.span ℝ (chi R '' {B' | B' ⊆ S ∧ toColex B' < toColex B})

open Classical in
/-- The set of all `B ⊆ S` such that `χ_B` is not a linear combination of the functions `χ_B'`
with `B' ⊆ S` and `B' < B`. -/
noncomputable def basic (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter fun B => chi R B ∉ lowerSpan R S B

variable {R R'} {S S' B B' : Finset V}

theorem mem_basic : B ∈ basic R S ↔ B ⊆ S ∧ chi R B ∉ lowerSpan R S B := by
  classical
  simp [basic]

/-- The colexicographic order is compatible with unions with a disjoint set. -/
theorem toColex_union_lt {s t E : Finset V} (h : toColex s < toColex t) (hE : Disjoint E t) :
    toColex (s ∪ E) < toColex (t ∪ E) := by
  rw [Colex.toColex_lt_toColex_iff_exists_forall_lt] at h ⊢
  obtain ⟨a, hat, has, ha⟩ := h
  refine ⟨a, mem_union_left _ hat, ?_, fun b hb hb' => ?_⟩
  · rw [mem_union, not_or]
    exact ⟨has, fun haE => disjoint_left.1 hE haE hat⟩
  · rw [mem_union, not_or] at hb'
    rcases mem_union.1 hb with hb | hb
    · exact ha b hb hb'.1
    · exact absurd hb hb'.2

/-- **Subsets of members are members.** -/
theorem subset_mem_basic (hB : B ∈ basic R S) (h : B' ⊆ B) : B' ∈ basic R S := by
  classical
  rw [mem_basic] at hB ⊢
  refine ⟨h.trans hB.1, fun hmem => hB.2 ?_⟩
  have hE : Disjoint (B \ B') B' := sdiff_disjoint
  have hBE : B' ∪ B \ B' = B := union_sdiff_of_subset h
  have key : lowerSpan R S B' ≤
      (lowerSpan R S B).comap (LinearMap.mulRight ℝ (chi R (B \ B'))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨B'', ⟨hS, hlt⟩, rfl⟩
    refine Submodule.subset_span ⟨B'' ∪ B \ B', ⟨?_, ?_⟩, ?_⟩
    · exact union_subset hS (sdiff_subset.trans hB.1)
    · simpa [hBE] using toColex_union_lt hlt hE
    · simp [chi_union]
  have := key hmem
  simpa [← chi_union, hBE] using this

/-- **Locality.** Let `S' ⊆ S`, and let `ρ` map every element of `W` to an element of `W'` with the
same trace on `S'`. Then every member of `basic R S` that is contained in `S'` belongs to
`basic R' S'`. -/
theorem mem_basic_of_map (hS : S' ⊆ S) (ρ : W → W') (hρ : ∀ w, ∀ a ∈ S', R a w ↔ R' a (ρ w))
    (hB : B ∈ basic R S) (hBS : B ⊆ S') : B ∈ basic R' S' := by
  classical
  rw [mem_basic] at hB ⊢
  refine ⟨hBS, fun hmem => hB.2 ?_⟩
  have hchi : ∀ B'' : Finset V, B'' ⊆ S' → (chi R' B'') ∘ ρ = chi R B'' := by
    intro B'' hB''
    funext w
    simp only [Function.comp_apply, chi]
    refine if_congr (forall₂_congr fun a ha => (hρ w a (hB'' ha)).symm) rfl rfl
  have key : lowerSpan R' S' B ≤ (lowerSpan R S B).comap (LinearMap.funLeft ℝ ℝ ρ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨B'', ⟨hS', hlt⟩, rfl⟩
    refine Submodule.subset_span ⟨B'', ⟨hS'.trans hS, hlt⟩, ?_⟩
    exact (hchi B'' hS').symm
  have := key hmem
  rw [Submodule.mem_comap] at this
  rwa [show LinearMap.funLeft ℝ ℝ ρ (chi R' B) = chi R B from hchi B hBS] at this

/-! ### The members give a basis -/

/-- Every function `χ_B` with `B ⊆ S` is a linear combination of such functions for members of
`basic R S`. -/
theorem chi_mem_span_basic (hB : B ⊆ S) :
    chi R B ∈ Submodule.span ℝ (chi R '' (basic R S : Set (Finset V))) := by
  classical
  by_contra hcon
  let bad := S.powerset.filter fun B => chi R B ∉
    Submodule.span ℝ (chi R '' (basic R S : Set (Finset V)))
  have hne : bad.Nonempty := ⟨B, mem_filter.2 ⟨mem_powerset.2 hB, hcon⟩⟩
  obtain ⟨B₀, hB₀, hmin⟩ := exists_min_image bad (fun B => toColex B) hne
  obtain ⟨hB₀S, hB₀n⟩ := mem_filter.1 hB₀
  rw [mem_powerset] at hB₀S
  by_cases hb : B₀ ∈ basic R S
  · exact hB₀n (Submodule.subset_span ⟨B₀, hb, rfl⟩)
  · have hmem : chi R B₀ ∈ lowerSpan R S B₀ := by
      by_contra h
      exact hb (mem_basic.2 ⟨hB₀S, h⟩)
    refine hB₀n (Submodule.span_le.2 ?_ hmem)
    rintro _ ⟨B', ⟨hB'S, hlt⟩, rfl⟩
    by_contra h
    exact absurd (hmin B' (mem_filter.2 ⟨mem_powerset.2 hB'S, h⟩)) (not_le.2 hlt)

/-- The functions `χ_B` for the members of `basic R S` are linearly independent. -/
theorem linearIndependent_chi (R : V → W → Prop) (S : Finset V) :
    LinearIndependent ℝ fun B : (basic R S : Set (Finset V)) => chi R B.1 := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀, hg₀⟩ := hcon
  let t := s.filter fun i => g i ≠ 0
  obtain ⟨B₀, hB₀, hmax⟩ := exists_max_image t (fun i => toColex i.1) ⟨i₀, mem_filter.2 ⟨hi₀, hg₀⟩⟩
  obtain ⟨hB₀s, hgB₀⟩ := mem_filter.1 hB₀
  refine (mem_basic.1 B₀.2).2 ?_
  have h1 : g B₀ • chi R B₀.1 + ∑ i ∈ s.erase B₀, g i • chi R i.1 = 0 := by
    rw [← hsum, ← add_sum_erase s _ hB₀s]
  have h2 : chi R B₀.1 = (g B₀)⁻¹ • (-∑ i ∈ s.erase B₀, g i • chi R i.1) := by
    rw [← eq_neg_of_add_eq_zero_left h1, smul_smul, inv_mul_cancel₀ hgB₀, one_smul]
  rw [h2]
  refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_))
  by_cases hgi : g i = 0
  · rw [hgi, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, ⟨(mem_basic.1 i.2).1, ?_⟩, rfl⟩)
    have hle := hmax i (mem_filter.2 ⟨(mem_erase.1 hi).2, hgi⟩)
    refine lt_of_le_of_ne hle fun h => (mem_erase.1 hi).1 ?_
    exact Subtype.ext (toColex_inj.1 h)

omit [LinearOrder V] in
theorem chi_singleton (R : V → W → Prop) (a : V) (w : W) [Decidable (R a w)] :
    chi R {a} w = if R a w then 1 else 0 := by
  simp [chi]

/-- If the elements of the finite set `W` have different traces on `S`, then every function on `W`
is a linear combination of the functions `χ_B` with `B ⊆ S`. -/
theorem span_chi_eq_top [Fintype W] (hinj : ∀ w w', (∀ a ∈ S, R a w ↔ R a w') → w = w') :
    Submodule.span ℝ (chi R '' {B | B ⊆ S}) = ⊤ := by
  classical
  set P := Submodule.span ℝ (chi R '' {B | B ⊆ S}) with hP
  -- the function that is `1` at `w` and `0` elsewhere, as a product
  have prod_mem : ∀ (w : W) (E : Finset V), E ⊆ S → ∀ B : Finset V, B ⊆ S →
      chi R B * ∏ a ∈ E, (if R a w then chi R {a} else 1 - chi R {a}) ∈ P := by
    intro w E
    induction E using Finset.induction_on with
    | empty =>
      intro _ B hB
      rw [prod_empty, mul_one]
      exact Submodule.subset_span ⟨B, hB, rfl⟩
    | insert a E ha ih =>
      intro hE B hB
      have hES : E ⊆ S := (subset_insert a E).trans hE
      have haS : B ∪ {a} ⊆ S := union_subset hB (singleton_subset_iff.2 (hE (mem_insert_self a E)))
      have h1 := ih hES (B ∪ {a}) haS
      rw [chi_union] at h1
      rw [prod_insert ha]
      by_cases hR : R a w
      · rw [ite_eq_left hR, ← mul_assoc]
        exact h1
      · rw [ite_eq_right hR, ← mul_assoc, mul_sub, mul_one, sub_mul]
        exact Submodule.sub_mem _ (ih hES B hB) h1
  have single_mem : ∀ w : W, Pi.single w (1 : ℝ) ∈ P := by
    intro w
    have h := prod_mem w S subset_rfl ∅ (empty_subset S)
    rw [chi_empty, one_mul] at h
    convert h using 1
    funext w'
    rw [Finset.prod_apply]
    by_cases hw : w' = w
    · subst hw
      rw [Pi.single_eq_same]
      refine (prod_eq_one fun a _ => ?_).symm
      by_cases hR : R a w' <;> simp [hR, chi_singleton]
    · rw [Pi.single_eq_of_ne hw]
      have : ∃ a ∈ S, ¬ (R a w ↔ R a w') := by
        by_contra h
        push Not at h
        exact hw (hinj w w' h).symm
      obtain ⟨a, ha, hne⟩ := this
      refine (prod_eq_zero ha ?_).symm
      by_cases hR : R a w <;> by_cases hR' : R a w' <;> simp_all [chi_singleton]
  refine eq_top_iff.2 fun f _ => ?_
  rw [pi_eq_sum_univ' f]
  refine Submodule.sum_mem _ fun w _ => ?_
  exact Submodule.smul_mem _ _ (single_mem w)

/-- **The number of members.** If the elements of the finite set `W` have different traces on `S`,
then `basic R S` has as many elements as `W`. -/
theorem card_basic [Fintype W] (hinj : ∀ w w', (∀ a ∈ S, R a w ↔ R a w') → w = w') :
    (basic R S).card = Fintype.card W := by
  classical
  have hle := (linearIndependent_chi R S).fintype_card_le_finrank
  have htop : Submodule.span ℝ (Set.range fun B : (basic R S : Set (Finset V)) => chi R B.1) =
      ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← span_chi_eq_top hinj]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨B, hB, rfl⟩
    have := chi_mem_span_basic (R := R) hB
    rwa [Set.image_eq_range] at this
  have hge := finrank_range_le_card (R := ℝ) fun B : (basic R S : Set (Finset V)) => chi R B.1
  rw [Set.finrank, htop, finrank_top] at hge
  rw [Module.finrank_fintype_fun_eq_card] at hle hge
  have := le_antisymm hle hge
  simpa using this

/-! ### Members are shattered -/

/-- **Members are shattered.** If `B` belongs to `basic R S`, then every subset of `B` is the trace
on `B` of an element of `W`. -/
theorem exists_trace_eq (hB : B ∈ basic R S) {D : Finset V} (hD : D ⊆ B) :
    ∃ w, ∀ a ∈ B, R a w ↔ a ∈ D := by
  classical
  -- the traces on `B`, with the relation `∈`
  let T : Finset (Finset V) := B.powerset.filter fun D => ∃ w, B.filter (fun a => R a w) = D
  let R' : V → T → Prop := fun a D => a ∈ D.1
  have hT : ∀ D : T, D.1 ⊆ B := fun D => mem_powerset.1 (mem_filter.1 D.2).1
  have hmem : B ∈ basic R' B := by
    refine mem_basic_of_map (mem_basic.1 hB).1
      (fun w => ⟨B.filter fun a => R a w, mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _),
        w, rfl⟩⟩) (fun w a ha => ?_) hB subset_rfl
    simp [R', ha]
  have hall : basic R' B = B.powerset := by
    ext E
    exact ⟨fun h => mem_powerset.2 (mem_basic.1 h).1,
      fun h => subset_mem_basic hmem (mem_powerset.1 h)⟩
  have hcard := card_basic (R := R') (S := B) fun D D' h => by
    refine Subtype.ext (Finset.ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩)
    · exact (h a (hT D ha)).1 ha
    · exact (h a (hT D' ha)).2 ha
  rw [hall, Fintype.card_coe] at hcard
  have hTeq : T = B.powerset := eq_of_subset_of_card_le (filter_subset _ _) hcard.le
  have hDT : D ∈ T := hTeq ▸ mem_powerset.2 hD
  obtain ⟨w, hw⟩ := (mem_filter.1 hDT).2
  refine ⟨w, fun a ha => ?_⟩
  rw [← hw, mem_filter]
  exact ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩

/-- **Pairs.** If the pair `{a, b}` belongs to `basic R S` and `a' < a` and `b' < b` are elements
of `S`, then some element of `W` distinguishes `a` from `a'` and also `b` from `b'`. -/
theorem exists_distinguish {a b a' b' : V} (hB : {a, b} ∈ basic R S) (hab : a ≠ b) (ha'S : a' ∈ S)
    (hb'S : b' ∈ S) (ha : a' < a) (hb : b' < b) :
    ∃ w, ¬ (R a w ↔ R a' w) ∧ ¬ (R b w ↔ R b' w) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hS, hn⟩ := mem_basic.1 hB
  have haS : a ∈ S := hS (by simp)
  have hbS : b ∈ S := hS (by simp)
  refine hn ?_
  have pair : ∀ x y : V, chi R {x, y} = chi R {x} * chi R {y} := fun x y => by
    rw [← chi_union, insert_eq]
  have heq : chi R {a, b} = chi R {a, b'} + chi R {a', b} - chi R {a', b'} := by
    funext w
    simp only [pair, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, chi_singleton]
    have := hcon w
    by_cases h1 : R a w <;> by_cases h2 : R a' w <;> by_cases h3 : R b w <;>
      by_cases h4 : R b' w <;> simp_all
  rw [heq]
  have lt : ∀ {s : Finset V} (x : V), x ∈ ({a, b} : Finset V) → x ∉ s →
      (∀ y ∈ s, y ∉ ({a, b} : Finset V) → y < x) → toColex s < toColex ({a, b} : Finset V) :=
    fun x hx hxs h => Colex.toColex_lt_toColex_iff_exists_forall_lt.2 ⟨x, hx, hxs, h⟩
  refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · refine Submodule.subset_span ⟨{a, b'}, ⟨?_, lt b (by simp) ?_ ?_⟩, rfl⟩
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact haS
      · exact (mem_singleton.1 hx) ▸ hb'S
    · simp [hab.symm, hb.ne']
    · intro y hy hy'
      rcases mem_insert.1 hy with rfl | hy
      · exact absurd (mem_insert_self _ _) hy'
      · exact (mem_singleton.1 hy) ▸ hb
  · refine Submodule.subset_span ⟨{a', b}, ⟨?_, lt a (by simp) ?_ ?_⟩, rfl⟩
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ha'S
      · exact (mem_singleton.1 hx) ▸ hbS
    · simp [hab, ha.ne']
    · intro y hy hy'
      rcases mem_insert.1 hy with rfl | hy
      · exact ha
      · exact absurd (by simp [mem_singleton.1 hy]) hy'
  · refine Submodule.subset_span ⟨{a', b'}, ⟨?_, lt (max a b) ?_ ?_ ?_⟩, rfl⟩
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ha'S
      · exact (mem_singleton.1 hx) ▸ hb'S
    · rcases max_choice a b with h | h <;> simp [h]
    · have h1 : a' < max a b := ha.trans_le (le_max_left _ _)
      have h2 : b' < max a b := hb.trans_le (le_max_right _ _)
      simp [h1.ne', h2.ne']
    · intro y hy _
      rcases mem_insert.1 hy with rfl | hy
      · exact ha.trans_le (le_max_left _ _)
      · exact (mem_singleton.1 hy) ▸ hb.trans_le (le_max_right _ _)

/-! ### Pairs that are not shattered inside one part -/

/-- **Colours.** Let the finite set `W` be covered by the sets `T 1, …, T n`. We call a pair
`B ∈ basic R S` *bad* if no `T ρ` alone gives all four traces on `B`. Then every set `A ⊆ S`
contains at most `n * (|A| + 1)` bad pairs. -/
theorem card_bad_le [Fintype W] {n : ℕ} (T : Fin n → Set W) (hT : ∀ w, ∃ ρ, w ∈ T ρ)
    (A : Finset V) (bad : Finset (Finset V)) (hbad : ∀ B ∈ bad, B ∈ basic R S ∧ B ⊆ A ∧
      B.card = 2 ∧ ¬ ∃ ρ, ∀ D ⊆ B, ∃ w ∈ T ρ, ∀ a ∈ B, R a w ↔ a ∈ D) :
    bad.card ≤ n * (A.card + 1) := by
  classical
  -- the restrictions to the parts, as one linear map
  let Φ : (W → ℝ) →ₗ[ℝ] (Fin n → W → ℝ) :=
    { toFun := fun f ρ w => if w ∈ T ρ then f w else 0
      map_add' := fun f g => by
        funext ρ w
        by_cases h : w ∈ T ρ <;> simp [h]
      map_smul' := fun c f => by
        funext ρ w
        by_cases h : w ∈ T ρ <;> simp [h] }
  have hΦ : LinearMap.ker Φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun f hf => ?_
    funext w
    obtain ⟨ρ, hρ⟩ := hT w
    have := congrFun (congrFun hf ρ) w
    simpa [Φ, hρ] using this
  let G : Fin n × Option A → (Fin n → W → ℝ) := fun q =>
    Pi.single q.1 (Φ (q.2.elim 1 fun c => chi R {c.1}) q.1)
  let P := Submodule.span ℝ (Set.range G)
  have hG : ∀ (ρ : Fin n) (g : W → ℝ), g ∈ Submodule.span ℝ
      (Set.range fun o : Option A => o.elim (1 : W → ℝ) fun c => chi R {c.1}) →
      Pi.single ρ (Φ g ρ) ∈ P := by
    intro ρ g hg
    let Ψ : (W → ℝ) →ₗ[ℝ] (Fin n → W → ℝ) :=
      (LinearMap.single ℝ (fun _ : Fin n => W → ℝ) ρ).comp ((LinearMap.proj ρ).comp Φ)
    have : Submodule.span ℝ
        (Set.range fun o : Option A => o.elim (1 : W → ℝ) fun c => chi R {c.1}) ≤ P.comap Ψ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨o, rfl⟩
      exact Submodule.subset_span ⟨(ρ, o), rfl⟩
    exact this hg
  have hmem : ∀ B ∈ bad, Φ (chi R B) ∈ P := by
    intro B hB
    obtain ⟨-, hBA, hcard, hno⟩ := hbad B hB
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hcard
    have haA : a ∈ A := hBA (by simp)
    have hbA : b ∈ A := hBA (by simp)
    have hsum : Φ (chi R {a, b}) = ∑ ρ, Pi.single ρ (Φ (chi R {a, b}) ρ) :=
      (Finset.univ_sum_single _).symm
    rw [hsum]
    refine Submodule.sum_mem _ fun ρ _ => ?_
    have h1 : (1 : W → ℝ) ∈ Submodule.span ℝ
        (Set.range fun o : Option A => o.elim (1 : W → ℝ) fun c => chi R {c.1}) :=
      Submodule.subset_span ⟨none, rfl⟩
    have hc : ∀ c (hc : c ∈ A), chi R {c} ∈ Submodule.span ℝ
        (Set.range fun o : Option A => o.elim (1 : W → ℝ) fun c => chi R {c.1}) :=
      fun c hc => Submodule.subset_span ⟨some ⟨c, hc⟩, rfl⟩
    -- one of the four traces does not occur in the part `T ρ`
    have hmiss : ∃ D ⊆ ({a, b} : Finset V), ∀ w ∈ T ρ, ¬ ∀ x ∈ ({a, b} : Finset V),
        R x w ↔ x ∈ D := by
      by_contra h
      push Not at h
      exact hno ⟨ρ, h⟩
    obtain ⟨D, hD, hDw⟩ := hmiss
    have pair : chi R {a, b} = chi R {a} * chi R {b} := by rw [← chi_union, insert_eq]
    have key : ∃ g ∈ Submodule.span ℝ
        (Set.range fun o : Option A => o.elim (1 : W → ℝ) fun c => chi R {c.1}),
        Φ (chi R {a, b}) ρ = Φ g ρ := by
      have hDw' : ∀ w ∈ T ρ, ¬ ((R a w ↔ a ∈ D) ∧ (R b w ↔ b ∈ D)) := fun w hw h =>
        hDw w hw fun x hx => by
          rcases mem_insert.1 hx with rfl | hx
          · exact h.1
          · exact (mem_singleton.1 hx) ▸ h.2
      have ext : ∀ g : W → ℝ, (∀ w ∈ T ρ, chi R {a} w * chi R {b} w = g w) →
          Φ (chi R {a, b}) ρ = Φ g ρ := fun g hg => by
        funext w
        by_cases hw : w ∈ T ρ
        · simp [Φ, hw, pair, hg w hw]
        · simp [Φ, hw]
      by_cases ha : a ∈ D <;> by_cases hb : b ∈ D
      · refine ⟨0, Submodule.zero_mem _, ext 0 fun w hw => ?_⟩
        have := hDw' w hw
        by_cases h1 : R a w <;> by_cases h2 : R b w <;>
          first
          | (simp [chi_singleton, h1, h2]; done)
          | exact absurd ⟨by simp [h1, ha], by simp [h2, hb]⟩ this
      · refine ⟨chi R {a}, hc a haA, ext _ fun w hw => ?_⟩
        have := hDw' w hw
        by_cases h1 : R a w <;> by_cases h2 : R b w <;>
          first
          | (simp [chi_singleton, h1, h2]; done)
          | exact absurd ⟨by simp [h1, ha], by simp [h2, hb]⟩ this
      · refine ⟨chi R {b}, hc b hbA, ext _ fun w hw => ?_⟩
        have := hDw' w hw
        by_cases h1 : R a w <;> by_cases h2 : R b w <;>
          first
          | (simp [chi_singleton, h1, h2]; done)
          | exact absurd ⟨by simp [h1, ha], by simp [h2, hb]⟩ this
      · refine ⟨chi R {a} + chi R {b} - 1, Submodule.sub_mem _
          (Submodule.add_mem _ (hc a haA) (hc b hbA)) h1, ext _ fun w hw => ?_⟩
        have := hDw' w hw
        by_cases h1 : R a w <;> by_cases h2 : R b w <;>
          first
          | (simp [chi_singleton, h1, h2]; done)
          | exact absurd ⟨by simp [h1, ha], by simp [h2, hb]⟩ this
    obtain ⟨g, hg, hgeq⟩ := key
    rw [hgeq]
    exact hG ρ g hg
  -- the functions of the bad pairs are linearly independent, also after `Φ`
  have hsub : ∀ B : bad, B.1 ∈ basic R S := fun B => (hbad B.1 B.2).1
  have hli : LinearIndependent ℝ fun B : bad => Φ (chi R B.1) := by
    have h0 : LinearIndependent ℝ fun B : bad => chi R B.1 :=
      (linearIndependent_chi R S).comp
        (fun B : bad => (⟨B.1, hsub B⟩ : (basic R S : Set (Finset V))))
        (fun B B' h => Subtype.ext (congrArg (fun x => x.1) h))
    exact h0.map' Φ hΦ
  let v : bad → P := fun B => ⟨Φ (chi R B.1), hmem B.1 B.2⟩
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp P.subtype hli
  have h1 := hv.fintype_card_le_finrank
  have h2 := finrank_range_le_card (R := ℝ) G
  rw [Fintype.card_coe] at h1
  calc bad.card ≤ Module.finrank ℝ P := h1
    _ ≤ Fintype.card (Fin n × Option A) := h2
    _ = n * (A.card + 1) := by simp

end P0158
