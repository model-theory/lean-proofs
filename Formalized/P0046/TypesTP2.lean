module

public import Formalized.P0046.FinsetArray
import Formalized.Common.NTP2
import Formalized.P0046.OneVariable
import Mathlib.Data.Finset.Preimage

/-!
# Global types that fork over all small sets

Let `T` be a complete theory, and let `φ(x; y)` be a formula with the tree property of the second
kind in `T`. We show that in a monster model of `T` there are a model `M` of size `μ` and a global
type `p` that is finitely satisfiable in `M`, such that for every set `B` of size less than `μ` some
formula `φ(x; b)` in `p` divides over `B`. If `B` is a subset of `M`, then `b` can be chosen in `M`.

The type `p` is a limit of the types of the tuples `c_s` of `Formalized.P0046.FinsetArray` with
respect to an ultrafilter on the finite subsets `s` of the set `I`.

Let `B` be a set of size less than `μ`. We show that for some `i ∈ I` there is a tuple `d` such that
`φ(x; d)` divides over `B` and `φ(c_s; d)` is true for all sets `s` that contain `i`. Otherwise, by
compactness, there are for every `i` a finite set `Δᵢ` of formulas over `B` and a finite set `Xᵢ` of
sets `s ∋ i` such that no sequence `d₀, d₁, …` has these three properties: `φ(c_s; d₀)` is true for
all `s ∈ Xᵢ`, all `dⱼ` satisfy the same formulas in `Δᵢ`, and no `k` of the formulas `φ(x; dⱼ)` have
a common solution. Since there are fewer than `μ` formulas over `B`, `Δᵢ` is the same set `Δ` for
infinitely many `i`, and among these `i` there are `i₀, i₁, …` such
that the finite sets that belong to `i₀, i₁, …` are pairwise disjoint. So there are tuples
`d₀, d₁, …` such that `φ(c_s; dₗ)` is true for all `l` and all `s` in the finite set that belongs to
`iₗ`, and such that no `k` of the formulas `φ(x; dₗ)` have a common solution. Infinitely many of the
tuples `dₗ` satisfy the same formulas in `Δ`. Let `dₗ` be the first of them. These tuples form a
sequence that was excluded by the choice of `Δᵢ` and `Xᵢ` for `i = iₗ`.

* `FirstOrder.Language.Formula.exists_dividesWith_of_forall_finset`: the compactness argument.
* `FirstOrder.Language.IsFinsetArray.exists_contains_divides`: such a limit contains, for every set
  `B` of size less than `μ`, a formula `φ(x; b)` that divides over `B`.
* `FirstOrder.Language.Theory.HasTreePropertyTwo.exists_globalType`: **the result**.
-/

@[expose] public section

universe u v w

open Cardinal Set Filter

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {n m : ℕ}

/-- **Compactness for dividing.** Let `a s`, for `s` in a small set `S`, be tuples, and let `B` be a
small set. Suppose that for every finite set `Δ` of formulas `χ(y)` over `B` and every finite subset
`X` of `S` there is a sequence of tuples `d 0, d 1, …` with the following properties:
* `φ(a s; d 0)` is true for all `s ∈ X`;
* every formula in `Δ` has the same truth value at all tuples `d j`;
* no `k` of the formulas `φ(x; d j)` have a common solution.

Then there is a tuple `d` such that `φ(a s; d)` is true for all `s ∈ S` and `φ(x; d)` `k`-divides
over `B`. -/
theorem Formula.exists_dividesWith_of_forall_finset {𝕄 : Type w} [L.Structure 𝕄]
    {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] {φ : L.Formula (Fin n ⊕ Fin m)}
    {k : ℕ} {B : Set 𝕄} [SmallerThan κ B] {S : Type*} [SmallerThan κ S] {a : S → Fin n → 𝕄}
    (h : ∀ (Δ : Finset (L.Formula (Fin m ⊕ B))) (X : Finset S), ∃ d : ℕ → Fin m → 𝕄,
      (∀ s ∈ X, φ.Realize (Sum.elim (a s) (d 0))) ∧
      (∀ χ ∈ Δ, ∀ j, χ.Realize (Sum.elim (d j) ((↑) : B → 𝕄)) ↔
        χ.Realize (Sum.elim (d 0) ((↑) : B → 𝕄))) ∧
      ∀ t : Finset ℕ, t.card = k → ¬ ∃ x : Fin n → 𝕄, ∀ j ∈ t, φ.Realize (Sum.elim x (d j))) :
    ∃ d : Fin m → 𝕄, (∀ s, φ.Realize (Sum.elim (a s) d)) ∧ φ.DividesWith k d B := by
  classical
  let v : B ⊕ S × Fin n → 𝕄 := Sum.elim (↑) fun p => a p.1 p.2
  let ψ : S ⊕ (ℕ × L.Formula (Fin m ⊕ B)) ⊕ {t : Finset ℕ // t.card = k} →
      L.Formula ((ℕ × Fin m) ⊕ (B ⊕ S × Fin n)) :=
    Sum.elim (fun s => φ.relabel (Sum.elim (fun l => .inr (.inr (s, l))) fun l => .inl (0, l)))
      (Sum.elim (fun p => (p.2.relabel (Sum.map (Prod.mk p.1) .inl)).iff
          (p.2.relabel (Sum.map (Prod.mk 0) .inl)))
        fun t => ((φ.commonSolution t.1).relabel fun p => .inl ((p.1 : ℕ), p.2)).not)
  have hψ₁ (d : ℕ × Fin m → 𝕄) (s : S) : (ψ (.inl s)).Realize (Sum.elim d v) ↔
      φ.Realize (Sum.elim (a s) fun l => d (0, l)) := by
    simp only [ψ, Sum.elim_inl, Formula.realize_relabel, Sum.comp_elim]
    rfl
  have hψ₂ (d : ℕ × Fin m → 𝕄) (p : ℕ × L.Formula (Fin m ⊕ B)) :
      (ψ (.inr (.inl p))).Realize (Sum.elim d v) ↔
        (p.2.Realize (Sum.elim (fun l => d (p.1, l)) ((↑) : B → 𝕄)) ↔
          p.2.Realize (Sum.elim (fun l => d (0, l)) ((↑) : B → 𝕄))) := by
    simp only [ψ, Sum.elim_inl, Sum.elim_inr, Formula.realize_iff, Formula.realize_relabel,
      Sum.elim_comp_map]
    rfl
  have hψ₃ (d : ℕ × Fin m → 𝕄) (t : {t : Finset ℕ // t.card = k}) :
      (ψ (.inr (.inr t))).Realize (Sum.elim d v) ↔
        ¬ ∃ x : Fin n → 𝕄, ∀ j ∈ t.1, φ.Realize (Sum.elim x fun l => d (j, l)) := by
    simp only [ψ, Sum.elim_inr, Formula.realize_not, Formula.realize_relabel,
      Formula.realize_commonSolution]
    exact not_congr ⟨fun ⟨x, hx⟩ => ⟨x, fun j hj => hx ⟨j, hj⟩⟩,
      fun ⟨x, hx⟩ => ⟨x, fun j => hx j j.2⟩⟩
  obtain ⟨d, hd⟩ := exists_forall_realize_of_finset (κ := κ) (d := v) (φ := ψ) fun F => by
    obtain ⟨d, hd₁, hd₂, hd₃⟩ := h (F.toRight.toLeft.image Prod.snd) F.toLeft
    refine ⟨fun p => d p.1 p.2, ?_⟩
    rintro (s | p | t) hF
    · exact (hψ₁ _ s).2 (hd₁ s (Finset.mem_toLeft.2 hF))
    · exact (hψ₂ _ p).2 (hd₂ _ (Finset.mem_image_of_mem _
        (Finset.mem_toLeft.2 (Finset.mem_toRight.2 hF))) p.1)
    · exact (hψ₃ _ t).2 (hd₃ t.1 t.2)
  exact ⟨fun l => d (0, l), fun s => (hψ₁ d s).1 (hd _), fun j l => d (j, l),
    fun j => conjOver_iff_sameTypeOver.2 (sameTypeOver_iff_sameType.2 fun χ =>
      ((hψ₂ d (j, χ)).1 (hd _)).symm), fun t ht => (hψ₃ d ⟨t, ht⟩).1 (hd _)⟩

/-- Let the tuples `b i` and `c s` be as in `FirstOrder.Language.IsFinsetArray`, let the size of the
language be less than the uncountable cardinal `μ`, and let `𝒰` be an ultrafilter on the finite
subsets of `I` that contains all sets `{s | i ∈ s}`. Then for every set `B` of size less than `μ`
the limit of the types of the tuples `c s` contains a formula `φ(x; d)` that divides over `B`. -/
theorem IsFinsetArray.exists_contains_divides {𝕄 : Type w} [L.Structure 𝕄] {κ μ : Cardinal.{w}}
    [BigMonster L κ 𝕄] [RegularUncountable κ] {φ : L.Formula (Fin n ⊕ Fin m)} {k : ℕ} {M : Set 𝕄}
    {I : Type w} [SmallerThan κ I] {b : I → Fin m → 𝕄} {c : Finset I → Fin n → 𝕄}
    (h : IsFinsetArray φ k μ M b c) (hμ : ℵ₀ < μ) (hL : lift.{w} L.card < lift.{max u v} μ)
    (hI : #I = μ) {𝒰 : Ultrafilter (Finset I)} (h𝒰 : ∀ i, ∀ᶠ s in (𝒰 : Filter (Finset I)), i ∈ s)
    {B : Set 𝕄} (hB : #B < μ) :
    ∃ d : Fin m → 𝕄, (GlobalType.limit (L := L) 𝒰 c).Contains φ d ∧ φ.Divides d B := by
  classical
  have : Infinite I := infinite_iff.2 (hμ.le.trans_eq hI.symm)
  have : SmallerThan κ B := .of_mk_lt ((hB.trans_eq hI.symm).trans (SmallerThan.mk_lt κ I))
  have : SmallerThan κ (Finset I) := .of_mk_lt
    ((mk_finset_of_infinite I).trans_lt (SmallerThan.mk_lt κ I))
  have (i : I) : SmallerThan κ {s : Finset I // i ∈ s} := .of_injective _ Subtype.val_injective
  -- it suffices to consider the sets `s` that contain one fixed `i`
  suffices ∃ i, ∃ d, (∀ s : {s : Finset I // i ∈ s}, φ.Realize (Sum.elim (c s.1) d)) ∧
      φ.DividesWith k d B by
    obtain ⟨i, d, hd, hdB⟩ := this
    exact ⟨d, GlobalType.contains_limit.2 ((h𝒰 i).mono fun s hs => hd ⟨s, hs⟩), hdB.divides⟩
  by_contra hcon
  -- otherwise finitely many conditions are inconsistent for every `i`
  have h₁ (i : I) := mt (Formula.exists_dividesWith_of_forall_finset (κ := κ) (φ := φ) (k := k)
    (B := B) (a := fun s : {s : Finset I // i ∈ s} => c s.1)) fun h => hcon ⟨i, h⟩
  simp only [not_forall] at h₁
  choose Δ X hX using h₁
  -- the formulas over `B` are the same for infinitely many `i`
  have hΔ : lift.{w} #(Finset (L.Formula (Fin m ⊕ B))) < lift.{max u v w} #I := by
    rw [lift_id'.{w, max u v w}, lift_umax.{w, max u v}, hI]
    refine ((mk_le_of_surjective List.toFinset_surjective).trans (mk_list_le_max _)).trans_lt
      (max_lt (aleph0_lt_lift.2 hμ) ?_)
    refine (mk_le_of_injective (f := fun χ : L.Formula (Fin m ⊕ B) =>
      (⟨0, χ⟩ : Σ l, L.BoundedFormula (Fin m ⊕ B) l)) fun χ χ' h =>
        eq_of_heq (Sigma.mk.inj h).2).trans_lt (BoundedFormula.card_le.trans_lt
          (max_lt (aleph0_lt_lift.2 hμ) (add_lt_of_lt (aleph0_le_lift.2 hμ.le) (lift_lt.2 ?_) hL)))
    rw [mk_sum, lift_uzero]
    exact add_lt_of_lt hμ.le ((lift_lt_aleph0.2 (mk_lt_aleph0 _)).trans hμ) hB
  obtain ⟨Δ₀, g, hg⟩ := exists_embedding_nat_of_mk_lt Δ hΔ
  -- a subsequence such that the finite sets of sets `s` are disjoint
  obtain ⟨e, -, he⟩ := exists_seq_of_forall_finset_exists (fun _ : ℕ => True)
    (fun l l' => ∀ s ∈ X (g l), g l' ∉ s.1) fun F _ => by
      obtain ⟨l', hl'⟩ := Infinite.exists_notMem_finset
        ((F.biUnion fun l => (X (g l)).biUnion fun s => s.1).preimage g g.injective.injOn)
      exact ⟨l', trivial, fun l hl s hs hls => hl' (Finset.mem_preimage.2
        (Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_biUnion.2 ⟨s, hs, hls⟩⟩))⟩
  have hρ (s : Finset I) : ∃ r, ∀ l (hs : g (e l) ∈ s), ⟨s, hs⟩ ∈ X (g (e l)) → r = l := by
    by_cases h : ∃ r, ∃ hs : g (e r) ∈ s, ⟨s, hs⟩ ∈ X (g (e r))
    · obtain ⟨r, hr, hrX⟩ := h
      refine ⟨r, fun l hl hlX => ?_⟩
      rcases lt_trichotomy r l with h | h | h
      · exact absurd hl (he r l h _ hrX)
      · exact h
      · exact absurd hr (he l r h _ hlX)
    · exact ⟨0, fun l hl hlX => absurd ⟨l, hl, hlX⟩ h⟩
  choose ρ hρ using hρ
  obtain ⟨d, hd, hdk⟩ := h.exists_row ρ
  -- infinitely many of the tuples `d l` satisfy the same formulas in `Δ₀`
  obtain ⟨_, j, hj⟩ := exists_embedding_nat_of_mk_lt
    (fun l (χ : Δ₀) => χ.1.Realize (Sum.elim (d l) ((↑) : B → 𝕄))) (by
      rw [mk_nat, lift_aleph0, lift_lt_aleph0]
      exact mk_lt_aleph0 _)
  refine hX (g (e (j 0))) ⟨fun l => d (j l), fun s hs => ?_, fun χ hχ l => ?_, fun t ht ⟨x, hx⟩ =>
    hdk (t.map j) (by rw [Finset.card_map, ht]) ⟨x, fun l hl => ?_⟩⟩
  · have := hd s.1
    rwa [hρ s.1 _ s.2 hs] at this
  · rw [hg] at hχ
    exact iff_of_eq (congrFun ((hj l).trans (hj 0).symm) ⟨χ, hχ⟩)
  · obtain ⟨l', hl', rfl⟩ := Finset.mem_map.1 hl
    exact hx l' hl'

/-- **Global types that fork over all small sets.** Let `T` be a complete theory, and let the
formula `φ(x; y)` have the tree property of the second kind in `T`. Let `𝕄` be a `κ`-monster model
of `T`, and let `μ < κ` be an uncountable cardinal that is larger than the size of the language.
Then there are an elementary substructure `M` of `𝕄` of size `μ` and a global type `p` that is
finitely satisfiable in `M` such that
* for every subset `B` of `M` of size less than `μ` there is a tuple `b` in `M` such that `φ(x; b)`
  belongs to `p` and divides over `B`;
* for every set `B` of size less than `μ` there is a tuple `b` such that `φ(x; b)` belongs to `p`
  and divides over `B`. -/
theorem Theory.HasTreePropertyTwo.exists_globalType (hT : T.IsComplete)
    {φ : L.Formula (Fin n ⊕ Fin m)} (h : T.HasTreePropertyTwo φ) {𝕄 : Type w} [L.Structure 𝕄]
    [Nonempty 𝕄] [𝕄 ⊨ T] {κ μ : Cardinal.{w}} (h𝕄 : L.IsMonster κ 𝕄) (hμ : ℵ₀ < μ)
    (hL : lift.{w} L.card < lift.{max u v} μ) (hμκ : μ < κ) :
    ∃ (M : L.ElementarySubstructure 𝕄) (p : L.GlobalType 𝕄 (Fin n)), #M = μ ∧
      p.IsFinitelySatisfiable M ∧
      (∀ B ⊆ (M : Set 𝕄), #B < μ →
        ∃ b : Fin m → 𝕄, (∀ i, b i ∈ M) ∧ p.Contains φ b ∧ φ.Divides b B) ∧
      ∀ B : Set 𝕄, #B < μ → ∃ b : Fin m → 𝕄, p.Contains φ b ∧ φ.Divides b B := by
  classical
  obtain ⟨k, M, I, b, c, hM, hI, hA⟩ := h.exists_isFinsetArray hT h𝕄 hμ hL.le hμκ
  obtain ⟨κ', -, _, _, _⟩ := h𝕄.exists_bigMonster (hμ.trans hμκ) (hL.trans (lift_lt.2 hμκ))
    (A := (M : Set 𝕄)) (hM.trans_lt hμκ)
  have : SmallerThan κ' I := .of_mk_lt (hI.trans_lt (hM ▸ SmallerThan.mk_lt κ' (M : Set 𝕄)))
  -- the limit of the types of the tuples `c s`, for larger and larger sets `s`
  let 𝒰 : Ultrafilter (Finset I) := .of atTop
  have h𝒰 (i : I) : ∀ᶠ s in (𝒰 : Filter (Finset I)), i ∈ s :=
    Filter.Eventually.filter_mono (Ultrafilter.of_le atTop)
      ((eventually_ge_atTop {i}).mono fun _ hs => Finset.singleton_subset_iff.1 hs)
  refine ⟨M, .limit 𝒰 c, hM, fun l ψ d hψ => ?_, fun B hB hBμ => ?_, fun B hBμ =>
    hA.exists_contains_divides (κ := κ') hμ hL hI h𝒰 hBμ⟩
  · obtain ⟨s, hs⟩ := (GlobalType.contains_limit.1 hψ).exists
    exact ⟨c s, hA.mem_left s, hs⟩
  · obtain ⟨i, hi⟩ := hA.exists_dividesWith hB hBμ
    have : SmallerThan κ' B := .of_subset hB
    exact ⟨b i, hA.mem_right i, GlobalType.contains_limit.2 ((h𝒰 i).mono fun s hs => hA.realize hs),
      hi.divides⟩

end FirstOrder.Language
