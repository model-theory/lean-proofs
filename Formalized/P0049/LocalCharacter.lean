module

public import Formalized.Common.Simple.Basic
import Formalized.Common.DividesWith
import Formalized.Common.OmegaStable.Supersimple
import Formalized.Common.Simple.LocalRank
import Mathlib.ModelTheory.Skolem

/-!
# Countable bases and countable models in simple theories

Let `𝕄` be a monster model of a simple theory in a countable language.

* `FirstOrder.Language.mk_formula_le`: the number of formulas.
* `FirstOrder.Language.exists_isModelSet_mk_le`: the downward Löwenheim–Skolem theorem inside a
  model.
* `FirstOrder.Language.exists_countable_forkIndep`: a finite tuple is independent from every small
  set `B` over a countable subset of `B` (*local character* of nonforking).
* `FirstOrder.Language.exists_mk_le_forkIndep`: the same for infinite tuples.
-/

public section

universe u v w u₁

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- In a countable language the number of formulas with variables in an infinite set is at most the
size of this set. -/
theorem mk_formula_le (hL : L.card ≤ ℵ₀) (α : Type (max u v)) :
    #(L.Formula α) ≤ max ℵ₀ #α := by
  refine (mk_le_of_injective (f := fun φ : L.Formula α =>
    (⟨0, φ⟩ : Σ l, L.BoundedFormula α l)) fun φ ψ h => eq_of_heq (Sigma.mk.inj h).2).trans
      (BoundedFormula.card_le.trans (max_le (le_max_left _ _) ?_))
  rw [lift_id'.{max u v, max u v}, lift_id'.{max u v, max u v}]
  exact add_le_of_le (le_max_left _ _) (le_max_right _ _) (hL.trans (le_max_left _ _))

section ModelSets

variable {𝕄 : Type w} [L.Structure 𝕄]

/-- The **downward Löwenheim–Skolem theorem** inside a model `M`: each subset `E` of `M` with at
most `c` elements is contained in a model with at most `c` elements that is contained in `M`. Here
`c` is infinite, and the language is countable. -/
theorem exists_isModelSet_mk_le (hL : L.card ≤ ℵ₀) {E M : Set 𝕄} [hM : IsModelSet L M]
    (hEM : E ⊆ M) {c : Cardinal.{w}} (hc : ℵ₀ ≤ c) (hE : #E ≤ c) :
    ∃ N : Set 𝕄, IsModelSet L N ∧ #N ≤ c ∧ E ⊆ N ∧ N ⊆ M := by
  obtain ⟨S, rfl⟩ := hM.exists_eq
  rcases le_total #S c with hS | hS
  · exact ⟨S, ⟨S, rfl⟩, hS, hEM, Subset.rfl⟩
  have : Nonempty S := mk_ne_zero_iff.1 ((aleph0_pos.trans_le (hc.trans hS)).ne')
  let E' : Set S := Subtype.val ⁻¹' E
  have hE' : #E' ≤ c := (mk_le_of_injective (f := fun x : E' => (⟨x.1.1, x.2⟩ : E))
    fun x y hxy => Subtype.ext (Subtype.ext (congrArg (fun z : E => (z : 𝕄)) hxy))).trans hE
  obtain ⟨N, hEN, hN⟩ := exists_elementarySubstructure_card_eq L E' c hc (lift_le.2 hE')
    ((lift_le_aleph0.2 hL).trans (aleph0_le_lift.2 hc)) (lift_le.2 hS)
  refine ⟨range (S.subtype.comp N.subtype), isModelSet_range_elementaryEmbedding _,
    mk_range_le.trans (lift_injective hN).le, fun x hx => ⟨⟨⟨x, hEM hx⟩, hEN hx⟩, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact x.1.2

end ModelSets

section LocalCharacter

variable {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} [BigMonster L κ 𝕄]
  [RegularUncountable κ] [IsSimpleIn L 𝕄]

include κ

/-- **Local character.** In a monster model of a simple theory in a countable language every finite
tuple is independent from every set `B` over some countable subset of `B`. -/
theorem exists_countable_forkIndep (hL : L.card ≤ ℵ₀) {n : ℕ} (a : Fin n → 𝕄) (B : Set 𝕄) :
    ∃ C ⊆ B, C.Countable ∧ L.ForkIndep C (range a) B := by
  have hT : (L.completeTheory 𝕄).IsSimple := IsSimpleIn.isSimple
  rcases isEmpty_or_nonempty 𝕄 with h𝕄 | h𝕄
  · exact ⟨∅, empty_subset _, countable_empty, by
      rw [B.eq_empty_of_isEmpty, (range a).eq_empty_of_isEmpty]
      exact forkIndep_of_subset (empty_subset _) _⟩
  -- a set of minimal rank in the type of `a` over `B`, for every formula `φ` and every `k`
  have key (q : (Σ m : ℕ, L.Formula (Fin n ⊕ Fin m)) × ℕ) :
      ∃ (r m' : ℕ) (ψ : L.Formula (Fin n ⊕ Fin m')) (b : Fin m' → 𝕄), (∀ i, b i ∈ B) ∧
        ψ.Realize (Sum.elim a b) ∧
        ¬ LocalRankGE (fun _ : Unit => q.1.2) q.2 (r + 1) {x | ψ.Realize (Sum.elim x b)} ∧
        ∀ (m'' : ℕ) (χ : L.Formula (Fin n ⊕ Fin m'')) (c : Fin m'' → 𝕄), (∀ i, c i ∈ B) →
          χ.Realize (Sum.elim a c) →
            LocalRankGE (fun _ : Unit => q.1.2) q.2 r {x | χ.Realize (Sum.elim x c)} := by
    let P (r : ℕ) : Prop := ∃ (m' : ℕ) (ψ : L.Formula (Fin n ⊕ Fin m')) (b : Fin m' → 𝕄),
      (∀ i, b i ∈ B) ∧ ψ.Realize (Sum.elim a b) ∧
        ¬ LocalRankGE (fun _ : Unit => q.1.2) q.2 r {x | ψ.Realize (Sum.elim x b)}
    have hP : ∃ r, P r := by
      obtain ⟨r, hr⟩ := hT.exists_not_localRankGE_single (M := 𝕄) q.1.2 q.2
      exact ⟨r, 0, ⊤, Fin.elim0, fun i => i.elim0, by simp, fun h => hr (h.mono (subset_univ _))⟩
    classical
    obtain ⟨m', ψ, b, hb, hψ, hr⟩ := Nat.find_spec hP
    rcases hr₀ : Nat.find hP with _ | r
    · rw [hr₀] at hr
      exact (hr ⟨a, hψ⟩).elim
    · rw [hr₀] at hr
      refine ⟨r, m', ψ, b, hb, hψ, hr, fun m'' χ c hc hχ => ?_⟩
      by_contra h
      exact Nat.find_min hP (hr₀ ▸ Nat.lt_succ_self r) ⟨m'', χ, c, hc, hχ, h⟩
  choose r m' ψ b hb hψ hr hmin using key
  have hQ : Countable ((Σ m : ℕ, L.Formula (Fin n ⊕ Fin m)) × ℕ) :=
    mk_le_aleph0_iff.1 ((mk_formula_prod_nat_le L n).trans (max_le le_rfl hL))
  let C : Set 𝕄 := ⋃ q, range (b q)
  have hC : C.Countable := countable_iUnion fun q => countable_range _
  have hCB : C ⊆ B := iUnion_subset fun q => range_subset_iff.2 (hb q)
  have := hC.to_subtype
  refine ⟨C, hCB, hC, ?_⟩
  rw [forkIndep_range_iff, union_eq_self_of_subset_left hCB]
  rintro ⟨m, φ, d, hd, hφ, hf⟩
  obtain ⟨k, c, hc, hk⟩ := Formula.divides_iff_exists_conjOver.1 (hf.divides_of_isSimpleIn (κ := κ))
  let q : (Σ m : ℕ, L.Formula (Fin n ⊕ Fin m)) × ℕ := (⟨m, φ⟩, k)
  refine hr q (LocalRankGE.succ_of_conjOver (C := C) (i := ()) (d := d) (c := c)
    (fun σ hσ x hx => ?_) hc hk ?_)
  · rw [mem_ofPred_eq, ← (hσ.mono (subset_iUnion (fun q => range (b q)) q)).comp_eq
      fun i => mem_range_self i, ← Sum.comp_elim, StrongHomClass.realize_formula]
    exact hx
  · -- the intersection of the set of minimal rank with `φ(𝕄; d)` has the same rank
    let χ : L.Formula (Fin n ⊕ Fin (m' q + m)) :=
      (ψ q).relabel (Sum.map id (Fin.castAdd m)) ⊓ φ.relabel (Sum.map id (Fin.natAdd (m' q)))
    have hχ (x : Fin n → 𝕄) : χ.Realize (Sum.elim x (Fin.append (b q) d)) ↔
        (ψ q).Realize (Sum.elim x (b q)) ∧ φ.Realize (Sum.elim x d) := by
      rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel, Sum.elim_comp_map,
        Sum.elim_comp_map]
      simp [Function.comp_def]
    refine (hmin q _ χ (Fin.append (b q) d) (fun i => ?_) ((hχ a).2 ⟨hψ q, hφ⟩)).mono
      fun x hx => (hχ x).1 hx
    induction i using Fin.addCases with
    | left i => simpa using hb q i
    | right i => simpa using hd i

/-- Local character for infinite tuples: a family of elements that is indexed by an infinite set `K`
is independent from every set `B` over a subset of `B` with at most `|K|` elements. -/
theorem exists_mk_le_forkIndep (hL : L.card ≤ ℵ₀) {K : Type w} [Infinite K] (a : K → 𝕄)
    (B : Set 𝕄) : ∃ C ⊆ B, #C ≤ #K ∧ L.ForkIndep C (range a) B := by
  choose C hCB hC h using fun s : Finset K =>
    exists_countable_forkIndep (κ := κ) hL (fun i => a (s.equivFin.symm i)) B
  refine ⟨⋃ s, C s, iUnion_subset hCB, ?_, ?_⟩
  · refine (mk_iUnion_le_sum_mk).trans ((sum_le_mk_mul_iSup _).trans ?_)
    rw [mk_finset_of_infinite]
    exact mul_le_of_le (aleph0_le_mk K) le_rfl
      (ciSup_le' fun s => (hC s).le_aleph0.trans (aleph0_le_mk K))
  · refine IndepOf.of_forall_finite_left fun A₀ hA₀ hfin => ?_
    classical
    lift A₀ to Finset 𝕄 using hfin
    obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 (image_univ ▸ hA₀)
    have h' := h s
    rw [show range (fun i => a (s.equivFin.symm i)) = ↑(s.image a) from ?_] at h'
    · exact h'.mono_base (subset_iUnion C s) ((iUnion_subset hCB).trans subset_union_right)
    · rw [Finset.coe_image]
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, (s.equivFin.symm i).2, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨s.equivFin ⟨k, hk⟩, by simp⟩

end LocalCharacter

end FirstOrder.Language
