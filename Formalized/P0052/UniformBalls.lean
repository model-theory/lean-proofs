module

public import Formalized.Common.VCMinimalMonster
public import Formalized.P0052.Definable
import Formalized.P0052.Balls
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Fintype.Order

/-!
# P0052: uniform representations by balls

Let `𝕄` be a saturated model of a complete VC-minimal theory. This file proves that `𝕄` has uniform
representations by balls (`P0052.hasUniformBalls`): if the sets `Y v` form a definable family of
subsets of `𝕄`, then there are a definable family of balls and a number `n` such that every set
`Y v` is the sum modulo two of at most `n` balls.

By assumption there is a set `Φ` of formulas `φ(x; y)`, where `x` is a single variable, such that no
two instances of formulas of `Φ` are independent, and every definable subset of `𝕄` is a Boolean
combination of such instances. We fix an element `e` of `𝕄` and replace each instance that contains
`e` by its complement. The nonempty ones among the resulting sets, together with the whole set `𝕄`,
form a family of balls (`P0052.formulaBalls`, `P0052.isBallFamily_formulaBalls`). So every definable
set is the sum modulo two of finitely many balls.

It remains to show that finitely many formulas and a bounded number of balls are enough for all sets
`Y v`. This follows from the compactness theorem and two facts.

* For finitely many formulas, the balls form a definable family
  (`P0052.exists_balls_eq_formulaBalls`). Here we use that a union of finitely many definable
  families is a definable family (`P0052.IsDefinableFamily.biUnion`).
* Let a definable family of balls and a number `n` be given. The condition on `v` that `Y v` is the
  sum modulo two of at most `n` of these balls is definable (`P0052.definableMap_exists_oddSet`).
-/

@[expose] public section

open Set FirstOrder
open scoped Cardinal

namespace P0052

universe u v w

/-! ### Sums of lists of sets -/

/-- For every finite list of sets there is a finite set of nonempty sets with the same sum modulo
two. It consists of the nonempty sets that occur an odd number of times in the list. -/
theorem exists_oddSet_eq_of_list {X J : Type*} [Finite J] (B : J → Set X) :
    ∃ R : Finset (Set X), (∀ A ∈ R, A.Nonempty ∧ ∃ j, B j = A) ∧ R.card ≤ Nat.card J ∧
      ∀ x, x ∈ oddSet R ↔ Odd (Nat.card {j // x ∈ B j}) := by
  classical
  have := Fintype.ofFinite J
  let N (A : Set X) : ℕ := (Finset.univ.filter fun j => B j = A).card
  refine ⟨(Finset.univ.image B).filter fun A => A.Nonempty ∧ Odd (N A), fun A hA => ?_, ?_,
    fun x => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hA
    exact ⟨hA.2.1, hA.1⟩
  · refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  · have h : Nat.card {j // x ∈ B j} = ∑ A ∈ (Finset.univ.image B).filter (x ∈ ·), N A := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_card_fiberwise
        (f := B) (t := (Finset.univ.image B).filter (x ∈ ·)) fun j hj => by simpa using hj]
      refine Finset.sum_congr rfl fun A hA => congrArg Finset.card ?_
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      exact (Finset.mem_filter.1 hA).2
    rw [h, Finset.odd_sum_iff_odd_card_odd, oddSet, mem_ofPred_eq, Finset.filter_filter,
      Finset.filter_filter]
    exact iff_of_eq (congrArg (fun t : Finset (Set X) => Odd t.card) (Finset.filter_congr
      fun A _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨x, h.1⟩, h.2⟩, h.1⟩⟩))

/-! ### Definable families of sets -/

section DefinableFamily

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- The set `𝓐` of subsets of the structure `M` is a *definable family*: its members are the sets
`δ c`, where `δ` is a definable map and `c` ranges over all tuples from `M` of a certain finite
length. -/
def IsDefinableFamily (𝓐 : Set (Set M)) : Prop :=
  ∃ (K : Type) (_ : Finite K) (δ : (K → M) → Set M), L.DefinableMap M δ ∧ range δ = 𝓐

variable {L M} {𝓐 𝓐' : Set (Set M)}

theorem IsDefinableFamily.singleton {S : Set M} (hS : L.IsDefinableSet M S) :
    IsDefinableFamily L M {S} :=
  ⟨Empty, inferInstance, fun _ => S, by fun_prop (disch := assumption), range_const⟩

/-- The union of two definable families is a definable family. One more coordinate of the tuple `c`
says which one of the two families is meant. -/
theorem IsDefinableFamily.union [Nontrivial M] (h : IsDefinableFamily L M 𝓐)
    (h' : IsDefinableFamily L M 𝓐') : IsDefinableFamily L M (𝓐 ∪ 𝓐') := by
  obtain ⟨K, _, δ, hδ, rfl⟩ := h
  obtain ⟨K', _, δ', hδ', rfl⟩ := h'
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  refine ⟨Option (K ⊕ K'), inferInstance, fun c =>
    {x | (c none = a ∧ x ∈ δ fun k => c (some (.inl k))) ∨
      (¬ c none = a ∧ x ∈ δ' fun k => c (some (.inr k)))}, by fun_prop, ?_⟩
  ext A
  constructor
  · rintro ⟨c, rfl⟩
    by_cases hc : c none = a
    · exact .inl ⟨fun k => c (some (.inl k)), by simp [hc]⟩
    · exact .inr ⟨fun k => c (some (.inr k)), by simp [hc]⟩
  · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨fun o => o.elim a (Sum.elim c fun _ => a), by simp⟩
    · exact ⟨fun o => o.elim b (Sum.elim (fun _ => a) c), by simp [hab.symm]⟩

theorem IsDefinableFamily.biUnion [Nontrivial M] {J : Type*} (s : Finset J)
    {𝓒 : J → Set (Set M)} (h : IsDefinableFamily L M 𝓐)
    (h𝓒 : ∀ j ∈ s, IsDefinableFamily L M (𝓒 j)) :
    IsDefinableFamily L M (𝓐 ∪ ⋃ j ∈ s, 𝓒 j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert j s hj ih =>
    rw [Finset.set_biUnion_insert, union_left_comm]
    exact (h𝓒 j (Finset.mem_insert_self _ _)).union
      (ih fun k hk => h𝓒 k (Finset.mem_insert_of_mem hk))

/-- Let `δ` and `Y` be definable families of sets. The condition on `v` that `Y v` is the sum modulo
two of at most `n` nonempty members of `δ` is definable. -/
theorem definableMap_exists_oddSet {X : Type*} [L.DefinableSpace M X] {K : Type} [Finite K]
    {δ : (K → M) → Set M} (hδ : L.DefinableMap M δ) {Y : X → Set M} (hY : L.DefinableMap M Y)
    (n : ℕ) : L.DefinableMap M fun v => ∃ R : Finset (Set M), (R : Set (Set M)) ⊆ balls δ ∧
      oddSet R = Y v ∧ R.card ≤ n := by
  classical
  -- we replace the set `R` by a list of at most `n` members of the family
  have h (v : X) : (∃ R : Finset (Set M), (R : Set (Set M)) ⊆ balls δ ∧ oddSet R = Y v ∧
      R.card ≤ n) ↔ ∃ r : Fin (n + 1), ∃ c : Fin r × K → M,
        ∀ x, x ∈ Y v ↔ Odd (Nat.card {j : Fin r // x ∈ δ fun k => c (j, k)}) := by
    constructor
    · rintro ⟨R, hR, hRY, hn⟩
      choose c hc using fun A : R => (hR A.2).2
      refine ⟨⟨R.card, Nat.lt_succ_of_le hn⟩, fun p => c (R.equivFin.symm p.1) p.2, fun x => ?_⟩
      rw [← hRY, oddSet, mem_ofPred_eq, ← Nat.subtype_card _ fun A => Finset.mem_filter]
      refine iff_of_eq (congrArg Odd (Nat.card_congr ?_))
      exact (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ R) (x ∈ ·)).symm.trans
        (R.equivFin.subtypeEquiv fun A => by simp [hc])
    · rintro ⟨r, c, hc⟩
      obtain ⟨R, hR, hcard, hodd⟩ := exists_oddSet_eq_of_list fun j : Fin r =>
        δ fun k => c (j, k)
      refine ⟨R, fun A hA => ⟨(hR A hA).1, ?_⟩, Set.ext fun x => (hodd x).trans (hc x).symm,
        hcard.trans ?_⟩
      · obtain ⟨j, hj⟩ := (hR A hA).2
        exact ⟨_, hj⟩
      · rw [Nat.card_eq_fintype_card, Fintype.card_fin]
        exact Nat.le_of_lt_succ r.2
  simp only [h]
  refine .exists_finite fun r => .exists_tuple (.forall_elem (.iff (by fun_prop) ?_))
  exact .truthFunction (P := fun (j : Fin r) (p : (X × (Fin r × K → M)) × M) =>
    p.2 ∈ δ fun k => p.1.2 (j, k)) (fun j => by fun_prop) fun s => Odd (Nat.card {j // s j})

end DefinableFamily

/-! ### The balls that are given by a set of formulas -/

/-- The type of all formulas `φ(x; y)` without parameters, where `x` is a single variable and `y` is
a finite tuple of variables. -/
abbrev UnaryFormula (L : Language.{u, v}) : Type (max u v) := Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n)

section FormulaBalls

open P0077 (separatedFrom)

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- The balls that are given by a set `Ψ` of formulas `ψ(x; y)` and an element `e` of the structure
`M`: the whole set `M`, and the nonempty ones among the sets that we obtain from the instances
`ψ(M; b)` if we replace each instance that contains `e` by its complement. -/
def formulaBalls (e : M) (Ψ : Set (UnaryFormula L)) : Set (Set M) :=
  {B | B.Nonempty ∧ (B = univ ∨ ∃ ψ ∈ Ψ, ∃ b : Fin ψ.1 → M, separatedFrom e (ψ.2.unarySet b) = B)}

variable {e : M} {Ψ Ψ' : Set (UnaryFormula L)}

theorem formulaBalls_mono (h : Ψ ⊆ Ψ') : formulaBalls e Ψ ⊆ formulaBalls e Ψ' :=
  fun _ hB => ⟨hB.1, hB.2.imp_right fun ⟨ψ, hψ, h'⟩ => ⟨ψ, h hψ, h'⟩⟩

/-- For every ball that is given by `Ψ` finitely many formulas of `Ψ` are enough. -/
theorem exists_finset_mem_formulaBalls {B : Set M} (hB : B ∈ formulaBalls e Ψ) :
    ∃ s : Finset (UnaryFormula L), B ∈ formulaBalls e (Ψ ∩ s) := by
  obtain ⟨hB, h | ⟨ψ, hψ, b, h⟩⟩ := hB
  · exact ⟨∅, hB, .inl h⟩
  · exact ⟨{ψ}, hB, .inr ⟨ψ, ⟨hψ, by simp⟩, b, h⟩⟩

/-- If no two instances of formulas of `Ψ` are independent, then the balls that are given by `Ψ`
form a family of balls. -/
theorem isBallFamily_formulaBalls (hΨ : ∀ φ ∈ Ψ, ∀ ψ ∈ Ψ, ∀ (b : Fin φ.1 → M) (c : Fin ψ.1 → M),
    ¬ (φ.2.unarySet b).Crosses (ψ.2.unarySet c)) (e : M) : IsBallFamily (formulaBalls e Ψ) where
  isDirected := by
    have h := P0077.isDirected_image_separatedFrom
      (𝓢 := {A | ∃ φ ∈ Ψ, ∃ b : Fin φ.1 → M, φ.2.unarySet b = A}) (by
        rintro _ ⟨φ, hφ, b, rfl⟩ _ ⟨ψ, hψ, c, rfl⟩
        exact hΨ φ hφ ψ hψ b c) e
    rintro A ⟨-, rfl | ⟨φ, hφ, b, rfl⟩⟩ B ⟨-, rfl | ⟨ψ, hψ, c, rfl⟩⟩
    · exact .inl subset_rfl
    · exact .inr (.inl (subset_univ _))
    · exact .inl (subset_univ _)
    · exact h _ (mem_image_of_mem _ ⟨φ, hφ, b, rfl⟩) _ (mem_image_of_mem _ ⟨ψ, hψ, c, rfl⟩)
  nonempty := fun B hB => hB.1
  univ_mem := ⟨⟨e, mem_univ e⟩, .inl rfl⟩

/-- Every Boolean combination of instances of formulas of `Ψ` is a Boolean combination of balls that
are given by `Ψ`. -/
theorem closure_le_closure_formulaBalls (e : M) (Ψ : Set (UnaryFormula L)) :
    BooleanSubalgebra.closure {A | ∃ φ ∈ Ψ, ∃ b : Fin φ.1 → M, A = φ.2.unarySet b} ≤
      BooleanSubalgebra.closure (formulaBalls e Ψ) := by
  rw [BooleanSubalgebra.closure_le]
  rintro _ ⟨φ, hφ, b, rfl⟩
  have h : separatedFrom e (φ.2.unarySet b) ∈ BooleanSubalgebra.closure (formulaBalls e Ψ) := by
    rcases (separatedFrom e (φ.2.unarySet b)).eq_empty_or_nonempty with h | h
    · rw [h]
      exact BooleanSubalgebra.bot_mem
    · exact BooleanSubalgebra.subset_closure ⟨h, .inr ⟨φ, hφ, b, rfl⟩⟩
  rw [SetLike.mem_coe]
  by_cases he : e ∈ φ.2.unarySet b
  · have h1 : (separatedFrom e (φ.2.unarySet b))ᶜ = φ.2.unarySet b := by
      ext x
      simp [separatedFrom, he]
    have h2 := BooleanSubalgebra.compl_mem h
    rwa [h1] at h2
  · have h1 : separatedFrom e (φ.2.unarySet b) = φ.2.unarySet b := by
      ext x
      simp [separatedFrom, he]
    rwa [h1] at h

/-- The balls that are given by finitely many formulas are the nonempty members of a definable
family. -/
theorem exists_balls_eq_formulaBalls [Nontrivial M] (e : M) (hΨ : Ψ.Finite) :
    ∃ (K : Type) (_ : Finite K) (δ : (K → M) → Set M), L.DefinableMap M δ ∧
      balls δ = formulaBalls e Ψ := by
  lift Ψ to Finset (UnaryFormula L) using hΨ
  have huniv : L.IsDefinableSet M (univ : Set M) := by
    simp only [Language.IsDefinableSet, mem_univ]
    fun_prop
  obtain ⟨K, hK, δ, hδ, h⟩ := (IsDefinableFamily.singleton huniv).biUnion Ψ
    (𝓒 := fun ψ => range fun b : Fin ψ.1 → M => separatedFrom e (ψ.2.unarySet b))
    fun ψ _ => ⟨Fin ψ.1, inferInstance, fun b => separatedFrom e (ψ.2.unarySet b), by
      unfold separatedFrom Language.Formula.unarySet
      fun_prop, rfl⟩
  refine ⟨K, hK, δ, hδ, Set.ext fun B => and_congr_right fun _ => ?_⟩
  simpa using Set.ext_iff.1 h B

end FormulaBalls

/-- The number of formulas `φ(x; y)`, where `x` is a single variable. -/
theorem mk_unaryFormula_le (L : Language.{u, v}) : #(UnaryFormula L) ≤ max ℵ₀ L.card := by
  have hℵ : ℵ₀ ≤ max ℵ₀ L.card := le_max_left _ _
  have h (n : ℕ) : #(L.Formula (Fin 1 ⊕ Fin n)) ≤ max ℵ₀ L.card := by
    refine (Cardinal.mk_le_of_injective (f := fun φ : L.Formula (Fin 1 ⊕ Fin n) =>
      (⟨0, φ⟩ : Σ k, L.BoundedFormula (Fin 1 ⊕ Fin n) k)) fun _ _ h => by simpa using h).trans
      (Language.BoundedFormula.card_le.trans (max_le hℵ (Cardinal.add_le_of_le hℵ ?_ ?_)))
    · exact (Cardinal.lift_lt_aleph0.2 (Cardinal.mk_lt_aleph0 _)).le.trans hℵ
    · rw [Cardinal.lift_uzero]
      exact le_max_right _ _
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_sum _ _ h).trans ?_
  rw [Cardinal.sum_const, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0,
    Cardinal.aleph0_mul_eq hℵ]

/-- **Uniform representations.** A saturated model of a complete VC-minimal theory has uniform
representations by balls. -/
theorem hasUniformBalls {L : Language.{u, v}} {T : L.Theory} (hc : T.IsComplete)
    (hT : T.IsVCMinimal) {κ : Cardinal.{max u v}} {𝕄 : Type (max u v)} [L.Structure 𝕄]
    [Nontrivial 𝕄] [𝕄 ⊨ T] (h𝕄 : L.IsSaturated κ 𝕄) (hκ : ℵ₀ < κ) (hL : L.card < κ) :
    HasUniformBalls L 𝕄 := by
  classical
  intro ι α _ _ Y hY
  obtain ⟨Φ, hΦ, hD⟩ := (hc.isVCMinimal_iff h𝕄 hκ.le).1 hT
  obtain ⟨e⟩ : Nonempty 𝕄 := inferInstance
  -- `P (s, n) v` says that every set `Y i v` is the sum of at most `n` balls that are given by the
  -- finite set `s` of formulas
  let P (k : Finset (UnaryFormula L) × ℕ) (v : α → 𝕄) : Prop :=
    ∀ i, ∃ R : Finset (Set 𝕄), (R : Set (Set 𝕄)) ⊆ formulaBalls e (Φ ∩ k.1) ∧
      oddSet R = Y i v ∧ R.card ≤ k.2
  have hmono {k k' : Finset (UnaryFormula L) × ℕ} (h : k ≤ k') :
      formulaBalls e (Φ ∩ k.1) ⊆ formulaBalls e (Φ ∩ k'.1) :=
    formulaBalls_mono (inter_subset_inter_right _ (Finset.coe_subset.2 h.1))
  have hfin (k : Finset (UnaryFormula L) × ℕ) : (Φ ∩ (k.1 : Set (UnaryFormula L))).Finite :=
    k.1.finite_toSet.subset inter_subset_right
  have hdef (k) : L.DefinableMap 𝕄 (P k) := by
    obtain ⟨K, _, δ, hδ, h⟩ := exists_balls_eq_formulaBalls e (hfin k)
    simp only [P, ← h]
    exact .forall_finite fun i => definableMap_exists_oddSet hδ (hY i) _
  -- every tuple `v` satisfies one of these conditions
  have hex (v : α → 𝕄) : ∃ k, P k v := by
    have h (i : ι) : ∃ k : Finset (UnaryFormula L) × ℕ, ∃ R : Finset (Set 𝕄),
        (R : Set (Set 𝕄)) ⊆ formulaBalls e (Φ ∩ k.1) ∧ oddSet R = Y i v ∧ R.card ≤ k.2 := by
      have hYi : L.IsDefinableSet 𝕄 (Y i v) := by
        have := hY i
        unfold Language.IsDefinableSet
        fun_prop
      obtain ⟨R, hR, hRY⟩ := (isBallFamily_formulaBalls hΦ e).exists_oddSet_eq
        (closure_le_closure_formulaBalls e Φ
          (hD (Y i v) (Language.isDefinableSet_iff_definable₁.1 hYi)))
      choose s hs using fun B : R => exists_finset_mem_formulaBalls (hR B.2)
      obtain ⟨s₀, hs₀⟩ := Finite.exists_le s
      exact ⟨(s₀, R.card), R, fun B hB => formulaBalls_mono
        (inter_subset_inter_right _ (Finset.coe_subset.2 (hs₀ ⟨B, hB⟩))) (hs ⟨B, hB⟩), hRY, le_rfl⟩
    choose k hk using h
    obtain ⟨k₀, hk₀⟩ := Finite.exists_le k
    refine ⟨k₀, fun i => ?_⟩
    obtain ⟨R, hR, hRY, hcard⟩ := hk i
    exact ⟨R, hR.trans (hmono (hk₀ i)), hRY, hcard.trans (hk₀ i).2⟩
  -- by compactness, one of these conditions is satisfied by all tuples
  have hγ : #(Finset (UnaryFormula L) × ℕ) < κ := by
    have h : #(Finset (UnaryFormula L)) < κ :=
      (Cardinal.mk_le_of_surjective List.toFinset_surjective).trans_lt
        ((Cardinal.mk_list_le_max _).trans_lt
          (max_lt hκ ((mk_unaryFormula_le L).trans_lt (max_lt hκ hL))))
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact Cardinal.mul_lt_of_lt hκ.le h hκ
  obtain ⟨S, hS⟩ := h𝕄.exists_finset_forall_exists hκ.le hγ hdef hex
  obtain ⟨k₀, hk₀⟩ := S.exists_le
  obtain ⟨K, hK, δ, hδ, h⟩ := exists_balls_eq_formulaBalls e (hfin k₀)
  refine ⟨K, hK, δ, k₀.2, hδ, ?_, fun i v => ?_⟩
  · rw [h]
    exact isBallFamily_formulaBalls (Ψ := Φ ∩ k₀.1) (fun φ hφ ψ hψ => hΦ φ hφ.1 ψ hψ.1) e
  · obtain ⟨k, hk, hv⟩ := hS v
    obtain ⟨R, hR, hRY, hcard⟩ := hv i
    exact ⟨R, h ▸ hR.trans (hmono (hk₀ k hk)), hRY, hcard.trans (hk₀ k hk).2⟩

end P0052
