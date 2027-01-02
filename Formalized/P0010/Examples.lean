module

public import Formalized.Common.DefinableGroup
public import Formalized.Common.Interpretation
public import Formalized.Common.Trichotomy.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import PaperLib.ModelTheory.Stability.DefinableClosure
import Formalized.Common.Monster
import Formalized.Common.SaturatedDefinable
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import PaperLib.ModelTheory.OMinimality.RealClosedField

/-!
# P0010: tests of the definitions

This file shows that the hypotheses of the main theorems on P0010 can be satisfied, and it tests the
definitions in `Formalized.Common.Trichotomy.Defs` and the definition of an interpretable group
(`FirstOrder.Language.InterpGroup`).

* `P0010.hypotheses_complex`: the field `ℂ`, with the usual identification with `ℝ ^ 2`, satisfies
  all hypotheses of `P0010.exists_stronglyMinimal_interpGroup`, where `R` is the field `ℝ`. So the
  hypotheses of this theorem do not contradict each other.
* `P0010.hasRank_univ`: the rank of `M ^ n` is `n`, for every infinite set `M`.
* `P0010.not_isLocallyModular_field`: an infinite field is not locally modular. The family of curves
  in the proof is the family of the lines `y = m x + c`.
* `P0010.isStronglyMinimal_of_isAlgClosed`: an algebraically closed field is strongly minimal.
* `Trichotomy.InducedReduct.ofInterpretation`: if the structure `M` is interpretable in `R`, then
  `M` is a reduct of the structure that `R` induces on the set `M`, in the sense of
  `Trichotomy.InducedReduct`.
* `P0010.isLocallyModular_empty`: a set without structure is locally modular.
* `P0010.finite_of_interpGroup_empty`: a group that is interpretable in a set without structure is
  finite. An infinite set without structure is strongly minimal
  (`FirstOrder.Language.isStronglyMinimal_empty_of_infinite` in PaperLib). So the conclusion of
  `P0010.exists_stronglyMinimal_interpGroup` is not true for all strongly minimal structures.

A ring has its usual structure for the language of rings (`FirstOrder.Ring.compatibleRingOfRing`).

*Proof of `P0010.isLocallyModular_empty`.* Consider a definable family of curves `C_s` in a set
without structure such that the parameters `s` form a set of rank two. All sets are definable over a
finite set `A`. There is a parameter `s` with two different coordinates outside of `A`. By means of
permutations of the set we see that `C_s` contains almost all points of a line `x = y`, `x = c` or
`y = c`. Moreover, we can replace one of the two coordinates of `s` by any other element, with
finitely many exceptions, such that almost all points of this line remain in the curve. So `C_s` has
an infinite intersection with infinitely many curves of the family.

*Proof of `P0010.finite_of_interpGroup_empty`.* Let `G` be a group that is interpretable over a
finite set `A` in an infinite set `M` without structure. The permutations of `M` that fix the
elements of `A` act on `G` by automorphisms. Let `g ∈ G` and `a ∉ A`. For more elements `b₀`, …,
`bₙ` than a representative of an element of `G` has entries, consider the product of the images of
`g` under the transpositions `(a bᵢ)`. A representative of this product omits one of the `bᵢ`. So
for almost all `c` the transposition `(bᵢ c)` fixes the product and all other factors, and hence it
fixes the `i`-th factor too. It follows that `(a c)` fixes `g`. So `g` is fixed by all
transpositions of elements outside of `A`, and it has a representative with entries in a finite set
that does not depend on `g`.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language FirstOrder.Ring Trichotomy

universe u v u' v' w w'

namespace P0010

/-! ### The rank of a power of the structure

We say that a set `Y` of `m`-tuples has *full rank* if `IteratedInfinite Y` holds. -/

end P0010

namespace Trichotomy

/-- A set of tuples of full rank is not empty. -/
theorem IteratedInfinite.nonempty {M : Type w} :
    ∀ {m : ℕ} {Y : Set (Fin m → M)}, IteratedInfinite Y → Y.Nonempty
  | 0, _, h => h
  | _ + 1, _, h => by
    obtain ⟨a, ha⟩ := Set.Infinite.nonempty h
    obtain ⟨y, hy⟩ := IteratedInfinite.nonempty ha
    exact ⟨_, hy⟩

/-- If a set contains a set of full rank, then it has full rank. -/
theorem IteratedInfinite.mono {M : Type w} :
    ∀ {m : ℕ} {Y Z : Set (Fin m → M)}, IteratedInfinite Y → Y ⊆ Z → IteratedInfinite Z
  | 0, _, _, hY, h => Set.Nonempty.mono h hY
  | _ + 1, _, _, hY, h =>
    Set.Infinite.mono (fun _ ha => IteratedInfinite.mono ha fun _ hy => h hy) hY

end Trichotomy

namespace P0010

/-- The set of all `m`-tuples has full rank. -/
theorem iteratedInfinite_univ (M : Type w) [Infinite M] :
    ∀ m : ℕ, IteratedInfinite (univ : Set (Fin m → M))
  | 0 => univ_nonempty
  | m + 1 => Set.infinite_univ.mono fun _ _ => iteratedInfinite_univ M m

/-- The tuples that have the value `c` at the place `j` do not form a set of full rank. -/
theorem not_iteratedInfinite_apply_eq {M : Type w} (c : M) :
    ∀ {m : ℕ} (j : Fin m), ¬ IteratedInfinite {y : Fin m → M | y j = c}
  | m + 1, j, h => by
    induction j using Fin.cases with
    | zero =>
      refine h ((finite_singleton c).subset fun a ha => ?_)
      obtain ⟨y, hy⟩ := IteratedInfinite.nonempty ha
      exact hy
    | succ j =>
      obtain ⟨a, ha⟩ := Set.Infinite.nonempty h
      exact not_iteratedInfinite_apply_eq c j ha

/-- The tuples with equal values at two places do not form a set of full rank. -/
theorem not_iteratedInfinite_apply_eq_apply {M : Type w} :
    ∀ {m : ℕ} {i j : Fin m}, i ≠ j → ¬ IteratedInfinite {y : Fin m → M | y i = y j}
  | m + 1, i, j, hij, h => by
    obtain ⟨a, ha⟩ := Set.Infinite.nonempty h
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact hij rfl
      | succ j => exact not_iteratedInfinite_apply_eq a j (ha.mono fun y hy => Eq.symm hy)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact not_iteratedInfinite_apply_eq a i ha
      | succ j =>
        exact not_iteratedInfinite_apply_eq_apply (fun h => hij (congrArg Fin.succ h)) ha

/-- The rank of `M ^ n` is `n`. -/
theorem hasRank_univ (M : Type w) [Infinite M] (n : ℕ) :
    HasRank n (univ : Set (Fin n → M)) := by
  refine ⟨⟨id, (iteratedInfinite_univ M n).mono fun y _ => ⟨y, mem_univ _, rfl⟩⟩, ?_⟩
  rintro ⟨σ, hσ⟩
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt σ (by simp)
  refine not_iteratedInfinite_apply_eq_apply hij (hσ.mono ?_)
  rintro _ ⟨x, -, rfl⟩
  exact congrArg x h

/-! ### An infinite field is not locally modular -/

/-- The solutions of an equation between terms form a definable set. -/
theorem definable_realize_eq {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type*}
    (t₁ t₂ : L.Term α) : (univ : Set M).Definable L {v | t₁.realize v = t₂.realize v} :=
  (empty_definable_iff.2 ⟨t₁.equal t₂, Set.ext fun _ => Formula.realize_equal.symm⟩).mono
    (empty_subset _)

section Field

variable (K : Type u) [Field K] [Infinite K]

/-- The rank of a line in the plane over an infinite field is one. -/
theorem hasRank_line (m c : K) : HasRank 1 {P : Fin 2 → K | P 1 = m * P 0 + c} := by
  refine ⟨⟨fun _ => 0, (iteratedInfinite_univ K 1).mono fun y _ => ?_⟩, ?_⟩
  · refine ⟨![y 0, m * y 0 + c], rfl, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    rfl
  rintro ⟨σ, hσ⟩
  -- if the first of the two chosen coordinates has a value `a ≠ c`, then there are at most three
  -- possibilities for the second one
  obtain ⟨a, ha, hac⟩ := Set.Infinite.exists_notMem_finite hσ (finite_singleton c)
  refine ha ((toFinite {a, m * a + c, (a - c) / m}).subset fun b hb => ?_)
  obtain ⟨y, P, hP, hy⟩ := hb
  have h0 : P (σ 0) = a := congrFun hy 0
  have h1 : P (σ 1) = b := congrFun hy 1
  have hP : P 1 = m * P 0 + c := hP
  have hij : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hij (σ 0) with h2 | h2 <;> rcases hij (σ 1) with h3 | h3 <;> rw [h2] at h0 <;>
    rw [h3] at h1
  · exact .inl (h1.symm.trans h0)
  · exact .inr (.inl (by rw [← h1, hP, h0]))
  · refine .inr (.inr ((eq_div_iff fun hm => hac ?_).2 ?_))
    · rw [mem_singleton_iff, ← h0, hP, hm, zero_mul, zero_add]
    · rw [← h0, hP, h1]; ring
  · exact .inl (h1.symm.trans h0)

/-- **An infinite field is not locally modular.** The lines `y = m x + c` form a family of curves
with a set of parameters of rank two, and different lines have at most one common point. -/
theorem not_isLocallyModular_field [CompatibleRing K] : ¬ IsLocallyModular Language.ring K := by
  refine not_not.2 ⟨2, univ, {v | v (.inr 1) = v (.inl 0) * v (.inr 0) + v (.inl 1)},
    definable_univ, ?_, hasRank_univ K 2, fun s _ => hasRank_line K (s 0) (s 1), fun s _ => ?_⟩
  · simpa using definable_realize_eq (M := K) (L := Language.ring) (.var (Sum.inr 1))
      (.var (Sum.inl 0) * .var (Sum.inr 0) + .var (Sum.inl 1))
  · refine (finite_singleton s).subset fun s' hs' => ?_
    obtain ⟨P, ⟨hP, hP'⟩, Q, ⟨hQ, hQ'⟩, hPQ⟩ := Set.Infinite.nontrivial hs'.2
    simp only [mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr] at hP hP' hQ hQ'
    have h0 : P 0 ≠ Q 0 := fun h => hPQ (funext (Fin.forall_fin_two.2 ⟨h, by rw [hP, hQ, h]⟩))
    have h1 : s' 0 = s 0 := by
      refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right (sub_ne_zero.2 h0))
      linear_combination hP - hP' - hQ + hQ'
    refine funext (Fin.forall_fin_two.2 ⟨h1, ?_⟩)
    linear_combination hP - hP' - P 0 * h1

end Field

/-! ### Algebraically closed fields are strongly minimal -/

/-- Let `x` and `y` be elements of an algebraically closed field `K` that are transcendental over a
ring `R` of coefficients. Then there is an automorphism of `K` over `R` that maps `x` to `y`. -/
theorem exists_ringEquiv_apply_eq {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    [IsAlgClosed K] {x y : K} (hx : Transcendental R x) (hy : Transcendental R y) :
    ∃ σ : K ≃+* K, σ x = y ∧ ∀ r : R, σ (algebraMap R K r) = algebraMap R K r := by
  classical
  have := (algebraMap R K).domain_nontrivial
  have key {x : K} (hx : Transcendental R x) :
      ∃ t : Set K, x ∈ t ∧ IsTranscendenceBasis R ((↑) : t → K) := by
    obtain ⟨t, ht, h⟩ := exists_isTranscendenceBasis_superset (R := R) (s := {x})
      ((algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set K))).2 hx)
    exact ⟨t, ht rfl, h⟩
  obtain ⟨s, hxs, hs⟩ := key hx
  obtain ⟨t, hyt, ht⟩ := key hy
  obtain ⟨e⟩ := Cardinal.eq.1 (hs.cardinalMk_eq ht)
  let e' : s ≃ t := e.trans (.swap (e ⟨x, hxs⟩) ⟨y, hyt⟩)
  have he : e' ⟨x, hxs⟩ = ⟨y, hyt⟩ := _root_.Equiv.swap_apply_left _ _
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let f : Algebra.adjoin R (range ((↑) : s → K)) ≃ₐ[R] Algebra.adjoin R (range ((↑) : t → K)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e').trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K K f.toRingEquiv, ?_, fun r => ?_⟩
  · have h := IsAlgClosure.equivOfEquiv_algebraMap K K f.toRingEquiv
      (hs.1.aevalEquiv (.X ⟨x, hxs⟩))
    simpa [f, he] using h
  · have h := IsAlgClosure.equivOfEquiv_algebraMap K K f.toRingEquiv (algebraMap R _ r)
    simpa [f] using h

/-- **An algebraically closed field is strongly minimal.** It suffices to show that a definable set
in a saturated algebraically closed field is finite or has a finite complement. Otherwise the set
and its complement are uncountable, and so both contain an element that is transcendental over the
ring generated by the parameters. This is not possible, since these two elements are conjugate. -/
theorem isStronglyMinimal_of_isAlgClosed (K : Type u) [Field K] [CompatibleRing K]
    [IsAlgClosed K] : Language.ring.IsStronglyMinimal K := by
  refine isStronglyMinimal_iff_forall_elementarilyEquivalent_isMinimal.2 fun N _ hN => ?_
  have : Infinite N := hN.infinite_iff.1 IsAlgClosed.instInfinite
  refine ⟨this, fun D hD => ?_⟩
  obtain ⟨A, -, hD⟩ := Set.definable_iff_finitely_definable.1 hD
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hD
  obtain ⟨U, _, ⟨f⟩, hU⟩ := exists_isMonster.{0, 0, u, 0} (L := Language.ring) N (Cardinal.aleph 1)
  -- the structure `U` is an algebraically closed field
  obtain ⟨p, _⟩ := CharP.exists K
  have : U ⊨ Theory.ACF p := (hN.trans f.elementarilyEquivalent).theory_model_iff.1 inferInstance
  let := Field.fieldOfModelACF p U
  have := Field.modelField_of_modelACF p U
  let := Field.compatibleRingOfModelField U
  have := Field.isAlgClosed_of_model_ACF p U
  -- the ring generated by the parameters is countable
  let c : A → U := fun a => f a
  let R := (MvPolynomial.aeval (R := ℤ) c).range
  have : Countable (MvPolynomial A ℤ) :=
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max_lift.trans (by simp))
  have : Countable R := (MvPolynomial.aeval (R := ℤ) c).rangeRestrict_surjective.countable
  -- if a formula has infinitely many solutions in `N`, then it has a transcendental solution in `U`
  have key (ψ : Language.ring.Formula (A ⊕ Fin 1)) {D : Set N} (hD : D.Infinite)
      (h : ∀ y ∈ D, ψ.Realize (Sum.elim (↑) fun _ => y)) :
      ∃ x : Fin 1 → U, ψ.Realize (Sum.elim c x) ∧ Transcendental R (x 0) := by
    have h₁ : (univ : Set U).Definable Language.ring {x | ψ.Realize (Sum.elim c x)} := by
      refine definable_iff_exists_formula_sum.2
        ⟨ψ.relabel (Sum.map (fun a => ⟨c a, mem_univ _⟩) id), Set.ext fun x => ?_⟩
      rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map]
      rfl
    have h₂ : {x | ψ.Realize (Sum.elim c x)}.Infinite := by
      refine (hD.image (f := fun y _ => f y) fun y _ y' _ e => f.injective (congrFun e 0)).mono ?_
      rintro _ ⟨y, hy, rfl⟩
      have := (f.map_formula ψ _).2 (h y hy)
      rwa [Sum.comp_elim] at this
    by_contra! H
    refine (Cardinal.aleph0_lt_aleph_one.trans_le
      (hU.isSaturated.le_mk_of_definable (Cardinal.aleph0_le_aleph 1) h₁ h₂)).not_ge
      (Cardinal.le_aleph0_iff_set_countable.2 ?_)
    exact ((Algebraic.countable R U).preimage (_root_.Equiv.funUnique (Fin 1) U).injective).mono
      fun x hx => H x hx
  by_contra! h
  have hφ (y : N) : y ∈ D ↔ φ.Realize (Sum.elim (↑) fun _ => y) := Set.ext_iff.1 hφ fun _ => y
  obtain ⟨x, hx, hx'⟩ := key φ h.1 fun y => (hφ y).1
  obtain ⟨y, hy, hy'⟩ := key φ.not h.2 fun y hy => Formula.realize_not.2 (mt (hφ y).2 hy)
  -- these two solutions are conjugate over the parameters
  obtain ⟨σ, hσ, hσ'⟩ := exists_ringEquiv_apply_eq hx' hy'
  refine Formula.realize_not.1 hy ?_
  have := ((languageEquivEquivRingEquiv.symm σ).toElementaryEmbedding.map_formula φ _).2 hx
  convert this using 1
  refine funext (Sum.forall.2 ⟨fun a => ?_, fun i => ?_⟩)
  · exact (hσ' ⟨c a, .X a, by simp⟩).symm
  · rw [Subsingleton.elim i 0]
    exact hσ.symm

/-! ### Interpretations -/

end P0010

namespace Trichotomy

/-- If the `L'`-structure `M` is interpretable in the `L`-structure `R`, with parameters, then `M`
is a reduct of the structure that `R` induces on the set `M`. -/
def InducedReduct.ofInterpretation {L : Language.{u, v}} {R : Type w} [L.Structure R]
    {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M] {π : Type*} {c : π → R} {n : ℕ}
    (D : UniformInterpretation L L' (fun _ : Unit => c) (fun _ => M) (Fin n)) :
    InducedReduct L R L' M where
  n := n
  carrier := D.domain ()
  proj := D.proj ()
  surjOn := D.surjOn ()
  definable k S hS := by
    obtain ⟨φ, hφ⟩ := definable_iff_exists_formula_sum.1 hS
    -- tuples that represent the parameters of `φ`
    choose r hr hr' using fun a : (univ : Set M) => D.exists_proj_eq (i := ()) a.1
    obtain ⟨δ, hδ⟩ := D.definable_domain
    obtain ⟨θ, hθ⟩ := D.exists_formula φ
    -- the formula `δ` for the `i`-th tuple, and the formula `θ` with these parameters
    let δ' (i : Fin k) : L.Formula ((univ : Set R) ⊕ (Fin k × Fin n)) :=
      δ.relabel (Sum.elim (fun j => .inr (i, j)) fun p => .inl ⟨c p, mem_univ _⟩)
    let θ' : L.Formula ((univ : Set R) ⊕ (Fin k × Fin n)) :=
      θ.relabel (Sum.elim (fun p => Sum.elim (fun a => .inl ⟨r a p.2, mem_univ _⟩)
        (fun i => .inr (i, p.2)) p.1) fun p => .inl ⟨c p, mem_univ _⟩)
    refine definable_iff_exists_formula_sum.2 ⟨Formula.iInf δ' ⊓ θ', Set.ext fun z => ?_⟩
    have h₁ (i : Fin k) : (δ' i).Realize (Sum.elim (↑) z) ↔ (fun j => z (i, j)) ∈ D.domain () := by
      rw [Formula.realize_relabel]
      refine Iff.trans (iff_of_eq (congrArg _ (funext ?_))) (hδ () fun j => z (i, j))
      rintro (j | p) <;> rfl
    have h₂ (hz : ∀ i, (fun j => z (i, j)) ∈ D.domain ()) : θ'.Realize (Sum.elim (↑) z) ↔
        (fun i => D.proj () fun j => z (i, j)) ∈ S := by
      rw [Formula.realize_relabel, hφ, mem_ofPred_eq]
      refine Iff.trans (iff_of_eq (congrArg _ (funext ?_)))
        ((hθ () (Sum.elim r fun i j => z (i, j)) (Sum.forall.2 ⟨hr, hz⟩)).trans
          (iff_of_eq (congrArg _ (funext ?_))))
      · rintro (⟨a | i, j⟩ | p) <;> rfl
      · rintro (a | i)
        exacts [hr' a, rfl]
    refine (and_congr_right fun hz => (h₂ hz).symm).trans (.trans (and_congr_left' ?_)
      Formula.realize_inf.symm)
    exact (forall_congr' fun i => (h₁ i).symm).trans Formula.realize_iInf.symm

end Trichotomy

namespace P0010

/-! ### The complex numbers -/

section Complex

attribute [local instance] compatibleRingOfRing

/-- The field `ℂ` is interpretable in the field `ℝ`: the pair `(a, b)` represents `a + b i`. -/
def complexInterpretation : UniformInterpretation Language.ring Language.ring
    (fun _ : Unit => (Empty.elim : Empty → ℝ)) (fun _ => ℂ) (Fin 2) where
  domain _ := univ
  proj _ z := ⟨z 0, z 1⟩
  surjOn _ x _ := ⟨![x.re, x.im], mem_univ _, rfl⟩
  definable_domain := (UniformlyDefinableOver.const True).congr fun _ _ => by simp
  definable_eq := by
    refine (UniformlyDefinableOver.of_formula'
      ((Term.var (Sum.inl 0)).equal (Term.var (Sum.inr 0)) ⊓
        (Term.var (Sum.inl 1)).equal (Term.var (Sum.inr 1)))).congr fun _ v => ?_
    simp [Formula.realize_equal, Complex.ext_iff]
  definable_fun {n} f := by
    -- the real part and the imaginary part of the value are given by terms
    suffices H : ∃ t₀ t₁ : Language.ring.Term ((Fin n × Fin 2) ⊕ Fin 2),
        ∀ v : (Fin n × Fin 2) ⊕ Fin 2 → ℝ, (Structure.funMap f fun j : Fin n =>
          (⟨v (.inl (j, 0)), v (.inl (j, 1))⟩ : ℂ)) = ⟨t₀.realize v, t₁.realize v⟩ by
      obtain ⟨t₀, t₁, H⟩ := H
      refine (UniformlyDefinableOver.of_formula' (t₀.equal (Term.var (Sum.inr 0)) ⊓
        t₁.equal (Term.var (Sum.inr 1)))).congr fun _ v => ?_
      simp [Formula.realize_equal, H, Complex.ext_iff]
    cases f with
    | add =>
      refine ⟨.var (.inl (0, 0)) + .var (.inl (1, 0)), .var (.inl (0, 1)) + .var (.inl (1, 1)),
        fun v => ?_⟩
      simp [Complex.ext_iff]
    | mul =>
      refine ⟨.var (.inl (0, 0)) * .var (.inl (1, 0)) + -(.var (.inl (0, 1)) * .var (.inl (1, 1))),
        .var (.inl (0, 0)) * .var (.inl (1, 1)) + .var (.inl (0, 1)) * .var (.inl (1, 0)),
        fun v => ?_⟩
      simp [Complex.ext_iff, sub_eq_add_neg]
    | neg => exact ⟨-.var (.inl (0, 0)), -.var (.inl (0, 1)), fun v => by simp [Complex.ext_iff]⟩
    | zero => exact ⟨0, 0, fun v => by simp [Complex.ext_iff]⟩
    | one => exact ⟨1, 0, fun v => by simp [Complex.ext_iff]⟩
  definable_rel R := isEmptyElim R

/-- **The hypotheses of the main theorems can be satisfied.** The field `ℝ` is o-minimal, and its
order, addition and multiplication are definable. The field `ℂ` is strongly minimal and not locally
modular, and it is a reduct of the structure that `ℝ` induces on the set `ℂ`. -/
theorem hypotheses_complex :
    Language.ring.IsOMinimal ℝ ∧
    (univ : Set ℝ).Definable Language.ring {z : Fin 2 → ℝ | z 0 < z 1} ∧
    (univ : Set ℝ).Definable Language.ring {z : Fin 3 → ℝ | z 0 + z 1 = z 2} ∧
    (univ : Set ℝ).Definable Language.ring {z : Fin 3 → ℝ | z 0 * z 1 = z 2} ∧
    Language.ring.IsStronglyMinimal ℂ ∧
    Nonempty (InducedReduct Language.ring ℝ Language.ring ℂ) ∧
    ¬ IsLocallyModular Language.ring ℂ := by
  refine ⟨isOMinimal_real_ring, ?_, ?_, ?_, isStronglyMinimal_of_isAlgClosed ℂ,
    ⟨.ofInterpretation complexInterpretation⟩, not_isLocallyModular_field ℂ⟩
  · -- `x < y` if and only if `y = x + w * w` for some `w ≠ 0`
    refine (empty_definable_iff.2 ⟨(((&0 =' 0).not ⊓ ((Term.var (.inl 0) + &0 * &0) ='
      Term.var (.inl 1)) : Language.ring.BoundedFormula (Fin 2) 1).ex :), ?_⟩).mono
        (empty_subset _)
    ext z
    have h : z 0 < z 1 ↔ ∃ w, w ≠ 0 ∧ z 0 + w * w = z 1 := by
      refine ⟨fun hz => ⟨√(z 1 - z 0), (Real.sqrt_pos.2 (sub_pos.2 hz)).ne', ?_⟩, ?_⟩
      · rw [Real.mul_self_sqrt (sub_pos.2 hz).le, add_sub_cancel]
      · rintro ⟨w, hw, h⟩
        rw [← h]
        exact lt_add_of_pos_right _ (mul_self_pos.2 hw)
    refine h.trans (.trans (exists_congr fun w => ?_) BoundedFormula.realize_ex.symm)
    rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_bdEqual, realize_add, realize_mul, realize_zero]
    rfl
  · simpa using definable_realize_eq (M := ℝ) (L := Language.ring) (.var 0 + .var 1) (.var 2)
  · simpa using definable_realize_eq (M := ℝ) (L := Language.ring) (.var 0 * .var 1) (.var 2)

end Complex

/-! ### A set without structure is locally modular -/

section Empty

/-- In a set without structure, a permutation that fixes all elements of `A` preserves every set of
tuples that is definable over `A`. -/
theorem comp_mem_iff_of_definable {M : Type w} [Language.empty.Structure M] {α : Type*} {A : Set M}
    {X : Set (α → M)} (hX : A.Definable Language.empty X) (g : Equiv.Perm M)
    (hg : ∀ a ∈ A, g a = a) (x : α → M) : g ∘ x ∈ X ↔ x ∈ X := by
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 hX
  have h : g ∘ ((↑) : A → M) = (↑) := funext fun a => hg a a.2
  rw [mem_ofPred_eq, mem_ofPred_eq, ← StrongHomClass.realize_formula g φ (v := Sum.elim (↑) x),
    Sum.comp_elim, h]

/-- **A set without structure is locally modular.** The idea of the proof is explained at the
beginning of this file. -/
theorem isLocallyModular_empty (M : Type w) [Language.empty.Structure M] :
    IsLocallyModular Language.empty M := by
  classical
  rintro ⟨k, S, C, hS, hC, ⟨⟨σ, hσ⟩, -⟩, hC₁, hfin⟩
  have : Infinite M := infinite_univ_iff.1 (Set.Infinite.mono (subset_univ _) hσ)
  -- `S` and `C` are definable over a finite set `A`
  obtain ⟨A₁, -, hS⟩ := definable_iff_finitely_definable.1 hS
  obtain ⟨A₂, -, hC⟩ := definable_iff_finitely_definable.1 hC
  replace hS := hS.mono (subset_union_left : (A₁ : Set M) ⊆ A₁ ∪ A₂)
  replace hC := hC.mono (subset_union_right : (A₂ : Set M) ⊆ A₁ ∪ A₂)
  have hA : ((A₁ : Set M) ∪ A₂).Finite := A₁.finite_toSet.union A₂.finite_toSet
  generalize (A₁ : Set M) ∪ A₂ = A at hS hC hA
  -- there is a parameter `s` with two different coordinates `a` and `b` outside of `A`
  obtain ⟨a, ha, haA⟩ := Set.Infinite.exists_notMem_finite hσ hA
  obtain ⟨b, ⟨y, s, hs, hsy⟩, hbA⟩ := Set.Infinite.exists_notMem_finite ha (hA.insert a)
  have hsa : s (σ 0) = a := congrFun hsy 0
  have hsb : s (σ 1) = b := congrFun hsy 1
  have hab : b ≠ a := fun h => hbA (.inl h)
  replace hbA : b ∉ A := fun h => hbA (.inr h)
  -- the curve of `s` has a point `P` with a coordinate `P i` outside of `A` and `s`
  have hA' : (A ∪ range s).Finite := hA.union (finite_range s)
  obtain ⟨P, hP, i, hi⟩ : ∃ P : Fin 2 → M, Sum.elim s P ∈ C ∧ ∃ i, P i ∉ A ∪ range s := by
    by_contra! h
    obtain ⟨⟨τ, hτ⟩, -⟩ := hC₁ s hs
    refine hτ (hA'.subset ?_)
    rintro x ⟨y, P, hP, hPy⟩
    have hx : P (τ 0) = x := congrFun hPy 0
    exact hx ▸ h P hP _
  -- one of `a` and `b` is not a coordinate of `P`; it is the coordinate `s j`
  obtain ⟨j, hjP, hjA⟩ : ∃ j, s j ∉ range P ∧ s j ∉ A := by
    by_contra! h
    obtain ⟨i₀, h₀⟩ : a ∈ range P := by
      by_contra h'
      exact haA (hsa ▸ h (σ 0) (hsa ▸ h'))
    obtain ⟨i₁, h₁⟩ : b ∈ range P := by
      by_contra h'
      exact hbA (hsb ▸ h (σ 1) (hsb ▸ h'))
    have h₂ : i₀ ≠ i := fun h => hi (h ▸ h₀ ▸ hsa ▸ .inr (mem_range_self _))
    have h₃ : i₁ ≠ i := fun h => hi (h ▸ h₁ ▸ hsb ▸ .inr (mem_range_self _))
    have h₄ : i₁ ≠ i₀ := fun h => hab (h₁.symm.trans ((congrArg P h).trans h₀))
    omega
  -- the curve of `s` contains the points `Q x` that we get if we replace `P i` by `x`
  let Q (x : M) : Fin 2 → M := Equiv.swap (P i) x ∘ P
  have hQi (x : M) : Q x i = x := Equiv.swap_apply_left _ _
  have hQ : ∀ x ∉ A ∪ range s, Sum.elim s (Q x) ∈ C := fun x hx => by
    have hfix : ∀ a ∈ A ∪ range s, Equiv.swap (P i) x a = a := fun a ha =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hi (h ▸ ha)) fun h => hx (h ▸ ha)
    have h := (comp_mem_iff_of_definable hC (Equiv.swap (P i) x) (fun a ha => hfix a (.inl ha))
      (Sum.elim s P)).2 hP
    rwa [Sum.comp_elim, show Equiv.swap (P i) x ∘ s = s from
      funext fun l => hfix _ (.inr (mem_range_self l))] at h
  -- the parameters `t c` that we get if we replace `s j` by `c`
  let t (c : M) : Fin k → M := Equiv.swap (s j) c ∘ s
  have htj (c : M) : t c j = c := Equiv.swap_apply_left _ _
  have hfix : ∀ c ∉ A ∪ range s ∪ range P, ∀ a ∈ A, Equiv.swap (s j) c a = a := fun c hc a ha =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hjA (h ▸ ha)) fun h => hc (h ▸ .inl (.inl ha))
  -- there are infinitely many of them, and their curves have almost all points `Q x`
  refine ((hA'.union (finite_range P)).infinite_compl.image (f := t) fun c _ c' _ h => ?_)
    ((hfin s hs).subset ?_)
  · exact (htj c).symm.trans ((congrFun h j).trans (htj c'))
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨(comp_mem_iff_of_definable hS _ (hfix c hc) s).2 hs, ?_⟩
  refine ((hA'.insert c).infinite_compl.image (f := Q) fun x _ x' _ h => ?_).mono ?_
  · exact (hQi x).symm.trans ((congrFun h i).trans (hQi x'))
  rintro _ ⟨x, hx, rfl⟩
  have hxc : x ≠ c := fun h => hx (.inl h)
  replace hx : x ∉ A ∪ range s := fun h => hx (.inr h)
  have h := (comp_mem_iff_of_definable hC _ (hfix c hc) (Sum.elim s (Q x))).2 (hQ x hx)
  have hQc : Equiv.swap (s j) c ∘ Q x = Q x := by
    refine funext fun l => ?_
    have hl : Q x l = x ∨ Q x l ∈ range P := by
      change Equiv.swap (P i) x (P l) = x ∨ Equiv.swap (P i) x (P l) ∈ range P
      rw [Equiv.swap_apply_def]
      split_ifs
      exacts [.inl rfl, .inr (mem_range_self i), .inr (mem_range_self l)]
    rcases hl with hl | hl
    · refine Equiv.swap_apply_of_ne_of_ne (fun h => hx ?_) fun h => hxc (hl.symm.trans h)
      exact hl ▸ h ▸ .inr (mem_range_self j)
    · exact Equiv.swap_apply_of_ne_of_ne (fun h => hjP (h ▸ hl)) fun h => hc (h ▸ .inr hl)
  rw [Sum.comp_elim, hQc] at h
  exact ⟨hQ x hx, h⟩

/-- A product of elements of a group determines every factor if the other factors are given. -/
private theorem ofFn_update_prod_injective {Γ : Type*} [Group Γ] :
    ∀ {m : ℕ} (g : Fin m → Γ) (i : Fin m),
      Function.Injective fun u => (List.ofFn (Function.update g i u)).prod
  | m + 1, g, i, u, u', h => by
    simp only [List.ofFn_succ, List.prod_cons] at h
    induction i using Fin.cases with
    | zero => simpa using h
    | succ i =>
      refine ofFn_update_prod_injective (fun k => g k.succ) i ?_
      have h₁ (u : Γ) : (fun k : Fin m => Function.update g i.succ u k.succ) =
          Function.update (fun k => g k.succ) i u := by
        funext k
        rcases eq_or_ne k i with rfl | hk
        · simp
        · rw [Function.update_of_ne hk, Function.update_of_ne fun h => hk (Fin.succ_injective _ h)]
      simpa [h₁, Function.update_of_ne (Fin.succ_ne_zero i).symm] using h

/-- **A group that is interpretable in a set without structure is finite.** The idea of the proof is
explained at the beginning of this file. -/
theorem finite_of_interpGroup_empty {M : Type w} [Language.empty.Structure M] {Γ : Type w'}
    [Group Γ] (D : Language.empty.InterpGroup M Γ) : Finite Γ := by
  classical
  rcases finite_or_infinite M with hM | hM
  · exact Set.finite_univ_iff.1 ((D.carrier.toFinite.image D.proj).subset D.surjOn)
  -- the set `M` is infinite, and the group is definable over a finite set `A`
  obtain ⟨A₁, -, h₁⟩ := definable_iff_finitely_definable.1 D.definable_carrier
  obtain ⟨A₂, -, h₂⟩ := definable_iff_finitely_definable.1 D.definable_eq
  obtain ⟨A₃, -, h₃⟩ := definable_iff_finitely_definable.1 D.definable_mul
  obtain ⟨A, hA, hA₁, hA₂, hA₃⟩ : ∃ A : Set M, A.Finite ∧ (A₁ : Set M) ⊆ A ∧ (A₂ : Set M) ⊆ A ∧
      (A₃ : Set M) ⊆ A :=
    ⟨A₁ ∪ A₂ ∪ A₃, (A₁.finite_toSet.union A₂.finite_toSet).union A₃.finite_toSet,
      fun _ h => .inl (.inl h), fun _ h => .inl (.inr h), fun _ h => .inr h⟩
  replace h₁ := h₁.mono hA₁
  replace h₂ := h₂.mono hA₂
  replace h₃ := h₃.mono hA₃
  choose rep hrep hproj using fun g => D.surjOn (mem_univ g)
  -- the permutations that fix `A` act on the group by automorphisms
  let φ (s : Equiv.Perm M) (g : Γ) : Γ := D.proj (s ∘ rep g)
  have hφ (s : Equiv.Perm M) (hs : ∀ a ∈ A, s a = a) {x : Fin D.n → M} (hx : x ∈ D.carrier) :
      s ∘ x ∈ D.carrier ∧ φ s (D.proj x) = D.proj (s ∘ x) :=
    ⟨(comp_mem_iff_of_definable h₁ s hs x).2 hx, ((comp_mem_iff_of_definable h₂ s hs
      (Sum.elim (rep (D.proj x)) x)).2 ⟨⟨hrep _, hx⟩, hproj _⟩).2⟩
  have hφmul (s : Equiv.Perm M) (hs : ∀ a ∈ A, s a = a) (g h : Γ) :
      φ s (g * h) = φ s g * φ s h :=
    ((comp_mem_iff_of_definable h₃ s hs (Sum.elim (Sum.elim (rep g) (rep h)) (rep (g * h)))).2
      ⟨⟨hrep _, hrep _, hrep _⟩,
        by simp [Sum.elim_comp_inl, ← Function.comp_assoc, hproj]⟩).2.symm
  have hφφ (s t : Equiv.Perm M) (hs : ∀ a ∈ A, s a = a) (ht : ∀ a ∈ A, t a = a) (g : Γ) :
      φ s (φ t g) = φ (s * t) g := (hφ s hs (hφ t ht (hrep g)).1).2
  have hswap {a b : M} (ha : a ∉ A) (hb : b ∉ A) : ∀ c ∈ A, Equiv.swap a b c = c := fun c hc =>
    Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hc)) fun h => hb (h ▸ hc)
  have hφ₁ (g : Γ) : φ 1 g = g := hproj g
  have hconj {a b c : M} (hbc : c ≠ b) (hac : c ≠ a) :
      Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a c := by
    rw [Equiv.swap_comm a b, Equiv.swap_comm b c, Equiv.swap_mul_swap_mul_swap hbc hac]
  -- pairwise different elements outside of a finite set
  have hnew {F : Set M} (hF : F.Finite) : ∃ b : Fin (D.n + 1) → M,
      Function.Injective b ∧ ∀ i, b i ∉ F := by
    let e := hF.infinite_compl.natEmbedding
    exact ⟨fun i => e i, fun i j h => Fin.ext (e.injective (Subtype.ext h)), fun i => (e i).2⟩
  have hpigeon {b : Fin (D.n + 1) → M} (hb : Function.Injective b) (z : Fin D.n → M) :
      ∃ i, b i ∉ range z := by
    by_contra! h
    choose k hk using h
    have : Function.Injective k := fun i j h => hb ((hk i).symm.trans ((congrArg z h).trans (hk j)))
    simpa using Fintype.card_le_of_injective k this
  -- a transposition of `a ∉ A` and almost any other element fixes `g`
  have key (g : Γ) {a : M} (ha : a ∉ A) :
      ∃ F : Set M, F.Finite ∧ ∀ c ∉ F, φ (Equiv.swap a c) g = g := by
    obtain ⟨b, hb, hbF⟩ := hnew ((hA.union (finite_range (rep g))).insert a)
    have hbA i : b i ∉ A := fun h => hbF i (.inr (.inl h))
    have hbx i : b i ∉ range (rep g) := fun h => hbF i (.inr (.inr h))
    have hba i : a ≠ b i := fun h => hbF i (.inl h.symm)
    let g' i := φ (Equiv.swap a (b i)) g
    let z := rep (List.ofFn g').prod
    obtain ⟨i, hi⟩ := hpigeon hb z
    refine ⟨insert a (A ∪ range (rep g) ∪ range b ∪ range z),
      (((hA.union (finite_range _)).union (finite_range _)).union (finite_range _)).insert a,
      fun c hc => ?_⟩
    have hcA : c ∉ A := fun h => hc (.inr (.inl (.inl (.inl h))))
    have hcx : c ∉ range (rep g) := fun h => hc (.inr (.inl (.inl (.inr h))))
    have hcb : c ∉ range b := fun h => hc (.inr (.inl (.inr h)))
    have hcz : c ∉ range z := fun h => hc (.inr (.inr h))
    have hca : c ≠ a := fun h => hc (.inl h)
    have hτ := hswap (hbA i) hcA
    -- the transposition of `b i` and `c` fixes the product of the elements `g' j`, and all its
    -- factors except for `g' i`
    have h₁ : φ (Equiv.swap (b i) c) (List.ofFn g').prod = (List.ofFn g').prod := by
      refine (congrArg D.proj (funext fun k => ?_)).trans (hproj _)
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hi ⟨k, h⟩) fun h => hcz ⟨k, h⟩
    have h₂ j (hj : j ≠ i) : φ (Equiv.swap (b i) c) (g' j) = g' j := by
      refine (hφφ _ _ hτ (hswap ha (hbA j)) g).trans (congrArg D.proj (funext fun k => ?_))
      change Equiv.swap (b i) c (Equiv.swap a (b j) (rep g k)) = Equiv.swap a (b j) (rep g k)
      have h : Equiv.swap a (b j) (rep g k) = b j ∨ Equiv.swap a (b j) (rep g k) = rep g k := by
        rcases eq_or_ne (rep g k) a with h | h
        · exact .inl (by rw [h, Equiv.swap_apply_left])
        · exact .inr (Equiv.swap_apply_of_ne_of_ne h fun h => hbx j ⟨k, h⟩)
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> rcases h with h | h <;> rw [h]
      · exact fun h => hj (hb h)
      · exact fun h => hbx i ⟨k, h⟩
      · exact fun h => hcb ⟨j, h⟩
      · exact fun h => hcx ⟨k, h⟩
    have h₃ : φ (Equiv.swap (b i) c) (g' i) = g' i := by
      refine ofFn_update_prod_injective g' i ?_
      change _ = (List.ofFn (Function.update g' i (g' i))).prod
      rw [Function.update_eq_self]
      refine Eq.trans ?_ h₁
      refine Eq.trans ?_ (map_list_prod (MonoidHom.mk' _ (hφmul _ hτ)) (List.ofFn g')).symm
      rw [List.map_ofFn]
      refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
      rcases eq_or_ne j i with rfl | hj
      · simp
      · rw [Function.update_of_ne hj]
        exact (h₂ j hj).symm
    have hab := hswap ha (hbA i)
    calc φ (Equiv.swap a c) g = φ (Equiv.swap a (b i)) (φ (Equiv.swap (b i) c) (g' i)) := by
          rw [hφφ _ _ hτ hab, hφφ _ _ hab fun d hd => by
            rw [Equiv.Perm.mul_apply, hab d hd, hτ d hd], ← mul_assoc,
            hconj (fun h => hcb ⟨i, h.symm⟩) hca]
      _ = g := by
          rw [h₃, hφφ _ _ hab hab, Equiv.swap_mul_self, hφ₁]
  -- so all transpositions of elements outside of `A` fix `g`
  have key' (g : Γ) {a b : M} (ha : a ∉ A) (hb : b ∉ A) : φ (Equiv.swap a b) g = g := by
    rcases eq_or_ne a b with rfl | hab
    · rw [Equiv.swap_self]
      exact hφ₁ g
    obtain ⟨F, hF, h⟩ := key g ha
    obtain ⟨F', hF', h'⟩ := key g hb
    obtain ⟨c, hc⟩ := ((((hF.union hF').union hA).insert b).insert a).infinite_compl.nonempty
    have hcA : c ∉ A := fun h => hc (.inr (.inr (.inr h)))
    have hac := hswap ha hcA
    have hcb := hswap hcA hb
    rw [← hconj (b := c) (fun h => hc (.inr (.inl h.symm))) hab.symm, ← hφφ _ _ (fun d hd => by
      rw [Equiv.Perm.mul_apply, hcb d hd, hac d hd]) hac, ← hφφ _ _ hac hcb,
      h c fun h => hc (.inr (.inr (.inl (.inl h)))), Equiv.swap_comm c b,
      h' c fun h => hc (.inr (.inr (.inl (.inr h)))), h c fun h => hc (.inr (.inr (.inl (.inl h))))]
  -- every element is represented by a tuple with entries in a fixed finite set
  obtain ⟨f, hf, hfA⟩ := hnew hA
  have hB : (A ∪ range f).Finite := hA.union (finite_range f)
  have key'' (m : ℕ) : ∀ x ∈ D.carrier, (Finset.univ.filter fun k => x k ∉ A ∪ range f).card = m →
      ∃ y, (∀ k, y k ∈ A ∪ range f) ∧ D.proj y = D.proj x := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx hm
      by_cases h : ∀ k, x k ∈ A ∪ range f
      · exact ⟨x, h, rfl⟩
      push Not at h
      obtain ⟨k, hk⟩ := h
      obtain ⟨i, hi⟩ := hpigeon hf x
      have hs := hswap (fun h => hk (.inl h)) (hfA i)
      obtain ⟨h₁, h₂⟩ := hφ _ hs hx
      have hlt : (Finset.univ.filter fun l => (Equiv.swap (x k) (f i) ∘ x) l ∉ A ∪ range f).card <
          (Finset.univ.filter fun l => x l ∉ A ∪ range f).card := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun l => ?_).2
          ⟨k, by simpa using hk, by simp⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine mt fun hl : x l ∈ A ∪ range f => ?_
        have h₃ : Equiv.swap (x k) (f i) (x l) = x l :=
          Equiv.swap_apply_of_ne_of_ne (fun h => hk (h ▸ hl)) fun h => hi ⟨l, h⟩
        rwa [Function.comp_apply, h₃]
      obtain ⟨y, hy, hy'⟩ := ih _ (hlt.trans_eq hm) _ h₁ rfl
      exact ⟨y, hy, hy'.trans (h₂.symm.trans (key' _ (fun h => hk (.inl h)) (hfA i)))⟩
  refine Set.finite_univ_iff.1 (((Set.Finite.pi' fun _ : Fin D.n => hB).image D.proj).subset
    fun g _ => ?_)
  obtain ⟨y, hy, h⟩ := key'' _ _ (hrep g) rfl
  exact ⟨y, hy, h.trans (hproj g)⟩

end Empty

end P0010
