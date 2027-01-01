module

public import Formalized.P0046.Defs
public import Mathlib.ModelTheory.Skolem
import Formalized.Common.NTP2
import Formalized.Common.Skolem
import Formalized.P0046.OneVariable
import Formalized.Vendor.PaperLib.ModelTheory.DefinableClosure

/-!
# A model with a formula that divides over all small subsets

Let `T` be a complete theory, and let `φ(x; y)` be a formula with the tree property of the second
kind in `T`. In a monster model of `T` we construct a model `M` of size `μ` with tuples `bᵢ`, for
`i` in a set `I` of size `μ`, and tuples `c_s`, for all finite subsets `s` of `I`, with the
following properties:
* `φ(c_s; bᵢ)` is true for all `i ∈ s`;
* for every subset `B` of `M` of size less than `μ` there is an `i` such that `φ(x; bᵢ)`
  `k`-divides over `B`;
* for every function `ρ` from the finite subsets of `I` to the natural numbers there are tuples
  `d₀, d₁, …` such that `φ(c_s; d_ρ(s))` is true for all `s`, but no `k` of the formulas `φ(x; dⱼ)`
  have a common solution.

We begin with an array for the tree property of the second kind, in a structure with Skolem
functions. The rows of the array are mutually indiscernible, and there is one row for every `i ∈ I`
and one row for every function `ρ`. The tuple `bᵢ` is the first entry of the row of `i`, and the
tuples `d₀, d₁, …` are the row of `ρ`. The tuple `c_s` is a limit of solutions that are values of
Skolem functions at entries of the rows of `i`, for `i ∈ s`, and of the rows of finitely many `ρ`.
So for all `i` and `j` there is an automorphism that maps `bᵢ` to the entry `j` of its row and fixes
all other tuples `bᵢ'` and all tuples `c_s` with `i ∉ s`: this is clear for the solutions, and it
passes to the limit. The model `M` is the closure of the tuples `bᵢ` and `c_s` under the Skolem
functions. Each of its elements is fixed by these automorphisms for all but finitely many `i`. So
for every subset of `M` of size less than `μ` there is an `i` such that `φ(x; bᵢ)` `k`-divides over
it.

* `FirstOrder.Language.IsFinsetArray`: the properties.
* `FirstOrder.Language.Formula.HasTreePropertyTwoIn.exists_skolem₁_array`: the array in a structure
  with Skolem functions.
* `FirstOrder.Language.Theory.HasTreePropertyTwo.exists_isFinsetArray`: **the construction**.
-/

@[expose] public section

universe u v w u' w'

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {n m : ℕ}

/-- The tuples `b i`, for `i ∈ I`, and `c s`, for all finite subsets `s` of `I`, belong to the set
`M` and have the following properties for the formula `φ(x; y)`, the number `k` and the cardinal
`μ`.
* `φ(c s; b i)` is true for all `i ∈ s`.
* For every subset `B` of `M` of size less than `μ` there is an `i` such that `φ(x; b i)`
  `k`-divides over `B`.
* For every function `ρ` from the finite subsets of `I` to `ℕ` there are tuples `d 0, d 1, …` such
  that `φ(c s; d (ρ s))` is true for all `s`, and no `k` of the formulas `φ(x; d j)` have a common
  solution. -/
structure IsFinsetArray {𝕄 : Type w} [L.Structure 𝕄] (φ : L.Formula (Fin n ⊕ Fin m)) (k : ℕ)
    (μ : Cardinal.{w}) (M : Set 𝕄) {I : Type w} (b : I → Fin m → 𝕄) (c : Finset I → Fin n → 𝕄) :
    Prop where
  mem_left (s : Finset I) (l : Fin n) : c s l ∈ M
  mem_right (i : I) (l : Fin m) : b i l ∈ M
  realize ⦃s : Finset I⦄ ⦃i : I⦄ (hi : i ∈ s) : φ.Realize (Sum.elim (c s) (b i))
  exists_dividesWith ⦃B : Set 𝕄⦄ (hB : B ⊆ M) (hBμ : #B < μ) : ∃ i, φ.DividesWith k (b i) B
  exists_row (ρ : Finset I → ℕ) : ∃ d : ℕ → Fin m → 𝕄,
    (∀ s, φ.Realize (Sum.elim (c s) (d (ρ s)))) ∧
      ∀ t : Finset ℕ, t.card = k → ¬ ∃ a : Fin n → 𝕄, ∀ j ∈ t, φ.Realize (Sum.elim a (d j))

/-- **Solutions in Skolem hulls.** Let `U` be elementarily equivalent to the canonical expansion of
an `L`-structure by Skolem functions. If finitely many formulas `φ(x; b i)` have a common solution
in `U`, then they have a common solution in every substructure of `U` that contains the tuples
`b i`. -/
theorem exists_forall_mem_realize_of_skolem₁ {α : Type*} {β : Type*} [Finite α] {M₀ : Type u'}
    [L.Structure M₀] [Nonempty M₀] {U : Type w'} [L.Structure U] [(L.sum L.skolem₁).Structure U]
    [(LHom.sumInl : L →ᴸ L.sum L.skolem₁).IsExpansionOn U] (h : M₀ ≅[L.sum L.skolem₁] U)
    (φ : L.Formula (α ⊕ β)) {ι : Type*} [Finite ι] {b : ι → β → U}
    (S : (L.sum L.skolem₁).Substructure U) (hb : ∀ i y, b i y ∈ S)
    (hx : ∃ x : α → U, ∀ i, φ.Realize (Sum.elim x (b i))) :
    ∃ x : α → U, (∀ l, x l ∈ S) ∧ ∀ i, φ.Realize (Sum.elim x (b i)) := by
  let N : L.ElementarySubstructure U :=
    ⟨LHom.sumInl.substructureReduct S, S.isElementary_substructureReduct h⟩
  obtain ⟨x, hx⟩ := (N.subtype.exists_forall_realize_iff φ fun i y => ⟨b i y, hb i y⟩).1 hx
  refine ⟨N.subtype ∘ x, fun l => (x l).2, fun i => ?_⟩
  have := (N.subtype.map_formula φ _).2 (hx i)
  rwa [Sum.comp_elim] at this

/-- **The array in a structure with Skolem functions.** Let `φ(x; y)` have the tree property of the
second kind in `M₀`, and let `I` be a set. Then there are a structure `U` that is elementarily
equivalent to the canonical expansion of `M₀` by Skolem functions, tuples `b i j` in `U`, for
`i ∈ I` and `j ∈ ℕ`, tuples `c s`, for the finite subsets `s` of `I`, tuples `d ρ j`, for the
functions `ρ` from the finite subsets of `I` to `ℕ` and for `j ∈ ℕ`, and a number `k` such that
* `φ(c s; b i 0)` is true for all `i ∈ s`, and `φ(c s; d ρ (ρ s))` is true for all `s` and `ρ`;
* no `k` of the formulas `φ(x; b i j)` that belong to one `i` have a common solution, and no `k` of
  the formulas `φ(x; d ρ j)` that belong to one `ρ` have a common solution;
* for all `i` and `j` some automorphism of `U` maps `b i 0` to `b i j` and fixes the tuples `b i' 0`
  for all `i' ≠ i` and the tuples `c s` for all sets `s` that do not contain `i`. -/
theorem Formula.HasTreePropertyTwoIn.exists_skolem₁_array {φ : L.Formula (Fin n ⊕ Fin m)}
    {M₀ : Type u'} [L.Structure M₀] [Nonempty M₀] (h : φ.HasTreePropertyTwoIn M₀) (I : Type w) :
    ∃ (U : Type (max u v u' w)) (_ : L.Structure U) (_ : (L.sum L.skolem₁).Structure U)
      (_ : (LHom.sumInl : L →ᴸ L.sum L.skolem₁).IsExpansionOn U) (k : ℕ)
      (b : I → ℕ → Fin m → U) (c : Finset I → Fin n → U) (d : (Finset I → ℕ) → ℕ → Fin m → U),
      (M₀ ≅[L.sum L.skolem₁] U) ∧
      (∀ s, ∀ i ∈ s, φ.Realize (Sum.elim (c s) (b i 0))) ∧
      (∀ s ρ, φ.Realize (Sum.elim (c s) (d ρ (ρ s)))) ∧
      (∀ i (t : Finset ℕ), t.card = k →
        ¬ ∃ x : Fin n → U, ∀ j ∈ t, φ.Realize (Sum.elim x (b i j))) ∧
      (∀ ρ (t : Finset ℕ), t.card = k →
        ¬ ∃ x : Fin n → U, ∀ j ∈ t, φ.Realize (Sum.elim x (d ρ j))) ∧
      ∀ i j, ∃ σ : U ≃[L.sum L.skolem₁] U, (∀ i' ≠ i, σ ∘ b i' 0 = b i' 0) ∧
        (∀ s, i ∉ s → σ ∘ c s = c s) ∧ σ ∘ b i 0 = b i j := by
  classical
  let ι : L →ᴸ L.sum L.skolem₁ := LHom.sumInl
  have h' : (ι.onFormula φ).HasTreePropertyTwoIn M₀ := by
    simpa only [Formula.HasTreePropertyTwoIn, LHom.realize_onFormula] using h
  -- the rows of the array are indexed by the elements of `I` and by the functions `ρ`
  obtain ⟨κ, U, _, e, k, a, _, _, _, ha, hk, hpath⟩ :=
    h'.exists_bigMonster (I ⊕ (Finset I → ℕ)) ℕ
  let : L.Structure U := ι.reduct U
  have hU : ι.IsExpansionOn U := LHom.isExpansionOn_reduct ι U
  have hφ (x : Fin n → U) (y : Fin m → U) :
      (ι.onFormula φ).Realize (Sum.elim x y) ↔ φ.Realize (Sum.elim x y) := ι.realize_onFormula _
  simp only [hφ] at hk hpath
  let R (Q : Set (I ⊕ (Finset I → ℕ))) : Set U := {x | ∃ p ∈ Q, ∃ j y, a p j y = x}
  -- solutions of finitely many of the formulas for every set `s`
  have h₁ (F : Finset (Finset I → ℕ)) (s : Finset I) : ∃ x : Fin n → U,
      (∀ l, x l ∈ Substructure.closure (L.sum L.skolem₁) (R {p | p ∈ s.disjSum F})) ∧
      (∀ i ∈ s, φ.Realize (Sum.elim x (a (.inl i) 0))) ∧
      ∀ ρ ∈ F, φ.Realize (Sum.elim x (a (.inr ρ) (ρ s))) := by
    obtain ⟨x, hx⟩ := hpath (Sum.elim (fun _ => 0) fun ρ => ρ s)
    obtain ⟨y, hy, hy'⟩ := exists_forall_mem_realize_of_skolem₁ e.elementarilyEquivalent φ
      (b := fun p : s.disjSum F => a p (Sum.elim (fun _ => 0) (fun ρ => ρ s) p.1))
      (Substructure.closure (L.sum L.skolem₁) (R {p | p ∈ s.disjSum F}))
      (fun p l => Substructure.subset_closure ⟨p, p.2, _, _, rfl⟩) ⟨x, fun p => hx p⟩
    exact ⟨y, hy, fun i hi => hy' ⟨.inl i, Finset.inl_mem_disjSum.2 hi⟩,
      fun ρ hρ => hy' ⟨.inr ρ, Finset.inr_mem_disjSum.2 hρ⟩⟩
  choose C hC hC₁ hC₂ using h₁
  -- the limit for larger and larger finite sets of functions `ρ`
  let 𝒰 : Ultrafilter (Finset (Finset I → ℕ)) := .of Filter.atTop
  have h𝒰 (ρ : Finset I → ℕ) : ∀ᶠ F in (𝒰 : Filter (Finset (Finset I → ℕ))), ρ ∈ F :=
    Filter.Eventually.filter_mono (Ultrafilter.of_le Filter.atTop)
      ((Filter.eventually_ge_atTop {ρ}).mono fun _ hs => Finset.singleton_subset_iff.1 hs)
  have : SmallerThan κ I := .of_injective _ (Sum.inl_injective (β := Finset I → ℕ))
  have : SmallerThan κ (Finset I) := .of_injective
    (fun s : Finset I => (.inr (Pi.single s 1) : I ⊕ (Finset I → ℕ))) fun s s' hs => by
      by_contra hne
      have := congrFun (Sum.inr_injective hs) s
      simp [hne] at this
  have : SmallerThan κ (R univ) := .of_subset
    (B := range fun p : (I ⊕ (Finset I → ℕ)) × ℕ × Fin m => a p.1 p.2.1 p.2.2) (by
      rintro _ ⟨p, -, j, y, rfl⟩
      exact ⟨(p, j, y), rfl⟩)
  obtain ⟨c, hc⟩ := exists_realizesLimit (L.sum L.skolem₁)
    (𝒰.map fun F (p : Finset I × Fin n) => C F p.1 p.2) (R univ)
  have hφc (s : Finset I) {y : Fin m → U} (hy : ∀ l, y l ∈ R univ)
      (h : ∀ᶠ F in (𝒰 : Filter (Finset (Finset I → ℕ))), φ.Realize (Sum.elim (C F s) y)) :
      φ.Realize (Sum.elim (fun l => c (s, l)) y) := by
    have := (hc.realize_iff ((ι.onFormula φ).relabel (Sum.map (Prod.mk s) id)) hy).2
      (Filter.eventually_map.2 (h.mono fun F hF => by
        rw [Formula.realize_relabel, Sum.elim_comp_map]
        exact (hφ _ _).2 hF))
    rw [Formula.realize_relabel, Sum.elim_comp_map] at this
    exact (hφ _ _).1 this
  refine ⟨U, inferInstance, inferInstance, hU, k, fun i => a (.inl i), fun s l => c (s, l),
    fun ρ => a (.inr ρ), e.elementarilyEquivalent,
    fun s i hi => hφc s (fun l => ⟨_, trivial, _, _, rfl⟩) (.of_forall fun F => hC₁ F s i hi),
    fun s ρ => hφc s (fun l => ⟨_, trivial, _, _, rfl⟩) ((h𝒰 ρ).mono fun F hF => hC₂ F s ρ hF),
    fun i => hk (.inl i), fun ρ => hk (.inr ρ), fun i j => ?_⟩
  -- an automorphism that moves the row `i` and fixes the closure of all other rows
  have : SmallerThan κ (R {p | p ≠ .inl i}) := .of_subset (B := R univ)
    fun x ⟨p, _, hx⟩ => ⟨p, trivial, hx⟩
  obtain ⟨τ, hτ, hτa⟩ := ((ha (.inl i)).mono (C := R {p | p ≠ .inl i}) fun _ => .inr).conjOver 0 j
  have hτ' : τ.Fixes (Substructure.closure (L.sum L.skolem₁) (R {p | p ≠ .inl i}) : Set U) :=
    Hom.eqOn_closure (f := τ.toHom) (g := Hom.id _ U) hτ
  let z₁ : {i' // i' ≠ i} × Fin m → U := fun p => a (.inl p.1) 0 p.2
  let z₂ : {s : Finset I // i ∉ s} × Fin n → U := fun p => c (p.1, p.2)
  have : SmallerThan κ {i' // i' ≠ i} := .of_injective _ Subtype.val_injective
  have : SmallerThan κ {s : Finset I // i ∉ s} := .of_injective _ Subtype.val_injective
  obtain ⟨σ, hσ, hσa⟩ : (L.sum L.skolem₁).ConjOver (range (Sum.elim z₁ z₂)) (a (.inl i) 0)
      (a (.inl i) j) := by
    refine conjOver_iff_sameTypeOver.2 (sameTypeOver_range_iff.2 fun χ => ?_)
    let χ' : (L.sum L.skolem₁).Formula
        ((Finset I × Fin n) ⊕ (Fin m ⊕ {i' // i' ≠ i} × Fin m)) :=
      χ.relabel (Sum.elim (.inr ∘ .inl) (Sum.elim (.inr ∘ .inr) fun p => .inl (p.1, p.2)))
    have hχ (x : Finset I × Fin n → U) (y : Fin m → U) :
        χ'.Realize (Sum.elim x (Sum.elim y z₁)) ↔
          χ.Realize (Sum.elim y (Sum.elim z₁ fun p => x (p.1, p.2))) := by
      rw [Formula.realize_relabel, Sum.comp_elim, Sum.comp_elim]
      rfl
    have h₂ (j' : ℕ) := (hχ c (a (.inl i) j')).symm.trans ((hc.realize_iff χ' (by
      rintro (l | ⟨i', l⟩)
      exacts [⟨_, trivial, _, _, rfl⟩, ⟨_, trivial, _, _, rfl⟩])).trans Filter.eventually_map)
    refine (h₂ 0).trans ((Filter.eventually_congr (.of_forall fun F => ?_)).trans (h₂ j).symm)
    rw [hχ, hχ]
    refine ConjOver.realize_iff ⟨τ, hτ', hτa⟩ χ ?_
    rintro (⟨i', l⟩ | ⟨s, l⟩)
    · exact Substructure.subset_closure ⟨_, fun h => i'.2 (Sum.inl_injective h), _, _, rfl⟩
    · refine Substructure.closure_mono ?_ (hC F s l)
      rintro _ ⟨p, hp, j, y, rfl⟩
      exact ⟨p, fun h => s.2 (Finset.inl_mem_disjSum.1 (h ▸ hp)), j, y, rfl⟩
  exact ⟨σ, fun i' hi' => hσ.comp_eq fun l => ⟨.inl (⟨i', hi'⟩, l), rfl⟩,
    fun s hs => hσ.comp_eq fun l => ⟨.inr (⟨s, hs⟩, l), rfl⟩, hσa⟩

/-- **The construction.** Let `T` be a complete theory, and let the formula `φ(x; y)` have the tree
property of the second kind in `T`. Let `𝕄` be a `κ`-monster model of `T`, and let `μ < κ` be an
uncountable cardinal that is not smaller than the size of the language. Then there are a number `k`,
an elementary substructure `M` of `𝕄` of size `μ` and tuples `b i`, for `i` in a set `I` of size
`μ`, and `c s`, for the finite subsets `s` of `I`, as in `FirstOrder.Language.IsFinsetArray`. -/
theorem Theory.HasTreePropertyTwo.exists_isFinsetArray (hT : T.IsComplete)
    {φ : L.Formula (Fin n ⊕ Fin m)} (h : T.HasTreePropertyTwo φ) {𝕄 : Type w} [L.Structure 𝕄]
    [Nonempty 𝕄] [𝕄 ⊨ T] {κ μ : Cardinal.{w}} (h𝕄 : L.IsMonster κ 𝕄) (hμ : ℵ₀ < μ)
    (hL : lift.{w} L.card ≤ lift.{max u v} μ) (hμκ : μ < κ) :
    ∃ (k : ℕ) (M : L.ElementarySubstructure 𝕄) (I : Type w) (b : I → Fin m → 𝕄)
      (c : Finset I → Fin n → 𝕄), #M = μ ∧ #I = μ ∧ IsFinsetArray φ k μ (M : Set 𝕄) b c := by
  obtain ⟨M₀, _, _, _, hM₀⟩ := h
  obtain ⟨I, hI⟩ : ∃ I : Type w, #I = μ := ⟨_, mk_out μ⟩
  have : Infinite I := infinite_iff.2 (hμ.le.trans_eq hI.symm)
  obtain ⟨U, _, _, _, k, b, c, d, hU, hφb, hφd, hkb, hkd, hσ⟩ := hM₀.exists_skolem₁_array I
  choose σ hσb hσc hσi using hσ
  -- the closure `N` of the tuples `b i 0` and `c s`
  let z : (I × Fin m) ⊕ (Finset I × Fin n) → U :=
    Sum.elim (fun p => b p.1 0 p.2) fun p => c p.1 p.2
  let S := Substructure.closure (L.sum L.skolem₁) (range z)
  let N : L.ElementarySubstructure U :=
    ⟨LHom.sumInl.substructureReduct S, S.isElementary_substructureReduct hU⟩
  let b' (i : I) (l : Fin m) : N := ⟨b i 0 l, Substructure.subset_closure ⟨.inl (i, l), rfl⟩⟩
  let c' (s : Finset I) (l : Fin n) : N := ⟨c s l, Substructure.subset_closure ⟨.inr (s, l), rfl⟩⟩
  -- every element of `N` is fixed by the automorphisms for almost all `i`
  have hfin (x : U) (hx : x ∈ S) : {i | ∃ j, σ i j x ≠ x}.Finite := by
    refine Substructure.closure_induction (p := fun x => {i | ∃ j, σ i j x ≠ x}.Finite) hx ?_
      fun g y hy => ?_
    · rintro _ ⟨⟨i, l⟩ | ⟨s, l⟩, rfl⟩
      · refine (finite_singleton i).subset fun i' ⟨j, hj⟩ => ?_
        by_contra hne
        exact hj (congrFun (hσb i' j i (Ne.symm hne)) l)
      · refine s.finite_toSet.subset fun i' ⟨j, hj⟩ => ?_
        by_contra hne
        exact hj (congrFun (hσc i' j s hne) l)
    · refine (finite_iUnion hy).subset fun i ⟨j, hj⟩ => ?_
      by_contra hne
      refine hj (((σ i j).map_fun g y).trans (congrArg _ (funext fun l => ?_)))
      by_contra h
      exact hne (mem_iUnion.2 ⟨l, j, h⟩)
  -- the number of elements of `N`
  have hP : #((I × Fin m) ⊕ (Finset I × Fin n)) ≤ μ := by
    simp only [mk_sum, mk_prod, mk_finset_of_infinite, hI, mk_fin, lift_uzero, lift_natCast,
      lift_id]
    exact add_le_of_le hμ.le (mul_le_of_le hμ.le le_rfl (natCast_lt_aleph0.le.trans hμ.le))
      (mul_le_of_le hμ.le le_rfl (natCast_lt_aleph0.le.trans hμ.le))
  have hN : lift.{w} #N ≤ lift.{max u v w} μ := by
    have h₁ := Substructure.lift_card_closure_le (L := L.sum L.skolem₁) (s := range z)
    have h₂ : lift.{w} #(range z) ≤ lift.{max u v w} μ := mk_range_le_lift.trans (lift_le.2 hP)
    have h₃ : lift.{max u v w} #(Σ i, (L.sum L.skolem₁).Functions i) ≤ lift.{max u v w} μ := by
      refine (lift_le.2 card_functions_sum_skolem₁_le).trans ?_
      rw [lift_max, lift_aleph0, lift_umax.{max u v, w}, lift_umax.{w, max u v}]
      exact max_le (aleph0_le_lift.2 hμ.le) hL
    rw [lift_id'.{w, max u v w}] at h₂ ⊢
    rw [lift_id'.{max u v, max u v w}, lift_id'.{max u v, max u v w}] at h₁
    exact h₁.trans (max_le (aleph0_le_lift.2 hμ.le) (add_le_of_le (aleph0_le_lift.2 hμ.le) h₂ h₃))
  -- the embedding of `N` into the monster model
  have hNM : N ≅[L] 𝕄 := by
    have hU' : M₀ ≅[L] U := elementarilyEquivalent_iff.2 fun θ =>
      ((LHom.sumInl.realize_onSentence M₀ θ).symm.trans (elementarilyEquivalent_iff.1 hU _)).trans
        (LHom.sumInl.realize_onSentence U θ)
    exact (N.subtype.elementarilyEquivalent.trans hU'.symm).trans
      (hT.models_elementarily_equivalent M₀ 𝕄)
  have hκ : ℵ₀ < κ := hμ.trans hμκ
  obtain ⟨f⟩ := h𝕄.isSaturated.exists_elementaryEmbedding hκ.le
    (hN.trans_lt (lift_lt.2 hμκ)) hNM
  -- the tuples `b i 0` are different, so the image of `N` has size `μ`
  have hb' : Function.Injective b' := fun i i' h => by
    by_contra hne
    have h₀ : b i 0 = b i' 0 := funext fun l => congrArg Subtype.val (congrFun h l)
    refine hkb i (Finset.range k) (Finset.card_range k) ⟨c {i}, fun j _ => ?_⟩
    rw [← hσi i j, h₀, hσb i j i' (Ne.symm hne), ← h₀]
    exact hφb {i} i (Finset.mem_singleton_self i)
  have hM : #(range f) = μ := by
    refine le_antisymm (lift_le.1 ((mk_range_eq_of_injective f.injective).trans_le hN)) ?_
    have h₁ := mk_le_of_injective (f := fun i l => (⟨f (b' i l), b' i l, rfl⟩ : range f))
      fun i i' h => hb' (funext fun l => f.injective (congrArg Subtype.val (congrFun h l)))
    rw [hI, mk_arrow, lift_uzero, mk_fin, lift_natCast] at h₁
    exact (le_max_iff.1 (h₁.trans power_nat_le_max)).resolve_right hμ.not_ge
  -- a smaller cardinal `κ'` such that `𝕄` is a `κ'`-monster model
  obtain ⟨κ', -, _, _, _⟩ := h𝕄.exists_bigMonster hκ (hL.trans_lt (lift_lt.2 hμκ))
    (A := range f) (hM.trans_lt hμκ)
  have : SmallerThan κ' (Finset I) := .of_mk_lt
    ((mk_finset_of_infinite I).trans_lt (hI.trans_lt (hM ▸ SmallerThan.mk_lt κ' (range f))))
  have : SmallerThan κ' N := .of_injective (rangeFactorization f) fun x y h =>
    f.injective (congrArg Subtype.val h)
  refine ⟨k, f.range, I, fun i => f ∘ b' i, fun s => f ∘ c' s, hM, hI,
    fun s l => ⟨c' s l, rfl⟩, fun i l => ⟨b' i l, rfl⟩, fun s i hi => ?_, fun B hB hBμ => ?_,
    fun ρ => ?_⟩
  · have := (N.subtype.sameType (Sum.elim (c' s) (b' i))).symm.trans (f.sameType _) φ
    rw [Sum.comp_elim, Sum.comp_elim] at this
    exact this.1 (hφb s i hi)
  · -- some index `i` is not among the finitely many exceptions of any element of `B`
    choose g hg using fun x : B => hB x.2
    obtain ⟨i, hi⟩ : ∃ i, ∀ (x : B) j, σ i j (g x) = g x := by
      by_contra! hne
      have h₁ : (⋃ x : B, {i | ∃ j, σ i j (g x) ≠ g x}) = Set.univ :=
        eq_univ_of_forall fun i => mem_iUnion.2 (hne i)
      have h₂ := (mk_iUnion_le_sum_mk (f := fun x : B => {i | ∃ j, σ i j (g x) ≠ g x})).trans
        (sum_le_sum _ (fun _ => ℵ₀) fun x => (hfin _ (g x).2).mk_lt_aleph0.le)
      rw [h₁, mk_univ, hI, sum_const'] at h₂
      exact h₂.not_gt (mul_lt_of_lt hμ.le hBμ hμ)
    -- the row of `i` has a counterpart in `𝕄`
    obtain ⟨e, he⟩ := ((N.subtype.sameType id).symm.trans
      (f.sameType id)).exists_sumElim_of_bigMonster (κ := κ') fun p : ℕ × Fin m => b i p.1 p.2
    refine ⟨i, fun j l => e (j, l), fun j => ?_, fun t ht ht' =>
      hkb i t ht ((he.comp Sum.inr).symm.exists_forall_mem_realize ht')⟩
    have : SmallerThan κ' B := .of_subset (B := range f) hB
    have hσg : σ i j ∘ N.subtype ∘ Sum.elim (b' i) g = Sum.elim (b i j) (N.subtype ∘ g) := by
      rw [Sum.comp_elim, Sum.comp_elim]
      exact congrArg₂ Sum.elim (hσi i j) (funext fun x => hi x j)
    have h₁ : L.SameType (N.subtype ∘ Sum.elim (b' i) g) (Sum.elim (b i j) (N.subtype ∘ g)) :=
      fun θ => by
        have := (σ i j).sameType (N.subtype ∘ Sum.elim (b' i) g) (LHom.sumInl.onFormula θ)
        rwa [LHom.realize_onFormula, LHom.realize_onFormula, hσg] at this
    have h₂ := (((f.sameType _).symm.trans (N.subtype.sameType _)).trans h₁).trans
      (he.sumElim_comp (fun l => .inr (j, l)) fun x => .inl (g x))
    rw [Sum.comp_elim] at h₂
    refine conjOver_iff_sameTypeOver.2 (sameTypeOver_iff_sameType.2 ?_)
    rwa [show ((↑) : B → 𝕄) = f ∘ g from funext fun x => (hg x).symm]
  · -- the row of `ρ` has a counterpart in `𝕄`
    obtain ⟨e, he⟩ := ((N.subtype.sameType fun p : Finset I × Fin n => c' p.1 p.2).symm.trans
      (f.sameType _)).exists_sumElim_of_bigMonster (κ := κ') fun p : ℕ × Fin m => d ρ p.1 p.2
    refine ⟨fun j l => e (j, l), fun s => ?_, fun t ht ht' =>
      hkd ρ t ht ((he.comp Sum.inr).symm.exists_forall_mem_realize ht')⟩
    have := he (φ.relabel (Sum.map (Prod.mk s) (Prod.mk (ρ s))))
    rw [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_comp_map,
      Sum.elim_comp_map] at this
    exact this.1 (hφd s ρ)

end FirstOrder.Language
