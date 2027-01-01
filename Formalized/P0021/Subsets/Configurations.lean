module

public import Formalized.P0021.Subsets.Curves
import Formalized.Common.Trichotomy.ExcellentRelations
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Configurations of points and curves near a given configuration

Let `ρ` be a finite family of generic elements of `M`, and let `g` be a family that is infinitely
near to `ρ`. Then for every small field there is a family `g'` that is infinitely near to `ρ` over
this field and as generic as possible, such that `g'` has all incidences between points and curves
of `g` that are generic in `ρ` (`P0021.BigPair.exists_configuration`). So a single family near `ρ`
is enough to apply the counting lemma, which needs families near `ρ` over all small fields.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language FieldClosure TauCeti Trichotomy

universe u u' v' w'

namespace P0021

namespace BigPair

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {κ : Cardinal.{u}}
  {L' : Language.{u', v'}} {M : Type u} [L'.Structure M] {n : ℕ} {BP : BigPair K κ L' M n}
  {E₀ E' E'' : Subfield K} {F : ExcellentFamily L' M}

/-- **Points that satisfy the relations of a configuration.** Let `ρ` be a finite family of elements
of `M` of rank one, with coordinates in the fields `E'` and `E''`, and let `g` be infinitely near to
`ρ` over `E'`. Let the point `z` be infinitely near to `ρ` over `E''`, and suppose that it satisfies
all polynomial relations over `E₁` that hold for `g`. Then `z` is given by a family `g'` of elements
of `M`. The members of `g` with coordinates in `E₁` are not changed, and if four members of `ρ` form
a generic quadruple and the corresponding members of `g` form a quadruple of the family of curves,
then this is true for `g'`. -/
theorem exists_family_of_ideal_le {E₁ : Subfield K} (h₁ : BP.E ≤ E₁) (hE : BP.E ≤ E')
    (hE'' : BP.E ≤ E'') {α : Type} [Finite α] {ρ g : α → M} (hρ : ∀ i, ρ i ∈ BP.pts E')
    (hρ' : ∀ i, ρ i ∈ BP.pts E'') (hρ₁ : ∀ i, 1 ≤ (fcl K).rk BP.E (BP.crds {ρ i}))
    (hg : ∀ i, BP.NearM E' (g i) (ρ i)) {z : α × Fin n → K}
    (hz : ∀ p, Near E'' (z p) (BP.tup ρ p)) (hid : ideal E₁ (BP.tup g) ≤ ideal E₁ z) :
    ∃ g' : α → M, BP.tup g' = z ∧ (∀ i, BP.NearM E'' (g' i) (ρ i)) ∧
      (∀ i, g i ∈ BP.pts E₁ → g' i = g i) ∧
      ∀ j : Fin 4 → α, BP.Gen F (ρ ∘ j) → ((g (j 0), g (j 1)), (g (j 2), g (j 3))) ∈ F.I →
        ((g' (j 0), g' (j 1)), (g' (j 2), g' (j 3))) ∈ F.I := by
  -- the point `z` is given by elements of `M`
  have hzM (i) : ∃ m, ∀ l, BP.emb m l = z (i, l) := by
    let j (l : Unit × Fin n) : α × Fin n := (i, l.2)
    have h₂ : ideal BP.E (BP.tup fun _ : Unit => g i) =
        ideal BP.E (BP.tup fun _ : Unit => ρ i) := by
      refine ideal_tup_eq_of_near le_rfl hE (fun _ => hρ i) (fun _ => hg i) ?_
      rw [dim_eq_one, one_mul, Nat.card_unique, range_const]
      exact hρ₁ i
    have h₃ : ideal BP.E (BP.tup fun _ : Unit => ρ i) ≤ ideal BP.E (z ∘ j) := by
      rw [← h₂]
      exact ideal_comp_le (ideal_le_of_le h₁ hid) j
    obtain ⟨t, ht, -⟩ := exists_tup_eq_of_near le_rfl hE'' (t := fun _ : Unit => ρ i)
      (fun _ => hρ' i) (fun l => hz (i, l.2)) h₃
    exact ⟨t (), fun l => congrFun ht ((), l)⟩
  choose g' hg' using hzM
  obtain rfl : BP.tup g' = z := funext fun p => hg' p.1 p.2
  refine ⟨g', rfl, fun i l => hz (i, l), fun i hi => ?_, fun j hj hI => ?_⟩
  · refine BP.injective (funext fun l => ?_)
    have h₂ := hid (show MvPolynomial.X (i, l) - MvPolynomial.C ⟨BP.emb (g i) l, hi l⟩ ∈
      ideal E₁ (BP.tup g) by
        rw [mem_ideal, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
        exact sub_self _)
    rw [mem_ideal, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h₂
    exact sub_eq_zero.1 h₂
  · have h₂ : ideal BP.E (BP.tup (g ∘ j)) = ideal BP.E (BP.tup (ρ ∘ j)) := by
      refine ideal_eq_of_near hE (tup_mem fun i => hρ (j i))
        (fun p => hg (j p.1) p.2) ?_
      rw [range_tup, range_tup]
      exact (rk_quad_le (τ := g ∘ j) hI).trans hj.2
    have hS : L'.IsDefinableSetOver (∅ : Set M) {ω : Fin 4 → M |
        ((ω 0, ω 1), (ω 2, ω 3)) ∈ F.I} := F.definableOver_mem (by fun_prop)
    refine (mem_iff_of_tup_near le_rfl hE'' (t := ρ ∘ j) (t' := g' ∘ j)
      (fun i => hρ' (j i)) (fun i l => hz (j i, l)) ?_ (empty_subset _) hS).2 hj.1
    rw [← h₂]
    exact ideal_comp_le (ideal_le_of_le h₁ hid) fun p : Fin 4 × Fin n => (j p.1, p.2)

/-- **Moving a configuration.** Let `ρ` be a finite family of elements of `M` of rank one, with
coordinates in the fields `E'` and `E''`, which contain the algebraically closed field `E₀`. Let
`g` be a family that is infinitely near to `ρ` over `E'`. Then there is a family `g'` that is
infinitely near to `ρ` over `E''` with the following properties: the members of `g` with coordinates
in `E₀` are not changed; if four members of `ρ` form a generic quadruple and the corresponding
members of `g` form a quadruple of the family of curves, then this is true for `g'`; and the rank of
two members of `g'` over `E''` is not smaller than the rank of the members of `g` over `E₀`. -/
theorem exists_configuration [IsAlgClosed E₀] (h₀ : BP.E ≤ E₀) (hE : E₀ ≤ E') (hE₁ : E₀ ≤ E'')
    (hE'' : #E'' < κ) {α : Type} [Finite α] {ρ g : α → M} (hρ : ∀ i, ρ i ∈ BP.pts E')
    (hρ' : ∀ i, ρ i ∈ BP.pts E'') (hρ₁ : ∀ i, 1 ≤ (fcl K).rk BP.E (BP.crds {ρ i}))
    (hg : ∀ i, BP.NearM E' (g i) (ρ i)) :
    ∃ g' : α → M, (∀ i, BP.NearM E'' (g' i) (ρ i)) ∧ (∀ i, g i ∈ BP.pts E₀ → g' i = g i) ∧
      (∀ j : Fin 4 → α, BP.Gen F (ρ ∘ j) → ((g (j 0), g (j 1)), (g (j 2), g (j 3))) ∈ F.I →
        ((g' (j 0), g' (j 1)), (g' (j 2), g' (j 3))) ∈ F.I) ∧
      ∀ i₁ i₂,
        (fcl K).rk E₀ (BP.crds {g i₁, g i₂}) ≤ (fcl K).rk E'' (BP.crds {g' i₁, g' i₂}) := by
  have hK := isPregeometry_fcl K
  obtain ⟨z, hz, hzid, hzr⟩ := exists_near_generic BP.isMonster.isSaturated BP.aleph0_lt.le
    hE₁ hE'' (tup_mem hρ') (c := ideal E₀ (BP.tup g))
    (ideal_le_of_near hE (tup_mem hρ) fun p => hg p.1 p.2)
  obtain ⟨g', rfl, hg', hc, hinc⟩ := exists_family_of_ideal_le (F := F) h₀ (h₀.trans hE)
    (h₀.trans hE₁) hρ hρ' hρ₁ hg hz hzid.ge
  refine ⟨g', hg', hc, hinc, fun i₁ i₂ => ?_⟩
  · -- the ranks of the two members and of the whole family
    have h₁ := height_ideal_add_rk E₀ (BP.tup g)
    have h₂ : (fcl K).rk E'' (range (BP.tup g')) = (fcl K).rk E₀ (range (BP.tup g')) := by
      rw [rk_eq_of_ideal_eq hzid]
      lift (ideal E₀ (BP.tup g)).height to ℕ using
        Ideal.height_ne_top (Ideal.IsPrime.ne_top inferInstance) with a
      norm_cast at h₁ hzr
      omega
    have h₃ : (fcl K).rk E₀ (BP.crds {g i₁, g i₂}) = (fcl K).rk E₀ (BP.crds {g' i₁, g' i₂}) := by
      let j (l : Fin 2 × Fin n) : α × Fin n := ((![i₁, i₂] : Fin 2 → α) l.1, l.2)
      have h₄ : ideal E₀ (BP.tup g ∘ j) = ideal E₀ (BP.tup g' ∘ j) :=
        le_antisymm (ideal_comp_le hzid.ge j) (ideal_comp_le hzid.le j)
      have h₅ (f : α → M) : range (BP.tup f ∘ j) = BP.crds {f i₁, f i₂} := by
        rw [← Matrix.range_cons_cons_empty (f i₁) (f i₂) ![], ← range_tup]
        congr 1
        funext l
        obtain ⟨i, l⟩ := l
        fin_cases i <;> rfl
      rw [← h₅, ← h₅]
      exact rk_eq_of_ideal_eq h₄
    rw [h₃]
    have hfin := finite_crds (BP := BP) (toFinite {g' i₁, g' i₂})
    have hfin' := finite_range (BP.tup g')
    have hsub : BP.crds {g' i₁, g' i₂} ⊆ range (BP.tup g') := by
      rw [range_tup]
      refine crds_mono ?_
      rintro m (rfl | rfl) <;> exact mem_range_self _
    have h₄ (D : Set K) := hK.rk_union (A := D) hfin hfin'
    rw [union_eq_self_of_subset_left hsub] at h₄
    have h₅ := h₄ E₀
    have h₆ := h₄ E''
    have h₇ := hK.rk_anti hfin' (A := E₀ ∪ BP.crds {g' i₁, g' i₂})
      (B := E'' ∪ BP.crds {g' i₁, g' i₂})
      ((union_subset_union_left _ hE₁).trans ((fcl K).le_closure _))
    omega

end BigPair

end P0021
