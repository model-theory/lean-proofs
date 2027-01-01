module

public import Formalized.Common.LaurentSeries
public import Formalized.P0089.All.Large
public import Formalized.P0089.FieldLanguage
public import Mathlib.FieldTheory.Perfect
import Formalized.P0089.All.Expansion
import Formalized.P0089.All.HahnClosed
import Formalized.P0089.All.Ultrapower
import Formalized.P0089.Descent
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# P0089: an element outside the valuation ring

Let `k` be a large field, and let `Φ(x)` be a formula without parameters that is obtained by
finitely many conjunctions and disjunctions from formulas `∃ y, θ(x, y)`, where each `θ` is a
quantifier-free formula of the language of fields. We show: if `Φ` is true in `k` at all elements of
`k`, then it is true in `k((t))` at some element outside `k[[t]]` (`P0089.exists_notMem_realize`).
This is the main step of the proof of Theorem 1.3 of the paper on P0089.

Let `F` be a perfect subfield of `k` that is relatively algebraically closed in `k`. In the
application, `F` consists of the elements of `k` that are algebraic over the prime field. Let `L` be
the field of all series in `F⟦ℚ⟧` that are algebraic over `F(s)`.

1. Every finitely generated `F`-subalgebra of `L` embeds into `F((t))`, and hence into `k((t))`. So
   it has a homomorphism to `k` over `F`, because `k` is large. Therefore `L` embeds into an
   ultrapower `K` of `k`.
2. Since `Φ` is true in `k` at all elements of `k`, it is true in `K` at `s⁻¹`.
3. The field `F` is relatively algebraically closed in `K`, and hence so is `L`. It follows that `Φ`
   is true in `L` at `s⁻¹` (`P0089.IsOneQuantifierComb.realize_of_algebraMap`).
4. Only finitely many witnesses are needed (`P0089.IsOneQuantifierComb.exists_finite`). So `Φ` is
   true at `s⁻¹` in a finite extension `E` of `F(s)` in `L`.
5. There is an embedding of `E` into `F((t))`, and hence into `k((t))`, that maps `s⁻¹` to an
   element outside `k[[t]]`. Since homomorphisms of fields preserve `Φ`, it is true at this element.
-/

@[expose] public section

open FirstOrder
open scoped HahnSeries LaurentSeries

namespace P0089

/-! ### Formulas with one quantifier and homomorphisms of fields -/

namespace IsOneQuantifierComb

variable {Φ : fieldLanguage.Formula (Fin 1)} {N M : Type*} [Field N] [Field M]

/-- Homomorphisms of fields preserve the formulas that are obtained by conjunctions and disjunctions
from formulas with one existential quantifier. -/
theorem realize_ringHom (hΦ : IsOneQuantifierComb Φ) (i : N →+* M) {a : N}
    (h : Φ.Realize fun _ => a) : Φ.Realize fun _ => i a := by
  induction hΦ with
  | ex hθ =>
    rw [realize_ex_iff] at h ⊢
    obtain ⟨y, hy⟩ := h
    exact ⟨i y, (realize_comp_ringHom i hθ (fun _ => a) fun _ => y).2 hy⟩
  | inf _ _ ih₁ ih₂ =>
    rw [Language.Formula.realize_inf] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sup _ _ ih₁ ih₂ =>
    rw [Language.Formula.realize_sup] at h ⊢
    exact h.imp ih₁ ih₂

/-- **Descent.** Let `N` be an infinite subfield of `M` such that every element of `M` that is
algebraic over `N` belongs to `N`. If such a formula is true in `M` at an element of `N`, then it is
true in `N`. -/
theorem realize_of_algebraMap [Algebra N M] [Infinite N]
    (hN : ∀ b : M, IsAlgebraic N b → b ∈ Set.range (algebraMap N M)) (hΦ : IsOneQuantifierComb Φ)
    {a : N} (h : Φ.Realize fun _ => algebraMap N M a) : Φ.Realize fun _ => a := by
  induction hΦ with
  | ex hθ =>
    rw [realize_ex_iff] at h ⊢
    exact exists_realize_of_algebraMap hN hθ (fun _ => a) h
  | inf _ _ ih₁ ih₂ =>
    rw [Language.Formula.realize_inf] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | sup _ _ ih₁ ih₂ =>
    rw [Language.Formula.realize_sup] at h ⊢
    exact h.imp ih₁ ih₂

/-- **Finitely many witnesses.** If such a formula is true in `N` at `a`, then there is a finite set
`T` of elements of `N` such that the formula is true at `a` in all fields that contain `a` and `T`.
Here the fields are subfields of an extension field `M` of `N`. -/
theorem exists_finite (hΦ : IsOneQuantifierComb Φ) (i : N →+* M) {a : N}
    (h : Φ.Realize fun _ => a) :
    ∃ T : Set N, T.Finite ∧ ∀ (E : Subfield M) (ha : i a ∈ E), i '' T ⊆ E →
      Φ.Realize fun _ => (⟨i a, ha⟩ : E) := by
  induction hΦ with
  | ex hθ =>
    rw [realize_ex_iff] at h
    obtain ⟨y, hy⟩ := h
    refine ⟨{y}, Set.finite_singleton y, fun E ha hE => (realize_ex_iff _ _).2
      ⟨⟨i y, hE ⟨y, rfl, rfl⟩⟩, ?_⟩⟩
    exact (realize_comp_ringHom E.subtype hθ (fun _ => ⟨i a, ha⟩) fun _ => ⟨i y, _⟩).1
      ((realize_comp_ringHom i hθ (fun _ => a) fun _ => y).2 hy)
  | inf _ _ ih₁ ih₂ =>
    rw [Language.Formula.realize_inf] at h
    obtain ⟨T₁, hT₁, h₁⟩ := ih₁ h.1
    obtain ⟨T₂, hT₂, h₂⟩ := ih₂ h.2
    refine ⟨T₁ ∪ T₂, hT₁.union hT₂, fun E ha hE => ?_⟩
    rw [Set.image_union, Set.union_subset_iff] at hE
    exact Language.Formula.realize_inf.2 ⟨h₁ E ha hE.1, h₂ E ha hE.2⟩
  | sup _ _ ih₁ ih₂ =>
    rw [Language.Formula.realize_sup] at h
    obtain h | h := h
    · obtain ⟨T, hT, h'⟩ := ih₁ h
      exact ⟨T, hT, fun E ha hE => Language.Formula.realize_sup.2 (.inl (h' E ha hE))⟩
    · obtain ⟨T, hT, h'⟩ := ih₂ h
      exact ⟨T, hT, fun E ha hE => Language.Formula.realize_sup.2 (.inr (h' E ha hE))⟩

end IsOneQuantifierComb

/-! ### An element outside the valuation ring -/

/-- An element of `k((t))` lies in `k[[t]]` if its coefficients at negative exponents are zero. -/
theorem mem_powerSeriesRing_iff_coeff {k : Type*} [Field k] {f : k⸨X⸩} :
    f ∈ LaurentSeries.powerSeriesRing k ↔ ∀ n < 0, f.coeff n = 0 := by
  have h := LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := 0) (f := f)
  rwa [neg_zero, WithZero.exp_zero] at h

section Main

-- the coefficientwise algebra structure on the series, and not the one that comes from power series
attribute [-instance] HahnSeries.powerSeriesAlgebra

variable {F k : Type*} [Field F] [PerfectField F] [Field k] [Algebra F k]
  {Φ : fieldLanguage.Formula (Fin 1)}

open IntermediateField in
/-- Let `k` be a large field, and let `F` be a perfect subfield of `k` such that every element of
`k` that is algebraic over `F` belongs to `F`. Let `Φ(x)` be a formula that is obtained by finitely
many conjunctions and disjunctions from formulas with one existential quantifier. If `Φ` is true in
`k` at all elements of `k`, then `Φ` is true in `k((t))` at some element outside `k[[t]]`. -/
theorem exists_notMem_realize (hF : ∀ x : k, IsAlgebraic F x → x ∈ Set.range (algebraMap F k))
    (hk : IsLarge k) (hΦ : IsOneQuantifierComb Φ) (h : ∀ a : k, Φ.Realize fun _ => a) :
    ∃ x : k⸨X⸩, x ∉ LaurentSeries.powerSeriesRing k ∧ Φ.Realize fun _ => x := by
  -- the field `L` of all series in `F⟦ℚ⟧` that are algebraic over `F(s)`
  let L : IntermediateField F F⟦ℚ⟧ :=
    (algebraicClosure F⟮seriesVar F⟯ F⟦ℚ⟧).restrictScalars F
  have hL (y : F⟦ℚ⟧) : y ∈ L ↔ IsAlgebraic F⟮seriesVar F⟯ y := mem_algebraicClosure_iff
  have hL' (y : F⟦ℚ⟧) (hy : IsAlgebraic L y) : y ∈ Set.range (algebraMap L F⟦ℚ⟧) := by
    have h1 : IsAlgebraic (algebraicClosure F⟮seriesVar F⟯ F⟦ℚ⟧) y := hy
    exact ⟨⟨y, (hL y).2 (h1.restrictScalars F⟮seriesVar F⟯)⟩, rfl⟩
  have hsL : seriesVar F ∈ L := (hL _).2
    (isAlgebraic_algebraMap (⟨seriesVar F, mem_adjoin_simple_self F _⟩ : F⟮seriesVar F⟯))
  -- it has a homomorphism to an ultrapower `K` of `k`
  have h1 (S : Finset L) : Nonempty (Algebra.adjoin F (S : Set L) →ₐ[F] k) := by
    obtain ⟨E, ι, hE, hι, -⟩ := exists_ringHom_of_finite
      (S.finite_toSet.image (Subtype.val : L → F⟦ℚ⟧)) (by
        rintro _ ⟨y, -, rfl⟩
        exact (hL _).1 y.2)
    have h2 : Algebra.adjoin F (S : Set L) ≤ E.toSubalgebra.comap L.val :=
      Algebra.adjoin_le fun y hy => hE ⟨y, hy, rfl⟩
    let κ : Algebra.adjoin F (S : Set L) →ₐ[F] E :=
      (L.val.comp (Subalgebra.val _)).codRestrict E.toSubalgebra fun y => h2 y.2
    have := Algebra.FiniteType.adjoin_of_finite (R := F) S.finite_toSet
    refine hk.nonempty_algHom
      ((HahnSeries.mapRingHom (algebraMap F k)).comp (ι.comp κ.toRingHom)) fun c => ?_
    have h3 : κ (algebraMap F _ c) = algebraMap F E c := κ.commutes c
    change HahnSeries.mapRingHom (algebraMap F k) (ι (κ (algebraMap F _ c))) = _
    rw [h3, hι]
    exact HahnSeries.mapRingHom_single (algebraMap F k) 0 c
  obtain ⟨D, ⟨ψ⟩⟩ := exists_algHom_germ h1
  let K := (D : Filter (Finset L)).Germ k
  let : Algebra L K := ψ.toRingHom.toAlgebra
  have : IsScalarTower F L K := .of_algebraMap_eq fun c => (ψ.commutes c).symm
  have hLK (x : K) (hx : IsAlgebraic L x) : x ∈ Set.range (algebraMap L K) :=
    mem_range_algebraMap_of_isAlgebraic hL' (mem_range_algebraMap_germ hF D) hx
  have : Infinite L := by
    refine Infinite.of_injective (fun n : ℕ => (⟨seriesVar F, hsL⟩ : L) ^ n) fun n m hnm => ?_
    have h2 : seriesVar F ^ n = seriesVar F ^ m := congrArg Subtype.val hnm
    have h3 := congrArg HahnSeries.order h2
    rw [HahnSeries.order_pow, HahnSeries.order_pow, order_seriesVar] at h3
    simpa using h3
  -- the formula is true at `s⁻¹` in `K`, hence in `L`
  let a : L := ⟨(seriesVar F)⁻¹, L.inv_mem hsL⟩
  have h2 : Φ.Realize fun _ => algebraMap L K a := by
    obtain ⟨f, hf⟩ : ∃ f : Finset L → k, (f : K) = algebraMap L K a :=
      Filter.Germ.inductionOn (algebraMap L K a) fun f => ⟨f, rfl⟩
    rw [← hf]
    exact hΦ.realize_germ (.of_forall fun _ => h _)
  have h3 : Φ.Realize fun _ => a := hΦ.realize_of_algebraMap hLK h2
  -- and in a finite extension of `F(s)`, which embeds into `F((t))`
  obtain ⟨T, hT, hT'⟩ := hΦ.exists_finite (algebraMap L F⟦ℚ⟧) h3
  obtain ⟨E, ι, hE, -, hs, hs'⟩ := exists_ringHom_of_finite (hT.image (algebraMap L F⟦ℚ⟧)) (by
    rintro _ ⟨y, -, rfl⟩
    exact (hL _).1 y.2)
  have h4 := hT' E.toSubfield hs hE
  refine ⟨HahnSeries.mapRingHom (algebraMap F k) (ι ⟨(seriesVar F)⁻¹, hs⟩), fun hx => hs' ?_,
    hΦ.realize_ringHom _ (hΦ.realize_ringHom ι h4)⟩
  rw [mem_powerSeriesRing_iff_coeff] at hx ⊢
  intro n hn
  have h5 := hx n hn
  rwa [HahnSeries.coeff_mapRingHom, map_eq_zero] at h5

end Main

end P0089
