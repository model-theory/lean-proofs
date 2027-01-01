module

public import Formalized.Common.PeanoMathlib.Extension
public import Formalized.Common.PeanoMathlib.LoftyDefs
public import Formalized.Common.PeanoMathlib.Saturation
public import Formalized.P0028
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Computability.RE
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Lofty models of Peano arithmetic without recursively saturated simple extensions

The statements are explained in `P0028/Challenge.lean`. The proof is in the files of
`Formalized/P0028`, and it begins with a description in `Formalized/P0028.lean`. There the theorems
are about the notions of the library Foundation. The files in `Formalized/Common/PeanoMathlib` and
the first theorems below show that they agree with the notions of `P0028/Challenge.lean`. These
files also contain the definitions of the language, of the models, and of recursively saturated and
lofty models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0028

/-- A set has `e` elements in the sense of the statements if and only if it has `e` elements in the
sense of the library. -/
theorem hasCard_iff {M : Type} [PA.Model M] (R : Set M) (e : M) : PA.HasCard R e ↔ HasCard R e := by
  refine exists_congr fun f => and_congr_left fun _ => ?_
  rw [PA.definable₂_iff]
  constructor
  · intro h
    refine (h.retraction ![1, 0]).of_iff fun v => ?_
    exact eq_comm
  · intro h
    refine (h.retraction ![1, 0]).of_iff fun v => ?_
    exact eq_comm

/-- The model is `e`-lofty in the sense of the statements if and only if it is `e`-lofty in the
sense of the library. -/
theorem isLofty_iff {M : Type} [PA.Model M] (e : M) : PA.IsLofty e ↔ IsLofty e := by
  classical
  constructor
  · intro h m p a hp hfin
    obtain ⟨q, hq, hqp, hpq⟩ := PA.exists_computable_type M hp
    choose! F hF hFe using hqp
    choose! G hG hGe using hpq
    obtain ⟨R, hR, hRq⟩ := h m a q hq fun s hs => by
      obtain ⟨x, hx⟩ := hfin (s.image F) fun φ hφ => by
        obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hφ
        exact hF χ (hs hχ)
      refine ⟨x 0, fun χ hχ => (hFe χ (hs hχ) a _).mpr ?_⟩
      rw [← Matrix.fun_eq_vec_one (v := x)]
      exact hx _ (Finset.mem_image_of_mem F hχ)
    refine ⟨R, (hasCard_iff R e).mp hR, fun s hs => ?_⟩
    obtain ⟨x, hxR, hx⟩ := hRq (s.image G) fun χ hχ => by
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hχ
      exact hG φ (hs hφ)
    exact ⟨x, hxR, fun φ hφ => (hGe φ (hs hφ) a _).mp (hx _ (Finset.mem_image_of_mem G hφ))⟩
  · intro h m a q hq hfin
    obtain ⟨p, hp, hpq, hqp⟩ := PA.exists_isRecursive_type M hq
    choose! F hF hFe using hpq
    choose! G hG hGe using hqp
    obtain ⟨R, hR, hRp⟩ := h m p a hp fun s hs => by
      obtain ⟨x, hx⟩ := hfin (s.image F) fun χ hχ => by
        obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hχ
        exact hF φ (hs hφ)
      exact ⟨![x], fun φ hφ => (hFe φ (hs hφ) a _).mp (hx _ (Finset.mem_image_of_mem F hφ))⟩
    refine ⟨R, (hasCard_iff R e).mpr hR, fun s hs => ?_⟩
    obtain ⟨x, hxR, hx⟩ := hRp (s.image G) fun φ hφ => by
      obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hφ
      exact hG χ (hs hχ)
    exact ⟨x, hxR, fun χ hχ => (hGe χ (hs hχ) a _).mpr (hx _ (Finset.mem_image_of_mem G hχ))⟩

/-- An extension that is simple in the sense of the statements is simple in the sense of the
library, where the elementary submodels are given by elementary maps. -/
theorem isSimpleExtension {M N : Type} [PA.Model M] [PA.Model N] (j : M ↪ₑ[PA.lang] N)
    (hj : PA.IsSimpleExtension j) : IsSimpleExtension j := by
  refine ⟨PA.eval_map j, ?_⟩
  obtain ⟨w, hw⟩ := hj
  refine ⟨w, fun A _ i hi h hwi => ?_⟩
  have e : (PA.elementaryRange i hi : Set N) = Set.range i := PA.coe_elementaryRange i hi
  exact Set.range_eq_univ.mp (e.symm.trans (hw (PA.elementaryRange i hi) (h.trans e.ge)
    (by rw [← SetLike.mem_coe, e]; exact hwi)))

/-- An `ω₁`-like model has an element that is larger than all natural numbers. -/
theorem exists_large {M : Type} [PA.Model M] (hM : PA.IsOmegaOneLike M) :
    ∃ e : M, ∀ n : ℕ, (n : M) < e := by
  have := PA.models_peano M
  obtain ⟨e, he⟩ := IsOmegaOneLike.exists_isNonstandardElement (M := M) hM
  exact ⟨e, (PA.isNonstandardElement_iff e).mp he⟩

/-- **The main theorem.** For every model `K` of Peano arithmetic there is an `ω₁`-like model `M`
that satisfies the same sentences and has the following properties. It is `e`-lofty for every
nonstandard element `e`. It is not recursively saturated. And no simple elementary extension `N` of
`M` is recursively saturated. -/
theorem exists_omegaOneLike (K : Type) [PA.Model K] :
    ∃ (M : Type) (_ : PA.Model M), (K ≅[PA.lang] M) ∧ PA.IsOmegaOneLike M ∧
      (∀ e : M, (∀ n : ℕ, (n : M) < e) → PA.IsLofty e) ∧ ¬ PA.IsRecursivelySaturated M ∧
      ∀ (N : Type) [PA.Model N] (j : M ↪ₑ[PA.lang] N), PA.IsSimpleExtension j →
        ¬ PA.IsRecursivelySaturated N := by
  obtain ⟨T, _, _, _, hT⟩ := PA.exists_theory K
  obtain ⟨M, _, _, hM, ho, hl, -, hs, h⟩ := main T
  let := PA.modelOfPeano M
  refine ⟨M, inferInstance, hT M hM, ho, fun e he => (isLofty_iff e).mpr (hl e
    ((PA.isNonstandardElement_iff e).mpr he)), fun hs' => hs ((PA.isRecursivelySaturated_iff M).mp
      hs'), fun N _ j hj hN => ?_⟩
  exact h N j (isSimpleExtension j hj) ((PA.isRecursivelySaturated_iff N).mp hN)

/-- **The answer to the question of Kaufmann and Schmerl is no.** There is a nonstandard lofty model
`M` of Peano arithmetic that has no recursively saturated simple elementary extension. -/
theorem exists_isLofty_forall_not_isRecursivelySaturated :
    ∃ (M : Type) (_ : PA.Model M), PA.IsNonstandard M ∧ (∃ e : M, PA.IsLofty e) ∧
      ¬ ∃ (N : Type) (_ : PA.Model N) (j : M ↪ₑ[PA.lang] N), PA.IsSimpleExtension j ∧
        PA.IsRecursivelySaturated N := by
  have : PA.Model ℕ := PA.modelOfPeano ℕ
  obtain ⟨M, m, -, ho, hl, -, h⟩ := exists_omegaOneLike ℕ
  obtain ⟨e, he⟩ := exists_large ho
  exact ⟨M, m, ⟨e, he⟩, ⟨e, hl e he⟩, fun ⟨N, _, j, hj, hN⟩ => h N j hj hN⟩

/-- **The answer to the question of Kossak and Schmerl is yes.** There is an `ω₁`-like lofty model
of Peano arithmetic that is not recursively saturated. -/
theorem exists_isOmegaOneLike_isLofty_not_isRecursivelySaturated :
    ∃ (M : Type) (_ : PA.Model M), PA.IsOmegaOneLike M ∧ (∃ e : M, PA.IsLofty e) ∧
      ¬ PA.IsRecursivelySaturated M := by
  have : PA.Model ℕ := PA.modelOfPeano ℕ
  obtain ⟨M, m, -, ho, hl, hs, -⟩ := exists_omegaOneLike ℕ
  obtain ⟨e, he⟩ := exists_large ho
  exact ⟨M, m, ho, ⟨e, hl e he⟩, hs⟩

/-- **Some nonstandard models are not lofty.** There is a nonstandard model `M` of Peano arithmetic
that is not `e`-lofty for any `e`. -/
theorem exists_isNonstandard_forall_not_isLofty :
    ∃ (M : Type) (_ : PA.Model M), PA.IsNonstandard M ∧ ∀ e : M, ¬ PA.IsLofty e := by
  obtain ⟨M, _, _, ⟨a, ha⟩, h⟩ := exists_not_isLofty
  let := PA.modelOfPeano M
  exact ⟨M, inferInstance, ⟨a, (PA.isNonstandardElement_iff a).mp ha⟩, fun e he => h e
    ((isLofty_iff e).mp he)⟩

end P0028
