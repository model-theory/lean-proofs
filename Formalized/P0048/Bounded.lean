module

public import Formalized.P0048.Defs
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.PrimitiveElement

/-!
# P0048: bounded fields

Let `K` be a perfect bounded field. For every natural number `m` there is a finite Galois extension
`K(κ)` of `K` that contains all elements of degree at most `m` over `K`
(`P0048.IsBounded.exists_primitive`).
-/

@[expose] public section

open Polynomial IntermediateField

universe u

namespace P0048

variable {K : Type u} [Field K]

/-- The splitting field of a polynomial of degree at most `m` has degree at most `m!`. -/
theorem finrank_adjoin_rootSet_le [PerfectField K] {p : K[X]} (hp : Irreducible p) {m : ℕ}
    (hm : p.natDegree ≤ m) :
    Module.finrank K (adjoin K (p.rootSet (AlgebraicClosure K))) ≤ m.factorial := by
  let E := adjoin K (p.rootSet (AlgebraicClosure K))
  have : IsSplittingField K E p := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  rw [(IsSplittingField.algEquiv E p).toLinearEquiv.finrank_eq,
    ← Gal.card_of_separable (PerfectField.separable_of_irreducible hp)]
  have : Fact ((p.map (algebraMap K p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  refine (Nat.card_le_card_of_injective _ (Gal.galActionHom_injective p p.SplittingField)).trans ?_
  rw [Nat.card_perm, Nat.card_coe_set_eq]
  exact Nat.factorial_le ((ncard_rootSet_le p _).trans hm)

/-- **Elements of bounded degree.** Let `K` be a perfect bounded field. For every `m` there is a
finite Galois extension `K(κ)` of `K` that contains all elements of degree at most `m`. -/
theorem IsBounded.exists_primitive [PerfectField K] (hK : IsBounded K) (m : ℕ) :
    ∃ κ : AlgebraicClosure K, IsGalois K K⟮κ⟯ ∧
      ∀ z : AlgebraicClosure K, (minpoly K z).natDegree ≤ m → z ∈ K⟮κ⟯ := by
  let S : Set (IntermediateField K (AlgebraicClosure K)) :=
    ⋃ d ∈ Set.Iic m.factorial, {E | FiniteDimensional K E ∧ IsGalois K E ∧ Module.finrank K E = d}
  have hS : S.Finite := (Set.finite_Iic _).biUnion fun d _ => hK d
  have hS' : ∀ E ∈ S, FiniteDimensional K E ∧ IsGalois K E := by
    intro E hE
    obtain ⟨d, -, h₁, h₂, -⟩ := Set.mem_iUnion₂.1 hE
    exact ⟨h₁, h₂⟩
  have : Finite S := hS
  have h₁ : ∀ E : S, FiniteDimensional K E.1 := fun E => (hS' E E.2).1
  have h₂ : ∀ E : S, Normal K E.1 := fun E => have := (hS' E E.2).2; inferInstance
  let E₀ : IntermediateField K (AlgebraicClosure K) := ⨆ E : S, E.1
  have : FiniteDimensional K E₀ := inferInstance
  have : Normal K E₀ := inferInstance
  have : IsGalois K E₀ := ⟨⟩
  obtain ⟨κ, hκ⟩ := Field.exists_primitive_element K E₀
  have hκ' : K⟮(κ : AlgebraicClosure K)⟯ = E₀ := by
    have := congrArg IntermediateField.lift hκ
    rwa [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] at this
  have hgal : ∀ E : IntermediateField K (AlgebraicClosure K), E = E₀ → IsGalois K E := by
    rintro _ rfl
    exact this
  refine ⟨κ, hgal _ hκ', fun z hz => ?_⟩
  rw [hκ']
  have hint : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  let p := minpoly K z
  let E := adjoin K (p.rootSet (AlgebraicClosure K))
  have hsplit : IsSplittingField K E p := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : Normal K E := Normal.of_isSplittingField p
  have : FiniteDimensional K E := IsSplittingField.finiteDimensional E p
  have hE : E ∈ S := Set.mem_iUnion₂.2 ⟨Module.finrank K E,
    finrank_adjoin_rootSet_le (minpoly.irreducible hint) hz, this, ⟨⟩, rfl⟩
  have h₃ : E ≤ E₀ := le_iSup (fun E : S => E.1) ⟨E, hE⟩
  exact h₃ (subset_adjoin K _ (mem_rootSet.2 ⟨minpoly.ne_zero hint, minpoly.aeval K z⟩))

/-- **Finitely many square classes.** In a perfect bounded field there are finitely many nonzero
elements `d i` such that every element becomes a square if it is multiplied by one of them. -/
theorem IsBounded.exists_isSquare [PerfectField K] (hK : IsBounded K) :
    ∃ (r : ℕ) (d : Fin r → K), (∀ i, d i ≠ 0) ∧ ∀ x, ∃ i, IsSquare (x * d i) := by
  classical
  obtain ⟨κ, hgal, hκ⟩ := hK.exists_primitive 2
  have : FiniteDimensional K K⟮κ⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral κ)
  -- Every element of `K` has a square root in `K(κ)`.
  have hroot : ∀ x : K, ∃ y : K⟮κ⟯, y * y = algebraMap K K⟮κ⟯ x := by
    intro x
    obtain ⟨y, hy⟩ := IsAlgClosed.isSquare (algebraMap K (AlgebraicClosure K) x)
    refine ⟨⟨y, hκ y ?_⟩, Subtype.ext hy.symm⟩
    have h₁ : (X ^ 2 - C x : K[X]) ≠ 0 := X_pow_sub_C_ne_zero two_pos x
    have h₂ : minpoly K y ∣ X ^ 2 - C x := minpoly.dvd K y (by simp [hy, pow_two])
    exact (natDegree_le_of_dvd h₂ h₁).trans (natDegree_X_pow_sub_C x).le
  choose s hs using hroot
  -- The action of the Galois group on the square root determines the class.
  let f (x : {x : K // x ≠ 0}) : (K⟮κ⟯ ≃ₐ[K] K⟮κ⟯) → Prop := fun g => g (s x) = s x
  have hf : ∀ x y, f x = f y → IsSquare ((x : K) * y) := by
    intro x y hxy
    have hsign : ∀ (g : K⟮κ⟯ ≃ₐ[K] K⟮κ⟯) (z : K), g (s z) = s z ∨ g (s z) = -s z := fun g z => by
      refine mul_self_eq_mul_self_iff.1 ?_
      rw [← map_mul, hs, AlgEquiv.commutes]
    have hfix : ∀ g : K⟮κ⟯ ≃ₐ[K] K⟮κ⟯, g (s x * s y) = s x * s y := by
      intro g
      have h₁ : g (s x) = s x ↔ g (s y) = s y := iff_of_eq (congrFun hxy g)
      rw [map_mul]
      rcases hsign g x with hx | hx
      · rw [hx, h₁.1 hx]
      · by_cases hx' : g (s x) = s x
        · rw [hx', h₁.1 hx']
        · rw [hx, (hsign g y).resolve_left fun h => hx' (h₁.2 h), neg_mul_neg]
    obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) _).2 hfix
    refine ⟨z, (algebraMap K K⟮κ⟯).injective ?_⟩
    rw [map_mul, map_mul, hz, ← hs, ← hs]
    ring
  have hfin : Finite (Set.range f) := inferInstance
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range f)
  have hd : ∀ x y, f y = f x → IsSquare ((x : K) * y) := fun x y h => hf x y h.symm
  refine ⟨r, fun i => ((e.symm i).2.choose : K), fun i => (e.symm i).2.choose.2, fun x => ?_⟩
  have key : ∀ x' : {x : K // x ≠ 0}, ∃ i, IsSquare ((x' : K) * (e.symm i).2.choose) := fun x' =>
    ⟨e ⟨f x', x', rfl⟩, hd _ _ ((e.symm _).2.choose_spec.trans
      (congrArg Subtype.val (e.symm_apply_apply _)))⟩
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨i, -⟩ := key ⟨1, one_ne_zero⟩
    exact ⟨i, by rw [zero_mul]; exact IsSquare.zero⟩
  · exact key ⟨x, hx⟩

end P0048
