module

public import Formalized.P0048.ElementaryExtension
public import Formalized.P0048.Hypersurface
public import Formalized.P0048.Models
public import TauCeti.Algebra.Order.Ring.Ordering.Space
import Formalized.P0048.Bounded
import Formalized.P0048.ModelComplete

/-!
# P0048: a shift that preserves the orders leads to a contradiction

Let `K` be a bounded pseudo real closed field of characteristic zero. We add constants for the
elements of `K` to the language of rings. Then the models of the complete theory are the elementary
extensions of `K`, and the theory is model complete (`Formalized.P0048.ModelComplete`).

Let `U` be a model, `N` an elementary submodel, `σ` an automorphism of `N`, and let `c j`, for the
integers `j`, be tuples in `N` such that `σ (c j) = c (j + 1)`. Let `φ(x; y)` be a formula with one
variable `x`, and suppose that some element `a` of `U` satisfies `φ(x; c 0)`, but no element
satisfies `k` of the formulas `φ(x; c j)`. We show that `σ` cannot respect `a` in the following
sense: the formula `x = z` and, for every order, the formula that says that the polynomial with the
coefficients `z` is nonnegative at `x`, have the same truth value for `a` and a tuple in `N` as for
`a` and the image of this tuple under `σ` (`P0048.false_of_shift`). This is used for the theorem
that the theory is NTP₂ and for the computation of the burden.

The algebraic part of the argument is the statement `P0048.HasShifts`, which is proved in
`Formalized.P0048.KeyProposition`.

**The proof.**

1. Suppose that `a` belongs to `N`. Then `σ a = a` by the assumption on the formula `x = z`, and `a`
   satisfies all formulas `φ(x; c j)` with `j ≥ 0`, a contradiction.
2. Suppose that `a` does not belong to `N`. By assumption `σ` preserves the signs of the polynomials
   over `N` at `a`, for all orders of `U`. By the algebraic statement there are an element `x₀` of
   `N`, numbers `j 0 < … < j (k - 1)` and homomorphisms over `K` from a large finitely generated
   subalgebra of `U` to `N` that map `a` to `x₀` and `c 0` to `c (j r)`. Since the theory is model
   complete, these homomorphisms preserve the formula `φ`. So `x₀` satisfies `k` of the formulas
   `φ(x; c j)`, a contradiction.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Polynomial TauCeti

universe u

namespace P0048

/-- The algebraic statement from which the theorem follows. Let `N ⊆ U` be elementary extensions of
`K`, let `σ` be an automorphism of `N` over `K`, and let `a` be an element of `U` outside of `N`,
such that `σ` preserves the signs of the polynomials over `N` at `a`, for all orders of `U`. Then
for every `k` and every finitely generated subalgebra of `U` there are numbers
`j 0 < … < j (k - 1)` and homomorphisms `g 0, …, g (k - 1)` over `K` from this subalgebra to `N`
that map `a` to the same element `x₀`, such that `g r` agrees with the power `σ ^ j r` on the
elements of `N`. -/
def HasShifts (K : Type u) [Field K] : Prop :=
  ∀ {N U : Type u} [Field N] [Field U] [Algebra K N] [Algebra K U] [Algebra N U]
    [IsScalarTower K N U], IsElementaryExtension K N → IsElementaryExtension K U →
    ∀ (σ : N ≃ₐ[K] N) {a : U}, a ∉ Set.range (algebraMap N U) →
      (∀ (Q : OrderingSpace U) (f : N[X]), aeval a f ∈ Q.cone →
        aeval a (f.map (σ : N →+* N)) ∈ Q.cone) →
      ∀ (S : Finset U) (k : ℕ), ∃ (j : Fin k → ℕ) (x₀ : N)
        (g : Fin k → (Algebra.adjoin K (S : Set U) →ₐ[K] N)), StrictMono j ∧
          (∀ r (h : a ∈ Algebra.adjoin K (S : Set U)), g r ⟨a, h⟩ = x₀) ∧
          ∀ r (y : N) (h : algebraMap N U y ∈ Algebra.adjoin K (S : Set U)),
            g r ⟨algebraMap N U y, h⟩ = (σ ^ j r) y

/-- The formula `ψ(x; z)` says that the polynomial with the coefficients `z` is nonnegative at `x`
for the order `P` of `K`, or rather for every order of a model that extends `P`. -/
def IsOrderFormula {K : Type u} [Field K] (P : OrderingSpace K) {e : ℕ}
    (ψ : Language.ring[[K]].Formula (Fin 1 ⊕ Fin e)) : Prop :=
  ∀ (M : Type u) [Field M] [Algebra K M] [Language.ring[[K]].Structure M] [IsFieldStructure K M],
    IsElementaryExtension K M → ∀ Q : OrderingSpace M,
      OrderingSpace.comap (algebraMap K M) Q = P → ∀ (x : Fin 1 → M) (z : Fin e → M),
        ψ.Realize (Sum.elim x z) ↔ (polyOf z).eval (x 0) ∈ Q.cone

/-- The formula `ψ(x; z)` says that `x = z`. -/
def IsEqualityFormula {K : Type u} (ψ : Language.ring[[K]].Formula (Fin 1 ⊕ Fin 1)) : Prop :=
  ∀ (M : Type u) [Language.ring[[K]].Structure M] (x z : Fin 1 → M),
    ψ.Realize (Sum.elim x z) ↔ x 0 = z 0

/-- **A shift that preserves the orders leads to a contradiction.** See the explanations at the
beginning of the file. -/
theorem false_of_shift {K : Type u} [Field K] [CharZero K] [CompatibleRing K] (hK : IsPRC K)
    (hb : IsBounded K) (hkey : HasShifts K) {m : ℕ}
    {φ : Language.ring[[K]].Formula (Fin 1 ⊕ Fin m)} {U : Type u} [Language.ring[[K]].Structure U]
    [U ⊨ Language.ring[[K]].completeTheory K] {N : Language.ring[[K]].ElementarySubstructure U}
    {σ : N ≃[Language.ring[[K]]] N} {c : ℤ → Fin m → N} {a : Fin 1 → U} {k : ℕ}
    (hσc : ∀ j y, σ (c j y) = c (j + 1) y) (hφa : φ.Realize (Sum.elim a fun y => (c 0 y : U)))
    (hk : ∀ s : Finset ℤ, s.card = k →
      ¬ ∃ x : Fin 1 → U, ∀ j ∈ s, φ.Realize (Sum.elim x fun y => (c j y : U)))
    (heq : ∃ ψ : Language.ring[[K]].Formula (Fin 1 ⊕ Fin 1), IsEqualityFormula ψ ∧
      ∀ w : Fin 1 → N, (ψ.Realize (Sum.elim a fun z => (w z : U)) ↔
        ψ.Realize (Sum.elim a fun z => (σ (w z) : U))))
    (hord : ∀ (P : OrderingSpace K) (e : ℕ),
      ∃ ψ : Language.ring[[K]].Formula (Fin 1 ⊕ Fin e), IsOrderFormula P ψ ∧
        ∀ w : Fin e → N, (ψ.Realize (Sum.elim a fun z => (w z : U)) ↔
          ψ.Realize (Sum.elim a fun z => (σ (w z) : U)))) : False := by
  -- the models are elementary extensions of the field `K`
  have : N ⊨ Language.ring[[K]].completeTheory K := inferInstance
  obtain ⟨_, _, hU, hKU⟩ := exists_isFieldStructure K U
  obtain ⟨_, _, hN, hKN⟩ := exists_isFieldStructure K N
  obtain ⟨i, hi⟩ := exists_algHom_eq_embedding (K := K) N.subtype.toEmbedding
  obtain ⟨s, hs⟩ := exists_algHom_eq_embedding (K := K) σ.toEmbedding
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K N U := .of_algebraMap_eq fun x => (i.commutes x).symm
  have hiU (y : N) : algebraMap N U y = y := hi y
  let σ' : N ≃ₐ[K] N := .ofBijective s ⟨fun x y h => σ.injective (by
    rw [hs, hs] at h
    exact h), fun y => ⟨σ.symm y, (hs _).trans (σ.apply_symm_apply y)⟩⟩
  have hσ' (y : N) : σ' y = σ y := hs y
  have hpow (n : ℕ) (y : Fin m) : (σ' ^ n) (c 0 y) = c n y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, hσ', hσc]
      push_cast
      rfl
  -- it is enough to find a common solution in `N` of `k` of the formulas `φ(x; c n)`
  have helim (x : N) (z : ℤ) : (N.subtype ∘ Sum.elim (fun _ : Fin 1 => x) (c z) : _ → U) =
      Sum.elim (fun _ => (x : U)) fun y => (c z y : U) := by
    funext w
    rcases w with w | w <;> rfl
  have hcontra (x₀ : N) (j : Fin k → ℕ) (hj : StrictMono j)
      (h : ∀ r, φ.Realize (Sum.elim (fun _ => x₀) (c (j r)))) : False := by
    refine hk (Finset.univ.map ⟨fun r => (j r : ℤ), fun r r' h => hj.injective (by simpa using h)⟩)
      (by simp) ⟨fun _ => (x₀ : U), fun z hz => ?_⟩
    obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 hz
    have := (N.subtype.map_formula φ (Sum.elim (fun _ => x₀) (c (j r)))).2 (h r)
    rwa [helim] at this
  by_cases ha : a 0 ∈ Set.range (algebraMap N U)
  · -- the solution `a` belongs to `N`, and then `σ` fixes it
    obtain ⟨y₀, hy₀⟩ := ha
    obtain ⟨ψ, hψ', hσψ⟩ := heq
    have h₁ := (hψ' U a fun _ => (σ y₀ : U)).1 ((hσψ fun _ => y₀).1
      ((hψ' U a fun _ => (y₀ : U)).2 (hy₀.symm.trans (hiU y₀))))
    have hσy : σ y₀ = y₀ := Subtype.ext (h₁.symm.trans (hy₀.symm.trans (hiU y₀)))
    have h₀ : φ.Realize (Sum.elim (fun _ => y₀) (c 0)) := by
      refine (N.subtype.map_formula φ _).1 ?_
      rw [helim]
      have : a = fun _ => (y₀ : U) := funext fun w => by
        rw [Subsingleton.elim w 0, ← hy₀, hiU]
      rwa [this] at hφa
    have hall (n : ℕ) : φ.Realize (Sum.elim (fun _ => y₀) (c n)) := by
      induction n with
      | zero => exact h₀
      | succ n ih =>
        have h₂ := (StrongHomClass.realize_formula σ φ).2 ih
        have h₃ : (σ ∘ Sum.elim (fun _ : Fin 1 => y₀) (c n) : _ → N) =
            Sum.elim (fun _ => y₀) (c (n + 1 : ℕ)) := by
          funext w
          rcases w with w | w
          · exact hσy
          · exact (hσc n w).trans (by push_cast; rfl)
        rwa [h₃] at h₂
    exact hcontra y₀ (fun r => r) (fun _ _ h => h) fun r => hall r
  · -- `σ` preserves the signs of polynomials at `a`
    have hshift (Q : OrderingSpace U) (f : N[X]) (hf : aeval (a 0) f ∈ Q.cone) :
        aeval (a 0) (f.map (σ' : N →+* N)) ∈ Q.cone := by
      let e := f.natDegree + 1
      obtain ⟨ψ, hψ', hσψ⟩ := hord (OrderingSpace.comap (algebraMap K U) Q) e
      let y (l : Fin e) : N := f.coeff l
      have hfy : f = polyOf y := eq_polyOf (degree_le_natDegree.trans_lt (by
        exact_mod_cast Nat.lt_succ_self _))
      have key (w : Fin e → N) : ψ.Realize (Sum.elim a fun z => (w z : U)) ↔
          aeval (a 0) (polyOf w) ∈ Q.cone := by
        rw [hψ' U hKU Q rfl, aeval_def, ← eval_map, map_polyOf]
        simp only [hiU]
      have h₁ := (hσψ y).1 ((key y).2 (hfy ▸ hf))
      have h₂ := (key fun z => σ (y z)).1 h₁
      have h₃ : f.map (σ' : N →+* N) = polyOf fun z => σ (y z) := by
        conv_lhs => rw [hfy]
        rw [map_polyOf]
        exact congrArg polyOf (funext fun z => hσ' _)
      rwa [h₃]
    -- a finitely generated subalgebra such that its homomorphisms preserve the formula
    obtain ⟨S, hS⟩ := exists_finset_realize hK.hasHypersurfacePoints hb hφa
    classical
    let S' : Finset U := S ∪ ({a 0} ∪ Finset.univ.image fun y => algebraMap N U (c 0 y))
    have hS' : ((S' : Finset U) : Set U) ⊆ Algebra.adjoin K (S' : Set U) := Algebra.subset_adjoin
    have hS₀ : (S : Set U) ⊆ Algebra.adjoin K (S' : Set U) := fun z hz =>
      hS' (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hz)))
    have haS (w : Fin 1) : a w ∈ Algebra.adjoin K (S' : Set U) :=
      hS' (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_union_left _ (by
        rw [Subsingleton.elim w 0]
        exact Finset.mem_singleton_self _))))
    have hcS (y : Fin m) : algebraMap N U (c 0 y) ∈ Algebra.adjoin K (S' : Set U) :=
      hS' (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ y)))))
    obtain ⟨j, x₀, g, hj, hgx, hgy⟩ := hkey hKN hKU σ' ha hshift S' k
    refine hcontra x₀ j hj fun r => ?_
    have h₁ := hS _ hS₀ (Sum.elim (fun w => ⟨a w, haS w⟩) fun y => ⟨_, hcS y⟩) (by
      rintro (w | w)
      · rfl
      · exact hiU _) N (g r)
    have h₂ : (fun w => g r (Sum.elim (fun w => ⟨a w, haS w⟩) (fun y => ⟨_, hcS y⟩) w)) =
        Sum.elim (fun _ : Fin 1 => x₀) (c (j r)) := by
      funext w
      rcases w with w | w
      · obtain rfl : w = 0 := Subsingleton.elim _ _
        exact hgx r (haS 0)
      · exact (hgy r _ (hcS w)).trans (hpow _ _)
    rwa [h₂] at h₁

end P0048
