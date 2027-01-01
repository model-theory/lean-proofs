module

public import Formalized.P0048.ElementaryExtension
public import Formalized.P0048.Hypersurface
public import Formalized.P0048.Separable
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import TauCeti.Algebra.Order.Ring.Ordering.Space
import Formalized.Common.RingHomTerm
import Formalized.P0048.FieldUltrapower
import Formalized.P0048.PerfectClosure
import Formalized.P0048.PointsPow
import Formalized.P0048.PointsTransfer
import Formalized.P0048.RegularPoint
import Formalized.P0048.SeparableBounded
import Formalized.P0048.Transfer
import TauCeti.Algebra.Order.Ring.Ordering.RealClosure
import TauCeti.FieldTheory.Separable.Regular

/-!
# P0048: separable embeddings between models are elementary

Let `K` be a bounded pseudo-algebraically closed field of characteristic `p`, and let `U` and `P` be
elementary extensions of `K` in the language of rings. Then every separable homomorphism from `U` to
`P` over `K` is an elementary embedding (`P0048.realize_iff_of_isSeparableHom`). This takes the
place of model completeness, which fails in general if `K` is not perfect.

**The proof.** The field `U` is algebraically closed in `P`, because `K` is bounded. So `P` is a
regular extension of `U`. Since `U` is pseudo-algebraically closed, every finitely generated
subalgebra of `P` has a homomorphism to `U`. These homomorphisms give a homomorphism from `P` to an
ultrapower of `U`. It can be chosen separable. If the degree of `K` over the field of `p`-th powers
is infinite, this follows from `P0048.HasHypersurfacePoints.exists_algHom_linearIndependentPow`. If
the degree is finite, then all homomorphisms between the models are separable
(`P0048.isSeparableHom_of_not_forall`). So every separable homomorphism between models is the first
part of an elementary embedding of its domain, and the second part is again separable. Now one uses
induction on formulas.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Filter TensorProduct TauCeti

universe u v

namespace P0048

variable {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

include p in
/-- A field of characteristic `p` has no orders. -/
theorem isEmpty_orderingSpace : IsEmpty (OrderingSpace K) := by
  refine ⟨fun Q => ?_⟩
  obtain ⟨W, _, _, hW⟩ := OrderingSpace.exists_isRealClosure Q
  exact not_isRealClosed_of_charP (K := K) (R := W) p hW.isRealClosed

include p in
/-- Elementary extensions have points on hypersurfaces. -/
theorem HasHypersurfacePoints.of_isElementaryExtension {U : Type u} [Field U] [Algebra K U]
    (hK : HasHypersurfacePoints K) (hU : IsElementaryExtension K U) : HasHypersurfacePoints U := by
  have := isEmpty_orderingSpace (K := K) p
  obtain ⟨_, _, j, -⟩ := hU
  exact hK.of_elementaryEmbedding j

/-- Suppose that the families in `K` that are independent over the `p`-th powers have bounded
length. Then every elementary extension `U` of `K` is the span of `K` over the field of the `p`-th
powers. -/
theorem mem_span_of_not_forall (h : ¬ ∀ n, ∃ x : Fin n → K, LinearIndependentPow p x) {U : Type u}
    [Field U] [Algebra K U] [CharP U p] (hU : IsElementaryExtension K U) (x : U) :
    x ∈ Submodule.span (frobenius U p).fieldRange (Set.range (algebraMap K U)) := by
  classical
  push Not at h
  -- A maximal independent family.
  obtain ⟨m, ⟨β, hβ⟩, hm⟩ : ∃ m, (∃ β : Fin m → K, LinearIndependentPow p β) ∧
      ∀ x : Fin (m + 1) → K, ¬ LinearIndependentPow p x := by
    by_contra! hcon
    obtain ⟨n, hn⟩ := h
    have : ∀ n, ∃ x : Fin n → K, LinearIndependentPow p x := by
      intro n
      induction n with
      | zero => exact ⟨Fin.elim0, fun c _ i => i.elim0⟩
      | succ n ih => exact hcon n ih
    exact (this n).elim hn
  have hspan : ∀ y : K, ∃ c : Fin m → K, y = ∑ j, c j ^ p * β j := by
    intro y
    have h₁ : y ∈ Submodule.span (frobenius K p).fieldRange (Set.range β) := by
      by_contra hy
      refine hm (Fin.cons y β : Fin (m + 1) → K) (linearIndependentPow_iff.2 ?_)
      exact linearIndependent_finCons.2 ⟨linearIndependentPow_iff.1 hβ, hy⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h₁
    choose d hd using fun j => (c j).2
    refine ⟨d, hc.symm.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
    exact congrArg (· * β j) (hd j).symm
  obtain ⟨_, _, j, hj⟩ := hU
  obtain ⟨c, hc⟩ := forall_exists_solution (γ := Unit) (β := Fin m) (T := Unit) j
    (algebraMap K U) hj (fun _ => MvPolynomial.X (Sum.inl ()) -
      ∑ l, MvPolynomial.X (Sum.inr l) ^ p * MvPolynomial.C (β l)) (fun y => by
        obtain ⟨c, hc⟩ := hspan (y ())
        refine ⟨c, fun _ => ?_⟩
        rw [map_sub, sub_eq_zero]
        simpa using hc) fun _ => x
  have h₁ : x = ∑ l, c l ^ p * algebraMap K U (β l) := by
    have h₂ := hc ()
    change MvPolynomial.eval₂Hom (algebraMap K U) _ _ = 0 at h₂
    rw [map_sub, sub_eq_zero] at h₂
    simpa using h₂
  rw [h₁]
  refine Submodule.sum_mem _ fun l _ => ?_
  exact Submodule.smul_mem _ (⟨c l ^ p, c l, rfl⟩ : (frobenius U p).fieldRange)
    (Submodule.subset_span ⟨_, rfl⟩)

/-- Suppose that the families in `K` that are independent over the `p`-th powers have bounded
length. Then every homomorphism over `K` from an elementary extension of `K` to a separable
extension of `K` is separable. -/
theorem isSeparableHom_of_not_forall (h : ¬ ∀ n, ∃ x : Fin n → K, LinearIndependentPow p x)
    {U P : Type u} [Field U] [Algebra K U] [Field P] [Algebra K P] (hU : IsElementaryExtension K U)
    (hP : IsSeparableHom p (algebraMap K P)) (f : U →ₐ[K] P) :
    IsSeparableHom p (f : U →+* P) := by
  have : CharP U p := charP_of_injective_algebraMap (algebraMap K U).injective p
  refine IsSeparableHom.of_forall_mem_span (i := algebraMap K U) ?_
    (mem_span_of_not_forall p h hU)
  rwa [f.comp_algebraMap]

/-- **Homomorphisms to an ultrapower.** Let `U` and `P` be elementary extensions of the bounded
pseudo-algebraically closed field `K` of characteristic `p`, and let `f` be a separable homomorphism
from `U` to `P` over `K`. Then there is a separable homomorphism `g` from `P` to an ultrapower of
`U` such that the composition of `f` and `g` is the diagonal embedding of `U`. -/
theorem exists_separable_germ (hK : HasHypersurfacePoints K) (hb : IsBounded K) {U P : Type u}
    [Field U] [Algebra K U] [Field P] [Algebra K P] (hU : IsElementaryExtension K U)
    (hP : IsElementaryExtension K P) (f : U →ₐ[K] P) (hf : IsSeparableHom p (f : U →+* P)) :
    ∃ (ι : Type u) (D : Ultrafilter ι) (g : P →+* (D : Filter ι).Germ U),
      (∀ u, g (f u) = ((fun _ => u : ι → U) : (D : Filter ι).Germ U)) ∧ IsSeparableHom p g := by
  classical
  have : CharP U p := charP_of_injective_algebraMap (algebraMap K U).injective p
  let := (f : U →+* P).toAlgebra
  have : IsScalarTower K U P := .of_algebraMap_eq fun x => (f.commutes x).symm
  have hcl : IsIntegrallyClosedIn U P := hb.isIntegrallyClosedIn_of_isSeparableHom hU hP hf
  have hred : Algebra.IsGeometricallyReduced U P := isSeparableHom_algebraMap_iff.1 hf
  have hdom : IsDomain (P ⊗[U] AlgebraicClosure U) :=
    TauCeti.isDomain_tensorProduct_of_isGeometricallyReduced hcl _
  have hUp : HasHypersurfacePoints U := hK.of_isElementaryExtension p hU
  -- Homomorphisms from the finitely generated subalgebras.
  have key : ∀ S : Finset P, ∃ h : Algebra.adjoin U (S : Set P) →ₐ[U] U,
      (∀ n, ∃ x : Fin n → K, LinearIndependentPow p x) →
        ∀ n (x : Fin n → Algebra.adjoin U (S : Set P)), (∀ i, (x i : P) ∈ S) →
          LinearIndependentPow p (fun i => (x i : P)) →
            LinearIndependentPow p fun i => h (x i) := by
    intro S
    by_cases hinf : ∀ n, ∃ x : Fin n → K, LinearIndependentPow p x
    · obtain ⟨h, hh⟩ := hUp.exists_algHom_linearIndependentPow p hdom (fun n => by
        obtain ⟨x, hx⟩ := hinf n
        exact ⟨_, hU.isSeparableHom p n x hx⟩) S
      exact ⟨h, fun _ => hh⟩
    · obtain ⟨h⟩ := hUp.exists_algHom_of_isDomain hdom (fun R _ _ hR _ =>
        absurd hR (not_isRealClosed_of_charP (K := U) p)) S
      exact ⟨h, fun h => absurd h hinf⟩
  choose h hh using key
  let D : Ultrafilter (Finset P) := Ultrafilter.of atTop
  have hD : ∀ S₀ : Finset P, ∀ᶠ S in (D : Filter (Finset P)), S₀ ≤ S := fun S₀ =>
    Ultrafilter.of_le atTop (eventually_ge_atTop S₀)
  obtain ⟨g, hg⟩ := exists_ringHom_germ (D : Filter (Finset P))
    (fun S => (Algebra.adjoin U (S : Set P)).toSubring) (fun S => (h S : _ →+* U)) fun x => by
      filter_upwards [hD {x}] with S hS
      exact Algebra.subset_adjoin (hS (Finset.mem_singleton_self x))
  have hgf : ∀ u, g (f u) = ((fun _ => u : Finset P → U) : (D : Filter (Finset P)).Germ U) :=
    fun u => hg _ _ (.of_forall fun S hx => (h S).commutes u)
  refine ⟨Finset P, D, g, hgf, ?_⟩
  by_cases hinf : ∀ n, ∃ x : Fin n → K, LinearIndependentPow p x
  · exact isSeparableHom_germ p (Ultrafilter.of_le atTop) (fun S => Algebra.subset_adjoin) hg
      fun S => hh S hinf
  · let : Algebra K ((D : Filter (Finset P)).Germ U) := (g.comp (algebraMap K P)).toAlgebra
    have hKG : ∀ a, algebraMap K ((D : Filter (Finset P)).Germ U) a =
        ((fun _ => algebraMap K U a : Finset P → U) : (D : Filter (Finset P)).Germ U) := fun a => by
      refine Eq.trans ?_ (hgf _)
      exact congrArg g (f.commutes a).symm
    exact isSeparableHom_of_not_forall p hinf hP ((hU.germ D hKG).isSeparableHom p)
      { g with commutes' := fun _ => rfl }

/-- **Separable homomorphisms between models are elementary**, for formulas with bound
variables. -/
theorem realize_boundedFormula_iff_of_isSeparableHom (hK : HasHypersurfacePoints K)
    (hb : IsBounded K) {α : Type v} {n : ℕ} (φ : Language.ring.BoundedFormula α n) :
    ∀ {U P : Type u} [Field U] [Algebra K U] [Field P] [Algebra K P] [CompatibleRing U]
      [CompatibleRing P], IsElementaryExtension K U → IsElementaryExtension K P →
      ∀ f : U →ₐ[K] P, IsSeparableHom p (f : U →+* P) → ∀ (v : α → U) (xs : Fin n → U),
        φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => exact fun _ _ _ _ _ _ => Iff.rfl
  | equal t₁ t₂ =>
    intro U P _ _ _ _ _ _ _ _ f _ v xs
    have h₁ : Sum.elim (f ∘ v) (f ∘ xs) = f ∘ Sum.elim v xs := (Sum.comp_elim _ _ _).symm
    simp only [BoundedFormula.Realize, h₁]
    have h₂ := fun t : Language.ring.Term _ => map_realize_term f t (Sum.elim v xs)
    exact (congrArg₂ Eq (h₂ t₁) (h₂ t₂)).symm.to_iff.trans f.injective.eq_iff
  | rel R => cases R
  | imp _ _ ih₁ ih₂ =>
    intro U P _ _ _ _ _ _ hU hP f hf v xs
    exact imp_congr (ih₁ hU hP f hf v xs) (ih₂ hU hP f hf v xs)
  | @all n φ ih =>
    intro U P _ _ _ _ _ _ hU hP f hf v xs
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h y
      refine (ih hU hP f hf v (Fin.snoc xs y)).1 ?_
      rw [Fin.comp_snoc]
      exact h (f y)
    · intro h y
      -- We go on to an ultrapower of `U`.
      obtain ⟨ι, D, g, hg, hgs⟩ := exists_separable_germ p hK hb hU hP f hf
      let : Algebra K ((D : Filter ι).Germ U) := (g.comp (algebraMap K P)).toAlgebra
      have hKG : ∀ a, algebraMap K ((D : Filter ι).Germ U) a =
          ((fun _ => algebraMap K U a : ι → U) : (D : Filter ι).Germ U) := fun a => by
        refine Eq.trans ?_ (hg _)
        exact congrArg g (f.commutes a).symm
      obtain ⟨_, hD⟩ := exists_compatibleRing_germ.{v} (U := U) D
      let g' : P →ₐ[K] (D : Filter ι).Germ U := { g with commutes' := fun _ => rfl }
      refine (ih hP (hU.germ D hKG) g' hgs (f ∘ v) (Fin.snoc (f ∘ xs) y)).1 ?_
      have h₁ := (hD (BoundedFormula.toFormula φ.all) fun a _ => Sum.elim v xs a).2
        (.of_forall fun _ => BoundedFormula.realize_toFormula _ _ |>.2
          (BoundedFormula.realize_all.2 h))
      have h₂ := BoundedFormula.realize_all.1 ((BoundedFormula.realize_toFormula _ _).1 h₁) (g y)
      rw [Fin.comp_snoc]
      refine (iff_of_eq ?_).1 h₂
      congr 1
      · exact funext fun a => (hg (v a)).symm
      · congr 1
        exact funext fun a => (hg (xs a)).symm

/-- **Separable homomorphisms between models are elementary.** Let `U` and `P` be elementary
extensions of the bounded pseudo-algebraically closed field `K` of characteristic `p`. Then every
separable homomorphism from `U` to `P` over `K` preserves all formulas. -/
theorem realize_iff_of_isSeparableHom (hK : HasHypersurfacePoints K) (hb : IsBounded K)
    {U P : Type u} [Field U] [Algebra K U] [Field P] [Algebra K P] [CompatibleRing U]
    [CompatibleRing P] (hU : IsElementaryExtension K U) (hP : IsElementaryExtension K P)
    (f : U →ₐ[K] P) (hf : IsSeparableHom p (f : U →+* P)) {α : Type v}
    (φ : Language.ring.Formula α) (v : α → U) : φ.Realize (fun a => f (v a)) ↔ φ.Realize v := by
  have h := realize_boundedFormula_iff_of_isSeparableHom p hK hb φ hU hP f hf v default
  rwa [Subsingleton.elim (f ∘ default) (default : Fin 0 → P)] at h

end P0048
