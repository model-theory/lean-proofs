module

public import Formalized.P0048.ElementaryExtension
public import Formalized.P0048.Hypersurface
public import Formalized.P0048.Separable
public import TauCeti.Algebra.Order.Ring.Ordering.Space
import Formalized.P0048.AmalgamPow
import Formalized.P0048.OrderedAmalgam
import Formalized.P0048.PerfectClosure
import Formalized.P0048.PointsPow
import Formalized.P0048.PointsTransfer
import Formalized.P0048.RegularPoint
import Formalized.P0048.SeparableBounded
import Formalized.P0048.SeparableEmbeddings
import TauCeti.Algebra.Order.Ring.Ordering.RealClosure
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.Separable.Regular

/-!
# P0048: homomorphisms that agree with powers of an automorphism, in characteristic `p`

Let `K` be a bounded pseudo real closed field of characteristic `p > 0`, let `N ⊆ U` be elementary
extensions of `K`, and let `B` be a field between `N` and `U` such that `U` is separable over `N`
and over `B`. Let `σ'` be an automorphism of `B` that extends an automorphism `σ` of `N` over `K`.
The main theorem of this file, `P0048.exists_algHom_shift_of_charP`, says that every finitely
generated subalgebra of `U` over `K` has homomorphisms `g r` to `N`, for `k` numbers `r`, that have
the same values at the elements of `B` that `σ'` fixes, and that agree with different powers of `σ`
on the elements of `N`. If `K` has infinite degree over the field of its `p`-th powers, then the
homomorphisms can be chosen such that they keep the independence over the `p`-th powers for the
families in a given finite set of generators.

**The proof** is that of `Formalized.P0048.KeyProposition`, with separable extensions in the place
of extensions of perfect fields. Let `F` be the field that the given subalgebra generates over `B`,
and let `E₀` be the algebraic closure of `B` in `F`. It is a finite separable extension of `B`, and
`F` is a regular extension of `E₀`. By `P0048.exists_shift_embeddings_of_isSeparableHom` there are a
separable algebraic extension `L` of `B`, in which `N` is algebraically closed, and `k` embeddings
of `E₀` into `L` that agree with powers of `σ'` on `B`. We add `k` copies of `F` freely
(`P0048.exists_amalgam_pow`) and get a regular extension `M` of `N` with `k` separable embeddings of
`F`. Since `N` has points on hypersurfaces, the finitely generated subalgebras of `M` over `N` have
homomorphisms to `N`, and they can be chosen such that they keep the independence over the `p`-th
powers (`P0048.HasHypersurfacePoints.exists_algHom_linearIndependentPow`).
-/

@[expose] public section

open IntermediateField TauCeti TensorProduct

universe u

namespace P0048

/-- Isomorphisms of fields are separable. -/
theorem isSeparableHom_ringEquiv (p : ℕ) {F P : Type*} [Field F] [Field P] (e : F ≃+* P) :
    IsSeparableHom p (e : F →+* P) := by
  intro n x hx c hc i
  have h₁ := hx (fun i => e.symm (c i)) (by
    refine e.injective ?_
    rw [map_sum, map_zero, ← hc]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, map_pow, e.apply_symm_apply]
      rfl) i
  exact (map_eq_zero e.symm).1 h₁

/-- A field of positive characteristic has no orders. -/
theorem isEmpty_orderingSpace_of_charP {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    IsEmpty (OrderingSpace K) := by
  refine ⟨fun P => ?_⟩
  obtain ⟨R, _, _, hR⟩ := P.exists_isRealClosure
  exact not_isRealClosed_of_charP (K := K) p hR.isRealClosed

/-- **Homomorphisms that agree with powers of `σ`, in characteristic `p`.** See the explanations at
the beginning of the file. -/
theorem exists_algHom_shift_of_charP (p : ℕ) [Fact p.Prime] {K N B U : Type u} [Field K] [CharP K p]
    [Field N] [Field B] [Field U] [Algebra K N] [Algebra K B] [Algebra K U] [Algebra N B]
    [Algebra N U] [Algebra B U] [IsScalarTower K N B] [IsScalarTower K N U] [IsScalarTower K B U]
    [IsScalarTower N B U] (hK : HasHypersurfacePoints K) (hb : IsBounded K)
    (hN : IsElementaryExtension K N) (hU : IsElementaryExtension K U)
    (hNU : IsSeparableHom p (algebraMap N U)) (hBU : IsSeparableHom p (algebraMap B U))
    (σ : N ≃ₐ[K] N) (σ' : B ≃+* B) (hσ : ∀ y, σ' (algebraMap N B y) = algebraMap N B (σ y))
    (S : Finset U) (k : ℕ) :
    ∃ (j : Fin k → ℕ) (g : Fin k → (Algebra.adjoin K (S : Set U) →ₐ[K] N)), StrictMono j ∧
      (∀ b : B, σ' b = b → ∀ (h : algebraMap B U b ∈ Algebra.adjoin K (S : Set U)) (r r' : Fin k),
        g r ⟨_, h⟩ = g r' ⟨_, h⟩) ∧
      (∀ r (y : N) (h : algebraMap N U y ∈ Algebra.adjoin K (S : Set U)),
        g r ⟨_, h⟩ = (σ ^ j r) y) ∧
      ((∀ n, ∃ x : Fin n → K, LinearIndependentPow p x) →
        ∀ r n (x : Fin n → Algebra.adjoin K (S : Set U)), (∀ i, (x i : U) ∈ S) →
          LinearIndependentPow p (fun i => (x i : U)) →
            LinearIndependentPow p fun i => g r (x i)) := by
  classical
  have hcharN : CharP N p := charP_of_injective_algebraMap (algebraMap K N).injective p
  have hcharB : CharP B p := charP_of_injective_algebraMap (algebraMap K B).injective p
  have hcharU : CharP U p := charP_of_injective_algebraMap (algebraMap K U).injective p
  -- the field that the elements of `S` generate over `B`, and its algebraic part `E₀`
  let F : IntermediateField B U := adjoin B (S : Set U)
  have hF : Algebra.EssFiniteType B F := essFiniteType_iff.2 (fg_adjoin_finset S)
  let E₀ : IntermediateField B F := algebraicClosure B F
  have hE₀ : FiniteDimensional B E₀ := inferInstance
  have hcharE : CharP E₀ p := charP_of_injective_algebraMap (algebraMap B E₀).injective p
  have hclosed : IsIntegrallyClosedIn E₀ F :=
    isIntegrallyClosedIn_iff.2 ⟨(algebraMap E₀ F).injective, fun {x} hx =>
      ⟨⟨x, mem_algebraicClosure_iff.2 (hx.isAlgebraic.restrictScalars B)⟩, rfl⟩⟩
  have hBF : IsSeparableHom p (algebraMap B F) := .of_comp (g := algebraMap F U) hBU
  have hE₀s : Algebra.IsSeparable B E₀ := ⟨fun y => by
    have h₁ : IsSeparable B (E₀.val y) :=
      hBF.isSeparable (Algebra.IsAlgebraic.isAlgebraic (R := B) y).algebraMap
    rwa [IsSeparable, minpoly.algHom_eq E₀.val E₀.val.injective] at h₁⟩
  have hE₀F : IsSeparableHom p (algebraMap E₀ F) := .of_isSeparable (B := B) hBF
  have hE₀F' : Algebra.IsGeometricallyReduced E₀ F := isSeparableHom_algebraMap_iff.1 hE₀F
  have hdom : IsDomain (F ⊗[E₀] AlgebraicClosure E₀) :=
    isDomain_tensorProduct_of_isGeometricallyReduced hclosed _
  let e : E₀ ≃ₐ[B] lift E₀ := liftAlgEquiv E₀
  have hfd : FiniteDimensional B (lift E₀) := e.toLinearEquiv.finiteDimensional
  obtain ⟨j, L, _, _, _, _, τ, hj, hBL, hNL, hτ⟩ :=
    exists_shift_embeddings_of_isSeparableHom p hb hN hU hNU hBU σ σ' hσ (lift E₀) k
  have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap B L).injective p
  -- the embeddings of `E₀` into `L` are separable
  have hσ'j (m : ℕ) (y : N) : (σ' ^ m) (algebraMap N B y) = algebraMap N B ((σ ^ m) y) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', RingAut.mul_apply, ih, hσ]
      rfl
  have hBLs : IsSeparableHom p (algebraMap B L) := isSeparableHom_algebraMap
  have hτs (r) : IsSeparableHom p ((τ r).comp (e : E₀ →+* lift E₀)) := by
    refine .of_isSeparable (B := B) ?_
    have h₁ : ((τ r).comp (e : E₀ →+* lift E₀)).comp (algebraMap B E₀) =
        (algebraMap B L).comp ((σ' ^ j r : B ≃+* B) : B →+* B) :=
      RingHom.ext fun y => (congrArg (τ r) (e.commutes y)).trans (hτ r y)
    rw [h₁]
    exact hBLs.comp (isSeparableHom_ringEquiv p _)
  -- the free amalgam of `k` copies of `F`
  obtain ⟨M, _, _, f, hf, hM, hfs⟩ :=
    exists_amalgam_pow p hdom k (fun r => (τ r).comp (e : E₀ →+* lift E₀)) hτs
  let : Algebra N M := ((algebraMap L M).comp (algebraMap N L)).toAlgebra
  have : IsScalarTower N L M := .of_algebraMap_eq fun _ => rfl
  obtain ⟨hclM, hredM⟩ := (isDomain_tensorProduct_iff_of_isAlgClosed (AlgebraicClosure L)).1 hM
  have hLM : IsSeparableHom p (algebraMap L M) := isSeparableHom_algebraMap_iff.2 hredM
  have hNBs : IsSeparableHom p (algebraMap N B) := by
    refine .of_comp (g := algebraMap B U) ?_
    rwa [← IsScalarTower.algebraMap_eq]
  have hNMs : Algebra.IsGeometricallyReduced N M := by
    refine (isSeparableHom_algebraMap_iff (p := p)).1 (hLM.comp ?_)
    rw [IsScalarTower.algebraMap_eq N B L]
    exact hBLs.comp hNBs
  have hNM : IsDomain (M ⊗[N] AlgebraicClosure N) :=
    isDomain_tensorProduct_of_isGeometricallyReduced (isIntegrallyClosedIn_trans N L M hNL hclM) _
  have hfB (r : Fin k) (y : B) :
      f r (algebraMap B F y) = algebraMap L M (algebraMap B L ((σ' ^ j r) y)) := by
    have h₁ : algebraMap B F y = algebraMap E₀ F (algebraMap B E₀ y) := rfl
    rw [h₁, hf]
    exact congrArg (algebraMap L M) ((congrArg (τ r) (e.commutes y)).trans (hτ r y))
  have hfN (r : Fin k) (y : N) : f r (algebraMap N F y) = algebraMap N M ((σ ^ j r) y) := by
    have h₁ : algebraMap N F y = algebraMap B F (algebraMap N B y) :=
      Subtype.ext (IsScalarTower.algebraMap_apply N B U y)
    rw [h₁, hfB, hσ'j, ← IsScalarTower.algebraMap_apply N B L]
    rfl
  -- a homomorphism from a finitely generated subalgebra of the amalgam to `N`
  have hNp : HasHypersurfacePoints N := by
    have := isEmpty_orderingSpace_of_charP (K := K) p
    obtain ⟨_, _, i, -⟩ := hN
    exact hK.of_elementaryEmbedding i
  have hSF (s : S) : (s : U) ∈ F := subset_adjoin _ _ s.2
  let S' : Finset M := Finset.univ.image fun q : Fin k × S => f q.1 ⟨q.2, hSF q.2⟩
  obtain ⟨h, hh⟩ : ∃ h : Algebra.adjoin N (S' : Set M) →ₐ[N] N,
      (∀ n, ∃ x : Fin n → K, LinearIndependentPow p x) →
        ∀ n (x : Fin n → Algebra.adjoin N (S' : Set M)), (∀ i, (x i : M) ∈ S') →
          LinearIndependentPow p (fun i => (x i : M)) →
            LinearIndependentPow p fun i => h (x i) := by
    by_cases hinf : ∀ n, ∃ x : Fin n → K, LinearIndependentPow p x
    · obtain ⟨h, hh⟩ := hNp.exists_algHom_linearIndependentPow p hNM (fun n =>
        (hinf n).elim fun x hx => ⟨_, hN.isSeparableHom p n x hx⟩) S'
      exact ⟨h, fun _ => hh⟩
    · obtain ⟨h⟩ := hNp.exists_algHom_of_isDomain hNM
        (fun R _ _ hR _ => (not_isRealClosed_of_charP (K := N) p hR).elim) S'
      exact ⟨h, fun h' => absurd h' hinf⟩
  -- restrict the embeddings `f r` to the subalgebra that `S` generates
  have hAF (x : U) (hx : x ∈ Algebra.adjoin K (S : Set U)) : x ∈ F := by
    refine Algebra.adjoin_induction (p := fun x _ => x ∈ F) (fun x hx => subset_adjoin _ _ hx)
      (fun c => ?_) (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) hx
    rw [IsScalarTower.algebraMap_apply K N U]
    exact (algebraMap N F (algebraMap K N c)).2
  have hKF (c : K) (hc : algebraMap K U c ∈ F) :
      (⟨algebraMap K U c, hc⟩ : F) = algebraMap N F (algebraMap K N c) :=
    Subtype.ext (IsScalarTower.algebraMap_apply K N U c)
  have hmem (r : Fin k) (x : U) (hx : x ∈ Algebra.adjoin K (S : Set U)) :
      f r ⟨x, hAF x hx⟩ ∈ Algebra.adjoin N (S' : Set M) := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image.2
        ⟨(r, ⟨x, hx⟩), Finset.mem_univ _, rfl⟩))
    | algebraMap c =>
      rw [hKF, hfN]
      exact Subalgebra.algebraMap_mem _ _
    | add x y hx hy ihx ihy =>
      have : f r ⟨x + y, hAF _ (add_mem hx hy)⟩ = f r ⟨x, hAF x hx⟩ + f r ⟨y, hAF y hy⟩ :=
        map_add (f r) ⟨x, hAF x hx⟩ ⟨y, hAF y hy⟩
      rw [this]
      exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      have : f r ⟨x * y, hAF _ (mul_mem hx hy)⟩ = f r ⟨x, hAF x hx⟩ * f r ⟨y, hAF y hy⟩ :=
        map_mul (f r) ⟨x, hAF x hx⟩ ⟨y, hAF y hy⟩
      rw [this]
      exact mul_mem ihx ihy
  let i : Algebra.adjoin K (S : Set U) →+* F :=
    (Algebra.adjoin K (S : Set U)).val.toRingHom.codRestrict F fun x => hAF x x.2
  let f' (r : Fin k) : Algebra.adjoin K (S : Set U) →+* Algebra.adjoin N (S' : Set M) :=
    ((f r).comp i).codRestrict (Algebra.adjoin N (S' : Set M)) fun x => hmem r x x.2
  let g₀ (r : Fin k) : Algebra.adjoin K (S : Set U) →+* N := (h : _ →+* N).comp (f' r)
  have hg₀ (r : Fin k) (y : N) (hy : algebraMap N U y ∈ Algebra.adjoin K (S : Set U)) :
      g₀ r ⟨algebraMap N U y, hy⟩ = (σ ^ j r) y :=
    (congrArg h (Subtype.ext (hfN r y))).trans (h.commutes _)
  let g (r : Fin k) : Algebra.adjoin K (S : Set U) →ₐ[K] N :=
    { g₀ r with
      commutes' := fun c => by
        have h₁ : algebraMap N U (algebraMap K N c) ∈ Algebra.adjoin K (S : Set U) := by
          rw [← IsScalarTower.algebraMap_apply]
          exact Subalgebra.algebraMap_mem _ c
        have h₂ : algebraMap K (Algebra.adjoin K (S : Set U)) c = ⟨_, h₁⟩ :=
          Subtype.ext (IsScalarTower.algebraMap_apply K N U c)
        exact (congrArg (g₀ r) h₂).trans ((hg₀ r _ h₁).trans ((σ ^ j r).commutes c)) }
  refine ⟨j, g, hj, fun b hbσ hbS r r' => ?_, hg₀, fun hinf r n x hxS hx => ?_⟩
  · -- the elements that `σ'` fixes
    have hfix (m : ℕ) : (σ' ^ m) b = b := by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', RingAut.mul_apply, ih, hbσ]
    have h₁ (r : Fin k) : f r (i ⟨_, hbS⟩) = algebraMap L M (algebraMap B L b) := by
      have h₂ : i ⟨_, hbS⟩ = algebraMap B F b := Subtype.ext rfl
      rw [h₂, hfB, hfix]
    exact congrArg h (Subtype.ext ((h₁ r).trans (h₁ r').symm))
  · -- the independence over the `p`-th powers
    refine hh hinf n (fun l => f' r (x l)) (fun l => ?_) ?_
    · exact Finset.mem_image.2 ⟨(r, ⟨x l, hxS l⟩), Finset.mem_univ _, rfl⟩
    · exact (hfs r).linearIndependentPow (.of_map (x := fun l => i (x l)) (algebraMap F U) hx)

end P0048
