module

public import Formalized.P0048.ElementaryExtension
public import Formalized.P0048.Hypersurface
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.Algebra.Order.Ring.Ordering.Space
import Formalized.P0048.Bounded
import Formalized.P0048.OrderedAmalgam
import Formalized.P0048.Orders
import Formalized.P0048.PointsTransfer
import Formalized.P0048.RegularPoint
import TauCeti.Algebra.Order.Ring.Ordering.RealClosure
import TauCeti.FieldTheory.AlgebraicClosure

/-!
# P0048: homomorphisms that agree with powers of an automorphism

Let `K` be a bounded pseudo real closed field of characteristic zero, let `N ⊆ U` be elementary
extensions of `K`, let `σ` be an automorphism of `N` over `K`, and let `a` be an element of `U`. The
main theorem of this file, `P0048.exists_algHom_shift_of_embeddings`, says: if the finite extensions
of `N(a)` in `U` have embeddings of a certain kind (`P0048.HasShiftEmbeddings`), then every finitely
generated subalgebra of `U` over `K` has homomorphisms `g r` to `N`, for `k` numbers `r`, that map
`a` to one element `x₀` and agree with different powers of `σ` on the elements of `N`.

**The proof.** Let `F` be the field that the given subalgebra generates over `N(a)`, and let `E₀` be
the algebraic closure of `N(a)` in `F`. It is finite over `N(a)`. By assumption there are an
extension `L` of `N`, in which `N` is algebraically closed, and `k` embeddings of `E₀` into `L` that
agree with powers of `σ` on `N` and map `a` to the same element. We add `k` copies of `F` freely
(`P0048.exists_amalgam_fin`) and get an extension `M` of `L`, in which `N` is still algebraically
closed, with `k` embeddings of `F`. All orders of `N` extend to `M`. Since `N` has points on
hypersurfaces, the finitely generated subalgebras of `M` over `N` have homomorphisms to `N`
(`P0048.HasHypersurfacePoints.exists_algHom`).
-/

@[expose] public section

open IntermediateField Polynomial TauCeti

universe u

namespace P0048

variable {K N U : Type u} [Field K] [CharZero K] [Field N] [Field U] [Algebra K N] [Algebra K U]
  [Algebra N U] [IsScalarTower K N U]

/-- Let `σ` be an automorphism of `N` over `K`, and let `a` be an element of the extension field `U`
of `N`. The condition says: for every finite extension `E` of `N(a)` in `U` and every `k` there are
an extension `L` of `N`, in which `N` is algebraically closed, numbers `j 0 < … < j (k - 1)`, and
embeddings `τ 0, …, τ (k - 1)` of `E` into `L` that map `a` to the same element, such that `τ r`
agrees with `σ ^ j r` on `N`. Moreover, for every order of `U` there is an order of `L` that extends
the order of `N` and is respected by all embeddings `τ r`. -/
def HasShiftEmbeddings (σ : N ≃ₐ[K] N) (a : U) : Prop :=
  ∀ (E : IntermediateField N⟮a⟯ U) [FiniteDimensional N⟮a⟯ E] (k : ℕ),
    ∃ (j : Fin k → ℕ) (L : Type u) (_ : Field L) (_ : Algebra N L) (b : L)
      (τ : Fin k → E →+* L), StrictMono j ∧ IsIntegrallyClosedIn N L ∧
        (∀ r (y : N), τ r (algebraMap N E y) = algebraMap N L ((σ ^ j r) y)) ∧
        (∀ r (h : a ∈ E), τ r ⟨a, h⟩ = b) ∧
        ∀ Q : OrderingSpace U, ∃ (V : Type u) (_ : Field V) (_ : IsRealClosed V) (ε : L →+* V),
          (∀ x : N, algebraMap N U x ∈ Q.cone → IsSquare (ε (algebraMap N L x))) ∧
            ∀ r (y : E), (y : U) ∈ Q.cone → IsSquare (ε (τ r y))

/-- **Homomorphisms that agree with powers of `σ`.** Let `K` be a bounded pseudo real closed field
of characteristic zero, and let `N ⊆ U`, `σ` and `a` be as in `P0048.HasShiftEmbeddings`, where `N`
and `U` are elementary extensions of `K`. Then for every `k` and every finitely generated subalgebra
of `U` over `K` there are numbers `j 0 < … < j (k - 1)` and homomorphisms `g 0, …, g (k - 1)` from
this subalgebra to `N` that map `a` to the same element, such that `g r` agrees with `σ ^ j r` on
`N`. -/
theorem exists_algHom_shift_of_embeddings (hK : HasHypersurfacePoints K) (hb : IsBounded K)
    (hN : IsElementaryExtension K N) (hU : IsElementaryExtension K U) (σ : N ≃ₐ[K] N) {a : U}
    (hemb : HasShiftEmbeddings σ a) (S : Finset U) (k : ℕ) :
    ∃ (j : Fin k → ℕ) (x₀ : N) (g : Fin k → (Algebra.adjoin K (S : Set U) →ₐ[K] N)),
      StrictMono j ∧ (∀ r (h : a ∈ Algebra.adjoin K (S : Set U)), g r ⟨a, h⟩ = x₀) ∧
        ∀ r (y : N) (h : algebraMap N U y ∈ Algebra.adjoin K (S : Set U)),
          g r ⟨algebraMap N U y, h⟩ = (σ ^ j r) y := by
  classical
  have hcharN : CharZero N := charZero_of_injective_algebraMap (algebraMap K N).injective
  have hcharU : CharZero U := charZero_of_injective_algebraMap (algebraMap K U).injective
  -- the field that `a` and the elements of `S` generate, and its algebraic part `E₀`
  let F : IntermediateField N⟮a⟯ U := adjoin N⟮a⟯ (S : Set U)
  have hF : Algebra.EssFiniteType N⟮a⟯ F := essFiniteType_iff.2 (fg_adjoin_finset S)
  let E₀ : IntermediateField N⟮a⟯ F := algebraicClosure N⟮a⟯ F
  have hE₀ : FiniteDimensional N⟮a⟯ E₀ := inferInstance
  have hclosed : IsIntegrallyClosedIn E₀ F :=
    isIntegrallyClosedIn_iff.2 ⟨(algebraMap E₀ F).injective, fun {x} hx =>
      ⟨⟨x, mem_algebraicClosure_iff.2 (hx.isAlgebraic.restrictScalars N⟮a⟯)⟩, rfl⟩⟩
  let e : E₀ ≃ₐ[N⟮a⟯] lift E₀ := liftAlgEquiv E₀
  have hfd : FiniteDimensional N⟮a⟯ (lift E₀) := e.toLinearEquiv.finiteDimensional
  obtain ⟨j, L, _, _, b, τ, hj, hL, hτN, hτa, hord⟩ := hemb (lift E₀) k
  choose V _ hV ε hε₁ hε₂ using hord
  choose W _ _ hW using fun Q : OrderingSpace U => OrderingSpace.exists_isRealClosure Q
  have hWr (Q : OrderingSpace U) : IsRealClosed (W Q) := (hW Q).isRealClosed
  -- the free amalgam of `k` copies of `F`
  have hcharE : CharZero E₀ :=
    charZero_of_injective_algebraMap ((algebraMap N⟮a⟯ E₀).comp (algebraMap N N⟮a⟯)).injective
  obtain ⟨M, _, _, f, hf, hLM, hord'⟩ := exists_amalgam_fin hclosed
    (fun Q => (algebraMap U (W Q)).comp (algebraMap F U)) ε
    (fun r => (τ r).comp (e : E₀ →+* lift E₀)) fun Q r y hy =>
      hε₂ Q r (e y) ((hW Q).mem_cone_iff.2 hy)
  let : Algebra N M := ((algebraMap L M).comp (algebraMap N L)).toAlgebra
  have : IsScalarTower N L M := .of_algebraMap_eq fun _ => rfl
  have hNM : IsIntegrallyClosedIn N M := isIntegrallyClosedIn_trans N L M hL hLM
  have hfN (r : Fin k) (y : N) : f r (algebraMap N F y) = algebraMap N M ((σ ^ j r) y) := by
    have h₁ : algebraMap N F y = algebraMap E₀ F (algebraMap N E₀ y) := rfl
    rw [h₁, hf]
    exact congrArg (algebraMap L M) ((congrArg (τ r) (Subtype.ext rfl)).trans (hτN r y))
  -- a homomorphism from a finitely generated subalgebra of the amalgam to `N`
  obtain ⟨m, d, hd₁, hd₂⟩ := hb.exists_isSquare
  have hd : IsSquareClasses d := ⟨hd₁, hd₂⟩
  have := hd.finite_orderingSpace
  have hNp : HasHypersurfacePoints N := by
    obtain ⟨_, _, i, -⟩ := hN
    exact hK.of_elementaryEmbedding i
  have hSF (s : S) : (s : U) ∈ F := subset_adjoin _ _ s.2
  let S' : Finset M := insert (algebraMap L M b)
    (Finset.univ.image fun q : Fin k × S => f q.1 ⟨q.2, hSF q.2⟩)
  obtain ⟨h⟩ := hNp.exists_algHom hNM (fun R _ _ _ _ => by
    obtain ⟨Q, hQ⟩ := hd.exists_comap_eq hN hU (OrderingSpace.comap (algebraMap N R) default)
    obtain ⟨V', _, hV', ε', hε'⟩ := hord' Q
    refine ⟨V', inferInstance, hV', ε', fun x hx => hε' _ (hε₁ Q x ?_)⟩
    refine OrderingSpace.mem_comap_cone.1 ?_
    rw [hQ]
    exact OrderingSpace.mem_comap_cone.2 ((OrderingSpace.mem_cone_iff_isSquare _).2 hx)) S'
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
      refine Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_of_mem ?_))
      exact Finset.mem_image.2 ⟨(r, ⟨x, hx⟩), Finset.mem_univ _, rfl⟩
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
  let g₀ (r : Fin k) : Algebra.adjoin K (S : Set U) →+* N := (h : _ →+* N).comp
    (((f r).comp i).codRestrict (Algebra.adjoin N (S' : Set M)) fun x => hmem r x x.2)
  have hg₀ (r : Fin k) (y : N) (hy : algebraMap N U y ∈ Algebra.adjoin K (S : Set U)) :
      g₀ r ⟨algebraMap N U y, hy⟩ = (σ ^ j r) y := by
    refine (congrArg h (Subtype.ext (hfN r y))).trans (h.commutes _)
  let g (r : Fin k) : Algebra.adjoin K (S : Set U) →ₐ[K] N :=
    { g₀ r with
      commutes' := fun c => by
        have h₁ : algebraMap N U (algebraMap K N c) ∈ Algebra.adjoin K (S : Set U) := by
          rw [← IsScalarTower.algebraMap_apply]
          exact Subalgebra.algebraMap_mem _ c
        have h₂ : algebraMap K (Algebra.adjoin K (S : Set U)) c = ⟨_, h₁⟩ :=
          Subtype.ext (IsScalarTower.algebraMap_apply K N U c)
        exact (congrArg (g₀ r) h₂).trans ((hg₀ r _ h₁).trans ((σ ^ j r).commutes c)) }
  have hb' : algebraMap L M b ∈ Algebra.adjoin N (S' : Set M) :=
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  refine ⟨j, h ⟨_, hb'⟩, g, hj, fun r ha => ?_, hg₀⟩
  refine congrArg h (Subtype.ext ?_)
  let α : E₀ := algebraMap N⟮a⟯ E₀ (AdjoinSimple.gen N a)
  have haE : a ∈ lift E₀ := (e α).2
  have h₁ : i ⟨a, ha⟩ = algebraMap E₀ F α := Subtype.ext rfl
  change f r (i ⟨a, ha⟩) = algebraMap L M b
  rw [h₁, hf]
  exact congrArg (algebraMap L M) (hτa r haE)

end P0048
