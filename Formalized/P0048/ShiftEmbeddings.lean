module

public import Formalized.P0048.ElementaryExtension
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import TauCeti.Algebra.Order.Ring.Ordering.Space
import Formalized.P0048.FixedField
import Formalized.P0048.Orders
import Formalized.P0048.ShiftAut
import Formalized.P0048.ShiftSetting
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Order.Ring.Ordering.RealClosure

/-!
# P0048: the shift and the fixed field

Let `N ⊆ U` be elementary extensions of the bounded field `K` of characteristic zero, let `σ` be an
automorphism of `N` over `K`, and let `a` be an element of `U` that does not belong to `N`. Suppose
that `σ` preserves the signs of the polynomials over `N` at `a`, for all orders of `U`. Let `E` be a
finite extension of `N(a)` in `U`. Then there are `k` embeddings `τ r` of `E` into an extension `L`
of `N` in which `N` is algebraically closed. They agree with different powers of `σ` on `N`, they
map `a` to the same element, and `L` has orders that are compatible with them
(`P0048.exists_shift_embeddings`).

**The proof.** Let `Ω` be the algebraic closure of `N(a)` inside the algebraic closure `C` of `U`.
The automorphism `σ` extends to an automorphism `s` of `Ω` that fixes `a` and the algebraic closure
of `K` (`P0048.exists_ringAut_extension`). We apply the theorem on fixed fields
(`P0048.exists_fixedField`) to `s`, to the field `U ∩ Ω` and to its real closures, which are the
intersections of `Ω` with the real closures of `U` in `C`. The embedding `τ r` is the restriction of
`s ^ j r` to `E`.
-/

@[expose] public section

open Polynomial IntermediateField TauCeti

universe u

namespace P0048

/-- **The shifted embeddings.** -/
theorem exists_shift_embeddings {K N U : Type u} [Field K] [CharZero K] [Field N] [Field U]
    [Algebra K N] [Algebra K U] [Algebra N U] [IsScalarTower K N U] (hb : IsBounded K)
    (hN : IsElementaryExtension K N) (hU : IsElementaryExtension K U) (σ : N ≃ₐ[K] N) {a : U}
    (ha : a ∉ Set.range (algebraMap N U))
    (hσ : ∀ (Q : OrderingSpace U) (f : N[X]), aeval a f ∈ Q.cone →
      aeval a (f.map (σ : N →+* N)) ∈ Q.cone)
    (E : IntermediateField N⟮a⟯ U) [FiniteDimensional N⟮a⟯ E] (k : ℕ) :
    ∃ (j : Fin k → ℕ) (L : Type u) (_ : Field L) (_ : Algebra N L) (b : L)
      (τ : Fin k → E →+* L), StrictMono j ∧ IsIntegrallyClosedIn N L ∧
        (∀ r (y : N), τ r (algebraMap N E y) = algebraMap N L ((σ ^ j r) y)) ∧
        (∀ r (h : a ∈ E), τ r ⟨a, h⟩ = b) ∧
        ∀ Q : OrderingSpace U, ∃ (V : Type u) (_ : Field V) (_ : IsRealClosed V) (ε : L →+* V),
          (∀ x : N, algebraMap N U x ∈ Q.cone → IsSquare (ε (algebraMap N L x))) ∧
            ∀ r (y : E), (y : U) ∈ Q.cone → IsSquare (ε (τ r y)) := by
  classical
  have hNU := hb.isIntegrallyClosedIn hN hU
  have hKU := hU.isIntegrallyClosedIn
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap K N).injective
  have : CharZero U := charZero_of_injective_algebraMap (algebraMap K U).injective
  -- The algebraic closure `Ω` of `N(a)` in the algebraic closure `C` of `U`.
  let C := AlgebraicClosure U
  obtain ⟨Ω, _, _, _, _, _, a', ha', halg⟩ := exists_algClosure_adjoin (N := N) (algebraMap U C a)
  let : Algebra K Ω := ((algebraMap N Ω).comp (algebraMap K N)).toAlgebra
  have : IsScalarTower K N Ω := .of_algebraMap_eq fun _ => rfl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap N Ω).injective
  have hNC : ∀ y : N, algebraMap Ω C (algebraMap N Ω y) = algebraMap U C (algebraMap N U y) :=
    fun y => by
      rw [← IsScalarTower.algebraMap_apply N Ω C, ← IsScalarTower.algebraMap_apply N U C]
  have hKC : ∀ x : K, algebraMap Ω C (algebraMap K Ω x) = algebraMap U C (algebraMap K U x) :=
    fun x => by rw [IsScalarTower.algebraMap_apply K N Ω, hNC, IsScalarTower.algebraMap_apply K N U]
  have hinj : Function.Injective (algebraMap Ω C) := (algebraMap Ω C).injective
  have haN : Transcendental N a' := fun h => ha (by
    have h₁ : IsAlgebraic N (algebraMap U C a) := ha' ▸ h.algebraMap
    have h₂ := (isAlgebraic_algebraMap_iff (algebraMap U C).injective).1 h₁
    exact (isIntegrallyClosedIn_iff.1 hNU).2 h₂.isIntegral)
  -- The intersection of `U` and `Ω`.
  let U₀ : Subfield Ω := (algebraMap U C).fieldRange.comap (algebraMap Ω C)
  have hU₀N : ∀ y, algebraMap N Ω y ∈ U₀ := fun y => ⟨_, (hNC y).symm⟩
  have hBU : ∀ x ∈ N⟮a'⟯, x ∈ U₀ := fun x hx => mem_of_mem_adjoin_simple hU₀N ⟨a, ha'.symm⟩ hx
  have hUalg : ∀ x ∈ U₀, IsAlgebraic N x → ∃ y, algebraMap N Ω y = x := by
    rintro x ⟨z, hz⟩ hx
    have h₁ : IsAlgebraic N (algebraMap U C z) := hz ▸ hx.algebraMap
    have h₂ := (isAlgebraic_algebraMap_iff (algebraMap U C).injective).1 h₁
    obtain ⟨y, rfl⟩ := (isIntegrallyClosedIn_iff.1 hNU).2 h₂.isIntegral
    exact ⟨y, hinj ((hNC y).trans hz)⟩
  have hKB : ∀ x ∈ N⟮a'⟯, IsAlgebraic K x → x ∈ Set.range (algebraMap K Ω) := by
    intro x hx hxK
    obtain ⟨y, rfl⟩ := hUalg x (hBU x hx) (hxK.tower_top N)
    have h₁ : IsAlgebraic K y := (isAlgebraic_algebraMap_iff (algebraMap N Ω).injective).1 hxK
    obtain ⟨z, hz⟩ := (isIntegrallyClosedIn_iff.1 hN.isIntegrallyClosedIn).2 h₁.isIntegral
    exact ⟨z, congrArg (algebraMap N Ω) hz⟩
  -- The shift.
  obtain ⟨s, hsN, hsa, hsK⟩ := exists_ringAut_extension σ haN hKB
  have hsN' : ∀ y, s.symm (algebraMap N Ω y) = algebraMap N Ω (σ.symm y) := fun y => by
    rw [RingEquiv.symm_apply_eq, hsN, AlgEquiv.apply_symm_apply]
  have hsa' : s.symm a' = a' := by rw [RingEquiv.symm_apply_eq, hsa]
  let N₀ : Subfield Ω := (algebraMap N Ω).fieldRange
  let B : Subfield Ω := N⟮a'⟯.toSubfield
  have hNB : ∀ y, algebraMap N Ω y ∈ B := fun y => N⟮a'⟯.algebraMap_mem y
  have haB : a' ∈ B := mem_adjoin_simple_self N a'
  have hσN : ∀ x, s x ∈ N₀ ↔ x ∈ N₀ := fun x => by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨σ.symm y, by rw [← hsN', hy, RingEquiv.symm_apply_apply]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨σ y, (hsN y).symm⟩
  have hσB : ∀ x, s x ∈ B ↔ x ∈ B := fun x => by
    constructor
    · intro hx
      have h₁ := apply_mem_adjoin_simple (s := s.symm) (ρ := (σ.symm : N →+* N)) hsN' hsa' hx
      rwa [RingEquiv.symm_apply_apply] at h₁
    · exact fun hx => apply_mem_adjoin_simple (ρ := (σ : N →+* N)) hsN hsa hx
  have halgN : ∀ x, IsAlgebraic N₀ x → IsAlgebraic N x := fun x hx =>
    IsAlgebraic.of_ringHom_of_comp_eq (f := (algebraMap N Ω).rangeRestrictField)
      (g := RingHom.id Ω) hx (by
        rintro ⟨_, y, rfl⟩
        exact ⟨y, rfl⟩) Function.injective_id rfl
  have hfix : ∀ g ∈ fixer (U₀ : Set Ω), ∀ y, g (algebraMap N Ω y) = algebraMap N Ω y :=
    fun g hg y => hg _ (hU₀N y)
  have hcomm : ∀ g ∈ fixer (U₀ : Set Ω), ∀ x, IsAlgebraic N₀ x → s (g x) = g (s x) :=
    fun g hg x hx => hb.apply_apply_comm hN (ρ := (σ : N →+* N)) hsN hsK (hfix g hg) (halgN x hx)
  have : Algebra.IsAlgebraic B Ω := halg
  have hBU' : B ≤ U₀ := hBU
  have : Algebra.IsAlgebraic U₀ Ω := by
    let := (Subfield.inclusion hBU').toAlgebra
    have : IsScalarTower B U₀ Ω := .of_algebraMap_eq fun _ => rfl
    exact .tower_top (K := B) U₀
  have : CharZero U₀ := U₀.subtype.charZero
  have hbd := hb.exists_forall_fixer hKC hU (U₀ := U₀) fun _ => Iff.rfl
  -- The real closures of `U` inside `C`, and their intersections with `Ω`.
  obtain ⟨r, d, hd₁, hd₂⟩ := hb.exists_isSquare
  have hd : IsSquareClasses d := ⟨hd₁, hd₂⟩
  have : Finite (OrderingSpace U) := (hd.map hU).finite_orderingSpace
  choose W _ _ hW using fun Q : OrderingSpace U => OrderingSpace.exists_isRealClosure Q
  have hWr : ∀ Q, IsRealClosed (W Q) := fun Q => (hW Q).isRealClosed
  have hWa : ∀ Q, Algebra.IsAlgebraic U (W Q) := fun Q => (hW Q).isAlgebraic
  let e (Q : OrderingSpace U) : W Q →ₐ[U] C := IsAlgClosed.lift
  let R (Q : OrderingSpace U) : Subfield Ω :=
    (e Q : W Q →+* C).fieldRange.comap (algebraMap Ω C)
  have hRc : ∀ Q, IsRealClosed (R Q) := fun Q => isRealClosed_comap _
  have hUR : ∀ Q, U₀ ≤ R Q := by
    rintro Q x ⟨z, hz⟩
    exact ⟨algebraMap U (W Q) z, ((e Q).commutes z).trans hz⟩
  have hsq : ∀ Q (x : Ω) (z : U), algebraMap Ω C x = algebraMap U C z →
      ((∃ y ∈ R Q, y * y = x) ↔ z ∈ Q.cone) := fun Q x z hxz =>
    (exists_mul_self_eq_iff (e Q : W Q →+* C) (hxz.trans ((e Q).commutes z).symm)).trans
      (hW Q).mem_cone_iff.symm
  have hval : ∀ f : N[X], algebraMap Ω C (aeval a' f) = algebraMap U C (aeval a f) := fun f => by
    rw [← aeval_algebraMap_apply, ha', aeval_algebraMap_apply]
  have hσR : ∀ Q, ∀ b ∈ B, (∃ y ∈ R Q, y * y = b) → ∃ y ∈ R Q, y * y = s b := fun Q b hbB h =>
    exists_mul_self_apply (ρ := (σ : N →+* N)) hsN hsa (fun x hx => hUR Q (hBU x hx))
      (fun f hf => (hsq Q _ _ (hval _)).2 (hσ Q f ((hsq Q _ _ (hval f)).1 hf))) hbB h
  -- The field `E` inside `Ω`.
  obtain ⟨e₀, α, he₀, ⟨θ, hθ⟩, hmem⟩ := exists_embedding_adjoin hNC ha' E
  have hα : α ∈ U₀ := ⟨θ, by rw [← he₀, hθ]⟩
  obtain ⟨j, hj, L, hBL, hLN, hLα, hLR⟩ := exists_fixedField (N := N₀) (B := B) (U₀ := U₀)
    (by rintro _ ⟨y, rfl⟩; exact hNB y) hBU'
    (fun x hx hx' => hUalg x hx (halgN x hx')) hσN hσB hcomm hbd hUR hσR hα k
  -- The powers of the shift.
  have hsB : ∀ (m : ℕ) (x : Ω), x ∈ B → (s ^ m) x ∈ B := fun m => by
    induction m with
    | zero => exact fun x hx => hx
    | succ m ih => exact fun x hx => ih _ ((hσB x).2 hx)
  have hsN : ∀ (m : ℕ) (y : N), (s ^ m) (algebraMap N Ω y) = algebraMap N Ω ((σ ^ m) y) := by
    intro m
    induction m with
    | zero => exact fun y => rfl
    | succ m ih => exact fun y => (congrArg (s ^ m) (hsN y)).trans (ih (σ y))
  have hsa : ∀ m : ℕ, (s ^ m) a' = a' := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => exact (congrArg (s ^ m) hsa).trans ih
  have hLmem : ∀ r (y : E), (s ^ j r) (e₀ y) ∈ L := fun r y =>
    hmem (L.comap ((s ^ j r : RingAut Ω) : Ω →+* Ω)) (fun x hx => hBL (hsB _ x hx)) (hLα r) y
  let nL : N →+* L := (algebraMap N Ω).codRestrict L fun y => hBL (hNB y)
  let : Algebra N L := nL.toAlgebra
  have : IsScalarTower N L Ω := .of_algebraMap_eq fun _ => rfl
  refine ⟨j, L, inferInstance, nL.toAlgebra, ⟨a', hBL haB⟩,
    fun r => (((s ^ j r : RingAut Ω) : Ω →+* Ω).comp e₀).codRestrict L (hLmem r), hj, ?_,
    fun r y => ?_, fun r h => ?_, fun Q => ?_⟩
  · refine isIntegrallyClosedIn_iff.2 ⟨nL.injective, fun {x} hx => ?_⟩
    have h₁ : IsAlgebraic N (x : Ω) := hx.isAlgebraic.algebraMap (A := Ω)
    obtain ⟨y, hy⟩ := hLN x x.2 (h₁.ringHom_of_comp_eq (algebraMap N Ω).rangeRestrictField
      (RingHom.id Ω) (RingHom.injective _) rfl)
    exact ⟨y, Subtype.ext hy⟩
  · have h₁ : e₀ (algebraMap N E y) = algebraMap N Ω y := hinj ((he₀ _).trans (hNC y).symm)
    exact Subtype.ext ((congrArg (s ^ j r) h₁).trans (hsN _ y))
  · have h₁ : e₀ ⟨a, h⟩ = a' := hinj ((he₀ _).trans ha'.symm)
    exact Subtype.ext ((congrArg (s ^ j r) h₁).trans (hsa _))
  · obtain ⟨δ, hδB, hδL, hδ⟩ := hLR Q
    refine ⟨R Q, inferInstance, hRc Q,
      ((δ : Ω →+* Ω).comp L.subtype).codRestrict (R Q) fun x => hδL x x.2, fun x hx => ?_,
      fun r y hy => ?_⟩
    · obtain ⟨w, hw, hwx⟩ := (hsq Q _ _ (hNC x)).2 hx
      exact ⟨⟨w, hw⟩, Subtype.ext ((hδB _ (hNB x)).trans hwx.symm)⟩
    · obtain ⟨w, hw, hwy⟩ := hδ r (e₀ y)
        (hmem _ (fun x hx => Subfield.subset_closure (Or.inr hx))
          (Subfield.subset_closure (Or.inl rfl)) y) ((hsq Q _ _ (he₀ y)).2 hy)
      exact ⟨⟨w, hw⟩, Subtype.ext hwy.symm⟩

end P0048
