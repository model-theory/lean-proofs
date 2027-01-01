module

public import Formalized.Common.Forking
public import Formalized.P0048.Defs
public import Mathlib.ModelTheory.Algebra.Ring.Basic
import Formalized.P0048.FieldUltrapower
import Formalized.P0048.Hypersurface
import Formalized.P0048.KeyPropositionCharP
import Formalized.P0048.SeparableBounded
import Formalized.P0048.SeparableElementary
import Formalized.P0048.SeparableRow

/-!
# P0048: the theory of a bounded pseudo real closed field of characteristic `p` is NTP₂

Let `K` be a bounded pseudo real closed field of characteristic `p`. Since `K` has no orders, it is
pseudo-algebraically closed. We show that the complete theory of `K` in the language of rings is
NTP₂ (`P0048.isNTP2_of_isBounded_of_charP`). The field `K` need not be perfect.

**The proof.** Suppose that the theory is not NTP₂. Then there are elementary extensions `N ⊆ U` of
`K`, a field `B` between them such that `U` is separable over `B`, an automorphism `σ` of `B` over
`K` that maps `N` to itself, an element `a` of `B` with `σ a = a`, a tuple `d` in `N`, a formula `φ`
and a number `k` with the following properties. The formula `φ(a; d)` holds in `U`, and no element
satisfies `k` of the formulas `φ(x; σ ^ j d)` in `N` (`P0048.exists_row_of_charP`).

Every finitely generated subalgebra of `U` over `K` has `k` homomorphisms to `N` that agree on the
fixed elements of `B` and that agree with different powers of `σ` on `N`
(`P0048.exists_algHom_shift_of_charP`). Together they give `k` homomorphisms `f r` from `U` to an
ultrapower of `N`. These homomorphisms can be chosen separable. So they are elementary embeddings
(`P0048.realize_iff_of_isSeparableHom`), and `φ(f r a; f r d)` holds in the ultrapower for all
`r`. The element `f r a` does not depend on `r`. By the theorem of Łoś there are an element `x` of
`N` and `k` different numbers `j` such that `φ(x; σ ^ j d)` holds in `N`, a contradiction.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring Filter

universe u

namespace P0048

/-- **Bounded fields of characteristic `p`.** The theory of a bounded pseudo real closed field of
characteristic `p` is NTP₂. -/
theorem isNTP2_of_isBounded_of_charP {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [CompatibleRing K] (hK : IsPRC K) (hb : IsBounded K) :
    (Language.ring.completeTheory K).IsNTP2 := by
  by_contra hT
  obtain ⟨β, φ, k, N, B, U, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, σ, σ', a, d, hN, hU, hNU,
    hBU, hσ, ha, hφ, hk⟩ := exists_row_of_charP p hT
  have hKp := hK.hasHypersurfacePoints
  choose j g hj hga hgd hgi using fun S : Finset U =>
    exists_algHom_shift_of_charP p hKp hb hN hU hNU hBU σ σ' hσ S k
  -- The homomorphisms to the ultrapower.
  let D : Ultrafilter (Finset U) := Ultrafilter.of atTop
  have hD : (D : Filter (Finset U)) ≤ atTop := Ultrafilter.of_le atTop
  let A (S : Finset U) : Subring U := (Algebra.adjoin K (S : Set U)).toSubring
  have hA : ∀ x, ∀ᶠ S in (D : Filter (Finset U)), x ∈ A S := fun x => by
    filter_upwards [hD (eventually_ge_atTop {x})] with S hS
    exact Algebra.subset_adjoin (hS (Finset.mem_singleton_self x))
  choose f hf using fun r : Fin k =>
    exists_ringHom_germ (D : Filter (Finset U)) A (fun S => (g S r : _ →+* N)) hA
  let : Algebra K ((D : Filter (Finset U)).Germ N) :=
    ((Germ.coeRingHom (D : Filter (Finset U))).comp
      ((Pi.constRingHom (Finset U) N).comp (algebraMap K N))).toAlgebra
  have hG : IsElementaryExtension K ((D : Filter (Finset U)).Germ N) := hN.germ D fun _ => rfl
  let f' (r : Fin k) : U →ₐ[K] (D : Filter (Finset U)).Germ N :=
    { f r with commutes' := fun c => hf r _ _ (.of_forall fun S hx => (g S r).commutes c) }
  have hs : ∀ r, IsSeparableHom p (f' r : U →+* (D : Filter (Finset U)).Germ N) := by
    intro r
    by_cases hinf : ∀ n, ∃ x : Fin n → K, LinearIndependentPow p x
    · exact isSeparableHom_germ p hD (fun S => Algebra.subset_adjoin) (hf r)
        fun S => hgi S hinf r
    · exact isSeparableHom_of_not_forall p hinf hU (hG.isSeparableHom p) (f' r)
  -- The values of the homomorphisms.
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact hk 0 Fin.elim0 (fun r => r.elim0) fun r => r.elim0
  classical
  let x₀ (S : Finset U) : N :=
    if h : algebraMap B U a ∈ A S then g S ⟨0, hk0⟩ ⟨_, h⟩ else 0
  have hx₀S : ∀ (S : Finset U) (h : algebraMap B U a ∈ A S), x₀ S = g S ⟨0, hk0⟩ ⟨_, h⟩ :=
    fun S h => dite_eq_left h
  have hx₀ : ∀ r, f' r (algebraMap B U a) = (x₀ : (D : Filter (Finset U)).Germ N) := fun r =>
    hf r _ _ (.of_forall fun S hx => (hga S a ha hx r ⟨0, hk0⟩).trans (hx₀S S hx).symm)
  have hd : ∀ r y, f' r (algebraMap N U (d y)) =
      ((fun S => (σ ^ j S r) (d y) : Finset U → N) : (D : Filter (Finset U)).Germ N) := fun r y =>
    hf r _ _ (.of_forall fun S hx => hgd S r (d y) hx)
  obtain ⟨_, hŁ⟩ := exists_compatibleRing_germ.{u} (U := N) D
  have h₁ : ∀ r, ∀ᶠ S in (D : Filter (Finset U)),
      φ.Realize (Sum.elim (fun _ => x₀ S) fun y => (σ ^ j S r) (d y)) := by
    intro r
    have h₂ := (realize_iff_of_isSeparableHom p hKp hb hU hG (f' r) (hs r) φ _).2 hφ
    have h₃ := (hŁ φ (Sum.elim (fun _ => x₀) fun y S => (σ ^ j S r) (d y))).1 (by
      refine (iff_of_eq (congrArg _ (funext fun w => ?_))).1 h₂
      rcases w with w | w
      · exact hx₀ r
      · exact hd r w)
    filter_upwards [h₃] with S hS
    refine (iff_of_eq (congrArg _ (funext fun w => ?_))).1 hS
    rcases w with w | w <;> rfl
  obtain ⟨S, hS⟩ := (eventually_all.2 h₁).exists
  exact hk (x₀ S) (j S) (hj S) hS

end P0048
