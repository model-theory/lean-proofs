module

public import Formalized.Common.SameType
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# P0048: elementary extensions inside ultrapowers

Let `j : M → N` be an elementary embedding. Then there are an ultrafilter `D` on a set of indices
`t` and maps `v t : N → M` such that every formula with parameters that holds in `N` holds in `M`
for `D`-almost all `t`, after the elements `j m` have been replaced by `m` and the other elements
`n` by `v t n` (`P0048.exists_ultrafilter`). If `M` and `N` are fields, then the maps `v t` together
are a homomorphism from `N` to the ultrapower of `M` (`P0048.exists_ultrapower`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter

universe u v w

namespace P0048

/-- Finitely many formulas that hold in `N` hold in `M` for suitable values of the variables. -/
theorem exists_forall_realize {L : Language.{u, v}} {M N : Type w} [L.Structure M] [L.Structure N]
    [Nonempty M] (j : M ↪ₑ[L] N) (T : Finset (L.Formula (M ⊕ N)))
    (hT : ∀ θ ∈ T, θ.Realize (Sum.elim j id)) :
    ∃ v : N → M, ∀ θ ∈ T, θ.Realize (Sum.elim id v) := by
  classical
  let s : Finset N := T.biUnion fun θ => θ.freeVarFinset.toRight
  have hs : ∀ θ ∈ T, ∀ n, Sum.inr n ∈ θ.freeVarFinset → n ∈ s := fun θ hθ n hn =>
    Finset.mem_biUnion.2 ⟨θ, hθ, Finset.mem_toRight.2 hn⟩
  -- The variables that do not belong to `s` do not occur.
  let e (θ : L.Formula (M ⊕ N)) (x : θ.freeVarFinset) : M ⊕ s :=
    match x with
    | ⟨Sum.inl m, _⟩ => Sum.inl m
    | ⟨Sum.inr n, _⟩ => if h : n ∈ s then Sum.inr ⟨n, h⟩ else Sum.inl (Classical.arbitrary M)
  have hrel : ∀ {P : Type w} [L.Structure P] (a : M → P) (x : N → P), ∀ θ ∈ T,
      (Formula.Realize (θ.restrictFreeVar (e θ)) (Sum.elim a fun n : s => x n) ↔
        θ.Realize (Sum.elim a x)) := by
    intro P _ a x θ hθ
    refine BoundedFormula.realize_restrictFreeVar (Sum.elim a x) ?_
    rintro ⟨m | n, hx⟩
    · rfl
    · simp only [e, dite_eq_left (hs θ hθ n hx), Sum.elim_inr]
  obtain ⟨y, hy⟩ := (j.sameType (id : M → M)).symm.exists_forall_realize_sumElim
    (T.image fun θ => (θ.restrictFreeVar (e θ) : L.Formula (M ⊕ s))) (x := fun n : s => (n : N))
    (by
      intro φ hφ
      obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.1 hφ
      exact (hrel (j ∘ id) id θ hθ).2 (hT θ hθ))
  refine ⟨fun n => if h : n ∈ s then y ⟨n, h⟩ else Classical.arbitrary M, fun θ hθ => ?_⟩
  refine (hrel id _ θ hθ).1 ?_
  have := hy _ (Finset.mem_image_of_mem _ hθ)
  refine (iff_of_eq ?_).1 this
  congr 2
  exact funext fun n : s => by rw [dite_eq_left n.2]

/-- **Łoś's theorem for elementary extensions.** -/
theorem exists_ultrafilter {L : Language.{u, v}} {M N : Type w} [L.Structure M] [L.Structure N]
    [Nonempty M] (j : M ↪ₑ[L] N) : ∃ (ι : Type (max u v w)) (D : Ultrafilter ι) (v : ι → N → M),
      ∀ θ : L.Formula (M ⊕ N), θ.Realize (Sum.elim j id) →
        ∀ᶠ t in (D : Filter ι), θ.Realize (Sum.elim id (v t)) := by
  classical
  let Θ : Type (max u v w) := {θ : L.Formula (M ⊕ N) // θ.Realize (Sum.elim j id)}
  choose v hv using fun t : Finset Θ => exists_forall_realize j
    (t.map (Function.Embedding.subtype _)) fun θ hθ => by
      obtain ⟨θ, -, rfl⟩ := Finset.mem_map.1 hθ
      exact θ.2
  refine ⟨Finset Θ, Ultrafilter.of atTop, v, fun θ hθ => ?_⟩
  refine Ultrafilter.of_le atTop ?_
  filter_upwards [eventually_ge_atTop {(⟨θ, hθ⟩ : Θ)}] with t ht
  exact hv t θ (Finset.mem_map_of_mem _ (ht (Finset.mem_singleton_self _)))

/-- **An elementary extension of a field embeds into an ultrapower.** -/
theorem exists_ultrapower {M N : Type w} [Field M] [Field N] [Ring.CompatibleRing M]
    [Ring.CompatibleRing N] (j : M ↪ₑ[Language.ring] N) :
    ∃ (ι : Type w) (D : Ultrafilter ι) (v : ι → N → M) (f : N →+* (D : Filter ι).Germ M),
      (∀ n, f n = ((fun t => v t n : ι → M) : (D : Filter ι).Germ M)) ∧
      (∀ m : M, f (j m) = ((m : M) : (D : Filter ι).Germ M)) ∧
      ∀ θ : Language.ring.Formula (M ⊕ N), θ.Realize (Sum.elim j id) →
        ∀ᶠ t in (D : Filter ι), θ.Realize (Sum.elim id (v t)) := by
  obtain ⟨ι, D, v, hv⟩ := exists_ultrafilter j
  have key : ∀ (n : N) (s : Language.ring.Term (M ⊕ N)), n = s.realize (Sum.elim j id) →
      (fun t => v t n) =ᶠ[(D : Filter ι)] fun t => s.realize (Sum.elim id (v t)) := by
    intro n s hs
    filter_upwards [hv ((Term.var (Sum.inr n)).equal s) (Formula.realize_equal.2 hs)] with t ht
    exact Formula.realize_equal.1 ht
  let x (n : N) : Language.ring.Term (M ⊕ N) := Term.var (Sum.inr n)
  refine ⟨ι, D, v, { toFun := fun n => ((fun t => v t n : ι → M) : (D : Filter ι).Germ M)
                     map_one' := ?_
                     map_zero' := ?_
                     map_mul' := fun a b => ?_
                     map_add' := fun a b => ?_ }, fun n => rfl, fun m => ?_, hv⟩
  · exact Germ.coe_eq.2 ((key 1 1 (by simp)).trans (.of_eq (by simp)))
  · exact Germ.coe_eq.2 ((key _ (x a * x b) (by simp [x])).trans (.of_eq (by simp [x])))
  · exact Germ.coe_eq.2 ((key 0 0 (by simp)).trans (.of_eq (by simp)))
  · exact Germ.coe_eq.2 ((key _ (x a + x b) (by simp [x])).trans (.of_eq (by simp [x])))
  · exact Germ.coe_eq.2 (key _ (Term.var (Sum.inl m)) rfl)

end P0048
