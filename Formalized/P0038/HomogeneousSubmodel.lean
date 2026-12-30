module

public import Formalized.Common.SameType
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.ModelTheory.Skolem

/-!
# P0038: small elementary submodels with many automorphisms

Let `C` be a structure in which two finite tuples with the same type are always conjugate under an
automorphism. For every infinite cardinal `κ` that is at least the cardinality of the language, a
subset of `C` with at most `κ` elements is contained in an elementary submodel `N` with at most `κ`
elements that has the same property (`P0038.exists_elementarySubstructure_forall_exists_equiv`).

*The proof.* For any two finite tuples `a` and `b` of the same type we choose an automorphism
`σ_{a, b}` of `C` that maps `a` to `b`. Then `N` is the smallest set that contains the given one and
is closed under Skolem functions and under the finitary operations that map `(a, b, x)` to
`σ_{a, b}(x)` and to `σ_{a, b}⁻¹(x)`. If `a` and `b` are in `N`, then `σ_{a, b}` maps `N` onto `N`.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Set
open scoped Cardinal

namespace P0038

/-- Symbols for the operations `(a, b, x) ↦ σ_{a, b}(x)` and `(a, b, x) ↦ σ_{a, b}⁻¹(x)`, where `a`
and `b` are `n`-tuples. -/
inductive ConjSymbol : ℕ → Type
  | fwd (n : ℕ) : ConjSymbol (n + n + 1)
  | bwd (n : ℕ) : ConjSymbol (n + n + 1)

/-- The language with these symbols. -/
def conjLanguage : Language := ⟨ConjSymbol, fun _ => Empty⟩

instance : Countable (Σ n, ConjSymbol n) := by
  let g : ℕ ⊕ ℕ → Σ n, ConjSymbol n := Sum.elim (fun n => ⟨_, .fwd n⟩) fun n => ⟨_, .bwd n⟩
  have hg : Function.Surjective g := by
    rintro ⟨_, ⟨n⟩ | ⟨n⟩⟩
    exacts [⟨.inl n, rfl⟩, ⟨.inr n, rfl⟩]
  exact hg.countable

/-- The operations that are given by a choice of the automorphisms `σ_{a, b}`. -/
@[instance_reducible]
def conjStructure {L : Language.{u, v}} {C : Type w} [L.Structure C]
    (s : ∀ n : ℕ, (Fin n → C) → (Fin n → C) → C ≃[L] C) : conjLanguage.Structure C where
  funMap f x := match f with
    | .fwd n => s n (fun i => x (Fin.castSucc (Fin.castAdd n i)))
        (fun i => x (Fin.castSucc (Fin.natAdd n i))) (x (Fin.last _))
    | .bwd n => (s n (fun i => x (Fin.castSucc (Fin.castAdd n i)))
        (fun i => x (Fin.castSucc (Fin.natAdd n i)))).symm (x (Fin.last _))
  RelMap r := Empty.elim r

/-- **Small elementary submodels with many automorphisms.** Let `C` be a structure in which any two
finite tuples with the same type are conjugate under an automorphism. Let `κ` be an infinite
cardinal that is at least the cardinality of the language, and let `X` be a subset of `C` with at
most `κ` elements. Then there is an elementary submodel `N` of `C` with at most `κ` elements that
contains `X` such that any two finite tuples in `N` with the same type are conjugate under an
automorphism of `C` that maps `N` onto `N`. -/
theorem exists_elementarySubstructure_forall_exists_equiv {L : Language.{u, v}} {C : Type w}
    [L.Structure C] [Nonempty C]
    (hC : ∀ (n : ℕ) (a b : Fin n → C), L.SameType a b → ∃ σ : C ≃[L] C, ∀ i, σ (a i) = b i)
    {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} κ) {X : Set C} (hX : #X ≤ κ) :
    ∃ N : L.ElementarySubstructure C, X ⊆ N ∧ #N ≤ κ ∧
      ∀ (n : ℕ) (a b : Fin n → C), (∀ i, a i ∈ N) → (∀ i, b i ∈ N) → L.SameType a b →
        ∃ σ : C ≃[L] C, (∀ i, σ (a i) = b i) ∧ ∀ x, σ x ∈ N ↔ x ∈ N := by
  classical
  -- the chosen automorphisms
  let s (n : ℕ) (a b : Fin n → C) : C ≃[L] C :=
    if h : L.SameType a b then (hC n a b h).choose else Language.Equiv.refl L C
  have hs {n : ℕ} {a b : Fin n → C} (h : L.SameType a b) (i : Fin n) : s n a b (a i) = b i := by
    simp only [s, h, dite_true]
    exact (hC n a b h).choose_spec i
  let _ : conjLanguage.Structure C := conjStructure s
  -- the closure
  let L₁ : Language := (L.sum L.skolem₁).sum conjLanguage
  let S : L₁.Substructure C := Substructure.closure L₁ X
  let N : L.ElementarySubstructure C :=
    (LHom.sumInl.substructureReduct S).elementarySkolem₁Reduct
  have hNS (x : C) : x ∈ N ↔ x ∈ S := Iff.rfl
  have hmem {n : ℕ} {a b : Fin n → C} (ha : ∀ i, a i ∈ N) (hb : ∀ i, b i ∈ N) {x : C}
      (hx : x ∈ N) : s n a b x ∈ N ∧ (s n a b).symm x ∈ N := by
    let y : Fin (n + n + 1) → C := Fin.snoc (α := fun _ => C) (Fin.append a b) x
    have hya (i : Fin n) : y (Fin.castSucc (Fin.castAdd n i)) = a i :=
      (Fin.snoc_castSucc (α := fun _ => C) _ _ _).trans (Fin.append_left a b i)
    have hyb (i : Fin n) : y (Fin.castSucc (Fin.natAdd n i)) = b i :=
      (Fin.snoc_castSucc (α := fun _ => C) _ _ _).trans (Fin.append_right a b i)
    have hyx : y (Fin.last _) = x := Fin.snoc_last (α := fun _ => C) _ _
    have hy (i : Fin (n + n + 1)) : y i ∈ S := by
      cases i using Fin.lastCases with
      | last => exact hyx ▸ hx
      | cast i =>
        cases i using Fin.addCases with
        | left i => exact hya i ▸ ha i
        | right i => exact hyb i ▸ hb i
    have h₁ : s n (fun i => y (Fin.castSucc (Fin.castAdd n i)))
        (fun i => y (Fin.castSucc (Fin.natAdd n i))) (y (Fin.last _)) ∈ S :=
      S.fun_mem (Sum.inr (ConjSymbol.fwd n) : L₁.Functions _) y hy
    have h₂ : (s n (fun i => y (Fin.castSucc (Fin.castAdd n i)))
        (fun i => y (Fin.castSucc (Fin.natAdd n i)))).symm (y (Fin.last _)) ∈ S :=
      S.fun_mem (Sum.inr (ConjSymbol.bwd n) : L₁.Functions _) y hy
    rw [funext hya, funext hyb, hyx] at h₁ h₂
    exact ⟨h₁, h₂⟩
  refine ⟨N, Substructure.subset_closure, ?_, fun n a b ha hb hab =>
    ⟨s n a b, hs hab, fun x => ⟨fun hx => ?_, fun hx => (hmem ha hb hx).1⟩⟩⟩
  · -- the cardinality of the closure
    have hκ' : ℵ₀ ≤ Cardinal.lift.{max u v} κ := by simpa using hκ
    have hfun : Cardinal.lift.{w} #(Σ i, L₁.Functions i) ≤ Cardinal.lift.{max u v} κ := by
      have h₁ : #(Σ i, L₁.Functions i) = #(Σ i, (L.sum L.skolem₁).Functions i) +
          Cardinal.lift.{max u v} #(Σ i, ConjSymbol i) := by
        let e : (Σ i, L₁.Functions i) ≃ (Σ i, (L.sum L.skolem₁).Functions i) ⊕ Σ i, ConjSymbol i :=
          Equiv.sigmaSumDistrib _ _
        rw [Cardinal.mk_congr e, Cardinal.mk_sum, Cardinal.lift_id'.{0, max u v}]
      rw [h₁, Cardinal.lift_add]
      refine Cardinal.add_le_of_le hκ' ?_ ?_
      · refine (Cardinal.lift_le.2 card_functions_sum_skolem₁_le).trans ?_
        rw [Cardinal.lift_max, Cardinal.lift_aleph0]
        exact max_le hκ' hL
      · refine le_trans ?_ hκ'
        rw [Cardinal.lift_lift, Cardinal.lift_le_aleph0, Cardinal.mk_le_aleph0_iff]
        infer_instance
    rw [← Cardinal.lift_le.{max u v}]
    refine (Substructure.lift_card_closure_le (L := L₁) (s := X)).trans ?_
    exact max_le hκ' (Cardinal.add_le_of_le hκ' (Cardinal.lift_le.2 hX) hfun)
  · have := (hmem ha hb hx).2
    rwa [(s n a b).symm_apply_apply] at this

end P0038
