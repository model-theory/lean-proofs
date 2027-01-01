module

public import Formalized.Common.DCF.Defs
public import Formalized.P0117.Defs
public import Formalized.Vendor.PaperLib.ModelTheory.DefinableClosure
import Formalized.P0117.Solutions

/-!
# P0117: the model-theoretic algebraic closure in a differential field

Let `Ω` be a field with a derivation that is linear over `k`, and let `B` be a subset of `Ω` that
contains `k`.

* `P0117.aclField`: the algebraic closure of `B` in the sense of model theory, that is, the set of
  all elements of finite sets that are definable with parameters from `B`. It is a subfield of `Ω`.
* `P0117.stable_aclField`: this field is closed under the derivation.
* `P0117.isAlgClosed_aclField`: if `Ω` is algebraically closed, then this field is algebraically
  closed.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0117

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (δ : Derivation k Ω Ω) {B : Set Ω}

theorem realize_term_mem_acl :
    letI := diffStructure (δ.restrictScalars ℤ)
    ∀ t : diffLang.Term (diffLang.acl Ω B),
      t.realize ((↑) : diffLang.acl Ω B → Ω) ∈ diffLang.acl Ω B := by
  let _ := diffStructure (δ.restrictScalars ℤ)
  intro t
  have h : t.realize ((↑) : diffLang.acl Ω B → Ω) ∈ diffLang.dcl Ω (diffLang.acl Ω B) := by
    refine Substructure.closure_subset_dcl _ ?_
    rw [Substructure.coe_closure_eq_range_term_realize]
    exact ⟨t, rfl⟩
  rwa [dcl_acl] at h

/-- If two terms with parameters that are algebraic over `B` have the same value for only finitely
many elements, then these elements are algebraic over `B`. -/
theorem mem_acl_of_realize_eq {ι : Type*} {c : ι → Ω} :
    letI := diffStructure (δ.restrictScalars ℤ)
    (∀ i, c i ∈ diffLang.acl Ω B) → ∀ (s t : diffLang.Term (ι ⊕ Fin 1)) (S : Set Ω), S.Finite →
      (∀ x : Ω, s.realize (Sum.elim c fun _ => x) = t.realize (Sum.elim c fun _ => x) ↔ x ∈ S) →
        S ⊆ diffLang.acl Ω B := by
  let _ := diffStructure (δ.restrictScalars ℤ)
  intro hc s t S hS h x hx
  refine ((diffLang.acl Ω).idempotent B).subset (mem_acl_iff.2 ⟨S, ?_, hS, hx⟩)
  refine Set.definable_iff_exists_formula_sum.2
    ⟨(s.equal t).relabel (Sum.map (fun i => ⟨c i, hc i⟩) id), ?_⟩
  ext v
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  change v 0 ∈ S ↔ Formula.Realize _ (Sum.elim (fun c : diffLang.acl Ω B => (c : Ω)) v)
  rw [Formula.realize_relabel, Sum.elim_comp_map, Formula.realize_equal, ← h (v 0), hv]
  rfl

/-- Let `k` be contained in the set `B`. The algebraic closure of `B` in the sense of model theory
is a subfield. -/
noncomputable def aclField (hB : Set.range (algebraMap k Ω) ⊆ B) : IntermediateField k Ω :=
  letI := diffStructure (δ.restrictScalars ℤ)
  have key := realize_term_mem_acl δ (B := B)
  { carrier := diffLang.acl Ω B
    add_mem' := fun {x y} hx hy => by
      have h := key (Term.ofPoly (.of 0 + .of 1) ![.var ⟨x, hx⟩, .var ⟨y, hy⟩])
      rw [realize_ofPoly] at h
      simpa using h
    mul_mem' := fun {x y} hx hy => by
      have h := key (Term.ofPoly (.of 0 * .of 1) ![.var ⟨x, hx⟩, .var ⟨y, hy⟩])
      rw [realize_ofPoly] at h
      simpa using h
    algebraMap_mem' := fun c => (diffLang.acl Ω).le_closure B (hB ⟨c, rfl⟩)
    inv_mem' := fun x hx => by
      by_cases h0 : x = 0
      · rw [h0, inv_zero, ← h0]
        exact hx
      refine mem_acl_of_realize_eq δ (c := fun _ : Unit => x) (fun _ => hx)
        (Term.ofPoly (.of 0 * .of 1) ![.var (.inl ()), .var (.inr 0)])
        (Term.ofPoly 1 ![.var (.inl ()), .var (.inr 0)]) {x⁻¹} (Set.finite_singleton _)
          (fun y => ?_) rfl
      rw [realize_ofPoly, realize_ofPoly, map_one, map_mul, FreeCommRing.lift_of,
        FreeCommRing.lift_of]
      exact ⟨fun h => eq_inv_of_mul_eq_one_right h, fun h => by
        rw [h]
        exact mul_inv_cancel₀ h0⟩ }

theorem coe_aclField (hB : Set.range (algebraMap k Ω) ⊆ B) :
    letI := diffStructure (δ.restrictScalars ℤ)
    (aclField δ hB : Set Ω) = diffLang.acl Ω B := rfl

theorem subset_aclField (hB : Set.range (algebraMap k Ω) ⊆ B) : B ⊆ aclField δ hB :=
  letI := diffStructure (δ.restrictScalars ℤ)
  (diffLang.acl Ω).le_closure B

theorem stable_aclField (hB : Set.range (algebraMap k Ω) ⊆ B) : Stable δ (aclField δ hB) := by
  let _ := diffStructure (δ.restrictScalars ℤ)
  intro x hx
  have h := realize_term_mem_acl δ (B := B) (Term.deriv (.var ⟨x, hx⟩))
  rwa [realize_deriv (δ.restrictScalars ℤ)] at h

/-- The algebraic closure of a set in an algebraically closed differential field is an algebraically
closed field. -/
theorem isAlgClosed_aclField [IsAlgClosed Ω] (hB : Set.range (algebraMap k Ω) ⊆ B) :
    IsAlgClosed (aclField δ hB) := by
  let _ := diffStructure (δ.restrictScalars ℤ)
  refine IsAlgClosed.of_exists_root _ fun p hmonic hirr => ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω p hirr.degree_pos.ne'
  have hxB : x ∈ aclField δ hB := by
    obtain ⟨t, ht⟩ := exists_term_aeval (k := aclField δ hB) (n := 1)
      (Polynomial.aeval (MvPolynomial.X 0) p)
    have ht' (y : Ω) : t.realize (Sum.elim (algebraMap (aclField δ hB) Ω) fun _ => y) =
        Polynomial.aeval y p := by
      refine (ht Ω (δ.restrictScalars ℤ) fun _ => y).trans ?_
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    refine mem_acl_of_realize_eq δ (c := algebraMap (aclField δ hB) Ω) (fun c => c.2) t
      (Term.ofPoly 0 fun i : Empty => i.elim)
      (p.rootSet Ω) (p.rootSet_finite Ω) (fun y => ?_) ?_
    · rw [ht', realize_ofPoly, map_zero, Polynomial.mem_rootSet_of_ne hmonic.ne_zero]
    · exact (Polynomial.mem_rootSet_of_ne hmonic.ne_zero).2 hx
  refine ⟨⟨x, hxB⟩, Subtype.ext ?_⟩
  exact (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := Ω)
    (⟨x, hxB⟩ : aclField δ hB) p).symm.trans hx

end P0117
