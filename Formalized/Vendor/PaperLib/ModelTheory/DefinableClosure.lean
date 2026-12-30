/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE of PaperLib
(Formalized/Vendor/PaperLib/LICENSE).
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.Order.Closure
import Mathlib.Data.Set.Finite.Lattice

/-!
# Definable and algebraic closure

Copied from PaperLib (<https://github.com/google-deepmind/formal-papers>, Apache-2.0), commit
`a83cc06f`, file `PaperLib/ModelTheory/Stability/DefinableClosure.lean`. The original file has no
copyright header; the one above is the usual header of those files of PaperLib that have one.
Changes: only the closure operators with their laws and their invariance under elementary embeddings
were kept (the first two sections of the file), without the statement that they have finite
character as operators. The proofs were not changed.

## Main declarations

* `FirstOrder.Language.dcl`, `FirstOrder.Language.acl`: definable and algebraic closure in a
  structure `M`, as closure operators on the sets of elements of `M`.
* `FirstOrder.Language.mem_dcl_iff`, `FirstOrder.Language.mem_acl_iff`: `x` lies in `dcl A` if `{x}`
  is definable over `A`, and in `acl A` if it lies in a finite set that is definable over `A`.
* `FirstOrder.Language.dcl_acl`, `FirstOrder.Language.acl_dcl`,
  `FirstOrder.Language.mem_dcl_iff_exists_finset`, `FirstOrder.Language.mem_acl_iff_exists_finset`,
  `FirstOrder.Language.ElementarySubstructure.acl_eq`: laws.
* `FirstOrder.Language.ElementaryEmbedding.image_dcl`,
  `FirstOrder.Language.ElementaryEmbedding.image_acl`: elementary embeddings commute with the
  closures.
-/

@[expose] public section

open Set FirstOrder

namespace FirstOrder.Language

/-! ### 1. Pigeonhole Fiber-Cardinality Formulas and Tuple Definability Helpers -/

section FiberAndDefinability

/- Explicit universe variables parameterize symbol and carrier universes independently. -/
universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Given `φ : L.Formula (β ⊕ Fin 1)` and `k : ℕ`, `fiberCardLeFormula φ k` is the first-order
pigeonhole formula on `β` asserting that `{y : M | φ(u, y)}` has size at most `k`. -/
noncomputable def fiberCardLeFormula {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) :
    L.Formula β :=
  Formula.iAlls (Fin (k + 1))
    ((Formula.iInf fun i : Fin (k + 1) ↦ φ.relabel (Sum.map id (fun _ ↦ i))).imp
      (Formula.iSup fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≠ p.2} ↦
        (Term.var (Sum.inr p.val.1)).equal (Term.var (Sum.inr p.val.2))))

/-- Definitional unfolding of `fiberCardLeFormula φ k`. -/
theorem fiberCardLeFormula_def {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) :
    fiberCardLeFormula φ k =
      Formula.iAlls (Fin (k + 1))
        ((Formula.iInf fun i : Fin (k + 1) ↦ φ.relabel (Sum.map id (fun _ ↦ i))).imp
          (Formula.iSup fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≠ p.2} ↦
            (Term.var (Sum.inr p.val.1)).equal (Term.var (Sum.inr p.val.2)))) := rfl

/-- Realization of `fiberCardLeFormula φ k` at a parameter assignment `u : β → M`. -/
@[simp, grind =]
theorem realize_fiberCardLeFormula {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) (u : β → M) :
    (fiberCardLeFormula φ k).Realize u ↔
      ∀ z : Fin (k + 1) → M,
        (∀ i : Fin (k + 1), φ.Realize (Sum.elim u ![z i])) →
          ∃ i j : Fin (k + 1), i ≠ j ∧ z i = z j := by
  simp only [fiberCardLeFormula, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iInf,
    Formula.realize_iSup, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  refine forall_congr' fun z ↦ imp_congr (forall_congr' fun i ↦ ?_) (by simp [Subtype.exists])
  rw [Formula.realize_relabel]
  exact Eq.to_iff (congr_arg φ.Realize (funext fun x ↦ match x with
    | .inl _ => rfl | .inr j => by simp [Subsingleton.elim j 0]))

private lemma encard_le_nat_iff_forall_fin_succ_exists_eq {α : Type*} {S : Set α} {k : ℕ} :
    S.encard ≤ k ↔
      ∀ z : Fin (k + 1) → α, (∀ i, z i ∈ S) → ∃ i j : Fin (k + 1), i ≠ j ∧ z i = z j := by
  refine ⟨fun hS z hz ↦ ?_, fun h ↦ ?_⟩
  · have hfin : S.Finite := finite_of_encard_le_coe hS
    have hcard : hfin.toFinset.card ≤ k := by exact_mod_cast hfin.encard_eq_coe_toFinset_card ▸ hS
    have hnotinj : ¬ Function.Injective
        (fun i : Fin (k + 1) ↦ (⟨z i, hfin.mem_toFinset.mpr (hz i)⟩ : hfin.toFinset)) :=
      fun hinj ↦ Nat.not_succ_le_self k
        (le_trans (by simpa using Fintype.card_le_of_injective _ hinj) hcard)
    obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hnotinj
    exact ⟨i, j, hij_ne, congr_arg Subtype.val hij_eq⟩
  · have hfin : S.Finite := by
      by_contra h_inf; have : Infinite S := Set.infinite_coe_iff.mpr h_inf
      let emb : Fin (k + 1) ↪ S := Fin.valEmbedding.trans (Infinite.natEmbedding S)
      obtain ⟨i, j, hij, heq⟩ := h (fun i ↦ (emb i).val) (fun i ↦ (emb i).property)
      exact hij (emb.injective (Subtype.ext heq))
    rw [hfin.encard_eq_coe_toFinset_card]; norm_cast; by_contra! hgt
    obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    let e : Fin (k + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hscard])).symm
    obtain ⟨i, j, hij, heq⟩ :=
        h (fun i ↦ (e i).val) fun i ↦ hfin.mem_toFinset.mp (hs (e i).property)
    exact hij (e.injective (Subtype.ext heq))

/-- `fiberCardLeFormula φ k` holds at `u : β → M` iff `{y : M | φ(u, y)}.encard ≤ k`. -/
theorem realize_fiberCardLeFormula_iff_encard_le {β : Type*} (φ : L.Formula (β ⊕ Fin 1))
    (k : ℕ) (u : β → M) :
    (fiberCardLeFormula φ k).Realize u ↔
      {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k := by
  have hfun : ∀ y : M, (![y] : Fin 1 → M) = fun _ ↦ y :=
    fun y ↦ funext fun i ↦ by simp [Subsingleton.elim i 0]
  rw [realize_fiberCardLeFormula, encard_le_nat_iff_forall_fin_succ_exists_eq]
  exact forall_congr' fun z ↦ imp_congr (forall_congr' fun i ↦ by rw [hfun (z i)]; rfl) Iff.rfl

private lemma finite_of_realize_fiberCardLeFormula {β : Type*} {φ : L.Formula (β ⊕ Fin 1)}
    {k : ℕ} {u : β → M} (h : (fiberCardLeFormula φ k).Realize u) :
    {y : M | φ.Realize (Sum.elim u ![y])}.Finite := by
  have hfun : ∀ y : M, (![y] : Fin 1 → M) = fun _ ↦ y :=
    fun y ↦ funext fun i ↦ by simp [Subsingleton.elim i 0]
  refine (finite_of_encard_le_coe ((realize_fiberCardLeFormula_iff_encard_le φ k u).mp h)).subset
    fun y hy ↦ ?_
  simpa only [Set.mem_ofPred, hfun y] using hy

private lemma realize_fiberCardLeFormula_of_card_le {β : Type*} (φ : L.Formula (β ⊕ Fin 1))
    {u : β → M} {D : Set M} (hDfin : D.Finite) {k : ℕ} (hk : hDfin.toFinset.card ≤ k)
    (hsub : ∀ y : M, φ.Realize (Sum.elim u ![y]) → y ∈ D) :
    (fiberCardLeFormula φ k).Realize u := by
  rw [realize_fiberCardLeFormula_iff_encard_le]
  have hfun : ∀ y : M, (fun _ : Fin 1 ↦ y) = ![y] :=
    fun y ↦ funext fun i ↦ by simp [Subsingleton.elim i 0]
  refine (encard_le_encard fun y hy ↦ hsub y (by simpa [← hfun y] using hy)).trans ?_
  rw [hDfin.encard_eq_coe_toFinset_card]; exact_mod_cast hk

private lemma realize_fiberCardLeFormula_mono {β : Type*} {φ : L.Formula (β ⊕ Fin 1)} {k K : ℕ}
    (hk : k ≤ K) {u : β → M} (h : (fiberCardLeFormula φ k).Realize u) :
    (fiberCardLeFormula φ K).Realize u := by
  rw [realize_fiberCardLeFormula_iff_encard_le] at h ⊢
  exact h.trans (by exact_mod_cast hk)

/-- For any parameter-free formula `φ : L.Formula (β ⊕ Fin 1)` and `k : ℕ`, the locus of parameter
tuples `u : β → M` with `{y : M | φ(u, y)}.encard ≤ k` is `∅`-definable in `M`. -/
theorem definable_fiber_encard_le {β : Type*} (φ : L.Formula (β ⊕ Fin 1)) (k : ℕ) :
    (∅ : Set M).Definable L
      {u : β → M | {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k} :=
  Set.empty_definable_iff.mpr ⟨fiberCardLeFormula φ k,
    Set.ext fun u ↦ (realize_fiberCardLeFormula_iff_encard_le φ k u).symm⟩

private lemma definable_pi_of_finite {α : Type*} [Finite α] {A : Set M} {D : α → Set M}
    (hD : ∀ i, A.Definable₁ L (D i)) : A.Definable L {v : α → M | ∀ i, v i ∈ D i} := by
  have hcoord : ∀ i : α, A.Definable L {v : α → M | v i ∈ D i} := fun i ↦ by
    simpa [Set.Definable₁] using (hD i).preimage_comp (fun _ : Fin 1 ↦ i)
  convert Set.definable_iInter_of_finite hcoord using 1; ext v; simp

private lemma definable_realize_swap {α β : Type*} (A : Set M) (φ : L.Formula (β ⊕ α)) :
    A.Definable L {w : α ⊕ β → M | φ.Realize (Sum.elim (w ∘ Sum.inr) (w ∘ Sum.inl))} := by
  refine (Set.empty_definable_iff.mpr ⟨φ.relabel Sum.swap, Set.ext fun w ↦ ?_⟩).mono
    (empty_subset A)
  simp only [Set.mem_ofPred, Formula.realize_relabel]
  exact Eq.to_iff (congr_arg φ.Realize (funext fun x ↦ by cases x <;> rfl))

private lemma definable_of_forall_singleton_definable {α : Type*} {A B : Set M} (hBfin : B.Finite)
    (hB : ∀ b ∈ B, A.Definable₁ L ({b} : Set M)) {S : Set (α → M)} (hS : B.Definable L S) :
    A.Definable L S := by
  have : Finite B := hBfin.to_subtype
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hS
  have hU := definable_pi_of_finite fun b : B ↦ hB b.val b.property
  convert Set.Definable.exists_of_finite
    ((hU.preimage_comp Sum.inr).inter (definable_realize_swap A φ)) using 1
  ext v; simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_preimage, Sum.elim_comp_inr,
    Sum.elim_comp_inl, Set.mem_singleton_iff, ← funext_iff]
  exact ⟨fun hv ↦ ⟨(↑), rfl, hv⟩, fun ⟨_, h, hv⟩ ↦ h ▸ hv⟩

private lemma definable₁_biUnion_fiber_of_definable {A : Set M} {B : Type*} [Finite B]
    {S : Set (B → M)} (hS : A.Definable L S) (φ : L.Formula (B ⊕ Fin 1)) :
    A.Definable₁ L (⋃ u ∈ S, {y : M | φ.Realize (Sum.elim u ![y])}) := by
  rw [Set.Definable₁]
  convert Set.Definable.exists_of_finite
    ((hS.preimage_comp Sum.inr).inter (definable_realize_swap A φ)) using 1
  ext y; simp only [Set.mem_ofPred, Set.mem_iUnion, exists_prop, Set.mem_inter_iff,
    Set.mem_preimage, Sum.elim_comp_inr, Sum.elim_comp_inl]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    rw [← (funext fun i ↦ by simp [Subsingleton.elim i 0] : y = ![y 0])]

private lemma definable₁_iff_exists_formula_sum {A D : Set M} :
    A.Definable₁ L D ↔
      ∃ φ : L.Formula (A ⊕ Fin 1), ∀ y : M, y ∈ D ↔ φ.Realize (Sum.elim (↑) ![y]) := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, fun y ↦ ?_⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ, Set.ext fun v ↦ ?_⟩⟩
  · simpa only [Set.mem_ofPred, Matrix.cons_val_zero] using (congr_arg (![y] ∈ ·) hφ).to_iff
  · have hv : ![v 0] = v := funext fun i ↦ by simp [Subsingleton.elim i 0]
    simpa only [Set.mem_ofPred, hv] using hφ (v 0)

private lemma definable₁_fiber {A : Set M} {α : Type*} (u : α → A) (φ : L.Formula (α ⊕ Fin 1)) :
    A.Definable₁ L {y : M | φ.Realize (Sum.elim (Subtype.val ∘ u) ![y])} := by
  refine definable₁_iff_exists_formula_sum.mpr ⟨φ.relabel (Sum.map u id), fun y ↦ ?_⟩
  simp only [Set.mem_ofPred, Formula.realize_relabel]
  exact Eq.to_iff (congr_arg φ.Realize (funext fun x ↦ match x with
    | .inl _ => rfl | .inr i => by simp [Subsingleton.elim i 0]))

end FiberAndDefinability

/-! ### 2. Definable and Algebraic Closure Operators and Elementary Invariance -/

section ClosureOperators

/- Explicit universe variables parameterize symbol and carrier universes independently. -/
universe u v w w'

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- Model-theoretic definable closure `L.dcl M : ClosureOperator (Set M)`, sending `A ⊆ M` to
`{x : M | A.Definable₁ L {x}}`. -/
def dcl : ClosureOperator (Set M) :=
  ClosureOperator.mk' (fun A ↦ {x : M | A.Definable₁ L {x}})
    (fun _ _ hAB _ hx ↦ Set.Definable.mono hx hAB)
    (fun _ _ hx ↦ Set.Definable.singleton_of_mem L hx)
    (fun _ _ hx ↦ by
      obtain ⟨B, hB, hxB⟩ := Set.definable_iff_finitely_definable.mp hx
      exact definable_of_forall_singleton_definable B.finite_toSet (fun _ hb ↦ hB hb) hxB)

/-- Model-theoretic algebraic closure `L.acl M : ClosureOperator (Set M)`, sending `A ⊆ M` to
`{x : M | ∃ D : Set M, A.Definable₁ L D ∧ D.Finite ∧ x ∈ D}`. -/
def acl : ClosureOperator (Set M) :=
  ClosureOperator.mk' (fun A ↦ {x : M | ∃ D : Set M, A.Definable₁ L D ∧ D.Finite ∧ x ∈ D})
    (fun _ _ hAB _ ⟨D, hD, hfin, hx⟩ ↦ ⟨D, Set.Definable.mono hD hAB, hfin, hx⟩)
    (fun _ x hx ↦ ⟨{x}, Set.Definable.singleton_of_mem L hx, finite_singleton x, mem_singleton x⟩)
    (fun A x ⟨D, hD, hDfin, hxD⟩ ↦ by
      classical
      obtain ⟨B₀, hB, hD₀⟩ := Set.definable_iff_finitely_definable.mp hD
      have : Finite ↥(B₀ : Set M) := B₀.finite_toSet.to_subtype
      obtain ⟨φ, hφ⟩ := definable₁_iff_exists_formula_sum.mp hD₀
      choose E hE hEfin hbE using fun b : ↥(B₀ : Set M) ↦ hB b.property
      let k := hDfin.toFinset.card
      let UP : Set (↥(B₀ : Set M) → M) := {u | ∀ b, u b ∈ E b} ∩
        {u | {y : M | φ.Realize (Sum.elim u (fun _ ↦ y))}.encard ≤ k}
      have hUP_def : A.Definable L UP :=
        (definable_pi_of_finite hE).inter ((definable_fiber_encard_le φ k).mono (empty_subset A))
      have hUP_fin : UP.Finite := (Set.Finite.pi' hEfin).subset inter_subset_left
      refine ⟨⋃ u ∈ UP, {y : M | φ.Realize (Sum.elim u ![y])},
        definable₁_biUnion_fiber_of_definable hUP_def φ,
        hUP_fin.biUnion fun u hu ↦ finite_of_realize_fiberCardLeFormula
          ((realize_fiberCardLeFormula_iff_encard_le φ k u).mpr hu.2),
        mem_iUnion₂.mpr ⟨(↑), ⟨hbE, (realize_fiberCardLeFormula_iff_encard_le φ k _).mp
          (realize_fiberCardLeFormula_of_card_le φ hDfin le_rfl fun y ↦ (hφ y).mpr)⟩,
          (hφ x).mp hxD⟩⟩)

variable {L M}

/-- Definitional evaluation of `L.dcl M` on `A : Set M`. -/
theorem dcl_apply (A : Set M) : L.dcl M A = {x : M | A.Definable₁ L {x}} := rfl

/-- Membership `x ∈ L.dcl M A` holds if and only if `{x}` is `A`-definable in `M`. -/
@[simp, grind =] theorem mem_dcl_iff {A : Set M} {x : M} :
    x ∈ L.dcl M A ↔ A.Definable₁ L {x} := Iff.rfl

/-- A set `A ⊆ M` is `L.dcl M`-closed if and only if `L.dcl M A = A`. -/
@[simp, grind =] theorem isClosed_dcl_iff {A : Set M} :
    (L.dcl M).IsClosed A ↔ L.dcl M A = A := (L.dcl M).isClosed_iff

/-- Definitional evaluation of `L.acl M` on `A : Set M`. -/
theorem acl_apply (A : Set M) :
    L.acl M A = {x : M | ∃ D : Set M, A.Definable₁ L D ∧ D.Finite ∧ x ∈ D} := rfl

/-- Membership `x ∈ L.acl M A` holds if and only if `x` lies in a finite `A`-definable set. -/
@[simp, grind =] theorem mem_acl_iff {A : Set M} {x : M} :
    x ∈ L.acl M A ↔ ∃ D : Set M, A.Definable₁ L D ∧ D.Finite ∧ x ∈ D := Iff.rfl

/-- A set `A ⊆ M` is `L.acl M`-closed if and only if `L.acl M A = A`. -/
@[simp, grind =] theorem isClosed_acl_iff {A : Set M} :
    (L.acl M).IsClosed A ↔ L.acl M A = A := (L.acl M).isClosed_iff

/-- Definable closure is contained in algebraic closure for every parameter set `A ⊆ M`. -/
theorem dcl_subset_acl (A : Set M) : L.dcl M A ⊆ L.acl M A :=
  fun x hx ↦ ⟨{x}, hx, finite_singleton x, mem_singleton x⟩

/-- Pointwise order comparison `(L.dcl M).toOrderHom ≤ (L.acl M).toOrderHom`. -/
theorem dcl_le_acl : (L.dcl M).toOrderHom ≤ (L.acl M).toOrderHom := dcl_subset_acl

/-- Mutual absorption `L.dcl M (L.acl M A) = L.acl M A`. -/
@[simp] theorem dcl_acl (A : Set M) : L.dcl M (L.acl M A) = L.acl M A :=
  Subset.antisymm ((dcl_subset_acl (L.acl M A)).trans ((L.acl M).idempotent A).subset)
    ((L.dcl M).le_closure (L.acl M A))

/-- Mutual absorption `L.acl M (L.dcl M A) = L.acl M A`. -/
@[simp] theorem acl_dcl (A : Set M) : L.acl M (L.dcl M A) = L.acl M A :=
  Subset.antisymm (((L.acl M).monotone (dcl_subset_acl A)).trans ((L.acl M).idempotent A).subset)
    ((L.acl M).monotone ((L.dcl M).le_closure A))

/-- Finite-subset characterization of `L.dcl M`. -/
theorem mem_dcl_iff_exists_finset {A : Set M} {x : M} :
    x ∈ L.dcl M A ↔ ∃ A₀ : Finset M, (A₀ : Set M) ⊆ A ∧ x ∈ L.dcl M (A₀ : Set M) :=
  Set.definable_iff_finitely_definable

/-- Finite-subset characterization of `L.acl M`. -/
theorem mem_acl_iff_exists_finset {A : Set M} {x : M} :
    x ∈ L.acl M A ↔ ∃ A₀ : Finset M, (A₀ : Set M) ⊆ A ∧ x ∈ L.acl M (A₀ : Set M) :=
  ⟨fun ⟨D, hD, hfin, hx⟩ ↦ let ⟨A₀, hA₀, hD₀⟩ := Set.definable_iff_finitely_definable.mp hD
    ⟨A₀, hA₀, D, hD₀, hfin, hx⟩, fun ⟨_, hA₀, hx⟩ ↦ (L.acl M).monotone hA₀ hx⟩

private lemma definable₁_of_finite_of_subset_dcl {A D : Set M} (hfin : D.Finite)
    (hD : D ⊆ L.dcl M A) : A.Definable₁ L D := by
  induction D, hfin using Set.Finite.induction_on with
  | empty => exact Set.definable_empty
  | @insert a s _ _ ih =>
    exact singleton_union ▸ (hD (mem_insert a s)).union (ih fun _ hx ↦ hD (mem_insert_of_mem a hx))

/-- For every parameter set `A ⊆ M`, `(Substructure.closure L A : Set M) ⊆ L.dcl M A`. -/
theorem Substructure.closure_subset_dcl (A : Set M) :
    (Substructure.closure L A : Set M) ⊆ L.dcl M A := by
  rw [Substructure.coe_closure_eq_range_term_realize]
  rintro x ⟨t, rfl⟩
  exact ⟨(Term.var 0).equal (t.relabel Sum.inl).varsToConstants, by ext y; simp⟩

/-- Every elementary substructure `S ≼[L] M` satisfies `L.dcl M (S : Set M) = (S : Set M)`. -/
@[simp] theorem ElementarySubstructure.dcl_eq (S : L.ElementarySubstructure M) :
    L.dcl M (S : Set M) = (S : Set M) :=
  Subset.antisymm (fun x hx ↦ let ⟨_, hyx, hyS⟩ := S.meetsDefinable {x} (singleton_nonempty x) hx
    (mem_singleton_iff.mp hyx) ▸ hyS) ((L.dcl M).le_closure (S : Set M))

/-- Every elementary substructure `S ≼[L] M` satisfies `L.acl M (S : Set M) = (S : Set M)`. -/
@[simp] theorem ElementarySubstructure.acl_eq (S : L.ElementarySubstructure M) :
    L.acl M (S : Set M) = (S : Set M) := by
  refine Subset.antisymm (fun x ⟨D, hD, hfin, hxD⟩ ↦ ?_) ((L.acl M).le_closure (S : Set M))
  classical
  by_contra hxS
  obtain ⟨y, hy_diff, hyS⟩ := S.meetsDefinable (D \ (D ∩ (S : Set M))) ⟨x, hxD, fun h ↦ hxS h.2⟩
    (hD.sdiff (definable₁_of_finite_of_subset_dcl (hfin.subset inter_subset_left)
      (inter_subset_right.trans ((L.dcl M).le_closure (S : Set M)))))
  exact hy_diff.2 ⟨hy_diff.1, hyS⟩

/-- The range of `f : M ↪ₑ[L] N`, bundled as an elementary substructure of `N`. -/
def ElementaryEmbedding.range {N : Type w'} [L.Structure N]
    (f : M ↪ₑ[L] N) : L.ElementarySubstructure N where
  toSubstructure := f.toHom.range
  isElementary' _ φ x := by
    let e : M ≃[L] f.toHom.range := f.toEmbedding.equivRange
    have hcoe : ((↑) : f.toHom.range → N) ∘ x = f ∘ e.symm ∘ x :=
      funext fun i ↦ (congr_arg Subtype.val (e.apply_symm_apply (x i))).symm
    have hx : e ∘ e.symm ∘ x = x := funext fun i ↦ e.apply_symm_apply (x i)
    rw [hcoe, f.map_formula, ← StrongHomClass.realize_formula e, hx]

/-- The underlying set of `f.range` is `Set.range f`. -/
@[simp, grind =] theorem ElementaryEmbedding.coe_range {N : Type w'} [L.Structure N]
    (f : M ↪ₑ[L] N) : (f.range : Set N) = Set.range f := rfl

private lemma ElementaryEmbedding.definable₁_preimage {N : Type w'} [L.Structure N]
    (f : M ↪ₑ[L] N) {A : Set M} {D : Set N} (hD : (f '' A).Definable₁ L D) :
    A.Definable₁ L (f ⁻¹' D) := by
  classical
  let e : A ≃ (f '' A) := _root_.Equiv.Set.image f A f.injective
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hD ⊢
  obtain ⟨φ, hφ⟩ := hD
  refine ⟨φ.relabel (Sum.map ⇑e.symm id), Set.ext fun v ↦ ?_⟩
  simp only [Set.mem_ofPred, Set.mem_preimage, Formula.realize_relabel]
  have hreal : φ.Realize (Sum.elim (Subtype.val : A → M) v ∘ Sum.map ⇑e.symm id) ↔
      φ.Realize (Sum.elim (Subtype.val : f '' A → N) (f ∘ v)) := by
    rw [← f.map_formula]
    exact Eq.to_iff (congr_arg φ.Realize (funext fun x ↦ match x with
      | .inl a => congr_arg Subtype.val (e.apply_symm_apply a) | .inr _ => rfl))
  exact (hreal.trans
    (by simpa [Function.comp_apply] using (congr_arg (f ∘ v ∈ ·) hφ).symm.to_iff)).symm

private lemma ElementaryEmbedding.definable₁_image_of_finite {N : Type w'} [L.Structure N]
    (f : M ↪ₑ[L] N) {A D₀ : Set M} (hD₀ : A.Definable₁ L D₀) (hfin : D₀.Finite) :
    (f '' A).Definable₁ L (f '' D₀) := by
  classical
  let e : A ≃ (f '' A) := _root_.Equiv.Set.image f A f.injective
  obtain ⟨φ, hφ⟩ := definable₁_iff_exists_formula_sum.mp hD₀
  let k := hfin.toFinset.card
  have hcard : (fiberCardLeFormula φ k).Realize (f ∘ (Subtype.val : A → M)) :=
    (f.map_formula _ _).mpr (realize_fiberCardLeFormula_of_card_le φ hfin le_rfl fun y ↦ (hφ y).mpr)
  let ψ : L.Formula ((f '' A) ⊕ Fin 1) := φ.relabel (Sum.map ⇑e id)
  let D : Set N := {y : N | ψ.Realize (Sum.elim (Subtype.val : f '' A → N) ![y])}
  have hD_def : (f '' A).Definable₁ L D := definable₁_fiber id ψ
  have hD_fin : D.Finite := finite_of_realize_fiberCardLeFormula <|
    (realize_fiberCardLeFormula ψ k _).mpr fun z hz ↦ (realize_fiberCardLeFormula φ k _).mp hcard z
      fun i ↦ by have hzi := hz i; simp only [ψ, Formula.realize_relabel] at hzi
                 convert hzi using 1; ext (_ | _) <;> rfl
  have hD_pre : f ⁻¹' D = D₀ := Set.ext fun x ↦ by
    simp only [D, Set.mem_preimage, Set.mem_ofPred, ψ, Formula.realize_relabel]
    refine (?_ : φ.Realize _ ↔ φ.Realize (Sum.elim (Subtype.val : A → M) ![x])).trans (hφ x).symm
    rw [← f.map_formula]; exact Eq.to_iff (congr_arg φ.Realize (funext fun p ↦ match p with
      | .inl _ => rfl | .inr i => by simp [Subsingleton.elim i 0]))
  have hD_eq : D = f '' D₀ := Set.ext fun y ↦ ⟨fun hyD ↦ by
    have hy_acl : y ∈ (f.range : Set N) := f.range.acl_eq ▸
      (L.acl N).monotone (image_subset_range f A) ⟨D, hD_def, hD_fin, hyD⟩
    obtain ⟨x, rfl⟩ := hy_acl; exact ⟨x, hD_pre ▸ hyD, rfl⟩,
    fun ⟨x, hx, hxy⟩ ↦ hxy ▸ mem_preimage.mp (hD_pre.symm ▸ hx)⟩
  exact hD_eq ▸ hD_def

/-- Along `f : M ↪ₑ[L] N`, `f x ∈ L.dcl N (f '' A)` iff `x ∈ L.dcl M A`. -/
theorem ElementaryEmbedding.mem_dcl_image_iff {N : Type w'} [L.Structure N]
    (f : M ↪ₑ[L] N) {A : Set M} {x : M} : f x ∈ L.dcl N (f '' A) ↔ x ∈ L.dcl M A :=
  ⟨fun hfx ↦ by
    have hsingle : f ⁻¹' ({f x} : Set N) = {x} := Set.ext fun _ ↦ by simp [f.injective.eq_iff]
    simpa only [mem_dcl_iff, hsingle] using f.definable₁_preimage hfx,
   fun hx ↦ by simpa only [mem_dcl_iff, image_singleton] using
    f.definable₁_image_of_finite hx (finite_singleton x)⟩

/-- Every elementary embedding `f : M ↪ₑ[L] N` commutes with definable closure:
`L.dcl N (f '' A) = f '' L.dcl M A`. -/
theorem ElementaryEmbedding.image_dcl {N : Type w'} [L.Structure N] (f : M ↪ₑ[L] N) (A : Set M) :
    L.dcl N (f '' A) = f '' L.dcl M A := Set.ext fun y ↦
  ⟨fun hy ↦ let ⟨x, hx⟩ := (f.range.dcl_eq ▸ (L.dcl N).monotone (image_subset_range f A) hy :
    y ∈ (f.range : Set N)); ⟨x, f.mem_dcl_image_iff.mp (hx ▸ hy), hx⟩,
   fun ⟨_, hx, hxy⟩ ↦ hxy ▸ f.mem_dcl_image_iff.mpr hx⟩

/-- Along `f : M ↪ₑ[L] N`, `f x ∈ L.acl N (f '' A)` iff `x ∈ L.acl M A`. -/
theorem ElementaryEmbedding.mem_acl_image_iff {N : Type w'} [L.Structure N]
    (f : M ↪ₑ[L] N) {A : Set M} {x : M} : f x ∈ L.acl N (f '' A) ↔ x ∈ L.acl M A :=
  ⟨fun ⟨D, hD, hfin, hfx⟩ ↦ ⟨f ⁻¹' D, f.definable₁_preimage hD, hfin.preimage f.injective.injOn,
    hfx⟩,
   fun ⟨D₀, hD₀, hfin, hx⟩ ↦ ⟨f '' D₀, f.definable₁_image_of_finite hD₀ hfin, hfin.image f,
    ⟨x, hx, rfl⟩⟩⟩

/-- Every elementary embedding `f : M ↪ₑ[L] N` commutes with algebraic closure:
`L.acl N (f '' A) = f '' L.acl M A`. -/
theorem ElementaryEmbedding.image_acl {N : Type w'} [L.Structure N] (f : M ↪ₑ[L] N) (A : Set M) :
    L.acl N (f '' A) = f '' L.acl M A := Set.ext fun y ↦
  ⟨fun hy ↦ let ⟨x, hx⟩ := (f.range.acl_eq ▸ (L.acl N).monotone (image_subset_range f A) hy :
    y ∈ (f.range : Set N)); ⟨x, f.mem_acl_image_iff.mp (hx ▸ hy), hx⟩,
   fun ⟨_, hx, hxy⟩ ↦ hxy ▸ f.mem_acl_image_iff.mpr hx⟩

/-- Every `L`-isomorphism `e : M ≃[L] N` commutes with definable closure. -/
theorem Equiv.image_dcl {N : Type w'} [L.Structure N] (e : M ≃[L] N) (A : Set M) :
    L.dcl N (e '' A) = e '' L.dcl M A := e.toElementaryEmbedding.image_dcl A

/-- Every `L`-isomorphism `e : M ≃[L] N` commutes with algebraic closure. -/
theorem Equiv.image_acl {N : Type w'} [L.Structure N] (e : M ≃[L] N) (A : Set M) :
    L.acl N (e '' A) = e '' L.acl M A := e.toElementaryEmbedding.image_acl A

/-- Lift an `L`-automorphism `e : M ≃[L] M` fixing `A ⊆ M` pointwise to `M ≃[L[[A]]] M`. -/
def Equiv.withConstants (e : M ≃[L] M) {A : Set M} (heA : ∀ x ∈ A, e x = x) : M ≃[L[[A]]] M where
  toEquiv := e.toEquiv
  map_fun' := fun {m} f x ↦ match f with
    | .inl f => e.map_fun' f x
    | .inr c => match m with | 0 => heA c.val c.property | _ + 1 => isEmptyElim c
  map_rel' := fun {_} R x ↦ match R with | .inl R => e.map_rel' R x | .inr R => isEmptyElim R

/-- Forward evaluation of the constant-expanded automorphism `e.withConstants heA`. -/
@[simp, grind =] theorem Equiv.withConstants_apply (e : M ≃[L] M) {A : Set M}
    (heA : ∀ x ∈ A, e x = x) (x : M) : e.withConstants heA x = e x := rfl

/-- Inverse evaluation of the constant-expanded automorphism `e.withConstants heA`. -/
@[simp, grind =] theorem Equiv.withConstants_symm_apply (e : M ≃[L] M) {A : Set M}
    (heA : ∀ x ∈ A, e x = x) (x : M) : (e.withConstants heA).symm x = e.symm x := rfl

private lemma Equiv.mem_of_definable₁ (e : M ≃[L] M) {A D : Set M} (he : ∀ a ∈ A, e a = a)
    (hD : A.Definable₁ L D) {x : M} (hx : x ∈ D) : e x ∈ D := by
  obtain ⟨φ, hφ⟩ := hD
  have h1 : ![x] ∈ ({v : Fin 1 → M | v 0 ∈ D} : Set (Fin 1 → M)) := hx
  rw [hφ, Set.mem_ofPred, ← StrongHomClass.realize_formula (e.withConstants he) φ] at h1
  have h2 : ![e x] ∈ Set.ofPred φ.Realize := by
    rw [Set.mem_ofPred]; convert h1 using 1; ext i; simp [Subsingleton.elim i 0]
  rwa [← hφ] at h2

/-- Every `L`-automorphism `e : M ≃[L] M` fixing `A` pointwise fixes `L.dcl M A` pointwise. -/
theorem Equiv.dcl_pointwise_fixpoint (e : M ≃[L] M) {A : Set M}
    (he : ∀ a ∈ A, e a = a) {x : M} (hx : x ∈ L.dcl M A) : e x = x :=
  mem_singleton_iff.mp (e.mem_of_definable₁ he hx (mem_singleton x))

/-- Every `L`-automorphism `e : M ≃[L] M` fixing `A` pointwise stabilizes `L.acl M A` setwise. -/
theorem Equiv.acl_setwise_invariant (e : M ≃[L] M) {A : Set M} (he : ∀ a ∈ A, e a = a) :
    e '' L.acl M A = L.acl M A := by
  have hA : e '' A = A := Set.ext fun y ↦
    ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, he x hx], fun hy ↦ ⟨y, hy, he y hy⟩⟩
  rw [← e.image_acl, hA]

end ClosureOperators

end FirstOrder.Language
