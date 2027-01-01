module

public import Formalized.Common.Forking
public import Formalized.Common.Indiscernible
public import Formalized.Vendor.PaperLib.ModelTheory.DefinableClosure
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Set.Infinite

/-!
# Forking in strongly minimal theories

Let `T` be a theory such that in every model of `T` a definable set of elements is finite or has a
finite complement. This is true for every strongly minimal theory, and it is the only property that
we use. In a model of `T` the following is true.

* `FirstOrder.Language.Formula.not_forks_of_infinite`: a formula in one variable with infinitely
  many solutions does not fork over any set.
* `FirstOrder.Language.not_typeForks_of_notMem_acl`: if the element `t` is not algebraic over the
  set `B`, then the type of `t` over `B` does not fork over any set.
* `FirstOrder.Language.IsIndiscernibleSeq.not_typeForks`: an indiscernible sequence of different
  elements is a Morley sequence.

The reason is that a finite number of cofinite subsets of an infinite set have a common element. For
the first statement we need that it depends only on the type of the parameter `b` whether a formula
`φ(x; b)` has infinitely many solutions (`FirstOrder.Language.SameType.infinite_realize_iff`).

See K. Tent and M. Ziegler, *A course in model theory*, Section 5.7 and Chapter 7.
-/

@[expose] public section

universe u v w

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {n : ℕ}

/-! ### Formulas with infinitely many solutions -/

/-- A formula `φ(x; b)` in one variable `x` has infinitely many solutions if and only if there is no
number `k` such that `b` satisfies the formula "`φ(x; y)` has at most `k` solutions". -/
theorem infinite_realize_iff_forall_fiberCardLeFormula {M : Type w} [L.Structure M]
    (φ : L.Formula (Fin 1 ⊕ Fin n)) (b : Fin n → M) :
    {x : M | φ.Realize (Sum.elim (fun _ => x) b)}.Infinite ↔
      ∀ k : ℕ, ¬ (fiberCardLeFormula (φ.relabel Sum.swap) k).Realize b := by
  have h : {x : M | φ.Realize (Sum.elim (fun _ => x) b)} =
      {x : M | (φ.relabel Sum.swap).Realize (Sum.elim b fun _ => x)} := by
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel, Sum.elim_swap]
  rw [h, ← encard_eq_top_iff, ENat.eq_top_iff_forall_gt]
  exact forall_congr' fun k => not_le.symm.trans
    (not_congr (realize_fiberCardLeFormula_iff_encard_le _ k b).symm)

/-- Whether a formula in one variable has infinitely many solutions depends only on the type of its
parameters. The parameters may belong to different structures. -/
theorem SameType.infinite_realize_iff {M N : Type*} [L.Structure M] [L.Structure N]
    {b : Fin n → M} {c : Fin n → N} (h : L.SameType b c) (φ : L.Formula (Fin 1 ⊕ Fin n)) :
    {x : M | φ.Realize (Sum.elim (fun _ => x) b)}.Infinite ↔
      {x : N | φ.Realize (Sum.elim (fun _ => x) c)}.Infinite := by
  rw [infinite_realize_iff_forall_fiberCardLeFormula,
    infinite_realize_iff_forall_fiberCardLeFormula]
  exact forall_congr' fun k => not_congr (h _)

/-- The set of the solutions of a formula `φ(x; b)` in one variable is definable over every set that
contains the entries of `b`. -/
theorem definable₁_setOf_realize {M : Type w} [L.Structure M] {A : Set M}
    (φ : L.Formula (Fin 1 ⊕ Fin n)) {b : Fin n → M} (hb : ∀ i, b i ∈ A) :
    A.Definable₁ L {x : M | φ.Realize (Sum.elim (fun _ => x) b)} := by
  refine definable_iff_exists_formula_sum.2
    ⟨φ.relabel (Sum.elim Sum.inr fun i => Sum.inl ⟨b i, hb i⟩), ?_⟩
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel]
  refine iff_of_eq (congrArg φ.Realize (funext ?_))
  rintro (i | i)
  · exact congrArg x (Subsingleton.elim 0 i)
  · rfl

/-! ### Strongly minimal theories -/

variable {T : L.Theory} {M : Type w} [L.Structure M] [M ⊨ T]
  (hT : ∀ (N : Type (max u v w)) [L.Structure N] [Nonempty N] [N ⊨ T] (D : Set N),
    (univ : Set N).Definable₁ L D → D.Finite ∨ Dᶜ.Finite)
include hT

/-- In a model of a strongly minimal theory, a formula in one variable with infinitely many
solutions does not divide over any set. -/
theorem Formula.not_divides_of_infinite {φ : L.Formula (Fin 1 ⊕ Fin n)} {b : Fin n → M}
    (h : {x : M | φ.Realize (Sum.elim (fun _ => x) b)}.Infinite) (C : Set M) :
    ¬ φ.Divides b C := by
  rintro ⟨N, _, e, k, c, hc, hk⟩
  have : N ⊨ T := (e.theory_model_iff T).1 inferInstance
  have hinf (i : ℕ) : {x : N | φ.Realize (Sum.elim (fun _ => x) (c i))}.Infinite :=
    (SameType.infinite_realize_iff ((e.sameType b).trans fun ψ =>
      ((hc i).realize_formula_iff ψ).symm) φ).1 h
  have : Infinite N := infinite_univ_iff.1 ((hinf 0).mono (subset_univ _))
  have hfin : (⋃ i ∈ Finset.range k, {x : N | φ.Realize (Sum.elim (fun _ => x) (c i))}ᶜ).Finite :=
    (Finset.range k).finite_toSet.biUnion fun i _ =>
      (hT N _ (definable₁_setOf_realize φ fun _ => mem_univ _)).resolve_left (hinf i)
  obtain ⟨x, hx⟩ := hfin.exists_notMem
  refine hk (Finset.range k) (Finset.card_range k) ⟨fun _ => x, fun i hi => ?_⟩
  by_contra hx'
  exact hx (mem_biUnion hi hx')

/-- **In a model of a strongly minimal theory, a formula in one variable with infinitely many
solutions does not fork over any set.** -/
theorem Formula.not_forks_of_infinite {φ : L.Formula (Fin 1 ⊕ Fin n)} {b : Fin n → M}
    (h : {x : M | φ.Realize (Sum.elim (fun _ => x) b)}.Infinite) (C : Set M) :
    ¬ φ.Forks b C := by
  rintro ⟨N, _, e, r, m, ψ, d, hψ, hcover⟩
  have : N ⊨ T := (e.theory_model_iff T).1 inferInstance
  refine (SameType.infinite_realize_iff (e.sameType b) φ).1 h ((finite_iUnion
    (f := fun l => {x : N | (ψ l).Realize (Sum.elim (fun _ => x) (d l))}) fun l => ?_).subset
      fun x hx => mem_iUnion.2 (hcover (fun _ => x) hx))
  by_contra hl
  exact not_divides_of_infinite hT hl _ (hψ l)

/-- In a model of a strongly minimal theory, let `t` be an element that is not algebraic over the
set `B`. Then the type of `t` over `B` does not fork over any set. -/
theorem not_typeForks_of_notMem_acl {B : Set M} {t : M} (ht : t ∉ L.acl M B) (C : Set M) :
    ¬ L.TypeForks (fun _ : Fin 1 => t) B C := fun ⟨_, φ, _, hb, hφ, h⟩ =>
  Formula.not_forks_of_infinite hT (fun hfin => ht (mem_acl_iff.2
    ⟨_, definable₁_setOf_realize φ hb, hfin, hφ⟩)) C h

/-- **Indiscernible sequences in strongly minimal theories.** Let `c₀, c₁, …` be different elements
of a model of a strongly minimal theory that form an indiscernible sequence over `C`. Then the type
of `cᵢ` over `C` and the earlier elements does not fork over `C`. In other words, the sequence is a
Morley sequence over `C`. -/
theorem IsIndiscernibleSeq.not_typeForks {C : Set M} {c : ℕ → Fin 1 → M}
    (hc : L.IsIndiscernibleSeq C c) (hinj : Function.Injective fun i => c i 0) (i : ℕ) :
    ¬ L.TypeForks (c i) (C ∪ {x | ∃ j < i, ∃ k, x = c j k}) C := by
  rintro ⟨m, φ, d, hd, hφ, hforks⟩
  -- all later elements of the sequence satisfy the formula, too
  have key (j : ℕ) (hij : i ≤ j) : φ.Realize (Sum.elim (c j) d) := by
    let e (j : ℕ) : Option (Fin i) → ℕ := fun o => o.elim j Fin.val
    have he : ∀ o o', e i o < e i o' ↔ e j o < e j o' := by
      rintro (_ | l) (_ | l') <;> simp [e] <;> omega
    have hs (l : Fin m) : ∃ s : (Option (Fin i) × Fin 1) ⊕ C,
        ∀ j, Sum.elim (fun x : Option (Fin i) × Fin 1 => c (e j x.1) x.2) (fun x : C => (x : M)) s =
          d l := by
      rcases hd l with h | ⟨l', hl', k, h⟩
      · exact ⟨Sum.inr ⟨d l, h⟩, fun _ => rfl⟩
      · exact ⟨Sum.inl (some ⟨l', hl'⟩, k), fun _ => h.symm⟩
    choose s hs using hs
    have hcomp (j : ℕ) : Sum.elim (fun x : Option (Fin i) × Fin 1 => c (e j x.1) x.2)
        (fun x : C => (x : M)) ∘ Sum.elim (fun k => Sum.inl (none, k)) s = Sum.elim (c j) d := by
      funext x
      rcases x with k | l
      · rfl
      · exact hs l j
    have h := (hc.sameTypeOver he).comp (Sum.elim (fun k => Sum.inl (none, k)) s) φ
    rw [hcomp i, hcomp j] at h
    exact h.1 hφ
  refine Formula.not_forks_of_infinite hT (((Ici_infinite i).image hinj.injOn).mono ?_) C hforks
  rintro _ ⟨j, hj, rfl⟩
  have h := key j hj
  rwa [show c j = fun _ => c j 0 from funext fun k => congrArg _ (Subsingleton.elim k 0)] at h

end FirstOrder.Language
