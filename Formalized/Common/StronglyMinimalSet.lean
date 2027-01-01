module

public import Formalized.Common.SaturatedDefinable
public import Mathlib.ModelTheory.ElementaryMaps

/-!
# New points of definable sets, and a criterion for strongly minimal sets

Let `j : M → N` be an elementary embedding, and let `φ` be a formula in `n` variables with
parameters from `M`. We compare the set that `φ` defines in `M` with the set that it defines in `N`.

* `FirstOrder.Language.ElementaryEmbedding.exists_eq_comp_of_finite`: if `φ` defines a finite set in
  `M`, then `φ` has no new solutions in `N`.
* `FirstOrder.Language.ElementaryEmbedding.exists_realize_of_infinite`: if `φ` defines an infinite
  set in `M`, and `N` is `κ`-saturated for some `κ` that is larger than `M`, then `φ` has a new
  solution in `N`.
* `FirstOrder.Language.ElementaryEmbedding.infinite_and_finite_or_finite_diff`: let `N` be
  `κ`-saturated for some `κ` that is larger than `M`. If `σ` has a new solution in `N`, and any two
  new solutions satisfy the same formulas with parameters from `M`, then the set that `σ` defines in
  `M` is infinite, and each of its definable subsets is finite or has a finite complement in it.
-/

@[expose] public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language.ElementaryEmbedding

variable {L : Language.{u, v}} {M N : Type w} [L.Structure M] [L.Structure N]

theorem exists_realize_sumElim_iff (j : M ↪ₑ[L] N) {α β : Type*} [Finite β]
    (φ : L.Formula (α ⊕ β)) (c : α → M) :
    (∃ x, φ.Realize (Sum.elim (j ∘ c) x)) ↔ ∃ x, φ.Realize (Sum.elim c x) := by
  rw [← Formula.realize_iExs, ← Formula.realize_iExs, j.map_formula]

/-- If a formula defines a finite set in `M`, then it has no new solutions in an elementary
extension of `M`. -/
theorem exists_eq_comp_of_finite (j : M ↪ₑ[L] N) {n : ℕ} {φ : L.Formula (M ⊕ Fin n)}
    (hfin : {x : Fin n → M | φ.Realize (Sum.elim id x)}.Finite) {x : Fin n → N}
    (hx : φ.Realize (Sum.elim j x)) : ∃ y, x = j ∘ y := by
  by_contra h
  have : Finite {x : Fin n → M | φ.Realize (Sum.elim id x)} := hfin
  let ψ : L.Formula (M ⊕ Fin n) := φ ⊓ Formula.iInf
    fun y : {x : Fin n → M | φ.Realize (Sum.elim id x)} =>
      (Formula.iInf fun i : Fin n =>
        (Term.var (Sum.inr i)).equal (Term.var (Sum.inl (y.1 i)))).not
  have key {P : Type w} [L.Structure P] (v : M → P) (x : Fin n → P) :
      ψ.Realize (Sum.elim v x) ↔ φ.Realize (Sum.elim v x) ∧
        ∀ y : {x : Fin n → M | φ.Realize (Sum.elim id x)}, x ≠ v ∘ y.1 := by
    simp only [ψ, Formula.realize_inf, Formula.realize_iInf, Formula.realize_not,
      Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr, ne_eq, funext_iff,
      Function.comp_apply]
  obtain ⟨y, hy⟩ := (j.exists_realize_sumElim_iff ψ id).1
    ⟨x, (key j x).2 ⟨hx, fun y hy => h ⟨y, hy⟩⟩⟩
  have hy' := (key id y).1 hy
  exact hy'.2 ⟨y, hy'.1⟩ rfl

/-- If a formula defines an infinite set in `M`, then it has a new solution in every elementary
extension of `M` that is `κ`-saturated for some `κ` larger than `M`. -/
theorem exists_realize_of_infinite (j : M ↪ₑ[L] N) {κ : Cardinal.{w}} (hN : L.IsSaturated κ N)
    (hκ : ℵ₀ ≤ κ) (hM : #M < κ) {n : ℕ} {φ : L.Formula (M ⊕ Fin n)}
    (hinf : {x : Fin n → M | φ.Realize (Sum.elim id x)}.Infinite) :
    ∃ x : Fin n → N, φ.Realize (Sum.elim j x) ∧ ¬ ∃ y, x = j ∘ y := by
  by_contra! h
  have hS : (univ : Set N).Definable L {x : Fin n → N | φ.Realize (Sum.elim j x)} := by
    refine definable_iff_exists_formula_sum.2
      ⟨φ.relabel (Sum.map (fun m => ⟨j m, mem_univ _⟩) id), ?_⟩
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ (funext fun i => ?_))
    rcases i with i | i <;> rfl
  have hinj : Function.Injective fun y : Fin n → M => j ∘ y := fun y z h =>
    funext fun i => j.injective (congrFun h i)
  have h1 : {x : Fin n → N | φ.Realize (Sum.elim j x)}.Infinite := by
    refine (hinf.image hinj.injOn).mono ?_
    rintro _ ⟨y, hy, rfl⟩
    have h2 := (j.map_formula φ (Sum.elim id y)).2 hy
    rwa [Sum.comp_elim] at h2
  have h2 : #{x : Fin n → N | φ.Realize (Sum.elim j x)} ≤ #(Fin n → M) :=
    (mk_le_mk_of_subset fun x hx => (h x hx).imp fun y hy => hy.symm).trans mk_range_le
  have h3 : #(Fin n → M) < κ := by
    rcases finite_or_infinite M with hfin | hinf
    · exact (mk_lt_aleph0 _).trans_le hκ
    · refine lt_of_le_of_lt ?_ hM
      rw [mk_arrow, mk_fin, lift_natCast, lift_uzero]
      exact power_nat_le (aleph0_le_mk M)
  exact absurd (hN.le_mk_of_definable hκ hS h1) (h2.trans_lt h3).not_ge

/-- **A criterion for strongly minimal sets.** Let `N` be an elementary extension of `M` that is
`κ`-saturated for some `κ` larger than `M`, and let `σ` be a formula with parameters from `M`.
Suppose that `σ` has a new solution in `N`, and that any two new solutions satisfy the same formulas
with parameters from `M`. Then the set `S` that `σ` defines in `M` is infinite, and each definable
subset of `S` is finite or has a finite complement in `S`. -/
theorem infinite_and_finite_or_finite_diff (j : M ↪ₑ[L] N) {κ : Cardinal.{w}}
    (hN : L.IsSaturated κ N) (hκ : ℵ₀ ≤ κ) (hM : #M < κ) {n : ℕ} {σ : L.Formula (M ⊕ Fin n)}
    (hex : ∃ x : Fin n → N, σ.Realize (Sum.elim j x) ∧ ¬ ∃ y, x = j ∘ y)
    (h : ∀ x x' : Fin n → N, σ.Realize (Sum.elim j x) → (¬ ∃ y, x = j ∘ y) →
      σ.Realize (Sum.elim j x') → (¬ ∃ y, x' = j ∘ y) →
        ∀ φ : L.Formula (M ⊕ Fin n), φ.Realize (Sum.elim j x) → φ.Realize (Sum.elim j x')) :
    {x : Fin n → M | σ.Realize (Sum.elim id x)}.Infinite ∧
      ∀ Y ⊆ {x : Fin n → M | σ.Realize (Sum.elim id x)}, (univ : Set M).Definable L Y →
        Y.Finite ∨ ({x : Fin n → M | σ.Realize (Sum.elim id x)} \ Y).Finite := by
  refine ⟨fun hfin => ?_, fun Y hY hdef => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := hex
    exact hx' (j.exists_eq_comp_of_finite hfin hx)
  · by_contra h1
    obtain ⟨h1, h2⟩ := not_or.1 h1
    obtain ⟨φ, hφ⟩ := definable_iff_exists_formula_sum.1 hdef
    have hψ (x : Fin n → M) :
        (φ.relabel (Sum.map (↑) id) : L.Formula (M ⊕ Fin n)).Realize (Sum.elim id x) ↔ x ∈ Y := by
      rw [hφ, mem_ofPred_eq, Formula.realize_relabel]
      refine iff_of_eq (congrArg _ (funext fun i => ?_))
      rcases i with i | i <;> rfl
    obtain ⟨ψ, hψ'⟩ : ∃ ψ, ψ = (φ.relabel (Sum.map (↑) id) : L.Formula (M ⊕ Fin n)) := ⟨_, rfl⟩
    rw [← hψ'] at hψ
    obtain ⟨x, hx, hx'⟩ := j.exists_realize_of_infinite hN hκ hM (φ := ψ ⊓ σ)
      (Set.Infinite.mono (fun x hx => Formula.realize_inf.2 ⟨(hψ x).2 hx, hY hx⟩) h1)
    obtain ⟨z, hz, hz'⟩ := j.exists_realize_of_infinite hN hκ hM (φ := ψ.not ⊓ σ)
      (Set.Infinite.mono (fun x (hx : x ∈ _ \ Y) => Formula.realize_inf.2
        ⟨Formula.realize_not.2 fun hx' => hx.2 ((hψ x).1 hx'), hx.1⟩) h2)
    rw [Formula.realize_inf] at hx hz
    exact Formula.realize_not.1 hz.1 (h x z hx.2 hx' hz.2 hz' ψ hx.1)

end FirstOrder.Language.ElementaryEmbedding
