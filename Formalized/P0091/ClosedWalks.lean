module

public import Formalized.Common.NSOP1.Basic
public import Formalized.P0091.StrictOrder
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Set.Finite.Range

/-!
# Closed walks

Let `R` be a formula in the variables `(y, y')`. An infinite forward chain for `R` is a sequence
`I₀, I₁, …` of tuples such that `R(Iᵢ; Iⱼ)` is true for all `i < j`, and a closed walk of length `n`
consists of tuples `Y₀, Y₁, …, Yₙ = Y₀` such that `R(Yⱼ; Yⱼ₊₁)` is true for all `j < n`. If a theory
does not have the property SOPₙ, then every formula with an infinite forward chain has a closed walk
of length `n`. Here we show that this is also true for formulas with parameters and for types.

* `FirstOrder.Language.Theory.exists_closedWalk_formula`: formulas with parameters.
* `FirstOrder.Language.Theory.exists_closedWalk`: types over small sets, in a monster model. Suppose
  that all pairs `(Iᵢ, Iⱼ)` with `i < j` have the type of `(u, u')` over `C`. Then there is a closed
  walk of length `n` for this type, and we can choose it such that it starts with `u, u'`.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} {T : L.Theory} {n : ℕ}

/-- Closed walks for formulas in finitely many variables. -/
theorem exists_closedWalk_of_finite (hT : ¬ T.HasStrongOrderProperty n) (hn : 0 < n)
    {M : Type (max u v)} [L.Structure M] [Nonempty M] [M ⊨ T] {V : Type u₁} {P : Type u₂}
    [Finite V] [Finite P] (E : L.Formula ((V ⊕ V) ⊕ P)) {w : P → M} {I : ℕ → V → M}
    (hI : ∀ i j, i < j → E.Realize (Sum.elim (Sum.elim (I i) (I j)) w)) :
    ∃ Y : ℕ → V → M, Y n = Y 0 ∧
      ∀ j < n, E.Realize (Sum.elim (Sum.elim (Y j) (Y (j + 1))) w) := by
  by_contra hno
  -- the formula that says that there is a closed walk
  obtain ⟨ν, hν⟩ := Formula.exists_realize_iff_exists (𝕄 := M) (α := Fin (n + 1) × V) (β := P)
    (Formula.iInf (fun j : Fin n => E.relabel
      (Sum.map (Sum.elim (fun i => (j.castSucc, i)) fun i => (j.succ, i)) id)) ⊓
      Formula.iInf fun i : V =>
        (Term.var (.inl (Fin.last n, i))).equal (Term.var (.inl (0, i))))
  replace hν (w : P → M) : ν.Realize w ↔ ∃ Y : ℕ → V → M, Y n = Y 0 ∧
      ∀ j < n, E.Realize (Sum.elim (Sum.elim (Y j) (Y (j + 1))) w) := by
    simp only [hν, Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel,
      Sum.elim_comp_map, Function.comp_id, Sum.comp_elim, Formula.realize_equal, Term.realize_var,
      Sum.elim_inl]
    constructor
    · rintro ⟨y, hy, hy'⟩
      refine ⟨fun j i => y (⟨min j n, by omega⟩, i), funext fun i => ?_, fun j hj => ?_⟩
      · convert hy' i using 3 <;> simp [Fin.ext_iff]
      · convert hy ⟨j, hj⟩ using 4 <;> ext <;> simp <;> congr 2 <;> simp [Fin.ext_iff] <;> omega
    · rintro ⟨Y, hY, hY'⟩
      exact ⟨fun p => Y p.1 p.2, fun j => hY' j j.2, fun i => congrFun hY i⟩
  -- the formula `R(yz; y'z')`: there is an edge from `y` to `y'`, `z = z'`, and no closed walk
  let R : L.Formula ((V ⊕ P) ⊕ (V ⊕ P)) :=
    E.relabel (Sum.elim (Sum.elim (fun i => .inl (.inl i)) fun i => .inr (.inl i))
      fun i => .inl (.inr i)) ⊓
    ((Formula.iInf fun i : P => (Term.var (.inl (.inr i))).equal (Term.var (.inr (.inr i)))) ⊓
      (ν.relabel fun i => .inl (.inr i)).not)
  have hR (x x' : V ⊕ P → M) : R.Realize (Sum.elim x x') ↔
      E.Realize (Sum.elim (Sum.elim (x ∘ .inl) (x' ∘ .inl)) (x ∘ .inr)) ∧
        x ∘ .inr = x' ∘ .inr ∧ ¬ ν.Realize (x ∘ .inr) := by
    simp only [R, Formula.realize_inf, Formula.realize_iInf, Formula.realize_relabel,
      Sum.comp_elim, Formula.realize_equal, Term.realize_var, Formula.realize_not, funext_iff]
    rfl
  obtain ⟨m, ⟨ε⟩⟩ := Finite.exists_equiv_fin (V ⊕ P)
  refine hT ⟨m, R.relabel (Sum.map ε ε), M, inferInstance, inferInstance, inferInstance,
    ⟨fun i => Sum.elim (I i) w ∘ ε.symm, fun i j hij => ?_⟩, ?_⟩
  · rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc, Function.comp_assoc,
      ε.symm_comp_self, Function.comp_id, Function.comp_id, hR]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, true_and]
    exact ⟨hI i j hij, fun h => hno ((hν w).1 h)⟩
  · rintro ⟨a, ha, h⟩
    simp only [Formula.realize_relabel, Sum.elim_comp_map, hR] at h
    have hw (j : ℕ) (hj : j ≤ n) : (a j ∘ ε) ∘ .inr = (a 0 ∘ ε) ∘ (.inr : P → V ⊕ P) := by
      induction j with
      | zero => rfl
      | succ j ih => exact (h j hj).2.1.symm.trans (ih (Nat.le_of_succ_le hj))
    refine (h 0 hn).2.2 ((hν _).2 ⟨fun j => (a j ∘ ε) ∘ .inl, by simp only [ha], fun j hj => ?_⟩)
    rw [← hw j hj.le]
    exact (h j hj).1

/-- **Closed walks for formulas.** Suppose that `T` does not have the property SOPₙ, for some
`n ≥ 1`. If the formula `π(y, y'; c)` with parameters `c` in a model of `T` has an infinite forward
chain, then it has a closed walk of length `n`. -/
theorem exists_closedWalk_formula (hT : ¬ T.HasStrongOrderProperty n) (hn : 0 < n)
    {M : Type (max u v)} [L.Structure M] [Nonempty M] [M ⊨ T] {δ : Type u₁} {ρ : Type u₂}
    (π : L.Formula ((δ ⊕ δ) ⊕ ρ)) {c : ρ → M} {I : ℕ → δ → M}
    (hI : ∀ i j, i < j → π.Realize (Sum.elim (Sum.elim (I i) (I j)) c)) :
    ∃ Y : ℕ → δ → M, Y n = Y 0 ∧
      ∀ j < n, π.Realize (Sum.elim (Sum.elim (Y j) (Y (j + 1))) c) := by
  classical
  obtain ⟨a, m, f, g, π', -, -, hπ⟩ := π.exists_fin_sum
  replace hπ := hπ M
  -- the finitely many variables, without the distinction between `y` and `y'`
  let f' : Fin a → δ := Sum.elim id id ∘ f
  let s (i : Fin a) : range f' ⊕ range f' :=
    (f i).elim (fun _ => .inl ⟨f' i, i, rfl⟩) fun _ => .inr ⟨f' i, i, rfl⟩
  have hs (y y' : δ → M) : Sum.elim (fun d : range f' => y d) (fun d : range f' => y' d) ∘ s =
      Sum.elim y y' ∘ f := by
    funext i
    rcases h : f i with d | d <;> simp [s, f', h]
  obtain ⟨Y, hY, hY'⟩ := exists_closedWalk_of_finite hT hn (π'.relabel (Sum.map s id))
    (w := c ∘ g) (I := fun i d => I i d) fun i j hij => by
      rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, hs, ← hπ]
      exact hI i j hij
  refine ⟨fun j d => if h : d ∈ range f' then Y j ⟨d, h⟩ else I 0 d, by simp only [hY],
    fun j hj => ?_⟩
  rw [hπ, ← hs]
  have := hY' j hj
  rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] at this
  convert this using 4 <;> · funext d; simp

/-- **Closed walks for types.** Suppose that `T` does not have the property SOPₙ, for some `n ≥ 1`.
Let `u, u'` be small tuples in a monster model of `T`, let `C` be a small set, and let `I₀, I₁, …`
be tuples such that all pairs `(Iᵢ, Iⱼ)` with `i < j` have the type of `(u, u')` over `C`. Then
there is a closed walk `Y₀, Y₁, …, Yₙ = Y₀` that starts with `Y₀ = u` and `Y₁ = u'` such that all
pairs `(Yⱼ, Yⱼ₊₁)` have the type of `(u, u')` over `C`. -/
theorem exists_closedWalk (hT : ¬ T.HasStrongOrderProperty n) (hn : 0 < n) {𝕄 : Type (max u v)}
    [L.Structure 𝕄] {κ : Cardinal.{max u v}} [BigMonster L κ 𝕄] [RegularUncountable κ]
    [Nonempty 𝕄] [𝕄 ⊨ T] {C : Set 𝕄} [SmallerThan κ C] {δ : Type u₁} [SmallerThan κ δ]
    {u₀ u₁ : δ → 𝕄} {I : ℕ → δ → 𝕄}
    (hI : ∀ i j, i < j → L.ConjOver C (Sum.elim u₀ u₁) (Sum.elim (I i) (I j))) :
    ∃ Y : ℕ → δ → 𝕄, Y 0 = u₀ ∧ Y 1 = u₁ ∧ Y n = Y 0 ∧
      ∀ j < n, L.ConjOver C (Sum.elim u₀ u₁) (Sum.elim (Y j) (Y (j + 1))) := by
  classical
  -- the formulas of the type, for every edge, and the condition that the walk is closed
  let P := {π : L.Formula ((δ ⊕ δ) ⊕ C) // π.Realize (Sum.elim (Sum.elim u₀ u₁) (↑))}
  let ψ : (Fin n × P) ⊕ δ → L.Formula ((Fin (n + 1) × δ) ⊕ C) :=
    Sum.elim (fun p => p.2.1.relabel (Sum.map (Sum.elim (fun i => (p.1.castSucc, i))
      fun i => (p.1.succ, i)) id)) fun i =>
        (Term.var (.inl (Fin.last n, i))).equal (Term.var (.inl (0, i)))
  have hψ₁ (y : Fin (n + 1) × δ → 𝕄) (j : Fin n) (π : P) :
      (ψ (.inl (j, π))).Realize (Sum.elim y ((↑) : C → 𝕄)) ↔ π.1.Realize (Sum.elim
        (Sum.elim (fun i => y (j.castSucc, i)) fun i => y (j.succ, i)) (↑)) := by
    simp only [ψ, Sum.elim_inl, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id,
      Sum.comp_elim]
    rfl
  have hψ₂ (y : Fin (n + 1) × δ → 𝕄) (i : δ) :
      (ψ (.inr i)).Realize (Sum.elim y ((↑) : C → 𝕄)) ↔ y (Fin.last n, i) = y (0, i) := by
    simp only [ψ, Sum.elim_inr, Formula.realize_equal, Term.realize_var, Sum.elim_inl]
  obtain ⟨y, hy⟩ := exists_forall_realize_of_finset (φ := ψ) (d := ((↑) : C → 𝕄)) fun t => by
    -- finitely many formulas of the type
    let π : L.Formula ((δ ⊕ δ) ⊕ C) := Formula.iInf fun p : t.preimage (Sum.inl : Fin n × P → _)
      Sum.inl_injective.injOn => p.1.2.1
    obtain ⟨Y, hY, hY'⟩ := exists_closedWalk_formula hT hn π (I := I) (c := ((↑) : C → 𝕄))
      fun i j hij => Formula.realize_iInf.2 fun p =>
        ((hI i j hij).realize_iff p.1.2.1 fun c => c.2).1 p.1.2.2
    refine ⟨fun p => Y p.1 p.2, fun i hi => ?_⟩
    rcases i with ⟨j, p⟩ | i
    · exact (hψ₁ _ _ _).2 (Formula.realize_iInf.1 (hY' j j.2) ⟨(j, p), Finset.mem_preimage.2 hi⟩)
    · exact (hψ₂ _ _).2 (congrFun hY i)
  let Y (j : ℕ) (i : δ) : 𝕄 := y (⟨min j n, by omega⟩, i)
  have hY (j : ℕ) (hj : j < n) : L.ConjOver C (Sum.elim u₀ u₁) (Sum.elim (Y j) (Y (j + 1))) := by
    refine conjOver_iff_sameTypeOver.2 (.of_forall_imp fun π hπ => ?_)
    convert (hψ₁ y ⟨j, hj⟩ ⟨π, hπ⟩).1 (hy _) using 4 <;> simp only [Y] <;> congr 2 <;>
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;> omega
  -- an automorphism moves the first two members to `u₀` and `u₁`
  obtain ⟨σ, hσ, h⟩ := hY 0 hn
  refine ⟨fun j => σ.symm ∘ Y j, ?_, ?_, ?_, fun j hj => ?_⟩
  · have := congrArg (· ∘ Sum.inl) h
    simp only [Sum.elim_comp_inl, Function.comp_assoc] at this
    change σ.symm ∘ Y 0 = u₀
    rw [← this, Equiv.symm_comp_comp]
  · have := congrArg (· ∘ Sum.inr) h
    simp only [Sum.elim_comp_inr, Function.comp_assoc] at this
    change σ.symm ∘ Y (0 + 1) = u₁
    rw [← this, Equiv.symm_comp_comp]
  · have : Y n = Y 0 := funext fun i => by
      convert (hψ₂ y i).1 (hy _) using 3 <;> simp [Fin.ext_iff]
    simp only [this]
  · refine (hY j hj).trans ⟨σ.symm, hσ.symm, ?_⟩
    rw [Sum.comp_elim]

end FirstOrder.Language.Theory
