module

public import Formalized.Common.PeanoMathlib.Existence
public import Formalized.P0034.Transfer

/-!
# P0034: models that satisfy the hypotheses

Every completion of Peano arithmetic has a countable recursively saturated model in which the
standard numbers form a strong cut (`P0034.exists_countable_model`).

As in `Formalized.Common.PeanoMathlib.Existence` we take an ultrapower `U` of a given model in which
every countable set of formulas with finitely many parameters is satisfied by one element, if every
finite part of it is. Then `U` has the following property (`P0034.exists_bound_of_forall_realize`):
for every formula `φ(y, x, a)` there is an element `c` above all standard numbers such that for
every standard `n`, if no standard number satisfies `φ(y, n, a)`, then all elements `y` that satisfy
it are larger than `c`. A countable elementary substructure that contains with `a` such an element
`c`, and an element for every recursive type with the parameters `a`, has both properties.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Cardinal
open FFL.FirstOrder (Semiformula ArithmeticSemisentence Rew Rewriting)
open FFL.FirstOrder.Arithmetic (DefFun DefPred IsNonstandardElement)
open scoped FFL.FirstOrder.Arithmetic

namespace P0034

/-- A relation that is defined by a formula without parameters, as a formula of Mathlib in which the
first variable is a bound variable and the others are free variables. -/
theorem exists_boundedFormula {M : Type} [FFL.ORingStructure M] {m : ℕ}
    {P : (Fin (m + 1) → M) → Prop} (hP : DefPred P) :
    ∃ θ : PA.lang.BoundedFormula (Fin m) 1, ∀ (a : Fin m → M) (x : M),
      θ.Realize a ![x] ↔ P (x :> a) := by
  obtain ⟨φ, hφ⟩ := hP
  let ψ : Semiformula ℒₒᵣ (Fin m) 1 :=
    (Rewriting.emb φ : Semiformula ℒₒᵣ (Fin m) (m + 1)) ⇜
      ((.bvar 0 : FFL.FirstOrder.Semiterm ℒₒᵣ (Fin m) 1) :> fun i ↦ .fvar i)
  refine ⟨PA.toFormula ψ true, fun a x ↦ ?_⟩
  rw [← hφ, show (![x] : Fin 1 → M) = ![x] ∘ Fin.rev from
    funext fun i ↦ congrArg ![x] (Subsingleton.elim _ _), PA.realize_toFormula_true]
  simp only [ψ, Semiformula.eval_substs, Semiformula.eval_emb]
  refine iff_of_eq (congrArg (fun e ↦ M ⊧/e φ) (funext fun i ↦ ?_))
  cases i using Fin.cases <;> simp

/-- In a structure that satisfies countable sets of formulas with finitely many parameters, if every
finite part is satisfied, the standard numbers form a strong cut. Here this is said for a relation
`φ(y, x, a)` in the place of a function: some `c` above all standard numbers is smaller than all
elements `y` with `φ(y, n, a)`, for every standard `n` for which no standard number satisfies
`φ(y, n, a)`. -/
theorem exists_bound_of_forall_realize {U : Type} [FFL.ORingStructure U] [U↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (hU : ∀ (m : ℕ) (a : Fin m → U) (q : Set (PA.lang.BoundedFormula (Fin m) 1)), q.Countable →
      (∀ s : Finset (PA.lang.BoundedFormula (Fin m) 1), ↑s ⊆ q →
        ∃ x : U, ∀ φ ∈ s, φ.Realize a ![x]) → ∃ x : U, ∀ φ ∈ q, φ.Realize a ![x])
    {m : ℕ} (φ : PA.lang.Formula (Fin (m + 2))) (a : Fin m → U) :
    ∃ c : U, IsNonstandardElement c ∧ ∀ n : ℕ,
      (∀ k : ℕ, ¬φ.Realize ((k : U) :> (n : U) :> a)) → ∀ y, φ.Realize (y :> (n : U) :> a) →
        c < y := by
  classical
  -- an element that satisfies all formulas that are true for almost all standard numbers
  obtain ⟨c, hc⟩ := hU m a {θ | ∃ N : ℕ, ∀ n ≥ N, θ.Realize a ![(n : U)]}
    ((Set.countable_univ_iff.mpr (PA.code_injective (m := m) (n := 1)).countable).mono
      (Set.subset_univ _)) fun s hs ↦ by
        choose! N hN using hs
        exact ⟨(s.sup N : ℕ), fun θ hθ ↦ hN hθ _ (Finset.le_sup hθ)⟩
  have key {P : (Fin (m + 1) → U) → Prop} (hP : DefPred P) (N : ℕ)
      (h : ∀ k ≥ N, P ((k : U) :> a)) : P (c :> a) := by
    obtain ⟨θ, hθ⟩ := exists_boundedFormula hP
    exact (hθ a c).mp (hc θ ⟨N, fun k hk ↦ (hθ a _).mpr (h k hk)⟩)
  refine ⟨c, fun n ↦ ?_, fun n hkn y hy ↦ ?_⟩
  · exact key (P := fun v ↦ (n : U) < v 0) (by show_definable) (n + 1) fun k hk ↦ by
      simpa using hk
  · obtain ⟨ψ, rfl⟩ := PA.toFormula_surjective (ξ := Fin (m + 2)) (n := 0) φ
    have hψ : DefPred fun v : Fin (m + 2) → U ↦ U ⊧/v (PA.bindVars ψ) := ⟨_, fun _ ↦ Iff.rfl⟩
    have h := key (P := fun v ↦ ∀ y, U ⊧/(y :> (n : U) :> fun i ↦ v i.succ) (PA.bindVars ψ) →
      v 0 < y) (by show_definable) 0 fun k _ y hy ↦ by
        by_contra hk
        obtain ⟨k', rfl⟩ := FFL.FirstOrder.Arithmetic.eq_nat_of_le_nat (not_lt.mp hk)
        exact hkn k' ((PA.eval_bindVars ψ _).mp hy)
    exact h y ((PA.eval_bindVars ψ _).mpr hy)

/-- A language with function symbols for the witnesses: one for every recursive type, and one for
every formula that defines a relation. -/
def boundLang : Language := ⟨fun m ↦ PA.RecType m ⊕ PA.lang.Formula (Fin (m + 2)), fun _ ↦ Empty⟩

theorem card_sum_boundLang : (PA.lang.sum boundLang).card ≤ ℵ₀ := by
  have h₀ (m : ℕ) : Countable (PA.lang.Formula (Fin (m + 2))) :=
    (PA.code_injective (m := m + 2) (n := 0)).countable
  have h₁ (n : ℕ) : Countable ((PA.lang.sum boundLang).Functions n) :=
    inferInstanceAs (Countable (PA.Func n ⊕ (PA.RecType n ⊕ PA.lang.Formula (Fin (n + 2)))))
  have h₂ (n : ℕ) : Countable ((PA.lang.sum boundLang).Relations n) :=
    inferInstanceAs (Countable (PA.Rel n ⊕ Empty))
  exact Cardinal.mk_le_aleph0_iff.mpr (inferInstanceAs (Countable (_ ⊕ _)))

/-- It is enough to check the condition on functions for relations `φ(y, x, a)`. -/
theorem isStrongCut_of_forall_formula {S : Type} [i : PA.Model S]
    (h : ∀ (m : ℕ) (φ : PA.lang.Formula (Fin (m + 2))) (a : Fin m → S), ∃ c : S,
      (∀ n : ℕ, (n : S) < c) ∧ ∀ n : ℕ, (∀ k : ℕ, ¬φ.Realize ((k : S) :> (n : S) :> a)) →
        ∀ y, φ.Realize (y :> (n : S) :> a) → c < y) :
    PA.IsStrongCut (Set.range ((↑) : ℕ → S)) := by
  classical
  have := PA.models_peano S
  refine ⟨⟨0, by simp⟩, ?_, ?_, fun f hf ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, by simp⟩
  · rintro _ ⟨n, rfl⟩ y hy
    have hn (n : ℕ) := PA.natCast_congr (M := S) (PA.modelOfPeano S).toCommSemiring
      i.toCommSemiring rfl rfl rfl n
    obtain ⟨m, hm⟩ := FFL.FirstOrder.Arithmetic.eq_nat_of_lt_nat (hy.trans_eq (hn n).symm)
    exact ⟨m, (hm.trans (hn m)).symm⟩
  · obtain ⟨A, -, hA⟩ := Set.definable_iff_finitely_definable.mp hf
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hA
    let e := A.equivFin
    let g : (A : Set S) ⊕ Fin 2 → Fin (A.card + 2) := Sum.elim (fun x ↦ (e x).succ.succ) ![1, 0]
    obtain ⟨c, hc, hc'⟩ := h A.card (φ.relabel g) fun i ↦ (e.symm i : S)
    have key (x y : S) : (φ.relabel g).Realize (y :> x :> fun i ↦ (e.symm i : S)) ↔ f x = y := by
      refine Formula.realize_relabel.trans (Iff.trans ?_ (Set.ext_iff.mp hφ ![x, y]).symm)
      refine iff_of_eq (congrArg φ.Realize (funext fun z ↦ ?_))
      rcases z with z | z
      · simp [g]
      · revert z
        exact Fin.forall_fin_two.mpr ⟨by simp [g], by simp [g]⟩
    refine ⟨c, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact hc n
    · rintro _ ⟨n, rfl⟩
      by_cases hn : f n ∈ Set.range ((↑) : ℕ → S)
      · exact .inl hn
      · exact .inr (hc' n (fun k hk ↦ hn ⟨k, ((key _ _).mp hk).symm⟩) _ ((key _ _).mpr rfl))

/-- An elementary embedding maps every natural number to itself. -/
theorem map_natCast {S U : Type} [PA.Model S] [PA.Model U] (j : S ↪ₑ[PA.lang] U) (n : ℕ) :
    j (n : S) = n := by
  have h₀ : j 0 = 0 := (j.map_fun (PA.Func.zero : PA.lang.Functions 0) ![]).trans rfl
  have h₁ : j 1 = 1 := (j.map_fun (PA.Func.one : PA.lang.Functions 0) ![]).trans rfl
  have h (x y : S) : j (x + y) = j x + j y :=
    (j.map_fun (PA.Func.add : PA.lang.Functions 2) ![x, y]).trans rfl
  induction n with
  | zero => simpa using h₀
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, h, ih, h₁]

/-- A recursively saturated elementary submodel `S` of `U` that contains for all its tuples the
bounds of `P0034.exists_bound_of_forall_realize` has the two properties. -/
theorem exists_model_of_embedding {K : Type} [PA.Model K] {S : Type} [PA.lang.Structure S]
    (hc : Countable S) (hr : PA.IsRecursivelySaturated S) (h : K ≅[PA.lang] S) {U : Type}
    [PA.Model U] (j : S ↪ₑ[PA.lang] U)
    (hb : ∀ (m : ℕ) (φ : PA.lang.Formula (Fin (m + 2))) (a : Fin m → S), ∃ c : S,
      (∀ n : ℕ, (n : U) < j c) ∧ ∀ n : ℕ, (∀ k : ℕ, ¬φ.Realize ((k : U) :> (n : U) :> j ∘ a)) →
        ∀ y, φ.Realize (y :> (n : U) :> j ∘ a) → j c < y) :
    ∃ (M : Type) (_ : PA.Model M), Countable M ∧ PA.IsRecursivelySaturated M ∧
      PA.IsStrongCut (Set.range ((↑) : ℕ → M)) ∧ (K ≅[PA.lang] M) := by
  obtain ⟨m, rfl⟩ := PA.exists_model_eq h
  have hlt (x y : S) : j x < j y ↔ x < y :=
    j.map_rel (PA.Rel.lt : PA.lang.Relations 2) ![x, y]
  have hcons {n : ℕ} (x y : S) (a : Fin n → S) : j ∘ (x :> y :> a) = j x :> j y :> j ∘ a := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  refine ⟨S, m, hc, hr, isStrongCut_of_forall_formula fun m φ a ↦ ?_, h⟩
  obtain ⟨c, hc₁, hc₂⟩ := hb m φ a
  refine ⟨c, fun n ↦ ?_, fun n hn y hy ↦ ?_⟩
  · rw [← hlt, map_natCast]
    exact hc₁ n
  · rw [← hlt]
    refine hc₂ n (fun k hk ↦ hn k ?_) _ ?_
    · rw [← j.map_formula, hcons, map_natCast, map_natCast]
      exact hk
    · rw [← j.map_formula, hcons, map_natCast] at hy
      exact hy

/-- **The hypotheses can be satisfied.** For every model `K` of Peano arithmetic there is a
countable recursively saturated model that satisfies the same sentences and in which the standard
numbers form a strong cut. -/
theorem exists_countable_model (K : Type) [PA.Model K] :
    ∃ (M : Type) (_ : PA.Model M), Countable M ∧ PA.IsRecursivelySaturated M ∧
      PA.IsStrongCut (Set.range ((↑) : ℕ → M)) ∧ (K ≅[PA.lang] M) := by
  classical
  obtain ⟨U, iU, hKU, hU⟩ :=
    PA.exists_elementarilyEquivalent_forall_realize (L := PA.lang) K
  obtain ⟨mU, rfl⟩ := PA.exists_model_eq hKU
  have : Infinite U := Infinite.of_injective _ (Nat.cast_injective (R := U))
  -- the witnesses for the recursive types and for the bounds
  let w {m : ℕ} (q : PA.RecType m) (a : Fin m → U) : U :=
    if h : ∃ x : U, ∀ φ ∈ q.1, φ.Realize a ![x] then h.choose else 0
  have hb (m : ℕ) (φ : PA.lang.Formula (Fin (m + 2))) (a : Fin m → U) : ∃ c : U,
      (∀ n : ℕ, (n : U) < c) ∧ ∀ n : ℕ, (∀ k : ℕ, ¬φ.Realize ((k : U) :> (n : U) :> a)) →
        ∀ y, φ.Realize (y :> (n : U) :> a) → c < y := by
    have := PA.models_peano U
    have hn (n : ℕ) := PA.natCast_congr (M := U) (PA.modelOfPeano U).toCommSemiring
      mU.toCommSemiring rfl rfl rfl n
    obtain ⟨c, hc, hc'⟩ := exists_bound_of_forall_realize hU φ a
    refine ⟨c, (PA.isNonstandardElement_iff c).mp hc, fun n h y hy ↦ hc' n (fun k hk ↦ h k ?_) y ?_⟩
    · simpa only [hn] using hk
    · simpa only [hn] using hy
  choose b hb₁ hb₂ using hb
  let : boundLang.Structure U :=
    ⟨fun f a ↦ Sum.elim (fun q ↦ w q a) (fun φ ↦ b _ φ a) f, fun r ↦ r.elim⟩
  obtain ⟨S, -, hS⟩ := exists_elementarySubstructure_card_eq (PA.lang.sum boundLang) (∅ : Set U)
    aleph0.{0} le_rfl (by simp) (by simpa using card_sum_boundLang) (by simp)
  let ι : PA.lang →ᴸ PA.lang.sum boundLang := LHom.sumInl
  let : PA.lang.Structure S := ι.reduct S
  have hSU {m n : ℕ} (φ : PA.lang.BoundedFormula (Fin m) n) (a : Fin m → S) (x : Fin n → S) :
      φ.Realize (fun i ↦ (a i : U)) (fun i ↦ (x i : U)) ↔ φ.Realize a x := by
    have h := S.subtype.map_boundedFormula (ι.onBoundedFormula φ) a x
    rwa [LHom.realize_onBoundedFormula, LHom.realize_onBoundedFormula] at h
  let j : S ↪ₑ[PA.lang] U := ⟨fun x ↦ x, fun n φ x ↦ by
    have h := S.subtype.map_formula (ι.onFormula φ) x
    rwa [LHom.realize_onFormula, LHom.realize_onFormula] at h⟩
  have vec_eq (x : S) : (fun i ↦ ((![x] : Fin 1 → S) i : U)) = ![(x : U)] :=
    funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  refine exists_model_of_embedding (Cardinal.mk_le_aleph0_iff.mp (by simpa using hS.le))
    (fun m a q hq hfin ↦ ?_) (hKU.trans j.elementarilyEquivalent.symm) j fun m φ a ↦ ?_
  · have h : ∃ x : U, ∀ φ ∈ q, φ.Realize (fun i ↦ (a i : U)) ![x] :=
      hU m _ q ((Set.countable_univ_iff.mpr
        (PA.code_injective (m := m) (n := 1)).countable).mono (Set.subset_univ q)) fun s hs ↦ by
          obtain ⟨x, hx⟩ := hfin s hs
          refine ⟨x, fun φ hφ ↦ ?_⟩
          rw [← vec_eq]
          exact (hSU φ a ![x]).mpr (hx φ hφ)
    -- the witness lies in `S`, because `S` is closed under the functions
    let q' : PA.RecType m := ⟨q, hq⟩
    have hw : w q' (fun i ↦ (a i : U)) ∈ S :=
      S.toSubstructure.fun_mem (Sum.inr (Sum.inl q') : (PA.lang.sum boundLang).Functions m) _
        fun i ↦ (a i).2
    refine ⟨⟨_, hw⟩, fun φ hφ ↦ (hSU φ a _).mp ?_⟩
    rw [vec_eq]
    have hw' : w q' (fun i ↦ (a i : U)) = h.choose := dite_eq_left h
    simp only [hw']
    exact h.choose_spec φ hφ
  · have hbS : b m φ (fun i ↦ (a i : U)) ∈ S :=
      S.toSubstructure.fun_mem (Sum.inr (Sum.inr φ) : (PA.lang.sum boundLang).Functions m) _
        fun i ↦ (a i).2
    exact ⟨⟨_, hbS⟩, hb₁ m φ _, hb₂ m φ _⟩

end P0034
