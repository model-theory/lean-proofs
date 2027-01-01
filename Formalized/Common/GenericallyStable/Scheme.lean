module

public import Formalized.Common.GenericallyStable.Basic
public import Formalized.Common.NSOP1.Basic

/-!
# A generically stable type from definitions over a model

Let `M` be an elementary substructure of `U` and `u` a finite tuple. Suppose that for every formula
`ρ(w; y)` there are a formula `ψ(y; c)` with parameters `c` in `M` and finitely many tuples
`e₁, …, e_N` in `M` such that

* `ρ(u; b)` holds if and only if `ψ(b; c)` holds, for all `b` in `M`, and
* if `ψ(b; c)` holds, then `ρ(eᵢ; b)` holds for some `i`, for all `b` in `U`.

Then `u` realizes over `M` a global type that is generically stable over `M`
(`FirstOrder.Language.GlobalType.exists_isGenericallyStableOver_of_scheme`). The type consists
of the formulas `ρ(w; b)` with `ψ(b; c)`.
-/

@[expose] public section

universe u v w

open FirstOrder

namespace FirstOrder.Language

variable {L : Language.{u, v}} {U : Type w} [L.Structure U]

/-- A formula with parameters from a set `C` uses only finitely many of them. -/
theorem Formula.exists_fin_parameters {β : Type*} {C : Set U} (φ : L.Formula (β ⊕ C)) :
    ∃ (n : ℕ) (χ : L.Formula (β ⊕ Fin n)) (c : Fin n → U), (∀ i, c i ∈ C) ∧
      ∀ x : β → U, χ.Realize (Sum.elim x c) ↔ φ.Realize (Sum.elim x fun s : C => (s : U)) := by
  classical
  let t : Finset C := φ.freeVarFinset.toRight
  let e : t ≃ Fin t.card := t.equivFin
  let c : Fin t.card → U := fun i => ((e.symm i : t) : C)
  let g : φ.freeVarFinset → β ⊕ Fin t.card := fun x =>
    match x with
    | ⟨.inl k, _⟩ => .inl k
    | ⟨.inr s, hs⟩ => .inr (e ⟨s, Finset.mem_toRight.2 hs⟩)
  have hg : ∀ (x : β → U) (z : φ.freeVarFinset),
      Sum.elim x c (g z) = Sum.elim x (fun s : C => (s : U)) z := by
    rintro x ⟨k | s, hz⟩
    · rfl
    · simp [g, c]
  exact ⟨t.card, φ.restrictFreeVar g, c, fun i => ((e.symm i : t) : C).2, fun x =>
    BoundedFormula.realize_restrictFreeVar _ (hg x)⟩

/-- The formula `φ` or its negation. -/
def Formula.signed {γ : Type*} (s : Bool) (φ : L.Formula γ) : L.Formula γ :=
  if s then φ else φ.not

theorem Formula.realize_signed {γ : Type*} {s : Bool} {φ : L.Formula γ} {v : γ → U} :
    (Formula.signed s φ).Realize v ↔ (φ.Realize v ↔ s = true) := by
  cases s <;> simp [Formula.signed]

end FirstOrder.Language

namespace FirstOrder.Language.GlobalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {α : Type} [Finite α]

/-- **A generically stable type from definitions over a model.** -/
theorem exists_isGenericallyStableOver_of_scheme {M : Set U} [IsModelSet L M] {u : α → U}
    (h : ∀ (n : ℕ) (ρ : L.Formula (α ⊕ Fin n)), ∃ (m : ℕ) (ψ : L.Formula (Fin n ⊕ Fin m))
      (c : Fin m → U) (N : ℕ) (e : Fin N → α → U), (∀ i, c i ∈ M) ∧ (∀ i k, e i k ∈ M) ∧
      (∀ b : Fin n → U, (∀ i, b i ∈ M) →
        (ρ.Realize (Sum.elim u b) ↔ ψ.Realize (Sum.elim b c))) ∧
      ∀ b : Fin n → U, ψ.Realize (Sum.elim b c) → ∃ i, ρ.Realize (Sum.elim (e i) b)) :
    ∃ P : L.GlobalType U α, P.IsGenericallyStableOver M ∧ P.Realizes M u := by
  classical
  choose m ψ c N e hc he hi hii using h
  -- finitely many of the definitions, with signs, are satisfied together
  have star : ∀ (I : Type) [Fintype I] (n : I → ℕ) (ρ : ∀ i, L.Formula (α ⊕ Fin (n i)))
      (s : I → Bool) (b : ∀ i, Fin (n i) → U),
      (∀ i, (ψ (n i) (ρ i)).Realize (Sum.elim (b i) (c (n i) (ρ i))) ↔ s i = true) →
      ∃ w : α → U, ∀ i, (ρ i).Realize (Sum.elim w (b i)) ↔ s i = true := by
    intro I _ n ρ s b hb
    by_contra hno
    let Φ : L.Formula ((Σ i, Fin (n i)) ⊕ (Σ i, Fin (m (n i) (ρ i)))) :=
      (Formula.iInf fun i => (Formula.signed (s i) (ψ (n i) (ρ i))).relabel
        (Sum.map (Sigma.mk i) (Sigma.mk i))) ⊓
      (Formula.iExs α (Formula.iInf fun i => (Formula.signed (s i) (ρ i)).relabel
        (Sum.elim Sum.inr fun k => Sum.inl (Sum.inl ⟨i, k⟩)))).not
    have hΦ : ∀ B : (Σ i, Fin (n i)) → U,
        Φ.Realize (Sum.elim B fun x => c (n x.1) (ρ x.1) x.2) ↔
          (∀ i, (ψ (n i) (ρ i)).Realize (Sum.elim (fun k => B ⟨i, k⟩) (c (n i) (ρ i))) ↔
            s i = true) ∧
          ¬ ∃ w : α → U, ∀ i, (ρ i).Realize (Sum.elim w fun k => B ⟨i, k⟩) ↔ s i = true := by
      intro B
      have e1 : ∀ i, Sum.elim B (fun x : Σ i, Fin (m (n i) (ρ i)) => c (n x.1) (ρ x.1) x.2) ∘
          Sum.map (Sigma.mk i) (Sigma.mk i) =
          Sum.elim (fun k => B ⟨i, k⟩) (c (n i) (ρ i)) := by
        intro i
        funext z
        rcases z with z | z <;> rfl
      have e2 : ∀ (i : I) (w : α → U),
          Sum.elim (Sum.elim B fun x : Σ i, Fin (m (n i) (ρ i)) => c (n x.1) (ρ x.1) x.2) w ∘
            Sum.elim Sum.inr (fun k => Sum.inl (Sum.inl ⟨i, k⟩)) =
          Sum.elim w fun k => B ⟨i, k⟩ := by
        intro i w
        funext z
        rcases z with z | z <;> rfl
      simp only [Φ, Formula.realize_inf, Formula.realize_iInf, Formula.realize_not,
        Formula.realize_iExs, Formula.realize_relabel, Formula.realize_signed, e1, e2]
    have h1 : Φ.Realize (Sum.elim (fun x : Σ i, Fin (n i) => b x.1 x.2)
        fun x => c (n x.1) (ρ x.1) x.2) := (hΦ _).2 ⟨hb, hno⟩
    obtain ⟨B', hB', h2⟩ := IsModelSet.exists_realize (M := M) Φ (fun x => hc _ _ x.2) h1
    obtain ⟨h3, h4⟩ := (hΦ B').1 h2
    exact h4 ⟨u, fun i => (hi (n i) (ρ i) _ fun k => hB' ⟨i, k⟩).trans (h3 i)⟩
  -- every formula is an instance of a formula with finitely many parameters
  have hrep : ∀ φ : L.Formula (α ⊕ U), ∃ (n : ℕ) (ρ : L.Formula (α ⊕ Fin n)) (b : Fin n → U),
      ∀ w : α → U, φ.Realize (Sum.elim w id) ↔ ρ.Realize (Sum.elim w b) := by
    intro φ
    obtain ⟨n, χ, b, -, hχ⟩ := Formula.exists_fin_parameters (C := Set.univ)
      (φ.relabel (Sum.map id fun x : U => (⟨x, trivial⟩ : (Set.univ : Set U))))
    refine ⟨n, χ, b, fun w => ?_⟩
    rw [hχ, Formula.realize_relabel]
    exact iff_of_eq (congrArg _ (by
      funext z
      rcases z with z | z <;> rfl))
  let P : L.GlobalType U α :=
    { formulas := {φ | ∃ (n : ℕ) (ρ : L.Formula (α ⊕ Fin n)) (b : Fin n → U),
        (∀ w : α → U, φ.Realize (Sum.elim w id) ↔ ρ.Realize (Sum.elim w b)) ∧
        (ψ n ρ).Realize (Sum.elim b (c n ρ))}
      exists_realize := fun s hs => by
        have hs' : ∀ φ ∈ s, ∃ (n : ℕ) (ρ : L.Formula (α ⊕ Fin n)) (b : Fin n → U),
            (∀ w : α → U, φ.Realize (Sum.elim w id) ↔ ρ.Realize (Sum.elim w b)) ∧
            (ψ n ρ).Realize (Sum.elim b (c n ρ)) := fun φ hφ => hs hφ
        choose! n ρ b h1 h2 using hs'
        obtain ⟨w, hw⟩ := star (Fin s.card) (fun i => n (s.equivFin.symm i).1)
          (fun i => ρ (s.equivFin.symm i).1) (fun _ => true)
          (fun i => b _ (s.equivFin.symm i).2) fun i => by
            simpa using h2 _ (s.equivFin.symm i).2
        have hall : ∀ x : s, (ρ x.1).Realize (Sum.elim w (b x.1 x.2)) := by
          intro x
          obtain ⟨i, rfl⟩ := s.equivFin.symm.surjective x
          simpa using hw i
        exact ⟨w, fun φ hφ => (h1 φ hφ w).2 (hall ⟨φ, hφ⟩)⟩
      mem_or_not_mem := fun φ => by
        obtain ⟨n, ρ, b, hρ⟩ := hrep φ
        by_cases hψ : (ψ n ρ).Realize (Sum.elim b (c n ρ))
        · exact Or.inl ⟨n, ρ, b, hρ, hψ⟩
        · refine Or.inr ⟨n, ρ.not, b, fun w => by simp [hρ w], ?_⟩
          by_contra hψ'
          obtain ⟨w, hw⟩ := star Bool (fun _ => n) (fun i => if i then ρ else ρ.not)
            (fun _ => false) (fun _ => b) fun i => by
              cases i
              · simpa using hψ'
              · simpa using hψ
          have h1 := hw true
          have h2 := hw false
          simp at h1 h2
          exact h1 h2 }
  -- membership is given by the definitions
  have hcont : ∀ (n : ℕ) (ρ : L.Formula (α ⊕ Fin n)) (b : Fin n → U),
      P.Contains ρ b ↔ (ψ n ρ).Realize (Sum.elim b (c n ρ)) := by
    intro n ρ b
    refine ⟨fun hmem => ?_, fun hψ => ⟨n, ρ, b, fun w => contains_iff_realize w, hψ⟩⟩
    obtain ⟨n', ρ', b', h1, h2⟩ := hmem
    by_contra hψ
    obtain ⟨w, hw⟩ := star Bool (fun i => if i then n' else n)
      (fun i => match i with
        | true => ρ'
        | false => ρ) (fun i => i) (fun i => match i with
        | true => b'
        | false => b) fun i => by
          cases i
          · simpa using hψ
          · simpa using h2
    have h3 := hw true
    have h4 := hw false
    simp only [Bool.false_eq_true, iff_false] at h4
    exact h4 ((contains_iff_realize w).1 ((h1 w).2 (h3.2 rfl)))
  refine ⟨P, ⟨fun n ρ => ⟨m n ρ, ψ n ρ, c n ρ, hc n ρ, hcont n ρ⟩, fun s hs => ?_⟩, fun φ hφ => ?_⟩
  · -- finitely satisfiable in `M`: the conjunction belongs to the type
    have hconj : Formula.iInf (fun φ : s => (φ : L.Formula (α ⊕ U))) ∈ P.formulas := by
      by_contra hno
      have hnot := (P.mem_or_not_mem _).resolve_left hno
      obtain ⟨a, ha⟩ := P.exists_realize (insert (Formula.iInf fun φ : s =>
        (φ : L.Formula (α ⊕ U))).not s) (by
          intro φ hφ
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 hφ) with rfl | hφ
          · exact hnot
          · exact hs hφ)
      refine Formula.realize_not.1 (ha _ (Finset.mem_insert_self _ _)) ?_
      rw [Formula.realize_iInf]
      exact fun φ => ha φ.1 (Finset.mem_insert_of_mem φ.2)
    obtain ⟨n, ρ, b, h1, h2⟩ := hconj
    obtain ⟨i, hi'⟩ := hii n ρ b h2
    refine ⟨e n ρ i, he n ρ i, fun φ hφ => ?_⟩
    have := (h1 (e n ρ i)).2 hi'
    rw [Formula.realize_iInf] at this
    exact this ⟨φ, hφ⟩
  · -- `u` realizes the type over `M`
    obtain ⟨n, χ, b, hb, hχ⟩ := Formula.exists_fin_parameters φ
    have h1 : P.Contains χ b := (contains_congr fun a => hχ a).2 hφ
    exact (hχ u).1 ((hi n χ b hb).2 ((hcont n χ b).1 h1))

end FirstOrder.Language.GlobalType
