module

public import Formalized.Common.Monster.Saturated
public import Formalized.Common.NSOP1.Basic

/-!
# A copy of a tuple whose type is finitely satisfiable in a model

Let `M` be a small elementary substructure of a saturated structure and `C` a small set. Every
small tuple `w₀` has the same type over `M` as a tuple `w` whose type over `M` and `C` is finitely
satisfiable in `M`: every formula with parameters from `M` and `C` that `w` satisfies is satisfied
by a tuple in `M`
(`FirstOrder.Language.IsSaturated.exists_sameTypeOver_finitelySatisfiable`).
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄]

/-- If a formula with parameters from a model `M` has a solution, then it has a solution in `M`.
The solution may be a tuple with infinitely many entries. -/
theorem IsModelSet.exists_realize_of_realize {M : Set 𝕄} [IsModelSet L M] {γ : Type u₁}
    {β : Type u₂} (φ : L.Formula (γ ⊕ β)) {b : β → 𝕄} (hb : ∀ i, b i ∈ M) {a : γ → 𝕄}
    (ha : φ.Realize (Sum.elim a b)) :
    ∃ a' : γ → 𝕄, (∀ i, a' i ∈ M) ∧ φ.Realize (Sum.elim a' b) := by
  classical
  rcases isEmpty_or_nonempty γ with hγ | ⟨⟨k₀⟩⟩
  · exact ⟨a, fun i => isEmptyElim i, ha⟩
  -- an element of `M`
  obtain ⟨m₀, hm₀, -⟩ := IsModelSet.exists_realize (L := L) (M := M) (α := Unit) (β := Empty)
    (⊤ : L.Formula (Unit ⊕ Empty)) (b := Empty.elim) (fun i => i.elim) (a := fun _ => a k₀)
    (Formula.realize_top.2 trivial)
  let t : Finset γ := φ.freeVarFinset.toLeft
  let g : φ.freeVarFinset → t ⊕ β := fun x =>
    match x with
    | ⟨.inl k, hk⟩ => .inl ⟨k, Finset.mem_toLeft.2 hk⟩
    | ⟨.inr s, _⟩ => .inr s
  let χ : L.Formula (t ⊕ β) := φ.restrictFreeVar g
  have hχ : ∀ x : γ → 𝕄, χ.Realize (Sum.elim (fun k : t => x k) b) ↔
      φ.Realize (Sum.elim x b) := by
    intro x
    refine BoundedFormula.realize_restrictFreeVar _ ?_
    rintro ⟨k | s, hz⟩ <;> rfl
  obtain ⟨a'', ha'', h''⟩ := IsModelSet.exists_realize (M := M) χ hb ((hχ a).2 ha)
  refine ⟨fun k => if hk : k ∈ t then a'' ⟨k, hk⟩ else m₀ (), fun k => ?_, (hχ _).1 ?_⟩
  · by_cases hk : k ∈ t
    · simpa [hk] using ha'' ⟨k, hk⟩
    · simpa [hk] using hm₀ ()
  · convert h'' using 2
    funext ⟨k, hk⟩
    simp [hk]

/-- **A copy whose type is finitely satisfiable in a model.** Let `M` be a small model and `C` a
small set. Every small tuple `w₀` has the same type over `M` as a tuple `w` such that every
formula with parameters from `M` and `C` that `w` satisfies is satisfied by a tuple in `M`. -/
theorem IsSaturated.exists_sameTypeOver_finitelySatisfiable {κ : Cardinal.{w}}
    (h : L.IsSaturated κ 𝕄) (hκ : ℵ₀ ≤ κ) {M C : Set 𝕄} [IsModelSet L M] (hM : #M < κ)
    (hC : #C < κ) {γ : Type u₁} (hγ : lift.{w} #γ < lift.{u₁} κ) (w₀ : γ → 𝕄) :
    ∃ w : γ → 𝕄, L.SameTypeOver M w₀ w ∧
      ∀ (δ : Type u₂) (φ : L.Formula (γ ⊕ δ)) (d : δ → 𝕄), (∀ i, d i ∈ M ∪ C) →
        φ.Realize (Sum.elim w d) → ∃ m : γ → 𝕄, (∀ i, m i ∈ M) ∧ φ.Realize (Sum.elim m d) := by
  classical
  have hP : #(M ∪ C : Set 𝕄) < κ := (mk_union_le _ _).trans_lt (add_lt_of_lt hκ hM hC)
  let incl : M → (M ∪ C : Set 𝕄) := fun c => ⟨c, Or.inl c.2⟩
  let Φ : Set (L.Formula ((M ∪ C : Set 𝕄) ⊕ γ)) :=
    {ψ | ∃ ζ : L.Formula (M ⊕ γ), ζ.Realize (Sum.elim (fun c : M => (c : 𝕄)) w₀) ∧
      ψ = ζ.relabel (Sum.map incl id)} ∪
    {ψ | ∃ χ : L.Formula ((M ∪ C : Set 𝕄) ⊕ γ), (∀ m : γ → 𝕄, (∀ i, m i ∈ M) →
      ¬ χ.Realize (Sum.elim (fun c : (M ∪ C : Set 𝕄) => (c : 𝕄)) m)) ∧ ψ = χ.not}
  have hincl : ∀ x : γ → 𝕄, Sum.elim (fun c : (M ∪ C : Set 𝕄) => (c : 𝕄)) x ∘ Sum.map incl id =
      Sum.elim (fun c : M => (c : 𝕄)) x := by
    intro x
    funext z
    rcases z with z | z <;> rfl
  obtain ⟨w, hw⟩ := h.exists_realize_of_small hκ (ι := (M ∪ C : Set 𝕄)) (J := γ) (lift_lt.2 hP) hγ
    (fun c => (c : 𝕄)) Φ (by
      intro s hs
      let Z : s → L.Formula (M ⊕ γ) := fun ψ =>
        if hψ : ∃ ζ : L.Formula (M ⊕ γ), ζ.Realize (Sum.elim (fun c : M => (c : 𝕄)) w₀) ∧
          (ψ : L.Formula ((M ∪ C : Set 𝕄) ⊕ γ)) = ζ.relabel (Sum.map incl id)
        then hψ.choose else ⊤
      have hZ : (Formula.iInf Z).Realize (Sum.elim (fun c : M => (c : 𝕄)) w₀) := by
        rw [Formula.realize_iInf]
        intro ψ
        by_cases hψ : ∃ ζ : L.Formula (M ⊕ γ),
            ζ.Realize (Sum.elim (fun c : M => (c : 𝕄)) w₀) ∧
            (ψ : L.Formula ((M ∪ C : Set 𝕄) ⊕ γ)) = ζ.relabel (Sum.map incl id)
        · simpa [Z, hψ] using hψ.choose_spec.1
        · simp [Z, hψ]
      have hZ' : ((Formula.iInf Z).relabel Sum.swap).Realize
          (Sum.elim w₀ fun c : M => (c : 𝕄)) := by
        rwa [Formula.realize_relabel, Sum.elim_swap]
      obtain ⟨m, hm, hmZ⟩ := IsModelSet.exists_realize_of_realize (M := M) _ (fun c => c.2) hZ'
      rw [Formula.realize_relabel, Sum.elim_swap, Formula.realize_iInf] at hmZ
      refine ⟨m, fun ψ hψs => ?_⟩
      by_cases hψ : ∃ ζ : L.Formula (M ⊕ γ),
          ζ.Realize (Sum.elim (fun c : M => (c : 𝕄)) w₀) ∧ ψ = ζ.relabel (Sum.map incl id)
      · have h1 := hmZ ⟨ψ, hψs⟩
        simp only [Z, hψ, dite_true] at h1
        rw [hψ.choose_spec.2, Formula.realize_relabel, hincl]
        exact h1
      · rcases hs hψs with h1 | ⟨χ, hχ, rfl⟩
        · exact absurd h1 hψ
        · exact Formula.realize_not.2 (hχ m hm))
  refine ⟨w, ?_, fun δ φ d hd hφ => ?_⟩
  · have key : ∀ φ : L.Formula (γ ⊕ M), φ.Realize (Sum.elim w₀ fun c : M => (c : 𝕄)) →
        φ.Realize (Sum.elim w fun c : M => (c : 𝕄)) := by
      intro φ hφ
      have := hw _ (Or.inl ⟨φ.relabel Sum.swap, by
        rwa [Formula.realize_relabel, Sum.elim_swap], rfl⟩)
      rwa [Formula.realize_relabel, hincl, Formula.realize_relabel, Sum.elim_swap] at this
    refine fun φ => ⟨key φ, fun hφ => ?_⟩
    by_contra hcon
    exact (Formula.realize_not.1 (key φ.not (Formula.realize_not.2 hcon))) hφ
  · by_contra hno
    let χ : L.Formula ((M ∪ C : Set 𝕄) ⊕ γ) :=
      φ.relabel (Sum.elim Sum.inr fun i => Sum.inl ⟨d i, hd i⟩)
    have hχ : ∀ x : γ → 𝕄, χ.Realize (Sum.elim (fun c : (M ∪ C : Set 𝕄) => (c : 𝕄)) x) ↔
        φ.Realize (Sum.elim x d) := by
      intro x
      rw [Formula.realize_relabel]
      refine iff_of_eq (congrArg _ ?_)
      funext z
      rcases z with z | z <;> rfl
    have := hw _ (Or.inr ⟨χ, fun m hm hχm => hno ⟨m, hm, (hχ m).1 hχm⟩, rfl⟩)
    exact (Formula.realize_not.1 this) ((hχ w).2 hφ)

end FirstOrder.Language
