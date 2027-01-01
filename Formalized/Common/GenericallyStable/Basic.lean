module

public import Formalized.Common.FinitelySatisfiableTypes

/-!
# Generically stable types: definitions and first properties

Let `p` be a global type over a structure `U`, and let `A` be a set, in the applications a model.

* `FirstOrder.Language.GlobalType.IsDefinableOver`: the type `p` is definable over `A`: for every
  formula `φ(x; y)` the set of all `b` such that `φ(x; b)` belongs to `p` is defined by a formula
  with parameters from `A`.
* `FirstOrder.Language.GlobalType.IsGenericallyStableOver`: the type `p` is definable over `A` and
  finitely satisfiable in `A`. In a theory without the independence property this is one of the
  equivalent definitions of generically stable types (P. Simon, *A guide to NIP theories*,
  Theorem 2.29).
* `FirstOrder.Language.GlobalType.realizes_iff_forall_fin`: to realize the restriction of a type
  to a set it is enough to satisfy the formulas with finitely many parameters.
* `FirstOrder.Language.GlobalType.IsDefinableOver.realizes_union_range`: a definable type
  commutes with a finitely satisfiable type (Simon, Lemma 2.23).
-/

@[expose] public section

universe u v w u₁ u₂

namespace FirstOrder.Language.GlobalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {α : Type u₁} {β : Type u₂}
  {p : L.GlobalType U α} {A : Set U}

/-- To realize the restriction of a global type to a set `A` it is enough to satisfy its formulas
with finitely many parameters from `A`. -/
theorem realizes_iff_forall_fin {a : α → U} : p.Realizes A a ↔
    ∀ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (c : Fin n → U), (∀ i, c i ∈ A) → p.Contains φ c →
      φ.Realize (Sum.elim a c) := by
  classical
  refine ⟨fun h n φ c hc hφ => (h.realize_iff φ c hc).1 hφ, fun h φ hφ => ?_⟩
  let t : Finset A := φ.freeVarFinset.toRight
  let e : t ≃ Fin t.card := t.equivFin
  let c : Fin t.card → U := fun i => ((e.symm i : t) : A)
  let g : φ.freeVarFinset → α ⊕ Fin t.card := fun x =>
    match x with
    | ⟨.inl k, _⟩ => .inl k
    | ⟨.inr s, hs⟩ => .inr (e ⟨s, Finset.mem_toRight.2 hs⟩)
  let χ : L.Formula (α ⊕ Fin t.card) := φ.restrictFreeVar g
  have hg : ∀ (a' : α → U) (x : φ.freeVarFinset),
      Sum.elim a' c (g x) = Sum.elim a' (fun s : A => (s : U)) x := by
    rintro a' ⟨k | s, hx⟩
    · rfl
    · simp [g, c]
  have hiff : ∀ a' : α → U, χ.Realize (Sum.elim a' c) ↔
      φ.Realize (Sum.elim a' fun s : A => (s : U)) := fun a' =>
    BoundedFormula.realize_restrictFreeVar _ (hg a')
  have hcont : p.Contains χ c := by
    refine (mem_congr fun a' => ?_).1 hφ
    rw [contains_iff_realize, contains_iff_realize, hiff]
  exact (hiff a).1 (h _ χ c (fun i => ((e.symm i : t) : A).2) hcont)

/-- Whether `φ(x; b)` belongs to a global type depends only on the set that it defines. -/
theorem contains_congr {γ : Type*} {φ : L.Formula (α ⊕ β)} {ψ : L.Formula (α ⊕ γ)} {b : β → U}
    {c : γ → U} (h : ∀ a : α → U, φ.Realize (Sum.elim a b) ↔ ψ.Realize (Sum.elim a c)) :
    p.Contains φ b ↔ p.Contains ψ c :=
  mem_congr fun a => by rw [contains_iff_realize, contains_iff_realize, h]

/-- A global type is closed under conjunctions. -/
theorem contains_of_and {γ δ : Type*} {φ : L.Formula (α ⊕ β)} {ψ : L.Formula (α ⊕ γ)}
    {χ : L.Formula (α ⊕ δ)} {b : β → U} {c : γ → U} {e : δ → U} (hφ : p.Contains φ b)
    (hψ : p.Contains ψ c) (h : ∀ a : α → U, φ.Realize (Sum.elim a b) → ψ.Realize (Sum.elim a c) →
      χ.Realize (Sum.elim a e)) : p.Contains χ e := by
  classical
  by_contra hχ
  rw [← contains_not] at hχ
  obtain ⟨a, ha⟩ := p.exists_realize {φ.relabel (Sum.map id b), ψ.relabel (Sum.map id c),
    χ.not.relabel (Sum.map id e)} (by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hφ
      · exact hψ
      · exact hχ)
  have h1 := (contains_iff_realize a).1 (ha (φ.relabel (Sum.map id b)) (by simp))
  have h2 := (contains_iff_realize a).1 (ha (ψ.relabel (Sum.map id c)) (by simp))
  have h3 := (contains_iff_realize a).1 (ha (χ.not.relabel (Sum.map id e)) (by simp))
  exact Formula.realize_not.1 h3 (h a h1 h2)

variable (p) in
/-- The global type `p` is **definable over** the set `A`: for every formula `φ(x; y)` there is a
formula `ψ(y; c)` with parameters `c` from `A` such that `φ(x; b)` belongs to `p` if and only if
`ψ(b; c)` is true. -/
def IsDefinableOver (A : Set U) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)), ∃ (m : ℕ) (ψ : L.Formula (Fin n ⊕ Fin m))
    (c : Fin m → U), (∀ i, c i ∈ A) ∧ ∀ b : Fin n → U, p.Contains φ b ↔ ψ.Realize (Sum.elim b c)

variable (p) in
/-- The global type `p` is **generically stable over** the set `A`: it is definable over `A` and
finitely satisfiable in `A`. -/
def IsGenericallyStableOver (A : Set U) : Prop :=
  p.IsDefinableOver A ∧ p.IsFinitelySatisfiableIn A

/-- The definition of a formula whose parameters are indexed by any finite type. -/
theorem IsDefinableOver.exists_formula (h : p.IsDefinableOver A) {γ : Type*} [Finite γ]
    (φ : L.Formula (α ⊕ γ)) : ∃ (m : ℕ) (ψ : L.Formula (γ ⊕ Fin m)) (c : Fin m → U),
      (∀ i, c i ∈ A) ∧ ∀ b : γ → U, p.Contains φ b ↔ ψ.Realize (Sum.elim b c) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin γ
  obtain ⟨m, ψ, c, hc, hψ⟩ := h n (φ.relabel (Sum.map id e))
  refine ⟨m, ψ.relabel (Sum.map e.symm id), c, hc, fun b => ?_⟩
  have h1 : p.Contains φ b ↔ p.Contains (φ.relabel (Sum.map id e)) (b ∘ e.symm) :=
    contains_congr fun a => by
      rw [Formula.realize_relabel]
      refine iff_of_eq (congrArg _ ?_)
      funext x
      rcases x with x | x <;> simp
  rw [h1, hψ, Formula.realize_relabel]
  refine iff_of_eq (congrArg _ ?_)
  funext x
  rcases x with x | x <;> simp

/-- A type that is definable over `A` is invariant over `A`. -/
theorem IsDefinableOver.isInvariant (h : p.IsDefinableOver A) : p.IsInvariant A := by
  intro n φ b c hbc
  obtain ⟨m, ψ, d, hd, hψ⟩ := h n φ
  rw [hψ, hψ]
  exact hbc.realize_iff ψ d hd

/-- **A definable type commutes with a finitely satisfiable type** (Simon, Lemma 2.23). Let `p` be
definable over `A` and `q` finitely satisfiable in `A`. If `b` realizes `q` over `A` and `a`
realizes `p` over `A` and `b`, then `b` realizes `q` over `A` and `a`. -/
theorem IsDefinableOver.realizes_union_range [Finite β] {q : L.GlobalType U β}
    (hp : p.IsDefinableOver A) (hq : q.IsFinitelySatisfiableIn A) {a : α → U} {b : β → U}
    (hb : q.Realizes A b) (ha : p.Realizes (A ∪ Set.range b) a) :
    q.Realizes (A ∪ Set.range a) b := by
  classical
  rw [realizes_iff_forall_fin]
  intro n φ c hc hφ
  by_contra hnot
  -- the parameters `c i` that do not belong to `A` are entries of `a`
  let I := {i : Fin n // c i ∈ A}
  have hk : ∀ i : Fin n, c i ∉ A → ∃ k, a k = c i := fun i hi => (hc i).resolve_left hi
  choose k hk using hk
  let ρ : β ⊕ Fin n → α ⊕ (β ⊕ I) := Sum.elim (fun y => .inr (.inl y)) fun i =>
    if h : c i ∈ A then .inr (.inr ⟨i, h⟩) else .inl (k i h)
  let θ : L.Formula (α ⊕ (β ⊕ I)) := φ.relabel ρ
  let cI : I → U := fun i => c i.1
  have hθ : ∀ (a' : α → U) (b' : β → U), θ.Realize (Sum.elim a' (Sum.elim b' cI)) ↔
      φ.Realize (Sum.elim b' fun i => if h : c i ∈ A then c i else a' (k i h)) := by
    intro a' b'
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext x
    rcases x with y | i
    · rfl
    · by_cases h : c i ∈ A <;> simp [ρ, h, cI]
  have hca : (fun i => if h : c i ∈ A then c i else a (k i h)) = c := by
    funext i
    by_cases h : c i ∈ A <;> simp [h, hk]
  -- the formula `¬ θ(x; b, c)` belongs to `p`, and this is expressed by a formula `ψ` over `A`
  have h1 : p.Contains θ.not (Sum.elim b cI) := by
    rw [ha.realize_iff θ.not (Sum.elim b cI) fun x => by
      rcases x with y | i
      · exact Or.inr ⟨y, rfl⟩
      · exact Or.inl i.2]
    rw [Formula.realize_not, hθ, hca]
    exact hnot
  obtain ⟨m, ψ, d, hd, hψ⟩ := hp.exists_formula θ.not
  have h2 : ψ.Realize (Sum.elim (Sum.elim b cI) d) := (hψ _).1 h1
  let ψ' : L.Formula (β ⊕ (I ⊕ Fin m)) := ψ.relabel
    (Sum.elim (Sum.elim (fun y => .inl y) fun i => .inr (.inl i)) fun j => .inr (.inr j))
  have hψ' : ∀ b' : β → U, ψ'.Realize (Sum.elim b' (Sum.elim cI d)) ↔
      ψ.Realize (Sum.elim (Sum.elim b' cI) d) := by
    intro b'
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext x
    rcases x with (y | i) | j <;> rfl
  have h3 : q.Contains ψ' (Sum.elim cI d) :=
    (hb.realize_iff ψ' _ fun x => by
      rcases x with i | j
      · exact i.2
      · exact hd j).2 ((hψ' b).2 h2)
  -- so `ψ` and `φ` are satisfied together by a tuple in `A`
  let Ξ : L.Formula (β ⊕ ((I ⊕ Fin m) ⊕ Fin n)) :=
    (ψ'.relabel (Sum.map id Sum.inl)) ⊓ (φ.relabel (Sum.map id Sum.inr))
  have hΞ : ∀ b' : β → U, Ξ.Realize (Sum.elim b' (Sum.elim (Sum.elim cI d) c)) ↔
      ψ'.Realize (Sum.elim b' (Sum.elim cI d)) ∧ φ.Realize (Sum.elim b' c) := by
    intro b'
    simp only [Ξ, Formula.realize_inf, Formula.realize_relabel]
    refine and_congr (iff_of_eq (congrArg _ ?_)) (iff_of_eq (congrArg _ ?_)) <;>
    · funext x
      rcases x with y | z <;> rfl
  have h4 : q.Contains Ξ (Sum.elim (Sum.elim cI d) c) :=
    contains_of_and h3 hφ fun b' h h' => (hΞ b').2 ⟨h, h'⟩
  obtain ⟨b₀, hb₀A, hb₀⟩ := hq.exists_realize h4
  obtain ⟨h5, h5'⟩ := (hΞ b₀).1 hb₀
  have h6 : p.Contains θ.not (Sum.elim b₀ cI) := (hψ _).2 ((hψ' b₀).1 h5)
  have h7 := (ha.realize_iff θ.not (Sum.elim b₀ cI) fun x => by
    rcases x with y | i
    · exact Or.inl (hb₀A y)
    · exact Or.inl i.2).1 h6
  rw [Formula.realize_not, hθ, hca] at h7
  exact h7 h5'

end FirstOrder.Language.GlobalType
