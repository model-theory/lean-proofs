module

public import Formalized.Common.Rosy
public import Formalized.Common.SameType
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
import Formalized.Common.FinitelyManyFormulas
import Mathlib.Combinatorics.Pigeonhole

/-!
# Theories in which a local thorn rank is not bounded

This file is a tool to prove that a theory is rosy (see `Formalized.Common.Rosy`). Suppose that a
local thorn rank is not bounded in the models of `T`. Then there are formulas `φ(x; y)`, `ψ(z; y)`
and, in some model of `T`, tuples `e`, `c`, `b`, `b'`, `b₀` such that
* `φ(e; b)` and `ψ(c; b)` hold, and no `x` satisfies `φ(x; y)` for `k` pairwise inequivalent
  solutions `y` of `ψ(c; y)`;
* `b` and `b'` are not equivalent, but they have the same type over `c` and `b₀`;
* `b₀` and `b` have the same type over `e`.

This is `FirstOrder.Language.Theory.exists_chain`. To show that `T` is rosy, it suffices to find, in
an elementary extension of this model, `k` pairwise inequivalent tuples `y` that satisfy both
`φ(e; y)` and `ψ(c; y)`.

The proof goes down in the rank. In every step there are infinitely many classes to choose from, so
two of them, given by `bᵢ` and `b'ᵢ`, look the same as far as finitely many formulas and the earlier
steps are concerned; the next step takes place inside `φ(·; bᵢ)`. At the end some tuple `e` is left.
By the pigeonhole principle, two of the tuples `bᵢ` look the same over `e`. Then the compactness
theorem is applied. No indiscernible sequence is needed.

* `FirstOrder.Language.Formula.saturate`: the formula `φ(x; y)`, made invariant under `E`.
* `FirstOrder.Language.Formula.inconsistent`: the formula in `z` which says that the formulas
  `φ(x; y)` with `ψ(z; y)` are `k`-inconsistent.
-/

@[expose] public noncomputable section

universe u v w u₁ u₂ u₃

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {γ : Type u₃}

/-! ### Two formulas -/

namespace Formula

variable {M : Type w} [L.Structure M]

/-- The formula `φ(x; y)`, made invariant under `E`: it says that `φ(x; y')` holds for some `y'`
that is equivalent to `y`. -/
def saturate [Finite β] (φ : L.Formula (α ⊕ β)) (E : L.Formula (β ⊕ β)) : L.Formula (α ⊕ β) :=
  Formula.iExs β (E.relabel (Sum.elim Sum.inr fun j => Sum.inl (Sum.inr j)) ⊓
    φ.relabel (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr) : L.Formula ((α ⊕ β) ⊕ β))

theorem realize_saturate [Finite β] {φ : L.Formula (α ⊕ β)} {E : L.Formula (β ⊕ β)} {a : α → M}
    {b : β → M} : (φ.saturate E).Realize (Sum.elim a b) ↔
      ∃ b' : β → M, E.Realize (Sum.elim b' b) ∧ φ.Realize (Sum.elim a b') := by
  simp only [saturate, realize_iExs, realize_inf, realize_relabel, Sum.comp_elim]
  rfl

/-- At a real tuple `b` the invariant formula says the same as `φ(x; y)` at the class of `b`. -/
theorem realizeAt_mk [Finite β] {φ : L.Formula (α ⊕ β)} {E : L.Formula (β ⊕ β)}
    (hE : Equivalence fun b b' : β → M => E.Realize (Sum.elim b b')) {a : α → M} {b : β → M} :
    φ.RealizeAt a (Quot.mk _ b : E.ImaginarySort M) ↔ (φ.saturate E).Realize (Sum.elim a b) := by
  rw [realize_saturate]
  exact exists_congr fun b' => and_congr_left' (hE.quot_mk_eq_iff b' b)

/-- The formula in `z` which says that no `x` satisfies `φ(x; y)` for `k` pairwise inequivalent
solutions `y` of `ψ(z; y)`. -/
def inconsistent [Finite α] [Finite β] (φ : L.Formula (α ⊕ β)) (ψ : L.Formula (γ ⊕ β))
    (E : L.Formula (β ⊕ β)) (k : ℕ) : L.Formula γ :=
  (Formula.iExs ((Fin k × β) ⊕ α)
    (Formula.iInf (fun i : Fin k =>
        φ.relabel (Sum.elim (fun x => Sum.inr (Sum.inr x)) fun y => Sum.inr (Sum.inl (i, y))) ⊓
          ψ.relabel (Sum.elim Sum.inl fun y => Sum.inr (Sum.inl (i, y)))) ⊓
      Formula.iInf (fun p : {p : Fin k × Fin k // p.1 ≠ p.2} =>
        (E.relabel (Sum.elim (fun y => Sum.inr (Sum.inl (p.1.1, y)))
          fun y => Sum.inr (Sum.inl (p.1.2, y)))).not) : L.Formula (γ ⊕ (Fin k × β) ⊕ α))).not

theorem realize_inconsistent [Finite α] [Finite β] {φ : L.Formula (α ⊕ β)} {ψ : L.Formula (γ ⊕ β)}
    {E : L.Formula (β ⊕ β)} {k : ℕ} {c : γ → M} : (φ.inconsistent ψ E k).Realize c ↔
      ∀ d : Fin k → β → M, (∀ i, ψ.Realize (Sum.elim c (d i))) →
        (∀ i j, i ≠ j → ¬E.Realize (Sum.elim (d i) (d j))) →
          ¬∃ x : α → M, ∀ i, φ.Realize (Sum.elim x (d i)) := by
  simp only [inconsistent, realize_not, realize_iExs, realize_inf, realize_iInf, realize_relabel,
    Sum.comp_elim, Subtype.forall, Prod.forall]
  constructor
  · rintro h d hψ hE ⟨x, hx⟩
    exact h ⟨Sum.elim (fun p => d p.1 p.2) x, fun i => ⟨hx i, hψ i⟩, hE⟩
  · rintro h ⟨y, hy, hE⟩
    exact h (fun i j => y (Sum.inl (i, j))) (fun i => (hy i).2) hE
      ⟨fun j => y (Sum.inr j), fun i => (hy i).1⟩

end Formula

/-! ### The way down in the rank -/

/-- The data of one step of the way down in the local thorn rank: the formulas `φ(x; y)` and
`ψ(z; y)`, the parameters `c`, and two solutions `b` and `b'` of `ψ(c; y)`. -/
structure ThornStep (L : Language.{u, v}) (α : Type u₁) (β : Type u₂) (γ : Type u₃) (M : Type w)
    where
  /-- The formula `φ(x; y)`. -/
  φ : L.Formula (α ⊕ β)
  /-- The formula `ψ(z; y)`. -/
  ψ : L.Formula (γ ⊕ β)
  /-- The parameters of `ψ`. -/
  c : γ → M
  /-- The solution with which the way goes on. -/
  b : β → M
  /-- Another solution, which is not equivalent to `b`. -/
  b' : β → M

namespace ThornRankGE

variable {M : Type w} [L.Structure M] {E : L.Formula (β ⊕ β)} {Φ : Finset (L.Formula (α ⊕ β))}
  {Ψ : Finset (L.Formula (γ ⊕ β))} {k : ℕ}

/-- If the rank of `X` is at least `r`, then one can go down `r` steps. The latest step stands at
the beginning of the list. The tuples `b` and `b'` of a step agree on the formulas in `Θ` over the
parameters `c` of this step and the tuple `b` of each earlier step. -/
theorem exists_list [Finite α] [Finite β]
    (hE : Equivalence fun b b' : β → M => E.Realize (Sum.elim b b'))
    (Θ : Finset (L.Formula (β ⊕ γ ⊕ β))) (r : ℕ) (X : Set (α → M))
    (l : List (ThornStep L α β γ M)) (h : ThornRankGE E Φ Ψ k r X)
    (hl : ∀ s ∈ l, s.φ ∈ Φ ∧ s.ψ ∈ Ψ ∧ (s.ψ.saturate E).Realize (Sum.elim s.c s.b) ∧
      ((s.φ.saturate E).inconsistent (s.ψ.saturate E) E k).Realize s.c ∧
        ¬E.Realize (Sum.elim s.b s.b'))
    (hX : ∀ a ∈ X, ∀ s ∈ l, (s.φ.saturate E).Realize (Sum.elim a s.b))
    (hΘ : l.Pairwise fun s t => ∀ θ ∈ Θ, (θ.Realize (Sum.elim s.b' (Sum.elim s.c t.b)) ↔
      θ.Realize (Sum.elim s.b (Sum.elim s.c t.b)))) :
    ∃ (e : α → M) (l' : List (ThornStep L α β γ M)), l'.length = l.length + r ∧
      (∀ s ∈ l', s.φ ∈ Φ ∧ s.ψ ∈ Ψ ∧ (s.ψ.saturate E).Realize (Sum.elim s.c s.b) ∧
        ((s.φ.saturate E).inconsistent (s.ψ.saturate E) E k).Realize s.c ∧
          ¬E.Realize (Sum.elim s.b s.b')) ∧
      (∀ s ∈ l', (s.φ.saturate E).Realize (Sum.elim e s.b)) ∧
      l'.Pairwise fun s t => ∀ θ ∈ Θ, (θ.Realize (Sum.elim s.b' (Sum.elim s.c t.b)) ↔
        θ.Realize (Sum.elim s.b (Sum.elim s.c t.b))) := by
  classical
  induction r generalizing X l with
  | zero =>
    obtain ⟨a, ha⟩ := h
    exact ⟨a, l, rfl, hl, hX a ha, hΘ⟩
  | succ r ih =>
    obtain ⟨φ, hφ, ψ, hψ, c, hinf, hk⟩ := h
    -- two classes that look the same over `c` and the earlier steps
    let f : E.ImaginarySort M → Θ × {s // s ∈ l} → Prop := fun q p =>
      p.1.1.Realize (Sum.elim q.out (Sum.elim c p.2.1.b))
    obtain ⟨q, ⟨hq, hqr⟩, q', ⟨hq', -⟩, hne, hf⟩ :=
      hinf.exists_ne_map_eq_of_mapsTo (Set.mapsTo_univ f _) Set.finite_univ
    have hmk (φ : L.Formula (α ⊕ β)) (a : α → M) :
        φ.RealizeAt a q ↔ (φ.saturate E).Realize (Sum.elim a q.out) := by
      conv_lhs => rw [← Quot.out_eq q]
      exact Formula.realizeAt_mk hE
    let s₀ : ThornStep L α β γ M := ⟨φ, ψ, c, q.out, q'.out⟩
    have h₀ : ((φ.saturate E).inconsistent (ψ.saturate E) E k).Realize c := by
      refine Formula.realize_inconsistent.2 ?_
      rintro d hd hdE ⟨x, hx⟩
      have hinj : Function.Injective fun i => (Quot.mk _ (d i) : E.ImaginarySort M) :=
        fun i j hij => by_contra fun h => hdE i j h ((hE.quot_mk_eq_iff _ _).1 hij)
      refine hk (Finset.univ.image fun i => (Quot.mk _ (d i) : E.ImaginarySort M))
        (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin])
        ?_ ⟨x, ?_⟩
      · simpa using fun i => (Formula.realizeAt_mk hE).2 (hd i)
      · simpa using fun i => (Formula.realizeAt_mk hE).2 (hx i)
    obtain ⟨e, l', hlen, h⟩ := ih {a ∈ X | φ.RealizeAt a q} (s₀ :: l) hqr
      (List.forall_mem_cons.2 ⟨⟨hφ, hψ, by
          rw [← Formula.realizeAt_mk hE, Quot.out_eq]
          exact hq, h₀, fun h => hne (by
          rw [← Quot.out_eq q, ← Quot.out_eq q']
          exact Quot.sound h)⟩, hl⟩)
      (fun a ha => List.forall_mem_cons.2 ⟨(hmk φ a).1 ha.2, hX a ha.1⟩)
      (List.pairwise_cons.2 ⟨fun s hs θ hθ =>
        (iff_of_eq (congrFun hf (⟨θ, hθ⟩, ⟨s, hs⟩))).symm, hΘ⟩)
    exact ⟨e, l', by rw [hlen, List.length_cons]; omega, h⟩

/-- The way down and the pigeonhole principle: the statement of
`FirstOrder.Language.Theory.exists_chain` for finitely many formulas, inside a given structure. -/
theorem exists_finset [Finite α] [Finite β]
    (hE : Equivalence fun b b' : β → M => E.Realize (Sum.elim b b'))
    (Θ : Finset (L.Formula (β ⊕ γ ⊕ β))) (Θ' : Finset (L.Formula (α ⊕ β))) {X : Set (α → M)}
    (h : ThornRankGE E Φ Ψ k (Φ.card * (Ψ.card * 2 ^ Θ'.card) + 1) X) :
    ∃ φ ∈ Φ, ∃ ψ ∈ Ψ, ∃ (e : α → M) (c : γ → M) (b b' b₀ : β → M),
      (φ.saturate E).Realize (Sum.elim e b) ∧ (ψ.saturate E).Realize (Sum.elim c b) ∧
      ((φ.saturate E).inconsistent (ψ.saturate E) E k).Realize c ∧ ¬E.Realize (Sum.elim b b') ∧
      (∀ θ ∈ Θ, (θ.Realize (Sum.elim b' (Sum.elim c b₀)) ↔
        θ.Realize (Sum.elim b (Sum.elim c b₀)))) ∧
      ∀ θ ∈ Θ', (θ.Realize (Sum.elim e b₀) ↔ θ.Realize (Sum.elim e b)) := by
  classical
  obtain ⟨e, l, hlen, hl, he, hp⟩ := h.exists_list hE Θ _ X [] (by simp) (by simp) (by simp)
  obtain ⟨i, -, j, -, hij, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin l.length))) (t := Φ ×ˢ Ψ ×ˢ Θ'.powerset)
    (f := fun i => (l[i].φ, l[i].ψ, Θ'.filter fun θ => θ.Realize (Sum.elim e l[i].b)))
    (by simp [hlen]) fun i _ => by
      have := hl _ (List.getElem_mem i.2)
      exact Finset.mem_product.2 ⟨this.1, Finset.mem_product.2 ⟨this.2.1,
        Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩⟩
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hf.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hl _ (List.getElem_mem i.2)
  refine ⟨_, h₁, _, h₂, e, l[i].c, l[i].b, l[i].b', l[j].b, he _ (List.getElem_mem i.2), h₃, h₄, h₅,
    List.pairwise_iff_getElem.1 hp i j i.2 j.2 hlt, fun θ hθ => ?_⟩
  have := Finset.ext_iff.1 (congrArg (fun p => p.2.2) hf) θ
  simpa [hθ] using this.symm

end ThornRankGE

/-- **What one gets if a local thorn rank is not bounded.** There are formulas `φ(x; y)` and
`ψ(z; y)` and tuples `e`, `c`, `b`, `b'`, `b₀` in a model of `T` such that
* `φ(e; b)` and `ψ(c; b)` hold, and no `x` satisfies `φ(x; y)` for `k` pairwise inequivalent
  solutions `y` of `ψ(c; y)`;
* `b` and `b'` are not equivalent, but they have the same type over `c` and `b₀`;
* `b₀` and `b` have the same type over `e`. -/
theorem Theory.exists_chain {T : L.Theory} {l m n k : ℕ} {E : L.Formula (Fin n ⊕ Fin n)}
    (hE : T.IsEquivalence E) {Φ : Finset (L.Formula (Fin m ⊕ Fin n))}
    {Ψ : Finset (L.Formula (Fin l ⊕ Fin n))}
    (h : ∀ r : ℕ, ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
      ThornRankGE E Φ Ψ k r (Set.univ : Set (Fin m → M))) :
    ∃ (φ : L.Formula (Fin m ⊕ Fin n)) (ψ : L.Formula (Fin l ⊕ Fin n)) (N : Type (max u v))
      (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T) (e : Fin m → N) (c : Fin l → N)
      (b b' b₀ : Fin n → N),
      φ.Realize (Sum.elim e b) ∧ ψ.Realize (Sum.elim c b) ∧ (φ.inconsistent ψ E k).Realize c ∧
      ¬E.Realize (Sum.elim b b') ∧
      L.SameType (Sum.elim b' (Sum.elim c b₀)) (Sum.elim b (Sum.elim c b₀)) ∧
      L.SameType (Sum.elim e b₀) (Sum.elim e b) := by
  classical
  -- the conditions on the five tuples, as formulas
  let ve : Fin m → Fin m ⊕ Fin l ⊕ Fin n ⊕ Fin n ⊕ Fin n := Sum.inl
  let vc : Fin l → Fin m ⊕ Fin l ⊕ Fin n ⊕ Fin n ⊕ Fin n := fun i => .inr (.inl i)
  let vb : Fin n → Fin m ⊕ Fin l ⊕ Fin n ⊕ Fin n ⊕ Fin n := fun i => .inr (.inr (.inl i))
  let vb' : Fin n → Fin m ⊕ Fin l ⊕ Fin n ⊕ Fin n ⊕ Fin n := fun i => .inr (.inr (.inr (.inl i)))
  let vb₀ : Fin n → Fin m ⊕ Fin l ⊕ Fin n ⊕ Fin n ⊕ Fin n := fun i => .inr (.inr (.inr (.inr i)))
  let cond (φ : L.Formula (Fin m ⊕ Fin n)) (ψ : L.Formula (Fin l ⊕ Fin n)) :
      Option (L.Formula (Fin n ⊕ Fin l ⊕ Fin n) ⊕ L.Formula (Fin m ⊕ Fin n)) →
        L.Formula (Fin m ⊕ Fin l ⊕ Fin n ⊕ Fin n ⊕ Fin n) := fun i => match i with
    | none => (φ.relabel (Sum.elim ve vb) ⊓ ψ.relabel (Sum.elim vc vb)) ⊓
        ((φ.inconsistent ψ E k).relabel vc ⊓ (E.relabel (Sum.elim vb vb')).not)
    | some (.inl θ) => (θ.relabel (Sum.elim vb' (Sum.elim vc vb₀))).iff
        (θ.relabel (Sum.elim vb (Sum.elim vc vb₀)))
    | some (.inr θ) => (θ.relabel (Sum.elim ve vb₀)).iff (θ.relabel (Sum.elim ve vb))
  by_contra hno
  -- otherwise finitely many of the conditions already contradict each other
  have key (φ : L.Formula (Fin m ⊕ Fin n)) (ψ : L.Formula (Fin l ⊕ Fin n)) :
      ∃ s : Finset (Option (L.Formula (Fin n ⊕ Fin l ⊕ Fin n) ⊕ L.Formula (Fin m ⊕ Fin n))),
        ∀ (N : Theory.ModelType.{u, v, max u v} T) (x : _ → N), ∃ i ∈ s,
          ((cond (φ.saturate E) (ψ.saturate E) i).not).Realize x := by
    refine Theory.exists_finset_forall_exists_realize _ fun N x => ?_
    by_contra hx
    simp only [Formula.realize_not, not_exists, not_not] at hx
    refine hno ⟨φ.saturate E, ψ.saturate E, N, inferInstance, inferInstance, inferInstance, x ∘ ve,
      x ∘ vc, x ∘ vb, x ∘ vb', x ∘ vb₀, ?_⟩
    have h₀ := hx none
    simp only [cond, Formula.realize_inf, Formula.realize_not, Formula.realize_relabel,
      Sum.comp_elim] at h₀
    refine ⟨h₀.1.1, h₀.1.2, h₀.2.1, h₀.2.2, fun θ => ?_, fun θ => ?_⟩
    · simpa only [cond, Formula.realize_iff, Formula.realize_relabel, Sum.comp_elim] using
        hx (some (.inl θ))
    · simpa only [cond, Formula.realize_iff, Formula.realize_relabel, Sum.comp_elim] using
        hx (some (.inr θ))
  choose s hs using key
  let Θ : Finset (L.Formula (Fin n ⊕ Fin l ⊕ Fin n)) :=
    (Φ ×ˢ Ψ).biUnion fun p => (Finset.eraseNone (s p.1 p.2)).toLeft
  let Θ' : Finset (L.Formula (Fin m ⊕ Fin n)) :=
    (Φ ×ˢ Ψ).biUnion fun p => (Finset.eraseNone (s p.1 p.2)).toRight
  obtain ⟨M, _, _, _, hM⟩ := h (Φ.card * (Ψ.card * 2 ^ Θ'.card) + 1)
  obtain ⟨φ, hφ, ψ, hψ, e, c, b, b', b₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hM.exists_finset (hE M) Θ Θ'
  obtain ⟨i, hi, hx⟩ := hs φ ψ (.of T M)
    (Sum.elim e (Sum.elim c (Sum.elim b (Sum.elim b' b₀))))
  refine Formula.realize_not.1 hx ?_
  match i with
  | none =>
    simp only [cond, Formula.realize_inf, Formula.realize_not, Formula.realize_relabel,
      Sum.comp_elim]
    exact ⟨⟨h₁, h₂⟩, h₃, h₄⟩
  | some (.inl θ) =>
    simp only [cond, Formula.realize_iff, Formula.realize_relabel, Sum.comp_elim]
    exact h₅ θ (Finset.mem_biUnion.2 ⟨(φ, ψ), Finset.mem_product.2 ⟨hφ, hψ⟩, by simpa using hi⟩)
  | some (.inr θ) =>
    simp only [cond, Formula.realize_iff, Formula.realize_relabel, Sum.comp_elim]
    exact h₆ θ (Finset.mem_biUnion.2 ⟨(φ, ψ), Finset.mem_product.2 ⟨hφ, hψ⟩, by simpa using hi⟩)

end FirstOrder.Language
