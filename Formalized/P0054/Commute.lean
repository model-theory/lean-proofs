module

public import Formalized.P0054.Defs
public import Formalized.P0054.Realizations

/-!
# Generically stable types: limits, commutation and a uniform bound

Let `U` be a saturated structure, let `A` be a small subset, and let `p` be a global type that is
generically stable over `A` in the sense of `FirstOrder.Language.GlobalType.IsGenericallyStable`.

* `FirstOrder.Language.GlobalType.IsGenericallyStable.realizes_of_invariant`: the type `p` commutes
  with every type that is invariant over `A`.
* `FirstOrder.Language.GlobalType.IsGenericallyStable.exists_formula_bound`: if the formula
  `ψ(x; d)` does not belong to `p`, then there are a formula `H(w)` over `A` that is true of `d` and
  a number `N` such that, for every `w` with `H(w)`, the first `N` members of a Morley sequence do
  not all satisfy `ψ(x; w)`. This is a compactness argument. It replaces the definability of `p` in
  the proof of the main theorem.
-/

public section

universe u v w

open Cardinal Filter P0054

namespace FirstOrder.Language.GlobalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {κ : Cardinal.{w}} {α β : Type}
  {p : L.GlobalType U α} {A B : Set U}

/-- A type that is generically stable over `A` is generically stable over every larger set. -/
theorem IsGenericallyStable.mono (hp : p.IsGenericallyStable A) (hAB : A ⊆ B) :
    p.IsGenericallyStable B :=
  ⟨isInvariant_mono hp.1 hAB, fun a ha => hp.2 a (isMorleySequence_mono ha hAB)⟩

/-- A formula in a generically stable type is true of almost all members of a Morley sequence. -/
theorem IsGenericallyStable.eventually_realize (hp : p.IsGenericallyStable A) {a : ℕ → α → U}
    (ha : p.IsMorleySequence A a) {γ : Type*} {φ : L.Formula (α ⊕ γ)} {c : γ → U}
    (hφ : p.Contains φ c) : ∀ᶠ i in atTop, φ.Realize (Sum.elim (a i) c) := by
  obtain ⟨N, hN⟩ := hp.2 a ha _ hφ
  exact eventually_atTop.2 ⟨N, fun i hi => (contains_iff_realize (a i)).1 (hN i hi)⟩

/-- **Generically stable types commute with invariant types.** Let `p` be generically stable over
`A`, and let `r` be invariant over `A`. If `a` realizes `p` over `A` and `b` realizes `r` over `A`
and `a`, then `a` realizes `p` over `A` and `b`. -/
theorem IsGenericallyStable.realizes_of_invariant [Finite α] [Finite β] (hU : L.IsSaturated κ U)
    (hκ : ℵ₀ < κ) (hA : #A < κ) (hp : p.IsGenericallyStable A) {r : L.GlobalType U β}
    (hr : r.IsInvariant A) {a : α → U} {b : β → U} (ha : p.Realizes A a)
    (hb : r.Realizes (A ∪ Set.range a) b) : p.Realizes (A ∪ Set.range b) a := by
  -- a Morley sequence `s` of `p`, and a realization `b'` of `r` over it
  obtain ⟨s, hs⟩ := exists_isMorleySequence hU hκ hA p
  have hS : #(A ∪ Set.range (Function.uncurry s) : Set U) < κ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA
      ((Set.countable_range _).le_aleph0.trans_lt hκ))
  obtain ⟨b', hb'⟩ := exists_realizes hU hκ.le (lift_mk_lt_of_finite hκ.le) hS r
  have hbb' : L.SameTypeOver A b b' := fun φ =>
    ((hb.mono Set.subset_union_left).realize_iff φ _ fun c => c.2).symm.trans
      ((hb'.mono Set.subset_union_left).realize_iff φ _ fun c => c.2)
  have hsa (i : ℕ) : L.SameTypeOver A (s i) a := fun φ =>
    (((hs i).mono Set.subset_union_left).realize_iff φ _ fun c => c.2).symm.trans
      (ha.realize_iff φ _ fun c => c.2)
  refine realizes_union_range fun δ _ θ d hd hθ => ?_
  -- the formula `θ` with the roles of the two tuples exchanged
  let θ' : L.Formula (β ⊕ (α ⊕ δ)) := θ.relabel
    (Sum.elim (fun x => .inr (.inl x)) (Sum.elim (fun y => .inl y) fun z => .inr (.inr z)))
  have hθ' (x : α → U) (y : β → U) : θ'.Realize (Sum.elim y (Sum.elim x d)) ↔
      θ.Realize (Sum.elim x (Sum.elim y d)) := by
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    funext z
    rcases z with z | z | z <;> rfl
  obtain ⟨i, hi⟩ := (hp.eventually_realize hs
    ((hp.1.contains_iff θ (sameTypeOver_sumElim hbb' hd)).1 hθ)).exists
  rw [← hθ', ← hb.realize_iff θ' (Sum.elim a d) fun z => by
    rcases z with z | z
    · exact Or.inr ⟨z, rfl⟩
    · exact Or.inl (hd z)]
  rw [← hθ', ← hb'.realize_iff θ' (Sum.elim (s i) d) fun z => by
    rcases z with z | z
    · exact Or.inr ⟨(i, z), rfl⟩
    · exact Or.inl (hd z)] at hi
  exact (hr.contains_iff θ' (sameTypeOver_sumElim (hsa i) hd)).1 hi

/-- **A uniform bound.** Let `p` be generically stable over `A`, and suppose that the formula
`ψ(x; d)` over `A` and `d` does not belong to `p`. Then there are a formula `H(w)` over `A` that is
true of `d` and a number `N` with the following property: if `H(w)` is true, then `ψ(x; w)` is false
of some of the first `N` members of every Morley sequence of `p` over `A`. -/
theorem IsGenericallyStable.exists_formula_bound [Finite α] {δ : Type} [Finite δ]
    (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ) (hA : #A < κ) (hp : p.IsGenericallyStable A)
    (ψ : L.Formula (α ⊕ (δ ⊕ A))) {d : δ → U}
    (hd : ¬ p.Contains ψ (Sum.elim d fun c => (c : U))) :
    ∃ (H : L.Formula (δ ⊕ A)) (N : ℕ), H.Realize (Sum.elim d fun c => (c : U)) ∧
      ∀ e : ℕ → α → U, p.IsMorleySequence A e → ∀ w : δ → U,
        H.Realize (Sum.elim w fun c => (c : U)) →
          ∃ t < N, ¬ ψ.Realize (Sum.elim (e t) (Sum.elim w fun c => (c : U))) := by
  classical
  by_contra! hcon
  let S := {H : L.Formula (δ ⊕ A) // H.Realize (Sum.elim d fun c => (c : U))}
  -- for finitely many formulas `H` that are true of `d`, and for every `N`, there is a bad sequence
  have key (i : Finset S × ℕ) : ∃ (e : ℕ → α → U) (w : δ → U), p.IsMorleySequence A e ∧
      (∀ H ∈ i.1, H.1.Realize (Sum.elim w fun c => (c : U))) ∧
      ∀ t < i.2, ψ.Realize (Sum.elim (e t) (Sum.elim w fun c => (c : U))) := by
    obtain ⟨e, he, w, hw, h⟩ := hcon (Formula.iInf fun H : i.1 => H.1.1) i.2
      (Formula.realize_iInf.2 fun H => H.1.2)
    exact ⟨e, w, he, fun H hH => Formula.realize_iInf.1 hw ⟨H, hH⟩, h⟩
  choose e w he hw ht using key
  -- a limit of these sequences
  obtain ⟨v, hv⟩ := exists_realizes hU hκ.le (lift_mk_lt_of_countable hκ) hA
    (limit (L := L) (.of atTop) fun i => Sum.elim (Function.uncurry (e i)) (w i))
  have hv' (χ : L.Formula (((ℕ × α) ⊕ δ) ⊕ A)) (i₀ : Finset S × ℕ)
      (h : ∀ i ≥ i₀, χ.Realize
        (Sum.elim (Sum.elim (Function.uncurry (e i)) (w i)) fun c => (c : U))) :
      χ.Realize (Sum.elim v fun c => (c : U)) :=
    (hv.realize_iff χ _ fun c => c.2).1 (contains_limit.2
      (((eventually_ge_atTop i₀).mono h).filter_mono (Ultrafilter.of_le _)))
  let e' : ℕ → α → U := fun t k => v (.inl (t, k))
  let w' : δ → U := fun k => v (.inr k)
  have hd' : L.SameTypeOver A d w' := SameType.of_forall_imp fun H hH => by
    have := hv' (H.relabel (Sum.map .inr id)) ({⟨H, hH⟩}, 0) fun i hi => by
      rw [Formula.realize_relabel, Sum.elim_comp_map]
      exact hw i ⟨H, hH⟩ (hi.1 (Finset.mem_singleton_self _))
    rwa [Formula.realize_relabel, Sum.elim_comp_map] at this
  have he' : p.IsMorleySequence A e' := by
    refine isMorleySequence_of_sameTypeOver hp.1 (a := e (∅, 0))
      (SameType.of_forall_imp fun φ hφ => ?_) (he _)
    have := hv' (φ.relabel (Sum.map .inl id)) (∅, 0) fun i _ => by
      rw [Formula.realize_relabel, Sum.elim_comp_map]
      exact (hp.1.sameTypeOver_of_isMorleySequence (he _) (he i) φ).1 hφ
    rwa [Formula.realize_relabel, Sum.elim_comp_map] at this
  have hψ (t : ℕ) : ψ.Realize (Sum.elim (e' t) (Sum.elim w' fun c => (c : U))) := by
    have := hv' (ψ.relabel (Sum.elim (fun k => .inl (.inl (t, k)))
      (Sum.elim (fun k => .inl (.inr k)) .inr))) (∅, t + 1) fun i hi => by
        rw [Formula.realize_relabel]
        convert ht i t hi.2 using 1
        funext x
        rcases x with x | x | x <;> rfl
    rw [Formula.realize_relabel] at this
    convert this using 1
    funext x
    rcases x with x | x | x <;> rfl
  -- so the type contains `ψ(x; w')`, and by invariance `ψ(x; d)`
  refine hd ((hp.1.contains_iff ψ (sameTypeOver_sumElim hd' fun c => c.2)).2
    (by_contra fun h => ?_))
  obtain ⟨t, ht⟩ := (hp.eventually_realize he' (contains_not.2 h)).exists
  exact Formula.realize_not.1 ht (hψ t)

end FirstOrder.Language.GlobalType
