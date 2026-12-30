module

public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Ideal
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# P0038: a back-and-forth lemma, and increasing maps on `ω₁`

* `P0038.exists_map_of_back_forth`: let `Φ` be a set of maps from a countable set `X` to a set `Y`,
  and let `N` be a countable subset of `Y`. Suppose that every map in `Φ` can be changed outside of
  a given finite set in such a way that one more given element of `X` is mapped into `N`, or that
  one more given element of `N` is a value. Then there is a map of `X` onto `N` that agrees on every
  finite set with a member of `Φ`.
* `P0038.exists_forall_lt_imp`: let `r` be a relation such that every countable chain has a strict
  upper bound. Then there is a map from the countable ordinals that is strictly increasing with
  respect to `r`.
-/

@[expose] public section

open Set

namespace P0038

/-- **Back and forth.** Let `Φ` be a nonempty set of maps from the countable set `X` to `Y`, and let
`N` be a countable subset of `Y`. Let `φ ∈ Φ`, and let `S` be a finite set that is mapped into `N`
by `φ`. Suppose that for every `x` in `X` there is a map in `Φ` that agrees with `φ` on `S` and maps
`x` into `N`, and that for every `y` in `N` there is a map in `Φ` that agrees with `φ` on `S` and
has the value `y`. Then there is a map of `X` onto `N` that agrees on every finite set with a member
of `Φ`. -/
theorem exists_map_of_back_forth {X Y : Type*} [Countable X] {N : Set Y} (hN : N.Countable)
    {Φ : Set (X → Y)} (hΦ : Φ.Nonempty)
    (forth : ∀ φ ∈ Φ, ∀ S : Finset X, (∀ s ∈ S, φ s ∈ N) → ∀ x, ∃ ψ ∈ Φ, (∀ s ∈ S, ψ s = φ s) ∧
      ψ x ∈ N)
    (back : ∀ φ ∈ Φ, ∀ S : Finset X, (∀ s ∈ S, φ s ∈ N) → ∀ y ∈ N, ∃ ψ ∈ Φ,
      (∀ s ∈ S, ψ s = φ s) ∧ ∃ x, ψ x = y) :
    ∃ f : X → Y, range f = N ∧ ∀ S : Finset X, ∃ ψ ∈ Φ, ∀ s ∈ S, f s = ψ s := by
  classical
  -- the finite approximations: a map in `Φ` and a finite set that it maps into `N`
  let P : Type _ := {p : (X → Y) × Finset X // p.1 ∈ Φ ∧ ∀ s ∈ p.2, p.1 s ∈ N}
  let _ : Preorder P :=
    { le p q := p.1.2 ⊆ q.1.2 ∧ ∀ s ∈ p.1.2, q.1.1 s = p.1.1 s
      le_refl p := ⟨subset_rfl, fun _ _ => rfl⟩
      le_trans p q r h h' := ⟨h.1.trans h'.1, fun s hs => (h'.2 s (h.1 hs)).trans (h.2 s hs)⟩ }
  have : Countable N := hN
  have := Encodable.ofCountable (X ⊕ N)
  -- one more element of the domain, and one more value
  let D : X ⊕ N → Order.Cofinal P := Sum.elim
    (fun x =>
      { carrier := {q | x ∈ q.1.2}
        isCofinal := fun p => by
          obtain ⟨ψ, hψ, hψp, hx⟩ := forth p.1.1 p.2.1 p.1.2 p.2.2 x
          refine ⟨⟨(ψ, insert x p.1.2), hψ, ?_⟩, Finset.mem_insert_self x _,
            Finset.subset_insert x _, hψp⟩
          refine (Finset.forall_mem_insert _ _ _).2 ⟨hx, fun s hs => ?_⟩
          exact mem_of_eq_of_mem (hψp s hs) (p.2.2 s hs) })
    (fun y =>
      { carrier := {q | ∃ x ∈ q.1.2, q.1.1 x = y}
        isCofinal := fun p => by
          obtain ⟨ψ, hψ, hψp, x, hx⟩ := back p.1.1 p.2.1 p.1.2 p.2.2 y y.2
          refine ⟨⟨(ψ, insert x p.1.2), hψ, ?_⟩, ⟨x, Finset.mem_insert_self x _, hx⟩,
            Finset.subset_insert x _, hψp⟩
          refine (Finset.forall_mem_insert _ _ _).2 ⟨mem_of_eq_of_mem hx y.2, fun s hs => ?_⟩
          exact mem_of_eq_of_mem (hψp s hs) (p.2.2 s hs) })
  obtain ⟨φ₀, hφ₀⟩ := hΦ
  let p : ℕ → P := Order.sequenceOfCofinals ⟨(φ₀, ∅), hφ₀, by simp⟩ D
  have hp : Monotone p := Order.sequenceOfCofinals.monotone _ _
  let n (x : X) : ℕ := Encodable.encode (Sum.inl x : X ⊕ N) + 1
  have hn (x : X) : x ∈ (p (n x)).1.2 :=
    Order.sequenceOfCofinals.encode_mem _ D (Sum.inl x : X ⊕ N)
  -- the limit of the approximations
  let f (x : X) : Y := (p (n x)).1.1 x
  have hf {m : ℕ} {x : X} (hx : x ∈ (p m).1.2) : f x = (p m).1.1 x := by
    rcases le_total m (n x) with h | h
    · exact (hp h).2 x hx
    · exact ((hp h).2 x (hn x)).symm
  refine ⟨f, Subset.antisymm ?_ fun y hy => ?_, fun S => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (p (n x)).2.2 x (hn x)
  · obtain ⟨x, hx, hxy⟩ : ∃ x ∈ (p _).1.2, (p _).1.1 x = y :=
      Order.sequenceOfCofinals.encode_mem _ D (Sum.inr ⟨y, hy⟩ : X ⊕ N)
    exact ⟨x, (hf hx).trans hxy⟩
  · refine ⟨(p (S.sup n)).1.1, (p (S.sup n)).2.1, fun s hs => hf ?_⟩
    exact (hp (Finset.le_sup hs)).1 (hn s)

/-- Let `r` be a relation on `P` such that every countable set that is a chain for `r` has a strict
upper bound. Let `W` be a well-order in which every element has only countably many predecessors.
Then there is a map `f` from `W` to `P` such that `a < b` implies `r (f a) (f b)`. -/
theorem exists_forall_lt_imp {P W : Type*} [LinearOrder W] [WellFoundedLT W]
    (hW : ∀ a : W, (Iio a).Countable) (r : P → P → Prop)
    (h : ∀ s : Set P, s.Countable → (∀ p ∈ s, ∀ q ∈ s, p = q ∨ r p q ∨ r q p) →
      ∃ q, ∀ p ∈ s, r p q) :
    ∃ f : W → P, ∀ a b, a < b → r (f a) (f b) := by
  classical
  obtain ⟨p₀, -⟩ := h ∅ countable_empty (by simp)
  -- a strict upper bound, if there is one
  let g (s : Set P) : P := if hs : ∃ q, ∀ p ∈ s, r p q then hs.choose else p₀
  have hg {s : Set P} (hs : ∃ q, ∀ p ∈ s, r p q) : ∀ p ∈ s, r p (g s) := by
    simp only [g, hs, dite_true]
    exact hs.choose_spec
  let f : W → P := wellFounded_lt.fix fun a ih => g {p | ∃ b, ∃ hb : b < a, p = ih b hb}
  have hf (a : W) : f a = g (f '' Iio a) := by
    refine (wellFounded_lt.fix_eq _ a).trans (congrArg g ?_)
    ext p
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, rfl⟩
  refine ⟨f, fun a b hab => ?_⟩
  induction b using WellFoundedLT.induction generalizing a with
  | ind b ih =>
    rw [hf b]
    refine hg (h _ ((hW b).image f) ?_) _ (mem_image_of_mem f hab)
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
    rcases lt_trichotomy c d with hcd | rfl | hdc
    · exact .inr (.inl (ih d hd c hcd))
    · exact .inl rfl
    · exact .inr (.inr (ih c hc d hdc))

end P0038
