module

public import Formalized.Common.AlgebraicTuple
public import Formalized.Common.MorleySequence
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Interval.Set.Infinite

/-!
# Kim-independence over arbitrary sets, and algebraic tuples

The definition of Kim-independence over an arbitrary set of parameters, as in J. Dobrowolski,
B. Kim and N. Ramsey, *Independence over arbitrary sets in NSOP₁ theories*, Ann. Pure Appl. Logic
173 (2022), and A. Chernikov, B. Kim and N. Ramsey, *Transitivity, lowness, and ranks in NSOP₁
theories*, J. Symb. Log. 88 (2023). It is used for NSOP₁ theories that satisfy the existence axiom.
The first of these papers defines Kim-independence by Kim-forking instead of Kim-dividing: no
formula in the type of `a` over `C` and `b` implies a disjunction of finitely many formulas that
Kim-divide over `C`. It is proved there that this is the same relation in these theories.

If `C` is a model, then the definition is used for all NSOP₁ theories. In this case it gives the
same relation as the original definition of I. Kaplan and N. Ramsey, *On Kim-independence*, J. Eur.
Math. Soc. 22 (2020). This follows from Proposition 3.19 and Theorem 7.7 there, in the numbering of
arXiv:1702.03894v2.

Forking and dividing are defined in `Formalized.Common.Forking`, and Morley sequences over sets and
the existence axiom in `Formalized.Common.MorleySequence`. For Kim-forking over models, which is
defined with invariant types, see `Formalized.Common.KimForking`.

* `FirstOrder.Language.Formula.KimDividesOver`: Kim-dividing over a set.
* `FirstOrder.Language.KimIndependent`: Kim-independence over a set.

We also show that nothing depends on algebraic elements. Let `a` be a finite tuple of elements that
are algebraic over the set `C`, and suppose that `φ(a; b)` holds. Then `φ(x; b)` does not divide,
fork or Kim-divide over `C`, because all formulas `φ(x; cᵢ)` for tuples `cᵢ` with the same type as
`b` over `C` have solutions in one finite set.

* `FirstOrder.Language.Formula.not_divides_of_mem_acl`,
  `FirstOrder.Language.Formula.not_forks_of_mem_acl`,
  `FirstOrder.Language.Formula.not_kimDividesOver_of_mem_acl`: this statement.
* `FirstOrder.Language.kimIndependent_of_mem_acl`: a finite tuple that is algebraic over `C` is
  Kim-independent over `C` from every tuple.
* `FirstOrder.Language.kimIndependent_of_mem_acl_right`: every tuple is Kim-independent over `C`
  from every tuple that is algebraic over `C`, because an indiscernible sequence over `C` that
  consists of algebraic tuples is constant.
* `FirstOrder.Language.Theory.hasExistence_of_forall_exists_mem_acl`: a theory satisfies the
  existence axiom if every consistent formula over a set `A` has a solution that is algebraic
  over `A`. This is the case if the algebraic closure of every set is a model.
-/

@[expose] public section

universe u v w u₁ u₂

open Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-! ### Definitions -/

section Definitions

variable {M : Type w} [L.Structure M]

/-- The formula `φ(x; b)` **Kim-divides** over the set `C`: there is a Morley sequence `c₀, c₁, …`
over `C` with `c₀ = b` such that no tuple satisfies all formulas `φ(x; cᵢ)`. Here `M` is a monster
model of an NSOP₁ theory, and the theory satisfies the existence axiom or `C` is a model. -/
def Formula.KimDividesOver (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ c : ℕ → β → M, L.IsMorleySequenceOver C c ∧ c 0 = b ∧
    ¬ ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a (c i))

variable (L) in
/-- The tuples `a` and `b` are **Kim-independent** over the set `C`: no formula in the type of `a`
over `C` and the entries of `b` Kim-divides over `C`. -/
def KimIndependent (C : Set M) (a : α → M) (b : β → M) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (d : Fin n → M), (∀ i, d i ∈ C ∪ range b) →
    φ.Realize (Sum.elim a d) → ¬ φ.KimDividesOver d C

end Definitions

/-! ### Algebraic tuples -/

section Algebraic

variable [Finite α] {M : Type w} [L.Structure M] {C : Set M} {a : α → M} {b b' : β → M}
  {φ : L.Formula (α ⊕ β)}

/-- Let `D` be a set that is definable over `C`. If `φ(x; b)` has a solution in `D`, and if `b'` has
the same type over `C` as `b`, then `φ(x; b')` has a solution in `D`. -/
theorem SameTypeOver.exists_mem_realize (hb : L.SameTypeOver C b b') {D : Set (α → M)}
    (hD : C.Definable L D) (h : ∃ x ∈ D, φ.Realize (Sum.elim x b)) :
    ∃ x ∈ D, φ.Realize (Sum.elim x b') := by
  obtain ⟨δ, rfl⟩ := definable_iff_exists_formula_sum.1 hD
  let ψ : L.Formula (β ⊕ C) := Formula.iExs α
    (δ.relabel (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) ⊓
      φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)))
  have hψ (y : β → M) : ψ.Realize (Sum.elim y (↑)) ↔
      ∃ x ∈ {x : α → M | δ.Realize (Sum.elim (↑) x)}, φ.Realize (Sum.elim x y) := by
    simp only [ψ, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
      Sum.comp_elim, ← Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr, mem_ofPred_eq]
  exact (hψ b').1 ((hb ψ).1 ((hψ b).2 h))

/-- Let `a` be a finite tuple of elements that are algebraic over `C`. If `φ(a; b)` holds, then
`φ(x; b)` does not divide over `C`. -/
theorem Formula.not_divides_of_mem_acl (ha : ∀ i, a i ∈ L.acl M C)
    (hab : φ.Realize (Sum.elim a b)) : ¬ φ.Divides b C := by
  rintro ⟨N, _, e, k, c, hc, hk⟩
  obtain ⟨D, hD, hfin, haD⟩ := exists_finite_definable_of_mem_acl (a := e ∘ a) (C := e '' C)
    fun i => e.mem_acl_image_iff.2 (ha i)
  have := hfin.to_subtype
  have h (i : ℕ) : ∃ x : D, φ.Realize (Sum.elim x.1 (c i)) := by
    obtain ⟨x, hx, h⟩ := (hc i).symm.exists_mem_realize hD
      ⟨e ∘ a, haD, by rwa [← Sum.comp_elim, e.map_formula]⟩
    exact ⟨⟨x, hx⟩, h⟩
  -- one element of the finite set `D` is a solution for infinitely many `i`
  choose f hf using h
  obtain ⟨x, hx⟩ := Finite.exists_infinite_fiber f
  obtain ⟨s, hs, hcard⟩ := (infinite_coe_iff.1 hx).exists_subset_card_eq k
  exact hk s hcard ⟨x.1, fun i hi => (hs hi : f i = x) ▸ hf i⟩

/-- Let `a` be a finite tuple of elements that are algebraic over `C`. If `φ(a; b)` holds, then
`φ(x; b)` does not fork over `C`. -/
theorem Formula.not_forks_of_mem_acl (ha : ∀ i, a i ∈ L.acl M C)
    (hab : φ.Realize (Sum.elim a b)) : ¬ φ.Forks b C := by
  rintro ⟨N, _, e, r, n, ψ, d, hd, hφ⟩
  obtain ⟨l, hl⟩ := hφ (e ∘ a) (by rwa [← Sum.comp_elim, e.map_formula])
  exact not_divides_of_mem_acl (fun i => e.mem_acl_image_iff.2 (ha i)) hl (hd l)

/-- Let `a` be a finite tuple of elements that are algebraic over `C`. If `φ(a; b)` holds, then
`φ(x; b)` does not Kim-divide over `C`. -/
theorem Formula.not_kimDividesOver_of_mem_acl (ha : ∀ i, a i ∈ L.acl M C)
    (hab : φ.Realize (Sum.elim a b)) : ¬ φ.KimDividesOver b C := by
  rintro ⟨c, ⟨hc, -⟩, rfl, hno⟩
  obtain ⟨D, hD, hfin, haD⟩ := exists_finite_definable_of_mem_acl ha
  have := hfin.to_subtype
  -- some element of `D` is a solution of `φ(x; cᵢ)` for infinitely many `i`
  have h (i : ℕ) : ∃ x : D, φ.Realize (Sum.elim x.1 (c i)) := by
    have hi : L.SameTypeOver C (c 0) (c i) := by
      have := SameType.comp (hc.sameTypeOver (J := Unit) (e := fun _ => 0) (e' := fun _ => i)
        (by simp)) (Sum.map (fun y => ((), y)) id)
      rwa [Sum.elim_comp_map, Sum.elim_comp_map] at this
    obtain ⟨x, hx, h⟩ := hi.exists_mem_realize hD ⟨a, haD, hab⟩
    exact ⟨⟨x, hx⟩, h⟩
  choose f hf using h
  obtain ⟨x, hx⟩ := Finite.exists_infinite_fiber f
  obtain ⟨g, hg, hgx⟩ : ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i, φ.Realize (Sum.elim x.1 (c (g i))) := by
    have hx : (f ⁻¹' {x}).Infinite := infinite_coe_iff.1 hx
    refine ⟨Nat.nth (· ∈ f ⁻¹' {x}), Nat.nth_strictMono hx, fun i => ?_⟩
    have hi : f (Nat.nth (· ∈ f ⁻¹' {x}) i) = x := Nat.nth_mem_of_infinite hx i
    have := hf (Nat.nth (· ∈ f ⁻¹' {x}) i)
    rwa [hi] at this
  -- so the first `n` formulas have a common solution in `D`, because the sequence is indiscernible
  have h' (n : ℕ) : ∃ y : D, ∀ i < n, φ.Realize (Sum.elim y.1 (c i)) := by
    let Φ : L.Formula (α ⊕ (Fin n × β)) :=
      Formula.iInf fun i => φ.relabel (Sum.map id fun y => (i, y))
    have hΦ (y : α → M) (d : ℕ → β → M) :
        Φ.Realize (Sum.elim y fun p : Fin n × β => d p.1 p.2) ↔
          ∀ i : Fin n, φ.Realize (Sum.elim y (d i)) := by
      simp only [Φ, Formula.realize_iInf, Formula.realize_relabel, Sum.elim_comp_map,
        Function.comp_id]
      rfl
    have hs := hc.sameTypeOver (J := Fin n) (e := fun i => g i) (e' := fun i => i)
      fun i j => hg.lt_iff_lt
    obtain ⟨y, hy, h⟩ := hs.exists_mem_realize (φ := Φ) hD
      ⟨x.1, x.2, (hΦ x.1 fun i => c (g i)).2 fun i => hgx i⟩
    exact ⟨⟨y, hy⟩, fun i hi => (hΦ y c).1 h ⟨i, hi⟩⟩
  -- and some element of `D` is a common solution of all formulas
  choose f' hf' using h'
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f'
  refine hno ⟨y.1, fun i => ?_⟩
  obtain ⟨n, hn, hin⟩ := Set.Infinite.exists_gt (infinite_coe_iff.1 hy) i
  exact (hn : f' n = y) ▸ hf' n i hin

/-- A finite tuple of elements that are algebraic over `C` is Kim-independent over `C` from every
tuple. -/
theorem kimIndependent_of_mem_acl (ha : ∀ i, a i ∈ L.acl M C) (b : β → M) :
    L.KimIndependent C a b :=
  fun _ _ _ _ h => Formula.not_kimDividesOver_of_mem_acl ha h

end Algebraic

section AlgebraicParameters

variable {M : Type w} [L.Structure M] {C : Set M} {a : α → M} {b : β → M} {φ : L.Formula (α ⊕ β)}

/-- Let `b` be a finite tuple of elements that are algebraic over `C`. If `φ(a; b)` holds, then
`φ(x; b)` does not Kim-divide over `C`, because an indiscernible sequence over `C` that starts with
`b` is constant. -/
theorem Formula.not_kimDividesOver_of_mem_acl_right [Finite β] (hb : ∀ i, b i ∈ L.acl M C)
    (hab : φ.Realize (Sum.elim a b)) : ¬ φ.KimDividesOver b C := by
  rintro ⟨c, ⟨hc, -⟩, rfl, hno⟩
  obtain ⟨D, hD, hfin, hcD⟩ := exists_finite_definable_of_mem_acl hb
  have := hfin.to_subtype
  -- all members of the sequence lie in the finite set `D`, and so two of them are equal
  have h (i : ℕ) : c i ∈ D := by
    have hi : L.SameTypeOver C (c 0) (c i) := by
      have := SameType.comp (hc.sameTypeOver (J := Unit) (e := fun _ => 0) (e' := fun _ => i)
        (by simp)) (Sum.map (fun y => ((), y)) id)
      rwa [Sum.elim_comp_map, Sum.elim_comp_map] at this
    obtain ⟨x, hx, hxc⟩ := hi.exists_mem_realize (α := β) (φ := Formula.iInf fun k =>
      (Term.var (Sum.inl k)).equal (Term.var (Sum.inr k))) hD ⟨c 0, hcD, by simp⟩
    rwa [show x = c i from funext fun k => by simpa using (Formula.realize_iInf.1 hxc) k] at hx
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun i => (⟨c i, h i⟩ : D)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have heq : c i = c j := congrArg Subtype.val heq
  -- by indiscernibility all members of the sequence are equal
  refine hno ⟨a, fun m => ?_⟩
  suffices h0 : c 0 = c m by rwa [← h0]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  have hs := hc.sameTypeOver (J := Fin 2) (e := ![i, j]) (e' := ![0, m]) (by
    simp [Fin.forall_fin_two, hlt, hm, hlt.le])
  refine funext fun k => ?_
  have := (hs ((Term.var (Sum.inl (0, k))).equal (Term.var (Sum.inl (1, k))))).1 (by
    simp [Formula.realize_equal, heq])
  simpa [Formula.realize_equal] using this

/-- Every tuple is Kim-independent over `C` from every tuple of elements that are algebraic over
`C`. -/
theorem kimIndependent_of_mem_acl_right (a : α → M) (hb : ∀ i, b i ∈ L.acl M C) :
    L.KimIndependent C a b := by
  refine fun n φ d hd h => Formula.not_kimDividesOver_of_mem_acl_right (fun i => ?_) h
  rcases hd i with h | ⟨k, hk⟩
  · exact (L.acl M).le_closure C h
  · exact hk ▸ hb k

end AlgebraicParameters

/-- Suppose that in every model of `T` every formula with parameters from a set `A` that has a
solution has a solution whose entries are algebraic over `A`. Then `T` satisfies the existence
axiom. -/
theorem Theory.hasExistence_of_forall_exists_mem_acl {T : L.Theory}
    (h : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (A : Set M) (m n : ℕ)
      (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → M), (∀ i, b i ∈ A) →
        (∃ a : Fin m → M, φ.Realize (Sum.elim a b)) →
          ∃ a : Fin m → M, (∀ i, a i ∈ L.acl M A) ∧ φ.Realize (Sum.elim a b)) :
    T.HasExistence := by
  rintro M _ _ _ A m a ⟨n, φ, b, hb, hab, hφ⟩
  obtain ⟨a₀, ha₀, h₀⟩ := h M A m n φ b hb ⟨a, hab⟩
  exact Formula.not_forks_of_mem_acl ha₀ h₀ hφ

end FirstOrder.Language
