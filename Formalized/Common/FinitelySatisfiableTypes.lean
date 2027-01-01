module

public import Formalized.Common.InvariantTypes
public import Mathlib.Order.Filter.Cofinite
import Formalized.Common.FiniteBlock
import Mathlib.ModelTheory.Encoding
import Mathlib.Order.Filter.Ultrafilter.Cardinality
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Finitely satisfiable global types and their Morley sequences

Let `U` be a structure, for example a monster model, and let `A` be a subset of `U`.

* `FirstOrder.Language.GlobalType.IsFinitelySatisfiableIn`: the global type `p` is finitely
  satisfiable in `A`, that is, any finitely many formulas in `p` have a common solution in `A`.
* `FirstOrder.Language.GlobalType.isFinitelySatisfiableIn_limit`: a limit of tuples from `A` is
  finitely satisfiable in `A`.
* `FirstOrder.Language.GlobalType.IsFinitelySatisfiableIn.isInvariant`: a global type that is
  finitely satisfiable in `A` is invariant over `A`.
* `FirstOrder.Language.GlobalType.IsInvariant.sameTypeOver_of_isMorleySequence`: any two Morley
  sequences over `A` of a global type that is invariant over `A` have the same type over `A`.
* `FirstOrder.Language.GlobalType.exists_set_ultrafilter`: let `u₀, u₁, …` be a sequence of tuples
  from a countable set `A`. Then there are `2 ^ 2 ^ ℵ₀` nonprincipal ultrafilters on `ℕ` such that
  the limits of this sequence along these ultrafilters all have the same Morley sequences over `A`.
  This is a count: there are `2 ^ 2 ^ ℵ₀` ultrafilters, but at most `2 ^ ℵ₀` types over `A`.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal

namespace FirstOrder.Language.GlobalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {α : Type u₁} {β : Type u₂}

/-- The global type `p` is **finitely satisfiable** in the set `A`: any finitely many formulas in
`p` are satisfied by a common tuple from `A`. -/
def IsFinitelySatisfiableIn (p : L.GlobalType U α) (A : Set U) : Prop :=
  ∀ s : Finset (L.Formula (α ⊕ U)), (s : Set (L.Formula (α ⊕ U))) ⊆ p.formulas →
    ∃ a : α → U, (∀ k, a k ∈ A) ∧ ∀ φ ∈ s, φ.Realize (Sum.elim a id)

variable {p : L.GlobalType U α} {A : Set U}

/-- If the global type `p` is finitely satisfiable in `A`, then every formula `φ(x; b)` in `p` is
satisfied by a tuple from `A`. -/
theorem IsFinitelySatisfiableIn.exists_realize (h : p.IsFinitelySatisfiableIn A)
    {φ : L.Formula (α ⊕ β)} {b : β → U} (hφ : p.Contains φ b) :
    ∃ a : α → U, (∀ k, a k ∈ A) ∧ φ.Realize (Sum.elim a b) := by
  obtain ⟨a, ha, h⟩ := h {φ.relabel (Sum.map id b)}
    (by rwa [Finset.coe_singleton, Set.singleton_subset_iff])
  exact ⟨a, ha, (contains_iff_realize a).1 (h _ (Finset.mem_singleton_self _))⟩

/-- A limit of tuples from the set `A` is finitely satisfiable in `A`. -/
theorem isFinitelySatisfiableIn_limit {ι : Type*} {𝒰 : Ultrafilter ι} {a : ι → α → U}
    (h : ∀ i k, a i k ∈ A) : (limit (L := L) 𝒰 a).IsFinitelySatisfiableIn A := fun s hs => by
  obtain ⟨i, hi⟩ := ((Filter.eventually_all_finset s).2 fun _ hφ => hs hφ).exists
  exact ⟨a i, h i, hi⟩

/-- A global type that is finitely satisfiable in the set `A` is invariant over `A`. -/
theorem IsFinitelySatisfiableIn.isInvariant (h : p.IsFinitelySatisfiableIn A) :
    p.IsInvariant A := by
  classical
  suffices key : ∀ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b c : Fin n → U), L.SameTypeOver A b c →
      p.Contains φ b → p.Contains φ c from
    fun n φ b c hbc => ⟨key n φ b c hbc, key n φ c b hbc.symm⟩
  intro n φ b c hbc hb
  by_contra hc
  obtain ⟨a, ha, h⟩ := h {φ.relabel (Sum.map id b), φ.not.relabel (Sum.map id c)} (by
    rw [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hb, contains_not.2 hc⟩)
  have h₁ := (contains_iff_realize a).1 (h _ (Finset.mem_insert_self _ _))
  have h₂ := (contains_iff_realize a).1
    (h _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  refine Formula.realize_not.1 h₂ ?_
  have key := hbc.realize_iff (φ.relabel Sum.swap) a ha
  rw [Formula.realize_relabel, Sum.elim_swap, Formula.realize_relabel, Sum.elim_swap] at key
  exact key.1 h₁

/-! ### Uniqueness of Morley sequences -/

/-- Let the global type `p` be invariant over `A`. If the tuples `b` and `c`, which may be infinite,
have the same type over `A`, then `p` contains `φ(x; b)` if and only if it contains `φ(x; c)`. -/
theorem IsInvariant.contains_iff (h : p.IsInvariant A) (φ : L.Formula (α ⊕ β)) {b c : β → U}
    (hbc : L.SameTypeOver A b c) : p.Contains φ b ↔ p.Contains φ c := by
  obtain ⟨n, r, ψ, -, hψ⟩ := φ.exists_fin_realize_iff
  have key (b : β → U) : p.Contains φ b ↔ p.Contains ψ (b ∘ r) :=
    mem_congr fun a => by rw [contains_iff_realize, contains_iff_realize, hψ]
  rw [key, key]
  refine h n ψ _ _ fun θ => ?_
  have := hbc (θ.relabel (Sum.map r id))
  rwa [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_comp_map,
    Sum.elim_comp_map] at this

/-- **Uniqueness of Morley sequences.** Let the global type `p` be invariant over `A`. Then any two
Morley sequences of `p` over `A` have the same type over `A`. -/
theorem IsInvariant.sameTypeOver_of_isMorleySequence (h : p.IsInvariant A) {a b : ℕ → α → U}
    (ha : p.IsMorleySequence A a) (hb : p.IsMorleySequence A b) :
    L.SameTypeOver A (Function.uncurry a) (Function.uncurry b) := by
  classical
  -- the first `n` tuples of the sequences
  have key (n : ℕ) : L.SameTypeOver A (fun x : Fin n × α => a x.1 x.2) fun x => b x.1 x.2 := by
    induction n with
    | zero => exact (funext fun x => x.1.elim0 : (fun x : Fin 0 × α => a x.1 x.2) = _) ▸ .refl _ _
    | succ n ih =>
      intro φ
      -- the last tuple comes first, and the other ones are considered as parameters
      let σ : (Fin (n + 1) × α) ⊕ A → α ⊕ ((Fin n × α) ⊕ A) := Sum.elim
        (fun x => Fin.lastCases (motive := fun _ => α ⊕ ((Fin n × α) ⊕ A)) (.inl x.2)
          (fun i => .inr (.inl (i, x.2))) x.1) fun c => .inr (.inr c)
      have hσ (a : ℕ → α → U) : Sum.elim (fun x : Fin (n + 1) × α => a x.1 x.2)
          (fun c : A => (c : U)) = Sum.elim (a n) (Sum.elim (fun x : Fin n × α => a x.1 x.2)
            fun c : A => (c : U)) ∘ σ := by
        funext x
        rcases x with ⟨i, k⟩ | c
        · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [σ]
        · rfl
      have hmem (a : ℕ → α → U) (x : (Fin n × α) ⊕ A) :
          Sum.elim (fun x : Fin n × α => a x.1 x.2) (fun c : A => (c : U)) x ∈
            A ∪ {x | ∃ j < n, ∃ k, x = a j k} := by
        rcases x with ⟨i, k⟩ | c
        · exact .inr ⟨i, i.2, k, rfl⟩
        · exact .inl c.2
      rw [hσ a, hσ b, ← Formula.realize_relabel, ← Formula.realize_relabel,
        ← (ha n).realize_iff _ _ (hmem a), ← (hb n).realize_iff _ _ (hmem b)]
      refine h.contains_iff _ fun θ => ?_
      have := ih (θ.relabel (Sum.elim id Sum.inr))
      rw [Formula.realize_relabel, Formula.realize_relabel] at this
      convert this using 2 <;> funext x <;> rcases x with x | x <;> rfl
  refine SameType.of_finset fun s => ?_
  -- a number that is larger than the indices of the tuples in `s`
  obtain ⟨n, hn⟩ : ∃ n, ∀ x ∈ s, ∀ i k, x = .inl (i, k) → i < n := by
    refine ⟨s.sup (Sum.elim (fun x => x.1 + 1) fun _ => 0), fun x hx i k hxi => ?_⟩
    subst hxi
    exact Finset.le_sup (f := Sum.elim (fun x : ℕ × α => x.1 + 1) fun _ : A => 0) hx
  let ρ : s → (Fin n × α) ⊕ A := fun x => match x with
    | ⟨.inl (i, k), hx⟩ => .inl (⟨i, hn _ hx i k rfl⟩, k)
    | ⟨.inr c, _⟩ => .inr c
  have := (key n).comp ρ
  convert this using 1 <;> funext x <;> rcases x with ⟨⟨i, k⟩ | c, hx⟩ <;> rfl

/-! ### Limits along different ultrafilters -/

/-- **Many limits with the same Morley sequences.** Let `U` be a `κ`-saturated structure in a
countable language, where `κ` is uncountable. Let `u₀, u₁, …` be finite tuples from a countable
subset `A` of `U`. Then there is a set of `2 ^ 2 ^ ℵ₀` nonprincipal ultrafilters on `ℕ` with the
following property. If `p` and `q` are the limits of the sequence along two of these ultrafilters,
then all Morley sequences over `A` of `p` and of `q` have the same type over `A`. -/
theorem exists_set_ultrafilter {L : Language.{0, 0}} {U : Type} [L.Structure U] {α : Type}
    [Finite α] [Countable L.Symbols] {κ : Cardinal.{0}} (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ)
    {A : Set U} (hA : A.Countable) (u : ℕ → α → U) (hu : ∀ i k, u i k ∈ A) :
    ∃ S : Set (Ultrafilter ℕ), #S = 2 ^ (2 ^ (ℵ₀ : Cardinal.{0}) : Cardinal) ∧
      (∀ 𝒟 ∈ S, (𝒟 : Filter ℕ) ≤ Filter.cofinite) ∧ ∀ 𝒟 ∈ S, ∀ ℰ ∈ S, ∀ a b : ℕ → α → U,
        (limit (L := L) 𝒟 u).IsMorleySequence A a → (limit (L := L) ℰ u).IsMorleySequence A b →
          L.SameTypeOver A (Function.uncurry a) (Function.uncurry b) := by
  classical
  have := hA.to_subtype
  choose m hm using fun 𝒟 : Ultrafilter ℕ =>
    exists_isMorleySequence hU hκ (hA.le_aleph0.trans_lt hκ) (limit (L := L) 𝒟 u)
  -- the type of a Morley sequence, and the number `n` if the ultrafilter is principal at `n`
  let f : Ultrafilter ℕ → Set (L.Formula ((ℕ × α) ⊕ A)) × Option ℕ := fun 𝒟 =>
    ({φ | φ.Realize (Sum.elim (Function.uncurry (m 𝒟)) fun c : A => (c : U))},
      if h : ∃ n, 𝒟 = pure n then some h.choose else none)
  have hN : #(Ultrafilter ℕ) = 2 ^ (2 ^ (ℵ₀ : Cardinal.{0}) : Cardinal) := by
    rw [mk_ultrafilter_of_infinite, mk_nat]
  have hc : (ℵ₀ : Cardinal.{0}) ≤ 2 ^ (ℵ₀ : Cardinal.{0}) := (cantor _).le
  have hf : #(Set (L.Formula ((ℕ × α) ⊕ A)) × Option ℕ) <
      (2 ^ (2 ^ (ℵ₀ : Cardinal.{0}) : Cardinal) : Cardinal).ord.cof := by
    refine lt_of_le_of_lt ?_ (lt_cof_ord_power hc one_lt_two)
    rw [mk_prod, lift_id, lift_id, mk_set]
    exact mul_le_of_le hc (power_le_power_left two_ne_zero mk_le_aleph0) (mk_le_aleph0.trans hc)
  obtain ⟨c, hcS⟩ := infinite_pigeonhole_card f _ hN.ge (hc.trans (cantor _).le) hf
  refine ⟨f ⁻¹' {c}, ((mk_set_le _).trans hN.le).antisymm hcS, fun 𝒟 h𝒟 => ?_,
    fun 𝒟 h𝒟 ℰ hℰ a b ha hb => ?_⟩
  · -- a principal ultrafilter would be the only element of the set
    refine 𝒟.le_cofinite_or_eq_pure.resolve_right fun h => ?_
    have key (ℰ : Ultrafilter ℕ) (hℰ : ℰ ∈ f ⁻¹' {c}) : ℰ = 𝒟 := by
      have hs := congrArg Prod.snd
        ((Set.mem_singleton_iff.1 hℰ).trans (Set.mem_singleton_iff.1 h𝒟).symm)
      simp only [f, dite_eq_left h] at hs
      by_cases h' : ∃ n, ℰ = pure n
      · rw [dite_eq_left h'] at hs
        rw [h'.choose_spec, h.choose_spec, Option.some.inj hs]
      · rw [dite_eq_right h'] at hs
        cases hs
    have h₁ : #(f ⁻¹' {c}) ≤ 1 :=
      mk_le_one_iff_set_subsingleton.2 fun x hx y hy => (key x hx).trans (key y hy).symm
    exact (hcS.trans h₁).not_gt (one_lt_aleph0.trans_le (hc.trans (cantor _).le))
  · have h𝒟ℰ : f 𝒟 = f ℰ := (Set.mem_singleton_iff.1 h𝒟).trans (Set.mem_singleton_iff.1 hℰ).symm
    have h₁ := (isInvariant_limit (L := L) (𝒰 := 𝒟) hu).sameTypeOver_of_isMorleySequence ha (hm 𝒟)
    have h₂ := (isInvariant_limit (L := L) (𝒰 := ℰ) hu).sameTypeOver_of_isMorleySequence (hm ℰ) hb
    refine h₁.trans (SameTypeOver.trans (fun φ => ?_) h₂)
    exact Set.ext_iff.1 (congrArg Prod.fst h𝒟ℰ) φ

end FirstOrder.Language.GlobalType
