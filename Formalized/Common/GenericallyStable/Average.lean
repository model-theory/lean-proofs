module

public import Formalized.Common.GenericallyStable.Morley
public import Formalized.Common.NIPOneVariable
public import Mathlib.Data.Nat.Nth
public import Mathlib.Order.Sum.Order
public import Mathlib.Order.Filter.Cofinite

/-!
# A generically stable type is the average of its Morley sequences

Let `p` be a global type that is generically stable over `A`, in a structure without the
independence property. Let `a₀, a₁, …` be a Morley sequence of `p` over `A`. Then a formula
`θ(x; c)` with any parameters `c` belongs to `p` if and only if `θ(aᵢ; c)` is true for all but
finitely many `i` (P. Simon, *A guide to NIP theories*, Theorem 2.29).

* `FirstOrder.Language.GlobalType.IsInvariant.isIndiscernibleSeq`: Morley sequences of invariant
  types are indiscernible.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal

namespace FirstOrder.Language.GlobalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {α : Type u₁}
  {p : L.GlobalType U α} {A : Set U}

/-- A subsequence of a Morley sequence is a Morley sequence. -/
theorem IsMorleySequence.comp_strictMono {a : ℕ → α → U} (ha : p.IsMorleySequence A a)
    {g : ℕ → ℕ} (hg : StrictMono g) : p.IsMorleySequence A (a ∘ g) := fun i =>
  (ha (g i)).mono (Set.union_subset_union_right _ fun _ ⟨j, hj, k, hx⟩ => ⟨g j, hg hj, k, hx⟩)

/-- A strictly increasing map on `Fin n` extends to a strictly increasing map on `ℕ`. -/
theorem exists_strictMono_extension {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i : Fin n, g i = f i := by
  let B : ℕ := if h : 0 < n then f ⟨n - 1, by omega⟩ else 0
  have hB : ∀ i : Fin n, f i ≤ B := fun i => by
    have hn : 0 < n := i.pos
    simp only [B, hn, ↓reduceDIte]
    exact hf.monotone (Fin.mk_le_mk.2 (by omega))
  refine ⟨fun i => if h : i < n then f ⟨i, h⟩ else B + 1 + i, fun i j hij => ?_, fun i => ?_⟩
  · by_cases hj : j < n
    · have hi : i < n := hij.trans hj
      simp only [hi, hj, ↓reduceDIte]
      exact hf (Fin.mk_lt_mk.2 hij)
    · by_cases hi : i < n
      · simp only [hi, hj, ↓reduceDIte]
        have := hB ⟨i, hi⟩
        omega
      · simp only [hi, hj, ↓reduceDIte]
        omega
  · simp

/-- **Morley sequences of invariant types are indiscernible.** -/
theorem IsInvariant.isIndiscernibleSeq (h : p.IsInvariant A) {a : ℕ → α → U}
    (ha : p.IsMorleySequence A a) : L.IsIndiscernibleSeq ∅ a := by
  have key : ∀ (n : ℕ) (f : Fin n → ℕ), StrictMono f →
      L.SameType (fun x : Fin n × α => a (f x.1) x.2) fun x : Fin n × α => a x.1 x.2 := by
    intro n f hf
    obtain ⟨g, hg, hgf⟩ := exists_strictMono_extension hf
    have h1 := h.sameTypeOver_of_isMorleySequence (ha.comp_strictMono hg) ha
    have h2 := (sameTypeOver_empty_iff.1 (h1.mono (Set.empty_subset A))).comp
      fun x : Fin n × α => ((x.1 : ℕ), x.2)
    convert h2 using 1
    · funext x
      simp [Function.uncurry, hgf]
    · rfl
  rw [isIndiscernibleSeq_empty_iff]
  intro n f f' hf hf'
  exact (key n f hf).trans (key n f' hf').symm

/-- A sequence of natural numbers without repetitions that alternates between two infinite
sets. -/
theorem exists_injective_even {P : ℕ → Prop} (h1 : (Set.ofPred P).Infinite)
    (h0 : (Set.ofPred fun i => ¬ P i).Infinite) :
    ∃ e : ℕ → ℕ, Function.Injective e ∧ ∀ l, P (e l) ↔ Even l := by
  classical
  let e : ℕ → ℕ := fun l => if Even l then Nat.nth P (l / 2) else Nat.nth (fun i => ¬ P i) (l / 2)
  have he : ∀ l, P (e l) ↔ Even l := by
    intro l
    by_cases hl : Even l
    · simp only [e, hl, ↓reduceIte, iff_true]
      exact Nat.nth_mem_of_infinite h1 _
    · simp only [e, hl, ↓reduceIte, iff_false]
      exact Nat.nth_mem_of_infinite h0 _
  refine ⟨e, fun l l' hll' => ?_, he⟩
  have hpar : Even l ↔ Even l' := by rw [← he l, ← he l', hll']
  by_cases hl : Even l
  · have hl' := hpar.1 hl
    simp only [e, hl, hl', ↓reduceIte] at hll'
    have := Nat.nth_injective h1 hll'
    obtain ⟨k, rfl⟩ := hl
    obtain ⟨k', rfl⟩ := hl'
    omega
  · have hl' : ¬ Even l' := fun h => hl (hpar.2 h)
    simp only [e, hl, hl', ↓reduceIte] at hll'
    have := Nat.nth_injective h0 hll'
    rcases Nat.even_or_odd l with h | ⟨k, rfl⟩
    · exact absurd h hl
    · rcases Nat.even_or_odd l' with h' | ⟨k', rfl⟩
      · exact absurd h' hl'
      · omega

section NIP

variable {α : Type} {p : L.GlobalType U α} [Finite α]

/-- Along a Morley sequence of a generically stable type, in a structure without the independence
property, every formula is eventually true or eventually false. -/
theorem IsGenericallyStableOver.eventually_or (hp : p.IsGenericallyStableOver A)
    (hNIP : ∀ (γ : Type) [Finite γ] (θ : L.Formula (γ ⊕ α)),
      ∃ n, ¬ θ.HasIndependencePropertyAt U n)
    {a : ℕ → α → U} (ha : p.IsMorleySequence A a) {γ : Type} [Finite γ]
    (θ : L.Formula (α ⊕ γ)) (c : γ → U) :
    (∀ᶠ i in Filter.atTop, θ.Realize (Sum.elim (a i) c)) ∨
      ∀ᶠ i in Filter.atTop, ¬ θ.Realize (Sum.elim (a i) c) := by
  by_contra hcon
  rw [not_or, Filter.not_eventually, Filter.not_eventually] at hcon
  obtain ⟨h0, h1⟩ := hcon
  simp only [not_not] at h1
  rw [Nat.frequently_atTop_iff_infinite] at h0 h1
  obtain ⟨e, he, hpar⟩ := exists_injective_even h1 h0
  have hM : p.IsMorleySequence A (a ∘ e) :=
    (isMorleyOn_nat_iff.2 ha).comp_injective hp he
  have hind := hp.1.isInvariant.isIndiscernibleSeq hM
  obtain ⟨n, hn⟩ := hNIP γ (θ.relabel Sum.swap)
  refine hn (Formula.hasIndependencePropertyAt_of_even hind (a := c) (fun l => ?_) n)
  rw [Formula.realize_relabel]
  have : (Sum.elim c ((a ∘ e) l) ∘ Sum.swap) = Sum.elim (a (e l)) c := by
    funext x
    rcases x with x | x <;> rfl
  rw [this]
  exact hpar l

/-- **A generically stable type is the average of its Morley sequences.** Let `p` be generically
stable over a small set `A` in a saturated structure without the independence property, and let
`a` be a Morley sequence of `p` over `A`. Then `θ(x; c)` belongs to `p` if and only if `θ(aᵢ; c)`
is true for all but finitely many `i`. -/
theorem IsGenericallyStableOver.contains_iff_eventually {κ : Cardinal.{w}}
    (hU : L.IsSaturated κ U) (hκ : ℵ₀ < κ) (hA : #A < κ) (hp : p.IsGenericallyStableOver A)
    (hNIP : ∀ (γ : Type) [Finite γ] (θ : L.Formula (γ ⊕ α)),
      ∃ n, ¬ θ.HasIndependencePropertyAt U n)
    {a : ℕ → α → U} (ha : p.IsMorleySequence A a) {γ : Type} [Finite γ]
    (θ : L.Formula (α ⊕ γ)) (c : γ → U) :
    p.Contains θ c ↔ ∀ᶠ i in Filter.atTop, θ.Realize (Sum.elim (a i) c) := by
  classical
  -- a second Morley sequence, over `A`, the first sequence and `c`
  let B : Set U := (A ∪ Set.range (Function.uncurry a)) ∪ Set.range c
  have hB : #B < κ := by
    refine (mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le
      ((mk_union_le _ _).trans_lt (add_lt_of_lt hκ.le hA ?_)) ?_)
    · exact (Set.countable_range _).le_aleph0.trans_lt hκ
    · exact (Set.finite_range c).mk_lt_aleph0.trans hκ
  obtain ⟨a', ha'⟩ := exists_isMorleySequence hU hκ hB p
  -- both sequences together, the first one before the second one
  let f : ℕ ⊕ₗ ℕ → α → U := fun x => Sum.elim a a' (ofLex x)
  have hf : p.IsMorleyOn A f := by
    intro i
    obtain ⟨i | i, rfl⟩ : ∃ s, toLex s = i := ⟨ofLex i, rfl⟩
    · refine (ha i).mono (Set.union_subset_union_right _ ?_)
      rintro x ⟨j, hj, k, rfl⟩
      obtain ⟨j | j, rfl⟩ : ∃ s, toLex s = j := ⟨ofLex j, rfl⟩
      · exact ⟨j, Sum.Lex.inl_lt_inl_iff.1 hj, k, rfl⟩
      · exact absurd hj Sum.Lex.not_inr_lt_inl
    · refine (ha' i).mono ?_
      rintro x (hx | ⟨j, hj, k, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl hx))
      · obtain ⟨j | j, rfl⟩ : ∃ s, toLex s = j := ⟨ofLex j, rfl⟩
        · exact Or.inl (Or.inl (Or.inr ⟨(j, k), rfl⟩))
        · exact Or.inr ⟨j, Sum.Lex.inr_lt_inr_iff.1 hj, k, rfl⟩
  let e : ℕ → ℕ ⊕ₗ ℕ := fun l => if Even l then toLex (.inl (l / 2)) else toLex (.inr (l / 2))
  have he : Function.Injective e := by
    intro l l' h
    by_cases hl : Even l <;> by_cases hl' : Even l'
    · simp only [e, hl, hl', ↓reduceIte, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at h
      obtain ⟨k, rfl⟩ := hl
      obtain ⟨k', rfl⟩ := hl'
      omega
    · simp [e, hl, hl'] at h
    · simp [e, hl, hl'] at h
    · simp only [e, hl, hl', ↓reduceIte, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq] at h
      rcases Nat.even_or_odd l with h1 | ⟨k, rfl⟩
      · exact absurd h1 hl
      · rcases Nat.even_or_odd l' with h1 | ⟨k', rfl⟩
        · exact absurd h1 hl'
        · omega
  have hb : p.IsMorleySequence A (f ∘ e) := hf.comp_injective hp he
  have heven : ∀ i, (f ∘ e) (2 * i) = a i := fun i => by
    simp [f, e]
  have hodd : ∀ i, (f ∘ e) (2 * i + 1) = a' i := fun i => by
    have h1 : ¬ Even (2 * i + 1) := by simp
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp [f, e, h1, h2]
  have hcont : ∀ i, p.Contains θ c ↔ θ.Realize (Sum.elim (a' i) c) := fun i =>
    (ha' i).realize_iff θ c fun j => Or.inl (Or.inr ⟨j, rfl⟩)
  rcases hp.eventually_or hNIP hb θ c with h | h
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
    have h1 : p.Contains θ c := by
      rw [hcont N, ← hodd N]
      exact hN _ (by omega)
    refine iff_of_true h1 (Filter.eventually_atTop.2 ⟨N, fun i hi => ?_⟩)
    rw [← heven i]
    exact hN _ (by omega)
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
    have h1 : ¬ p.Contains θ c := by
      rw [hcont N, ← hodd N]
      exact hN _ (by omega)
    refine iff_of_false h1 fun h2 => ?_
    obtain ⟨N', hN'⟩ := Filter.eventually_atTop.1 h2
    have h3 := hN' (max N N') (le_max_right _ _)
    rw [← heven] at h3
    exact hN _ (by have := le_max_left N N'; omega) h3

end NIP

end FirstOrder.Language.GlobalType
