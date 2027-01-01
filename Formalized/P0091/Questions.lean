module

public import Formalized.P0091.LongWalks
public import Formalized.P0091
public import Mathlib.ModelTheory.Satisfiability

/-!
# Formulas with an infinite forward chain and without closed walks

We regard a formula `φ(x; y)`, in which `x` and `y` have the same length, as a directed graph on the
tuples of this length. The strict order property gives a formula that has an infinite forward chain
and no closed walks. The paper asks (Question 7.3): is there a complete NTP₂ and NSOP theory in
which some formula has an infinite forward chain and no closed walks of any length? Such a theory
has the property SOPₙ for all `n`, and so it is not simple.

The theory of the example does not answer this question: by Proposition 7.1 of the paper, which is
`P0091.exists_forall_hasClosedWalk`, every formula with an infinite forward chain has closed walks
of all sufficiently large lengths. This is no accident. Suppose that in the models of some theory
every formula with an infinite forward chain has a closed walk of some length. Then it has closed
walks of all sufficiently large lengths. To see this, consider the formula that says that there are
walks with one edge and with two edges from `x` to `y`. It also has an infinite forward chain, and
so it has a closed walk, say of length `p`. Each of its edges can be replaced by one edge or by two
edges for `φ`. This gives closed walks for `φ` of all lengths between `p` and `2 * p`, and they can
be joined.

* `FirstOrder.Language.Theory.HasAcyclicChain`: some formula has an infinite forward chain and no
  closed walks. So the question is whether this is possible for a complete NTP₂ and NSOP theory.
* `FirstOrder.Language.Theory.HasAcyclicChain.of_not_isNSOP`,
  `FirstOrder.Language.Theory.HasAcyclicChain.hasStrongOrderProperty`: this property is implied by
  the strict order property, and it implies all strong order properties.
* `FirstOrder.Language.Theory.exists_forall_hasClosedWalk`: otherwise every formula with an infinite
  forward chain has closed walks of all sufficiently large lengths.
* `P0091.not_hasAcyclicChain_theory`: the example does not have the property.
* `P0091.exists_nsop_ntp2_closedWalks`: all properties of the example in one theorem.
-/

@[expose] public section

universe u v w

namespace FirstOrder.Language

open Cardinal P0091

variable {L : Language.{u, v}}

/-- The directed graph on the tuples of length `m` in `M` that the formula `φ(x; y)` defines. -/
def Formula.edge {m : ℕ} (φ : L.Formula (Fin m ⊕ Fin m)) (M : Type w) [L.Structure M] :
    (Fin m → M) → (Fin m → M) → Prop :=
  fun x y => φ.Realize (Sum.elim x y)

/-- In some model of the theory `T` some formula `φ(x; y)` has an infinite forward chain, but it
does not have closed walks of any length `n ≥ 1`. -/
def Theory.HasAcyclicChain (T : L.Theory) : Prop :=
  ∃ (m : ℕ) (φ : L.Formula (Fin m ⊕ Fin m)) (M : Type (max u v)) (_ : L.Structure M)
    (_ : Nonempty M) (_ : M ⊨ T), HasForwardChain (φ.edge M) ∧
      ∀ n, 1 ≤ n → ¬ HasClosedWalk (φ.edge M) n

/-- The strict order property gives a formula with an infinite forward chain and without closed
walks. -/
theorem Theory.HasAcyclicChain.of_not_isNSOP {T : L.Theory} (h : ¬ T.IsNSOP) :
    T.HasAcyclicChain := by
  simp only [Theory.IsNSOP, not_forall, not_not] at h
  obtain ⟨m, n, φ, M, h₁, h₂, h₃, hφ⟩ := h
  exact ⟨n, φ.ssubset, M, h₁, h₂, h₃, (hφ.hasStrongOrderPropertyIn le_rfl).1,
    fun k hk => (hφ.hasStrongOrderPropertyIn hk).2⟩

/-- A theory with a formula that has an infinite forward chain and no closed walks has all strong
order properties. -/
theorem Theory.HasAcyclicChain.hasStrongOrderProperty {T : L.Theory} (h : T.HasAcyclicChain)
    {n : ℕ} (hn : 1 ≤ n) : T.HasStrongOrderProperty n := by
  obtain ⟨m, φ, M, h₁, h₂, h₃, hφ, hφ'⟩ := h
  exact ⟨m, φ, M, h₁, h₂, h₃, hφ, hφ' n hn⟩

/-- **Closed walks of some length give closed walks of all large lengths.** Suppose that in every
model of `T` every formula with an infinite forward chain has a closed walk of some length `n ≥ 1`.
Then every formula with an infinite forward chain has closed walks of all sufficiently large
lengths. -/
theorem Theory.exists_forall_hasClosedWalk {T : L.Theory} (hT : ¬ T.HasAcyclicChain) {m : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin m)) {M : Type (max u v)} [L.Structure M] [Nonempty M] [M ⊨ T]
    (h : HasForwardChain (φ.edge M)) : ∃ n₀, ∀ n, n₀ ≤ n → HasClosedWalk (φ.edge M) n := by
  obtain ⟨a, ha⟩ := h
  -- the formula that says that there are walks with one and with two edges
  have hψ (x y : Fin m → M) : (φ ⊓ φ.walk 1).edge M x y ↔
      φ.edge M x y ∧ IsWalk (φ.edge M) 2 x y := by
    rw [Formula.edge, Formula.realize_inf, realize_walk_iff]
    rfl
  obtain ⟨p, hp, c, hcp, hc⟩ : ∃ p, 1 ≤ p ∧ HasClosedWalk ((φ ⊓ φ.walk 1).edge M) p := by
    by_contra! hno
    refine hT ⟨m, φ ⊓ φ.walk 1, M, inferInstance, inferInstance, inferInstance,
      ⟨fun i => a (2 * i), fun i j hij => (hψ _ _).2 ⟨ha _ _ (by omega), ?_⟩⟩, hno⟩
    exact ⟨fun k => if k = 2 then a (2 * j) else a (2 * i + k), rfl, rfl, fun k hk => by
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      exacts [ha _ _ (by omega), ha _ _ (by omega)]⟩
  simp only [hψ] at hc
  -- closed walks of all lengths between `p` and `2 * p`
  have h₁ (n : ℕ) (hn : p ≤ n) (hn' : n ≤ 2 * p) : IsWalk (φ.edge M) n (c 0) (c 0) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hp
    have hi (i : Fin (r + 1)) : c ((i + 1 : Fin (r + 1)) : ℕ) = c (i + 1) := by
      rw [Fin.val_add_one]
      split_ifs with h
      · rw [h, Fin.val_last, hcp]
      · rfl
    refine isWalk_of_circle (s := 1) (x := fun i : Fin (r + 1) => c i) (fun i => ?_) (fun i => ?_)
      (by omega) (by omega)
    · refine ⟨fun k => c (i + k), rfl, (hi i).symm, fun k hk => ?_⟩
      obtain rfl : k = 0 := by omega
      exact (hc i i.2).1
    · rw [hi]
      exact (hc i i.2).2
  refine ⟨p, fun n hn => ?_⟩
  suffices h : IsWalk (φ.edge M) n (c 0) (c 0) from
    let ⟨d, hd, hd', hd''⟩ := h
    ⟨d, hd'.trans hd.symm, hd''⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn' : n ≤ 2 * p
    · exact h₁ n hn hn'
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact (ih k (by omega) (by omega)).trans (h₁ p le_rfl (by omega))

end FirstOrder.Language

namespace P0091

open FirstOrder FirstOrder.Language Cardinal

/-- **The example does not answer Question 7.3.** In the theory of the example every formula with an
infinite forward chain has closed walks. -/
theorem not_hasAcyclicChain_theory : ¬ theory.HasAcyclicChain := by
  rintro ⟨m, φ, M, _, _, _, h, h'⟩
  obtain ⟨n₀, hn₀⟩ := exists_forall_hasClosedWalk.{0} (r := 0) (φ.relabel .inl)
  have hφ : (fun x y : Fin m → M => (φ.relabel (.inl : _ → _ ⊕ Fin 0)).Realize
      (Sum.elim (Sum.elim x y) Fin.elim0)) = φ.edge M := by
    funext x y
    rw [Formula.realize_relabel, Sum.elim_comp_inl]
    rfl
  have := hn₀ (M := M) Fin.elim0
  rw [hφ] at this
  exact h' (n₀ + 1) (by omega) (this h _ (by omega))

/-- **Theorem.** There is a complete theory in a countable language that has quantifier elimination,
is NSOP and NTP₂, and is not simple. It has the strong order property SOPₙ for every `n ≥ 3`, but
the formula has to depend on `n`: for every formula `φ(x; y; z)` in which `x` and `y` have the same
length there is a number `n₀` such that, for all tuples `c` in models of the theory, if `φ(x; y; c)`
has an infinite forward chain, then it has a closed walk of length `n` for every `n ≥ n₀`. -/
theorem exists_nsop_ntp2_closedWalks : ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧
    T.IsComplete ∧ Theory.HasQuantifierElimination.{0} T ∧ T.IsNSOP ∧ T.IsNTP2 ∧ ¬ T.IsSimple ∧
      (∀ n, 3 ≤ n → T.HasStrongOrderProperty n) ∧
      ∀ (m r : ℕ) (φ : L.Formula ((Fin m ⊕ Fin m) ⊕ Fin r)), ∃ n₀ : ℕ, ∀ (M : Type) [L.Structure M]
        [Nonempty M] [M ⊨ T] (c : Fin r → M),
          HasForwardChain (fun x y : Fin m → M => φ.Realize (Sum.elim (Sum.elim x y) c)) →
            ∀ n, n₀ ≤ n →
              HasClosedWalk (fun x y : Fin m → M => φ.Realize (Sum.elim (Sum.elim x y) c)) n :=
  ⟨lang, theory, card_lang_le, isComplete_theory, hasQuantifierElimination_theory, isNSOP_theory,
    isNTP2_theory, not_isSimple_theory, fun _ hn => hasStrongOrderProperty_theory (by omega),
    fun _ _ φ => (exists_forall_hasClosedWalk.{0} φ).imp fun _ h _ _ _ _ c => h c⟩

end P0091
