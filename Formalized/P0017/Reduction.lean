module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Sequences of natural numbers for a `K_σ` equivalence relation

Let `E` be an equivalence relation on a Polish space `X` that is a union of countably many compact
sets. We attach to every point `x` a sequence `f x` of natural numbers with `1 ≤ f x j ≤ j + 1` such
that the sequences of equivalent points have a bounded difference, and if `x` and `y` are not
equivalent, then `f x` is bounded and `f y` unbounded on some infinite set of indices. This is the
argument in C. Rosendal, *Cofinal families of Borel equivalence relations and quasiorders*,
J. Symb. Log. 70 (2005), Theorem 17 and Proposition 19. Theorem 17 there is attributed to
A. S. Kechris and to A. Louveau and C. Rosendal.

Write `E` as an increasing union of symmetric compact sets `C n` such that `(x, y) ∈ C n` and
`(y, z) ∈ C n` imply `(x, z) ∈ C (n + 1)`. Let `B k` be a sequence of closed sets that contains a
base of closed neighbourhoods of every point. For a number `j` that codes `k`, `f x j` is one more
than the least `n` such that `(x, z) ∈ C n` for some `z ∈ B k`, or `j + 1` if there is no such
`n < j`.

## Main result

* `P0017.exists_sequences`.
-/

public section

open Set Topology

namespace P0017

variable {X : Type*} [TopologicalSpace X]

/-- A `K_σ` equivalence relation is an increasing union of symmetric compact sets such that the
composition of each with itself lies in the next one. -/
theorem exists_compact_exhaustion [T2Space X] (E : Setoid X)
    (hE : IsSigmaCompact {p : X × X | E p.1 p.2}) :
    ∃ C : ℕ → Set (X × X), (∀ n, IsCompact (C n)) ∧ Monotone C ∧
      (∀ n x y, (x, y) ∈ C n → (y, x) ∈ C n) ∧
      (∀ n x y z, (x, y) ∈ C n → (y, z) ∈ C n → (x, z) ∈ C (n + 1)) ∧
      ∀ x y, E x y ↔ ∃ n, (x, y) ∈ C n := by
  obtain ⟨K, hK, hU⟩ := hE
  have hKE : ∀ n x y, (x, y) ∈ K n → E x y := fun n x y h => by
    have : (x, y) ∈ ⋃ n, K n := mem_iUnion.2 ⟨n, h⟩
    rwa [hU] at this
  let sq : Set (X × X) → Set (X × X) := fun S =>
    (fun q : (X × X) × (X × X) => (q.1.1, q.2.2)) '' ((S ×ˢ S) ∩ {q | q.1.2 = q.2.1})
  have sq_compact : ∀ S, IsCompact S → IsCompact (sq S) := fun S hS =>
    ((hS.prod hS).inter_right (isClosed_eq (by fun_prop) (by fun_prop))).image (by fun_prop)
  have mem_sq : ∀ S x z, (x, z) ∈ sq S ↔ ∃ y, (x, y) ∈ S ∧ (y, z) ∈ S := by
    intro S x z
    constructor
    · rintro ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨h1, h2⟩, h3⟩, h4⟩
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      change b = c at h3
      subst h3
      exact ⟨b, h1, h2⟩
    · rintro ⟨y, h1, h2⟩
      exact ⟨((x, y), (y, z)), ⟨⟨h1, h2⟩, rfl⟩, rfl⟩
  let C : ℕ → Set (X × X) := fun n => Nat.rec (K 0 ∪ Prod.swap '' K 0)
    (fun n S => (S ∪ sq S) ∪ (K (n + 1) ∪ Prod.swap '' K (n + 1))) n
  have C0 : C 0 = K 0 ∪ Prod.swap '' K 0 := rfl
  have C1 : ∀ n, C (n + 1) = (C n ∪ sq (C n)) ∪ (K (n + 1) ∪ Prod.swap '' K (n + 1)) :=
    fun _ => rfl
  have hc : ∀ n, IsCompact (K n ∪ Prod.swap '' K n) := fun n =>
    (hK n).union ((hK n).image continuous_swap)
  have hs : ∀ n x y, (x, y) ∈ K n ∪ Prod.swap '' K n → (y, x) ∈ K n ∪ Prod.swap '' K n := by
    rintro n x y (h | ⟨⟨a, b⟩, h, h'⟩)
    · exact .inr ⟨_, h, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      exact .inl h
  have hsE : ∀ n x y, (x, y) ∈ K n ∪ Prod.swap '' K n → E x y := by
    rintro n x y (h | ⟨⟨a, b⟩, h, h'⟩)
    · exact hKE n x y h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      exact E.symm (hKE n _ _ h)
  have hmono : ∀ n, C n ⊆ C (n + 1) := fun n p hp => by
    rw [C1]; exact .inl (.inl hp)
  refine ⟨C, fun n => ?_, monotone_nat_of_le_succ hmono, fun n => ?_, fun n x y z h1 h2 => ?_,
    fun x y => ⟨fun h => ?_, ?_⟩⟩
  · induction n with
    | zero => exact hc 0
    | succ n ih => rw [C1]; exact (ih.union (sq_compact _ ih)).union (hc _)
  · induction n with
    | zero => exact hs 0
    | succ n ih =>
      intro x y h
      rw [C1] at h ⊢
      rcases h with (h | h) | h
      · exact .inl (.inl (ih x y h))
      · obtain ⟨z, h1, h2⟩ := (mem_sq _ _ _).1 h
        exact .inl (.inr ((mem_sq _ _ _).2 ⟨z, ih _ _ h2, ih _ _ h1⟩))
      · exact .inr (hs _ x y h)
  · rw [C1]
    exact .inl (.inr ((mem_sq _ _ _).2 ⟨y, h1, h2⟩))
  · have : (x, y) ∈ ⋃ n, K n := by rw [hU]; exact h
    obtain ⟨n, hn⟩ := mem_iUnion.1 this
    refine ⟨n, ?_⟩
    cases n with
    | zero => exact .inl hn
    | succ n => exact .inr (.inl hn)
  · rintro ⟨n, h⟩
    induction n generalizing x y with
    | zero => exact hsE 0 x y h
    | succ n ih =>
      rw [C1] at h
      rcases h with (h | h) | h
      · exact ih x y h
      · obtain ⟨z, h1, h2⟩ := (mem_sq _ _ _).1 h
        exact E.trans (ih _ _ h1) (ih _ _ h2)
      · exact hsE _ x y h

/-- A sequence of closed sets that contains a base of closed neighbourhoods of every point. -/
theorem exists_closed_base [RegularSpace X] [SecondCountableTopology X] :
    ∃ B : ℕ → Set X, (∀ k, IsClosed (B k)) ∧ ∀ x, ∀ V ∈ 𝓝 x, ∃ k, x ∈ B k ∧ B k ⊆ V := by
  obtain ⟨b, hb⟩ := ((TopologicalSpace.countable_countableBasis X).insert univ).exists_eq_range
    (insert_nonempty _ _)
  refine ⟨fun k => closure (b k), fun k => isClosed_closure, fun x V hV => ?_⟩
  obtain ⟨t, ht, hx, htV⟩ :=
    (TopologicalSpace.isBasis_countableBasis X).exists_closure_subset hV
  have : t ∈ range b := hb ▸ mem_insert_of_mem _ ht
  obtain ⟨k, rfl⟩ := this
  exact ⟨k, subset_closure hx, htV⟩

/-- **The sequences of a `K_σ` equivalence relation.** -/
theorem exists_sequences [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (E : Setoid X)
    (hE : IsSigmaCompact {p : X × X | E p.1 p.2}) :
    ∃ f : X → ℕ → ℕ, (∀ j, Measurable fun x => f x j) ∧
      (∀ x j, 1 ≤ f x j ∧ f x j ≤ j + 1) ∧
      (∀ x y, E x y → ∃ D, ∀ j, f x j ≤ f y j + D ∧ f y j ≤ f x j + D) ∧
      ∀ x y, ¬ E x y → ∃ C, ∀ M, ∃ j ≥ M, f x j ≤ C ∧ M ≤ f y j := by
  obtain ⟨C, hC, hmono, hsymm, hcomp, hEC⟩ := exists_compact_exhaustion E hE
  obtain ⟨B, hB, hbase⟩ := exists_closed_base (X := X)
  let g : X → ℕ → ℕ := fun x j =>
    sInf {n | j ≤ n ∨ ∃ z ∈ B (Nat.unpair j).1, (x, z) ∈ C n}
  have hg : ∀ x j n, g x j ≤ n ↔ j ≤ n ∨ ∃ z ∈ B (Nat.unpair j).1, (x, z) ∈ C n := by
    intro x j n
    constructor
    · intro h
      have h1 : g x j ∈ {n | j ≤ n ∨ ∃ z ∈ B (Nat.unpair j).1, (x, z) ∈ C n} :=
        Nat.sInf_mem ⟨j, .inl le_rfl⟩
      rcases h1 with h1 | ⟨z, hz, h1⟩
      · exact .inl (h1.trans h)
      · exact .inr ⟨z, hz, hmono h h1⟩
    · exact fun h => Nat.sInf_le h
  have hbound : ∀ x y m, (x, y) ∈ C m → ∀ j, g y j ≤ g x j + (m + 1) := by
    intro x y m h j
    rw [hg]
    rcases (hg x j _).1 le_rfl with h1 | ⟨z, hz, h1⟩
    · exact .inl (by omega)
    · refine .inr ⟨z, hz, hmono (show max m (g x j) + 1 ≤ _ by omega) ?_⟩
      exact hcomp _ y x z (hmono (le_max_left _ _) (hsymm _ _ _ h)) (hmono (le_max_right _ _) h1)
  refine ⟨fun x j => g x j + 1, fun j => ?_,
    fun x j => ⟨Nat.le_add_left 1 _, ?_⟩, fun x y h => ?_, fun x y h => ?_⟩
  · have h1 : Measurable fun x => g x j := by
      refine measurable_of_Iic fun n => ?_
      change MeasurableSet {x | g x j ≤ n}
      by_cases hn : j ≤ n
      · convert MeasurableSet.univ using 1
        exact eq_univ_of_forall fun x => (hg x j n).2 (.inl hn)
      · have h2 : {x | g x j ≤ n} = Prod.fst '' (C n ∩ univ ×ˢ B (Nat.unpair j).1) := by
          ext x
          constructor
          · intro h
            rcases (hg x j n).1 h with h | ⟨z, hz, h⟩
            · exact absurd h hn
            · exact ⟨(x, z), ⟨h, trivial, hz⟩, rfl⟩
          · rintro ⟨⟨x, z⟩, ⟨h, _, hz⟩, rfl⟩
            exact (hg x j n).2 (.inr ⟨z, hz, h⟩)
        rw [h2]
        exact (((hC n).inter_right (isClosed_univ.prod (hB _))).image
          continuous_fst).isClosed.measurableSet
    exact h1.add_const 1
  · exact Nat.succ_le_succ ((hg x j j).2 (.inl le_rfl))
  · obtain ⟨m, hm⟩ := (hEC x y).1 h
    refine ⟨m + 1, fun j => ⟨?_, ?_⟩⟩
    · have := hbound y x m (hsymm _ _ _ hm) j
      beta_reduce
      omega
    · have := hbound x y m hm j
      beta_reduce
      omega
  · obtain ⟨n₀, hn₀⟩ := (hEC x x).1 (E.refl x)
    refine ⟨n₀ + 1, fun M => ?_⟩
    have h1 : {z | (y, z) ∈ C M}ᶜ ∈ 𝓝 x := by
      refine ((hC M).isClosed.preimage (Continuous.prodMk_right y)).isOpen_compl.mem_nhds ?_
      exact fun h2 => h (E.symm ((hEC y x).2 ⟨M, h2⟩))
    obtain ⟨k, hk, hkV⟩ := hbase x _ h1
    refine ⟨Nat.pair k M, Nat.right_le_pair k M, ?_, ?_⟩
    · have : g x (Nat.pair k M) ≤ n₀ :=
        (hg _ _ _).2 (.inr ⟨x, by rwa [Nat.unpair_pair], hn₀⟩)
      beta_reduce
      omega
    · by_contra hlt
      beta_reduce at hlt
      have h2 : g y (Nat.pair k M) ≤ M - 1 := by omega
      rcases (hg _ _ _).1 h2 with h3 | ⟨z, hz, h3⟩
      · have := Nat.right_le_pair k M
        omega
      · rw [Nat.unpair_pair] at hz
        exact hkV hz (hmono (Nat.sub_le M 1) h3)

end P0017
