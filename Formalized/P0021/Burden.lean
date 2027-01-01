module

public import Formalized.P0021.OneVariable
import Formalized.Common.EncardUnion
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Patterns of independent rows

Let `Y` be a sort of an algebraically closed valued field `K`. A subset `S` of `Y` *has a pattern
with `n` rows* (`P0021.HasPattern K S n`) if there are `n` definable families of subsets of `Y` and
a number `m` such that for every `N` one can choose `N` members of each family with the following
properties: every element of `Y` belongs to at most `m` of the chosen members of each family, and
for every choice of one of them in each of the `n` rows there is an element of `S` that belongs to
all these `n` sets. The largest `n` with this property is the burden of `S`. In a saturated `K` this
is the usual definition by inp-patterns.

* `P0021.not_hasPattern_pi`: the set `K ^ m` does not have a pattern with `m + 1` rows. By
  quantifier elimination we have to count the truth values of comparisons of polynomials.
* `P0021.HasPattern.of_relation`: patterns are transported by relations with finite fibres.
* `P0021.HasPattern.prod`: the numbers of rows add up for products.
* `P0021.hasPattern_union`: if `S ∪ S'` has a pattern with `n` rows, then `S` or `S'` has one. This
  uses the finite product Ramsey theorem (`P0021.exists_embedding_const`).
* `P0021.hasPattern_one_iff`: a set has a pattern with one row if and only if it is infinite.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable (K : Type u) [Field K] [ValuedField K]

/-- The subset `S` of a sort has a pattern with `n` rows: there are `n` definable families `F i` of
sets and a number `m` such that for every `N` there are parameters `c i j`, for `j < N`, with the
following properties. Every point belongs to at most `m` of the sets `F i (c i j)` for each `i`, and
for every function `f` there is a point of `S` that belongs to `F i (c i (f i))` for all `i`. -/
def HasPattern {Y : Type*} [PlotSpace valLang K Y] (S : Set Y) (n : ℕ) : Prop :=
  ∃ (l m : ℕ) (F : Fin n → (Fin l → K) → Set Y), (∀ i, Def[K] (F i)) ∧
    ∀ N : ℕ, ∃ c : Fin n → Fin N → Fin l → K, (∀ i y, {j | y ∈ F i (c i j)}.encard ≤ m) ∧
      ∀ f : Fin n → Fin N, ∃ y ∈ S, ∀ i, y ∈ F i (c i (f i))

variable {K} {Y Y' : Type*} [PlotSpace valLang K Y] [PlotSpace valLang K Y'] {S S' : Set Y} {n : ℕ}

/-- The definition of a pattern with arbitrary finite types as index sets. -/
theorem hasPattern_of_fintype {I β : Type} [Fintype I] [Finite β] {m : ℕ}
    {F : I → (β → K) → Set Y} (hF : ∀ i, Def[K] (F i))
    (h : ∀ N : ℕ, ∃ c : I → Fin N → β → K, (∀ i y, {j | y ∈ F i (c i j)}.encard ≤ m) ∧
      ∀ f : I → Fin N, ∃ y ∈ S, ∀ i, y ∈ F i (c i (f i))) :
    HasPattern K S (Fintype.card I) := by
  obtain ⟨l, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  let e' := (Fintype.equivFin I).symm
  refine ⟨l, m, fun i u => F (e' i) (u ∘ e), fun i => ?_, fun N => ?_⟩
  · exact (hF (e' i)).comp (g := fun (u : Fin l → K) b => u (e b)) (by fun_prop)
  · obtain ⟨c, hc, h⟩ := h N
    refine ⟨fun i j => c (e' i) j ∘ e.symm, fun i y => ?_, fun f => ?_⟩
    · simpa [Function.comp_assoc] using hc (e' i) y
    · obtain ⟨y, hy, h⟩ := h (f ∘ e'.symm)
      refine ⟨y, hy, fun i => ?_⟩
      simpa [Function.comp_assoc] using h (e' i)

theorem HasPattern.mono_set (h : HasPattern K S n) (hS : S ⊆ S') : HasPattern K S' n := by
  obtain ⟨l, m, F, hF, h⟩ := h
  refine ⟨l, m, F, hF, fun N => ?_⟩
  obtain ⟨c, hc, h⟩ := h N
  exact ⟨c, hc, fun f => (h f).imp fun y hy => ⟨hS hy.1, hy.2⟩⟩

theorem HasPattern.mono {n' : ℕ} (h : HasPattern K S n) (hn : n' ≤ n) : HasPattern K S n' := by
  obtain ⟨l, m, F, hF, h⟩ := h
  refine ⟨l, m, fun i => F (Fin.castLE hn i), fun i => hF _, fun N => ?_⟩
  obtain ⟨c, hc, h⟩ := h (N + 1)
  refine ⟨fun i j => c (Fin.castLE hn i) j.castSucc, fun i y => ?_, fun f => ?_⟩
  · refine le_trans ?_ (hc (Fin.castLE hn i) y)
    rw [← (Fin.castSucc_injective N).encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨j, hj, rfl⟩
    exact hj
  · obtain ⟨y, hy, h⟩ := h fun i => if hi : (i : ℕ) < n' then (f ⟨i, hi⟩).castSucc else Fin.last N
    refine ⟨y, hy, fun i => ?_⟩
    simpa using h (Fin.castLE hn i)

/-- Transport of patterns by a relation `G`: every element of `S` is related to an element of `S'`,
and at most `N₀` elements are related to a given one. -/
theorem HasPattern.of_relation [IsSort valLang K Y] {S' : Set Y'} (h : HasPattern K S n)
    {G : Set (Y × Y')} (hG : DefSet[K] G) {N₀ : ℕ} (hN₀ : ∀ y, {a | (a, y) ∈ G}.encard ≤ N₀)
    (hS : ∀ a ∈ S, ∃ y ∈ S', (a, y) ∈ G) : HasPattern K S' n := by
  obtain ⟨l, m, F, hF, h⟩ := h
  refine ⟨l, N₀ * m, fun i c => {y | ∃ a, a ∈ F i c ∧ (a, y) ∈ G}, fun i => ?_, fun N => ?_⟩
  · have := hF i
    fun_prop (disch := assumption)
  · obtain ⟨c, hc, h⟩ := h N
    refine ⟨c, fun i y => ?_, fun f => ?_⟩
    · have h₁ : {j | y ∈ {y | ∃ a, a ∈ F i (c i j) ∧ (a, y) ∈ G}} =
          ⋃ a ∈ {a | (a, y) ∈ G}, {j | a ∈ F i (c i j)} := by
        ext j; simp [and_comm]
      refine (congrArg encard h₁).trans_le ?_
      rw [Nat.cast_mul]
      exact encard_biUnion_le_mul (hN₀ y) fun a _ => hc i a
    · obtain ⟨a, ha, h⟩ := h f
      obtain ⟨y, hy, hay⟩ := hS a ha
      exact ⟨y, hy, fun i => ⟨a, h i, hay⟩⟩

theorem HasPattern.prod {S' : Set Y'} {n' : ℕ} (h : HasPattern K S n) (h' : HasPattern K S' n') :
    HasPattern K (S ×ˢ S') (n + n') := by
  obtain ⟨l, m, F, hF, h⟩ := h
  obtain ⟨l', m', F', hF', h'⟩ := h'
  have key := hasPattern_of_fintype (S := S ×ˢ S') (I := Fin n ⊕ Fin n') (β := Fin l ⊕ Fin l')
    (m := m + m') (F := Sum.elim (fun i u => {p | p.1 ∈ F i fun j => u (.inl j)})
      fun i u => {p | p.2 ∈ F' i fun j => u (.inr j)}) (by
      rintro (i | i)
      · have := hF i
        simp only [Sum.elim_inl]
        fun_prop
      · have := hF' i
        simp only [Sum.elim_inr]
        fun_prop) fun N => ?_
  · simpa using key
  · obtain ⟨c, hc, h⟩ := h N
    obtain ⟨c', hc', h'⟩ := h' N
    refine ⟨Sum.elim (fun i j => Sum.elim (c i j) 0) fun i j => Sum.elim 0 (c' i j), ?_,
      fun f => ?_⟩
    · rintro (i | i) y
      · exact (hc i y.1).trans (by exact_mod_cast Nat.le_add_right m m')
      · exact (hc' i y.2).trans (by exact_mod_cast Nat.le_add_left m' m)
    · obtain ⟨y, hy, h⟩ := h fun i => f (.inl i)
      obtain ⟨y', hy', h'⟩ := h' fun i => f (.inr i)
      refine ⟨(y, y'), ⟨hy, hy'⟩, ?_⟩
      rintro (i | i)
      · exact h i
      · exact h' i

/-- **The finite product Ramsey theorem.** For all `n` and `N` and every finite set `C` of colours
there is an `N'` such that for every colouring of the functions `Fin n → Fin N'` there are subsets
of `Fin N'` with `N` elements, one for each `i < n`, whose product has only one colour. -/
theorem exists_embedding_const (n N : ℕ) (C : Type) [Finite C] : ∃ N' : ℕ,
    ∀ col : (Fin n → Fin N') → C, ∃ (e : Fin n → Fin N ↪ Fin N') (t : C),
      ∀ f : Fin n → Fin N, col (fun i => e i (f i)) = t := by
  classical
  induction n generalizing C with
  | zero =>
    exact ⟨N, fun col => ⟨fun i => i.elim0, col default, fun f =>
      congrArg col (Subsingleton.elim _ _)⟩⟩
  | succ n ih =>
    have := Fintype.ofFinite C
    let M := Fintype.card C * N + 1
    obtain ⟨N₁, hN₁⟩ := ih (Fin M → C)
    refine ⟨max M N₁, fun col => ?_⟩
    let i₀ := Fin.castLE (le_max_left M N₁)
    let i₁ := Fin.castLE (le_max_right M N₁)
    obtain ⟨e, t, he⟩ := hN₁ fun f j => col (Fin.cons (i₀ j) fun i => i₁ (f i))
    -- a colour that belongs to many elements of the first row
    have hC : Nonempty C := ⟨t 0⟩
    obtain ⟨t₀, -, ht₀⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to (f := t) (n := N)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty
      (by rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin]; exact Nat.le_succ _)
    obtain ⟨T, hT, hT'⟩ := Finset.exists_subset_card_eq ht₀
    let e₀ : Fin N ↪ Fin M := (T.orderEmbOfFin hT').toEmbedding
    have he₀ (j : Fin N) : t (e₀ j) = t₀ := by
      exact (Finset.mem_filter.1 (hT (T.orderEmbOfFin_mem hT' j))).2
    refine ⟨Fin.cons (e₀.trans (Fin.castLEEmb (le_max_left M N₁)))
      fun i => (e i).trans (Fin.castLEEmb (le_max_right M N₁)), t₀, fun f => ?_⟩
    rw [← he₀ (f 0), ← he fun i => f i.succ]
    refine congrArg col (funext fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · rfl

theorem hasPattern_union (h : HasPattern K (S ∪ S') n) : HasPattern K S n ∨ HasPattern K S' n := by
  classical
  obtain ⟨l, m, F, hF, h⟩ := h
  -- patterns with a fixed number of columns
  let Q (S : Set Y) (N : ℕ) : Prop := ∃ c : Fin n → Fin N → Fin l → K,
    (∀ i y, {j | y ∈ F i (c i j)}.encard ≤ m) ∧
      ∀ f : Fin n → Fin N, ∃ y ∈ S, ∀ i, y ∈ F i (c i (f i))
  have hQ {S : Set Y} {N N' : ℕ} (c : Fin n → Fin N' → Fin l → K)
      (hc : ∀ i y, {j | y ∈ F i (c i j)}.encard ≤ m) (e : Fin n → Fin N ↪ Fin N')
      (h : ∀ f : Fin n → Fin N, ∃ y ∈ S, ∀ i, y ∈ F i (c i (e i (f i)))) : Q S N := by
    refine ⟨fun i j => c i (e i j), fun i y => ?_, h⟩
    refine le_trans ?_ (hc i y)
    rw [← (e i).injective.encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨j, hj, rfl⟩
    exact hj
  have hmono {S : Set Y} {N N' : ℕ} (hN : N ≤ N') : Q S N' → Q S N := fun ⟨c, hc, h⟩ =>
    hQ c hc (fun _ => Fin.castLEEmb hN) fun f => h _
  have key (N : ℕ) : Q S N ∨ Q S' N := by
    obtain ⟨N', hN'⟩ := exists_embedding_const n N Bool
    obtain ⟨c, hc, h⟩ := h N'
    obtain ⟨e, t, he⟩ := hN' fun f => decide (∃ y ∈ S, ∀ i, y ∈ F i (c i (f i)))
    cases t with
    | true => exact .inl (hQ c hc e fun f => of_decide_eq_true (he f))
    | false =>
      refine .inr (hQ c hc e fun f => ?_)
      obtain ⟨y, hy, hy'⟩ := h fun i => e i (f i)
      exact ⟨y, hy.resolve_left fun hyS => of_decide_eq_false (he f) ⟨y, hyS, hy'⟩, hy'⟩
  by_contra! hcon
  obtain ⟨N, hN⟩ : ∃ N, ¬ Q S N := by
    by_contra! h'
    exact hcon.1 ⟨l, m, F, hF, h'⟩
  obtain ⟨N', hN'⟩ : ∃ N, ¬ Q S' N := by
    by_contra! h'
    exact hcon.2 ⟨l, m, F, hF, h'⟩
  rcases key (max N N') with h' | h'
  · exact hN (hmono (le_max_left _ _) h')
  · exact hN' (hmono (le_max_right _ _) h')

theorem hasPattern_one_iff [IsSort valLang K Y] : HasPattern K S 1 ↔ S.Infinite := by
  constructor
  · rintro ⟨l, m, F, hF, h⟩ hfin
    obtain ⟨c, hc, h⟩ := h (S.ncard * m + 1)
    have h₁ : (univ : Set (Fin (S.ncard * m + 1))) ⊆ ⋃ y ∈ S, {j | y ∈ F 0 (c 0 j)} := fun j _ => by
      obtain ⟨y, hy, hy'⟩ := h fun _ => j
      exact mem_biUnion hy (hy' 0)
    have h₂ := (encard_le_encard h₁).trans (encard_biUnion_le_mul (hfin.cast_ncard_eq).ge
      fun y _ => hc 0 y)
    rw [encard_univ] at h₂
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h₂
    exact absurd h₂ (by exact_mod_cast Nat.not_succ_le_self _)
  · intro hS
    obtain ⟨l, π, hπ, hπ'⟩ := IsSort.exists_param valLang K Y
    refine ⟨l, 1, fun _ u => {y | y = π u}, fun _ => by fun_prop, fun N => ?_⟩
    let e := hS.natEmbedding
    choose u hu using fun j : Fin N => hπ (e j)
    refine ⟨fun _ => u, fun _ y => ?_, fun f => ⟨e (f 0), (e _).2, fun i => ?_⟩⟩
    · rw [Nat.cast_one, encard_le_one_iff]
      rintro j j' (hj : y = π (u j)) (hj' : y = π (u j'))
      rw [hj, hu, hu] at hj'
      exact Fin.ext (e.injective (Subtype.ext hj'))
    · rw [Subsingleton.elim i 0]
      exact (hu _).symm

variable [IsAlgClosed K]

/-- The set of all tuples of length `m` does not have a pattern with `m + 1` rows. -/
theorem not_hasPattern_pi (m : ℕ) : ¬ HasPattern K (univ : Set (Fin m → K)) (m + 1) := by
  classical
  rintro ⟨l, m₀, F, hF, h⟩
  choose q P Q θ hθ using fun i => exists_mvPolynomial (S := {z : Fin l ⊕ Fin m → K |
    (fun a => z (.inr a)) ∈ F i fun b => z (.inl b)}) (by
      have := hF i
      change Def[K] fun z : Fin l ⊕ Fin m → K => (fun a => z (.inr a)) ∈ F i fun b => z (.inl b)
      fun_prop)
  let κ := Σ i, Fin (q i)
  let d := Finset.univ.sup fun x : κ => max (P x.1 x.2).totalDegree (Q x.1 x.2).totalDegree
  have hd (x : κ) : max (P x.1 x.2).totalDegree (Q x.1 x.2).totalDegree ≤ d :=
    Finset.le_sup (f := fun x : κ => max (P x.1 x.2).totalDegree (Q x.1 x.2).totalDegree)
      (Finset.mem_univ x)
  obtain ⟨N, hN⟩ : ∃ N, N = m₀ ^ (m + 1) * (d * Fintype.card κ + m) ^ m + 1 := ⟨_, rfl⟩
  have hN₀ : 0 < N := hN ▸ Nat.succ_pos _
  obtain ⟨c, hc, h⟩ := h N
  choose a _ ha using h
  -- we substitute the parameters and get polynomials in `m` variables
  let G (R : ∀ i, Fin (q i) → MvPolynomial (Fin l ⊕ Fin m) K) (x : Fin N × κ) :
      MvPolynomial (Fin m) K := MvPolynomial.aeval
        (Sum.elim (MvPolynomial.C ∘ c x.2.1 x.1) MvPolynomial.X) (R x.2.1 x.2.2)
  have hG (R : ∀ i, Fin (q i) → MvPolynomial (Fin l ⊕ Fin m) K) (x : Fin N × κ) (z : Fin m → K) :
      MvPolynomial.eval z (G R x) =
        MvPolynomial.eval (Sum.elim (c x.2.1 x.1) z) (R x.2.1 x.2.2) := by
    have h₁ : (MvPolynomial.eval z).comp (MvPolynomial.aeval (R := K)
        (Sum.elim (MvPolynomial.C ∘ c x.2.1 x.1) MvPolynomial.X)).toRingHom =
        MvPolynomial.eval (Sum.elim (c x.2.1 x.1) z) := by
      refine MvPolynomial.ringHom_ext (fun r => by simp) ?_
      rintro (i | i) <;> simp
    exact congrArg (fun κ => κ (R x.2.1 x.2.2)) h₁
  have hdeg (R : ∀ i, Fin (q i) → MvPolynomial (Fin l ⊕ Fin m) K) (x : Fin N × κ) :
      (G R x).totalDegree ≤ (R x.2.1 x.2.2).totalDegree := by
    refine (MvPolynomial.totalDegree_aeval_le (D := 1) _ ?_).trans (mul_one _).le
    rintro (i | j) -
    · simp
    · simp
  have hcount := (v : Valuation K (Γ K)).ncard_range_pattern_le (G P) (G Q)
    (fun x => (hdeg P x).trans ((le_max_left _ _).trans (hd x.2)))
    (fun x => (hdeg Q x).trans ((le_max_right _ _).trans (hd x.2)))
  let pat (z : Fin m → K) : Set (Fin N × κ) :=
    {x | v (MvPolynomial.eval z (G P x)) ≤ v (MvPolynomial.eval z (G Q x))}
  -- the pattern of a point determines the sets of the rows to which it belongs
  have hpat {z z' : Fin m → K} (hz : pat z = pat z') (i : Fin (m + 1)) (j : Fin N) :
      z ∈ F i (c i j) ↔ z' ∈ F i (c i j) := by
    refine (hθ i (Sum.elim (c i j) z)).trans (Iff.trans (iff_of_eq (congrArg (θ i)
      (Set.ext fun e => ?_))) (hθ i (Sum.elim (c i j) z')).symm)
    have := Set.ext_iff.1 hz (j, ⟨i, e⟩)
    simpa only [pat, Set.mem_ofPred_eq, hG] using this
  -- so there are few choices with the same pattern
  have hfib : ∀ p ∈ Finset.univ.image fun f => pat (a f),
      (Finset.univ.filter fun f => pat (a f) = p).card ≤ m₀ ^ (m + 1) := by
    intro p hp
    obtain ⟨f₀, -, rfl⟩ := Finset.mem_image.1 hp
    let J (i : Fin (m + 1)) : Finset (Fin N) := Finset.univ.filter fun j => a f₀ ∈ F i (c i j)
    have hJ (i : Fin (m + 1)) : (J i).card ≤ m₀ := by
      have h₁ := hc i (a f₀)
      have h₂ : {j | a f₀ ∈ F i (c i j)} = (J i : Set (Fin N)) := by ext j; simp [J]
      rw [h₂, encard_coe_eq_coe_finsetCard] at h₁
      exact_mod_cast h₁
    calc _ ≤ (Fintype.piFinset J).card := by
          refine Finset.card_le_card fun f hf => Fintype.mem_piFinset.2 fun i => ?_
          rw [Finset.mem_filter] at hf ⊢
          exact ⟨Finset.mem_univ _, (hpat hf.2 i (f i)).1 (ha f i)⟩
      _ = ∏ i, (J i).card := Fintype.card_piFinset _
      _ ≤ ∏ _i : Fin (m + 1), m₀ := Finset.prod_le_prod fun i _ => hJ i
      _ = _ := by simp
  have h₁ : N ^ (m + 1) ≤ m₀ ^ (m + 1) * (d * (N * Fintype.card κ) + m).choose m := by
    calc N ^ (m + 1) = (Finset.univ : Finset (Fin (m + 1) → Fin N)).card := by simp
      _ ≤ m₀ ^ (m + 1) * (Finset.univ.image fun f => pat (a f)).card :=
        Finset.card_le_mul_card_image _ _ hfib
      _ ≤ m₀ ^ (m + 1) * (Set.range pat).ncard := by
        refine Nat.mul_le_mul_left _ ?_
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        rintro _ hp
        obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
        exact ⟨a f, rfl⟩
      _ ≤ _ := Nat.mul_le_mul_left _ (hcount.trans_eq (by simp))
  -- this is too much
  have h₂ : (d * (N * Fintype.card κ) + m).choose m ≤ (d * Fintype.card κ + m) ^ m * N ^ m := by
    refine (Nat.choose_le_pow _ _).trans ?_
    rw [← mul_pow, add_mul, mul_right_comm, mul_assoc d]
    exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right m hN₀) _) m
  have h₃ := h₁.trans (Nat.mul_le_mul_left _ h₂)
  rw [pow_succ', ← mul_assoc] at h₃
  exact (Nat.le_of_mul_le_mul_right h₃ (by positivity)).not_gt (hN ▸ Nat.lt_succ_self _)

variable (K Y) in
/-- For every sort there is a number `m` such that no subset has a pattern with `m` rows. -/
theorem exists_not_hasPattern [IsSort valLang K Y] : ∃ m, ∀ S : Set Y, ¬ HasPattern K S m := by
  obtain ⟨n, π, hπ, hπ'⟩ := IsSort.exists_param valLang K Y
  refine ⟨n + 1, fun S h => not_hasPattern_pi (K := K) n ?_⟩
  refine h.of_relation (G := {p : Y × (Fin n → K) | p.1 = π p.2}) (N₀ := 1) (by
    change Def[K] fun p : Y × (Fin n → K) => p.1 = π p.2
    fun_prop) (fun u => ?_) fun y _ => ?_
  · rw [Nat.cast_one, encard_le_one_iff]
    exact fun a b ha hb => Eq.trans ha (Eq.symm hb)
  · obtain ⟨u, hu⟩ := hπ y
    exact ⟨u, mem_univ _, hu.symm⟩

end P0021
