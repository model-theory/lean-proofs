module

public import Formalized.Common.NTP2
public import Formalized.P0091
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.ModelTheory.Order
import Formalized.Common.FiniteArrays

/-!
# P0091: a theory that is NSOP and NPM⁽²⁾, but has SOP₃

The property PM⁽²⁾ of a formula is stronger than the tree property of the second kind (TP₂). A
theory is NPM⁽²⁾ if no formula has this property. It is known that all NSOP₃ theories are NSOP and
NPM⁽²⁾. The question is whether the converse holds:

*Is every complete theory that is NSOP and NPM⁽²⁾ also NSOP₃?*

See M. Bailetti, *Toward a new dichotomy in NSOP theories*, arXiv:2611.36324v1 (2026), Question 1.1.
The answer is no (`P0091.exists_nsop_npm2_sop3`). The theory of `P0091.main` is an example. It is
NSOP and has SOP₃, and it is NPM⁽²⁾ because it is NTP₂.

## The notions in Lean

The notions NSOP, NTP₂ and SOPₙ are explained in `Formalized.P0091`. The other ones are the
following.

* `φ.RealizesGraphIn G M`: the formula `φ(x; y)` *realizes* the graph `G` in the structure `M`. This
  means that there are tuples `b v` in `M` for the vertices `v` of `G` with two properties. For
  every finite clique `W` the formulas `φ(x; b v)` with `v ∈ W` have a common solution in `M`. For
  distinct vertices `v` and `w` that are not adjacent, the formulas `φ(x; b v)` and `φ(x; b w)` have
  no common solution in `M`.
* `T.RealizesGraph φ G`: the formula `φ(x; y)` realizes the graph `G` in some model of `T`.
* `T.HasPM2 φ`: the formula `φ(x; y)` is PM⁽²⁾ in the theory `T`. This means that it realizes every
  finite graph.
* `T.IsNPM2`: no formula `φ(x; y)` in finitely many variables is PM⁽²⁾ in `T`.

This is Definition 2.4 of the paper of Bailetti for `k = 2`, together with the description of PM⁽²⁾
in its Proposition 2.5. The graphs are the simple graphs of Mathlib: they are undirected and have no
loops. Their vertices form a finite type in the lowest universe, and every finite graph is
isomorphic to such a graph. The empty set is a clique, but it gives no condition, because models are
not empty. There are two differences from that paper, and for complete theories neither of them
matters.

* In that paper all tuples lie in a monster model of a complete theory. Here they lie in some model
  of `T`, which may depend on the graph. If `T` is complete, then one may take the same model for
  all graphs, and it may be any model of `T` (`Theory.IsComplete.hasPM2_iff`).
* The original definition of PM⁽²⁾, which is Definition 2.3 of that paper, uses patterns instead of
  graphs. The two definitions are equivalent (`Theory.IsComplete.hasPM2_iff_forall_pattern`).

## Main results

* `P0091.exists_nsop_npm2_sop3`: there is a complete theory in a countable language that is NSOP and
  NPM⁽²⁾ and has SOP₃.
* `Theory.HasPM2.hasTreePropertyTwo`, `Theory.IsNTP2.isNPM2`: a formula that is PM⁽²⁾ has TP₂. So
  NTP₂ theories are NPM⁽²⁾.
* `Theory.not_isNPM2_completeTheory_set_nat`: an example of a theory that is not NPM⁽²⁾.

## The proof

Let `φ(x; y)` be PM⁽²⁾. We consider the graph whose vertices are the pairs `(i, j)` with `i, j < m`.
Two vertices are adjacent if and only if their first components are different. Tuples that realize
this graph form an array with `m` rows and `m` columns. Two formulas in the same row have no common
solution. If we choose one formula in each row, then the chosen formulas belong to a clique, and so
they have a common solution. By compactness, `φ(x; y)` has TP₂ if there are such arrays for all `m`.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {V : Type u₃}

/-! ### Definitions -/

/-- The formula `φ(x; y)` **realizes the graph** `G` in the structure `M`: there are tuples `b v`
for the vertices `v` of `G` such that for every finite clique `W` some tuple satisfies all formulas
`φ(x; b v)` with `v ∈ W`, but no tuple satisfies both `φ(x; b v)` and `φ(x; b w)` if the vertices
`v` and `w` are distinct and not adjacent. -/
def Formula.RealizesGraphIn (φ : L.Formula (α ⊕ β)) (G : SimpleGraph V) (M : Type w)
    [L.Structure M] : Prop :=
  ∃ b : V → β → M,
    (∀ W : Finset V, G.IsClique W → ∃ a : α → M, ∀ v ∈ W, φ.Realize (Sum.elim a (b v))) ∧
    ∀ v w, v ≠ w → ¬ G.Adj v w →
      ¬ ∃ a : α → M, φ.Realize (Sum.elim a (b v)) ∧ φ.Realize (Sum.elim a (b w))

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)` realizes the graph `G` in some model of the theory `T`. -/
def RealizesGraph (φ : L.Formula (α ⊕ β)) (G : SimpleGraph V) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.RealizesGraphIn G M

/-- The formula `φ(x; y)` is **PM⁽²⁾** in the theory `T`: it realizes every finite graph. For the
original definition see `Theory.IsComplete.hasPM2_iff_forall_pattern`. -/
def HasPM2 (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), T.RealizesGraph φ G

/-- The theory `T` is **NPM⁽²⁾**: no formula `φ(x; y)` in finitely many variables is PM⁽²⁾. -/
def IsNPM2 : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasPM2 φ

variable {T}

/-! ### PM⁽²⁾ implies TP₂ -/

/-- **A formula that is PM⁽²⁾ has the tree property of the second kind.** -/
theorem HasPM2.hasTreePropertyTwo [Finite α] {φ : L.Formula (α ⊕ β)} (h : T.HasPM2 φ) :
    T.HasTreePropertyTwo φ := by
  refine hasTreePropertyTwo_of_forall_exists_isArray (k := 2) fun m => ?_
  -- the vertices are the places of the array, and places in different rows are adjacent
  obtain ⟨M, _, h₁, h₂, b, hb, hb'⟩ :=
    h (Fin m × Fin m) ((⊤ : SimpleGraph (Fin m)).comap Prod.fst)
  refine ⟨M, inferInstance, h₁, h₂, fun i j => b (i, j), fun i s hs => ?_, fun f => ?_⟩
  · -- two places in the same row
    obtain ⟨j, j', hj, rfl⟩ := Finset.card_eq_two.1 hs
    rintro ⟨a, ha⟩
    exact hb' (i, j) (i, j') (by simpa using hj) (by simp) ⟨a, ha j (by simp), ha j' (by simp)⟩
  · -- one place in each row
    obtain ⟨a, ha⟩ := hb (Finset.univ.image fun i => (i, f i)) (by
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ hne
      exact fun h : i = i' => hne (by rw [h]))
    exact ⟨a, fun i => ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

/-- NTP₂ theories are NPM⁽²⁾. -/
theorem IsNTP2.isNPM2 (h : T.IsNTP2) : T.IsNPM2 :=
  fun m n φ hφ => h m n φ hφ.hasTreePropertyTwo

/-! ### An example -/

/-- Not every theory is NPM⁽²⁾. In the partial order of all sets of natural numbers, the formula
`x ⊆ y ∧ ¬ x ⊆ z`, where `y` and `z` are the parameters, is PM⁽²⁾. -/
theorem not_isNPM2_completeTheory_set_nat :
    letI := orderStructure (M := Set ℕ)
    ¬ (Language.order.completeTheory (Set ℕ)).IsNPM2 := by
  let := orderStructure (M := Set ℕ)
  have : Language.order.OrderedStructure (Set ℕ) := ⟨fun _ => Iff.rfl⟩
  let φ : Language.order.Formula (Fin 1 ⊕ Fin 2) :=
    leSymb.formula₂ (.var (.inl 0)) (.var (.inr 0)) ⊓
      (leSymb.formula₂ (.var (.inl 0)) (.var (.inr 1))).not
  have hφ (a : Fin 1 → Set ℕ) (b : Fin 2 → Set ℕ) :
      φ.Realize (Sum.elim a b) ↔ a 0 ⊆ b 0 ∧ ¬ a 0 ⊆ b 1 := by
    simp [φ, Formula.realize_rel₂]
  refine fun h => h 1 2 φ fun V _ G => ?_
  -- We number the finite sets of vertices. For the vertex `v` let `y` be the set of the numbers of
  -- all cliques that contain `v`, and let `z` be empty.
  obtain ⟨e, he⟩ := exists_injective_nat (Finset V)
  refine ⟨Set ℕ, inferInstance, inferInstance, inferInstance,
    fun v => ![{n | ∃ W, e W = n ∧ G.IsClique W ∧ v ∈ W}, ∅], fun W hW => ?_, ?_⟩
  · exact ⟨fun _ => {e W}, fun v hv => (hφ _ _).2 (by simpa using ⟨W, rfl, hW, hv⟩)⟩
  · rintro v w hne hvw ⟨a, hv, hw⟩
    obtain ⟨n, hn⟩ : (a 0).Nonempty := Set.ne_empty_iff_nonempty.1 fun h₀ =>
      ((hφ _ _).1 hv).2 h₀.subset
    obtain ⟨W, rfl, hW, hvW⟩ := ((hφ _ _).1 hv).1 hn
    obtain ⟨W', hW', -, hwW⟩ := ((hφ _ _).1 hw).1 hn
    exact hvw (hW hvW (he hW' ▸ hwW) hne)

end Theory

/-! ### The choice of the model -/

/-- The two conditions in the definition say together that, for a finite set `W` of vertices, the
formulas `φ(x; b v)` with `v ∈ W` have a common solution if and only if `W` is a clique. -/
theorem Formula.realizesGraphIn_iff {φ : L.Formula (α ⊕ β)} {G : SimpleGraph V} {M : Type w}
    [L.Structure M] : φ.RealizesGraphIn G M ↔ ∃ b : V → β → M, ∀ W : Finset V,
      (∃ a : α → M, ∀ v ∈ W, φ.Realize (Sum.elim a (b v))) ↔ G.IsClique W := by
  classical
  refine exists_congr fun b => ⟨fun h W => ⟨?_, h.1 W⟩, fun h => ⟨fun W => (h W).2, ?_⟩⟩
  · rintro ⟨a, ha⟩ v hv w hw hne
    by_contra hvw
    exact h.2 v w hne hvw ⟨a, ha v hv, ha w hw⟩
  · rintro v w hne hvw ⟨a, hv, hw⟩
    exact hvw ((h {v, w}).1 ⟨a, by simp [hv, hw]⟩ (by simp) (by simp) hne)

open scoped Classical in
/-- The sentence that says that the formula `φ(x; y)` realizes the finite graph `G`. -/
noncomputable def Formula.graphSentence [Finite α] [Finite β] [Finite V] (φ : L.Formula (α ⊕ β))
    (G : SimpleGraph V) : L.Sentence :=
  have : Finite (Finset V) := .of_injective _ Finset.coe_injective
  let θ (W : Finset V) : L.Formula (V × β) := (φ.commonSolution W).relabel fun x => (x.1.1, x.2)
  Formula.iExs (V × β)
    ((Formula.iInf fun W : Finset V => if G.IsClique W then θ W else (θ W).not).relabel Sum.inr)

/-- The meaning of the sentence `FirstOrder.Language.Formula.graphSentence`. -/
theorem Formula.realize_graphSentence [Finite α] [Finite β] [Finite V] {φ : L.Formula (α ⊕ β)}
    {G : SimpleGraph V} {M : Type w} [L.Structure M] :
    M ⊨ φ.graphSentence G ↔ φ.RealizesGraphIn G M := by
  have key (c : Prop) [Decidable c] (θ : L.Formula (V × β)) (b : V × β → M) :
      (if c then θ else θ.not).Realize b ↔ (θ.Realize b ↔ c) := by
    split_ifs with hc <;> simp [hc]
  rw [Formula.realizesGraphIn_iff, ← (Equiv.curry V β M).exists_congr_right]
  simp only [Formula.graphSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel,
    Formula.realize_iInf, key, Formula.realize_commonSolution, Subtype.forall]
  rfl

namespace Theory

variable {T : L.Theory}

/-- If a formula realizes the finite graph `G` in some model of a complete theory `T`, then it does
so in every model `M` of `T`. -/
theorem IsComplete.realizesGraph_iff [Finite α] [Finite β] [Finite V] (hT : T.IsComplete)
    {φ : L.Formula (α ⊕ β)} {G : SimpleGraph V} (M : Type w) [L.Structure M] [Nonempty M]
    [M ⊨ T] : T.RealizesGraph φ G ↔ φ.RealizesGraphIn G M := by
  constructor
  · rintro ⟨N, _, _, _, h⟩
    rw [← Formula.realize_graphSentence] at h ⊢
    exact ((hT.models_elementarily_equivalent N M).realize_sentence _).1 h
  · intro h
    let N : ModelType.{u, v, max u v u₁ u₂} T := .ulift.{u, v, max u v, max u₁ u₂} hT.1.some
    refine ⟨N, inferInstance, inferInstance, inferInstance, ?_⟩
    rw [← Formula.realize_graphSentence] at h ⊢
    exact ((hT.models_elementarily_equivalent M N).realize_sentence _).1 h

/-- **The choice of the model does not matter.** Let `M` be any model of a complete theory `T`, for
example a monster model. Then a formula is PM⁽²⁾ in `T` if and only if it realizes every finite
graph in `M`. -/
theorem IsComplete.hasPM2_iff [Finite α] [Finite β] (hT : T.IsComplete) {φ : L.Formula (α ⊕ β)}
    (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] :
    T.HasPM2 φ ↔ ∀ (V : Type) [Finite V] (G : SimpleGraph V), φ.RealizesGraphIn G M :=
  forall₃_congr fun _ _ _ => hT.realizesGraph_iff M

end Theory

/-! ### The definition by patterns -/

/-- A formula that realizes a graph realizes all induced subgraphs of it. -/
theorem Formula.RealizesGraphIn.of_embedding {V' : Type*} {φ : L.Formula (α ⊕ β)}
    {G : SimpleGraph V} {G' : SimpleGraph V'} {M : Type w} [L.Structure M]
    (h : φ.RealizesGraphIn G' M) (f : G ↪g G') : φ.RealizesGraphIn G M := by
  classical
  obtain ⟨b, hb, hb'⟩ := h
  refine ⟨fun v => b (f v), fun W hW => ?_, fun v w hne hvw =>
    hb' _ _ (f.injective.ne hne) (by rwa [f.map_adj_iff])⟩
  obtain ⟨a, ha⟩ := hb (W.image f) (by
    rw [Finset.coe_image]
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hne
    exact f.map_adj_iff.2 (hW hv hw (ne_of_apply_ne f hne)))
  exact ⟨a, fun v hv => ha _ (Finset.mem_image_of_mem _ hv)⟩

/-- **PM⁽²⁾ by patterns.** Let `M` be any model of a complete theory, for example a monster model.
The right side is the original definition of PM⁽²⁾ in `M`. A positive pattern consists of two sets
`C` and `I` of nonempty subsets of `{0, …, n - 1}`. It is reasonable if no `Z ∈ I` is contained in a
set `Y ∈ C`. The formula `φ(x; y)` realizes the pattern if there are tuples `b₀, …, bₙ₋₁` such that
the formulas `φ(x; bᵢ)` with `i ∈ Y` have a common solution for every `Y ∈ C`, but the formulas
`φ(x; bᵢ)` with `i ∈ Z` have none for any `Z ∈ I`. It is PM⁽²⁾ if it realizes all reasonable
positive patterns in which every `Z ∈ I` has exactly two elements. -/
theorem Theory.IsComplete.hasPM2_iff_forall_pattern [Finite α] [Finite β] {T : L.Theory}
    (hT : T.IsComplete) {φ : L.Formula (α ⊕ β)} (M : Type w) [L.Structure M] [Nonempty M]
    [M ⊨ T] : T.HasPM2 φ ↔ ∀ (n : ℕ) (C I : Set (Finset (Fin n))), (∀ Y ∈ C, Y.Nonempty) →
      (∀ Z ∈ I, Z.card = 2) → (∀ Z ∈ I, ∀ Y ∈ C, ¬ Z ⊆ Y) → ∃ b : Fin n → β → M,
        (∀ Y ∈ C, ∃ a : α → M, ∀ i ∈ Y, φ.Realize (Sum.elim a (b i))) ∧
        ∀ Z ∈ I, ¬ ∃ a : α → M, ∀ i ∈ Z, φ.Realize (Sum.elim a (b i)) := by
  rw [hT.hasPM2_iff M]
  constructor
  · intro h n C I _ hI hCI
    -- the graph in which the pairs in `I` are not adjacent
    let G : SimpleGraph (Fin n) :=
      { Adj i j := i ≠ j ∧ {i, j} ∉ I
        symm := ⟨fun i j hij => ⟨hij.1.symm, by rw [Finset.pair_comm]; exact hij.2⟩⟩
        loopless := ⟨fun i hi => hi.1 rfl⟩ }
    obtain ⟨b, hb, hb'⟩ := h (Fin n) G
    refine ⟨b, fun Y hY => hb Y fun i hi j hj hij => ⟨hij, fun hZ => hCI _ hZ Y hY ?_⟩,
      fun Z hZ => ?_⟩
    · exact Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj)
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 (hI Z hZ)
      rintro ⟨a, ha⟩
      exact hb' i j hij (fun h => h.2 hZ) ⟨a, ha i (by simp), ha j (by simp)⟩
  · intro h V _ G
    -- the pattern that consists of the cliques and of the pairs that are not adjacent
    have := Fintype.ofFinite V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl
    obtain ⟨b, hC, hI⟩ := h (Fintype.card V) {Y | Y.Nonempty ∧ G'.IsClique Y}
      {Z | Z.card = 2 ∧ ¬ G'.IsClique Z} (fun Y hY => hY.1) (fun Z hZ => hZ.1)
      fun Z hZ Y hY hZY => hZ.2 (hY.2.subset (Finset.coe_subset.2 hZY))
    refine Formula.RealizesGraphIn.of_embedding (G' := G')
      ⟨b, fun W hW => ?_, fun i j hij hadj => ?_⟩ (G.overFinIso rfl).toEmbedding
    · rcases W.eq_empty_or_nonempty with rfl | hne
      · exact ⟨fun _ => Classical.arbitrary M, by simp⟩
      · exact hC W ⟨hne, hW⟩
    · rintro ⟨a, hi, hj⟩
      exact hI {i, j} ⟨Finset.card_pair hij, fun h => hadj (h (by simp) (by simp) hij)⟩
        ⟨a, by simp [hi, hj]⟩

end FirstOrder.Language

/-! ### The corollary -/

namespace P0091

open FirstOrder FirstOrder.Language Cardinal

/-- **Corollary.** There is a complete theory in a countable language that is NSOP and NPM⁽²⁾, but
has SOP₃. So the answer to Question 1.1 of the paper cited above is no. -/
theorem exists_nsop_npm2_sop3 : ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧
    T.IsComplete ∧ T.IsNSOP ∧ T.IsNPM2 ∧ T.HasStrongOrderProperty 3 := by
  obtain ⟨L, T, hL, hT, -, hSOP, hTP, -, hSOPn⟩ := main
  exact ⟨L, T, hL, hT, hSOP, hTP.isNPM2, hSOPn 3 le_rfl⟩

end P0091
