module

public import Formalized.Common.DefinableOver
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.Cofinite

/-!
# Sorts of a structure, with an explicit set of parameters

Let `M` be an `L`-structure and `A` a subset of `M`. A *sort* over `A` is a type `Y` that is the
quotient of a power of `M` by an equivalence relation that is definable over `A`
(`FirstOrder.Language.SortOver`). So the elements of `Y` are elements of `M^eq`, but we do not need
the structure `M^eq`.

* `SortOver.plotSpace`: a sort is a space with plots in the sense of
  `Formalized.Common.DefinableOver`. The plots are the maps whose graph is definable. After
  `let _ := π.plotSpace` the tactic `fun_prop` proves that conditions on elements of the sort are
  definable over a given set of parameters. The projection, equality, and the quantifiers over
  elements and finite tuples of the sort are definable over `A`
  (`SortOver.definableOver_proj`, `definableOver_eq`, `definableOver_exists`,
  `definableOver_forall`, `definableOver_exists_tuple`).
* `SortOver.IsStronglyMinimal`: the sort `Y` is infinite, and in every definable family of subsets
  of `Y` there is a number `k` such that every member of the family has at most `k` elements or its
  complement has at most `k` elements. For `Y = M` this is the usual definition of a strongly
  minimal structure (`IsStronglyMinimal.self`).

In a strongly minimal sort the quantifier "for all but finitely many `y`" is definable without new
parameters (`SortOver.IsStronglyMinimal.definableOver_eventually`), and two such quantifiers can be
exchanged (`SortOver.IsStronglyMinimal.eventually_swap`).

The last part of the file has the facts on finite and infinite definable sets that are used for a
strongly minimal structure and for its sorts:

* in a definable family of sets of tuples, the size of the finite sets is bounded
  (`IsStronglyMinimal.exists_infinite_or_encard_le`);
* a minimal definable set modulo an equivalence relation with finite classes is a strongly minimal
  sort (`IsStronglyMinimal.sort_of_minimal`);
* a definable set without many disjoint infinite definable subsets is a finite union of minimal sets
  (`exists_minimal_partition`);
* a finite-to-one correspondence from a strongly minimal sort to itself does not contain many
  disjoint infinite definable sets (`SortOver.IsStronglyMinimal.not_exists_disjoint`).
-/

@[expose] public section

open Set Filter

namespace FirstOrder.Language

variable {L : Language} {M : Type*} [L.Structure M]

/-- The type `Y` is a sort of `M` over the set `A` of parameters: it is the quotient of a power of
`M` by an equivalence relation that is definable over `A`. -/
structure SortOver (L : Language) {M : Type*} [L.Structure M] (A : Set M) (Y : Type*) where
  /-- The length of the tuples that represent the elements of `Y`. -/
  n : ℕ
  /-- The element that is represented by a tuple. -/
  proj : (Fin n → M) → Y
  /-- Every element is represented by a tuple. -/
  surjective : Function.Surjective proj
  /-- It is definable over `A` whether two tuples represent the same element. -/
  definable_eq : A.Definable L {z : Fin n ⊕ Fin n → M | proj (z ∘ Sum.inl) = proj (z ∘ Sum.inr)}

namespace SortOver

variable {A B : Set M} {X Y Z : Type*} [PlotSpace L M X]

/-- A sort as a space with plots. The plots are the maps `p` for which the condition that the tuple
`u` represents `p v` is a definable condition on `v` and `u`. -/
@[reducible] def plotSpace (π : SortOver L A Y) : PlotSpace L M Y where
  IsPlot B ι _ p := B.Definable L {z : ι ⊕ Fin π.n → M | p (z ∘ Sum.inl) = π.proj (z ∘ Sum.inr)}
  mono_dcl h hp := hp.of_subset_dcl h
  isPlot_comp {C ι κ _ _ p g} hp hg := by
    have := hp.preimage_map
      (F := fun z : κ ⊕ Fin π.n → M => Sum.elim (g (z ∘ Sum.inl)) (z ∘ Sum.inr)) (by
        rintro (i | i)
        · exact (hg i).comp fun k => DefinableFun.proj L
        · exact DefinableFun.proj L)
    simpa using this

/-- The projection from the tuples to the sort is definable. -/
theorem definableOver_proj (π : SortOver L A Y) (h : A ⊆ B) :
    letI := π.plotSpace; L.DefinableOver B π.proj := by
  intro C hC ι _ p hp
  have := (π.definable_eq.mono (h.trans hC)).preimage_map
    (F := fun z : ι ⊕ Fin π.n → M => Sum.elim (p (z ∘ Sum.inl)) (z ∘ Sum.inr)) (by
      rintro (i | i)
      · exact (hp i).comp fun k => DefinableFun.proj L
      · exact DefinableFun.proj L)
  simp only [preimage_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr] at this
  exact this

/-- Equality of two elements of the sort that depend definably on `x` is a definable condition
on `x`. -/
theorem definableOver_eq (π : SortOver L A Y) {f g : X → Y}
    (hf : letI := π.plotSpace; L.DefinableOver B f)
    (hg : letI := π.plotSpace; L.DefinableOver B g) : L.DefinableOver B fun x => f x = g x := by
  let _ := π.plotSpace
  intro C hC ι _ p hp
  have h := ((hf C hC ι p hp).inter (hg C hC ι p hp)).exists_of_finite
  refine (congrArg (C.Definable L) ?_).mp h
  ext v
  simp only [mem_ofPred_eq, mem_inter_iff, Sum.elim_comp_inl, Sum.elim_comp_inr]
  constructor
  · rintro ⟨u, h₁, h₂⟩
    exact h₁.trans h₂.symm
  · intro h
    obtain ⟨u, hu⟩ := π.surjective (f (p v))
    exact ⟨u, hu.symm, by rw [← h, hu]⟩

/-- Quantification over the elements of the sort. -/
theorem definableOver_exists (π : SortOver L A Y) (h : A ⊆ B) {P : X → Y → Prop}
    (hP : letI := π.plotSpace; L.DefinableOver B fun x : X × Y => P x.1 x.2) :
    L.DefinableOver B fun x => ∃ y, P x y := by
  let _ := π.plotSpace
  have h₁ : L.DefinableOver B fun x => ∃ u, P x (π.proj u) :=
    DefinableOver.exists_tuple
      (hP.comp (DefinableOver.fst.prodMk ((π.definableOver_proj h).comp DefinableOver.snd)))
  simpa [π.surjective.exists] using h₁

/-- Quantification over the elements of the sort. -/
theorem definableOver_forall (π : SortOver L A Y) (h : A ⊆ B) {P : X → Y → Prop}
    (hP : letI := π.plotSpace; L.DefinableOver B fun x : X × Y => P x.1 x.2) :
    L.DefinableOver B fun x => ∀ y, P x y := by
  let _ := π.plotSpace
  simpa using (π.definableOver_exists h (P := fun x y => ¬ P x y) (DefinableOver.not hP)).not

/-- Quantification over the finite tuples of elements of the sort. -/
theorem definableOver_exists_tuple (π : SortOver L A Y) (h : A ⊆ B) {k : ℕ}
    {P : X → (Fin k → Y) → Prop}
    (hP : letI := π.plotSpace; L.DefinableOver B fun x : X × (Fin k → Y) => P x.1 x.2) :
    L.DefinableOver B fun x => ∃ y, P x y := by
  let _ := π.plotSpace
  have h₁ : L.DefinableOver B fun x => ∃ u : Fin k × Fin π.n → M,
      P x fun i => π.proj fun j => u (i, j) :=
    DefinableOver.exists_tuple (hP.comp (DefinableOver.fst.prodMk (DefinableOver.pi fun i =>
      (π.definableOver_proj h).comp (DefinableOver.pi fun j =>
        (DefinableOver.apply (i, j)).comp DefinableOver.snd))))
  refine (congrArg (L.DefinableOver B) ?_).mp h₁
  ext x
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨_, hu⟩
  · rintro ⟨y, hy⟩
    choose u hu using fun i => π.surjective (y i)
    exact ⟨fun q => u q.1 q.2, by simpa [hu] using hy⟩

/-- A sort is strongly minimal if it is infinite, and if for every family of subsets that is
definable with parameters there is a number `k` such that every member of the family has at most `k`
elements, or its complement has at most `k` elements. -/
def IsStronglyMinimal (π : SortOver L A Y) : Prop :=
  letI := π.plotSpace
  Infinite Y ∧ ∀ (m : ℕ) (S : (Fin m → M) → Set Y), L.DefinableOver (univ : Set M) S →
    ∃ k : ℕ, ∀ c, (S c).encard ≤ k ∨ (S c)ᶜ.encard ≤ k

omit [L.Structure M] in
/-- A set has more than `k` elements if and only if there is a family of `k + 1` different
elements. -/
theorem _root_.Set.encard_gt_iff_exists_fin {S : Set Y} {k : ℕ} :
    ¬ S.encard ≤ k ↔ ∃ y : Fin (k + 1) → Y, (∀ i j, i ≠ j → y i ≠ y j) ∧ ∀ i, y i ∈ S := by
  rw [not_le]
  constructor
  · intro h
    have h' : ((k + 1 : ℕ) : ℕ∞) ≤ S.encard := by
      rw [Nat.cast_add, Nat.cast_one]; exact Order.add_one_le_of_lt h
    obtain ⟨T, hT, hc⟩ := Set.exists_subset_encard_eq h'
    have hf : T.Finite := Set.finite_of_encard_eq_coe hc
    have _ := hf.fintype
    have hcard : Fintype.card T = k + 1 := by
      have := hc
      rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at this
      exact_mod_cast this
    let f := (Fintype.equivFinOfCardEq hcard).symm
    exact ⟨fun i => f i, fun i j hij h => hij (f.injective (Subtype.ext h)), fun i => hT (f i).2⟩
  · rintro ⟨y, hy, hS⟩
    have hi : Function.Injective y := fun i j h => by_contra fun hij => hy i j hij h
    have h₁ : (range y).encard = (k + 1 : ℕ) := by
      rw [← Set.image_univ, hi.encard_image, Set.encard_univ]; simp
    have h₂ : (range y).encard ≤ S.encard := Set.encard_le_encard (range_subset_iff.2 hS)
    rw [h₁] at h₂
    refine lt_of_lt_of_le ?_ h₂
    exact_mod_cast Nat.lt_succ_self k

namespace IsStronglyMinimal

variable {π : SortOver L A Y}

/-- In a strongly minimal sort the quantifier "for all but finitely many `y`" is definable, without
new parameters. -/
theorem definableOver_eventually (hπ : π.IsStronglyMinimal) (h : A ⊆ B) {P : X → Y → Prop}
    (hP : letI := π.plotSpace; L.DefinableOver B fun x : X × Y => P x.1 x.2) :
    L.DefinableOver B fun x => ∀ᶠ y in cofinite, P x y := by
  let _ := π.plotSpace
  intro C hC ι _ p hp
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hg : L.DefinableOver C fun x : (Fin m → M) × Y => P (p (x.1 ∘ e)) x.2 := by
    intro D hD ι' _ q hq
    exact hP D (hC.trans hD) ι' (fun v => (p ((q v).1 ∘ e), (q v).2))
      ⟨PlotSpace.isPlot_comp (PlotSpace.mono hD hp) fun i => hq.1 (e i), hq.2⟩
  obtain ⟨k, hk⟩ := hπ.2 m (fun c => {y | ¬ P (p (c ∘ e)) y})
    ((DefinableOver.set_iff.2 hg.not).mono (subset_univ C))
  have _ : Infinite Y := hπ.1
  -- the condition says that there are no `k + 1` exceptions
  have key : ∀ v : ι → M, (∀ᶠ y in cofinite, P (p v) y) ↔
      ¬ ∃ y : Fin (k + 1) → Y, (∀ i j, i ≠ j → y i ≠ y j) ∧ ∀ i, ¬ P (p v) (y i) := by
    intro v
    have hv := hk (v ∘ e.symm)
    have hve : (v ∘ e.symm) ∘ e = v := by ext i; simp
    rw [hve] at hv
    rw [← not_iff_not, not_not]
    change ¬ {y | ¬ P (p v) y}.Finite ↔ ∃ y : Fin (k + 1) → Y, (∀ i j, i ≠ j → y i ≠ y j) ∧
      ∀ i, y i ∈ {y | ¬ P (p v) y}
    rw [← Set.encard_gt_iff_exists_fin]
    constructor
    · intro h₁ h₂
      exact h₁ (Set.finite_of_encard_le_coe h₂)
    · intro h₁ h₂
      rcases hv with h₃ | h₃
      · exact h₁ h₃
      · have h₄ := h₂.union (Set.finite_of_encard_le_coe h₃)
        rw [Set.union_compl_self] at h₄
        exact Set.infinite_univ h₄
  have h₂ : L.DefinableOver B fun x => ¬ ∃ y : Fin (k + 1) → Y,
      (∀ i j, i ≠ j → y i ≠ y j) ∧ ∀ i, ¬ P x (y i) := by
    refine (π.definableOver_exists_tuple h (DefinableOver.and ?_ ?_)).not
    · refine DefinableOver.forall_finite fun i => DefinableOver.forall_finite fun j => ?_
      refine (DefinableOver.const_prop _).imp (π.definableOver_eq ?_ ?_).not
      · exact (DefinableOver.apply i).comp DefinableOver.snd
      · exact (DefinableOver.apply j).comp DefinableOver.snd
    · exact DefinableOver.forall_finite fun i => DefinableOver.not
        (hP.comp (DefinableOver.fst.prodMk ((DefinableOver.apply i).comp DefinableOver.snd)))
  refine (congrArg (C.Definable L) ?_).mp (h₂ C hC ι p hp)
  ext v
  exact (key v).symm

/-- In a strongly minimal sort a definable condition holds for all but finitely many elements, or
its negation does. -/
theorem eventually_or (hπ : π.IsStronglyMinimal) {P : Y → Prop}
    (hP : letI := π.plotSpace; L.DefinableOver (univ : Set M) P) :
    (∀ᶠ y in cofinite, P y) ∨ ∀ᶠ y in cofinite, ¬ P y := by
  let _ := π.plotSpace
  obtain ⟨k, hk⟩ := hπ.2 0 (fun _ => {y | P y})
    (DefinableOver.ofPred (hP.comp DefinableOver.snd))
  rcases hk default with h | h
  · refine .inr ?_
    change {y | ¬ ¬ P y}.Finite
    simpa using finite_of_encard_le_coe h
  · exact .inl (finite_of_encard_le_coe h)

/-- One half of `eventually_swap`. Here only one of the two sorts has to be strongly minimal. -/
theorem eventually_eventually {ρ : SortOver L A Z} (hπ : π.IsStronglyMinimal) {P : Y → Z → Prop}
    (hP : letI := π.plotSpace; letI := ρ.plotSpace
      L.DefinableOver (univ : Set M) fun p : Y × Z => P p.1 p.2)
    (h : ∀ᶠ y in cofinite, ∀ᶠ z in cofinite, P y z) :
    ∀ᶠ z in cofinite, ∀ᶠ y in cofinite, P y z := by
  let _ := π.plotSpace
  let _ := ρ.plotSpace
  have _ : Infinite Y := hπ.1
  -- a bound for the finite sets among the sets `{y | P y z}` and their complements
  obtain ⟨k, hk⟩ := hπ.2 ρ.n (fun c => {y | P y (ρ.proj c)}) (DefinableOver.ofPred
    (hP.comp (DefinableOver.snd.prodMk
      ((ρ.definableOver_proj (subset_univ A)).comp DefinableOver.fst))))
  -- for almost all `z` the condition holds for `k + 1` given elements
  have h₁ : {y | ∀ᶠ z in cofinite, P y z}.Infinite :=
    frequently_cofinite_iff_infinite.1 h.frequently
  obtain ⟨S, hS, hcard⟩ := h₁.exists_subset_card_eq (k + 1)
  filter_upwards [(eventually_all_finset S).2 fun y hy => hS hy] with z hz
  obtain ⟨c, rfl⟩ := ρ.surjective z
  rcases hk c with h₂ | h₂
  · have h₃ : ((S : Set Y).encard : ℕ∞) ≤ k := (encard_le_encard fun y hy => hz y hy).trans h₂
    rw [encard_coe_eq_coe_finsetCard, hcard] at h₃
    exact absurd h₃ (by exact_mod_cast Nat.not_succ_le_self k)
  · exact finite_of_encard_le_coe h₂

/-- In strongly minimal sorts two quantifiers "for all but finitely many" can be exchanged. -/
theorem eventually_swap {ρ : SortOver L A Z} (hπ : π.IsStronglyMinimal) (hρ : ρ.IsStronglyMinimal)
    {P : Y → Z → Prop}
    (hP : letI := π.plotSpace; letI := ρ.plotSpace
      L.DefinableOver (univ : Set M) fun p : Y × Z => P p.1 p.2) :
    (∀ᶠ y in cofinite, ∀ᶠ z in cofinite, P y z) ↔ ∀ᶠ z in cofinite, ∀ᶠ y in cofinite, P y z := by
  let _ := π.plotSpace
  let _ := ρ.plotSpace
  exact ⟨hπ.eventually_eventually hP, hρ.eventually_eventually (P := fun z y => P y z)
    (hP.comp (DefinableOver.snd.prodMk DefinableOver.fst))⟩

/-- Let `E` be a subset of `Y × Y` whose fibres over the first coordinate have at most `N` elements.
Then `E` does not contain `N + 1` pairwise disjoint infinite definable sets. -/
theorem not_exists_disjoint (hπ : π.IsStronglyMinimal) {N : ℕ} {E : Set (Y × Y)}
    (hE : ∀ x, {y | (x, y) ∈ E}.encard ≤ N) :
    letI := π.plotSpace
    ¬ ∃ F : Fin (N + 1) → Set (Y × Y), (∀ i, L.IsDefinableSetOver (univ : Set M) (F i) ∧
      F i ⊆ E ∧ (F i).Infinite) ∧ Pairwise fun i j => Disjoint (F i) (F j) := by
  let _ := π.plotSpace
  have _ : Infinite Y := hπ.1
  rintro ⟨F, hF, hd⟩
  -- the projection of every `F i` to the first coordinate is infinite, hence cofinite
  have h₁ : ∀ i, ∀ᶠ x in cofinite, ∃ y, (x, y) ∈ F i := by
    intro i
    refine (hπ.eventually_or (π.definableOver_exists (subset_univ A)
      (P := fun x y => (x, y) ∈ F i) (hF i).1)).resolve_right ?_
    intro h
    have h₂ : {x | ∃ y, (x, y) ∈ F i}.Finite := by simpa using h
    refine (hF i).2.2 (Set.Finite.subset (h₂.biUnion (t := fun x => Prod.mk x '' {y | (x, y) ∈ E})
      fun x _ => (finite_of_encard_le_coe (hE x)).image _) ?_)
    rintro ⟨x, y⟩ hxy
    exact mem_biUnion (x := x) ⟨y, hxy⟩ ⟨y, (hF i).2.1 hxy, rfl⟩
  obtain ⟨x, hx⟩ := (eventually_all.2 h₁).exists
  choose y hy using hx
  -- the fibre over `x` has too many elements
  have h₂ : Function.Injective y := by
    intro i j hij
    by_contra h
    exact disjoint_left.1 (hd h) (hy i) (hij ▸ hy j)
  have h₃ : (range y).encard ≤ N := (encard_le_encard (t := {y | (x, y) ∈ E})
    (range_subset_iff.2 fun i => (hF i).2.1 (hy i))).trans (hE x)
  rw [h₂.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h₃
  exact absurd h₃ (by exact_mod_cast Nat.not_succ_le_self N)

end IsStronglyMinimal

variable (L) in
/-- The structure `M` itself as a sort. -/
def self (A : Set M) : SortOver L A M where
  n := 1
  proj v := v 0
  surjective m := ⟨fun _ => m, rfl⟩
  definable_eq := definableOver_iff_definable.1
    ((DefinableOver.apply (Sum.inl 0)).eq (DefinableOver.apply (Sum.inr 0)))

/-- The plots of the sort `self L A` are the functions that are definable in the usual sense. -/
theorem isPlot_self_iff {ι : Type} [Finite ι] {p : (ι → M) → M} :
    (self L A).plotSpace.IsPlot B p ↔ B.DefinableFun L p := by
  change B.Definable L {z : ι ⊕ Fin 1 → M | p (z ∘ Sum.inl) = z (Sum.inr 0)} ↔ _
  rw [← definableOver_iff_definable]
  constructor
  · intro h
    refine definableOver_iff_definableFun.1 (.of_graph ?_)
    exact h.comp (g := fun q : (ι → M) × M => Sum.elim q.1 fun _ => q.2) (by fun_prop)
  · intro h
    have h' := definableOver_iff_definableFun.2 h
    exact (h'.comp (g := fun z : ι ⊕ Fin 1 → M => z ∘ Sum.inl)
      (DefinableOver.pi fun i => DefinableOver.apply (Sum.inl i))).eq (DefinableOver.apply _)

/-- The structure `M` and the sort `self L A` are the same space with plots. -/
theorem plotSpace_self : (self L A).plotSpace = (inferInstance : PlotSpace L M M) := by
  have h : (self L A).plotSpace.IsPlot = (inferInstance : PlotSpace L M M).IsPlot := by
    funext B ι _ p
    exact propext isPlot_self_iff
  generalize (self L A).plotSpace = P at h
  generalize (inferInstance : PlotSpace L M M) = Q at h
  cases P
  cases Q
  cases h
  rfl

end SortOver

/-! ### Auxiliary lemmas -/

section Auxiliary

variable {A : Set M} {X Y : Type*} [PlotSpace L M X] [PlotSpace L M Y]

/-- Every tuple is definable over the whole structure. -/
theorem DefinableOver.const_univ {I : Type*} (a : I → M) :
    L.DefinableOver (univ : Set M) fun _ : X => a :=
  DefinableOver.const_tuple fun i => (L.dcl M).le_closure univ (mem_univ (a i))

/-- Adding an element at the beginning of a tuple is definable. -/
@[fun_prop]
theorem DefinableOver.finCons {n : ℕ} {f : X → Y} {g : X → Fin n → Y} (hf : L.DefinableOver A f)
    (hg : L.DefinableOver A g) :
    L.DefinableOver A fun x => (Fin.cons (f x) (g x) : Fin (n + 1) → Y) :=
  DefinableOver.vecCons hf hg

/-- A set of tuples that is definable over `A` and a further tuple `x` is a member of a family that
is definable over `A`: it belongs to the parameter `x` of the family. -/
theorem IsDefinableSetOver.exists_family_range {α : Type} [Finite α] {k : ℕ} {x : Fin k → M}
    {S : Set (α → M)} (hS : L.IsDefinableSetOver (A ∪ range x) S) :
    ∃ F : (Fin k → M) → Set (α → M), L.DefinableOver A F ∧ F x = S := by
  classical
  obtain ⟨s, c, F, hc, hF, rfl⟩ := hS.exists_family
  have h : ∀ i, c i ∉ A → ∃ j, x j = c i := fun i hi => (hc i).resolve_left hi
  choose j hj using h
  -- replace the parameters that belong to the tuple `x` by variables
  refine ⟨fun x' => F fun i => if hi : c i ∈ A then c i else x' (j i hi),
    (hF.mono (empty_subset A)).comp (DefinableOver.pi fun i => ?_), congrArg F (funext fun i => ?_)⟩
  · by_cases hi : c i ∈ A
    · simpa only [hi, dite_true] using DefinableOver.const ((L.dcl M).le_closure A hi)
    · simpa only [hi, dite_false] using DefinableOver.apply _
  · by_cases hi : c i ∈ A
    · simp only [hi, dite_true]
    · simp only [hi, dite_false, hj i hi]

end Auxiliary

variable {A : Set M} {T : Type*}

/-- In a strongly minimal structure `M`, for every family of subsets of `M` that is definable with
parameters there is a number `k` such that every member of the family has at most `k` elements, or
its complement has at most `k` elements. -/
theorem IsStronglyMinimal.exists_encard_le_or (hM : L.IsStronglyMinimal M) {m : ℕ}
    {S : (Fin m → M) → Set M} (hS : L.DefinableOver (univ : Set M) S) :
    ∃ k : ℕ, ∀ c, (S c).encard ≤ k ∨ (S c)ᶜ.encard ≤ k := by
  have h₁ : (univ : Set M).Definable L {z : Fin m ⊕ Fin 1 → M | z (.inr 0) ∈ S (z ∘ Sum.inl)} :=
    definableOver_iff_definable.1 ((DefinableOver.set_iff.1 hS).comp
      (g := fun z : Fin m ⊕ Fin 1 → M => (z ∘ Sum.inl, z (Sum.inr 0)))
      ((DefinableOver.pi fun i => DefinableOver.apply (Sum.inl i)).prodMk (DefinableOver.apply _)))
  obtain ⟨φ, hφ⟩ := h₁
  obtain ⟨k, hk⟩ := (hM.withConstants univ).2 m φ
  refine ⟨k, fun c => ?_⟩
  have h₂ : {y | φ.Realize (Sum.elim c fun _ => y)} = S c :=
    Set.ext fun y => (Set.ext_iff.1 hφ (Sum.elim c fun _ => y)).symm
  have h₃ : {y | ¬ φ.Realize (Sum.elim c fun _ => y)} = (S c)ᶜ :=
    Set.ext fun y => not_congr (Set.ext_iff.1 h₂ y)
  rw [← h₃, ← h₂]
  exact hk c

/-- In a family of sets of tuples from a strongly minimal structure that is definable with
parameters, the number of elements of the finite sets is bounded. -/
theorem IsStronglyMinimal.exists_infinite_or_encard_le (hM : L.IsStronglyMinimal M) {k m : ℕ}
    {S : (Fin m → M) → Set (Fin k → M)} (hS : L.DefinableOver (univ : Set M) S) :
    ∃ N : ℕ, ∀ c, (S c).Infinite ∨ (S c).encard ≤ N := by
  have _ : Infinite M := hM.1
  -- bounds for the finite sets among the projections to the coordinates
  choose N hN using fun i : Fin k =>
    hM.exists_encard_le_or (S := fun c => {y | ∃ x, x ∈ S c ∧ x i = y}) (by fun_prop)
  refine ⟨∏ i, N i, fun c => or_iff_not_imp_left.2 fun hc => ?_⟩
  rw [not_infinite] at hc
  have h₁ : ∀ i, ((fun x : Fin k → M => x i) '' S c).encard ≤ N i := by
    intro i
    refine (hN i c).resolve_right fun h => ?_
    have h₂ := (hc.image fun x : Fin k → M => x i).union (finite_of_encard_le_coe h)
    rw [show {y | ∃ x, x ∈ S c ∧ x i = y} = (fun x : Fin k → M => x i) '' S c from rfl,
      union_compl_self] at h₂
    exact infinite_univ h₂
  calc (S c).encard ≤ (Set.pi univ fun i => (fun x : Fin k → M => x i) '' S c).encard :=
        encard_le_encard fun x hx i _ => ⟨x, hx, rfl⟩
    _ = ∏ i, ((fun x : Fin k → M => x i) '' S c).encard := encard_pi_eq_prod_encard
    _ ≤ ∏ i, (N i : ℕ∞) := Finset.prod_le_prod fun i _ => h₁ i
    _ = _ := by push_cast; rfl

/-- A strongly minimal structure is a strongly minimal sort of itself. -/
theorem IsStronglyMinimal.self (hM : L.IsStronglyMinimal M) :
    (SortOver.self L A).IsStronglyMinimal := by
  refine ⟨hM.1, fun m S hS => hM.exists_encard_le_or (DefinableOver.set_iff.2 ?_)⟩
  have h := (@DefinableOver.set_iff L M _ _ M _ (SortOver.self L A).plotSpace univ S).1 hS
  exact fun B hB ι _ p hp => h B hB ι p ⟨hp.1, SortOver.isPlot_self_iff.2 hp.2⟩

/-- In a strongly minimal structure a definable condition holds for all but finitely many elements,
or its negation does. -/
theorem IsStronglyMinimal.eventually_or (hM : L.IsStronglyMinimal M) {P : M → Prop}
    (hP : L.DefinableOver (univ : Set M) P) :
    (∀ᶠ y in cofinite, P y) ∨ ∀ᶠ y in cofinite, ¬ P y := by
  refine (hM.self (A := ∅)).eventually_or ?_
  rwa [SortOver.plotSpace_self]

/-- In a strongly minimal structure the quantifier "for all but finitely many `y`" is definable,
without new parameters. -/
theorem IsStronglyMinimal.definableOver_eventually (hM : L.IsStronglyMinimal M) {X : Type*}
    [PlotSpace L M X] {P : X → M → Prop} (hP : L.DefinableOver A fun x : X × M => P x.1 x.2) :
    L.DefinableOver A fun x => ∀ᶠ y in cofinite, P x y := by
  refine (hM.self (A := A)).definableOver_eventually subset_rfl ?_
  rwa [SortOver.plotSpace_self]

/-- Let `X` be an infinite definable subset of a power of a strongly minimal structure such that
every definable subset of `X` is finite or has a finite complement in `X`. Suppose that every
element of the sort `T`, with finitely many exceptions, is represented by an element of `X`, and by
only finitely many of them. Then `T` is strongly minimal. -/
theorem IsStronglyMinimal.sort_of_minimal (hM : L.IsStronglyMinimal M) (π : SortOver L A T)
    {X : Set (Fin π.n → M)} (hX : L.IsDefinableSetOver (univ : Set M) X) (hinf : X.Infinite)
    (hmin : ∀ S ⊆ X, L.IsDefinableSetOver (univ : Set M) S → S.Finite ∨ (X \ S).Finite)
    (h₁ : ∀ u ∈ X, {v ∈ X | π.proj v = π.proj u}.Finite) (h₂ : (π.proj '' X)ᶜ.Finite) :
    π.IsStronglyMinimal := by
  let _ := π.plotSpace
  refine ⟨?_, fun m S hS => ?_⟩
  · -- if `T` were finite, then `X` would be the union of finitely many finite classes
    rw [← not_finite_iff_infinite]
    intro hT
    refine hinf ((finite_iUnion (f := fun t : T => {v ∈ X | π.proj v = t}) fun t => ?_).subset
      fun v hv => mem_iUnion.2 ⟨_, hv, rfl⟩)
    by_cases h : ∃ u ∈ X, π.proj u = t
    · obtain ⟨u, hu, rfl⟩ := h
      exact h₁ u hu
    · exact finite_empty.subset fun v hv => h ⟨v, hv⟩
  · -- compare `S c` and its complement with the sets of their representatives in `X`
    have hπ := π.definableOver_proj (subset_univ A)
    have h₃ : L.DefinableOver (univ : Set M) fun c => {u | u ∈ X ∧ π.proj u ∈ S c} := by
      fun_prop (disch := assumption)
    have h₄ : L.DefinableOver (univ : Set M) fun c => {u | u ∈ X ∧ π.proj u ∉ S c} := by
      fun_prop (disch := assumption)
    obtain ⟨N₁, hN₁⟩ := hM.exists_infinite_or_encard_le h₃
    obtain ⟨N₂, hN₂⟩ := hM.exists_infinite_or_encard_le h₄
    obtain ⟨N₃, hN₃⟩ := h₂.exists_encard_eq_coe
    have key : ∀ (P : T → Prop) (N : ℕ), {u | u ∈ X ∧ P (π.proj u)}.encard ≤ N → N ≤ N₁ + N₂ →
        {t | P t}.encard ≤ (N₁ + N₂ + N₃ : ℕ) := by
      intro P N hN hN'
      have h₅ : {t | P t} ⊆ π.proj '' {u | u ∈ X ∧ P (π.proj u)} ∪ (π.proj '' X)ᶜ := by
        intro t ht
        by_cases h : t ∈ π.proj '' X
        · obtain ⟨u, hu, rfl⟩ := h
          exact .inl ⟨u, ⟨hu, ht⟩, rfl⟩
        · exact .inr h
      calc {t | P t}.encard ≤ _ := (encard_le_encard h₅).trans (encard_union_le _ _)
        _ ≤ (N : ℕ∞) + N₃ := add_le_add ((encard_image_le _ _).trans hN) hN₃.le
        _ ≤ _ := by exact_mod_cast Nat.add_le_add_right hN' N₃
    refine ⟨N₁ + N₂ + N₃, fun c => ?_⟩
    rcases hmin {u | u ∈ X ∧ π.proj u ∈ S c} (fun u hu => hu.1)
      (h₃.isDefinableSetOver (.const_univ c)) with h | h
    · exact .inl (key (· ∈ S c) N₁ ((hN₁ c).resolve_left (not_infinite.2 h)) (Nat.le_add_right _ _))
    · refine .inr (key (· ∉ S c) N₂ ((hN₂ c).resolve_left (not_infinite.2 (h.subset ?_)))
        (Nat.le_add_left _ _))
      exact fun u hu => ⟨hu.1, fun h => hu.2 h.2⟩

/-- Let `E i`, for `i ≤ r`, be pairwise disjoint infinite subsets of `Z`, and suppose that `Z` does
not contain `r + 2` pairwise disjoint infinite definable subsets. If `Z` and the sets `E i` are
definable over `A`, then `Z` is a disjoint union of `r + 1` infinite sets `E' i` that are definable
over `A`, such that every definable subset of `E' i` is finite or has a finite complement in
`E' i`. -/
theorem exists_minimal_partition_of_max [PlotSpace L M T] {Z : Set T}
    (hZ : L.IsDefinableSetOver A Z) {r : ℕ} {E : Fin (r + 1) → Set T}
    (hE : ∀ i, L.IsDefinableSetOver A (E i) ∧ E i ⊆ Z ∧ (E i).Infinite)
    (hd : Pairwise fun i j => Disjoint (E i) (E j))
    (hr : ¬ ∃ E : Fin (r + 1 + 1) → Set T, (∀ i, L.IsDefinableSetOver (univ : Set M) (E i) ∧
      E i ⊆ Z ∧ (E i).Infinite) ∧ Pairwise fun i j => Disjoint (E i) (E j)) :
    ∃ E' : Fin (r + 1) → Set T, (⋃ i, E' i) = Z ∧
      (Pairwise fun i j => Disjoint (E' i) (E' j)) ∧
      ∀ i, L.IsDefinableSetOver A (E' i) ∧ (E' i).Infinite ∧
        ∀ S ⊆ E' i, L.IsDefinableSetOver (univ : Set M) S → S.Finite ∨ (E' i \ S).Finite := by
  classical
  -- add the rest of `Z` to the first of the sets
  let E' : Fin (r + 1) → Set T := Fin.cons (Z \ ⋃ i : Fin r, E i.succ) fun i => E i.succ
  have h0 : E 0 ⊆ Z \ ⋃ i : Fin r, E i.succ := fun x hx => ⟨(hE 0).2.1 hx, fun hx' => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    exact disjoint_left.1 (hd (Fin.succ_ne_zero i).symm) hx hi⟩
  have hE' : ∀ i, L.IsDefinableSetOver A (E' i) ∧ E' i ⊆ Z ∧ (E' i).Infinite := by
    refine Fin.cases ⟨?_, sdiff_subset, (hE 0).2.2.mono h0⟩ fun i => hE i.succ
    have h₁ : L.DefinableOver A fun x => x ∈ Z ∧ ¬ ∃ i : Fin r, x ∈ E i.succ :=
      DefinableOver.and hZ (DefinableOver.exists_finite fun i : Fin r => (hE i.succ).1).not
    refine (congrArg (L.DefinableOver A) ?_).mp h₁
    ext x
    simp [E']
  have hd' : Pairwise fun i j => Disjoint (E' i) (E' j) := by
    have h₁ : ∀ j : Fin r, Disjoint (E' 0) (E' j.succ) := fun j =>
      disjoint_left.2 fun x hx hx' => hx.2 (mem_iUnion.2 ⟨j, hx'⟩)
    refine Fin.cases (Fin.cases (fun h => (h rfl).elim) fun j _ => h₁ j) fun i =>
      Fin.cases (fun _ => (h₁ i).symm) fun j hij => hd hij
  refine ⟨E', ?_, hd', fun i => ⟨(hE' i).1, (hE' i).2.2, fun S hS hSd => ?_⟩⟩
  · refine subset_antisymm (iUnion_subset fun i => (hE' i).2.1) fun x hx => ?_
    by_cases h : ∃ i : Fin r, x ∈ E i.succ
    · obtain ⟨i, hi⟩ := h
      exact mem_iUnion.2 ⟨i.succ, hi⟩
    · exact mem_iUnion.2 ⟨0, hx, fun h' => h (mem_iUnion.1 h')⟩
  · -- otherwise `S` and `E' i \ S` could be used instead of `E' i`
    by_contra hcon
    push Not at hcon
    have hu : ∀ j, L.IsDefinableSetOver (univ : Set M) (E' j) ∧ E' j ⊆ Z ∧ (E' j).Infinite :=
      fun j => ⟨(hE' j).1.mono (subset_univ A), (hE' j).2⟩
    refine hr ⟨Fin.cons S (Function.update E' i (E' i \ S)), ?_, ?_⟩
    · refine Fin.cases ⟨hSd, hS.trans (hE' i).2.1, hcon.1⟩ fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · simp only [Fin.cons_succ, Function.update_self]
        exact ⟨DefinableOver.and (hu j).1 (DefinableOver.not hSd),
          sdiff_subset.trans (hE' j).2.1, hcon.2⟩
      · simpa only [Fin.cons_succ, Function.update_of_ne hj] using hu j
    · have h₁ : ∀ j, Disjoint S (Function.update E' i (E' i \ S) j) := by
        intro j
        rcases eq_or_ne j i with rfl | hj
        · simpa only [Function.update_self] using disjoint_sdiff_right
        · simpa only [Function.update_of_ne hj] using (hd' hj.symm).mono_left hS
      have h₂ : ∀ j, Function.update E' i (E' i \ S) j ⊆ E' j := by
        intro j
        rcases eq_or_ne j i with rfl | hj
        · simpa only [Function.update_self] using sdiff_subset
        · simp only [Function.update_of_ne hj, subset_rfl]
      refine Fin.cases (Fin.cases (fun h => (h rfl).elim) fun j _ => h₁ j) fun j =>
        Fin.cases (fun _ => (h₁ j).symm) fun j' hj => ?_
      exact (hd' fun h => hj (congrArg _ h)).mono (h₂ j) (h₂ j')

/-- If an infinite definable set `Z` does not contain `l + 1` pairwise disjoint infinite definable
subsets, then there is a largest number `r + 1 ≤ l` of such subsets. -/
theorem exists_max_disjoint [PlotSpace L M T] {Z : Set T}
    (hZ : L.IsDefinableSetOver (univ : Set M) Z) (hinf : Z.Infinite) {l : ℕ}
    (h : ¬ ∃ E : Fin (l + 1) → Set T, (∀ i, L.IsDefinableSetOver (univ : Set M) (E i) ∧
      E i ⊆ Z ∧ (E i).Infinite) ∧ Pairwise fun i j => Disjoint (E i) (E j)) :
    ∃ r, r + 1 ≤ l ∧ (∃ E : Fin (r + 1) → Set T, (∀ i, L.IsDefinableSetOver (univ : Set M) (E i) ∧
      E i ⊆ Z ∧ (E i).Infinite) ∧ Pairwise fun i j => Disjoint (E i) (E j)) ∧
      ¬ ∃ E : Fin (r + 1 + 1) → Set T, (∀ i, L.IsDefinableSetOver (univ : Set M) (E i) ∧
        E i ⊆ Z ∧ (E i).Infinite) ∧ Pairwise fun i j => Disjoint (E i) (E j) := by
  classical
  let Q : ℕ → Prop := fun n => ∃ E : Fin n → Set T,
    (∀ i, L.IsDefinableSetOver (univ : Set M) (E i) ∧ E i ⊆ Z ∧ (E i).Infinite) ∧
      Pairwise fun i j => Disjoint (E i) (E j)
  have hex : ∃ n, ¬ Q (n + 1) := ⟨l, h⟩
  have h₁ : Q 1 := ⟨fun _ => Z, fun _ => ⟨hZ, subset_rfl, hinf⟩,
    fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have h₂ := Nat.find_spec hex
  have h₃ := fun n => Nat.find_min hex (m := n)
  have h₄ := Nat.find_min' hex h
  cases hn : Nat.find hex with
  | zero => rw [hn] at h₂; exact (h₂ h₁).elim
  | succ r =>
    rw [hn] at h₂ h₃ h₄
    exact ⟨r, h₄, not_not.1 (h₃ r (Nat.lt_succ_self r)), h₂⟩

/-- An infinite definable set `Z` that does not contain `l + 1` pairwise disjoint infinite definable
subsets is a disjoint union of at most `l` infinite definable sets `E i` such that every definable
subset of `E i` is finite or has a finite complement in `E i`. The set `Z` may be a subset of a
power of `M`, of a sort, or of any other space with plots. -/
theorem exists_minimal_partition [PlotSpace L M T] {Z : Set T}
    (hZ : L.IsDefinableSetOver (univ : Set M) Z) (hinf : Z.Infinite) {l : ℕ}
    (h : ¬ ∃ E : Fin (l + 1) → Set T, (∀ i, L.IsDefinableSetOver (univ : Set M) (E i) ∧
      E i ⊆ Z ∧ (E i).Infinite) ∧ Pairwise fun i j => Disjoint (E i) (E j)) :
    ∃ (r : ℕ) (E : Fin r → Set T), r ≤ l ∧ (⋃ i, E i) = Z ∧
      (Pairwise fun i j => Disjoint (E i) (E j)) ∧
      ∀ i, L.IsDefinableSetOver (univ : Set M) (E i) ∧ (E i).Infinite ∧
        ∀ S ⊆ E i, L.IsDefinableSetOver (univ : Set M) S → S.Finite ∨ (E i \ S).Finite := by
  obtain ⟨r, hrl, ⟨E, hE, hd⟩, hr⟩ := exists_max_disjoint hZ hinf h
  obtain ⟨E', h₁, h₂, h₃⟩ := exists_minimal_partition_of_max hZ hE hd hr
  exact ⟨r + 1, E', hrl, h₁, h₂, h₃⟩

end FirstOrder.Language
