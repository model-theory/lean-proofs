module

public import Formalized.Common.MorleySequence
public import Formalized.Common.NSOP1.Coheir
import Formalized.Common.InvariantTypes
import Formalized.Common.Supersimple
import Mathlib.Data.Finset.Max
import Mathlib.ModelTheory.Skolem

/-!
# Forking in a monster model

The definitions of dividing and forking in `Formalized.Common.Forking` use an elementary extension
of the given structure. In a monster model this is not necessary. Here we prove the basic properties
of nonforking in a monster model `𝕄` of an arbitrary theory.

* `FirstOrder.Language.ForkIndep C A B`: the type of `A` over `C ∪ B` does not fork over `C`. This
  is one of the independence relations of `Formalized.Common.NSOP1.Independence`; for tuples it is
  the usual notion (`FirstOrder.Language.forkIndep_range_iff`).
* `FirstOrder.Language.divides_iff_exists_isIndiscernibleSeq`: dividing by indiscernible sequences.
* `FirstOrder.Language.forks_iff_exists_divides`: forking by formulas with parameters in `𝕄`.
* `FirstOrder.Language.forkSmall_isIdealAt`: the formulas that fork over a small set form an ideal.
  This gives the extension property.
* `FirstOrder.Language.ForkIndep.mono_base`, `FirstOrder.Language.ForkIndep.trans_left`: base
  monotonicity and left transitivity.
* `FirstOrder.Language.ForkIndep.exists_fixes_isIndiscernibleSeq`: if the type of `A` over `C` and
  `b₀` does not fork over `C`, and if `b₀, b₁, …` is indiscernible over `C`, then the sequence can
  be moved over `C` and `b₀` so that it becomes indiscernible over `C ∪ A`.
* `FirstOrder.Language.CoheirIndep.forkIndep`: finitely satisfiable types do not fork.
* `FirstOrder.Language.forkIndep_entries_of_forall_lt`: if the type of each member of a family over
  `C` and the earlier members does not fork over `C`, then the same is true for the type of a later
  part over `C` and an earlier part.
* `FirstOrder.Language.HasExistenceIn L 𝕄`: the existence axiom in `𝕄`: no type over a set forks
  over this set. It holds if the theory of `𝕄` satisfies the existence axiom
  (`FirstOrder.Language.Theory.HasExistence.hasExistenceIn`).
* `FirstOrder.Language.Formula.Divides.of_sameType` and
  `FirstOrder.Language.Formula.Forks.of_sameType`: whether a formula `φ(x; b)` divides or forks over
  a small set does not depend on the monster model that contains the parameters.
* `FirstOrder.Language.HasExistenceIn.of_elementaryEmbedding`: the existence axiom remains true in a
  larger monster model.
-/

@[expose] public section

universe u v w w' u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {A A' B B' C C' E : Set 𝕄}
  {γ : Type u₁}

variable (L 𝕄) in
/-- A formula with parameters is small in this sense over `C` if it forks over `C`. -/
def forkSmall : SmallnessNotion L 𝕄 := fun C _ _ φ b => φ.Forks b C

variable (L) in
/-- `A` and `B` are **independent over `C` in the sense of nonforking**: the type of `A` over
`C ∪ B` does not fork over `C`. -/
abbrev ForkIndep (C A B : Set 𝕄) : Prop := IndepOf (forkSmall L 𝕄) C A B

/-! ### Auxiliary lemmas on dividing and forking in an arbitrary structure -/

section Auxiliary

variable {α : Type u₁} {α' : Type u₃} {β : Type u₂} {M : Type w} [L.Structure M] {C : Set M}
  {φ : L.Formula (α ⊕ β)} {b : β → M}

/-- Each structure is isomorphic to a structure in the universe that also contains the language. -/
theorem exists_equiv_of_universe (M : Type w) [L.Structure M] :
    ∃ (N : Type (max u v w)) (_ : L.Structure N), Nonempty (M ≃[L] N) :=
  ⟨ULift.{max u v} M, Equiv.ulift.symm.inducedStructure,
    ⟨Equiv.ulift.symm.inducedStructureEquiv⟩⟩

/-- A formula divides if the sequence that shows this can be found in the structure itself. -/
theorem Formula.divides_of_forall_sameTypeOver (k : ℕ) (c : ℕ → β → M)
    (hc : ∀ i, L.SameTypeOver C (c i) b)
    (hk : ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → M, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))) :
    φ.Divides b C := by
  obtain ⟨N, _, ⟨g⟩⟩ := exists_equiv_of_universe (L := L) M
  refine ⟨N, inferInstance, g.toElementaryEmbedding, k, fun i => g ∘ c i,
    fun i => (sameTypeOver_comp_iff g.toElementaryEmbedding).2 (hc i), ?_⟩
  rintro s hs ⟨a, ha⟩
  exact hk s hs ⟨g.symm ∘ a, fun i hi => (g.realize_sumElim_symm a (c i)).2 (ha i hi)⟩

/-- A formula forks if the finitely many formulas that show this have their parameters in the
structure itself. -/
theorem Formula.forks_of_forall_exists {r : ℕ} {K : Fin r → ℕ}
    (ψ : ∀ l, L.Formula (α ⊕ Fin (K l))) (d : ∀ l, Fin (K l) → M)
    (hd : ∀ l, (ψ l).Divides (d l) C)
    (h : ∀ a : α → M, φ.Realize (Sum.elim a b) → ∃ l, (ψ l).Realize (Sum.elim a (d l))) :
    φ.Forks b C := by
  obtain ⟨N, _, ⟨g⟩⟩ := exists_equiv_of_universe (L := L) M
  refine ⟨N, inferInstance, g.toElementaryEmbedding, r, K, ψ, fun l => g ∘ d l, fun l => ?_,
    fun a ha => ?_⟩
  · obtain ⟨N₁, _, e, k, c, hc, hk⟩ := hd l
    refine ⟨N₁, inferInstance, e.comp g.symm.toElementaryEmbedding, k, c, ?_, hk⟩
    simpa [Function.comp_def, Set.image_image] using hc
  · obtain ⟨l, hl⟩ := h _ ((g.realize_sumElim_symm a b).2 ha)
    exact ⟨l, (g.realize_sumElim_symm a (d l)).1 hl⟩

/-- If the parameters `d` of a formula that divides over `C` lie in an elementary extension of `M`,
then the formula also divides for each tuple in `M` that has the same type over `C`. -/
theorem Formula.Divides.of_sameTypeOver_comp {N : Type (max u v w)} [L.Structure N]
    {e : M ↪ₑ[L] N} {d : β → N} (h : φ.Divides d (e '' C))
    (hd : L.SameTypeOver (e '' C) d (e ∘ b)) : φ.Divides b C := by
  obtain ⟨N₁, _, e₁, k, c, hc, hk⟩ := h
  refine ⟨N₁, inferInstance, e₁.comp e, k, c, fun i => ?_, hk⟩
  have := (hc i).trans ((sameTypeOver_comp_iff e₁).2 hd)
  rwa [← Set.image_comp] at this

/-- If the formula `φ(x; b)` divides over `C`, then each formula that we get from it by a
substitution of the variables `x` divides over `C`. -/
theorem Formula.Divides.relabel_left (h : φ.Divides b C) (f : α → α') :
    (φ.relabel (Sum.map f id)).Divides b C := by
  obtain ⟨N, _, e, k, c, hc, hk⟩ := h
  refine ⟨N, inferInstance, e, k, c, hc, fun s hs ⟨a, ha⟩ => hk s hs ⟨a ∘ f, fun i hi => ?_⟩⟩
  have := ha i hi
  rwa [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] at this

/-- If the formula `φ(x; b)` forks over `C`, then each formula that we get from it by a
substitution of the variables `x` forks over `C`. -/
theorem Formula.Forks.relabel_left (h : φ.Forks b C) (f : α → α') :
    (φ.relabel (Sum.map f id)).Forks b C := by
  obtain ⟨N, _, e, r, n, ψ, d, hd, hφ⟩ := h
  refine ⟨N, inferInstance, e, r, n, fun l => (ψ l).relabel (Sum.map f id), d,
    fun l => (hd l).relabel_left f, fun a ha => ?_⟩
  rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] at ha
  obtain ⟨l, hl⟩ := hφ _ ha
  exact ⟨l, by rwa [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]⟩

/-- The formula `φ(x; yᵢ)`, where `yᵢ` is one member of a family of tuples of variables. -/
theorem Formula.realize_relabel_index {I : Type*} (φ : L.Formula (α ⊕ β)) (i : I) (d : I → β → M)
    (a : α → M) : (φ.relabel (Sum.elim Sum.inr fun j => Sum.inl (i, j)) :
      L.Formula ((I × β) ⊕ α)).Realize (Sum.elim (fun p => d p.1 p.2) a) ↔
        φ.Realize (Sum.elim a (d i)) := by
  rw [Formula.realize_relabel, Sum.comp_elim]
  rfl

/-- Let the families `c` and `c'` of tuples have the same type. If finitely many of the formulas
`φ(x; cᵢ)` have a common solution, then so have the corresponding formulas `φ(x; c'ᵢ)`. -/
theorem SameType.exists_forall_mem_realize [Finite α] {N I : Type*} [L.Structure N] {c : I → β → M}
    {c' : I → β → N} (h : L.SameType (fun p : I × β => c p.1 p.2) fun p => c' p.1 p.2)
    {s : Finset I} (ha : ∃ a : α → M, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))) :
    ∃ a : α → N, ∀ i ∈ s, φ.Realize (Sum.elim a (c' i)) := by
  classical
  obtain ⟨a, ha⟩ := ha
  obtain ⟨a', ha'⟩ := h.exists_forall_realize_sumElim (x := a)
    (s.image fun i => φ.relabel (Sum.elim Sum.inr fun j => Sum.inl (i, j))) fun χ hχ => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hχ
      exact (φ.realize_relabel_index i c a).2 (ha i hi)
  exact ⟨a', fun i hi =>
    (φ.realize_relabel_index i c' a').1 (ha' _ (Finset.mem_image_of_mem _ hi))⟩

/-- The statement `Formula.exists_fin_left` for a formula `φ` and a finite family `ψ`. -/
theorem Formula.exists_fin_left' {n r : ℕ} {K : Fin r → ℕ} (φ : L.Formula (α ⊕ Fin n))
    (ψ : ∀ l, L.Formula (α ⊕ Fin (K l))) :
    ∃ (k : ℕ) (f : Fin k → α) (φ' : L.Formula (Fin k ⊕ Fin n))
      (ψ' : ∀ l, L.Formula (Fin k ⊕ Fin (K l))), Function.Injective f ∧
      (∀ (M : Type w) [L.Structure M] (a : α → M) (b : Fin n → M),
        φ.Realize (Sum.elim a b) ↔ φ'.Realize (Sum.elim (a ∘ f) b)) ∧
      ∀ (l : Fin r) (M : Type w) [L.Structure M] (a : α → M) (b : Fin (K l) → M),
        (ψ l).Realize (Sum.elim a b) ↔ (ψ' l).Realize (Sum.elim (a ∘ f) b) := by
  obtain ⟨k, f, χ', hf, hχ⟩ := exists_fin_left.{u, v, w} (I := Option (Fin r))
    (β := fun i => Fin (i.elim n K)) fun i => match i with
      | none => φ
      | some l => ψ l
  exact ⟨k, f, χ' none, fun l => χ' (some l), hf, hχ none, fun l => hχ (some l)⟩

/-- A formula that divides still divides if we consider only the variables that occur in it. -/
theorem Formula.Divides.of_forall_iff (h : φ.Divides b C) {α' : Type u₃} (f : α' → α)
    (hf : Function.Injective f) {φ' : L.Formula (α' ⊕ β)}
    (hφ : ∀ (N : Type (max u v w)) [L.Structure N] (x : α → N) (y : β → N),
      φ.Realize (Sum.elim x y) ↔ φ'.Realize (Sum.elim (x ∘ f) y)) (a : α → M) :
    φ'.Divides b C := by
  obtain ⟨N, _, e, k, c, hc, hk⟩ := h
  refine ⟨N, inferInstance, e, k, c, hc, fun s hs ⟨x, hx⟩ => hk s hs
    ⟨Function.extend f x (e ∘ a), fun i hi => ?_⟩⟩
  rw [hφ, show Function.extend f x (e ∘ a) ∘ f = x from funext (hf.extend_apply x _)]
  exact hx i hi

/-- Whether the formula `φ(x; b)` implies a disjunction of finitely many formulas `ψₗ(x; dₗ)` only
depends on the type of the parameters. -/
theorem SameType.exists_realize_of_realize [Finite α] {N : Type*} [L.Structure N] {r : ℕ}
    {K : Fin r → ℕ} {ψ : ∀ l, L.Formula (α ⊕ Fin (K l))} {d : ∀ l, Fin (K l) → M} {b' : β → N}
    {d' : ∀ l, Fin (K l) → N}
    (h : L.SameType (Sum.elim b fun p : Σ l, Fin (K l) => d p.1 p.2)
      (Sum.elim b' fun p : Σ l, Fin (K l) => d' p.1 p.2))
    (hφ : ∀ a : α → M, φ.Realize (Sum.elim a b) → ∃ l, (ψ l).Realize (Sum.elim a (d l)))
    (a : α → N) (ha : φ.Realize (Sum.elim a b')) : ∃ l, (ψ l).Realize (Sum.elim a (d' l)) := by
  -- the formula that says that the formulas `ψₗ` do not cover the formula `φ`
  let χ : L.Formula ((β ⊕ Σ l, Fin (K l)) ⊕ α) :=
    φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inl)) ⊓ Formula.iInf fun l =>
      ((ψ l).relabel (Sum.elim Sum.inr fun j => Sum.inl (Sum.inr ⟨l, j⟩))).not
  by_contra! hne
  obtain ⟨y, hy⟩ := h.symm.exists_forall_realize_sumElim {χ} (x := a) (by
    simp only [Finset.mem_singleton, forall_eq, χ, Formula.realize_inf, Formula.realize_iInf,
      Formula.realize_not, Formula.realize_relabel, Sum.comp_elim]
    exact ⟨ha, hne⟩)
  simp only [Finset.mem_singleton, forall_eq, χ, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_not, Formula.realize_relabel, Sum.comp_elim] at hy
  obtain ⟨l, hl⟩ := hφ y hy.1
  exact hy.2 l hl

/-- In a saturated structure, dividing over a small set is shown by a sequence in the structure
itself. -/
theorem IsSaturated.exists_sameTypeOver_of_divides {κ : Cardinal.{w}} (hM : L.IsSaturated κ M)
    (hκ : ℵ₀ < κ) (hC : #C < κ) [Finite α] [Countable β] (h : φ.Divides b C) :
    ∃ (k : ℕ) (c : ℕ → β → M), (∀ i, L.SameTypeOver C (c i) b) ∧
      ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → M, ∀ i ∈ s, φ.Realize (Sum.elim a (c i)) := by
  obtain ⟨N, _, e, k, c, hc, hk⟩ := h
  obtain ⟨d, hd⟩ := hM.exists_sameTypeOver_image hκ.le hC e (J := ℕ × β)
    (lift_mk_lt_of_countable hκ) fun p => c p.1 p.2
  refine ⟨k, fun i j => d (i, j), fun i => (sameTypeOver_comp_iff e).1
    ((hd.comp fun j => (i, j)).symm.trans (hc i)), fun s hs ⟨a, ha⟩ => hk s hs ?_⟩
  have h : L.SameType (fun p : ℕ × β => e (d (p.1, p.2))) fun p => c p.1 p.2 :=
    SameType.symm fun ψ => hd.realize_formula_iff ψ
  refine h.exists_forall_mem_realize (c := fun i j => e (d (i, j))) ⟨e ∘ a, fun i hi => ?_⟩
  have := (e.map_formula φ _).2 (ha i hi)
  rwa [Sum.comp_elim] at this

/-- **Downward Löwenheim–Skolem.** Each countable set of elements of a structure is contained in the
image of an elementary embedding of a structure that lies in the least universe that contains the
language. -/
theorem exists_elementaryEmbedding_of_countable (M : Type w) [L.Structure M] [Nonempty M]
    {s : Set M} (hs : s.Countable) :
    ∃ (N : Type (max u v)) (_ : L.Structure N) (f : N ↪ₑ[L] M), s ⊆ range f := by
  let S₁ : (L.sum L.skolem₁).Substructure M := Substructure.closure _ s
  let S : L.ElementarySubstructure M := S₁.elementarySkolem₁Reduct
  have : Small.{max u v} S := by
    have := hs.to_subtype
    have : Small.{max u v} s := Countable.toSmall s
    exact Substructure.small_closure
  let e : S ≃ Shrink.{max u v} S := equivShrink S
  let _ : L.Structure (Shrink.{max u v} S) := e.inducedStructure
  exact ⟨Shrink.{max u v} S, inferInstance,
    S.subtype.comp e.inducedStructureEquiv.symm.toElementaryEmbedding, fun x hx =>
      ⟨e ⟨x, Substructure.subset_closure hx⟩, congrArg Subtype.val (e.symm_apply_apply _)⟩⟩

/-- Let the formula `φ(x; b)` be true for the tuple `a`, and let it fork over a set that contains
the members of `b`. Then in the least universe that contains the language there is an elementarily
equivalent structure with tuples `a'` and `b'` such that `φ(x; b')` is true for `a'` and forks over
the set of the members of `b'`. -/
theorem Formula.Forks.exists_small [Nonempty M] {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)}
    {a : Fin n → M} {b : Fin m → M} (hb : ∀ i, b i ∈ C) (ha : φ.Realize (Sum.elim a b))
    (h : φ.Forks b C) :
    ∃ (N : Type (max u v)) (_ : L.Structure N) (_ : N ≅[L] M) (a' : Fin n → N) (b' : Fin m → N),
      φ.Realize (Sum.elim a' b') ∧ φ.Forks b' (range b') := by
  obtain ⟨N₁, _, e, r, K, ψ, d, hd, hφ⟩ := h.mono (range_subset_iff.2 hb)
  have : Nonempty N₁ := Nonempty.map e inferInstance
  -- in a saturated extension `N₂` the formulas `ψₗ` divide by sequences `cₗ` in `N₂` itself
  obtain ⟨N₂, _, ⟨f⟩, hN₂⟩ := exists_isMonster (L := L) N₁ (Order.succ ℵ₀)
  have : Nonempty N₂ := Nonempty.map f inferInstance
  have hfin : #(f '' (e '' range b)) < Order.succ ℵ₀ :=
    ((((finite_range b).image e).image f).mk_lt_aleph0).trans (Order.lt_succ _)
  choose k c hc hk using fun l => hN₂.isSaturated.exists_sameTypeOver_of_divides (Order.lt_succ _)
    hfin ((Formula.divides_comp_iff f).2 (hd l))
  -- all tuples that occur lie in a small elementary substructure `N`
  obtain ⟨N, _, g, hg⟩ := exists_elementaryEmbedding_of_countable (L := L) N₂
    (s := (range (f ∘ e ∘ a) ∪ range (f ∘ e ∘ b)) ∪
      ((range fun p : Σ l, Fin (K l) => f (d p.1 p.2)) ∪
        range fun p : Σ l, ℕ × Fin (K l) => c p.1 p.2.1 p.2.2))
    (((countable_range _).union (countable_range _)).union
      ((countable_range _).union (countable_range _)))
  choose a' ha' using fun i => hg (.inl (.inl ⟨i, rfl⟩))
  choose b' hb' using fun i => hg (.inl (.inr ⟨i, rfl⟩))
  choose d' hd' using fun l j => hg (.inr (.inl ⟨⟨l, j⟩, rfl⟩))
  choose c' hc' using fun l i j => hg (.inr (.inr ⟨⟨l, i, j⟩, rfl⟩))
  replace ha' : g ∘ a' = f ∘ e ∘ a := funext ha'
  replace hb' : g ∘ b' = f ∘ e ∘ b := funext hb'
  replace hd' (l : Fin r) : g ∘ d' l = f ∘ d l := funext (hd' l)
  replace hc' (l : Fin r) (i : ℕ) : g ∘ c' l i = c l i := funext (hc' l i)
  have hrange : g '' range b' = f '' (e '' range b) := by
    rw [← range_comp, hb', range_comp, range_comp]
  refine ⟨N, inferInstance, (g.elementarilyEquivalent.trans f.elementarilyEquivalent.symm).trans
    e.elementarilyEquivalent.symm, a', b', ?_, Formula.forks_of_forall_exists ψ d' (fun l => ?_) ?_⟩
  · rw [← g.map_formula, Sum.comp_elim, ha', hb', ← Sum.comp_elim, ← Sum.comp_elim, f.map_formula,
      e.map_formula]
    exact ha
  · refine Formula.divides_of_forall_sameTypeOver (k l) (c' l) (fun i => ?_) fun s hs ⟨x, hx⟩ => ?_
    · rw [← sameTypeOver_comp_iff g, hrange, hc', hd']
      exact hc l i
    · refine hk l s hs ⟨g ∘ x, fun i hi => ?_⟩
      rw [← hc', ← Sum.comp_elim, g.map_formula]
      exact hx i hi
  · -- the formulas `ψₗ` cover the formula `φ` in all these structures
    have h₁ : ∀ x : Fin n → N₂, φ.Realize (Sum.elim x (f ∘ e ∘ b)) →
        ∃ l, (ψ l).Realize (Sum.elim x (f ∘ d l)) := by
      refine SameType.exists_realize_of_realize ?_ hφ
      have := f.sameType (Sum.elim (e ∘ b) fun p : Σ l, Fin (K l) => d p.1 p.2)
      rwa [Sum.comp_elim] at this
    intro x hx
    obtain ⟨l, hl⟩ := h₁ (g ∘ x) (by rwa [← hb', ← Sum.comp_elim, g.map_formula])
    exact ⟨l, by rwa [← hd', ← Sum.comp_elim, g.map_formula] at hl⟩

end Auxiliary

/-! ### Basic properties -/

/-- For tuples this is the usual notion. -/
theorem forkIndep_range_iff {a : γ → 𝕄} :
    L.ForkIndep C (range a) B ↔ ¬ L.TypeForks a (C ∪ B) C := by
  constructor
  · rintro h ⟨n, φ, b, hb, ha, N, _, e, r, K, ψ, d, hd, hφ⟩
    -- all formulas that occur depend only on one finite subtuple of the variables
    obtain ⟨k, f, φ', ψ', hf, hφ', hψ'⟩ := Formula.exists_fin_left'.{u, v, max u v w} φ ψ
    refine h φ' (a ∘ f) b (fun i => ⟨f i, rfl⟩) hb ?_ ⟨N, inferInstance, e, r, K, ψ', d,
      fun l => (hd l).of_forall_iff f hf (hψ' l) (e ∘ a), fun x hx => ?_⟩
    · rw [← e.map_formula, Sum.comp_elim] at ha ⊢
      exact (hφ' N (e ∘ a) (e ∘ b)).1 ha
    · have hx' : Function.extend f x (e ∘ a) ∘ f = x := funext (hf.extend_apply x _)
      obtain ⟨l, hl⟩ := hφ (Function.extend f x (e ∘ a)) ((hφ' N _ _).2 (by rwa [hx']))
      exact ⟨l, by simpa only [hx'] using (hψ' l N _ _).1 hl⟩
  · intro h n m φ a' b ha' hb hφ hsmall
    choose f hf using ha'
    obtain rfl : a ∘ f = a' := funext hf
    refine h ⟨m, φ.relabel (Sum.map f id), b, hb, ?_, hsmall.relabel_left f⟩
    rwa [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]

/-- A Morley sequence over `C` is a sequence that is indiscernible over `C` such that each member is
independent over `C` from the members before it, in the sense of nonforking. -/
theorem isMorleySequenceOver_iff {c : ℕ → γ → 𝕄} : L.IsMorleySequenceOver C c ↔
    L.IsIndiscernibleSeq C c ∧ ∀ i, L.ForkIndep C (range (c i)) (entries c (Iio i)) := by
  have (i : ℕ) : {x | ∃ j < i, ∃ k, x = c j k} = entries c (Iio i) := by
    ext x
    simp [mem_entries, eq_comm]
  simp only [IsMorleySequenceOver, forkIndep_range_iff, this]

/-- Forking is invariant under automorphisms. -/
theorem forkSmall_isInvariant : (forkSmall L 𝕄).IsInvariant := fun σ _ _ _ _ _ h => h.equiv σ

/-- An automorphism maps Morley sequences to Morley sequences. -/
theorem IsMorleySequenceOver.image {c : ℕ → γ → 𝕄} (hc : L.IsMorleySequenceOver E c)
    (σ : 𝕄 ≃[L] 𝕄) : L.IsMorleySequenceOver (σ '' E) fun i => σ ∘ c i := by
  rw [isMorleySequenceOver_iff] at hc ⊢
  refine ⟨hc.1.image σ, fun i => ?_⟩
  have := (hc.2 i).image forkSmall_isInvariant σ
  rwa [← range_comp, image_entries] at this

/-- An automorphism over `E` maps Morley sequences over `E` to Morley sequences over `E`. -/
theorem IsMorleySequenceOver.image_of_fixes {c : ℕ → γ → 𝕄} (hc : L.IsMorleySequenceOver E c)
    {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes E) : L.IsMorleySequenceOver E fun i => σ ∘ c i := by
  simpa only [hσ.image_eq] using hc.image σ

/-- **Base monotonicity.** -/
theorem ForkIndep.mono_base (h : L.ForkIndep C A B) (hC : C ⊆ C') (hB : C' ⊆ C ∪ B) :
    L.ForkIndep C' A B := fun _ _ φ a b ha hb hφ hsmall =>
  h φ a b ha (fun i => (hb i).elim (fun hi => hB hi) .inr) hφ (hsmall.mono hC)

/-- Types that are finitely satisfiable in `M` do not fork over `M`. -/
theorem CoheirIndep.forkIndep {M : Set 𝕄} (h : L.CoheirIndep M A B) : L.ForkIndep M A B := by
  intro n m φ a b ha hb hφ hsmall
  refine not_typeForks_of_forall_exists (a := a) (B := M ∪ B) (C := M) (fun k ψ d hd hψ => ?_)
    ⟨m, φ, b, hb, hφ, hsmall⟩
  exact not_not.1 (h ψ a d ha hd hψ)

/-- The type of a subset of `C` over `C` and any other set does not fork over `C`. -/
theorem forkIndep_of_subset (hA : A ⊆ C) (B : Set 𝕄) : L.ForkIndep C A B :=
  CoheirIndep.forkIndep ((coheirIndep_base_left C B).mono_left hA)

/-! ### The existence axiom -/

variable (L 𝕄) in
/-- The **existence axiom** in `𝕄`: no type over a set `C` forks over `C`. -/
class HasExistenceIn : Prop where
  forkIndep_empty (C A : Set 𝕄) : L.ForkIndep C A ∅

/-- A model of a theory that satisfies the existence axiom satisfies the axiom in this form. -/
theorem Theory.HasExistence.hasExistenceIn {T : L.Theory} (hT : T.HasExistence) [Nonempty 𝕄]
    [𝕄 ⊨ T] : HasExistenceIn L 𝕄 := by
  refine ⟨fun C A n m φ a b _ hb hφ hf => ?_⟩
  obtain ⟨N, _, hN, a', b', hφ', hf'⟩ := Formula.Forks.exists_small (C := C)
    (fun i => by simpa using hb i) hφ hf
  have : Nonempty N := hN.nonempty_iff.2 inferInstance
  have : N ⊨ T := hN.theory_model_iff.2 inferInstance
  exact hT N (range b') n a' ⟨m, φ, b', fun i => ⟨i, rfl⟩, hφ', hf'⟩

section Monster

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-! ### Dividing and forking inside the monster model -/

/-- Dividing over a small set is shown by a sequence of conjugate tuples in the monster model. -/
theorem Formula.divides_iff_exists_conjOver [SmallerThan κ C] {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} :
    φ.Divides b C ↔ ∃ (k : ℕ) (c : ℕ → Fin m → 𝕄), (∀ i, L.ConjOver C b (c i)) ∧
      ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : Fin n → 𝕄, ∀ i ∈ s, φ.Realize (Sum.elim a (c i)) := by
  constructor
  · intro h
    obtain ⟨k, c, hc, hk⟩ := (BigMonster.isSaturated (L := L)).exists_sameTypeOver_of_divides
      RegularUncountable.aleph0_lt (SmallerThan.mk_lt κ C) h
    exact ⟨k, c, fun i => conjOver_iff_sameTypeOver.2 (hc i).symm, hk⟩
  · rintro ⟨k, c, hc, hk⟩
    exact Formula.divides_of_forall_sameTypeOver k c (fun i => (hc i).symm.sameTypeOver) hk

/-- The formula `φ(x; b)` divides over the small set `C` if and only if there is a sequence with
first member `b` that is indiscernible over `C` such that no tuple satisfies all formulas
`φ(x; bᵢ)`. -/
theorem divides_iff_exists_isIndiscernibleSeq [SmallerThan κ C] {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} : φ.Divides b C ↔
      ∃ c : ℕ → Fin m → 𝕄, L.IsIndiscernibleSeq C c ∧ c 0 = b ∧
        ¬ ∃ a, ∀ i, φ.Realize (Sum.elim a (c i)) := by
  constructor
  · intro h
    obtain ⟨k, c, hc, hk⟩ := Formula.divides_iff_exists_conjOver.1 h
    obtain ⟨c', hc'⟩ := exists_isExtraction L c C
    obtain ⟨σ, hσ, h₀⟩ := (hc'.conjOver hc Subset.rfl 0).symm
    refine ⟨fun i => σ ∘ c' i, ?_, h₀, ?_⟩
    · simpa only [hσ.image_eq] using hc'.isIndiscernibleSeq.image σ
    · rintro ⟨a, ha⟩
      -- the formula that says that the first `k` formulas have a common solution
      let χ : L.Formula (Fin 0 ⊕ (Fin k × Fin m)) := Formula.iExs (Fin n) (Formula.iInf fun i =>
        φ.relabel (Sum.elim Sum.inr fun j => Sum.inl (Sum.inr (i, j))))
      have hχ (d : Fin 0 → 𝕄) (e : Fin k → Fin m → 𝕄) :
          χ.Realize (Sum.elim d fun p => e p.1 p.2) ↔
            ∃ a, ∀ i, φ.Realize (Sum.elim a (e i)) := by
        simp only [χ, Formula.realize_iExs, Formula.realize_iInf, Formula.realize_relabel,
          Sum.comp_elim]
        rfl
      obtain ⟨g, hg, h₁⟩ := hc'.exists_realize χ (d := Fin.elim0) (fun i => i.elim0)
        (f := fun i => i) Fin.val_strictMono ((hχ _ fun i => c' i).2
          ⟨σ.symm ∘ a, fun i => (σ.realize_sumElim_symm a _).2 (ha i)⟩)
      obtain ⟨a', ha'⟩ := (hχ _ fun i => c (g i)).1 h₁
      refine hk (Finset.univ.map ⟨g, hg.injective⟩) (by simp) ⟨a', fun i hi => ?_⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact ha' j
  · rintro ⟨c, hc, rfl, hno⟩
    obtain ⟨k, hk⟩ := hc.exists_card hno
    exact Formula.divides_iff_exists_conjOver.2 ⟨k, c, hc.conjOver 0, hk⟩

/-- The formula `φ(x; b)` forks over the small set `C` if and only if in `𝕄` it implies a
disjunction of finitely many formulas each of which divides over `C`. -/
theorem forks_iff_exists_divides [SmallerThan κ C] {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)}
    {b : Fin m → 𝕄} : φ.Forks b C ↔
      ∃ (r : ℕ) (K : Fin r → ℕ) (ψ : ∀ l, L.Formula (Fin n ⊕ Fin (K l))) (d : ∀ l, Fin (K l) → 𝕄),
        (∀ l, (ψ l).Divides (d l) C) ∧
        ∀ a, φ.Realize (Sum.elim a b) → ∃ l, (ψ l).Realize (Sum.elim a (d l)) := by
  constructor
  · rintro ⟨N, _, e, r, K, ψ, d, hd, hφ⟩
    -- the parameters `d` have a copy in `𝕄` over `C` and `b`
    obtain ⟨d', hd'⟩ := (BigMonster.isSaturated (L := L)).exists_sameTypeOver_image
      RegularUncountable.aleph0_lt.le (SmallerThan.mk_lt κ ↥(C ∪ range b)) e
      (SmallerThan.lift_mk_lt κ (Σ l, Fin (K l))) fun p => d p.1 p.2
    refine ⟨r, K, ψ, fun l j => d' ⟨l, j⟩, fun l => (hd l).of_sameTypeOver_comp
      ((hd'.mono (image_mono subset_union_left)).comp fun j => ⟨l, j⟩), ?_⟩
    have h := sameTypeOver_range_iff.1
      (hd'.mono (range_comp e b ▸ image_mono subset_union_right : range (e ∘ b) ⊆ _))
    have h' : L.SameType (Sum.elim (e ∘ b) fun p : Σ l, Fin (K l) => d p.1 p.2)
        (Sum.elim b fun p : Σ l, Fin (K l) => d' ⟨p.1, p.2⟩) := by
      have h₁ := h.comp Sum.swap
      rw [Sum.elim_swap, Sum.elim_swap, ← Sum.comp_elim] at h₁
      exact h₁.trans (e.sameType (Sum.elim b d')).symm
    exact h'.exists_realize_of_realize hφ
  · rintro ⟨r, K, ψ, d, hd, h⟩
    exact Formula.forks_of_forall_exists ψ d hd h

/-- The formulas that fork over a small set `C` form an ideal: a formula that implies a disjunction
of finitely many formulas that fork over `C` forks over `C`. -/
theorem forkSmall_isIdealAt (C : Set 𝕄) [SmallerThan κ C] : (forkSmall L 𝕄).IsIdealAt C := by
  intro n m φ b r N K ψ f d hd h
  choose r' K' ψ' d' hd' h' using fun l => forks_iff_exists_divides.1 (hd l)
  let e := (Fintype.equivFin (Σ l, Fin (r' l))).symm
  refine forks_iff_exists_divides.2 ⟨_, fun i => K' (e i).1 (e i).2,
    fun i => (ψ' (e i).1 (e i).2).relabel (Sum.map (f (e i).1) id), fun i => d' (e i).1 (e i).2,
    fun i => (hd' _ _).relabel_left _, fun a ha => ?_⟩
  obtain ⟨l, hl⟩ := h a ha
  obtain ⟨j, hj⟩ := h' l _ hl
  have key (p : Σ l, Fin (r' l)) (hp : (ψ' p.1 p.2).Realize (Sum.elim (a ∘ f p.1) (d' p.1 p.2))) :
      ((ψ' p.1 p.2).relabel (Sum.map (f p.1) id)).Realize (Sum.elim a (d' p.1 p.2)) := by
    rwa [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  obtain ⟨i, hi⟩ := e.surjective ⟨l, j⟩
  exact ⟨i, key (e i) (hi ▸ hj)⟩

/-! ### Properties of nonforking -/

namespace ForkIndep

/-- Let `b₀, b₁, …` be a sequence of small tuples that is indiscernible over `C`. If the type of `A`
over `C` and `b₀` does not fork over `C`, then an automorphism over `C` and `b₀` maps the sequence
to one that is indiscernible over `C ∪ A`. -/
theorem exists_fixes_isIndiscernibleSeq [SmallerThan κ A] [SmallerThan κ C] [SmallerThan κ γ]
    {b : ℕ → γ → 𝕄} (h : L.ForkIndep C A (range (b 0))) (hb : L.IsIndiscernibleSeq C b) :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (C ∪ range (b 0)) ∧
      L.IsIndiscernibleSeq (C ∪ A) fun i => σ ∘ b i := by
  refine hb.exists_fixes_of_forall_exists fun n m φ a g ha hφ => ?_
  -- a formula with parameters from `C` and `b₀` that is true for a tuple from `A` does not divide
  have hc : L.IsIndiscernibleSeq C fun i => Sum.elim ((↑) : C → 𝕄) (b i) ∘ g := by
    refine IsIndiscernibleSeq.comp_right (IsIndiscernibleSeq.sumElim_const ?_) g
    rwa [Subtype.range_coe, union_self]
  by_contra hno
  exact h φ a _ ha (sumElim_comp_mem g) hφ
    (divides_iff_exists_isIndiscernibleSeq.2 ⟨_, hc, rfl, hno⟩).forks

/-- Let `A` be independent from `B` over `C`, and let `A'` be independent from `B` over `C ∪ A`.
Then no formula `φ(x; b)` with parameters from `C ∪ B` that is true for a tuple from `A ∪ A'`
divides over `C`. -/
theorem not_divides_of_trans [SmallerThan κ A] [SmallerThan κ A'] [SmallerThan κ C]
    (h : L.ForkIndep C A B) (h' : L.ForkIndep (C ∪ A) A' B) {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {a : Fin n → 𝕄} {b : Fin m → 𝕄} (ha : ∀ i, a i ∈ A ∪ A')
    (hb : ∀ i, b i ∈ C ∪ B) (hφ : φ.Realize (Sum.elim a b)) : ¬ φ.Divides b C := by
  rw [divides_iff_exists_isIndiscernibleSeq]
  rintro ⟨c, hc, rfl, hno⟩
  have hsub : range (c 0) ⊆ C ∪ B := range_subset_iff.2 hb
  -- we make the sequence indiscernible first over `C ∪ A` and then over `C ∪ A ∪ A'`
  obtain ⟨σ, hσ, h₁⟩ := exists_fixes_isIndiscernibleSeq (h.mono Subset.rfl hsub) hc
  have h₀ : σ ∘ c 0 = c 0 := Equiv.fixes_range_iff.1 (hσ.mono subset_union_right)
  have h₂ : L.ForkIndep (C ∪ A) A' (range (σ ∘ c 0)) := h'.mono Subset.rfl (by
    rw [h₀]
    exact hsub.trans (union_subset_union_left B subset_union_left))
  obtain ⟨τ, hτ, h₃⟩ := h₂.exists_fixes_isIndiscernibleSeq h₁
  have h₀' : τ ∘ σ ∘ c 0 = c 0 :=
    (Equiv.fixes_range_iff.1 (hτ.mono subset_union_right)).trans h₀
  refine hno ⟨(τ.comp σ).symm ∘ a, fun i => ((τ.comp σ).realize_sumElim_symm a (c i)).2 ?_⟩
  have := ((h₃.conjOver 0 i).realize_iff (φ.relabel Sum.swap) (d := a) fun j => by
    rw [union_assoc]
    exact .inr (ha j)).1 (by rwa [Formula.realize_relabel, Sum.elim_swap, h₀'])
  rwa [Formula.realize_relabel, Sum.elim_swap] at this

/-- **Left transitivity.** -/
theorem trans_left [SmallerThan κ A] [SmallerThan κ A'] [SmallerThan κ B] [SmallerThan κ C]
    (h : L.ForkIndep C A B) (h' : L.ForkIndep (C ∪ A) A' B) : L.ForkIndep C (A ∪ A') B := by
  intro n m φ a b ha hb hφ hf
  obtain ⟨r, K, ψ, d, hd, hψ⟩ := forks_iff_exists_divides.1 hf
  -- by extension we may assume that `A` and `A'` are independent from the parameters `d` as well
  let D : Set 𝕄 := range fun p : Σ l, Fin (K l) => d p.1 p.2
  have : SmallerThan κ D := .range _
  obtain ⟨σ, hσ, h₁⟩ := h.exists_fixes (forkSmall_isIdealAt C) D
  have h₂ : L.ForkIndep (C ∪ σ '' A) (σ '' A') B := by
    have := h'.image forkSmall_isInvariant σ
    rwa [image_union, hσ.image_eq_of_subset subset_union_left,
      hσ.image_eq_of_subset subset_union_right] at this
  obtain ⟨τ, hτ, h₃⟩ := h₂.exists_fixes (forkSmall_isIdealAt _) D
  have hfix : (τ.comp σ).Fixes (C ∪ B) :=
    (hτ.mono (union_subset_union_left B subset_union_left)).comp hσ
  obtain ⟨l, hl⟩ := hψ (τ.comp σ ∘ a) (by
    have := ((τ.comp σ).sameType _ φ).1 hφ
    rwa [Sum.comp_elim, hfix.comp_eq hb] at this)
  refine not_divides_of_trans h₁ h₃ (fun i => ?_) (fun i => .inr (.inr ⟨⟨l, i⟩, rfl⟩)) hl (hd l)
  rcases ha i with hi | hi
  · left
    have : σ (a i) ∈ σ '' A := mem_image_of_mem σ hi
    rwa [Function.comp_apply, Equiv.comp_apply, hτ _ (.inl (.inr this))]
  · exact .inr (mem_image_of_mem τ (mem_image_of_mem σ hi))

/-- Let `C' ⊇ C` be independent from `B ∪ B'` over `C`, and let `A` be independent from `B'` over
`C' ∪ B`. Then `A` is independent from `B'` over `C ∪ B`. -/
theorem of_union_base [SmallerThan κ A] [SmallerThan κ B] [SmallerThan κ B'] [SmallerThan κ C]
    [SmallerThan κ C'] (h : L.ForkIndep C C' (B ∪ B')) (hC : C ⊆ C')
    (h' : L.ForkIndep (C' ∪ B) A B') : L.ForkIndep (C ∪ B) A B' := by
  have h₁ : L.ForkIndep (C ∪ B) C' B' := (h.mono_base subset_union_left
    (union_subset_union_right C subset_union_left)).mono_right subset_union_right
  have h₂ : C ∪ B ∪ C' = C' ∪ B := by rw [union_right_comm, union_eq_right.2 hC]
  exact (trans_left h₁ (h₂ ▸ h')).mono_left subset_union_right

/-- Let `A` and `A'` be independent from `B` over `C`. Then `A` has a copy over `C ∪ B` such that
`A'` is independent from `B` and this copy, and such that `A'` and this copy together are
independent from `B`. -/
theorem exists_fixes_union [SmallerThan κ A] [SmallerThan κ A'] [SmallerThan κ B] [SmallerThan κ C]
    (h : L.ForkIndep C A B) (h' : L.ForkIndep C A' B) :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (C ∪ B) ∧ L.ForkIndep C A' (B ∪ σ '' A) ∧
      L.ForkIndep C (A' ∪ σ '' A) B := by
  obtain ⟨ρ, hρ, h₁⟩ := h'.exists_fixes (forkSmall_isIdealAt C) A
  have h₂ : L.ForkIndep C A' (B ∪ ρ.symm '' A) := by
    have := h₁.image_of_fixes forkSmall_isInvariant (hρ.symm.mono subset_union_left)
    rwa [Equiv.symm_image_image, image_union,
      hρ.symm.image_eq_of_subset subset_union_right] at this
  refine ⟨ρ.symm, hρ.symm, h₂, ?_⟩
  rw [union_comm A']
  exact trans_left (h.image_left forkSmall_isInvariant hρ.symm)
    ((h₂.mono_base subset_union_left
      (union_subset_union_right _ subset_union_right)).mono_right subset_union_left)

end ForkIndep

/-- Let `aᵢ` be a family of tuples, indexed by a linear order, such that the type of `aᵢ` over `C`
and all earlier members does not fork over `C` for each `i ∈ s`. If all elements of `t` are smaller
than all elements of `s`, then the type of the members with indices in `s` over `C` and the members
with indices in `t` does not fork over `C`. -/
theorem forkIndep_entries_of_forall_lt {I : Type u₃} [LinearOrder I] [SmallerThan κ I]
    [SmallerThan κ γ] [SmallerThan κ C] {a : I → γ → 𝕄} {s t : Set I}
    (h : ∀ i ∈ s, L.ForkIndep C (range (a i)) (entries a (Iio i)))
    (hst : ∀ i ∈ s, ∀ j ∈ t, j < i) : L.ForkIndep C (entries a s) (entries a t) := by
  classical
  refine IndepOf.entries_left fun F hF hfin => ?_
  obtain ⟨F, rfl⟩ := hfin.exists_finset_coe
  induction F using Finset.induction_on_max with
  | empty => exact forkIndep_of_subset (by simp) _
  | insert m F hm ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hF
    rw [Finset.coe_insert, entries_insert, union_comm]
    refine ForkIndep.trans_left (ih hF.2 F.finite_toSet) ?_
    exact ((h m hF.1).mono_base subset_union_left
      (union_subset_union_right _ (entries_mono hm))).mono_right (entries_mono (hst m hF.1))

/-- In a Morley sequence over `C` the type of a later part over `C` and an earlier part does not
fork over `C`. -/
theorem IsMorleySequenceOver.forkIndep_entries [SmallerThan κ γ] [SmallerThan κ C]
    {c : ℕ → γ → 𝕄} (hc : L.IsMorleySequenceOver C c) {s t : Set ℕ}
    (hst : ∀ i ∈ s, ∀ j ∈ t, j < i) : L.ForkIndep C (entries c s) (entries c t) :=
  forkIndep_entries_of_forall_lt (fun i _ => (isMorleySequenceOver_iff.1 hc).2 i) hst

variable (L) in
/-- Under the existence axiom each small set `A` has a copy over `C` that is independent from `B`
over `C` in the sense of nonforking. -/
theorem exists_fixes_forkIndep [HasExistenceIn L 𝕄] (C A B : Set 𝕄) [SmallerThan κ A]
    [SmallerThan κ B] [SmallerThan κ C] :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes C ∧ L.ForkIndep C (σ '' A) B := by
  obtain ⟨σ, hσ, h⟩ := (HasExistenceIn.forkIndep_empty (L := L) C A).exists_fixes
    (forkSmall_isIdealAt C) B
  exact ⟨σ, hσ.mono subset_union_left, h.mono_right subset_union_right⟩

variable (L) in
/-- Under the existence axiom each small set `C` is contained in a small model that is independent
from a given small set `B` over `C` in the sense of nonforking. -/
theorem exists_isModelSet_forkIndep [HasExistenceIn L 𝕄] (C B : Set 𝕄) [SmallerThan κ B]
    [SmallerThan κ C] :
    ∃ P : Set 𝕄, IsModelSet L P ∧ SmallerThan κ P ∧ C ⊆ P ∧ L.ForkIndep C P B := by
  obtain ⟨M, hM, hMκ, hCM⟩ := exists_isModelSet_superset (L := L) (κ := κ) C
  obtain ⟨σ, hσ, h⟩ := exists_fixes_forkIndep L C M B
  exact ⟨σ '' M, .image σ, .image σ M, hσ.image_eq ▸ image_mono hCM, h⟩

end Monster

/-! ### Forking in two monster models -/

section Transfer

variable {𝕄' : Type w'} [L.Structure 𝕄'] {ι : Type u₁} {κ : Cardinal.{w}} [BigMonster L κ 𝕄]
  [RegularUncountable κ] {κ' : Cardinal.{w'}} [BigMonster L κ' 𝕄'] [RegularUncountable κ']
  {c : ι → 𝕄} {c' : ι → 𝕄'}

include κ κ'

/-- Let `𝕄` and `𝕄'` be monster models, possibly in different universes, such that `b, c` in `𝕄` and
`b', c'` in `𝕄'` have the same type, where `c` and `c'` are small tuples. If `φ(x; b)` divides over
`c`, then `φ(x; b')` divides over `c'`. -/
theorem Formula.Divides.of_sameType [SmallerThan κ ι] [SmallerThan κ' ι] {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} {b' : Fin m → 𝕄'}
    (h : L.SameType (Sum.elim b c) (Sum.elim b' c')) (hφ : φ.Divides b (range c)) :
    φ.Divides b' (range c') := by
  rw [divides_iff_exists_isIndiscernibleSeq] at hφ ⊢
  obtain ⟨s, hs, rfl, hno⟩ := hφ
  -- we copy the indiscernible sequence into `𝕄'`
  obtain ⟨t, ht⟩ := h.exists_sumElim_of_bigMonster fun p : ℕ × Fin m => s p.1 p.2
  refine ⟨fun i k => t (i, k), ?_, ?_, ?_⟩
  · refine isIndiscernibleSeq_iff_sameTypeOver.2 fun r f f' hf hf' => ?_
    have key (f : Fin r → ℕ) : L.SameType
        (Sum.elim (fun x : Fin r × Fin m => s (f x.1) x.2) c)
        (Sum.elim (fun x : Fin r × Fin m => t (f x.1, x.2)) c') :=
      ht.sumElim_comp (fun x : Fin r × Fin m => .inr (f x.1, x.2)) fun i => .inl (.inr i)
    exact sameTypeOver_range_iff.2 ((key f).symm.trans
      ((sameTypeOver_range_iff.1 (isIndiscernibleSeq_iff_sameTypeOver.1 hs r f f' hf hf')).trans
        (key f')))
  · exact funext fun k => (ht.eq_iff (i := .inr (0, k)) (j := .inl (.inl k))).1 rfl
  · -- a common solution in `𝕄'` gives one in `𝕄`
    rintro ⟨a, ha⟩
    obtain ⟨x, hx⟩ :=
      (ht.comp (Sum.inr : ℕ × Fin m → _)).symm.exists_sumElim_of_bigMonster a
    exact hno ⟨x, fun i => (hx.sumElim_comp Sum.inr (fun k => Sum.inl (i, k)) φ).1 (ha i)⟩

/-- Let `𝕄` and `𝕄'` be monster models, possibly in different universes, such that `b, c` in `𝕄` and
`b', c'` in `𝕄'` have the same type, where `c` and `c'` are small tuples. If `φ(x; b)` forks over
`c`, then `φ(x; b')` forks over `c'`. -/
theorem Formula.Forks.of_sameType [SmallerThan κ ι] [SmallerThan κ' ι] {n m : ℕ}
    {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} {b' : Fin m → 𝕄'}
    (h : L.SameType (Sum.elim b c) (Sum.elim b' c')) (hφ : φ.Forks b (range c)) :
    φ.Forks b' (range c') := by
  rw [forks_iff_exists_divides] at hφ ⊢
  obtain ⟨r, K, ψ, d, hd, himp⟩ := hφ
  obtain ⟨t, ht⟩ := h.exists_sumElim_of_bigMonster fun p : Σ l, Fin (K l) => d p.1 p.2
  refine ⟨r, K, ψ, fun l k => t ⟨l, k⟩, fun l => (hd l).of_sameType
    (ht.sumElim_comp (fun k => .inr ⟨l, k⟩) fun i => .inl (.inr i)), fun a ha => ?_⟩
  obtain ⟨x, hx⟩ := ht.symm.exists_sumElim_of_bigMonster a
  obtain ⟨l, hl⟩ := himp x ((hx.sumElim_comp Sum.inr (fun k => .inl (.inl (.inl k))) φ).1 ha)
  exact ⟨l, (hx.sumElim_comp Sum.inr (fun k => .inl (.inr ⟨l, k⟩)) (ψ l)).2 hl⟩

/-- If the existence axiom holds in the monster model `𝕄`, then it holds in each monster model `𝕄'`
that is an elementary extension of `𝕄`. -/
theorem HasExistenceIn.of_elementaryEmbedding [h : HasExistenceIn L 𝕄] (e : 𝕄 ↪ₑ[L] 𝕄') :
    HasExistenceIn L 𝕄' := by
  refine ⟨fun C A n m φ a b ha hb hφ hf => ?_⟩
  -- a formula that forks over `C` forks over the finite set of its parameters
  have hbC : range b ⊆ C := range_subset_iff.2 fun i => (hb i).resolve_right (notMem_empty _)
  -- the finite tuples `a` and `b` have a copy in `𝕄`
  have hempty : L.SameType (Empty.elim : Empty → 𝕄') (Empty.elim : Empty → 𝕄) := by
    have := (e.sameType (Empty.elim : Empty → 𝕄)).symm
    rwa [Subsingleton.elim (e ∘ Empty.elim) Empty.elim] at this
  obtain ⟨x, hx⟩ := hempty.exists_sumElim_of_bigMonster (κ := κ) (Sum.elim a b)
  refine h.forkIndep_empty (range (x ∘ Sum.inr)) (range (x ∘ Sum.inl)) φ (x ∘ Sum.inl)
    (x ∘ Sum.inr) (fun i => mem_range_self i) (fun i => .inl (mem_range_self i))
    ((hx.sumElim_comp (fun i => .inr (.inl i)) (fun i => .inr (.inr i)) φ).1 hφ) ?_
  exact (Formula.Forks.mono hf hbC).of_sameType (κ := κ') (κ' := κ)
    (hx.sumElim_comp (fun i => .inr (.inr i)) fun i => .inr (.inr i))

end Transfer

end FirstOrder.Language
