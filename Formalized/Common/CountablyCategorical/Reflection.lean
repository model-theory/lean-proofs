module

public import Formalized.Common.Forking
public import Formalized.Vendor.PaperLib.ModelTheory.RyllNardzewski
import Mathlib.ModelTheory.Skolem

/-!
# Reflection into the countable model

Let `M` be a countably infinite structure in a countable language whose automorphism group has
finitely many orbits on the `n`-tuples, for every `n`. Every countable set of elements of a model
`N` of the complete theory of `M` is contained in an elementary substructure of `N` that is
isomorphic to `M` (`exists_elementaryEmbedding`), and finite tuples of `M` of the same type are
conjugate under an automorphism (`exists_equiv_of_sameType`). So everything that is defined by means
of countably many tuples in elementary extensions can be found in `M` itself. We need two cases.

* `exists_of_forks`: if a formula `φ(x; b)` forks over a finite set `C`, then in `M` it implies a
  disjunction of finitely many formulas `ψ(x; d)`, and for each of them there are automorphisms
  `τ₀, τ₁, …` of `M` that fix `C` pointwise, such that no tuple of `M` satisfies `k` of the formulas
  `ψ(x; τᵢ d)`.
* `hasTreePropertyIn_of_hasTreeProperty`: if a formula has the tree property in some model of the
  complete theory of `M`, then it has the tree property in `M`.
-/

@[expose] public section

namespace CountablyCategorical

open FirstOrder FirstOrder.Language PaperLib.ModelTheory

universe u v w w'

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-! ### Tuples of the same type -/

/-- If the two structures are models of the same complete theory, then the empty tuples have the
same type. -/
theorem sameType_of_isEmpty {N : Type w'} [L.Structure N] [N ⊨ L.completeTheory M] {ι : Type*}
    [IsEmpty ι] (a : ι → M) (b : ι → N) : L.SameType a b := by
  intro φ
  have h := realize_iff_of_model_completeTheory M N (φ.relabel (isEmptyElim : ι → Empty))
  simp only [Sentence.Realize, Formula.realize_relabel] at h
  rwa [Subsingleton.elim (_ ∘ _) b, Subsingleton.elim (_ ∘ _) a, iff_comm] at h

/-- A structure in which some tuple has the type of a tuple of `M` is a model of the complete theory
of `M`. -/
theorem model_of_sameType {N : Type w'} [L.Structure N] {ι : Type*} {a : ι → M} {b : ι → N}
    (h : L.SameType a b) : N ⊨ L.completeTheory M := by
  refine ⟨fun σ hσ => ?_⟩
  have key := h (σ.relabel Empty.elim)
  simp only [Formula.realize_relabel] at key
  rw [Subsingleton.elim (a ∘ _) default, Subsingleton.elim (b ∘ _) default] at key
  exact key.1 hσ

/-- Let `M` have finitely many orbits on tuples. Between two countable models of the complete theory
of `M` there is an isomorphism that maps a given finite tuple to a given tuple of the same type. -/
theorem exists_equiv_of_models [Nonempty M] (hM : HasFinitelyManyOrbits L M) {ι : Type*} [Finite ι]
    {N₁ : Type*} [L.Structure N₁] [Countable N₁] [Nonempty N₁] [N₁ ⊨ L.completeTheory M]
    {N₂ : Type*} [L.Structure N₂] [Countable N₂] [Nonempty N₂] [N₂ ⊨ L.completeTheory M]
    {a : ι → N₁} {b : ι → N₂} (h : L.SameType a b) : ∃ e : N₁ ≃[L] N₂, e ∘ a = b := by
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨e, he⟩ := exists_equiv_extending_of_finite_completeType (T := L.completeTheory M)
    (finite_completeType_of_hasFinitelyManyOrbits hM) (a ∘ f.symm) (b ∘ f.symm)
    (SetLike.ext fun φ => by
      simp only [Theory.CompleteType.mem_typeOf]
      exact h.comp f.symm _)
  exact ⟨e, funext fun i => by simpa using congrFun he (f i)⟩

/-- In a countable structure with finitely many orbits on tuples, two finite tuples of the same type
are conjugate under an automorphism. -/
theorem exists_equiv_of_sameType [Countable M] [Nonempty M] (hM : HasFinitelyManyOrbits L M)
    {ι : Type*} [Finite ι] {a b : ι → M} (h : L.SameType a b) : ∃ e : M ≃[L] M, e ∘ a = b :=
  exists_equiv_of_models hM h

/-! ### Reflection -/

variable [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)] [Countable M]
  [Infinite M] (hM : HasFinitelyManyOrbits L M)

include hM

/-- Let `M` be a countably infinite structure with finitely many orbits on tuples, and let `b` and
`b'` be finite tuples of the same type in `M` and in another structure `N`. Then there is an
elementary embedding of `M` into `N` that maps `b` to `b'` and whose image contains a given
countable set. -/
theorem exists_elementaryEmbedding {N : Type w'} [L.Structure N] {ι : Type*} [Finite ι] {b : ι → M}
    {b' : ι → N} (hb : L.SameType b b') {A : Set N} (hA : A.Countable) :
    ∃ g : M ↪ₑ[L] N, A ⊆ Set.range g ∧ g ∘ b = b' := by
  have := model_of_sameType hb
  have : Infinite N := infinite_of_models_completeTheory (L := L) (M := M)
  have hL : L.card ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0 (α := L.Symbols)
  obtain ⟨S, hS, hcard⟩ := exists_elementarySubstructure_card_eq L (A ∪ Set.range b')
    Cardinal.aleph0.{0} le_rfl (by simpa using (hA.union (Set.countable_range b')).le_aleph0)
    (by simpa using hL) (by simp)
  have : Countable S := by
    rw [← Cardinal.mk_le_aleph0_iff]
    simpa using hcard.le
  let c : ι → S := fun i => ⟨b' i, hS (Or.inr ⟨i, rfl⟩)⟩
  obtain ⟨e, he⟩ := exists_equiv_of_models hM (a := b) (b := c)
    (hb.trans (S.subtype.sameType c).symm)
  refine ⟨S.subtype.comp e.toElementaryEmbedding, fun x hx => ?_, funext fun i => ?_⟩
  · exact ⟨e.symm ⟨x, hS (Or.inl hx)⟩, by simp⟩
  · exact congrArg Subtype.val (congrFun he i)

/-- Let `M` be a countably infinite structure with finitely many orbits on tuples, and let `c` be a
finite tuple of `M`. If the formula `φ(x; b)` forks over `c`, then in `M` it implies a disjunction
of finitely many formulas `ψₗ(x; dₗ)`, and for every `l` there are automorphisms `τ₀, τ₁, …` of `M`
that fix `c`, such that no tuple of `M` satisfies `k` of the formulas `ψₗ(x; τᵢ dₗ)`. -/
theorem exists_of_forks {α ι : Type*} [Finite ι] {n : ℕ} {φ : L.Formula (α ⊕ Fin n)}
    {b : Fin n → M} {c : ι → M} (h : φ.Forks b (Set.range c)) :
    ∃ (r : ℕ) (m : Fin r → ℕ) (ψ : ∀ l, L.Formula (α ⊕ Fin (m l))) (d : ∀ l, Fin (m l) → M),
      (∀ a : α → M, φ.Realize (Sum.elim a b) → ∃ l, (ψ l).Realize (Sum.elim a (d l))) ∧
      ∀ l, ∃ (k : ℕ) (τ : ℕ → M ≃[L] M), (∀ i, τ i ∘ c = c) ∧ ∀ s : Finset ℕ, s.card = k →
        ¬ ∃ a : α → M, ∀ i ∈ s, (ψ l).Realize (Sum.elim a (τ i ∘ d l)) := by
  obtain ⟨N, _, e, r, m, ψ, d, hd, hφ⟩ := h
  -- `N` contains a copy of `M` that contains all tuples `dₗ`
  obtain ⟨g, hg, hgbc⟩ := exists_elementaryEmbedding hM (e.sameType (Sum.elim b c))
    (Set.countable_iUnion fun l => Set.countable_range (d l))
  have hgb : g ∘ b = e ∘ b := funext fun i => congrFun hgbc (.inl i)
  have hgc : g ∘ c = e ∘ c := funext fun i => congrFun hgbc (.inr i)
  have hd' : ∀ l i, ∃ x, g x = d l i := fun l i => hg (Set.mem_iUnion.2 ⟨l, i, rfl⟩)
  choose d' hd' using hd'
  have hgd : ∀ l, g ∘ d' l = d l := fun l => funext (hd' l)
  refine ⟨r, m, ψ, d', fun a ha => ?_, fun l => ?_⟩
  · obtain ⟨l, hl⟩ := hφ (g ∘ a) (by rwa [← hgb, ← Sum.comp_elim, g.map_formula])
    exact ⟨l, by rwa [← hgd, ← Sum.comp_elim, g.map_formula] at hl⟩
  · -- the extension of `N` that contains the sequence contains a copy of `M` with this sequence
    obtain ⟨N', _, e', k, u, hu, hk⟩ := hd l
    have hdl : L.SameType (Sum.elim (d' l) c) (e' ∘ Sum.elim (d l) (e ∘ c)) := by
      rw [← hgd, ← hgc, ← Sum.comp_elim]
      exact (g.sameType _).trans (e'.sameType _)
    obtain ⟨g', hg', hgd'⟩ := exists_elementaryEmbedding hM hdl
      (Set.countable_iUnion fun i => Set.countable_range (u i))
    have hgc' : g' ∘ c = e' ∘ e ∘ c := funext fun i => congrFun hgd' (.inr i)
    have hu' : ∀ i j, ∃ x, g' x = u i j := fun i j => hg' (Set.mem_iUnion.2 ⟨i, j, rfl⟩)
    choose u' hu' using hu'
    have hgu : ∀ i, g' ∘ u' i = u i := fun i => funext (hu' i)
    have hτ : ∀ i, ∃ τ : M ≃[L] M, τ ∘ Sum.elim (d' l) c = Sum.elim (u' i) c := fun i => by
      refine exists_equiv_of_sameType hM (hdl.trans (SameType.trans ?_ (g'.sameType _).symm))
      rw [Sum.comp_elim, Sum.comp_elim, hgu, hgc']
      exact fun ψ => ((hu i).symm).realize_iff ψ (e' ∘ e ∘ c) fun j =>
        Set.mem_image_of_mem _ (Set.mem_image_of_mem _ ⟨j, rfl⟩)
    choose τ hτ using hτ
    refine ⟨k, τ, fun i => funext fun j => congrFun (hτ i) (.inr j), fun s hs => ?_⟩
    rintro ⟨a, ha⟩
    refine hk s hs ⟨g' ∘ a, fun i hi => ?_⟩
    have hτd : τ i ∘ d' l = u' i := funext fun j => congrFun (hτ i) (.inl j)
    rw [← hgu, ← Sum.comp_elim, g'.map_formula, ← hτd]
    exact ha i hi

/-- Let `M` be a countably infinite structure with finitely many orbits on tuples. A formula that
has the tree property in some model of the complete theory of `M` has the tree property in `M`. -/
theorem hasTreePropertyIn_of_hasTreeProperty {m n : ℕ} {φ : L.Formula (Fin m ⊕ Fin n)}
    (h : (L.completeTheory M).HasTreeProperty φ) : φ.HasTreePropertyIn M := by
  obtain ⟨N, _, _, _, k, b, hk, hb⟩ := h
  choose a ha using hb
  obtain ⟨g, hg, -⟩ := exists_elementaryEmbedding hM
    (sameType_of_isEmpty (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N))
    ((Set.countable_iUnion fun s => Set.countable_range (a s)).union
      (Set.countable_iUnion fun s => Set.countable_range (b s)))
  have ha' : ∀ s i, ∃ x, g x = a s i := fun s i => hg (Or.inl (Set.mem_iUnion.2 ⟨s, i, rfl⟩))
  have hb' : ∀ s i, ∃ x, g x = b s i := fun s i => hg (Or.inr (Set.mem_iUnion.2 ⟨s, i, rfl⟩))
  choose a' ha' using ha'
  choose b' hb' using hb'
  have hga : ∀ s, g ∘ a' s = a s := fun s => funext (ha' s)
  have hgb : ∀ s, g ∘ b' s = b s := fun s => funext (hb' s)
  refine ⟨k, b', fun s I hI => ?_, fun s => ⟨a' s, fun t hts ht => ?_⟩⟩
  · rintro ⟨x, hx⟩
    refine hk s I hI ⟨g ∘ x, fun i hi => ?_⟩
    rw [← hgb, ← Sum.comp_elim, g.map_formula]
    exact hx i hi
  · have := ha s t hts ht
    rwa [← hga, ← hgb, ← Sum.comp_elim, g.map_formula] at this

end CountablyCategorical
