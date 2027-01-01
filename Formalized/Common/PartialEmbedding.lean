module

public import Formalized.Common.ModelCompanion
import Mathlib.Basic.Finite.Sigma
import TauCeti.ModelTheory.Substructures

/-!
# Partial embeddings on finite sets

Let `M` and `N` be structures for a language with finitely many function and relation symbols. In
this case a quantifier-free formula can say everything about a finite set of points. So embeddings
can be replaced by maps that behave like an embedding on a finite set, and two notions of model
theory get a purely combinatorial form.

* `FirstOrder.Language.IsPartialEmbeddingOn`: the map `f : M → N` is a partial embedding on the set
  `S`. It is injective on `S` and respects the relations between elements of `S` and the functions,
  as far as the arguments and the value of the function belong to `S`.
* `FirstOrder.Language.BoundedFormula.IsQF.exists_finite_forall_realize_iff`: for every
  quantifier-free formula and every tuple there is a finite set `S` such that partial embeddings on
  `S` preserve the truth of the formula at the tuple.
* `FirstOrder.Language.exists_isQF_isPartialEmbeddingOn`: conversely, a quantifier-free formula can
  say that there is a partial embedding on a given finite set.
* `FirstOrder.Language.LocalExtensionProperty.of_isPartialEmbeddingOn`: a criterion for the local
  extension property of a class of structures, and so for quantifier elimination of its model
  completion.
* `FirstOrder.Language.Embedding.IsExistentiallyClosed.exists_isPartialEmbeddingOn` and
  `FirstOrder.Language.Embedding.isExistentiallyClosed_of_forall_exists`: an embedding of `M` into
  `N` is existentially closed if and only if every finite subset of `N` has a copy in `M` over `M`.
-/

@[expose] public section

universe u v w w'

open Set

namespace FirstOrder.Language

open Structure

variable {L : Language.{u, v}} {M N : Type*} [L.Structure M] [L.Structure N] {α : Type*}

variable (L) in
/-- The map `f` is a **partial embedding on the set `S`**: it is injective on `S`, it respects the
relations between elements of `S`, and it respects the functions if the arguments and the value
belong to `S`. Nothing is said about the values of `f` outside of `S`. -/
structure IsPartialEmbeddingOn (f : M → N) (S : Set M) : Prop where
  injOn : InjOn f S
  map_fun : ∀ {n : ℕ} (F : L.Functions n) (x : Fin n → M), (∀ i, x i ∈ S) → funMap F x ∈ S →
    f (funMap F x) = funMap F (f ∘ x)
  map_rel : ∀ {n : ℕ} (R : L.Relations n) (x : Fin n → M), (∀ i, x i ∈ S) →
    (RelMap R (f ∘ x) ↔ RelMap R x)

theorem IsPartialEmbeddingOn.mono {f : M → N} {S S' : Set M} (h : L.IsPartialEmbeddingOn f S')
    (hS : S ⊆ S') : L.IsPartialEmbeddingOn f S where
  injOn := h.injOn.mono hS
  map_fun F x hx hF := h.map_fun F x (fun i => hS (hx i)) (hS hF)
  map_rel R x hx := h.map_rel R x fun i => hS (hx i)

/-! ### Partial embeddings preserve quantifier-free formulas -/

/-- For every term `t` and every tuple `v` there is a finite set `S`, which contains the value of
`t`, such that partial embeddings on `S` respect this value. -/
theorem Term.exists_finite_forall_realize_eq (t : L.Term α) (v : α → M) :
    ∃ S : Set M, S.Finite ∧ t.realize v ∈ S ∧ ∀ {N : Type w'} [L.Structure N] (f : M → N)
      (v' : α → N), L.IsPartialEmbeddingOn f S → (∀ i, v i ∈ S → v' i = f (v i)) →
        t.realize v' = f (t.realize v) := by
  induction t with
  | var i => exact ⟨{v i}, finite_singleton _, rfl, fun f v' _ h => h i rfl⟩
  | @func n F ts ih =>
    choose S hS hmem h using ih
    refine ⟨insert (funMap F fun j => (ts j).realize v) (⋃ j, S j), (finite_iUnion hS).insert _,
      mem_insert _ _, fun f v' hf hv => ?_⟩
    have hsub (j : Fin n) : S j ⊆ insert (funMap F fun j => (ts j).realize v) (⋃ j, S j) :=
      (subset_iUnion S j).trans (subset_insert _ _)
    rw [Term.realize_func, Term.realize_func,
      hf.map_fun F _ (fun j => hsub j (hmem j)) (mem_insert _ _)]
    exact congrArg _ (funext fun j => h j f v' (hf.mono (hsub j)) fun i hi => hv i (hsub j hi))

/-- For every quantifier-free formula `φ` and every tuple `v` there is a finite set `S` such that
partial embeddings on `S` preserve the truth of `φ` at `v`. -/
theorem BoundedFormula.IsQF.exists_finite_forall_realize_iff {φ : L.Formula α} (hφ : φ.IsQF)
    (v : α → M) : ∃ S : Set M, S.Finite ∧ ∀ {N : Type w'} [L.Structure N] (f : M → N)
      (v' : α → N), L.IsPartialEmbeddingOn f S → (∀ i, v i ∈ S → v' i = f (v i)) →
        (φ.Realize v' ↔ φ.Realize v) := by
  -- the tuple `v` with the empty tuple of the bound variables
  have hv {N : Type w'} {f : M → N} {v' : α → N} {S : Set M} (h : ∀ i, v i ∈ S → v' i = f (v i))
      (i : α ⊕ Fin 0) (hi : Sum.elim v default i ∈ S) :
      Sum.elim v' default i = f (Sum.elim v default i) := by
    rcases i with i | i
    exacts [h i hi, i.elim0]
  induction hφ with
  | falsum => exact ⟨∅, finite_empty, fun _ _ _ _ => Iff.rfl⟩
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      obtain ⟨S₁, hS₁, hm₁, h₁⟩ := t₁.exists_finite_forall_realize_eq (Sum.elim v default)
      obtain ⟨S₂, hS₂, hm₂, h₂⟩ := t₂.exists_finite_forall_realize_eq (Sum.elim v default)
      refine ⟨S₁ ∪ S₂, hS₁.union hS₂, fun f v' hf h => ?_⟩
      rw [Formula.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
        BoundedFormula.realize_bdEqual,
        h₁ f _ (hf.mono subset_union_left) fun i hi => hv h i (.inl hi),
        h₂ f _ (hf.mono subset_union_right) fun i hi => hv h i (.inr hi)]
      exact hf.injOn.eq_iff (.inl hm₁) (.inr hm₂)
    | @rel n R ts =>
      choose S hS hm h using fun j => (ts j).exists_finite_forall_realize_eq (Sum.elim v default)
      refine ⟨⋃ j, S j, finite_iUnion hS, fun f v' hf hv' => ?_⟩
      rw [Formula.Realize, Formula.Realize, BoundedFormula.realize_rel, BoundedFormula.realize_rel,
        ← hf.map_rel R _ fun j => mem_iUnion.2 ⟨j, hm j⟩]
      refine iff_of_eq (congrArg _ (funext fun j => ?_))
      exact h j f _ (hf.mono (subset_iUnion S j)) fun i hi => hv hv' i (mem_iUnion.2 ⟨j, hi⟩)
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨S₁, hS₁, h₁⟩ := ih₁
    obtain ⟨S₂, hS₂, h₂⟩ := ih₂
    exact ⟨S₁ ∪ S₂, hS₁.union hS₂, fun f v' hf h => imp_congr
      (h₁ f v' (hf.mono subset_union_left) fun i hi => h i (.inl hi))
      (h₂ f v' (hf.mono subset_union_right) fun i hi => h i (.inr hi))⟩

/-! ### Formulas for partial embeddings -/

variable [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)]

/-- Let finitely many terms `τ i` and a tuple `v` be given. There is a quantifier-free formula that
is true for `v` and has the following property. If it is true for a tuple `v'` in another structure,
then the assignment `τ i (v) ↦ τ i (v')` is a well-defined partial embedding. -/
theorem exists_isQF_isPartialEmbeddingOn {ι : Type*} [Finite ι] (τ : ι → L.Term α) (v : α → M) :
    ∃ γ : L.Formula α, γ.IsQF ∧ γ.Realize v ∧ ∀ {N : Type w'} [L.Structure N] [Nonempty N]
      (v' : α → N), γ.Realize v' → ∃ f : M → N,
        L.IsPartialEmbeddingOn f (range fun i => (τ i).realize v) ∧
          ∀ i, f ((τ i).realize v) = (τ i).realize v' := by
  classical
  -- the atomic formulas in the terms `τ i`, as far as they are needed
  let θ : (ι × ι) ⊕ (Σ F : (Σ n, L.Functions n), (Fin F.1 → ι) × ι) ⊕
      (Σ R : (Σ n, L.Relations n), Fin R.1 → ι) → L.Formula α :=
    Sum.elim (fun p => (τ p.1).equal (τ p.2)) <| Sum.elim
      (fun p => (Term.func p.1.2 fun k => τ (p.2.1 k)).equal (τ p.2.2))
      fun p => p.1.2.formula fun k => τ (p.2 k)
  have hθ (x) : (θ x).IsQF := by
    rcases x with x | x | x
    exacts [(BoundedFormula.IsAtomic.equal _ _).isQF, (BoundedFormula.IsAtomic.equal _ _).isQF,
      (BoundedFormula.IsAtomic.rel _ _).isQF]
  obtain ⟨γ, hγ, hγv, hγ'⟩ := Formula.exists_isQF_forall_realize_iff (finite_range θ).toFinset
    (fun _ h => by obtain ⟨x, rfl⟩ := (Finite.mem_toFinset _).1 h; exact hθ x) v
  refine ⟨γ, hγ, hγv, fun {N _ _} v' hv' => ?_⟩
  have key (x) : (θ x).Realize v' ↔ (θ x).Realize v :=
    hγ'.1 hv' _ ((Finite.mem_toFinset _).2 (mem_range_self x))
  have heq (i j : ι) : (τ i).realize v' = (τ j).realize v' ↔ (τ i).realize v = (τ j).realize v := by
    simpa [θ] using key (.inl (i, j))
  let f : M → N := fun m =>
    if h : ∃ i, (τ i).realize v = m then (τ h.choose).realize v' else Classical.arbitrary N
  have hf (i : ι) : f ((τ i).realize v) = (τ i).realize v' := by
    have h : ∃ j, (τ j).realize v = (τ i).realize v := ⟨i, rfl⟩
    exact (dite_eq_left h).trans ((heq _ _).2 h.choose_spec)
  refine ⟨f, ⟨?_, fun {n} F x hx hF => ?_, fun {n} R x hx => ?_⟩, hf⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    simp only [hf] at h
    exact (heq i j).1 h
  · choose i hi using hx
    obtain rfl : (fun k => (τ (i k)).realize v) = x := funext hi
    obtain ⟨j, hj⟩ := hF
    have := (key (.inr (.inl ⟨⟨n, F⟩, i, j⟩))).2 (by simpa [θ] using hj.symm)
    rw [← hj, hf]
    simpa [θ, Function.comp_def, hf] using this.symm
  · choose i hi using hx
    obtain rfl : (fun k => (τ (i k)).realize v) = x := funext hi
    simpa [θ, Function.comp_def, hf] using key (.inr (.inr ⟨⟨n, R⟩, i⟩))

/-! ### The local extension property -/

/-- **A criterion for the local extension property.** Let `N` be a member of the class `K`, let `A`
be a substructure of `N`, and let `S` be a finite subset of `N`. Suppose that there is a finite
subset `Z` of `A` with the following property: if `h` is a partial embedding on `Z` of `N` into a
member `M` of `K`, then there are an extension `M'` of `M` in `K` and a partial embedding `j` on `S`
of `N` into `M'` that agrees with `h` on `S ∩ A`. Then `K` has the local extension property. -/
theorem LocalExtensionProperty.of_isPartialEmbeddingOn
    {K : ∀ (M : Type w) [L.Structure M], Prop}
    (hK : ∀ (N : Type w) [L.Structure N], K N → ∀ (A : L.Substructure N) (S : Set N), S.Finite →
      ∃ Z : Set N, Z.Finite ∧ Z ⊆ A ∧ ∀ (M : Type w) [L.Structure M] [Nonempty M], K M →
        ∀ h : N → M, L.IsPartialEmbeddingOn h Z →
          ∃ (M' : Type w) (_ : L.Structure M') (g : M ↪[L] M') (j : N → M'), K M' ∧
            L.IsPartialEmbeddingOn j S ∧ ∀ x ∈ S, x ∈ A → j x = g (h x)) :
    LocalExtensionProperty K := by
  intro k φ hφ N _ hN a b hb
  obtain ⟨S, hS, hφS⟩ := hφ.exists_finite_forall_realize_iff (Sum.elim a fun _ => b)
  obtain ⟨Z, hZ, hZA, hZM⟩ := hK N hN (Substructure.closure L (range a))
    (S ∪ range (Sum.elim a fun _ : Fin 1 => b)) (hS.union (finite_range _))
  -- the elements of `Z` are values of terms at `a`
  choose t ht using fun z : Z => Substructure.mem_closure_range_iff_exists_term.1 (hZA z.2)
  have := hZ.to_subtype
  obtain ⟨γ, hγ, hγa, hγM⟩ := exists_isQF_isPartialEmbeddingOn (L := L)
    (Sum.elim t Term.var : Z ⊕ Fin k → L.Term (Fin k)) a
  refine ⟨γ, hγ, hγa, fun M _ _ hM a' ha' => ?_⟩
  obtain ⟨h, hh, hh'⟩ := hγM a' ha'
  have ha (i : Fin k) : h (a i) = a' i := hh' (.inr i)
  obtain ⟨M', _, g, j, hM', hj, hjg⟩ := hZM M hM h
    (hh.mono fun z hz => ⟨.inl ⟨z, hz⟩, ht ⟨z, hz⟩⟩)
  refine ⟨M', _, g, j b, hM', (hφS j _ (hj.mono subset_union_left) fun i _ => ?_).2 hb⟩
  rcases i with i | i
  · exact (congrArg g (ha i).symm).trans (hjg _ (.inr ⟨.inl i, rfl⟩)
      (Substructure.subset_closure (mem_range_self i))).symm
  · rfl

/-! ### Existentially closed embeddings -/

/-- Let the embedding `f` of `M` into `N` be existentially closed. Then every finite subset `S` of
`N` has a copy in `M`: there is a partial embedding on `S` of `N` into `M` that maps the elements of
`S` that come from `M` back to these elements. -/
theorem Embedding.IsExistentiallyClosed.exists_isPartialEmbeddingOn [Nonempty M] {f : M ↪[L] N}
    (hf : f.IsExistentiallyClosed) {S : Set N} (hS : S.Finite) :
    ∃ g : N → M, L.IsPartialEmbeddingOn g S ∧ ∀ m, f m ∈ S → g (f m) = m := by
  have := hS.to_subtype
  have : Finite (f ⁻¹' S) := (hS.preimage f.injective.injOn).to_subtype
  obtain ⟨γ, hγ, hγN, hγM⟩ := exists_isQF_isPartialEmbeddingOn (L := L)
    (Sum.elim (fun s => Term.var (.inr s)) fun m => Term.var (.inl m.1) :
      S ⊕ (f ⁻¹' S) → L.Term (M ⊕ S)) (Sum.elim (f ∘ id) fun s : S => s.1)
  obtain ⟨c, hc⟩ := hf.exists_realize hγ hγN
  obtain ⟨g, hg, hg'⟩ := hγM _ hc
  exact ⟨g, hg.mono fun s hs => ⟨.inl ⟨s, hs⟩, rfl⟩, fun m hm => hg' (.inr ⟨m, hm⟩)⟩

omit [Finite (Σ n, L.Functions n)] [Finite (Σ n, L.Relations n)] in
/-- The embedding `f` of `M` into `N` is existentially closed if every finite subset `S` of `N` has
a copy in `M` over `M`. -/
theorem Embedding.isExistentiallyClosed_of_forall_exists {f : M ↪[L] N}
    (h : ∀ S : Set N, S.Finite → ∃ g : N → M, L.IsPartialEmbeddingOn g S ∧
      ∀ m, f m ∈ S → g (f m) = m) : f.IsExistentiallyClosed := by
  rintro n φ hφ ⟨b, hb⟩
  obtain ⟨S, hS, hφS⟩ := hφ.exists_finite_forall_realize_iff (Sum.elim f b)
  obtain ⟨g, hg, hg'⟩ := h S hS
  refine ⟨g ∘ b, (hφS g _ hg fun i hi => ?_).2 hb⟩
  rcases i with i | i
  exacts [(hg' i hi).symm, rfl]

end FirstOrder.Language
