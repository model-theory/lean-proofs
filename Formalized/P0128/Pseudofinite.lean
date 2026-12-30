module

public import Formalized.P0128.MixedTheory
import TauCeti.ModelTheory.QuantifierElimination.Embeddings
import Formalized.Vendor.PaperLib.ModelTheory.RyllNardzewski

/-!
# P0128: which theories of spaces with forms and functionals are finitely axiomatizable

Let `K` be a finite field and let `n` and `m` be natural numbers. Let
`T = P0128.infiniteMixedTheory K n m` be the theory of all *infinite* vector spaces over `K` with
`n` alternating bilinear forms and `m` linear functionals that satisfy (S): no nontrivial linear
combination `∑ᵢ Bᵢ(·, aᵢ) + ∑ⱼ lⱼ fⱼ` is zero. This file treats all finite fields and all pairs
`(n, m)` (`P0128.properties_infiniteMixedTheory`).

* The theory `T` is complete, countably categorical, supersimple of SU-rank one, and one-based, and
  it has quantifier elimination, for all `n` and `m`. Countable models are homogeneous: isometric
  tuples are mapped to each other by an isomorphism (`P0128.MixedIsometric.exists_linearEquiv`).
* It is finitely axiomatizable if and only if `n ≥ 2`, or `n = 1` and `m ≥ 1`. In these cases the
  single axiom of `Formalized.P0128.MixedLanguage`, which says that `V ≠ 0` and that (S) is true,
  implies that `V` is infinite.
* In the other cases, `n = 0` or `n = 1` and `m = 0`, the theory is *pseudofinite*: every sentence
  that is true in the models of `T` is also true in a finite structure.

For the last statement one needs arbitrarily large finite spaces with (S)
(`P0128.exists_finite_mixedForms`). For `n = 0` one takes the spaces `Kᵐ × W` for finite spaces `W`,
with the first `m` coordinates as functionals, and for `n = 1` and `m = 0` the spaces `W* × W` with
the alternating form `((f, x), (g, y)) ↦ f(y) - g(x)`. By compactness every consequence of `T`
follows from the axiom for the spaces with (S) and the statement that there are at least `k`
elements, for some number `k` (`P0128.exists_finite_model`).
-/

@[expose] public section

namespace P0128

open FirstOrder Language Cardinal

universe w

variable {K : Type} [Field K] [Finite K] {n m : ℕ}

/-! ### The theory of the infinite spaces -/

variable (K n m) in
/-- **The theory of all infinite spaces** over `K` with `n` alternating bilinear forms and `m`
linear functionals that satisfy (S). Its axioms are the axiom for the spaces with (S), and for every
number `k` the sentence that there are at least `k` elements. -/
noncomputable def infiniteMixedTheory : (mixedLang K n m).Theory :=
  mixedTheory K n m ∪ (mixedLang K n m).infiniteTheory

theorem model_infiniteMixedTheory_iff {M : Type*} [(mixedLang K n m).Structure M] :
    M ⊨ infiniteMixedTheory K n m ↔ ∃ (_ : AddCommGroup M) (_ : Module K M)
      (F : MixedForms K (Fin n) (Fin m) M), RepresentsMixed F ∧ F.Separates ∧
        Infinite M := by
  rw [infiniteMixedTheory, Theory.model_union_iff, model_mixedTheory_iff, model_infiniteTheory_iff]
  constructor
  · rintro ⟨⟨_, _, F, hF, -, hS⟩, h⟩
    exact ⟨_, _, F, hF, hS, h⟩
  · rintro ⟨_, _, F, hF, hS, h⟩
    exact ⟨⟨_, _, F, hF, inferInstance, hS⟩, h⟩

/-- The theory is a theory of spaces: two finite tuples in two models satisfy the same formulas if
and only if they are isometric. -/
theorem isSpaceTheory_infiniteMixedTheory :
    IsSpaceTheory.{w} (K := K) (I := Fin n) (J := Fin m) (infiniteMixedTheory K n m)
      fun V _ _ _ F => RepresentsMixed F ∧ F.Separates ∧ Infinite V where
  exists_space _ _ _ hM := model_infiniteMixedTheory_iff.1 hM
  separates hF := hF.2.1
  infinite hF := hF.2.2
  sameType_iff := by
    rintro V W _ _ _ _ _ _ F H ⟨hF, hF', _⟩ ⟨hH, hH', _⟩ ι _ v w
    exact ⟨fun h => (sameAtomic_iff_mixedIsometric hF hH).1 (.of_sameType h),
      fun h => h.sameType hF' hH' (sameAtomic_iff_mixedIsometric hF hH).2⟩

/-- **Countable spaces are homogeneous.** Let `v` and `w` be finite tuples in two countable infinite
spaces with (S). If they are isometric, then there is an isomorphism of the spaces that preserves
the forms and the functionals and maps `v` to `w`. -/
theorem MixedIsometric.exists_linearEquiv {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Countable V] [Countable W] [Infinite V] [Infinite W]
    {F : MixedForms K (Fin n) (Fin m) V} {H : MixedForms K (Fin n) (Fin m) W} (hF : F.Separates)
    (hH : H.Separates) {k : ℕ} {v : Fin k → V} {w : Fin k → W} (h : MixedIsometric F H v w) :
    ∃ e : V ≃ₗ[K] W, (∀ i x y, H.B i (e x) (e y) = F.B i x y) ∧ (∀ j x, H.f j (e x) = F.f j x) ∧
      ∀ i, e (v i) = w i := by
  let _ := mixedStructure F
  let _ := mixedStructure H
  have hF' : RepresentsMixed F ∧ F.Separates ∧ Infinite V :=
    ⟨representsMixed_mixedStructure F, hF, inferInstance⟩
  have hH' : RepresentsMixed H ∧ H.Separates ∧ Infinite W :=
    ⟨representsMixed_mixedStructure H, hH, inferInstance⟩
  have : V ⊨ infiniteMixedTheory K n m := model_infiniteMixedTheory_iff.2 ⟨_, _, F, hF'⟩
  have : W ⊨ infiniteMixedTheory K n m := model_infiniteMixedTheory_iff.2 ⟨_, _, H, hH'⟩
  have hT := isSpaceTheory_infiniteMixedTheory.{0} (K := K) (n := n) (m := m)
  obtain ⟨e, he⟩ := PaperLib.ModelTheory.exists_equiv_extending_of_finite_completeType
    (N₁ := V) (N₂ := W) hT.finite_completeType v w (SetLike.ext fun φ => by
      rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
      exact (hT.sameType_iff hF' hH').2 h _)
  let ε : V ≃ₗ[K] W := { e.toEquiv with
    map_add' := fun x y => e.map_fun (MixedFunc.add : (mixedLang K n m).Functions 2) ![x, y]
    map_smul' := fun c x => e.map_fun (MixedFunc.smul c : (mixedLang K n m).Functions 1) ![x] }
  exact ⟨ε, fun i x y => (e.map_rel (MixedRel.form i (F.B i x y) :
      (mixedLang K n m).Relations 2) ![x, y]).2 rfl, fun j x => (e.map_rel
        (MixedRel.func j (F.f j x) : (mixedLang K n m).Relations 1) ![x]).2 rfl, congrFun he⟩

/-- **The theory has a countable model.** Take a model with two more forms, and forget them. -/
theorem exists_infinite_mixedModel (K : Type) [Field K] [Finite K] (n m : ℕ) :
    ∃ (M : Type) (_ : (mixedLang K n m).Structure M), Countable M ∧
      M ⊨ infiniteMixedTheory K n m := by
  obtain ⟨M, _, hc, hM⟩ := exists_mixedModel K (n + 2) m
  obtain ⟨_, _, F, -, _, hF⟩ := model_mixedTheory_iff.1 hM
  have := hF.infinite_of_le (.inl (by omega))
  let H : MixedForms K (Fin n) (Fin m) M :=
    ⟨⟨fun i => F.B (i.castAdd 2), fun i => F.alt (i.castAdd 2)⟩, F.f⟩
  have hH : H.Separates := fun a l hal => by
    obtain ⟨x, hx⟩ := hF (Fin.append a 0) l (hal.imp_left fun ha h => ha (funext fun i => by
      simpa using congrFun h (i.castAdd 2)))
    exact ⟨x, by simpa [Fin.sum_univ_add, H] using hx⟩
  let _ := mixedStructure H
  exact ⟨M, inferInstance, hc, model_infiniteMixedTheory_iff.2
    ⟨_, _, H, representsMixed_mixedStructure H, hH, inferInstance⟩⟩

/-- The theory is **complete**. -/
theorem isComplete_infiniteMixedTheory (K : Type) [Field K] [Finite K] (n m : ℕ) :
    (infiniteMixedTheory K n m).IsComplete := by
  obtain ⟨M, _, -, hM⟩ := exists_infinite_mixedModel K n m
  obtain ⟨_, -⟩ := model_infiniteMixedTheory_iff.1 hM
  exact isSpaceTheory_infiniteMixedTheory.isComplete (Theory.Model.isSatisfiable M)

/-- The theory has **quantifier elimination**. -/
theorem hasQuantifierElimination_infiniteMixedTheory (K : Type) [Field K] [Finite K] (n m : ℕ) :
    Theory.HasQuantifierElimination.{0} (infiniteMixedTheory K n m) := by
  refine (Theory.hasQuantifierElimination_iff_finite_isQFEquivalent _).2 fun {α} _ φ =>
    (Theory.isQFEquivalent_iff_realize_iff_of_embeddings φ).2 fun {M N A} _ _ _ hM hN _ _ f g a =>
      ?_
  obtain ⟨_, _, F, hF⟩ := model_infiniteMixedTheory_iff.1 hM
  obtain ⟨_, _, H, hH⟩ := model_infiniteMixedTheory_iff.1 hN
  have := Fintype.ofFinite α
  exact (isSpaceTheory_infiniteMixedTheory.sameType_iff hF hH).2
    ((sameAtomic_iff_mixedIsometric hF.1 hH.1).1 (.of_embeddings f g a)) φ

/-! ### Finite spaces -/

/-- **Large finite spaces.** If `n = 0`, or if `n = 1` and `m = 0`, then there are finite spaces
with (S) with arbitrarily many elements. -/
theorem exists_finite_mixedForms (h : n = 0 ∨ n = 1 ∧ m = 0) (k : ℕ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module K V)
      (F : MixedForms K (Fin n) (Fin m) V),
      Finite V ∧ Nontrivial V ∧ (k : Cardinal) ≤ #V ∧ F.Separates := by
  classical
  let W := Fin (k + 1) → K
  have hW {V : Type} (e : W → V) (he : Function.Injective e) : (k : Cardinal) ≤ #V := by
    refine le_trans ?_ (Cardinal.mk_le_of_injective he)
    rw [← Nat.cast_card, Nat.cast_le]
    have h₁ : k + 1 < Nat.card K ^ (k + 1) := Nat.lt_pow_self Finite.one_lt_card
    have h₂ : Nat.card W = Nat.card K ^ (k + 1) := by simp [W, Nat.card_fun]
    omega
  rcases h with rfl | ⟨rfl, rfl⟩
  · -- coordinates as functionals
    let F : MixedForms K (Fin 0) (Fin m) ((Fin m → K) × W) :=
      ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun j => LinearMap.proj j ∘ₗ LinearMap.fst _ _ _⟩
    refine ⟨_, inferInstance, inferInstance, F, inferInstance, inferInstance,
      hW (fun w => (0, w)) fun w w' h => (Prod.ext_iff.1 h).2, fun a l hal => ?_⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (hal.resolve_left fun ha => ha (Subsingleton.elim _ _))
    exact ⟨(Pi.single j 1, 0), by simpa [F, Pi.single_apply] using hj⟩
  · -- the alternating form on the sum of the dual space and the space
    let b : LinearMap.BilinForm K (Module.Dual K W × W) :=
      LinearMap.compl₁₂ LinearMap.id (LinearMap.fst _ _ _) (LinearMap.snd _ _ _)
    have hb (x y : Module.Dual K W × W) : (b - b.flip) x y = x.1 y.2 - y.1 x.2 := rfl
    let F : MixedForms K (Fin 1) (Fin 0) (Module.Dual K W × W) :=
      ⟨⟨fun _ => b - b.flip, fun _ x => by rw [hb, sub_self]⟩, fun j => j.elim0⟩
    have : Finite (Module.Dual K W) := Module.finite_of_finite K
    refine ⟨_, inferInstance, inferInstance, F, inferInstance, inferInstance,
      hW (fun w => (0, w)) fun w w' h => (Prod.ext_iff.1 h).2, fun a l hal => ?_⟩
    have ha : a 0 ≠ 0 := fun h0 => hal.elim (fun ha => ha (funext fun i => by
      rw [Subsingleton.elim i 0, h0]; rfl)) fun hl => hl (Subsingleton.elim _ _)
    suffices ∃ x, (b - b.flip) x (a 0) ≠ 0 by simpa [F] using this
    simp only [hb]
    by_contra! h0
    refine ha (Prod.ext (LinearMap.ext fun x => ?_) ?_)
    · simpa using h0 (0, x)
    · exact (Module.forall_dual_apply_eq_zero_iff K _).1 fun f => by simpa using h0 (f, 0)

/-! ### Finite axiomatizability -/

/-- **Finite models.** Let `n = 0`, or `n = 1` and `m = 0`. Every finite set of sentences that are
true in all models of the theory of the infinite spaces has a finite model. -/
theorem exists_finite_model (h : n = 0 ∨ n = 1 ∧ m = 0) {T' : (mixedLang K n m).Theory}
    (hT' : T'.Finite) (hT : ∀ φ ∈ T', infiniteMixedTheory K n m ⊨ᵇ φ) :
    ∃ (M : Type) (_ : (mixedLang K n m).Structure M), Finite M ∧ Nonempty M ∧ M ⊨ T' := by
  classical
  -- by compactness finitely many axioms are enough
  choose! T₀ h₁ h₂ using fun φ hφ => Theory.models_iff_finset_models.1 (hT φ hφ)
  -- every axiom is true in all spaces with (S) that have enough elements
  have hk : ∀ ψ ∈ infiniteMixedTheory K n m, ∃ k : ℕ, ∀ (M : Type) [(mixedLang K n m).Structure M],
      M ⊨ mixedTheory K n m → (k : Cardinal) ≤ #M → M ⊨ ψ := by
    rintro ψ (hψ | ⟨k, rfl⟩)
    · exact ⟨0, fun M _ hM _ => (Theory.model_iff _).1 hM ψ hψ⟩
    · exact ⟨k, fun M _ _ hk => (Sentence.realize_cardGe _ k).2 hk⟩
  choose! k hk using hk
  obtain ⟨V, _, _, F, _, _, hV, hF⟩ :=
    exists_finite_mixedForms (K := K) h ((hT'.toFinset.biUnion T₀).sup k)
  let _ := mixedStructure F
  refine ⟨V, inferInstance, inferInstance, ⟨0⟩, (Theory.model_iff _).2 fun φ hφ => ?_⟩
  have : V ⊨ (T₀ φ : (mixedLang K n m).Theory) := (Theory.model_iff _).2 fun ψ hψ =>
    hk ψ (h₁ φ hφ hψ) V (model_mixedStructure hF) (le_trans (Nat.cast_le.2 (Finset.le_sup
      (f := k) (Finset.mem_biUnion.2 ⟨φ, hT'.mem_toFinset.2 hφ, hψ⟩))) hV)
  exact (h₂ φ hφ).realize_sentence V

/-- **One axiom is enough** if `n ≥ 2`, or if `n = 1` and `m ≥ 1`: every space `V ≠ 0` with (S) is
infinite, and so the axiom for the spaces with (S) has the same consequences as the theory of the
infinite spaces. -/
theorem mixedTheory_models_iff (h : 2 ≤ n ∨ n = 1 ∧ 1 ≤ m) (ψ : (mixedLang K n m).Sentence) :
    mixedTheory K n m ⊨ᵇ ψ ↔ infiniteMixedTheory K n m ⊨ᵇ ψ := by
  refine ⟨fun hψ => ?_, fun hψ => ?_⟩ <;> refine Theory.models_sentence_iff.2 fun M => ?_
  · have : M ⊨ mixedTheory K n m := M.is_model.mono Set.subset_union_left
    exact hψ.realize_sentence M
  · obtain ⟨_, _, F, hF, _, hS⟩ := model_mixedTheory_iff.1 M.is_model
    have : M ⊨ infiniteMixedTheory K n m :=
      model_infiniteMixedTheory_iff.2 ⟨_, _, F, hF, hS, hS.infinite_of_le h⟩
    exact hψ.realize_sentence M

/-- **Which theories are finitely axiomatizable.** The theory of the infinite spaces with `n` forms
and `m` functionals that satisfy (S) consists of the consequences of finitely many sentences if and
only if `n ≥ 2`, or `n = 1` and `m ≥ 1`. -/
theorem finitelyAxiomatizable_iff (K : Type) [Field K] [Finite K] (n m : ℕ) :
    (∃ T' : (mixedLang K n m).Theory, T'.Finite ∧
      ∀ ψ : (mixedLang K n m).Sentence, T' ⊨ᵇ ψ ↔ infiniteMixedTheory K n m ⊨ᵇ ψ) ↔
        (2 ≤ n ∨ n = 1 ∧ 1 ≤ m) := by
  refine ⟨fun ⟨T', hT', hT⟩ => ?_, fun h =>
    ⟨mixedTheory K n m, Set.finite_singleton _, mixedTheory_models_iff h⟩⟩
  by_contra h
  obtain ⟨M, _, hfin, _, hM⟩ := exists_finite_model (K := K) (n := n) (m := m) (by omega) hT'
    fun φ hφ => (hT φ).1 (Theory.models_sentence_of_mem hφ)
  -- the finite model satisfies all sentences that say that there are many elements
  refine not_infinite_iff_finite.2 hfin ((model_infiniteTheory_iff (mixedLang K n m)).1
    ((Theory.model_iff _).2 fun ψ hψ => ?_))
  exact ((hT ψ).2 (Theory.models_sentence_of_mem (.inr hψ))).realize_sentence M

/-- **Theorem.** Let `K` be a finite field and let `n` and `m` be natural numbers. Let `T` be the
theory of all infinite vector spaces over `K` with `n` alternating bilinear forms and `m` linear
functionals that satisfy (S), in a finite language. The language has symbols for `0`, `+` and the
multiplication by the elements of `K`, and for the conditions `Bᵢ(x, y) = c` and `fⱼ(x) = c`.

1. It is complete and countably categorical, it has a countable model, and it has quantifier
   elimination.
2. It is supersimple, and it does not have the strict order property. The type of a single element
   `a` over a set `C` has SU-rank at most `1`, and it has SU-rank `0` if and only if `a` is
   algebraic over `C`. The theory is one-based: for all sets `A` and `B` in a model, the type of a
   finite tuple from `acl A` over `acl B` does not fork over `acl A ∩ acl B`. (In the usual
   definition the intersection of the algebraic closures in `M^eq` takes the place of
   `acl A ∩ acl B`. This statement is stronger.)
3. If `n ≥ 2`, or if `n = 1` and `m ≥ 1`, then it is finitely axiomatizable: it consists of the
   consequences of the single axiom `P0128.mixedAxiom K n m`, which does not say that the space is
   infinite. In these cases `T` is not pseudofinite, because all models of this axiom are infinite
   (`P0128.properties_mixedTheory`).
4. If `n = 0`, or if `n = 1` and `m = 0`, then `T` is pseudofinite, that is, every sentence that is
   true in all models of `T` is true in some finite structure, and `T` is not finitely
   axiomatizable. -/
theorem properties_infiniteMixedTheory (K : Type) [Field K] [Finite K] (n m : ℕ) :
    -- 1.
    (infiniteMixedTheory K n m).IsComplete ∧
    Cardinal.aleph0.{0}.Categorical (infiniteMixedTheory K n m) ∧
    (∃ (M : Type) (_ : (mixedLang K n m).Structure M), Countable M ∧
      M ⊨ infiniteMixedTheory K n m) ∧
    Theory.HasQuantifierElimination.{0} (infiniteMixedTheory K n m) ∧
    -- 2.
    (infiniteMixedTheory K n m).IsSupersimple ∧ (infiniteMixedTheory K n m).IsNSOP ∧
    (∀ (M : Type) [(mixedLang K n m).Structure M], M ⊨ infiniteMixedTheory K n m →
      ∀ (a : M) (C : Set M), ¬ (mixedLang K n m).SURankGE 2 (fun _ : Fin 1 => a) C ∧
        ((mixedLang K n m).SURankGE 1 (fun _ : Fin 1 => a) C ↔ a ∉ (mixedLang K n m).acl M C)) ∧
    (∀ (M : Type) [(mixedLang K n m).Structure M], M ⊨ infiniteMixedTheory K n m →
      ∀ (A B : Set M) (k : ℕ) (a : Fin k → M), (∀ i, a i ∈ (mixedLang K n m).acl M A) →
        ¬ (mixedLang K n m).TypeForks a ((mixedLang K n m).acl M B)
          ((mixedLang K n m).acl M A ∩ (mixedLang K n m).acl M B)) ∧
    -- 3.
    (2 ≤ n ∨ n = 1 ∧ 1 ≤ m → ∀ ψ : (mixedLang K n m).Sentence,
      ({mixedAxiom K n m} : (mixedLang K n m).Theory) ⊨ᵇ ψ ↔ infiniteMixedTheory K n m ⊨ᵇ ψ) ∧
    -- 4.
    (n = 0 ∨ n = 1 ∧ m = 0 →
      (∀ ψ : (mixedLang K n m).Sentence, infiniteMixedTheory K n m ⊨ᵇ ψ →
        ∃ (M : Type) (_ : (mixedLang K n m).Structure M), Finite M ∧ Nonempty M ∧ M ⊨ ψ) ∧
      ¬ ∃ T' : (mixedLang K n m).Theory, T'.Finite ∧
        ∀ ψ : (mixedLang K n m).Sentence, T' ⊨ᵇ ψ ↔ infiniteMixedTheory K n m ⊨ᵇ ψ) := by
  have hT := isSpaceTheory_infiniteMixedTheory.{0} (K := K) (n := n) (m := m)
  have hne {M : Type} [(mixedLang K n m).Structure M] (hM : M ⊨ infiniteMixedTheory K n m) :
      Nonempty M := by
    obtain ⟨_, -⟩ := model_infiniteMixedTheory_iff.1 hM
    exact ⟨0⟩
  refine ⟨isComplete_infiniteMixedTheory K n m, hT.categorical, exists_infinite_mixedModel K n m,
    hasQuantifierElimination_infiniteMixedTheory K n m, hT.isSupersimple, hT.isSimple.isNSOP,
    fun M _ hM a C => ?_, fun M _ hM A B k a ha => ?_, mixedTheory_models_iff, fun h =>
      ⟨fun ψ hψ => ?_, fun hfin => ?_⟩⟩
  · have := hne hM
    exact ⟨hT.not_suRankGE_two hM _ C, hT.suRankGE_one_iff hM a C⟩
  · have := hne hM
    exact hT.not_typeForks_inter hM A B a ha
  · obtain ⟨M, _, h₁, h₂, hM⟩ := exists_finite_model h (Set.finite_singleton ψ) (by simpa using hψ)
    exact ⟨M, _, h₁, h₂, Theory.model_singleton_iff.1 hM⟩
  · have := (finitelyAxiomatizable_iff K n m).1 hfin
    omega

end P0128
