module

public import Mathlib.Data.Set.Finite.Lemmas
public import Formalized.Common.ExistentialFormula
public import Formalized.P0079.ActionExtension
public import Formalized.P0079.ActionSolve
public import Formalized.P0079.Presentation
public import Formalized.Vendor.TauCeti.ModelTheory.ModelCompleteness.Companion

/-!
# P0079: the model companion of the theory of symplectic spaces with an action of a group

Let `G` be a group, and let `T` be a theory whose models are the infinite nondegenerate spaces with
an action of `G` by isometries (`P0079.Presentation`). The theory `S` (`Presentation.companion`)
consists of the axioms of `T` and of the two schemes (D) and (O) from `Formalized.P0079.Action`.
This file shows that `S` is a model companion of `T`, that `S` is complete, and that `S` is not
stable. No assumption is made on the group `G`.

* **The schemes are first-order.** Every instance of (D) and (O) is expressed by one sentence in all
  models of `T` (`Presentation.exists_sentence_instanceD`,
  `Presentation.exists_sentence_instanceO`). The theory `S` has these sentences as axioms, and its
  models are exactly the infinite nondegenerate spaces that satisfy (D) and (O)
  (`Presentation.model_companion_iff`).
* **Existential formulas and patterns.** If an existential formula is true for a tuple `v` of a
  nondegenerate space, then this is explained by a finite pattern: there are a pattern `π(x, z)` and
  a tuple `z` with `π(v, z)`, and the formula is true for every tuple `v'` of every space for which
  there is a tuple `z'` with `π(v', z')` (`Signature.exists_pattern_of_isExistential`). That a
  linear expression does not vanish is expressed by a vector that has the value `1` with it.
* **`S` is model complete** (`Presentation.isModelComplete_companion`). By Robinson's test we have
  to show that an existential formula with parameters in a model `V` of `S` that holds in an
  extension `W` holds in `V`. By the preceding remark this is true because every finite pattern with
  parameters in `V` that is realized in `W` is realized in `V` (`FormAction.exists_satisfies`).
* **Every model of `T` embeds into a model of `S`** (`Presentation.exists_embedding_companion`).
  This is `FormAction.exists_extension`.
* **`S` is complete** (`Presentation.isComplete_companion`), because two models embed into their
  orthogonal sum.
* **`S` is not stable** (`Presentation.not_isStable_companion`), because the formula `B x y = 1` has
  the independence property.
-/

@[expose] public noncomputable section

namespace P0079

open FirstOrder Language Structure MonoidAlgebra FormAction

variable {G : Type} [Group G] {L : Language.{0, 0}}

/-! ### Existential formulas and patterns -/

namespace Signature

variable (𝒮 : Signature G L) {α : Type} [Fintype α] {V : Type} [AddCommGroup V] [Module k V]
  [L.Structure V] {F : FormAction G V}

private theorem exists_form_default (t : L.Term (α ⊕ Fin 0)) : ∃ ℓ : α → k[G],
    ∀ {V : Type} [AddCommGroup V] [Module k V] [L.Structure V] {F : FormAction G V},
      𝒮.Represents F → ∀ v : α → V, t.realize (Sum.elim v default) = F.form ℓ v := by
  obtain ⟨ℓ, hℓ⟩ := 𝒮.exists_form t
  refine ⟨fun a => ℓ (Sum.inl a), fun {V} _ _ _ F hF v => ?_⟩
  rw [hℓ hF, form_sum]
  exact add_eq_left.2 (Finset.sum_of_isEmpty _)

private theorem form_elim_zero {κ : Type} [Fintype κ] (ℓ : α → k[G]) (v : α → V) (z : κ → V) :
    F.form (Sum.elim ℓ 0) (Sum.elim v z) = F.form ℓ v :=
  (F.form_sum _ _).trans (add_eq_left.2 (F.zero_form z))

/-- The truth value of a quantifier-free formula at a tuple `v` of a nondegenerate space is decided
by a finite pattern `π(x, z)` for which there is a tuple `z` with `π(v, z)`. -/
theorem exists_pattern_of_isQF {φ : L.Formula α} (hφ : φ.IsQF) (hF : 𝒮.Represents F)
    (hF' : F.Nondegenerate) (v : α → V) :
    ∃ (κ : Type) (_ : Fintype κ) (π : FormAction.Pattern G (α ⊕ κ)) (z : κ → V),
      F.Satisfies π (Sum.elim v z) ∧
        ∀ {W : Type} [AddCommGroup W] [Module k W] [L.Structure W] {H : FormAction G W},
          𝒮.Represents H → ∀ (w : α → W) (z' : κ → W), H.Satisfies π (Sum.elim w z') →
            (φ.Realize w ↔ φ.Realize v) := by
  classical
  induction hφ with
  | falsum =>
    exact ⟨Empty, inferInstance, ⟨∅, ∅, Set.finite_empty, Set.finite_empty⟩, Empty.elim,
      ⟨fun _ h => h.elim, fun _ h => h.elim⟩, fun _ _ _ _ => Iff.rfl⟩
  | of_isAtomic hφ =>
    cases hφ with
    | equal t₁ t₂ =>
      obtain ⟨ℓ, hℓ⟩ := 𝒮.exists_form_default t₁
      obtain ⟨m, hm⟩ := 𝒮.exists_form_default t₂
      -- the equation says that `(ℓ + m)(x) = 0`
      have key : ∀ {W : Type} [AddCommGroup W] [Module k W] [L.Structure W] {H : FormAction G W},
          𝒮.Represents H → ∀ w : α → W,
            Formula.Realize (t₁.bdEqual t₂) w ↔ H.form (ℓ + m) w = 0 := by
        intro W _ _ _ H hH w
        rw [Formula.Realize, BoundedFormula.realize_bdEqual, hℓ hH, hm hH, add_form,
          add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]
      by_cases h : F.form (ℓ + m) v = 0
      · refine ⟨Empty, inferInstance,
          ⟨{Sum.elim (ℓ + m) 0}, ∅, Set.finite_singleton _, Set.finite_empty⟩, Empty.elim,
          ⟨?_, fun _ h => h.elim⟩, fun {W} _ _ _ H hH w z' hw => ?_⟩
        · rintro _ rfl
          rw [form_elim_zero, h]
        · have := hw.1 _ rfl
          rw [form_elim_zero] at this
          exact iff_of_true ((key hH w).2 this) ((key hF v).2 h)
      · obtain ⟨c, hc⟩ := hF' _ h
        refine ⟨Unit, inferInstance, ⟨∅, {(Sum.elim (ℓ + m) 0, Pi.single (Sum.inr ()) 1, 1)},
          Set.finite_empty, Set.finite_singleton _⟩, fun _ => c, ⟨fun _ h => h.elim, ?_⟩,
          fun {W} _ _ _ H hH w z' hw => ?_⟩
        · rintro _ rfl
          rw [form_elim_zero, form_single]
          exact hc
        · have := hw.2 _ rfl
          rw [form_elim_zero] at this
          refine iff_of_false (fun h' => ?_) (fun h' => h ((key hF v).1 h'))
          rw [(key hH w).1 h', map_zero, LinearMap.zero_apply] at this
          exact zero_ne_one this
    | rel r ts =>
      revert ts
      refine 𝒮.relation_cases (P := fun n r => ∀ ts : Fin n → L.Term (α ⊕ Fin 0),
        ∃ (κ : Type) (_ : Fintype κ) (π : FormAction.Pattern G (α ⊕ κ)) (z : κ → V),
          F.Satisfies π (Sum.elim v z) ∧
            ∀ {W : Type} [AddCommGroup W] [Module k W] [L.Structure W] {H : FormAction G W},
              𝒮.Represents H → ∀ (w : α → W) (z' : κ → W), H.Satisfies π (Sum.elim w z') →
                (Formula.Realize (r.boundedFormula ts) w ↔
                  Formula.Realize (r.boundedFormula ts) v)) ?_ _ r
      intro ts
      obtain ⟨ℓ, hℓ⟩ := 𝒮.exists_form_default (ts 0)
      obtain ⟨m, hm⟩ := 𝒮.exists_form_default (ts 1)
      have key : ∀ {W : Type} [AddCommGroup W] [Module k W] [L.Structure W] {H : FormAction G W},
          𝒮.Represents H → ∀ w : α → W,
            Formula.Realize (𝒮.one.boundedFormula ts) w ↔ H.B (H.form ℓ w) (H.form m w) = 1 := by
        intro W _ _ _ H hH w
        rw [Formula.Realize, BoundedFormula.realize_rel, hH.relMap_one, hℓ hH, hm hH]
      refine ⟨Empty, inferInstance,
        ⟨∅, {(Sum.elim ℓ 0, Sum.elim m 0, F.B (F.form ℓ v) (F.form m v))}, Set.finite_empty,
          Set.finite_singleton _⟩, Empty.elim, ⟨fun _ h => h.elim, ?_⟩,
        fun {W} _ _ _ H hH w z' hw => ?_⟩
      · rintro _ rfl
        rw [form_elim_zero, form_elim_zero]
      · have := hw.2 _ rfl
        rw [form_elim_zero, form_elim_zero] at this
        rw [key hH, key hF, this]
  | imp _ _ h₁ h₂ =>
    obtain ⟨κ₁, _, π₁, z₁, hz₁, h₁⟩ := h₁
    obtain ⟨κ₂, _, π₂, z₂, hz₂, h₂⟩ := h₂
    -- the conditions of both patterns together
    refine ⟨κ₁ ⊕ κ₂, inferInstance,
      (π₁.map (Sum.map id Sum.inl)).union (π₂.map (Sum.map id Sum.inr)), Sum.elim z₁ z₂,
      Pattern.satisfies_union_iff.2 ⟨Pattern.satisfies_map_iff.2 ?_,
        Pattern.satisfies_map_iff.2 ?_⟩, fun {W} _ _ _ H hH w z' hw => ?_⟩
    · rwa [Sum.elim_comp_map]
    · rwa [Sum.elim_comp_map]
    · obtain ⟨hw₁, hw₂⟩ := Pattern.satisfies_union_iff.1 hw
      rw [Pattern.satisfies_map_iff, Sum.elim_comp_map] at hw₁ hw₂
      exact imp_congr (h₁ hH _ _ hw₁) (h₂ hH _ _ hw₂)

/-- If an existential formula is true for a tuple `v` of a nondegenerate space, then there are a
finite pattern `π(x, z)` and a tuple `z` with `π(v, z)`, such that the formula is true for every
tuple `w` of every space for which there is a tuple `z'` with `π(w, z')`. -/
theorem exists_pattern_of_isExistential {φ : L.Formula α} (hφ : φ.IsExistential)
    (hF : 𝒮.Represents F) (hF' : F.Nondegenerate) (v : α → V) (h : φ.Realize v) :
    ∃ (κ : Type) (_ : Fintype κ) (π : FormAction.Pattern G (α ⊕ κ)) (z : κ → V),
      F.Satisfies π (Sum.elim v z) ∧
        ∀ {W : Type} [AddCommGroup W] [Module k W] [L.Structure W] {H : FormAction G W},
          𝒮.Represents H → ∀ (w : α → W) (z' : κ → W), H.Satisfies π (Sum.elim w z') →
            φ.Realize w := by
  obtain ⟨m, θ, hθ, hφθ⟩ := hφ.exists_isQF_realize_iff
  obtain ⟨y, hy⟩ := (hφθ V v).1 h
  obtain ⟨κ, _, π, z, hz, hπ⟩ := 𝒮.exists_pattern_of_isQF hθ hF hF' (Sum.elim v y)
  refine ⟨Fin m ⊕ κ, inferInstance, π.map (Equiv.sumAssoc α (Fin m) κ), Sum.elim y z,
    Pattern.satisfies_map_iff.2 ?_, fun {W} _ _ _ H hH w z' hw => ?_⟩
  · convert hz using 1
    ext ((a | i) | j) <;> rfl
  · refine (hφθ W w).2 ⟨fun i => z' (Sum.inl i), (hπ hH _ (fun j => z' (Sum.inr j)) ?_).2 hy⟩
    convert Pattern.satisfies_map_iff.1 hw using 1
    ext ((a | i) | j) <;> rfl

end Signature

namespace Presentation

variable (𝒮 : Presentation G L)

/-! ### The schemes are first-order -/

section Schemes

open Theory

/-- The instance of scheme (D) for the matrix `A`. -/
def _root_.P0079.FormAction.InstanceD {V : Type*} [AddCommGroup V] [Module k V]
    (F : FormAction G V) {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → k[G]) : Prop :=
  ∀ a : ι → V, (∃ x : κ → V, ∀ i, F.form (A i) x = a i) ∨
    ∃ z : ι → V, (∀ j, F.form (fun i => bar (A i j)) z = 0) ∧ ∑ i, F.B (a i) (z i) = 1

/-- The instance of scheme (O) for the pattern `π` and the finite sets that are given by a list of
`q` vectors. -/
def _root_.P0079.FormAction.InstanceO {V : Type*} [AddCommGroup V] [Module k V]
    (F : FormAction G V) {κ : Type} [Fintype κ] (π : FormAction.Pattern G κ) (q : ℕ) : Prop :=
  ∀ c : Fin q → V, ∃ u : κ → V, F.Satisfies π u ∧ ∀ i j, F.B (u j) (c i) = 0

theorem _root_.P0079.FormAction.schemeO_iff {V : Type*} [AddCommGroup V] [Module k V]
    (F : FormAction G V) : F.SchemeO ↔ ∀ (κ : Type) [Fintype κ] (π : FormAction.Pattern G κ),
      π.Realizable → ∀ q, F.InstanceO π q := by
  refine ⟨fun h κ _ π hπ q c => ?_, fun h κ _ π hπ C hC => ?_⟩
  · obtain ⟨u, hu, hu'⟩ := h κ π hπ _ (Set.finite_range c)
    exact ⟨u, hu, fun i j => hu' _ ⟨i, rfl⟩ j⟩
  · obtain ⟨n, c, -, rfl⟩ := hC.fin_param
    obtain ⟨u, hu, hu'⟩ := h κ π hπ n c
    exact ⟨u, hu, Set.forall_mem_range.2 hu'⟩

/-- Every instance of scheme (D) is expressed by one sentence in all models of `T`. -/
theorem exists_sentence_instanceD {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → k[G]) :
    ∃ φ : L.Sentence, ∀ M : 𝒮.Model, M ⊨ φ ↔ (action M).InstanceD A := by
  -- the equations of the system
  have h₁ : 𝒮.T.UniformlyDefinable fun (M : 𝒮.Model) (v : (Empty ⊕ ι) ⊕ κ → M) =>
      ∀ i, (action M).form (A i) (fun j => v (Sum.inr j)) = v (Sum.inl (Sum.inr i)) :=
    UniformlyDefinable.forall_finite fun i =>
      (definableFun_form (A i) fun j => UniformlyDefinableFun.var _ (Sum.inr j)).eq
        (UniformlyDefinableFun.var _ _)
  -- the refutation
  have h₂ : 𝒮.T.UniformlyDefinable fun (M : 𝒮.Model) (v : (Empty ⊕ ι) ⊕ ι → M) =>
      (∀ j, (action M).form (fun i => bar (A i j)) (fun i => v (Sum.inr i)) = 0) ∧
        ∑ i, (action M).B (v (Sum.inl (Sum.inr i))) (v (Sum.inr i)) = 1 :=
    (UniformlyDefinable.forall_finite fun j =>
      (definableFun_form (fun i => bar (A i j)) fun i =>
        UniformlyDefinableFun.var _ (Sum.inr i)).eq definableFun_zero).and
      (definable_sum_B_eq_one (fun _ => UniformlyDefinableFun.var _ _)
        fun _ => UniformlyDefinableFun.var _ _)
  exact UniformlyDefinable.exists_sentence (UniformlyDefinable.forall_tuple
    ((UniformlyDefinable.exists_tuple h₁).or (UniformlyDefinable.exists_tuple h₂)))

/-- Every instance of scheme (O) is expressed by one sentence in all models of `T`. -/
theorem exists_sentence_instanceO {κ : Type} [Fintype κ] (π : FormAction.Pattern G κ) (q : ℕ) :
    ∃ φ : L.Sentence, ∀ M : 𝒮.Model, M ⊨ φ ↔ (action M).InstanceO π q := by
  -- orthogonality to the given elements
  have h : 𝒮.T.UniformlyDefinable fun (M : 𝒮.Model) (v : (Empty ⊕ Fin q) ⊕ κ → M) =>
      ∀ i j, (action M).B (v (Sum.inr j)) (v (Sum.inl (Sum.inr i))) = 0 :=
    UniformlyDefinable.forall_finite fun i => UniformlyDefinable.forall_finite fun j =>
      definable_B_eq 0 (UniformlyDefinableFun.var _ _) (UniformlyDefinableFun.var _ _)
  exact UniformlyDefinable.exists_sentence (UniformlyDefinable.forall_tuple
    (UniformlyDefinable.exists_tuple
      ((definable_satisfies π fun j => UniformlyDefinableFun.var _ (Sum.inr j)).and h)))

end Schemes

/-! ### The model companion -/

/-- The theory `S`: the axioms of `T`, and all sentences that express, in the models of `T`, an
instance of scheme (D) or an instance of scheme (O) for a realizable pattern. -/
def companion : L.Theory :=
  𝒮.T ∪
    ({φ | ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (A : ι → κ → k[G]),
        ∀ M : 𝒮.Model, M ⊨ φ ↔ (action M).InstanceD A} ∪
      {φ | ∃ (κ : Type) (_ : Fintype κ) (π : FormAction.Pattern G κ) (q : ℕ), π.Realizable ∧
        ∀ M : 𝒮.Model, M ⊨ φ ↔ (action M).InstanceO π q})

theorem T_subset_companion : 𝒮.T ⊆ 𝒮.companion := Set.subset_union_left

variable {𝒮}

theorem model_companion_iff_action (M : 𝒮.Model) :
    M ⊨ 𝒮.companion ↔ (action M).SchemeD ∧ (action M).SchemeO := by
  rw [companion, Theory.model_union_iff, Theory.model_union_iff, and_iff_right M.is_model,
    FormAction.schemeO_iff]
  refine and_congr ⟨fun h ι κ _ _ A => ?_, fun h => ?_⟩ ⟨fun h κ _ π hπ q => ?_, fun h => ?_⟩
  · obtain ⟨φ, hφ⟩ := 𝒮.exists_sentence_instanceD A
    exact (hφ M).1 (h.realize_of_mem φ ⟨ι, κ, _, _, A, hφ⟩)
  · refine (Theory.model_iff _).2 ?_
    rintro φ ⟨ι, κ, _, _, A, hφ⟩
    exact (hφ M).2 (h ι κ A)
  · obtain ⟨φ, hφ⟩ := 𝒮.exists_sentence_instanceO π q
    exact (hφ M).1 (h.realize_of_mem φ ⟨κ, _, π, q, hπ, hφ⟩)
  · refine (Theory.model_iff _).2 ?_
    rintro φ ⟨κ, _, π, q, hπ, hφ⟩
    exact (hφ M).2 (h κ π hπ q)

/-- **The models of `S`** are the infinite nondegenerate spaces with an action of `G` that satisfy
the schemes (D) and (O). -/
theorem model_companion_iff {M : Type} [L.Structure M] : M ⊨ 𝒮.companion ↔
    ∃ (_ : AddCommGroup M) (_ : Module k M) (F : FormAction G M), 𝒮.Represents F ∧
      F.Nondegenerate ∧ Infinite M ∧ F.SchemeD ∧ F.SchemeO := by
  constructor
  · intro h
    have hM : M ⊨ 𝒮.T := h.mono 𝒮.T_subset_companion
    have : Nonempty M := by
      obtain ⟨_, -⟩ := 𝒮.model_iff.1 hM
      exact ⟨0⟩
    have key (N : 𝒮.Model) (h : N ⊨ 𝒮.companion) :
        ∃ (_ : AddCommGroup N) (_ : Module k N) (F : FormAction G N), 𝒮.Represents F ∧
          F.Nondegenerate ∧ Infinite N ∧ F.SchemeD ∧ F.SchemeO :=
      ⟨_, _, action N, represents_action N, nondegenerate_action N, inferInstance,
        (model_companion_iff_action N).1 h⟩
    exact key (.of _ M) h
  · rintro ⟨_, _, F, hF, hF', hinf, hD, hO⟩
    have hM : M ⊨ 𝒮.T := 𝒮.model_iff.2 ⟨_, _, F, hF, hF', hinf⟩
    let N : 𝒮.Model := .of _ M
    exact (model_companion_iff_action N).2 <|
      hF.unique (fun F => F.SchemeD ∧ F.SchemeO) ⟨hD, hO⟩ _ _ _ (represents_action N)

variable (𝒮)

/-- The theory `S` is **model complete**. -/
theorem isModelComplete_companion : 𝒮.companion.IsModelComplete := by
  refine (Theory.isModelComplete_tfae.out 1 2).2 ?_
  intro M N _ _ hM hN _ _ e n φ hφ x h
  obtain ⟨_, _, F, hF, -, -, hD, hO⟩ := model_companion_iff.1 hM
  obtain ⟨_, _, H, hH, hH', -⟩ := model_companion_iff.1 hN
  obtain ⟨f, hfe, hf⟩ := hF.exists_isEmbedding hH e
  rw [← hfe] at h
  -- the formula is explained by a pattern in `N`; this pattern is realized in `M`
  obtain ⟨κ, _, π, z, hz, hπ⟩ := 𝒮.exists_pattern_of_isExistential hφ hH hH' _ h
  obtain ⟨z', hz'⟩ := exists_satisfies hf hD hO π x z hz
  exact hπ hF x z' hz'

/-- Every space with an alternating form, which may be degenerate, and an action of `G` embeds into
a model of `S`. -/
theorem _root_.P0079.Signature.Represents.exists_embedding {V : Type} [AddCommGroup V] [Module k V]
    [L.Structure V] {F : FormAction G V} (hF : 𝒮.Represents F) :
    ∃ N : Theory.ModelType.{0, 0, 0} 𝒮.companion, Nonempty (V ↪[L] N) := by
  obtain ⟨W, _, _, H, f, hf, hH, hinf, hD, hO, -⟩ := FormAction.exists_extension F
  obtain ⟨_, hH'⟩ := 𝒮.exists_represents H
  have hW : W ⊨ 𝒮.companion := model_companion_iff.2 ⟨_, _, H, hH', hH, hinf, hD, hO⟩
  have e : V ↪[L] W := hF.toEmbedding hH' hf
  exact ⟨.of _ W, ⟨e⟩⟩

/-- Every model of `T` embeds into a model of `S`. -/
theorem exists_embedding_companion (M : 𝒮.Model) :
    ∃ N : Theory.ModelType.{0, 0, 0} 𝒮.companion, Nonempty (M ↪[L] N) :=
  Signature.Represents.exists_embedding 𝒮 (represents_action M)

/-- **The theory `S` is a model companion of `T`.** -/
theorem isModelCompanion_companion : 𝒮.companion.IsModelCompanion 𝒮.T where
  isModelComplete := 𝒮.isModelComplete_companion
  exists_embedding_companion := 𝒮.exists_embedding_companion
  exists_embedding_original M :=
    have : M ⊨ 𝒮.T := M.is_model.mono 𝒮.T_subset_companion
    ⟨.of _ M, ⟨.refl _ _⟩⟩

/-- The theory `S` is **complete**; in particular, it is satisfiable. Two models of `S` embed into
their orthogonal sum and hence into a third model of `S`, and all embeddings between models of `S`
are elementary. -/
theorem isComplete_companion : 𝒮.companion.IsComplete := by
  refine Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.2 ⟨?_, fun M N => ?_⟩
  · let F : FormAction G Unit :=
      ⟨0, Representation.trivial k G Unit, fun _ => rfl, fun _ _ _ => rfl⟩
    obtain ⟨_, hF⟩ := 𝒮.exists_represents F
    obtain ⟨N, -⟩ := Signature.Represents.exists_embedding 𝒮 hF
    exact Theory.Model.isSatisfiable N
  · obtain ⟨_, _, F, hF, -⟩ := model_companion_iff.1 M.is_model
    obtain ⟨_, _, H, hH, -⟩ := model_companion_iff.1 N.is_model
    obtain ⟨_, hFH⟩ := 𝒮.exists_represents (F.prod H)
    obtain ⟨K, ⟨e⟩⟩ := Signature.Represents.exists_embedding 𝒮 hFH
    have h := 𝒮.isModelComplete_companion
    exact (h.toElementaryEmbedding
      (e.comp (hF.toEmbedding hFH (isEmbedding_inl F H)))).elementarilyEquivalent.trans
      (h.toElementaryEmbedding
        (e.comp (hH.toEmbedding hFH (isEmbedding_inr F H)))).elementarilyEquivalent.symm

/-! ### The formula `B x y = 1` -/

/-- The formula `B x y = 1`. -/
def _root_.P0079.Signature.oneFormula (𝒮 : Signature G L) : L.Formula (Fin 1 ⊕ Fin 1) :=
  𝒮.one.formula fun i => .var (![Sum.inl 0, Sum.inr 0] i)

theorem _root_.P0079.Signature.Represents.realize_oneFormula {𝒮 : Signature G L} {V : Type*}
    [AddCommGroup V] [Module k V] [L.Structure V] {F : FormAction G V} (h : 𝒮.Represents F)
    (x y : Fin 1 → V) : 𝒮.oneFormula.Realize (Sum.elim x y) ↔ F.B (x 0) (y 0) = 1 :=
  Formula.realize_rel.trans (h.relMap_one _)

/-- The formula `B x y = 1` has the **independence property** in `S`. -/
theorem hasIndependenceProperty_oneFormula :
    𝒮.companion.HasIndependenceProperty 𝒮.oneFormula := by
  classical
  intro n
  obtain ⟨M⟩ := 𝒮.isComplete_companion.1
  obtain ⟨_, _, F, hF, -, -, -, hO⟩ := model_companion_iff.1 M.is_model
  obtain ⟨u, hu, -⟩ := hO _ _ (realizable_shattering (Fin n)) ∅ Set.finite_empty
  refine ⟨M, inferInstance, inferInstance, inferInstance, fun i _ => u (Sum.inl i), fun I =>
    ⟨fun _ => u (Sum.inr I), fun i => ?_⟩⟩
  rw [hF.realize_oneFormula, F.B_comm]
  exact satisfies_shattering_iff.1 hu i I

theorem not_isNIP_companion : ¬ 𝒮.companion.IsNIP := fun h =>
  h 1 1 𝒮.oneFormula 𝒮.hasIndependenceProperty_oneFormula

/-- The theory `S` is **not stable**. -/
theorem not_isStable_companion : ¬ 𝒮.companion.IsStable := fun h =>
  𝒮.not_isNIP_companion h.isNIP

end Presentation

end P0079
