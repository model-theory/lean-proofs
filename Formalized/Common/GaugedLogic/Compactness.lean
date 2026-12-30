module

public import Formalized.Common.GaugedLogic.Ultraproduct

/-!
# Unbounded continuous logic: compactness and elementary embeddings into ultraproducts

See `Formalized.Common.GaugedLogic.Basic` for the logic and for the source [BDHS].

## Main definitions

* `GaugedLogic.commonTheory 𝒞`: the set of all sentences whose value is `0` in all elements of the
  class `𝒞` of structures.
* `GaugedLogic.Formula.near r ε ψ`: the formula `sup_y f(ht y) · (1 - |ψ(x, y)| / ε)`, where `f` is
  the cut-off between `r` and `r + ε`. If its value at `x` is positive, then there is `y` of gauge
  less than `r + ε` with `|ψ(x, y)| < ε`; if there is `y` of gauge at most `r` with `ψ(x, y) = 0`,
  then its value at `x` is at least `1`.

## Main results

* `GaugedLogic.exists_ultraproduct_realize`: the compactness theorem [BDHS, Corollary 11.14], in the
  form that conditions in arbitrarily many variables, with bounds for the gauges of the variables,
  that are finitely satisfiable up to every `ε > 0` in a class of structures are satisfied in an
  ultraproduct of structures in the class. `GaugedLogic.exists_models_of_finite` is the special case
  of theories.
* `GaugedLogic.exists_isElementary_ultraproduct`: a model of the common theory of a class `𝒞` has an
  elementary embedding into an ultraproduct of elements of `𝒞`.
* `GaugedLogic.Emb.IsElementary.exists_ultrapower`: if `f : M → N` is an elementary embedding, then
  there is an elementary embedding of `N` into an ultrapower of `M` over `M`.
-/

@[expose] public section

open FirstOrder Filter Topology
open scoped CompactlySupported

universe u v w w' w''

namespace GaugedLogic

variable {L : Language.{u, v}} {Δ : Moduli L}

/-! ### Compactness -/

/-- The compactness theorem for a family of assignments. Let `a j` be assignments of the variables
in `V` in structures `S j`, let `Γ` be a set of formulas and let `R` be bounds for the gauges. If
for every finite part of `Γ`, every finite set of variables and every `ε > 0` there is an index `j`
such that the assignment `a j` satisfies the conditions and the bounds up to `ε`, then there are an
ultrafilter `D` on a set `I` and indices `k i` for `i ∈ I` such that the assignment in the
ultraproduct of the structures `S (k i)` that is represented by the assignments `a (k i)` satisfies
all conditions and bounds. -/
theorem exists_ultraproduct_of_assignments {J : Type*} (S : J → Str.{u, v, w} Δ)
    [∀ j, Nonempty (S j)] {V : Type w'} (a : ∀ j, V → S j) (Γ : Set (Formula L V)) (R : V → ℝ)
    (h : ∀ (Φ : Finset (Formula L V)) (U : Finset V) (ε : ℝ), ↑Φ ⊆ Γ → 0 < ε →
      ∃ j, (∀ x ∈ U, gauge L (a j x) ≤ R x + ε) ∧ ∀ φ ∈ Φ, |φ.value (a j)| ≤ ε) :
    ∃ (I : Type (max u v w')) (D : Ultrafilter I) (k : I → J)
      (b : V → BddSeq (fun i => S (k i)) D), (∀ x i, (b x).eval i = a (k i) x) ∧
        (∀ x, gauge L (Ultraproduct.mk (b x)) ≤ R x) ∧
          ∀ φ ∈ Γ, φ.value (fun x => Ultraproduct.mk (b x)) = 0 := by
  classical
  have h' (i : Finset Γ × Finset V × ℕ) : ∃ j,
      (∀ x ∈ i.2.1, gauge L (a j x) ≤ R x + 1 / (i.2.2 + 1 : ℝ)) ∧
        ∀ φ ∈ i.1, |φ.1.value (a j)| ≤ 1 / (i.2.2 + 1 : ℝ) := by
    obtain ⟨j, hj, hj'⟩ := h (i.1.map (.subtype _)) i.2.1 (1 / (i.2.2 + 1 : ℝ))
      (fun φ hφ => by
        obtain ⟨ψ, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hφ)
        exact ψ.2) Nat.one_div_pos_of_nat
    exact ⟨j, hj, fun φ hφ => hj' _ (Finset.mem_map_of_mem _ hφ)⟩
  choose k hk hk' using h'
  let D : Ultrafilter (Finset Γ × Finset V × ℕ) := Ultrafilter.of atTop
  have hD : (D : Filter (Finset Γ × Finset V × ℕ)) ≤ atTop := Ultrafilter.of_le _
  have hn : Tendsto (fun i : Finset Γ × Finset V × ℕ => i.2.2) atTop atTop :=
    Monotone.tendsto_atTop_atTop (fun _ _ h => h.2.2) fun n => ⟨(∅, ∅, n), le_rfl⟩
  have lim : Tendsto (fun i : Finset Γ × Finset V × ℕ => 1 / (i.2.2 + 1 : ℝ)) D (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (hn.mono_left hD)
  have hV (x : V) : ∀ᶠ i in (D : Filter (Finset Γ × Finset V × ℕ)), x ∈ i.2.1 :=
    hD ((eventually_ge_atTop (∅, {x}, 0)).mono fun i hi => hi.2.1 (Finset.mem_singleton_self x))
  have hΓ (φ : Γ) : ∀ᶠ i in (D : Filter (Finset Γ × Finset V × ℕ)), φ ∈ i.1 :=
    hD ((eventually_ge_atTop ({φ}, ∅, 0)).mono fun i hi => hi.1 (Finset.mem_singleton_self φ))
  let b : V → BddSeq (fun i => S (k i)) D := fun x => ⟨fun i => a (k i) x, R x + 1, by
    filter_upwards [hV x] with i hi
    have h1 : 1 / (i.2.2 + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      simp
    exact (hk i x hi).trans (by gcongr)⟩
  refine ⟨_, D, k, b, fun x i => rfl, fun x => ?_, fun φ hφ => ?_⟩
  · refine le_of_tendsto_of_tendsto (Ultraproduct.tendsto_gauge (b x))
      (g := fun i => R x + 1 / (i.2.2 + 1 : ℝ)) (by simpa using lim.const_add (R x)) ?_
    filter_upwards [hV x] with i hi using hk i x hi
  · have h0 : Tendsto (fun i => φ.value fun x => (b x).eval i) D (𝓝 0) := by
      refine squeeze_zero_norm' ?_ lim
      filter_upwards [hΓ ⟨φ, hφ⟩] with i hi using hk' i _ hi
    exact tendsto_nhds_unique (Ultraproduct.tendsto_value φ b) h0

/-- The compactness theorem [BDHS, Corollary 11.14]. Let `Γ` be a set of formulas in the variables
`V`, and let `R` be bounds for the gauges of the variables. If every finite part of the conditions
`φ = 0`, for `φ ∈ Γ`, and of the bounds for the gauges is satisfied up to every `ε > 0` in some
structure in the class `𝒞`, then all conditions and bounds are satisfied in an ultraproduct of
structures in `𝒞`. -/
theorem exists_ultraproduct_realize [Nonempty (L.Functions 0)] (𝒞 : Set (Str.{u, v, w} Δ))
    {V : Type w'} (Γ : Set (Formula L V)) (R : V → ℝ)
    (h : ∀ (Φ : Finset (Formula L V)) (U : Finset V) (ε : ℝ), ↑Φ ⊆ Γ → 0 < ε →
      ∃ M ∈ 𝒞, ∃ a : V → M, (∀ x ∈ U, gauge L (a x) ≤ R x + ε) ∧ ∀ φ ∈ Φ, |φ.value a| ≤ ε) :
    ∃ (I : Type (max u v w')) (D : Ultrafilter I) (S : I → Str.{u, v, w} Δ), (∀ i, S i ∈ 𝒞) ∧
      ∃ b : V → ultraproduct S D, (∀ x, gauge L (b x) ≤ R x) ∧ ∀ φ ∈ Γ, φ.value b = 0 := by
  obtain ⟨I, D, k, b, -, h1, h2⟩ := exists_ultraproduct_of_assignments
    (J := Σ M : 𝒞, V → M.1) (fun j => j.1.1) (fun j => j.2) Γ R fun Φ U ε hΦ hε => by
      obtain ⟨M, hM, a, h1, h2⟩ := h Φ U ε hΦ hε
      exact ⟨⟨⟨M, hM⟩, a⟩, h1, h2⟩
  exact ⟨I, D, fun i => (k i).1.1, fun i => (k i).1.2, _, h1, h2⟩

/-- The compactness theorem for theories: if every finite subset of `T` has a model up to every
`ε > 0`, then `T` has a model. -/
theorem exists_models_of_finite [Nonempty (L.Functions 0)] (T : Theory L)
    (h : ∀ (Φ : Finset (Sentence L)) (ε : ℝ), ↑Φ ⊆ T → 0 < ε →
      ∃ M : Str.{u, v, w} Δ, ∀ φ ∈ Φ, |φ.valueIn M| ≤ ε) :
    ∃ M : Str.{u, v, max u v w} Δ, Models M T := by
  obtain ⟨I, D, S, -, b, -, hb⟩ := exists_ultraproduct_realize (Set.univ : Set (Str.{u, v, w} Δ))
    (V := Empty) T Empty.elim fun Φ _ ε hΦ hε => by
      obtain ⟨M, hM⟩ := h Φ ε hΦ hε
      exact ⟨M, trivial, Empty.elim, fun x => x.elim, hM⟩
  exact ⟨ultraproduct S D, fun φ hφ => (φ.valueIn_def b).trans (hb φ hφ)⟩

/-! ### A formula that describes the approximate solutions of a condition -/

namespace Formula

variable {α : Type w'} {β : Type w''} [Finite β] {M : Type w} [Structure L M]

/-- The formula `sup_y f(ht y) · (1 - |ψ(x, y)| / ε)`, where `f` is the cut-off between `r` and
`r + ε`. -/
noncomputable def near (r ε : ℝ) (hε : 0 < ε) (ψ : Formula L (α ⊕ β)) : Formula L α :=
  sup (cutoff r ε hε) (1 - const ε⁻¹ * ψ.abs)

variable {r ε : ℝ} {hε : 0 < ε} {ψ : Formula L (α ⊕ β)} {v : α → M}

theorem value_near_nonneg : 0 ≤ (near r ε hε ψ).value v := value_sup_nonneg _ _ _

/-- If there is `y` of gauge at most `r` with `ψ(x, y) = 0`, then the value of `near r ε ψ` at `x`
is at least `1`. -/
theorem one_le_value_near (hM : IsGauged Δ M) (y : β → M) (hy : tupleGauge L y ≤ r)
    (h : ψ.value (Sum.elim v y) = 0) : 1 ≤ (near r ε hε ψ).value v := by
  refine le_trans (le_of_eq ?_) (le_value_sup _ _ v hM y)
  rw [cutoff_eq_one hε (by rwa [abs_of_nonneg (hM.tupleGauge_nonneg y)])]
  simp [h]

/-- If the value of `near r ε ψ` at `x` is positive, then there is `y` of gauge less than `r + ε`
with `|ψ(x, y)| < ε`. -/
theorem exists_of_value_near_pos (h : 0 < (near r ε hε ψ).value v) :
    ∃ y : β → M, tupleGauge L y < r + ε ∧ |ψ.value (Sum.elim v y)| < ε := by
  obtain ⟨y, hy⟩ := exists_lt_of_lt_value_sup le_rfl h
  have h1 : 0 < (1 - const ε⁻¹ * ψ.abs : Formula L (α ⊕ β)).value (Sum.elim v y) := by
    by_contra! h1
    exact hy.not_ge (mul_nonpos_of_nonneg_of_nonpos (cutoff_nonneg hε) h1)
  refine ⟨y, (le_abs_self _).trans_lt (abs_lt_of_cutoff_ne_zero hε fun h0 => ?_), ?_⟩
  · rw [h0, zero_mul] at hy
    exact hy.false
  · simp only [value_sub, value_one, value_mul, value_const, value_abs, sub_pos] at h1
    rwa [inv_mul_lt_iff₀ hε, mul_one] at h1

end Formula

/-! ### Embeddings into ultraproducts -/

theorem Formula.value_sumElim_coe {α : Type w'} {β : Type w''} {M : Type w} [Structure L M]
    {φ : Formula L (α ⊕ β)} {s : Finset β} {ψ : Formula L (α ⊕ s)}
    (h : ψ.relabel (Sum.map id (↑)) = φ) (p : α → M) (w : β → M) :
    ψ.value (Sum.elim p fun b => w b) = φ.value (Sum.elim p w) := by
  rw [← h, Formula.value_relabel, Sum.elim_comp_map]
  rfl

/-- For finitely many formulas `φ` in the variables `α ⊕ N` there is a formula `ψ` that contains
only finitely many variables in `N`, that has the value `0` at the tuple `(q, id)`, and whose value
at `(p, w)` bounds the differences between the values of the formulas `φ` at `(p, w)` and
`(q, id)`. -/
theorem exists_finset_formula {α : Type w''} {N : Type w'} [Structure L N] (q : α → N)
    (Φ : Finset (Formula L (α ⊕ N))) :
    ∃ (B : Finset N) (ψ : Formula L (α ⊕ B)), ((∀ φ ∈ Φ, φ.IsQF) → ψ.IsQF) ∧
      ψ.value (Sum.elim q (↑)) = 0 ∧
        ∀ (M : Type w) [Structure L M] (p : α → M) (w : N → M), ∀ φ ∈ Φ,
          |φ.value (Sum.elim p w) - φ.value (Sum.elim q id)| ≤
            |ψ.value (Sum.elim p fun b => w b)| := by
  let θ : Formula L (α ⊕ N) := Formula.sum fun φ : Φ =>
    (φ.1 - Formula.const (φ.1.value (Sum.elim q id))).abs
  obtain ⟨B, ψ, h⟩ := θ.exists_finset_relabel_sumMap_eq
  refine ⟨B, ψ, fun hΦ => ?_, ?_, fun M _ p w φ hφ => ?_⟩
  · rw [← Formula.isQF_relabel_iff (g := Sum.map id ((↑) : B → N)), h]
    exact .sum fun φ => ((hΦ φ.1 φ.2).sub (Formula.isQF_const _)).abs
  · refine (Formula.value_sumElim_coe h q id).trans ?_
    simp [θ]
  · rw [Formula.value_sumElim_coe h]
    refine le_trans ?_ (le_abs_self _)
    simp only [θ, Formula.value_sum, Formula.value_abs, Formula.value_sub, Formula.value_const]
    exact Finset.single_le_sum (f := fun φ : Φ =>
      |φ.1.value (Sum.elim p w) - φ.1.value (Sum.elim q id)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ ⟨φ, hφ⟩)

/-- A criterion for the existence of an embedding into an ultraproduct. Let `S j` be structures with
tuples `p j`, and let `N` be a structure with a tuple `q`. Let `𝓕` be a set of formulas that
contains the atomic formulas. If for all finite sets of formulas in `𝓕` and all `ε > 0` there are an
index `j` and a map `w : N → S j` such that these formulas have at `(p j, w)` up to `ε` the same
values as at `(q, id)`, then there is an embedding of `N` into an ultraproduct of the structures
`S j` that maps the tuple `q` to the class of the tuples `p j` and that preserves the values of the
formulas in `𝓕`. -/
theorem exists_emb_ultraproduct {J : Type*} (S : J → Str.{u, v, w} Δ) [∀ j, Nonempty (S j)]
    {α : Type w''} (p : ∀ j, α → S j) {N : Type w'} [Structure L N] (q : α → N)
    (𝓕 : Set (Formula L (α ⊕ N))) (h𝓕 : ∀ φ : Formula L (α ⊕ N), φ.IsAtomic → φ ∈ 𝓕)
    (h : ∀ (Φ : Finset (Formula L (α ⊕ N))) (ε : ℝ), ↑Φ ⊆ 𝓕 → 0 < ε →
      ∃ (j : J) (w : N → S j), ∀ φ ∈ Φ,
        |φ.value (Sum.elim (p j) w) - φ.value (Sum.elim q id)| ≤ ε) :
    ∃ (I : Type (max u v w' w'')) (D : Ultrafilter I) (k : I → J)
      (g : Emb L N (ultraproduct (fun i => S (k i)) D)),
        (∀ a, ∃ b : BddSeq (fun i => S (k i)) D, (∀ i, b.eval i = p (k i) a) ∧
          g (q a) = Ultraproduct.mk b) ∧
        ∀ φ ∈ 𝓕, φ.value (Sum.elim (g ∘ q) g) = φ.value (Sum.elim q id) := by
  classical
  let F : Formula L (α ⊕ N) → Formula L (α ⊕ N) := fun φ =>
    φ - Formula.const (φ.value (Sum.elim q id))
  obtain ⟨I, D, k, b, hb, -, hb'⟩ := exists_ultraproduct_of_assignments
    (J := Σ j, N → S j) (fun j => S j.1) (fun j => Sum.elim (p j.1) j.2) (F '' 𝓕)
    (fun z => gauge L (Sum.elim q id z)) fun Φ' U ε hΦ' hε => by
      obtain ⟨Φ, hΦ, rfl⟩ := Finset.subset_set_image_iff.1 hΦ'
      obtain ⟨j, w, hw⟩ := h (Φ ∪ U.image fun z => .ht (.var z)) ε (by
        rw [Finset.coe_union, Set.union_subset_iff]
        refine ⟨hΦ, fun φ hφ => ?_⟩
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hφ)
        exact h𝓕 _ (Formula.isAtomic_ht _)) hε
      refine ⟨⟨j, w⟩, fun z hz => ?_, fun φ' hφ' => ?_⟩
      · have := hw _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
        rw [Formula.value_ht, Formula.value_ht, termValue_var, termValue_var] at this
        linarith [(abs_le.1 this).2]
      · obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hφ'
        exact hw φ (Finset.mem_union_left _ hφ)
  have key (φ : Formula L (α ⊕ N)) (hφ : φ ∈ 𝓕) :
      φ.value (fun z => Ultraproduct.mk (b z)) = φ.value (Sum.elim q id) := by
    have := hb' _ ⟨φ, hφ, rfl⟩
    simp only [F, Formula.value_sub, Formula.value_const] at this
    linarith
  let g : Emb L N (ultraproduct (fun i => S (k i).1) D) :=
    .ofIsAtomic (fun x => Ultraproduct.mk (b (.inr x))) fun φ hφ => by
      have := key (φ.relabel .inr) (h𝓕 _ (hφ.relabel _))
      rw [Formula.value_relabel, Formula.value_relabel] at this
      exact this
  have hg (a : α) : g (q a) = Ultraproduct.mk (b (.inl a)) := by
    have := key (.eq (.var (.inr (q a))) (.var (.inl a))) (h𝓕 _ (Formula.isAtomic_eq _ _))
    rw [Formula.value_eq, Formula.value_eq] at this
    simp only [termValue_var, Sum.elim_inr, Sum.elim_inl, id, eqValue_self] at this
    exact eqValue_eq_zero_iff.1 this
  refine ⟨I, D, fun i => (k i).1, g, fun a => ⟨b (.inl a), fun i => hb _ i, hg a⟩, fun φ hφ => ?_⟩
  refine Eq.trans (congrArg _ ?_) (key φ hφ)
  funext z
  rcases z with z | z
  · exact hg z
  · rfl

/-- A criterion for the existence of an elementary embedding into an ultraproduct. Let `S j` be
structures with tuples `p j`, and let `N` be a structure with a tuple `q` such that every formula
that has the value `0` at all tuples `p j` has the value `0` at `q`. Then there is an elementary
embedding of `N` into an ultraproduct of the structures `S j` that maps the tuple `q` to the class
of the tuples `p j`. -/
theorem exists_isElementary_emb_ultraproduct {J : Type*} (S : J → Str.{u, v, w} Δ)
    [∀ j, Nonempty (S j)] {α : Type w''} (p : ∀ j, α → S j) (N : Str.{u, v, w'} Δ) (q : α → N)
    (h : ∀ φ : Formula L α, (∀ j, φ.value (p j) = 0) → φ.value q = 0) :
    ∃ (I : Type (max u v w' w'')) (D : Ultrafilter I) (k : I → J)
      (g : Emb L N (ultraproduct (fun i => S (k i)) D)),
        (∀ a, ∃ b : BddSeq (fun i => S (k i)) D, (∀ i, b.eval i = p (k i) a) ∧
          g (q a) = Ultraproduct.mk b) ∧ g.IsElementary := by
  classical
  obtain ⟨I, D, k, g, hg, hg'⟩ := exists_emb_ultraproduct S p q Set.univ (fun _ _ => trivial)
    fun Φ ε _ hε => by
      obtain ⟨B, ψ, -, h0, hψ⟩ := exists_finset_formula.{u, v, w} q Φ
      have h1 := Formula.one_le_value_near (hε := hε) N.isGauged _ le_rfl h0
      obtain ⟨j, hj⟩ : ∃ j, (ψ.near _ ε hε).value (p j) ≠ 0 := by
        by_contra! hj
        exact (zero_lt_one.trans_le h1).ne' (h _ hj)
      obtain ⟨y, -, hy⟩ := Formula.exists_of_value_near_pos
        (lt_of_le_of_ne Formula.value_near_nonneg hj.symm)
      let w : N → S j := fun x => if hx : x ∈ B then y ⟨x, hx⟩ else Classical.arbitrary _
      have hw : (fun b : B => w b) = y := funext fun b => dite_eq_left b.2
      exact ⟨j, w, fun φ hφ => (hψ _ (p j) w φ hφ).trans (by rw [hw]; exact hy.le)⟩
  refine ⟨I, D, k, g, hg, Emb.isElementary_of_forall_value_eq fun φ => ?_⟩
  simpa only [Formula.value_relabel, Sum.elim_comp_inr] using hg' (φ.relabel .inr) trivial

/-! ### The common theory of a class of structures -/

/-- The common theory of a class of structures: the sentences that have the value `0` in all
elements of the class. -/
def commonTheory (𝒞 : Set (Str.{u, v, w} Δ)) : Theory L := {φ | ∀ M ∈ 𝒞, φ.valueIn M = 0}

theorem models_commonTheory {𝒞 : Set (Str.{u, v, w} Δ)} {M : Str.{u, v, w} Δ} (hM : M ∈ 𝒞) :
    Models M (commonTheory 𝒞) := fun _ hφ => hφ M hM

/-- A model of the common theory of a class of structures has an elementary embedding into an
ultraproduct of elements of the class. -/
theorem exists_isElementary_ultraproduct [Nonempty (L.Functions 0)] (𝒞 : Set (Str.{u, v, w} Δ))
    (M : Str.{u, v, w'} Δ) (hM : Models M (commonTheory 𝒞)) :
    ∃ (I : Type (max u v w')) (D : Ultrafilter I) (S : I → Str.{u, v, w} Δ), (∀ i, S i ∈ 𝒞) ∧
      ∃ g : Emb L M (ultraproduct S D), g.IsElementary := by
  obtain ⟨I, D, k, g, -, hg⟩ := exists_isElementary_emb_ultraproduct (J := 𝒞) (fun S => S.1)
    (α := Empty) (fun _ => Empty.elim) M Empty.elim fun φ hφ => hM φ fun S hS => hφ ⟨S, hS⟩
  exact ⟨I, D, fun i => (k i).1, fun i => (k i).2, g, hg⟩

/-- If `f : M → N` is an elementary embedding, then there is an elementary embedding of `N` into an
ultrapower of `M` over `M`. -/
theorem Emb.IsElementary.exists_ultrapower {M : Str.{u, v, w} Δ} [Nonempty M]
    {N : Str.{u, v, w'} Δ} {f : Emb L M N} (hf : f.IsElementary) :
    ∃ (I : Type (max u v w w')) (D : Ultrafilter I) (g : Emb L N (ultrapower M D)),
      g.IsElementary ∧ ∀ a, g (f a) = diag M D a := by
  obtain ⟨I, D, k, g, hg, hg'⟩ := exists_isElementary_emb_ultraproduct (J := Unit) (fun _ => M)
    (fun _ => id) N f fun φ hφ => (hf.value_comp φ id).trans (hφ ())
  refine ⟨I, D, g, hg', fun a => ?_⟩
  obtain ⟨b, hb, h⟩ := hg a
  rw [h, diag_apply]
  exact Ultraproduct.mk_eq_mk.2 (.of_forall hb)

end GaugedLogic
