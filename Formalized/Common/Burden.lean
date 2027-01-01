module

public import Formalized.Common.Forking
import Formalized.Common.Monster
import Formalized.Common.SaturatedReduct
import Mathlib.ModelTheory.Skolem
import TauCeti.ModelTheory.Substructures

/-!
# Inp-patterns and the burden

An *inp-pattern* in a structure `M` consists of formulas `φᵢ(x; yᵢ)`, natural numbers `kᵢ` and
tuples `cᵢⱼ` for `j ∈ ℕ`, where `i` runs through an index set `ι`. In every row `i` any `kᵢ` of the
formulas `φᵢ(x; cᵢⱼ)` with different indices `j` are inconsistent, but for every choice of one
formula in each row the chosen formulas are consistent. The cardinality of `ι` is the *depth* of the
pattern. The *burden* of a theory in the variables `x` is the supremum of the depths of the
inp-patterns in its models.

* `FirstOrder.Language.IsInpPattern`: some tuples in a structure form an inp-pattern for given
  formulas and numbers.
* `FirstOrder.Language.Theory.HasInpPattern`: a theory has an inp-pattern with a given index set of
  the rows.
* `FirstOrder.Language.Theory.IsBurden`: a cardinal is the burden of the partial type `x = x`.
* `FirstOrder.Language.Theory.isBurden_natCast_iff`: the burden is the natural number `n` if and
  only if there is an inp-pattern with `n` rows, but none with `n + 1` rows.
* `FirstOrder.Language.IsInpPattern.hasInpPattern`: a theory has an inp-pattern if there is one in
  a model in any universe.
* `FirstOrder.Language.Theory.hasInpPattern_of_infinite`: if a theory has an infinite model, then
  its burden is at least the number of variables.
* `FirstOrder.Language.Theory.HasInpPattern.of_isExpansionOn`: inp-patterns in a reduct are
  inp-patterns in the original language. So the burden does not increase if one passes to a reduct.
* `FirstOrder.Language.Theory.isNTP2_of_isBurden`: if the burden in `n` variables is finite for
  every `n`, then the theory is NTP₂.

These notions are usually defined in a monster model of a complete theory. Here the patterns lie in
arbitrary models of the theory. That a set of formulas is consistent means that any finitely many of
them have a common solution in the model. For a complete theory this is the same. The formulas `φᵢ`
have no parameters. This is no restriction, because parameters can be added to the tuples `cᵢⱼ`.

The burden was introduced by H. Adler, *Strong theories, burden, and weight*, preprint (2007). See
also A. Chernikov, *Theories without the tree property of the second kind*, Ann. Pure Appl. Logic
165 (2014), 695–723, Definition 2.1.
-/

@[expose] public section

universe u v u' v' w w' u₁ u₂ u₃ u₄

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁}

/-! ### Definitions -/

/-- Let `φ i (x; yᵢ)`, for `i ∈ ι`, be formulas and let `k i` be natural numbers. Tuples `c i j` in
the structure `M`, for `i ∈ ι` and `j ∈ ℕ`, form an **inp-pattern** for these formulas and numbers
if
* no tuple of `M` satisfies `k i` of the formulas `φ i (x; c i j)` with different indices `j` in one
  row `i`;
* for every choice of one formula in each row, any finitely many of the chosen formulas have a
  common solution in `M`.

The second condition says that the set of the chosen formulas is consistent. -/
def IsInpPattern {ι : Type u₂} {β : ι → Type u₃} {M : Type w} [L.Structure M]
    (φ : ∀ i, L.Formula (α ⊕ β i)) (k : ι → ℕ) (c : ∀ i, ℕ → β i → M) : Prop :=
  (∀ (i : ι) (J : Finset ℕ), J.card = k i →
    ¬ ∃ a : α → M, ∀ j ∈ J, (φ i).Realize (Sum.elim a (c i j))) ∧
  ∀ (f : ι → ℕ) (s : Finset ι), ∃ a : α → M, ∀ i ∈ s, (φ i).Realize (Sum.elim a (c i (f i)))

namespace Theory

/-- The theory `T` has an inp-pattern in the variables `x`, which are indexed by `α`, whose rows are
indexed by `ι`: there are formulas `φ i (x; yᵢ)` with finite tuples `yᵢ` of variables, natural
numbers `k i` and a model of `T` that contains an inp-pattern for them. The cardinality of `ι` is
called the *depth* of the pattern. -/
def HasInpPattern (T : L.Theory) (α : Type u₁) (ι : Type u₂) : Prop :=
  ∃ (M : Type (max u v u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T) (m : ι → ℕ)
    (φ : ∀ i, L.Formula (α ⊕ Fin (m i))) (k : ι → ℕ) (c : ∀ i, ℕ → Fin (m i) → M),
    IsInpPattern φ k c

/-- The cardinal `κ` is the **burden** of the partial type `x = x` in the theory `T`, where the
variables `x` are indexed by `α`: it is the supremum of the depths of the inp-patterns in the
variables `x`. The definition does not say whether there is a pattern of the depth `κ`. If `κ` is a
natural number and `T` has a model, then there is one (`isBurden_natCast_iff`). If there are
patterns of all depths, then no cardinal has this property. -/
def IsBurden (T : L.Theory) (α : Type u₁) (κ : Cardinal.{u₂}) : Prop :=
  IsLUB {μ : Cardinal.{u₂} | ∃ ι : Type u₂, #ι = μ ∧ T.HasInpPattern α ι} κ

end Theory

/-! ### Common solutions of different formulas -/

section CommonSolution

variable [Finite α] {ι : Type u₂} [Finite ι] {β : ι → Type u₃}

/-- For finitely many formulas `φ i (x; yᵢ)`, the formula `∃ x, ⋀ i, φ i (x; yᵢ)` in the variables
`yᵢ` for `i ∈ ι`: the formulas have a common solution. -/
noncomputable def Formula.commonSolutionOf (φ : ∀ i, L.Formula (α ⊕ β i)) : L.Formula (Σ i, β i) :=
  Formula.iExs α (Formula.iInf fun i => (φ i).relabel (Sum.elim .inr fun y => .inl ⟨i, y⟩))

/-- The meaning of the formula `FirstOrder.Language.Formula.commonSolutionOf`. -/
theorem Formula.realize_commonSolutionOf {φ : ∀ i, L.Formula (α ⊕ β i)} {M : Type*} [L.Structure M]
    {b : (Σ i, β i) → M} : (Formula.commonSolutionOf φ).Realize b ↔
      ∃ a : α → M, ∀ i, (φ i).Realize (Sum.elim a fun y => b ⟨i, y⟩) := by
  simp only [commonSolutionOf, Formula.realize_iExs, Formula.realize_iInf, Formula.realize_relabel]
  refine exists_congr fun a => forall_congr' fun i => iff_of_eq (congrArg _ (funext fun x => ?_))
  cases x <;> rfl

/-- Finitely many formulas `φ i (x; bᵢ)` with parameters in `M` have a common solution in `M` if and
only if they have one in an elementary extension. -/
theorem ElementaryEmbedding.exists_forall_realize_iff_of {M : Type w} {N : Type w'} [L.Structure M]
    [L.Structure N] (e : M ↪ₑ[L] N) (φ : ∀ i, L.Formula (α ⊕ β i)) (b : ∀ i, β i → M) :
    (∃ a : α → N, ∀ i, (φ i).Realize (Sum.elim a fun y => e (b i y))) ↔
      ∃ a : α → M, ∀ i, (φ i).Realize (Sum.elim a (b i)) :=
  (Formula.realize_commonSolutionOf (b := e ∘ fun x : Σ i, β i => b x.1 x.2)).symm.trans
    ((e.map_formula (Formula.commonSolutionOf φ) _).trans Formula.realize_commonSolutionOf)

end CommonSolution

/-! ### First properties -/

section First

variable {ι : Type u₂} {β : ι → Type u₃} {M : Type w} [L.Structure M]
  {φ : ∀ i, L.Formula (α ⊕ β i)} {k : ι → ℕ} {c : ∀ i, ℕ → β i → M}

/-- Some of the rows of an inp-pattern form an inp-pattern. -/
theorem IsInpPattern.comp (h : IsInpPattern φ k c) {ι' : Type u₄} (g : ι' ↪ ι) :
    IsInpPattern (fun i => φ (g i)) (fun i => k (g i)) fun i => c (g i) := by
  classical
  refine ⟨fun i J hJ => h.1 (g i) J hJ, fun f s => ?_⟩
  obtain ⟨a, ha⟩ := h.2 (Function.extend g f 0) (s.map g)
  refine ⟨a, fun i hi => ?_⟩
  have := ha (g i) (Finset.mem_map_of_mem g hi)
  rwa [g.injective.extend_apply] at this

/-- In an inp-pattern with finitely many rows, every choice of one formula in each row has a common
solution. -/
theorem IsInpPattern.exists_forall_realize [Finite ι] (h : IsInpPattern φ k c) (f : ι → ℕ) :
    ∃ a : α → M, ∀ i, (φ i).Realize (Sum.elim a (c i (f i))) := by
  have := Fintype.ofFinite ι
  obtain ⟨a, ha⟩ := h.2 f Finset.univ
  exact ⟨a, fun i => ha i (Finset.mem_univ i)⟩

/-- Tuples in `M` form an inp-pattern in `M` if and only if they form an inp-pattern in an
elementary extension of `M`. -/
theorem ElementaryEmbedding.isInpPattern_iff [Finite α] {N : Type w'} [L.Structure N]
    (e : M ↪ₑ[L] N) :
    IsInpPattern φ k (fun i j y => e (c i j y)) ↔ IsInpPattern φ k c := by
  have h₁ (i : ι) (J : Finset ℕ) :=
    e.exists_forall_realize_iff_of (fun _ : J => φ i) fun j => c i j
  have h₂ (f : ι → ℕ) (s : Finset ι) :=
    e.exists_forall_realize_iff_of (fun i : s => φ i) fun i => c i (f i)
  simp only [Subtype.forall] at h₁ h₂
  simp only [IsInpPattern, h₁, h₂]

/-- In the definition of `FirstOrder.Language.Theory.HasInpPattern` the model lies in the least
universe that contains the language and the index set of the rows. It suffices to find a pattern in
a model in any universe, because an elementary submodel is generated by the pattern. -/
theorem IsInpPattern.hasInpPattern [Finite α] {T : L.Theory} {N : Type w} [L.Structure N]
    [Nonempty N] [N ⊨ T] {m : ι → ℕ} {φ : ∀ i, L.Formula (α ⊕ Fin (m i))}
    {c : ∀ i, ℕ → Fin (m i) → N} (h : IsInpPattern φ k c) : T.HasInpPattern α ι := by
  let c₁ (x : Σ i, ℕ × Fin (m i)) : N := c x.1 x.2.1 x.2.2
  let S₁ : (L.sum L.skolem₁).Substructure N := Substructure.closure _ (Set.range c₁)
  let S : L.ElementarySubstructure N := S₁.elementarySkolem₁Reduct
  have : Small.{max u v u₂} S := by
    have : Small.{max u v u₂} ((L.sum L.skolem₁).Term (Σ i, ℕ × Fin (m i))) := small_self _
    refine small_of_surjective (f := fun t : (L.sum L.skolem₁).Term (Σ i, ℕ × Fin (m i)) =>
      (⟨_, Substructure.mem_closure_range_iff_exists_term.2 ⟨t, rfl⟩⟩ : S)) fun x => ?_
    obtain ⟨t, ht⟩ := Substructure.mem_closure_range_iff_exists_term.1 x.2
    exact ⟨t, Subtype.ext ht⟩
  let e : S ≃ Shrink.{max u v u₂} S := equivShrink S
  let _ : L.Structure (Shrink.{max u v u₂} S) := e.inducedStructure
  let f : Shrink.{max u v u₂} S ↪ₑ[L] N :=
    S.subtype.comp e.inducedStructureEquiv.symm.toElementaryEmbedding
  let c' (i : ι) (j : ℕ) (y : Fin (m i)) : Shrink.{max u v u₂} S :=
    e ⟨c i j y, Substructure.subset_closure ⟨⟨i, j, y⟩, rfl⟩⟩
  have hc' (i : ι) (j : ℕ) (y : Fin (m i)) : f (c' i j y) = c i j y :=
    congrArg Subtype.val (e.symm_apply_apply _)
  refine ⟨_, _, f.elementarilyEquivalent.nonempty_iff.2 ‹_›,
    f.elementarilyEquivalent.theory_model_iff.2 ‹_›, m, φ, k, c', f.isInpPattern_iff.1 ?_⟩
  simpa only [hc'] using h

end First

namespace Theory

variable {T : L.Theory}

/-- Some of the rows of an inp-pattern form an inp-pattern. -/
theorem HasInpPattern.comp {ι ι' : Type u₂} (h : T.HasInpPattern α ι) (g : ι' ↪ ι) :
    T.HasInpPattern α ι' := by
  obtain ⟨M, _, _, hM, m, φ, k, c, h⟩ := h
  exact ⟨M, inferInstance, inferInstance, hM, _, _, _, _, h.comp g⟩

/-- The burden is the natural number `n` if there is an inp-pattern with `n` rows, but none with
`n + 1` rows. -/
theorem isBurden_natCast {ι₀ : Type u₂} {n : ℕ} (hι₀ : #ι₀ = n) (h₀ : T.HasInpPattern α ι₀)
    (h : ∀ ι : Type u₂, #ι = (n + 1 : ℕ) → ¬ T.HasInpPattern α ι) :
    T.IsBurden α (n : Cardinal.{u₂}) := by
  refine ⟨?_, fun μ hμ => hμ ⟨ι₀, hι₀, h₀⟩⟩
  rintro _ ⟨ι, rfl, hι⟩
  by_contra! hn
  have hn' : ((n + 1 : ℕ) : Cardinal.{u₂}) ≤ #ι := by
    rw [Nat.cast_add_one]
    exact Cardinal.add_one_le_of_lt hn
  obtain ⟨s, hs⟩ := Cardinal.le_mk_iff_exists_set.1 hn'
  exact h s hs (hι.comp (Function.Embedding.subtype _))

/-- **A finite burden is attained.** Let the theory `T` have a model. Then the burden is the natural
number `n` if and only if there is an inp-pattern with `n` rows, but none with `n + 1` rows. -/
theorem isBurden_natCast_iff (hT : T.IsSatisfiable) {n : ℕ} :
    T.IsBurden α (n : Cardinal.{u₂}) ↔ T.HasInpPattern α (ULift.{u₂} (Fin n)) ∧
      ¬ T.HasInpPattern α (ULift.{u₂} (Fin (n + 1))) := by
  refine ⟨fun h => ⟨?_, fun h' => ?_⟩, fun h => isBurden_natCast (by simp) h.1 fun ι hι h' => ?_⟩
  · by_contra hn
    -- otherwise every inp-pattern has fewer than `n` rows
    have hlt (ι : Type u₂) (hι : T.HasInpPattern α ι) : #ι < n := by
      by_contra! hle
      obtain ⟨g⟩ : Nonempty (ULift.{u₂} (Fin n) ↪ ι) := by
        rw [← Cardinal.le_def]
        simpa using hle
      exact hn (hι.comp g)
    cases n with
    | zero =>
      obtain ⟨M⟩ := hT
      let M' : ModelType.{u, v, max u v u₂} T := ModelType.ulift.{u, v, max u v, u₂} M
      exact hn ⟨M', inferInstance, inferInstance, inferInstance, fun _ => 0, fun _ => ⊥, fun _ => 0,
        fun _ _ => Fin.elim0, fun i => i.down.elim0,
        fun _ _ => ⟨fun _ => Classical.arbitrary M', fun i => i.down.elim0⟩⟩
    | succ n =>
      have h₁ : ((n + 1 : ℕ) : Cardinal.{u₂}) ≤ n := h.2 (by
        rintro _ ⟨ι, rfl, hι⟩
        by_contra! hn'
        exact (hlt ι hι).not_ge (by simpa using Cardinal.add_one_le_of_lt hn'))
      exact (Nat.cast_le.1 h₁).not_gt (Nat.lt_succ_self n)
  · have h₁ := h.1 ⟨_, rfl, h'⟩
    rw [mk_uLift, mk_fin, lift_natCast] at h₁
    exact (Nat.cast_le.1 h₁).not_gt (Nat.lt_succ_self n)
  · obtain ⟨e⟩ : Nonempty (ULift.{u₂} (Fin (n + 1)) ≃ ι) := Cardinal.eq.1 (by rw [hι]; simp)
    exact h.2 (h'.comp e.toEmbedding)

/-- Let the theory `T` have an infinite model. Then the equations `x i = y`, for the variables
`x i`, form an inp-pattern. So the burden is at least the number of variables. -/
theorem hasInpPattern_of_infinite {N : Type w} [L.Structure N] [Infinite N] [N ⊨ T] {ι : Type u₂}
    (g : ι ↪ α) : T.HasInpPattern α ι := by
  classical
  obtain ⟨M, hM, hcard⟩ := exists_elementarilyEquivalent_card_eq L N
    (max ℵ₀ (lift.{u₂} L.card) : Cardinal.{max u v u₂}) (le_max_left _ _) (by simp)
  have : Infinite M := infinite_iff.2 ((le_max_left _ _).trans hcard.ge)
  let e := Infinite.natEmbedding M
  refine ⟨M, inferInstance, inferInstance, hM.theory_model_iff.1 inferInstance, fun _ => 1,
    fun i => (Term.var (.inl (g i))).equal (Term.var (.inr 0)), fun _ => 2, fun _ j _ => e j,
    fun i J hJ ⟨a, ha⟩ => ?_, fun f s => ⟨Function.extend g (e ∘ f) fun _ => e 0, fun i _ => ?_⟩⟩
  · obtain ⟨j, hj, j', hj', hne⟩ := Finset.one_lt_card.1 (by rw [hJ]; exact Nat.one_lt_two)
    have h₁ := ha j hj
    have h₂ := ha j' hj'
    simp only [Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr] at h₁ h₂
    exact hne (e.injective (h₁.symm.trans h₂))
  · simp [Formula.realize_equal, g.injective.extend_apply]

/-- **Inp-patterns in reducts.** Let `M` be a structure for the language `L'`, and also for the
language `L`, whose symbols are interpreted by means of the map `f : L → L'` of languages. If the
complete theory of `M` in the language `L` has an inp-pattern, then its complete theory in the
language `L'` has an inp-pattern with the same depth in the same variables. -/
theorem HasInpPattern.of_isExpansionOn {L' : Language.{u', v'}} (f : L →ᴸ L') [Finite α]
    {ι : Type u₂} {M : Type w} [Nonempty M] [L.Structure M] [L'.Structure M] [f.IsExpansionOn M]
    (h : (L.completeTheory M).HasInpPattern α ι) : (L'.completeTheory M).HasInpPattern α ι := by
  obtain ⟨N, _, _, _, m, φ, k, c, h⟩ := h
  -- a saturated elementary extension of `M` in the language `L'`, into which `N` embeds
  let κ : Cardinal.{max u' v' w (max u v u₂)} := Order.succ (max ℵ₀ (lift.{max u' v' w} #N))
  obtain ⟨𝕄, _, ⟨e⟩, h𝕄⟩ := exists_isMonster.{u', v', w, max u v u₂} (L := L') M κ
  have hκ : ℵ₀ ≤ κ := (le_max_left _ _).trans (Order.lt_succ _).le
  let : L.Structure 𝕄 := f.reduct 𝕄
  have : f.IsExpansionOn 𝕄 := LHom.isExpansionOn_reduct f 𝕄
  have : Nonempty 𝕄 := Nonempty.map e inferInstance
  have hM𝕄 : M ≅[L] 𝕄 := elementarilyEquivalent_iff.2 fun θ => by
    rw [← f.realize_onSentence M θ, ← f.realize_onSentence 𝕄 θ]
    exact e.elementarilyEquivalent.realize_sentence _
  have hNM : N ≅[L] M := (completeTheory.isComplete L M).models_elementarily_equivalent N M
  obtain ⟨g⟩ := (h𝕄.isSaturated.of_isExpansionOn f hκ).exists_elementaryEmbedding hκ
    (N := N) (by simp [κ]) (hNM.trans hM𝕄)
  have h𝕄' : 𝕄 ⊨ L'.completeTheory M := e.elementarilyEquivalent.theory_model_iff.1 inferInstance
  have h' : IsInpPattern (fun i => f.onFormula (φ i)) k fun i j y => g (c i j y) := by
    simpa only [IsInpPattern, LHom.realize_onFormula] using g.isInpPattern_iff.2 h
  exact h'.hasInpPattern

/-- A formula with the tree property of the second kind gives inp-patterns of all finite depths. -/
theorem HasTreePropertyTwo.hasInpPattern {α : Type} {m : ℕ} {φ : L.Formula (α ⊕ Fin m)}
    (h : T.HasTreePropertyTwo φ) {ι : Type} [Finite ι] : T.HasInpPattern α ι := by
  classical
  obtain ⟨M, _, _, hM, k, b, hrow, hpath⟩ := h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨M, inferInstance, inferInstance, hM, fun _ => m, fun _ => φ, fun _ => k,
    fun i => b (e i), fun i J hJ => hrow (e i) J hJ, fun f s => ?_⟩
  obtain ⟨a, ha⟩ := hpath (fun l => if h : l < n then f (e.symm ⟨l, h⟩) else 0) n
  refine ⟨a, fun i _ => ?_⟩
  simpa using ha (e i) (e i).2

/-- **Theories of finite burden are NTP₂.** If for every `n` the depths of the inp-patterns in `n`
variables are bounded by a natural number, then the theory is NTP₂. -/
theorem isNTP2_of_isBurden (h : ∀ n : ℕ, ∃ d : ℕ, T.IsBurden (Fin n) (d : Cardinal.{0})) :
    T.IsNTP2 := by
  intro m n φ hφ
  obtain ⟨d, hd⟩ := h m
  exact (Nat.cast_le.1 (hd.1 ⟨Fin (d + 1), mk_fin _, hφ.hasInpPattern⟩)).not_gt (Nat.lt_succ_self d)

end Theory

end FirstOrder.Language
