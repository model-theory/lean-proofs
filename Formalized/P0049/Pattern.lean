module

public import Formalized.Common.NSOP1.Basic
public import Formalized.P0049.Defs
import Formalized.Common.Monster.Size
import Formalized.Common.NSOP1.Transfer
import Formalized.Common.OmegaStable.Orbits
import Formalized.P0049.LocalCharacter

/-!
# Lower bounds for the number of partial types from patterns of formulas

We consider formulas `Φ q`, for `q ∈ Q`, in the variables `x` and in certain variables for
parameters. The parameters are given by finite tuples `d v`, for `v ∈ V`, and the parameters of
`Φ q` are those with the index `v = r q`.

* `FirstOrder.Language.Solvable`: the formulas `Φ q`, for `q` in a finite set, have a common
  solution.
* `FirstOrder.Language.exists_params`: in a monster model of a complete theory one can realize every
  pattern of solvable and unsolvable finite sets that is realized in finite parts.
* `FirstOrder.Language.le_typeCount`: a family of subsets of `Q` whose types are consistent and
  pairwise inconsistent gives a lower bound for `f_T(κ, λ)`.
* `FirstOrder.Language.exists_bigMonster_extension`: every model has an elementary extension that is
  a monster model and has more than `λ` elements.
-/

public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {n : ℕ} {Q V : Type (max u v)} {m : V → ℕ} {r : Q → V}

section Solvable

variable {M : Type w} [L.Structure M]

/-- The formulas `Φ q`, for `q` in the finite set `F`, with the parameters `d (r q)`, have a common
solution in `M`. -/
@[expose] def Solvable (Φ : ∀ q, L.Formula (Fin n ⊕ Fin (m (r q)))) (d : ∀ v, Fin (m v) → M)
    (F : Finset Q) : Prop :=
  ∃ x : Fin n → M, ∀ q ∈ F, (Φ q).Realize (Sum.elim x (d (r q)))

end Solvable

section Compactness

variable {T : L.Theory} {Φ : ∀ q, L.Formula (Fin n ⊕ Fin (m (r q)))}

/-- **Compactness.** Let `𝕄` be a monster model of a complete theory `T`, let `𝒜` and `ℬ` be sets of
finite subsets of `Q`, and suppose that for any finitely many members of `𝒜` and of `ℬ` there are
parameters in some model of `T` such that the former are solvable and the latter are not. Then there
are parameters in `𝕄` such that all members of `𝒜` are solvable and no member of `ℬ` is. -/
theorem exists_params (hT : T.IsComplete) {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄]
    [𝕄 ⊨ T] {κ : Cardinal.{max u v}} [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ V]
    (𝒜 ℬ : Set (Finset Q)) (h : ∀ 𝒜₀ ℬ₀ : Finset (Finset Q), ↑𝒜₀ ⊆ 𝒜 → ↑ℬ₀ ⊆ ℬ →
      ∃ (N : Type (max u v)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T)
        (d : ∀ v, Fin (m v) → N), (∀ F ∈ 𝒜₀, Solvable Φ d F) ∧ ∀ F ∈ ℬ₀, ¬ Solvable Φ d F) :
    ∃ d : ∀ v, Fin (m v) → 𝕄, (∀ F ∈ 𝒜, Solvable Φ d F) ∧ ∀ F ∈ ℬ, ¬ Solvable Φ d F := by
  classical
  -- the formula that says that the formulas in `F` have a common solution
  let S (F : Finset Q) : L.Formula (Empty ⊕ Σ v, Fin (m v)) :=
    Formula.iExs (Fin n) (Formula.iInf fun q : F =>
      (Φ q).relabel (Sum.elim Sum.inr fun i => Sum.inl (Sum.inr ⟨r q, i⟩)))
  have hS {N : Type (max u v)} [L.Structure N] (e : Empty → N) (d : ∀ v, Fin (m v) → N)
      (F : Finset Q) : (S F).Realize (Sum.elim e fun p => d p.1 p.2) ↔ Solvable Φ d F := by
    simp only [S, Formula.realize_iExs, Formula.realize_iInf, Formula.realize_relabel,
      Sum.comp_elim, Subtype.forall, Solvable]
    rfl
  obtain ⟨y, hy⟩ := (BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).exists_realize_of_small
    RegularUncountable.aleph0_lt.le (ι := Empty) (SmallerThan.lift_mk_lt κ _)
    (J := Σ v, Fin (m v)) (SmallerThan.lift_mk_lt κ _) Empty.elim
    (S '' 𝒜 ∪ (fun F => (S F).not) '' ℬ) fun s hs => by
      -- finitely many conditions are satisfied in some model, and therefore in `𝕄`
      obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ : ∃ s₁ s₂ : Finset (L.Formula (Empty ⊕ Σ v, Fin (m v))),
          s = s₁ ∪ s₂ ∧ ↑s₁ ⊆ S '' 𝒜 ∧ ↑s₂ ⊆ (fun F => (S F).not) '' ℬ := by
        refine ⟨s.filter (· ∈ S '' 𝒜), s.filter (· ∈ (fun F => (S F).not) '' ℬ), ?_,
          fun φ hφ => (Finset.mem_filter.1 hφ).2, fun φ hφ => (Finset.mem_filter.1 hφ).2⟩
        rw [← Finset.filter_or]
        exact (Finset.filter_true_of_mem fun φ hφ => hs hφ).symm
      obtain ⟨𝒜₀, h𝒜₀, rfl⟩ := Finset.subset_set_image_iff.1 hs₁
      obtain ⟨ℬ₀, hℬ₀, rfl⟩ := Finset.subset_set_image_iff.1 hs₂
      obtain ⟨N, _, _, _, d, hd₁, hd₂⟩ := h 𝒜₀ ℬ₀ h𝒜₀ hℬ₀
      have hN : L.SameType (Empty.elim : Empty → N) (Empty.elim : Empty → 𝕄) := fun φ => by
        have h₁ := (hT.realize_sentence_iff φ N).trans (hT.realize_sentence_iff φ 𝕄).symm
        rwa [Sentence.Realize, Sentence.Realize, Subsingleton.elim (default : Empty → N) Empty.elim,
          Subsingleton.elim (default : Empty → 𝕄) Empty.elim] at h₁
      obtain ⟨y, hy⟩ := hN.exists_sumElim_of_bigMonster (κ := κ)
        fun p : Σ v, Fin (m v) => d p.1 p.2
      refine ⟨y, fun φ hφ => (hy φ).1 ?_⟩
      rcases Finset.mem_union.1 hφ with hφ | hφ
      · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hφ
        exact (hS _ _ _).2 (hd₁ F hF)
      · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hφ
        rw [Formula.realize_not, hS]
        exact hd₂ F hF
  refine ⟨fun v i => y ⟨v, i⟩, fun F hF => ?_, fun F hF => ?_⟩
  · exact (hS _ _ _).1 (hy _ (.inl (mem_image_of_mem _ hF)))
  · have := hy _ (.inr (mem_image_of_mem _ hF))
    rw [Formula.realize_not] at this
    exact fun h => this ((hS _ (fun v i => y ⟨v, i⟩) _).2 h)

end Compactness

section Bounds

variable {T : L.Theory} {kap lam : Cardinal.{max u v}}

/-- The number of formulas with parameters from a set `A`. -/
theorem mk_formula_withConstants_le {M : Type (max u v)} (A : Set M) (n : ℕ) :
    #(L[[A]].Formula (Fin n)) ≤ max ℵ₀ (max #A L.card) := by
  have e : L[[A]].Formula (Fin n) ≃ L.Formula (A ⊕ Fin n) := BoundedFormula.constantsVarsEquiv
  rw [mk_congr e]
  refine (mk_le_of_injective (f := fun φ : L.Formula (A ⊕ Fin n) =>
    (⟨0, φ⟩ : Σ l, L.BoundedFormula (A ⊕ Fin n) l)) fun φ ψ h => eq_of_heq (Sigma.mk.inj h).2).trans
      (BoundedFormula.card_le.trans (max_le (le_max_left _ _) ?_))
  have h₀ : ℵ₀ ≤ max ℵ₀ (max #A L.card) := le_max_left _ _
  rw [lift_id'.{max u v, max u v}, lift_id'.{max u v, max u v}, mk_sum, lift_id'.{0, max u v}]
  refine add_le_of_le h₀ (add_le_of_le h₀ ((le_max_left _ _).trans (le_max_right _ _))
    (((lift_lt_aleph0.2 (mk_lt_aleph0 _)).le).trans h₀))
      ((le_max_right _ _).trans (le_max_right _ _))

/-- The sizes of the families in the definition of `f_T(κ, λ)` are bounded. -/
theorem bddAbove_typeCount : BddAbove {c | ∃ (M : Type (max u v)) (_ : L.Structure M)
    (_ : Nonempty M) (_ : M ⊨ T) (A : Set M) (n : ℕ) (P : Set (Set (L[[A]].Formula (Fin n)))),
      #A = lam ∧ IsTypeFamily kap A P ∧ #P = c} := by
  refine ⟨(2 : Cardinal.{max u v}) ^ max ℵ₀ (max lam L.card), ?_⟩
  rintro _ ⟨M, _, _, _, A, n, P, rfl, -, rfl⟩
  refine (mk_set_le P).trans ?_
  rw [mk_set]
  exact power_le_power_left two_ne_zero (mk_formula_withConstants_le A n)

/-- The trivial upper bound: `f_T(κ, λ) ≤ λ ^ κ` for theories in a countable language. -/
theorem typeCount_le_power (hL : L.card ≤ ℵ₀) (hlam : ℵ₀ ≤ lam) :
    T.typeCount kap lam ≤ lam ^ kap := by
  refine csSup_le' ?_
  rintro _ ⟨M, _, _, _, A, n, P, rfl, hP, rfl⟩
  refine (mk_le_mk_of_subset (t := {p : Set (L[[A]].Formula (Fin n)) | #p ≤ kap})
    fun p hp => hP.card_le p hp).trans
      ((mk_bounded_set_le _ _).trans (power_le_power_right (max_le ?_ hlam)))
  exact (mk_formula_withConstants_le A n).trans (max_le hlam (max_le le_rfl (hL.trans hlam)))

variable {𝕄 : Type (max u v)} [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T]
  {Φ : ∀ q, L.Formula (Fin n ⊕ Fin (m (r q)))}

/-- **Lower bounds.** Let `Sᵢ` be subsets of `Q` with at most `κ` elements, for `i ∈ I`, such that
any finitely many formulas with indices in `Sᵢ` have a common solution, but for `i ≠ j` this is not
true for `Sᵢ ∪ Sⱼ`. If there are at most `λ` tuples of parameters, then `f_T(κ, λ)` is at least the
size of `I`. -/
theorem le_typeCount (hlam : ℵ₀ ≤ lam) (h𝕄 : lam ≤ #𝕄) (hV : #V ≤ lam) (d : ∀ v, Fin (m v) → 𝕄)
    {I : Type (max u v)} (S : I → Set Q) (hS : ∀ i, #(S i) ≤ kap)
    (hcon : ∀ i (F : Finset Q), ↑F ⊆ S i → Solvable Φ d F)
    (hinc : ∀ i j, i ≠ j → ∃ F : Finset Q, ↑F ⊆ S i ∪ S j ∧ ¬ Solvable Φ d F) :
    #I ≤ T.typeCount kap lam := by
  classical
  -- a set of exactly `λ` elements that contains the parameters
  obtain ⟨A, hdA, hA⟩ : ∃ A : Set 𝕄, (∀ v i, d v i ∈ A) ∧ #A = lam := by
    obtain ⟨B, hB⟩ := le_mk_iff_exists_set.1 h𝕄
    refine ⟨B ∪ ⋃ v, range (d v), fun v i => .inr (mem_iUnion.2 ⟨v, i, rfl⟩),
      le_antisymm ((mk_union_le _ _).trans (add_le_of_le hlam hB.le ?_))
        (hB ▸ mk_le_mk_of_subset subset_union_left)⟩
    exact mk_iUnion_le_sum_mk.trans ((sum_le_mk_mul_iSup _).trans (mul_le_of_le hlam hV
      (ciSup_le' fun v => (finite_range (d v)).countable.le_aleph0.trans hlam)))
  -- the formulas with constants for the elements of `A`
  let g (q : Q) : Fin n ⊕ Fin (m (r q)) → A ⊕ Fin n :=
    Sum.elim Sum.inr fun i => Sum.inl ⟨d (r q) i, hdA _ _⟩
  let G (q : Q) : L[[A]].Formula (Fin n) :=
    BoundedFormula.constantsVarsEquiv.symm ((Φ q).relabel (g q))
  have hG (q : Q) (x : Fin n → 𝕄) : (G q).Realize x ↔ (Φ q).Realize (Sum.elim x (d (r q))) := by
    have h : (G q).constantsToVars = (Φ q).relabel (g q) :=
      BoundedFormula.constantsVarsEquiv.apply_symm_apply _
    rw [← Formula.realize_constantsToVars, h, Formula.realize_relabel, Sum.comp_elim]
    rfl
  have hG' {S : Set Q} : IsPartialType A (G '' S) ↔ ∀ F : Finset Q, ↑F ⊆ S → Solvable Φ d F := by
    constructor
    · intro h F hF
      obtain ⟨x, hx⟩ := h (F.image G) (by
        rw [Finset.coe_image]
        exact image_mono hF)
      exact ⟨x, fun q hq => (hG q x).1 (hx _ (Finset.mem_image_of_mem G hq))⟩
    · intro h s hs
      obtain ⟨F, hF, rfl⟩ := Finset.subset_set_image_iff.1 hs
      obtain ⟨x, hx⟩ := h F hF
      refine ⟨x, fun φ hφ => ?_⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hφ
      exact (hG q x).2 (hx q hq)
  have hne (i j : I) (hij : i ≠ j) : ¬ IsPartialType A (G '' S i ∪ G '' S j) := by
    rw [← image_union, hG']
    obtain ⟨F, hF, hF'⟩ := hinc i j hij
    exact fun h => hF' (h F hF)
  have hinj : Function.Injective fun i => G '' S i := by
    intro i j hij
    by_contra h
    refine hne i j h ?_
    rw [← show G '' S i = G '' S j from hij, union_self]
    exact hG'.2 (hcon i)
  rw [← mk_range_eq _ hinj]
  refine le_csSup bddAbove_typeCount ⟨𝕄, inferInstance, inferInstance, inferInstance, A, n,
    range fun i => G '' S i, hA, ⟨?_, ?_, ?_⟩, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact hG'.2 (hcon i)
  · rintro _ ⟨i, rfl⟩
    exact mk_image_le.trans (hS i)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hne i j fun h => hij (h ▸ rfl)

/-- Every model of a theory without finite models has an elementary extension that is a monster
model for a regular cardinal above `λ`. It has more than `λ` elements. -/
theorem exists_bigMonster_extension (hinf : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M]
    [M ⊨ T], Infinite M) (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T]
    (lam : Cardinal.{max u v}) :
    ∃ (𝕄 : Type (max u v)) (_ : L.Structure 𝕄) (_ : Nonempty 𝕄) (_ : 𝕄 ⊨ T) (_ : M ↪ₑ[L] 𝕄)
      (κ : Cardinal.{max u v}) (_ : BigMonster L κ 𝕄) (_ : RegularUncountable κ),
        lam < κ ∧ lam ≤ #𝕄 := by
  obtain ⟨𝕄, _, f, κ, _, _, -, hα⟩ :=
    exists_elementaryEmbedding_bigMonster.{u, v, max u v, max u v} (L := L) M ∅ lam.out
  have : Nonempty 𝕄 := .map f inferInstance
  have : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  have hlam : lam < κ := by
    have := SmallerThan.mk_lt κ lam.out
    rwa [mk_out] at this
  have := hinf 𝕄
  exact ⟨𝕄, inferInstance, inferInstance, inferInstance, f, κ, inferInstance, inferInstance, hlam,
    hlam.le.trans ((BigMonster.isSaturated (L := L) (𝕄 := 𝕄)).le_mk
      RegularUncountable.aleph0_lt.le)⟩

end Bounds

end FirstOrder.Language
