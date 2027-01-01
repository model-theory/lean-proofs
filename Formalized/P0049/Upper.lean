module

public import Formalized.Common.IndependenceProperty
public import Formalized.Common.OmegaStable.Orbits
public import Formalized.Common.Simple.Supersimple
public import Formalized.P0049.Defs
import Formalized.Common.DividingLines
import Formalized.Common.NSOP1.Transfer
import Formalized.Common.OmegaStable.Stable
import Formalized.Common.OmegaStable.Supersimple
import Formalized.P0049.Amalgamation
import Mathlib.ModelTheory.Skolem

/-!
# Upper bounds for the number of partial types in simple theories

Let `T` be a simple theory in a countable language, and let `κ ≤ λ` be infinite cardinals. We show
that `f_T(κ, λ) ≤ σ μ`, where

* `σ = λ ^ ℵ₀`, and `σ = λ` if `T` is supersimple;
* `μ = 2 ^ κ`, and `μ = 2 ^ ℵ₀` if `T` is NIP, and `μ = ℵ₀` if `T` is ω-stable.

The proof counts tuples `bᵢ` in a monster model such that the types of `bᵢ` over certain subsets
`Cᵢ` of a model `A` of size `λ` are pairwise inconsistent. Every tuple `bᵢ` is independent from `A`
over a countable subset of `A`, and over a finite subset if `T` is supersimple. There are `σ`
possibilities for these subsets. Each of them is contained in a countable model `M ⊆ A`, and there
are at most `μ` tuples `bᵢ` that are independent from `A` over `M`, by the results in
`Formalized.P0049.Amalgamation`.

* `FirstOrder.Language.IsPartialType.exists_realize`,
  `FirstOrder.Language.isPartialType_of_realize`: partial types are the sets of formulas that are
  realized in some elementary extension.
* `FirstOrder.Language.Theory.typeCount_le_of_forall_monster`: an upper bound for `f_T(κ, λ)` can be
  proved in monster models.
-/

public section

universe u v w

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

section Transfer

/-- Every formula with parameters from `A` depends only on finitely many of them: there is a finite
set `C` of elements of `A` such that in every elementary extension any two tuples with the same type
over `C` satisfy the same one of the formulas `φ` and `¬ φ`. -/
theorem exists_finite_constants {M : Type w} [L.Structure M] {A : Set M} {n : ℕ}
    (φ : L[[A]].Formula (Fin n)) : ∃ C : Set A, C.Finite ∧
      ∀ (N : Type w) [L.Structure N] (f : M ↪ₑ[L] N) (x y : Fin n → N),
        L.SameTypeOver ((fun a : A => f a) '' C) x y →
          (φ.constantsToVars.Realize (Sum.elim (fun a : A => f a) x) ↔
            φ.constantsToVars.Realize (Sum.elim (fun a : A => f a) y)) := by
  obtain ⟨r, m, g, h, φ', -, -, hφ'⟩ := Formula.exists_fin_sum (φ.constantsToVars)
  refine ⟨range g, finite_range g, fun N _ f x y hxy => ?_⟩
  rw [hφ', hφ']
  have key := hxy.realize_iff (φ'.relabel (Sum.elim Sum.inr (Sum.inl ∘ h)))
    ((fun a : A => f a) ∘ g) fun i => ⟨g i, mem_range_self i, rfl⟩
  rwa [Formula.realize_relabel, Formula.realize_relabel, Sum.comp_elim, Sum.comp_elim] at key

/-- A partial type over `A` is realized in every monster model that is an elementary extension. -/
theorem IsPartialType.exists_realize {M 𝕄 : Type w} [L.Structure M] [L.Structure 𝕄]
    {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] {A : Set M} [SmallerThan κ A]
    {n : ℕ} {p : Set (L[[A]].Formula (Fin n))} (hp : IsPartialType A p) (f : M ↪ₑ[L] 𝕄) :
    ∃ x : Fin n → 𝕄, ∀ φ ∈ p,
      φ.constantsToVars.Realize (Sum.elim (fun a : A => f a) x) := by
  classical
  obtain ⟨x, hx⟩ := exists_forall_realize_of_finset (κ := κ) (I := p) (d := fun a : A => f a)
    (φ := fun φ => φ.1.constantsToVars.relabel Sum.swap) fun s => by
      obtain ⟨x, hx⟩ := hp (s.image (↑)) (by
        rw [Finset.coe_image]
        rintro _ ⟨φ, -, rfl⟩
        exact φ.2)
      refine ⟨f ∘ x, fun φ hφ => ?_⟩
      rw [Formula.realize_relabel, Sum.elim_swap, show (fun a : A => f a) = f ∘ (↑) from rfl,
        ← Sum.comp_elim, f.map_formula, Formula.realize_constantsToVars]
      exact hx φ (Finset.mem_image_of_mem _ hφ)
  refine ⟨x, fun φ hφ => ?_⟩
  have := hx ⟨φ, hφ⟩
  rwa [Formula.realize_relabel, Sum.elim_swap] at this

/-- A set of formulas with parameters from `A` that is realized in some elementary extension is a
partial type. -/
theorem isPartialType_of_realize {M : Type w} [L.Structure M] {A : Set M} {n : ℕ}
    {p : Set (L[[A]].Formula (Fin n))} {N : Type*} [L.Structure N] (f : M ↪ₑ[L] N) {x : Fin n → N}
    (hx : ∀ φ ∈ p, φ.constantsToVars.Realize (Sum.elim (fun a : A => f a) x)) :
    IsPartialType A p := by
  intro s hs
  obtain ⟨x', hx'⟩ := f.exists_forall_realize (s := s)
    (φ := fun φ => φ.constantsToVars.relabel Sum.swap) (b := fun _ (a : A) => (a : M)) (a := x)
    fun φ hφ => by
      rw [Formula.realize_relabel, Sum.elim_swap]
      exact hx φ (hs hφ)
  refine ⟨x', fun φ hφ => Formula.realize_constantsToVars.1 ?_⟩
  have := hx' φ hφ
  rwa [Formula.realize_relabel, Sum.elim_swap] at this

/-- To prove an upper bound for `f_T(κ, λ)` it is enough to count tuples in monster models. Let `A`
be a model of size `λ`, and for every index `i` let `bᵢ` be a finite tuple and `cᵢ` a family of `κ`
elements of `A`, such that for `i ≠ j` the type of `bᵢ` over `cᵢ` and the type of `bⱼ` over `cⱼ`
have no common realization. -/
theorem Theory.typeCount_le_of_forall_monster (hL : L.card ≤ ℵ₀) {T : L.Theory}
    {kap lam bound : Cardinal.{max u v}} (hkap : ℵ₀ ≤ kap) (hle : kap ≤ lam)
    (h : ∀ (𝕄 : Type (max u v)) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T] (κ : Cardinal.{max u v})
      [BigMonster L κ 𝕄] [RegularUncountable κ] (A : Set 𝕄) [IsModelSet L A] [SmallerThan κ A],
      #A = lam → ∀ (K : Type (max u v)), #K = kap → ∀ (I : Type (max u v)) (n : ℕ)
        (b : I → Fin n → 𝕄) (c : I → K → 𝕄), (∀ i k, c i k ∈ A) →
          (∀ i j, i ≠ j →
            ¬ ∃ x, L.ConjOver (range (c i)) (b i) x ∧ L.ConjOver (range (c j)) (b j) x) →
              #I ≤ bound) :
    T.typeCount kap lam ≤ bound := by
  refine csSup_le' ?_
  rintro _ ⟨M, _, _, _, A₀, n, P, hA₀, hP, rfl⟩
  have hlam : ℵ₀ ≤ lam := hkap.trans hle
  obtain ⟨𝕄, _, f, κ, _, _, _, -⟩ :=
    exists_elementaryEmbedding_bigMonster.{u, v, max u v, 0} (L := L) M A₀ (Fin 0)
  have : Nonempty 𝕄 := .map f inferInstance
  have : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  -- a model of size `λ` that contains the parameters
  have hfA₀ : #(f '' A₀) = lam := by rw [mk_image_eq f.injective, hA₀]
  obtain ⟨S, hS, hSlam⟩ := exists_elementarySubstructure_card_eq L (f '' A₀) lam hlam
    (lift_le.2 hfA₀.le) ((lift_le_aleph0.2 hL).trans (aleph0_le_lift.2 hlam))
    (lift_le.2 (hfA₀ ▸ mk_set_le _))
  replace hSlam : #S = lam := lift_injective hSlam
  have hSκ : SmallerThan κ (S : Set 𝕄) := .of_mk_lt (by
    change #S < κ
    rw [hSlam, ← hfA₀]
    exact SmallerThan.mk_lt κ _)
  have hSM : IsModelSet L (S : Set 𝕄) := ⟨S, rfl⟩
  have hA₀κ : SmallerThan κ A₀ := .of_mk_lt (by
    rw [hA₀, ← hfA₀]
    exact SmallerThan.mk_lt κ _)
  obtain ⟨a₀⟩ : Nonempty A₀ := mk_ne_zero_iff.1 (hA₀ ▸ (aleph0_pos.trans_le hlam).ne')
  choose b hb using fun p : P => (hP.isPartialType p p.2).exists_realize (κ := κ) f
  -- the parameters that occur in `p`
  choose C hC hCf using fun φ : L[[A₀]].Formula (Fin n) => exists_finite_constants φ
  have hc (p : P) : ∃ c : kap.out → 𝕄,
      range c = insert (f a₀) (⋃ φ : p.1, (fun a : A₀ => f a) '' C φ) := by
    refine exists_range_eq_of_mk_le (insert_nonempty _ _) ?_
    rw [mk_out]
    refine mk_insert_le.trans (add_le_of_le hkap ?_ (one_le_aleph0.trans hkap))
    refine mk_iUnion_le_sum_mk.trans ((sum_le_mk_mul_iSup _).trans
      (mul_le_of_le hkap (hP.card_le p p.2) (ciSup_le' fun φ => ?_)))
    exact (((hC φ).image _).countable.le_aleph0).trans hkap
  choose c hc using hc
  refine h 𝕄 κ S hSlam kap.out (mk_out _) P n b c (fun p k => ?_) fun p q hpq ⟨x, hxp, hxq⟩ => ?_
  · have : c p k ∈ insert (f a₀) (⋃ φ : p.1, (fun a : A₀ => f a) '' C φ) :=
      hc p ▸ mem_range_self k
    refine hS ((insert_subset (mem_image_of_mem _ a₀.2) (iUnion_subset fun φ => ?_)) this)
    rintro _ ⟨a, -, rfl⟩
    exact mem_image_of_mem _ a.2
  · have key (p : P) (hx : L.ConjOver (range (c p)) (b p) x) (φ : L[[A₀]].Formula (Fin n))
        (hφ : φ ∈ p.1) : φ.constantsToVars.Realize (Sum.elim (fun a : A₀ => f a) x) := by
      refine (hCf φ 𝕄 f (b p) x (hx.sameTypeOver.mono ?_)).1 (hb p φ hφ)
      rw [hc]
      exact (subset_iUnion (fun φ : p.1 => (fun a : A₀ => f a) '' C φ) ⟨φ, hφ⟩).trans
        (subset_insert _ _)
    exact hP.inconsistent p p.2 q q.2 (fun h => hpq (Subtype.ext h))
      (isPartialType_of_realize f fun φ hφ => hφ.elim (key p hxp φ) (key q hxq φ))

end Transfer

namespace Theory

variable {T : L.Theory} {kap lam σ μ : Cardinal.{max u v}}

/-! ### Bases and types over countable models -/

/-- In every monster model of `T` and for every model `A` of size `λ` there is a family of at most
`σ` countable subsets of `A` such that every finite tuple is independent from `A` over one of these
subsets. -/
def HasFewBases (T : L.Theory) (lam σ : Cardinal.{max u v}) : Prop :=
  ∀ (𝕄 : Type (max u v)) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T] (κ : Cardinal.{max u v})
    [BigMonster L κ 𝕄] [RegularUncountable κ] (A : Set 𝕄) [IsModelSet L A] [SmallerThan κ A],
    #A = lam → ∃ (S : Type (max u v)) (E : S → Set 𝕄), #S ≤ σ ∧ (∀ s, E s ⊆ A) ∧
      (∀ s, (E s).Countable) ∧ ∀ (n : ℕ) (b : Fin n → 𝕄), ∃ s, L.ForkIndep (E s) (range b) A

/-- In every monster model of `T` and for all models `M ⊆ A`, where `M` is countable, there are at
most `μ` tuples `bᵢ` that are independent from `A` over `M` and have pairwise inconsistent types
over families of `κ` elements of `A`. -/
def HasFewTypes (T : L.Theory) (kap μ : Cardinal.{max u v}) : Prop :=
  ∀ (𝕄 : Type (max u v)) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T] (κ : Cardinal.{max u v})
    [BigMonster L κ 𝕄] [RegularUncountable κ] (M A : Set 𝕄) [IsModelSet L M] [IsModelSet L A]
    [SmallerThan κ A], M ⊆ A → M.Countable → ∀ (K : Type (max u v)), #K = kap →
      ∀ (I : Type (max u v)) (n : ℕ) (b : I → Fin n → 𝕄) (c : I → K → 𝕄), (∀ i k, c i k ∈ A) →
        (∀ i, L.ForkIndep M (range (b i)) A) → (∀ i j, i ≠ j →
          ¬ ∃ x, L.ConjOver (range (c i)) (b i) x ∧ L.ConjOver (range (c j)) (b j) x) → #I ≤ μ

/-- The number `f_T(κ, λ)` is at most the product of the two bounds. -/
theorem HasFewBases.typeCount_le (h : T.HasFewBases lam σ) (h' : T.HasFewTypes kap μ)
    (hL : L.card ≤ ℵ₀) (hkap : ℵ₀ ≤ kap) (hle : kap ≤ lam) : T.typeCount kap lam ≤ σ * μ := by
  refine typeCount_le_of_forall_monster hL hkap hle fun 𝕄 _ _ _ κ _ _ A _ _ hA K hK I n b c hc
    hinc => ?_
  obtain ⟨S, E, hS, hEA, hE, hb⟩ := h 𝕄 κ A hA
  -- a countable model that contains `E s`
  choose M hM hMc hEM hMA using fun s =>
    exists_isModelSet_mk_le hL (hEA s) le_rfl (hE s).le_aleph0
  choose s hs using fun i => hb n (b i)
  refine (mk_le_mk_mul_of_mk_preimage_le s fun t => ?_).trans (mul_le_mul_left hS μ)
  have := hM t
  refine h' 𝕄 κ (M t) A (hMA t) (le_aleph0_iff_set_countable.1 (hMc t)) K hK _ n (fun i => b i)
    (fun i => c i) (fun i => hc i) (fun i => ?_) fun i j hij => hinc i j (Subtype.coe_ne_coe.2 hij)
  obtain ⟨i, rfl⟩ := i
  exact (hs i).mono_base (hEM _) ((hMA _).trans subset_union_right)

/-- In a simple theory one can take all countable subsets of `A`. -/
theorem IsSimple.hasFewBases (hT : T.IsSimple) (hL : L.card ≤ ℵ₀) :
    T.HasFewBases lam (lam ^ (ℵ₀ : Cardinal.{max u v})) := by
  intro 𝕄 _ _ _ κ _ _ A _ _ hA
  have : IsSimpleIn L 𝕄 := hT.isSimpleIn
  obtain ⟨a₀, ha₀⟩ : A.Nonempty := IsModelSet.nonempty (L := L)
  refine ⟨ULift.{max u v} ℕ → A, fun s => range fun k => (s k : 𝕄), ?_,
    fun s => range_subset_iff.2 fun k => (s k).2, fun s => countable_range _, fun n b => ?_⟩
  · rw [mk_arrow, mk_uLift, mk_nat, hA]
    simp
  · obtain ⟨C, hCA, hC, h⟩ := exists_countable_forkIndep (κ := κ) hL b A
    obtain ⟨s, hs⟩ := (hC.insert a₀).exists_eq_range (insert_nonempty _ _)
    have hsA : insert a₀ C ⊆ A := insert_subset ha₀ hCA
    refine ⟨fun k => ⟨s k.down, hsA (hs ▸ mem_range_self _)⟩, ?_⟩
    have : range (fun k : ULift.{max u v} ℕ => s k.down) = insert a₀ C := by
      rw [hs]
      exact (Equiv.ulift.surjective.range_comp s)
    change L.ForkIndep (range fun k : ULift.{max u v} ℕ => s k.down) _ _
    rw [this]
    exact h.mono_base (subset_insert _ _) (hsA.trans subset_union_right)

/-- In a supersimple theory one can take all finite subsets of `A`. -/
theorem IsSupersimple.hasFewBases (hT : T.IsSupersimple) (hlam : ℵ₀ ≤ lam) :
    T.HasFewBases lam lam := by
  intro 𝕄 _ _ _ κ _ _ A _ _ hA
  have : IsSupersimpleIn L 𝕄 := hT.isSupersimpleIn
  have : Infinite A := infinite_iff.2 (hA ▸ hlam)
  refine ⟨Finset A, fun s => (↑) '' (s : Set A), (mk_finset_of_infinite A).trans_le hA.le,
    fun s => ?_, fun s => (s.finite_toSet.image _).countable, fun n b => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · obtain ⟨C, hCA, hC, h⟩ := IsSupersimpleIn.exists_finite (L := L) (range b) A (finite_range b)
    obtain ⟨C, rfl⟩ := subset_range_iff_exists_image_eq.1 (hCA.trans Subtype.range_coe.superset)
    have hC' : C.Finite := hC.of_finite_image Subtype.val_injective.injOn
    lift C to Finset A using hC'
    exact ⟨C, h⟩

/-- In a simple theory there are at most `2 ^ κ` such tuples. -/
theorem IsSimple.hasFewTypes (hT : T.IsSimple) (hL : L.card ≤ ℵ₀) (hkap : ℵ₀ ≤ kap) :
    T.HasFewTypes kap (2 ^ kap) := by
  rintro 𝕄 _ _ _ κ _ _ M A _ _ _ hMA hM K rfl I n b c hc hb hinc
  have : IsSimpleIn L 𝕄 := hT.isSimpleIn
  have : Infinite K := infinite_iff.2 hkap
  exact mk_le_two_power_of_incompatible hL hMA (hM.le_aleph0.trans hkap) b c hc hb hinc

/-- In a simple NIP theory the types over `A` are determined by their restrictions to `M`. -/
theorem IsSimple.hasFewTypes_of_isNIP (hT : T.IsSimple) (hT' : T.IsNIP)
    (h : ∀ (𝕄 : Type (max u v)) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T] (M : Set 𝕄), M.Countable →
      ∀ n : ℕ, ∃ (S : Type (max u v)) (τ : (Fin n → 𝕄) → S), #S ≤ μ ∧
        ∀ x y, τ x = τ y → L.SameTypeOver M x y) :
    T.HasFewTypes kap μ := by
  intro 𝕄 _ _ _ κ _ _ M A _ _ _ hMA hM K _ I n b c hc hb hinc
  have : IsSimpleIn L 𝕄 := hT.isSimpleIn
  have : SmallerThan κ M := .of_subset hMA
  obtain ⟨S, τ, hS, hτ⟩ := h 𝕄 M hM n
  refine (mk_le_of_injective (f := fun i => τ (b i)) fun i j hij => ?_).trans hS
  by_contra hne
  have h₁ := conjOver_of_forkIndep_of_isNIP hT' (conjOver_iff_sameTypeOver.2 (hτ _ _ hij)) (hb i)
    (hb j)
  have hsub (i : I) : range (c i) ⊆ M ∪ A := (range_subset_iff.2 (hc i)).trans subset_union_right
  exact hinc i j hne ⟨b j, h₁.mono (hsub i), .refl _ _⟩

/-- In a countable language there are at most `2 ^ ℵ₀` types over a countable set. -/
theorem exists_map_sameTypeOver (hL : L.card ≤ ℵ₀) {𝕄 : Type (max u v)} [L.Structure 𝕄]
    {M : Set 𝕄} (hM : M.Countable) (n : ℕ) : ∃ (S : Type (max u v)) (τ : (Fin n → 𝕄) → S),
      #S ≤ 2 ^ (ℵ₀ : Cardinal.{max u v}) ∧ ∀ x y, τ x = τ y → L.SameTypeOver M x y := by
  refine ⟨Set (L.Formula (Fin n ⊕ M)), fun x => {φ | φ.Realize (Sum.elim x (↑))}, ?_,
    fun x y h => fun φ => Set.ext_iff.1 h φ⟩
  rw [mk_set]
  refine power_le_power_left two_ne_zero ((mk_formula_le hL _).trans (max_le le_rfl ?_))
  have := hM.to_subtype
  exact mk_le_aleph0

/-! ### The upper bounds -/

section Bounds

variable (hL : L.card ≤ ℵ₀) (hkap : ℵ₀ ≤ kap) (hle : kap ≤ lam)

include hL hkap hle

/-- If `T` is simple, then `f_T(κ, λ) ≤ λ ^ ℵ₀ + 2 ^ κ`. -/
theorem IsSimple.typeCount_le (hT : T.IsSimple) : T.typeCount kap lam ≤ lam ^ ℵ₀ * 2 ^ kap :=
  (hT.hasFewBases hL).typeCount_le (hT.hasFewTypes hL hkap) hL hkap hle

/-- If `T` is supersimple, then `f_T(κ, λ) ≤ λ + 2 ^ κ`. -/
theorem IsSupersimple.typeCount_le (hT : T.IsSupersimple) :
    T.typeCount kap lam ≤ lam * 2 ^ kap :=
  (hT.hasFewBases (hkap.trans hle)).typeCount_le (hT.isSimple.hasFewTypes hL hkap) hL hkap hle

/-- If `T` is simple and NIP, then `f_T(κ, λ) ≤ λ ^ ℵ₀`. -/
theorem IsSimple.typeCount_le_of_isNIP (hT : T.IsSimple) (hT' : T.IsNIP) :
    T.typeCount kap lam ≤ lam ^ ℵ₀ * 2 ^ ℵ₀ :=
  (hT.hasFewBases hL).typeCount_le (hT.hasFewTypes_of_isNIP hT' fun _ _ _ _ _ hM n =>
    exists_map_sameTypeOver hL hM n) hL hkap hle

/-- If `T` is supersimple and NIP, then `f_T(κ, λ) ≤ λ + 2 ^ ℵ₀`. -/
theorem IsSupersimple.typeCount_le_of_isNIP (hT : T.IsSupersimple) (hT' : T.IsNIP) :
    T.typeCount kap lam ≤ lam * 2 ^ ℵ₀ :=
  (hT.hasFewBases (hkap.trans hle)).typeCount_le (hT.isSimple.hasFewTypes_of_isNIP hT'
    fun _ _ _ _ _ hM n => exists_map_sameTypeOver hL hM n) hL hkap hle

/-- If `T` is ω-stable, then `f_T(κ, λ) ≤ λ`. -/
theorem IsOmegaStable.typeCount_le (hT : T.IsOmegaStable) : T.typeCount kap lam ≤ lam := by
  have hlam := hkap.trans hle
  refine ((hT.isSupersimple.hasFewBases hlam).typeCount_le (μ := ℵ₀)
    (hT.isSimple.hasFewTypes_of_isNIP hT.isStable.isNIP fun 𝕄 _ _ _ M hM n => ?_) hL hkap
    hle).trans (mul_le_of_le hlam le_rfl hlam)
  obtain ⟨g, hg⟩ := hT.exists_seq hM n
  choose i hi using hg
  refine ⟨ULift.{max u v} ℕ, fun x => ⟨i x⟩, by simp, fun x y hxy => ?_⟩
  refine (hi x).trans ?_
  rw [show i x = i y from congrArg ULift.down hxy]
  exact (hi y).symm

end Bounds

end Theory

end FirstOrder.Language
