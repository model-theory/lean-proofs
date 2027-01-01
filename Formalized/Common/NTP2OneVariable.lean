module

public import Formalized.Common.DividesWith
public import Formalized.Common.Indiscernible
import Formalized.Common.FiniteArrays
import Formalized.Common.NTP2MutuallyIndiscernible
import Formalized.Common.Supersimple
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# The tree property of the second kind for formulas in one variable

A theory that is not NTP₂ has a formula `φ(x; y)` with the tree property of the second kind such
that `x` is a single variable. This is a theorem of A. Chernikov, *Theories without the tree
property of the second kind*, Ann. Pure Appl. Logic 165 (2014), 695–723; see Corollary 2.9 and Lemma
3.2 there.

* `FirstOrder.Language.MutuallyIndiscernible.exists_isIndiscernibleSeq_union`: suppose that no
  formula in one variable `x` has TP₂. Then, in an array with many mutually indiscernible rows and
  for a given element `c`, one of the rows can be replaced by a conjugate that is indiscernible also
  over `c`.
* `FirstOrder.Language.Theory.HasTreePropertyTwo.curry`: under the same assumption, if `φ(x, x'; y)`
  has TP₂ for the tuple `(x, x')` of variables, then `φ(x'; x, y)` has TP₂ for the tuple `x'`.
* `FirstOrder.Language.Theory.exists_hasTreePropertyTwo_fin_one`: **the theorem**.
-/

@[expose] public section

universe u v w u₁ u₂ u₃ u₄

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory}

/-! ### Auxiliary lemmas -/

/-- **Pigeonhole principle.** If the infinite type `I` has more elements than the type `X`, then
every function from `I` to `X` is constant on an infinite subset of `I`. -/
theorem exists_embedding_nat_of_mk_lt {I : Type u₁} {X : Type u₂} [Infinite I] (f : I → X)
    (h : lift.{u₁} #X < lift.{u₂} #I) : ∃ (x : X) (g : ℕ ↪ I), ∀ l, f (g l) = x := by
  obtain ⟨⟨x⟩, hx⟩ := Cardinal.exists_infinite_fiber
    (fun i : ULift.{u₂} I => ULift.up.{u₁} (f i.down)) (by simpa only [mk_uLift] using h)
  let g := Infinite.natEmbedding ((fun i : ULift.{u₂} I => ULift.up.{u₁} (f i.down)) ⁻¹' {⟨x⟩})
  exact ⟨x, ⟨fun l => (g l).1.down, fun l l' hl => g.injective (Subtype.ext (ULift.ext hl))⟩,
    fun l => congrArg ULift.down (g l).2⟩

section Arrays

variable {I : Type u₁} {J : Type u₂} {β : Type u₃} [LinearOrder J]

/-- An elementary embedding preserves that the rows of an array are mutually indiscernible. -/
theorem MutuallyIndiscernible.map {M : Type w} {N : Type u₄} [L.Structure M] [L.Structure N]
    (f : M ↪ₑ[L] N) {A : Set M} {a : I → J → β → M} (h : L.MutuallyIndiscernible A a) :
    L.MutuallyIndiscernible (f '' A) fun i j => f ∘ a i j := by
  intro i
  refine isIndiscernibleSeq_iff_sameTypeOver.2 fun n g g' hg hg' => ?_
  have := (sameTypeOver_comp_iff f).2 (isIndiscernibleSeq_iff_sameTypeOver.1 (h i) n g g' hg hg')
  convert this using 1
  · rw [image_union]
    congr 1
    ext m
    constructor
    · rintro ⟨i', hi', j, y, rfl⟩
      exact ⟨_, ⟨i', hi', j, y, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i', hi', j, y, rfl⟩, rfl⟩
      exact ⟨i', hi', j, y, rfl⟩
  · rfl
  · rfl

/-- Some of the rows of an array with mutually indiscernible rows are mutually indiscernible also
over the entries of all other rows. -/
theorem MutuallyIndiscernible.comp_union {M : Type w} [L.Structure M] {I' : Type u₄} {A B : Set M}
    {a : I → J → β → M} (h : L.MutuallyIndiscernible A a) {g : I' → I}
    (hg : Function.Injective g) (hB : ∀ x ∈ B, x ∈ A ∨ ∃ i, i ∉ range g ∧ ∃ j y, a i j y = x) :
    L.MutuallyIndiscernible B fun i => a (g i) := by
  refine fun i => (h (g i)).mono ?_
  rintro x (hx | ⟨i', hi', j, y, rfl⟩)
  · obtain hx | ⟨i', hi', j, y, rfl⟩ := hB x hx
    · exact .inl hx
    · exact .inr ⟨i', fun h => hi' ⟨i, h.symm⟩, j, y, rfl⟩
  · exact .inr ⟨g i', hg.ne hi', j, y, rfl⟩

end Arrays

/-- Suppose that no formula `ψ(x; y)` in a single variable `x` has TP₂ in the theory `T`. Let
`(a i j)` be an array of finite tuples in a monster model of `T` whose rows are mutually
indiscernible over the small set `D`, and suppose that there are more rows than formulas. Let `c` be
an element. Then there are a row `i` and a conjugate `a'` of this row over `D` with the same first
member such that `a'` is indiscernible over `D` and `c`. -/
theorem MutuallyIndiscernible.exists_isIndiscernibleSeq_union
    (hT : ∀ (m : ℕ) (ψ : L.Formula (Fin 1 ⊕ Fin m)), ¬ T.HasTreePropertyTwo ψ) {𝕄 : Type w}
    [L.Structure 𝕄] {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [Nonempty 𝕄]
    [𝕄 ⊨ T] {I : Type w} [SmallerThan κ I] (hI : ℵ₀ < #I)
    (hI' : lift.{w} L.card < lift.{max u v} #I) {β : Type u₂} [Finite β] {D : Set 𝕄}
    [SmallerThan κ D] {a : I → ℕ → β → 𝕄}
    (ha : L.MutuallyIndiscernible D a) (c : Fin 1 → 𝕄) :
    ∃ (i : I) (a' : ℕ → β → 𝕄), (∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes D ∧ ∀ j, σ ∘ a i j = a' j) ∧
      a' 0 = a i 0 ∧ L.IsIndiscernibleSeq (D ∪ range c) a' := by
  classical
  by_contra H
  -- for every row there are a formula and a number that show that the row cannot be moved
  have hfail (i : I) : ∃ p : (Σ m : ℕ, L.Formula (Fin 1 ⊕ Fin m)) × ℕ, ∃ g : Fin p.1.1 → D ⊕ β,
      p.1.2.Realize (Sum.elim c (Sum.elim (↑) (a i 0) ∘ g)) ∧
      ∀ s : Finset ℕ, s.card = p.2 → ¬ ∃ x : Fin 1 → 𝕄, ∀ j ∈ s,
        p.1.2.Realize (Sum.elim x (Sum.elim (↑) (a i j) ∘ g)) := by
    by_contra Hi
    have hi : L.IsIndiscernibleSeq D (a i) := (ha i).mono subset_union_left
    obtain ⟨σ, hσ, hσa⟩ := hi.exists_fixes_of_forall_exists (A := range c) fun n m φ x g hx hφ => by
      by_contra hno
      choose f hf using hx
      obtain rfl : c ∘ f = x := funext hf
      have hψ (y : Fin 1 → 𝕄) (z : Fin m → 𝕄) : (φ.relabel (Sum.map f id)).Realize
          (Sum.elim y z) ↔ φ.Realize (Sum.elim (y ∘ f) z) := by
        rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
      have hs : L.IsIndiscernibleSeq D fun j => Sum.elim ((↑) : D → 𝕄) (a i j) ∘ g :=
        (hi.mono (by simp)).sumElim_const.comp_right g
      obtain ⟨k, hk⟩ := hs.exists_card (φ := φ.relabel (Sum.map f id))
        fun ⟨y, hy⟩ => hno ⟨y ∘ f, fun j => (hψ _ _).1 (hy j)⟩
      exact Hi ⟨⟨⟨m, φ.relabel (Sum.map f id)⟩, k⟩, g, (hψ _ _).2 hφ, hk⟩
    exact H ⟨i, fun j => σ ∘ a i j, ⟨σ, hσ.mono subset_union_left, fun _ => rfl⟩,
      Equiv.fixes_range_iff.1 (hσ.mono subset_union_right), hσa⟩
  choose p hp using hfail
  have : Infinite I := infinite_iff.2 hI.le
  -- infinitely many rows with the same formula and the same number
  obtain ⟨⟨⟨m, ψ⟩, k⟩, e, he⟩ := exists_embedding_nat_of_mk_lt p (by
    refine (lift_le.2 (mk_formula_prod_nat_le L 1)).trans_lt ?_
    rw [lift_max, lift_aleph0]
    exact max_lt (aleph0_lt_lift.2 hI) hI')
  have key (l : ℕ) : ∃ g : Fin m → D ⊕ β, ψ.Realize (Sum.elim c (Sum.elim (↑) (a (e l) 0) ∘ g)) ∧
      ∀ s : Finset ℕ, s.card = k → ¬ ∃ x : Fin 1 → 𝕄, ∀ j ∈ s,
        ψ.Realize (Sum.elim x (Sum.elim (↑) (a (e l) j) ∘ g)) := by
    have := hp (e l)
    rwa [he l] at this
  choose g hg hk using key
  refine hT m ψ (Formula.HasTreePropertyTwoIn.hasTreePropertyTwo (N := 𝕄)
    ⟨k, fun l j => Sum.elim (↑) (a (e l) j) ∘ g l, hk, fun f r => ?_⟩)
  -- all paths through the rows are conjugate over `D`
  obtain ⟨σ, hσ, hσa⟩ := conjOver_iff_sameTypeOver.2 (ha.sameTypeOver (K := Unit)
    (e := fun _ _ => 0) (e' := fun i _ => Function.extend e f 0 i) fun _ _ _ => by simp)
  refine ⟨σ ∘ c, fun l _ => ?_⟩
  have h₁ : σ ∘ Sum.elim ((↑) : D → 𝕄) (a (e l) 0) = Sum.elim (↑) (a (e l) (f l)) := by
    funext x
    rcases x with x | y
    · exact hσ x x.2
    · refine (congrFun hσa (e l, (), y)).trans ?_
      simp only [e.injective.extend_apply, Sum.elim_inr]
  change ψ.Realize (Sum.elim (σ ∘ c) (Sum.elim (↑) (a (e l) (f l)) ∘ g l))
  rw [← h₁, Function.comp_assoc, ← Sum.comp_elim, StrongHomClass.realize_formula]
  exact hg l

/-- **Many rows.** Suppose that no formula in a single variable has TP₂ in the theory `T`. Let
`(a i j)` be an array of finite tuples in a monster model of `T` whose rows are mutually
indiscernible over the small set `D`, and suppose that there are more rows than formulas. Let `c` be
an element. Then for every number `N` there are conjugates `a' 0, …, a' (N - 1)` of `N` rows
`a (e 0), …, a (e (N - 1))` such that all paths `(a' s (f s))` through the new rows are conjugate
over `D` and `c` to the tuple `(a (e s) 0)` of the first members of the old rows. -/
theorem MutuallyIndiscernible.exists_rows
    (hT : ∀ (m : ℕ) (ψ : L.Formula (Fin 1 ⊕ Fin m)), ¬ T.HasTreePropertyTwo ψ) {𝕄 : Type w}
    [L.Structure 𝕄] {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [Nonempty 𝕄]
    [𝕄 ⊨ T] {I : Type w} [SmallerThan κ I] (hI : ℵ₀ < #I)
    (hI' : lift.{w} L.card < lift.{max u v} #I) {β : Type u₂} [Finite β] (c : Fin 1 → 𝕄) (N : ℕ) :
    ∀ {D : Set 𝕄} [SmallerThan κ D] {a : I → ℕ → β → 𝕄}, L.MutuallyIndiscernible D a →
      ∃ (e : Fin N → I) (a' : Fin N → ℕ → β → 𝕄),
        (∀ s, ∃ σ : 𝕄 ≃[L] 𝕄, ∀ j, σ ∘ a (e s) j = a' s j) ∧
        ∀ f : Fin N → ℕ, ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (D ∪ range c) ∧
          ∀ s, σ ∘ a (e s) 0 = a' s (f s) := by
  induction N with
  | zero =>
    exact fun _ => ⟨Fin.elim0, Fin.elim0, fun s => s.elim0,
      fun _ => ⟨.refl L 𝕄, .refl _, fun s => s.elim0⟩⟩
  | succ N ih =>
    intro D _ a ha
    -- we divide the rows into two parts
    obtain ⟨ε⟩ : Nonempty (I ⊕ I ≃ I) := Cardinal.eq.1 (by rw [mk_sum, lift_id, add_eq_self hI.le])
    have h₁ : L.MutuallyIndiscernible
        (D ∪ range fun p : I × ℕ × β => a (ε (.inr p.1)) p.2.1 p.2.2) fun i => a (ε (.inl i)) := by
      refine ha.comp_union (g := fun i => ε (.inl i)) (ε.injective.comp Sum.inl_injective) ?_
      rintro _ (hx | ⟨⟨i, j, y⟩, rfl⟩)
      · exact .inl hx
      · exact .inr ⟨ε (.inr i), fun ⟨i', h⟩ => Sum.inl_ne_inr (ε.injective h), j, y, rfl⟩
    -- we change one row of the first part
    obtain ⟨i₀, b, ⟨σ, hσ, hσb⟩, hb₀, hb⟩ := h₁.exists_isIndiscernibleSeq_union hT hI hI' c
    -- the rows of the second part are mutually indiscernible over the new row
    have h₂ : L.MutuallyIndiscernible (D ∪ range fun p : ℕ × β => b p.1 p.2)
        fun i => a (ε (.inr i)) := by
      have := (ha.comp_union (g := fun i => ε (.inr i)) (ε.injective.comp Sum.inr_injective)
        (B := D ∪ range fun p : ℕ × β => a (ε (.inl i₀)) p.1 p.2) (by
          rintro _ (hx | ⟨⟨j, y⟩, rfl⟩)
          · exact .inl hx
          · exact .inr ⟨ε (.inl i₀), fun ⟨i', h⟩ => Sum.inr_ne_inl (ε.injective h), j, y, rfl⟩)).map
        σ.toElementaryEmbedding
      convert this using 1
      · rw [image_union, ← range_comp]
        congr 1
        · exact ((hσ.mono subset_union_left).image_eq).symm
        · exact congrArg range (funext fun p => (congrFun (hσb p.1) p.2).symm)
      · funext i j y
        exact (hσ _ (.inr ⟨(i, j, y), rfl⟩)).symm
    obtain ⟨e, a', he, h⟩ := ih h₂
    refine ⟨Fin.cons (ε (.inl i₀)) fun s => ε (.inr (e s)), Fin.cons b a',
      Fin.cases ⟨σ, hσb⟩ he, fun f => ?_⟩
    obtain ⟨τ₁, hτ₁, hτ₁b⟩ := hb.conjOver 0 (f 0)
    obtain ⟨τ₂, hτ₂, hτ₂a⟩ := h fun s => f s.succ
    refine ⟨τ₂.comp τ₁, (hτ₂.mono ?_).comp (hτ₁.mono ?_), Fin.cases ?_ fun s => ?_⟩
    · exact union_subset_union_left _ subset_union_left
    · exact union_subset_union_left _ subset_union_left
    · rw [Equiv.comp_comp, Fin.cons_zero, Fin.cons_zero, ← hb₀, hτ₁b]
      exact hτ₂.comp_eq fun y => .inl (.inr ⟨(f 0, y), rfl⟩)
    · rw [Equiv.comp_comp, Fin.cons_succ, Fin.cons_succ, ← hτ₂a s]
      exact congrArg (τ₂ ∘ ·) (hτ₁.comp_eq fun y => .inl (.inr ⟨(e s, 0, y), rfl⟩))

/-- **An array in a monster model.** Let `φ(x; y)` have the tree property of the second kind in the
structure `M`. Then for all types `I` and all linear orders `J` there are a monster model `𝕄` that
is an elementary extension of `M`, an array of tuples `b i j` in `𝕄`, for `i ∈ I` and `j ∈ J`, and a
number `k` such that
* the rows of the array are mutually indiscernible;
* no tuple of `𝕄` satisfies `k` of the formulas `φ(x; b i j)` that belong to one row;
* for every choice of one formula in each row some tuple of `𝕄` satisfies all chosen formulas.

The type `I` is small in comparison to `𝕄`. -/
theorem Formula.HasTreePropertyTwoIn.exists_bigMonster {α : Type u₁} {β : Type u₂} [Finite α]
    {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M] [Nonempty M]
    (h : φ.HasTreePropertyTwoIn M) (I : Type u₃) (J : Type u₄) [LinearOrder J] :
    ∃ (κ : Cardinal.{max u v w u₂ u₃ u₄}) (𝕄 : Type (max u v w u₂ u₃ u₄)) (_ : L.Structure 𝕄)
      (_ : M ↪ₑ[L] 𝕄) (k : ℕ) (b : I → J → β → 𝕄),
      RegularUncountable κ ∧ BigMonster L κ 𝕄 ∧ SmallerThan κ I ∧ L.MutuallyIndiscernible ∅ b ∧
      (∀ i (s : Finset J), s.card = k →
        ¬ ∃ a : α → 𝕄, ∀ j ∈ s, φ.Realize (Sum.elim a (b i j))) ∧
      ∀ f : I → J, ∃ a : α → 𝕄, ∀ i, φ.Realize (Sum.elim a (b i (f i))) := by
  obtain ⟨N, _, e, k, b, hb, hk, hpath⟩ := h.exists_mutuallyIndiscernible I J
  have : Nonempty N := Nonempty.map e inferInstance
  let μ : Cardinal.{max u v w u₂ u₃ u₄} := max ℵ₀
    (max (lift.{max u v w u₂ u₄} #I) (lift.{max w u₂ u₃ u₄} L.card))
  obtain ⟨𝕄, _, ⟨f⟩, h𝕄⟩ := exists_isMonster.{u, v, max u v w u₂ u₃ u₄, max u v w u₂ u₃ u₄}
    (L := L) N (Order.succ μ)
  refine ⟨Order.succ μ, 𝕄, inferInstance, f.comp e, k, fun i j => f ∘ b i j,
    ⟨isRegular_succ (le_max_left _ _), (le_max_left _ _).trans_lt (Order.lt_succ μ)⟩,
    ⟨h𝕄, ?_⟩, ⟨?_⟩, ?_, fun i s hs => ?_, fun g => ?_⟩
  · simp [μ]
  · simp [μ, HasCardinalLT]
  · simpa only [image_empty] using hb.map f
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := (f.exists_forall_realize_iff φ fun j : s => b i j).1 ⟨x, fun j => hx j j.2⟩
    exact hk i s hs ⟨y, fun j hj => hy ⟨j, hj⟩⟩
  · obtain ⟨x, hx⟩ := hpath g
    refine ⟨f ∘ x, fun i => ?_⟩
    rw [← Sum.comp_elim, f.map_formula]
    exact hx i

/-- Suppose that no formula in a single variable `x` has TP₂ in the theory `T`. If the formula
`φ(x, x'; y)`, where `x` is a single variable, has TP₂ for the tuple `(x, x')`, then the formula
`φ(x'; x, y)` has TP₂ for the tuple `x'`. -/
theorem Theory.HasTreePropertyTwo.curry
    (hT : ∀ (m : ℕ) (ψ : L.Formula (Fin 1 ⊕ Fin m)), ¬ T.HasTreePropertyTwo ψ) {n m : ℕ}
    {φ : L.Formula ((Fin 1 ⊕ Fin n) ⊕ Fin m)} (h : T.HasTreePropertyTwo φ) :
    T.HasTreePropertyTwo (φ.relabel (Sum.elim (Sum.elim (fun i => .inr (.inl i)) .inl)
      fun i => .inr (.inr i)) : L.Formula (Fin n ⊕ (Fin 1 ⊕ Fin m))) := by
  obtain ⟨M, _, _, _, hM⟩ := h
  -- an array with many rows in a monster model, and a solution `d` of all formulas in one column
  let I : Type (max u v) := (Order.succ (max ℵ₀ L.card)).out
  have hI : max ℵ₀ L.card < #I := (Order.lt_succ _).trans_eq (mk_out _).symm
  obtain ⟨κ, 𝕄, _, e, k, b, _, _, _, hb, hk, hpath⟩ := hM.exists_bigMonster I ℕ
  have : Nonempty 𝕄 := Nonempty.map e inferInstance
  have h𝕄 : 𝕄 ⊨ T := e.elementarilyEquivalent.theory_model_iff.1 inferInstance
  obtain ⟨d, hd⟩ := hpath fun _ => 0
  have hφ (x : Fin n → 𝕄) (c : Fin 1 → 𝕄) (y : Fin m → 𝕄) :
      (φ.relabel (Sum.elim (Sum.elim (fun i => .inr (.inl i)) .inl) fun i => .inr (.inr i)) :
        L.Formula (Fin n ⊕ (Fin 1 ⊕ Fin m))).Realize (Sum.elim x (Sum.elim c y)) ↔
          φ.Realize (Sum.elim (Sum.elim c x) y) := by
    rw [Formula.realize_relabel, Sum.comp_elim, Sum.comp_elim]
    rfl
  refine hasTreePropertyTwo_of_forall_exists_isArray (k := k) fun N => ?_
  obtain ⟨g, a, hg, h⟩ := hb.exists_rows hT ((le_max_left _ _).trans_lt hI)
    (lift_lt.2 ((le_max_right _ _).trans_lt hI)) (d ∘ Sum.inl) N
  refine ⟨𝕄, inferInstance, inferInstance, h𝕄, fun s j => Sum.elim (d ∘ Sum.inl) (a s j),
    fun s t ht ⟨x, hx⟩ => ?_, fun f => ?_⟩
  · obtain ⟨σ, hσ⟩ := hg s
    refine hk (g s) (t.map Fin.valEmbedding) (by simpa using ht)
      ⟨σ.symm ∘ Sum.elim (d ∘ Sum.inl) x, fun j hj => ?_⟩
    obtain ⟨j, hj', rfl⟩ := Finset.mem_map.1 hj
    have := (hφ _ _ _).1 (hx j hj')
    rw [← hσ j] at this
    exact (σ.realize_sumElim_symm _ _).2 this
  · obtain ⟨σ, hσ, hσa⟩ := h fun s => f s
    refine ⟨σ ∘ d ∘ Sum.inr, fun s => (hφ _ _ _).2 ?_⟩
    have h₁ : Sum.elim (d ∘ Sum.inl) (σ ∘ d ∘ Sum.inr) = σ ∘ d := by
      funext x
      rcases x with x | x
      · exact (hσ _ (.inr ⟨x, rfl⟩)).symm
      · rfl
    rw [h₁, ← hσa s, ← Sum.comp_elim, StrongHomClass.realize_formula]
    exact hd _

/-- The tree property of the second kind does not depend on the names of the variables. -/
theorem Theory.HasTreePropertyTwo.relabel {α α' β β' : Type} {φ : L.Formula (α ⊕ β)}
    (h : T.HasTreePropertyTwo φ) (e : α ≃ α') (f : β ≃ β') :
    T.HasTreePropertyTwo (φ.relabel (Sum.map e f)) := by
  obtain ⟨M, _, _, _, k, b, hk, hpath⟩ := h
  have hφ (x : α' → M) (y : β → M) : (φ.relabel (Sum.map e f)).Realize
      (Sum.elim x (y ∘ f.symm)) ↔ φ.Realize (Sum.elim (x ∘ e) y) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc, f.symm_comp_self,
      Function.comp_id]
  refine ⟨M, inferInstance, inferInstance, inferInstance, k, fun i j => b i j ∘ f.symm,
    fun i s hs ⟨x, hx⟩ => hk i s hs ⟨x ∘ e, fun j hj => (hφ _ _).1 (hx j hj)⟩, fun g r => ?_⟩
  obtain ⟨x, hx⟩ := hpath g r
  refine ⟨x ∘ e.symm, fun i hi => (hφ _ _).2 ?_⟩
  rw [Function.comp_assoc, e.symm_comp_self, Function.comp_id]
  exact hx i hi

/-- **TP₂ in one variable.** If the theory `T` is not NTP₂, then some formula `φ(x; y)`, where `x`
is a single variable, has the tree property of the second kind in `T`. See A. Chernikov, *Theories
without the tree property of the second kind*, Ann. Pure Appl. Logic 165 (2014), 695–723, Corollary
2.9 and Lemma 3.2. -/
theorem Theory.exists_hasTreePropertyTwo_fin_one (h : ¬ T.IsNTP2) :
    ∃ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)), T.HasTreePropertyTwo φ := by
  by_contra! hT
  refine h fun n => ?_
  induction n with
  | zero =>
    rintro m φ ⟨M, _, _, _, k, b, hk, hpath⟩
    refine hk 0 (Finset.range k) (Finset.card_range k) ⟨Fin.elim0, fun j _ => ?_⟩
    obtain ⟨a, ha⟩ := hpath (fun _ => j) 1
    simpa only [Subsingleton.elim a Fin.elim0] using ha 0 one_pos
  | succ n ih =>
    intro m φ hφ
    have h₁ := (hφ.relabel ((finCongr (Nat.add_comm n 1)).trans finSumFinEquiv.symm)
      (_root_.Equiv.refl _)).curry hT
    exact ih _ _ (h₁.relabel (_root_.Equiv.refl _) finSumFinEquiv)

end FirstOrder.Language
