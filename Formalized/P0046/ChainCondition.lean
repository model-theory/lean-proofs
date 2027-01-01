module

public import Formalized.P0046.StrictLimits
import Formalized.Common.FiniteArrays
import Mathlib.Data.Finset.Sort

/-!
# The chain condition for nonforking in NTP₂ theories

Let `T` be an NTP₂ theory, `𝕄` a monster model of `T`, and `M` a small elementary submodel. Let
`(aᵢ)` be a sequence that is indiscernible over `M`, and suppose that the formula `φ(x; a₀)` does
not fork over `M`. Then the formula `φ(x; a₀) ∧ φ(x; a₁)` does not fork over `M`. This is a theorem
of I. Ben Yaacov and A. Chernikov, *An independence theorem for NTP₂ theories*, J. Symb. Log. 79
(2014), 135–153, Proposition 2.8. Here it is stated for solutions: a formula does not fork over `M`
if and only if it has a solution whose type over `M` and the parameters does not fork over `M`.

* `FirstOrder.Language.IsIndiscernibleSeq.exists_fixes_coheirIndep_forkIndep`: a conjugate of an
  indiscernible sequence over `M` that is independent from a given small set in two ways.
* `FirstOrder.Language.IsIndiscernibleSeq.exists_realize_forkIndep`: **the chain condition**.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}}
  [BigMonster L κ 𝕄] [RegularUncountable κ] {M : Set 𝕄} [IsModelSet L M] [SmallerThan κ M]

include κ

/-- Let `T` be an NTP₂ theory, let `(aᵢ)` be a sequence that is indiscernible over the model `M`,
and let `D` be a small set. Then there is a conjugate `J` of the sequence over `M` such that
* `J` is indiscernible over `M ∪ D`;
* the type of `J` over `M ∪ D` is finitely satisfiable in `M`;
* the type of `D` over `M ∪ J` does not fork over `M`. -/
theorem IsIndiscernibleSeq.exists_fixes_coheirIndep_forkIndep (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    {γ : Type u₁} [SmallerThan κ γ] {a : ℕ → γ → 𝕄} (ha : L.IsIndiscernibleSeq M a) (D : Set 𝕄)
    [SmallerThan κ D] :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes M ∧ L.IsIndiscernibleSeq (M ∪ D) (fun i => σ ∘ a i) ∧
      L.CoheirIndep M (entries (fun i => σ ∘ a i) univ) D ∧
      L.ForkIndep M D (entries (fun i => σ ∘ a i) univ) := by
  -- a conjugate of the sequence that realizes the limit over `M ∪ D` of a strict ultrafilter
  obtain ⟨𝒰, h𝒰, hb⟩ := exists_isStrictOver (M := M) hT fun p : ℕ × γ => a p.1 p.2
  obtain ⟨c, hc⟩ := exists_realizesLimit L 𝒰 (M ∪ D)
  obtain ⟨σ, hσ, hσc⟩ := hb.conjOver (hc.mono subset_union_left)
  have hrange : range c = entries (fun i => σ ∘ a i) univ := by
    rw [← hσc, entries_univ]
    rfl
  have ha' : L.IsIndiscernibleSeq M fun i => σ ∘ a i := by
    simpa only [hσ.image_eq] using ha.image σ
  -- an indiscernible sequence over `M ∪ D` that is extracted from this conjugate
  obtain ⟨b, hb'⟩ := exists_isExtraction L (fun i => σ ∘ a i) (M ∪ D)
  obtain ⟨τ, hτ, hτb⟩ := hb'.exists_fixes ha' subset_union_left
  obtain rfl : (fun i => (τ.comp σ) ∘ a i) = b := funext fun i => by rw [Equiv.comp_comp, hτb]
  refine ⟨τ.comp σ, hτ.comp hσ, hb'.isIndiscernibleSeq, ?_, ?_⟩
  · simpa only [empty_union] using hb'.indepOf_left subset_union_left subset_union_right
      (empty_subset _) (by
        rw [empty_union, ← hrange]
        exact hc.coheirIndep h𝒰.eventually_mem)
  · simpa only [empty_union] using hb'.indepOf_right (Y := ∅) forkSmall_isInvariant
      (by rwa [union_empty]) subset_union_left subset_union_right (empty_subset _) (by
        rw [empty_union, ← hrange]
        exact h𝒰.forkIndep D inferInstance c hc)

omit [IsModelSet L M] in
/-- Let `J₀, J₁, …` be sequences such that `Jⱼ` is indiscernible over `M` and a small set `Dⱼ` that
contains the sequences before, and the type of `Jⱼ` over `M` and `Dⱼ` is finitely satisfiable in
`M`. Then the increasing tuples of `r` members of the sequences `Jⱼ` form a system of rows over
`M`. -/
theorem isRowSystem_of_isIndiscernibleSeq {γ : Type u₁} [SmallerThan κ γ] {J : ℕ → ℕ → γ → 𝕄}
    {D : ℕ → Set 𝕄} (hD : ∀ j, SmallerThan κ (D j)) (hJD : ∀ i j, i < j → entries (J i) univ ⊆ D j)
    (hJ : ∀ j, L.IsIndiscernibleSeq (M ∪ D j) (J j))
    (hi : ∀ j, L.CoheirIndep M (entries (J j) univ) (D j)) (r : ℕ)
    (p₀ : {p : Fin r → ℕ // StrictMono p}) :
    IsRowSystem L κ M p₀ (fun j p (x : Fin r × γ) => J j (p.1 x.1) x.2) D where
  smallerThan := hD
  range_subset i j hij p := by
    rintro _ ⟨x, rfl⟩
    exact hJD i j hij (apply_mem_entries (mem_univ _) _)
  conjOver j p := by
    have := hD j
    obtain ⟨σ, hσ, h⟩ := (hJ j).exists_fixes (e := p₀.1) (e' := p.1) fun i i' => by
      rw [p₀.2.lt_iff_lt, p.2.lt_iff_lt]
    exact ⟨σ, hσ, funext fun x => congrFun (h x.1) x.2⟩
  coheirIndep j := (hi j).mono_left (by
    rintro _ ⟨x, rfl⟩
    exact apply_mem_entries (mem_univ _) _)

/-- The increasing pair of the numbers `t < t'`. -/
private def natPair {t t' : ℕ} (h : t < t') : {p : Fin 2 → ℕ // StrictMono p} :=
  ⟨![t, t'], Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_one.2 h)⟩

omit [IsModelSet L M] in
/-- The combinatorial part of the chain condition. Let `J₀, J₁, …` be sequences of conjugates of `b`
over `M` such that the pairs of members of the sequences `Jⱼ` form a system of rows over `M`.
Suppose that there is a number `N` such that for all `t < t'` and any `N` of the sequences `Jⱼ` the
formulas `φ(x; Jⱼ t) ∧ φ(x; Jⱼ t')` have no common solution. Then `φ(x; b)` divides over `M`. -/
private theorem Theory.IsNTP2.divides_of_isRowSystem (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄} {J : ℕ → ℕ → Fin m → 𝕄}
    {D : ℕ → Set 𝕄} {p₀ : {p : Fin 2 → ℕ // StrictMono p}} (hp₀ : p₀.1 0 = 0)
    (hJ : IsRowSystem L κ M p₀ (fun j p (x : Fin 2 × Fin m) => J j (p.1 x.1) x.2) D)
    (hb : ∀ j, L.ConjOver M b (J j 0)) {N : ℕ} (hN : ∀ g : ℕ → ℕ, StrictMono g →
      ∀ t t' : ℕ, t < t' → ¬ ∃ x : Fin n → 𝕄, ∀ l < N,
        φ.Realize (Sum.elim x (J (g l) t)) ∧ φ.Realize (Sum.elim x (J (g l) t'))) :
    φ.Divides b M := by
  by_contra hdiv
  -- the conjunction `Φ(x; y₀, y₁, …)` of `N` of the formulas `φ(x; y)` has no large arrays
  let Φ : L.Formula (Fin n ⊕ (Fin N × Fin m)) :=
    Formula.iInf fun l => φ.relabel (Sum.map id (l, ·))
  have hΦ (x : Fin n → 𝕄) (y : Fin N × Fin m → 𝕄) : Φ.Realize (Sum.elim x y) ↔
      ∀ l, φ.Realize (Sum.elim x fun i => y (l, i)) := by
    simp only [Φ, Formula.realize_iInf, Formula.realize_relabel, Sum.elim_comp_map,
      Function.comp_id]
    rfl
  obtain ⟨N', hN'⟩ := hT.exists_forall_not_isArray Φ 2
  -- if `φ(x; b)` does not divide, then there are many sequences whose first members have a common
  -- solution
  obtain ⟨s, hs, x₁, hx₁⟩ : ∃ s : Finset ℕ, s.card = N' * N ∧ ∃ x : Fin n → 𝕄,
      ∀ j ∈ s, φ.Realize (Sum.elim x (J j 0)) := by
    by_contra H
    exact hdiv (Formula.divides_iff_exists_conjOver.2
      ⟨N' * N, fun j => J j 0, hb, fun s hs h => H ⟨s, hs, h⟩⟩)
  obtain ⟨g, hg, hgs⟩ := exists_strictMono_extend (s.orderEmbOfFin hs).strictMono
  have hx₁' (j : ℕ) (hj : j < N' * N) : φ.Realize (Sum.elim x₁ (J (g j) 0)) :=
    hx₁ _ (hgs ⟨j, hj⟩ ▸ s.orderEmbOfFin_mem hs _)
  refine hN' 𝕄 (fun i t x => J (g (i * N + x.1)) t x.2) ⟨fun i s' hs' => ?_, fun f => ?_⟩
  · -- the rows are inconsistent
    have hrow (t t' : Fin N') (htt' : t < t') (x : Fin n → 𝕄)
        (h : Φ.Realize (Sum.elim x fun y => J (g (i * N + y.1)) t y.2))
        (h' : Φ.Realize (Sum.elim x fun y => J (g (i * N + y.1)) t' y.2)) : False :=
      hN (fun l => g (i * N + l)) (hg.comp fun _ _ h => Nat.add_lt_add_left h _) t t' htt'
        ⟨x, fun l hl => ⟨(hΦ _ _).1 h ⟨l, hl⟩, (hΦ _ _).1 h' ⟨l, hl⟩⟩⟩
    obtain ⟨t, t', htt', rfl⟩ := Finset.card_eq_two.1 hs'
    rintro ⟨x, hx⟩
    have h := hx t (by simp)
    have h' := hx t' (by simp)
    rcases lt_or_gt_of_ne htt' with htt' | htt'
    · exact hrow t t' htt' x h h'
    · exact hrow t' t htt' x h' h
  · -- the paths are consistent
    let η (j : ℕ) : ℕ := if h : j / N < N' then f ⟨j / N, h⟩ else 0
    obtain ⟨σ, -, hσ⟩ := (hJ.comp_strictMono hg).exists_fixes_path
      (fun j => natPair (Nat.lt_succ_self (η j))) (N' * N)
    refine ⟨σ ∘ x₁, fun i => (hΦ _ _).2 fun l => ?_⟩
    have hdiv : (i * N + l) / N = i := by
      rw [Nat.mul_comm, Nat.mul_add_div l.pos, Nat.div_eq_of_lt l.2, add_zero]
    have hlt : i * N + l < N' * N := by
      rw [← Nat.div_lt_iff_lt_mul l.pos, hdiv]
      exact i.2
    have hη : η (i * N + l) = f i := by
      simp only [η, hdiv, i.2, dite_true]
    have h₀ : σ ∘ J (g (i * N + l)) 0 = J (g (i * N + l)) (f i) := by
      rw [← hη]
      exact funext fun y => by simpa [hp₀, natPair] using congrFun (hσ _ hlt) (0, y)
    change φ.Realize (Sum.elim (σ ∘ x₁) (J (g (i * N + l)) (f i)))
    rw [← h₀, ← σ.realize_sumElim_symm, Equiv.symm_comp_comp]
    exact hx₁' _ hlt

/-- The chain condition for variables in `Fin n` and `Fin m`. -/
private theorem exists_realize_forkIndep_fin (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] {n m : ℕ}
    {a : ℕ → Fin m → 𝕄} (ha : L.IsIndiscernibleSeq M a) {φ : L.Formula (Fin n ⊕ Fin m)}
    (hφ : ¬ φ.Divides (a 0) M) :
    ∃ x : Fin n → 𝕄, φ.Realize (Sum.elim x (a 0)) ∧ φ.Realize (Sum.elim x (a 1)) ∧
      L.ForkIndep M (range x) (range (a 0) ∪ range (a 1)) := by
  -- the formula `χ(x; y, y') = φ(x; y) ∧ φ(x; y')`
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let pr (u v : Fin m → 𝕄) : Fin (m + m) → 𝕄 := Sum.elim u v ∘ e.symm
  let χ : L.Formula (Fin n ⊕ Fin (m + m)) :=
    φ.relabel (Sum.map id (e ∘ Sum.inl)) ⊓ φ.relabel (Sum.map id (e ∘ Sum.inr))
  have hχ (x : Fin n → 𝕄) (u v : Fin m → 𝕄) : χ.Realize (Sum.elim x (pr u v)) ↔
      φ.Realize (Sum.elim x u) ∧ φ.Realize (Sum.elim x v) := by
    have h₁ : pr u v ∘ e ∘ Sum.inl = u := funext fun i => by simp [pr]
    have h₂ : pr u v ∘ e ∘ Sum.inr = v := funext fun i => by simp [pr]
    simp only [χ, Formula.realize_inf, Formula.realize_relabel, Sum.elim_comp_map, h₁, h₂,
      Function.comp_id]
  have hpr (u v : Fin m → 𝕄) : range (pr u v) = range u ∪ range v := by
    rw [e.symm.surjective.range_comp, Sum.elim_range]
  -- it is enough that this formula does not fork
  suffices h : ¬ χ.Forks (pr (a 0) (a 1)) M by
    obtain ⟨x, hx, hxi⟩ := (forkSmall_isIdealAt M).exists_realize h ∅
    rw [hpr, union_empty] at hxi
    exact ⟨x, ((hχ _ _ _).1 hx).1, ((hχ _ _ _).1 hx).2, hxi⟩
  intro hfork
  obtain ⟨S, hS, hS₀, hSχ⟩ := divides_iff_exists_isIndiscernibleSeq.1 (hfork.divides hT)
  obtain ⟨k, hk⟩ := hS.exists_card hSχ
  -- we choose conjugates `J` of the sequence `a` together with conjugates of the sequence `S` that
  -- start with the first two members of `J`
  obtain ⟨z, hz⟩ := exists_seq_of_forall_smallerThan (κ := κ)
    (Z := (ℕ → Fin m → 𝕄) × (ℕ → Fin (m + m) → 𝕄))
    (fun z => entries z.1 univ ∪ entries z.2 univ) (fun z => inferInstance)
    (Q := fun _ D z => L.ConjOver M (a 0) (z.1 0) ∧ L.IsIndiscernibleSeq (M ∪ D) z.1 ∧
      L.CoheirIndep M (entries z.1 univ) D ∧ z.2 0 = pr (z.1 0) (z.1 1) ∧
      L.IsIndiscernibleSeq (M ∪ D) z.2 ∧ ∀ s : Finset ℕ, s.card = k →
        ¬ ∃ x : Fin n → 𝕄, ∀ t ∈ s, χ.Realize (Sum.elim x (z.2 t))) fun _ D hD => by
      obtain ⟨σ, hσ, hσa, hi, hf⟩ := ha.exists_fixes_coheirIndep_forkIndep hT D
      have h₀ : σ ∘ S 0 = pr (σ ∘ a 0) (σ ∘ a 1) := by
        rw [hS₀]
        simp only [pr, ← Function.comp_assoc, Sum.comp_elim]
      obtain ⟨τ, hτ, hτS⟩ := ForkIndep.exists_fixes_isIndiscernibleSeq (b := fun i => σ ∘ S i)
        (hf.mono_right (by
          rw [h₀, hpr]
          exact union_subset (range_subset_entries (a := fun i => σ ∘ a i) (mem_univ 0))
            (range_subset_entries (a := fun i => σ ∘ a i) (mem_univ 1))))
        (by simpa only [hσ.image_eq] using hS.image σ)
      refine ⟨(fun i => σ ∘ a i, fun i => τ ∘ σ ∘ S i), ⟨σ, hσ, rfl⟩, hσa, hi, ?_, hτS, ?_⟩
      · exact (hτ.comp_eq fun i => .inr (mem_range_self i)).trans h₀
      · rintro s hs ⟨x, hx⟩
        exact hk s hs ⟨(τ.comp σ).symm ∘ x, fun i hi =>
          ((τ.comp σ).realize_sumElim_symm x _).2 (hx i hi)⟩
  let D (j : ℕ) : Set 𝕄 := ⋃ i ∈ Iio j, (entries (z i).1 univ ∪ entries (z i).2 univ)
  have hD (j : ℕ) : SmallerThan κ (D j) := by
    simp only [D]
    rw [biUnion_eq_iUnion]
    infer_instance
  have hsub {i j : ℕ} (hij : i < j) : entries (z i).1 univ ∪ entries (z i).2 univ ⊆ D j :=
    subset_biUnion_of_mem (u := fun i => entries (z i).1 univ ∪ entries (z i).2 univ) hij
  -- the pairs of members of the sequences `J` and the conjugates of `S` form systems of rows
  have hJ := isRowSystem_of_isIndiscernibleSeq hD
    (fun i j hij => subset_union_left.trans (hsub hij)) (fun j => (hz j).2.1)
    (fun j => (hz j).2.2.1) 2 (natPair Nat.zero_lt_one)
  have hS' : IsRowSystem L κ M 0 (fun j => (z j).2) D := by
    refine ⟨hD, fun i j hij t => ?_, fun j t => (hz j).2.2.2.2.1.conjOver 0 t, fun j => ?_⟩
    · exact (range_subset_entries (mem_univ t)).trans (subset_union_right.trans (hsub hij))
    · refine (hz j).2.2.1.mono_left ?_
      rw [(hz j).2.2.2.1, hpr]
      exact union_subset (range_subset_entries (mem_univ 0)) (range_subset_entries (mem_univ 1))
  -- there is a number `N₁` such that the formulas for the members `t` and `t'` of `N₁` of the
  -- sequences `J` have no common solution
  obtain ⟨N₁, hN₁⟩ := hT.exists_forall_isRowSystem (κ := κ) (𝕄 := 𝕄) χ k
  have hpair (g : ℕ → ℕ) (hg : StrictMono g) (t t' : ℕ) (htt' : t < t') : ¬ ∃ x : Fin n → 𝕄,
      ∀ l < N₁, φ.Realize (Sum.elim x ((z (g l)).1 t)) ∧
        φ.Realize (Sum.elim x ((z (g l)).1 t')) := by
    rintro ⟨x, hx⟩
    obtain ⟨σ, -, hσ⟩ := (hJ.comp_strictMono hg).exists_fixes_path (fun _ => natPair htt') N₁
    refine hN₁ M inferInstance _ _ (hS'.comp_strictMono hg) (fun j => (hz (g j)).2.2.2.2.2)
      ⟨σ.symm ∘ x, fun l hl => ?_⟩
    have h₀ : σ ∘ (z (g l)).1 0 = (z (g l)).1 t := funext fun y => congrFun (hσ l hl) (0, y)
    have h₁ : σ ∘ (z (g l)).1 1 = (z (g l)).1 t' := funext fun y => congrFun (hσ l hl) (1, y)
    rw [(hz (g l)).2.2.2.1, hχ, σ.realize_sumElim_symm, σ.realize_sumElim_symm, h₀, h₁]
    exact hx l hl
  exact hφ (Theory.IsNTP2.divides_of_isRowSystem hT rfl hJ (fun j => (hz j).1) hpair)

/-- **The chain condition** for nonforking over a model `M` of an NTP₂ theory. Let `(aᵢ)` be a
sequence that is indiscernible over `M`, and let `x₀` be a solution of `φ(x; a₀)` whose type over
`M` and `a₀` does not fork over `M`. Then there is a common solution of `φ(x; a₀)` and `φ(x; a₁)`
whose type over `M`, `a₀` and `a₁` does not fork over `M`. See I. Ben Yaacov and A. Chernikov, *An
independence theorem for NTP₂ theories*, J. Symb. Log. 79 (2014), 135–153, Proposition 2.8. -/
theorem IsIndiscernibleSeq.exists_realize_forkIndep (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    {α : Type u₁} {β : Type u₂} [Finite α] [Finite β] {a : ℕ → β → 𝕄}
    (ha : L.IsIndiscernibleSeq M a) {φ : L.Formula (α ⊕ β)} {x₀ : α → 𝕄}
    (hφ : φ.Realize (Sum.elim x₀ (a 0))) (hx₀ : L.ForkIndep M (range x₀) (range (a 0))) :
    ∃ x : α → 𝕄, φ.Realize (Sum.elim x (a 0)) ∧ φ.Realize (Sum.elim x (a 1)) ∧
      L.ForkIndep M (range x) (range (a 0) ∪ range (a 1)) := by
  -- we may assume that the variables are `Fin n` and `Fin m`
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin β
  let φ' : L.Formula (Fin n ⊕ Fin m) := φ.relabel (Sum.map e f)
  have hφ' (x : Fin n → 𝕄) (y : β → 𝕄) : φ'.Realize (Sum.elim x (y ∘ f.symm)) ↔
      φ.Realize (Sum.elim (x ∘ e) y) := by
    rw [Formula.realize_relabel, Sum.elim_comp_map]
    simp [Function.comp_def]
  have hr (y : β → 𝕄) : range (y ∘ f.symm) = range y := f.symm.surjective.range_comp y
  obtain ⟨x, h₀, h₁, hx⟩ := exists_realize_forkIndep_fin hT (ha.comp_right f.symm) (φ := φ')
    fun h => hx₀ φ' (x₀ ∘ e.symm) _ (fun i => mem_range_self _) (fun i => .inr (mem_range_self _))
      ((hφ' _ _).2 (by simpa [Function.comp_def] using hφ)) h.forks
  rw [hr, hr] at hx
  exact ⟨x ∘ e, (hφ' _ _).1 h₀, (hφ' _ _).1 h₁, hx.mono_left (range_comp_subset_range _ _)⟩

end FirstOrder.Language
