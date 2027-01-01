module

public import Formalized.Common.NSOP1.Arrays
public import Formalized.Common.NSOP1.Coheir

/-!
# Kim-independence over models: Kim's lemma and symmetry

Let `𝕄` be a monster model in which no formula has the property SOP₁, and let `M` be a small model.

* `FirstOrder.Language.kimSmall`: Kim-dividing over a model `M`, in a finite form. The formula
  `φ(x; b)` Kim-divides over `M` if there is a number `k` such that for all tuples `c₀, …, cₖ₋₁`
  with the type of `b` over `M` for which the type of `cᵢ` over `M` and the earlier ones is finitely
  satisfiable in `M`, no tuple satisfies all formulas `φ(x; cᵢ)`.
* `FirstOrder.Language.kimSmall_iff_of_isCoheirSeq`: **Kim's lemma.** This is the case if and only
  if no tuple satisfies all formulas `φ(x; cᵢ)` for one coheir sequence that starts with `b`, and it
  does not matter which coheir sequence is chosen.
* `FirstOrder.Language.kimSmall_isIdealAt`: a formula that implies a finite disjunction of formulas
  that Kim-divide over `M` also Kim-divides over `M`.
* `FirstOrder.Language.KimIndepModel M A B`: **Kim-independence** over the model `M`: no formula in
  the type of `A` over `M ∪ B` Kim-divides over `M`.
* `FirstOrder.Language.IsCoheirSeq.kimIndepModel`: if a coheir sequence over `M` is indiscernible
  over `M ∪ W`, then `W` and the beginning of the sequence are Kim-independent from the rest.
* `FirstOrder.Language.KimIndepModel.exists_fixes_isIndiscernibleSeq`: the chain condition.
* `FirstOrder.Language.KimIndepModel.exists_isCoheirSeq_isIndiscernibleSeq`: if `A` is
  Kim-independent from the tuple `b` over `M`, then `b` is the first member of a coheir sequence
  over `M` that is indiscernible over `M ∪ A`.
* `FirstOrder.Language.KimIndepModel.symm`: **symmetry.**
* `FirstOrder.Language.typeDefinable_setOf_kimIndepModel`: Kim-independence from a realization of a
  fixed type is type-definable. This follows from symmetry and from a statement on all independence
  relations (`FirstOrder.Language.typeDefinable_setOf_indepOf`).

These theorems are due to I. Kaplan and N. Ramsey, *On Kim-independence*, J. Eur. Math. Soc. 22
(2020). Except for symmetry, the proofs follow Section 3 of the paper (Theorem 3.16,
Proposition 3.19 and Proposition 3.21 in arXiv:1702.03894v2). The proof of symmetry is different:
the paper constructs tree Morley sequences, and here only coheir sequences are used.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {M A B : Set 𝕄} {γ : Type u₁}

/-! ### Kim-dividing over a model -/

variable (L 𝕄) in
/-- The formula `φ(x; b)` **Kim-divides** over the model `M`: for some number `k` no tuple satisfies
all formulas `φ(x; c₀), …, φ(x; cₖ₋₁)` if the tuples `cᵢ` have the type of `b` over `M` and if the
type of `cᵢ` over `M` and `c₀, …, cᵢ₋₁` is finitely satisfiable in `M` for each `i < k`. -/
def kimSmall : SmallnessNotion L 𝕄 := fun M _ m φ b =>
  ∃ k : ℕ, ∀ c : ℕ → Fin m → 𝕄, (∀ i < k, L.ConjOver M b (c i)) →
    (∀ i < k, L.CoheirIndep M (range (c i)) (entries c (Iio i))) →
      ¬ ∃ a, ∀ i < k, φ.Realize (Sum.elim a (c i))

variable (L) in
/-- `A` and `B` are **Kim-independent over the model `M`**: no formula in the type of `A` over
`M ∪ B` Kim-divides over `M`. -/
abbrev KimIndepModel (M A B : Set 𝕄) : Prop := IndepOf (kimSmall L 𝕄) M A B

/-- Automorphisms preserve Kim-dividing. -/
theorem kimSmall_isInvariant : (kimSmall L 𝕄).IsInvariant := by
  rintro σ M n m φ b ⟨k, hk⟩
  refine ⟨k, fun c hc hc' ⟨a, ha⟩ => hk (fun i => σ.symm ∘ c i) (fun i hi => ?_) (fun i hi => ?_)
    ⟨σ.symm ∘ a, fun i hi => ?_⟩⟩
  · have := (hc i hi).image σ.symm
    rwa [Equiv.symm_image_image, Equiv.symm_comp_comp] at this
  · have := (hc' i hi).image coheirSmall_isInvariant σ.symm
    rwa [Equiv.symm_image_image, ← range_comp, image_entries] at this
  · have := (σ.symm.sameType _ φ).1 (ha i hi)
    rwa [Sum.comp_elim] at this

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ M]

include κ

/-- A type that is finitely satisfiable in the model `M` contains no formula that Kim-divides over
`M`. -/
theorem CoheirIndep.kimIndepModel [IsModelSet L M] (h : L.CoheirIndep M A B) :
    L.KimIndepModel M A B := by
  rintro n m φ a b ha hb hφ ⟨k, hk⟩
  obtain ⟨a₀, ha₀, hφ₀⟩ := not_not.1 (h φ a b ha hb hφ)
  obtain ⟨c, hc, rfl⟩ := FirstOrder.Language.exists_isCoheirSeq L M b
  refine hk c (fun i _ => hc.isIndiscernibleSeq.conjOver 0 i) (fun i _ => hc.coheirIndep i)
    ⟨a₀, fun i _ => ?_⟩
  obtain ⟨σ, hσ, hσc⟩ := hc.isIndiscernibleSeq.conjOver 0 i
  have := (σ.sameType _ φ).1 hφ₀
  rwa [Sum.comp_elim, hσ.comp_eq ha₀, hσc] at this

variable (M) in
/-- Every set is Kim-independent from the empty set. -/
theorem kimIndepModel_empty [IsModelSet L M] (A : Set 𝕄) : L.KimIndepModel M A ∅ :=
  (coheirIndep_empty M A).kimIndepModel

variable [IsNSOP1In L 𝕄]

/-- **Kim's lemma.** Let `c₀, c₁, …` be any coheir sequence over the model `M`. The formula
`φ(x; c₀)` Kim-divides over `M` if and only if no tuple satisfies all formulas `φ(x; cᵢ)`. -/
theorem kimSmall_iff_of_isCoheirSeq {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)} {c : ℕ → Fin m → 𝕄}
    (hc : L.IsCoheirSeq M c) :
    kimSmall L 𝕄 M φ (c 0) ↔ ¬ ∃ a, ∀ i, φ.Realize (Sum.elim a (c i)) := by
  refine ⟨fun ⟨k, hk⟩ ⟨a, ha⟩ => hk c (fun i _ => hc.isIndiscernibleSeq.conjOver 0 i)
    (fun i _ => hc.coheirIndep i) ⟨a, fun i _ => ha i⟩, fun h => ?_⟩
  by_contra hφ
  obtain ⟨k, hk⟩ := hc.isIndiscernibleSeq.exists_card h
  obtain ⟨N, Δ, hN⟩ := exists_not_kArray (𝕄 := 𝕄) φ k
  -- since `φ(x; c₀)` does not Kim-divide, there are `e₀, …, e_{N-1}` as in the definition such that
  -- some tuple `a` satisfies all formulas `φ(x; eᵢ)`
  obtain ⟨e, he, he', a, ha⟩ : ∃ e : ℕ → Fin m → 𝕄, (∀ i < N, L.ConjOver M (c 0) (e i)) ∧
      (∀ i < N, L.CoheirIndep M (range (e i)) (entries e (Iio i))) ∧
        ∃ a, ∀ i < N, φ.Realize (Sum.elim a (e i)) := by
    by_contra! H
    exact hφ ⟨N, fun e he he' ⟨a, ha⟩ => by
      obtain ⟨i, hi, hi'⟩ := H e he he' a
      exact hi' (ha i hi)⟩
  -- we may assume that `eᵢ` and `cᵢ` have the same type over the later members of both sequences
  obtain ⟨σ, τ, -, -, hστ⟩ := exists_fixes_conjOver_entries_Ioo N he'
    (fun i _ => hc.coheirIndep i)
    fun i hi => (he i hi).symm.trans (hc.isIndiscernibleSeq.conjOver 0 i)
  -- so the pairs form an array as in the definition of SOP₁ if we reverse the order
  obtain ⟨s, hsN, hsk, a', ha'⟩ := hN (fun i => σ ∘ e (N - 1 - i)) (fun i => τ ∘ c (N - 1 - i))
    (fun i hi ψ _ => (hστ (N - 1 - i) (by omega)).realize_iff ψ (by
      rintro ⟨⟨j, hj⟩, k⟩
      refine .inr ⟨N - 1 - j, by simp only [mem_Ioo]; omega, k, ?_⟩
      rcases k with k | k <;> rfl))
    ⟨σ ∘ a, fun i hi => by
      have := (σ.sameType _ φ).1 (ha (N - 1 - i) (by omega))
      rwa [Sum.comp_elim] at this⟩
  refine hk (s.image fun i => N - 1 - i) ?_ ⟨τ.symm ∘ a', fun j hj => ?_⟩
  · rw [Finset.card_image_of_injOn, hsk]
    intro i hi j hj hij
    have := hsN i hi
    have := hsN j hj
    simp only at hij
    omega
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    have := (τ.symm.sameType _ φ).1 (ha' i hi)
    rwa [Sum.comp_elim, Equiv.symm_comp_comp] at this

variable (M) in
/-- The formulas that Kim-divide over `M` form an ideal: Kim-forking is the same as Kim-dividing. -/
theorem kimSmall_isIdealAt [IsModelSet L M] : (kimSmall L 𝕄).IsIdealAt M := by
  intro n m φ b r K₁ K₂ ψ f d hd h
  by_contra hφ
  obtain ⟨e, he, he₀⟩ := exists_isCoheirSeq L M (Sum.elim b fun p : Σ l, Fin (K₂ l) => d p.1 p.2)
  -- some tuple `a` satisfies `φ(x; bᵢ)` for all `i`
  obtain ⟨a, ha⟩ : ∃ a, ∀ i, φ.Realize (Sum.elim a (e i ∘ Sum.inl)) := by
    by_contra H
    refine hφ ?_
    have := (kimSmall_iff_of_isCoheirSeq (he.comp_right Sum.inl)).2 H
    rwa [he₀, Sum.elim_comp_inl] at this
  -- so for each `i` it satisfies one of the formulas `ψₗ(x; dₗᵢ)`
  have hl (i : ℕ) : ∃ l, (ψ l).Realize (Sum.elim (a ∘ f l) (e i ∘ fun q => .inr ⟨l, q⟩)) := by
    obtain ⟨σ, hσ, hσe⟩ := he.isIndiscernibleSeq.conjOver i 0
    rw [he₀] at hσe
    have h₁ := (σ.sameType _ φ).1 (ha i)
    rw [Sum.comp_elim, ← Function.comp_assoc, hσe, Sum.elim_comp_inl] at h₁
    obtain ⟨l, hl⟩ := h _ h₁
    refine ⟨l, (σ.sameType _ (ψ l)).2 ?_⟩
    rwa [Sum.comp_elim, ← Function.comp_assoc σ (e i), hσe]
  -- some `l₀` occurs infinitely often
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, ∀ N, ∃ i > N,
      (ψ l₀).Realize (Sum.elim (a ∘ f l₀) (e i ∘ fun q => .inr ⟨l₀, q⟩)) := by
    by_contra! H
    choose N hN using H
    obtain ⟨l, hl⟩ := hl (Finset.univ.sup N + 1)
    exact hN l _ (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ l))) hl
  -- this contradicts Kim's lemma for a subsequence
  obtain ⟨g, hg, hg'⟩ := Nat.exists_strictMono_subsequence hl₀
  refine (kimSmall_iff_of_isCoheirSeq (φ := ψ l₀) ((he.comp_strictMono hg).comp_right
    fun q => .inr ⟨l₀, q⟩)).1 ?_ ⟨a ∘ f l₀, hg'⟩
  refine (kimSmall_isInvariant.iff_of_conjOver
    ((he.isIndiscernibleSeq.conjOver 0 (g 0)).comp fun q => .inr ⟨l₀, q⟩)).2 ?_
  rw [he₀]
  exact hd l₀

/-! ### Indiscernible coheir sequences -/

/-- Let `y₀, y₁, …` be a coheir sequence over `M` that is indiscernible over `M ∪ W`. Then `W` is
Kim-independent from the sequence over `M`. -/
theorem IsCoheirSeq.kimIndepModel_entries [SmallerThan κ γ] {y : ℕ → γ → 𝕄}
    (hy : L.IsCoheirSeq M y) {W : Set 𝕄} (hW : L.IsIndiscernibleSeq (M ∪ W) y) :
    L.KimIndepModel M W (entries y univ) := by
  intro n m φ a b ha hb hφ
  -- the members of the tuple `b` are elements of `M` or entries of the first `N` members of `y`
  obtain ⟨N, q, rfl⟩ : ∃ (N : ℕ) (q : Fin m → M ⊕ (Fin N × γ)),
      Sum.elim (↑) (fun x : Fin N × γ => y x.1 x.2) ∘ q = b := by
    rw [entries_univ_eq_iUnion, union_iUnion] at hb
    obtain ⟨N, hN⟩ := exists_forall_mem_of_monotone (fun i j hij =>
      union_subset_union_right M (entries_mono (Iio_subset_Iio hij))) hb
    refine ⟨N, exists_sumElim_comp_eq fun p => (hN p).imp_right ?_⟩
    rintro ⟨i, hi, k, hk⟩
    exact ⟨(⟨i, hi⟩, k), hk⟩
  -- we replace the first `N` members by the later blocks of `N` members
  let B (j : ℕ) : Fin m → 𝕄 := Sum.elim (↑) (fun x : Fin N × γ => y (j * N + x.1) x.2) ∘ q
  have hB : L.IsCoheirSeq M B := ((hy.blocks N).sumElim_const fun c : M => c.2).comp_right q
  have hB₀ : B 0 = Sum.elim (↑) (fun x : Fin N × γ => y x.1 x.2) ∘ q := by simp [B]
  rw [← hB₀, kimSmall_iff_of_isCoheirSeq hB, not_not]
  refine ⟨a, fun j => ?_⟩
  obtain ⟨σ, hσ, hσy⟩ := (hW.mono (union_subset_union_right M (range_subset_iff.2 ha))).exists_fixes
    (e := fun i : Fin N => (i : ℕ)) (e' := fun i : Fin N => j * N + i) (by simp)
  have := (σ.sameType _ φ).1 hφ
  rw [Sum.comp_elim, Equiv.fixes_range_iff.1 (hσ.mono subset_union_right)] at this
  convert this using 2
  funext p
  simp only [B, Function.comp_apply]
  rcases q p with x | x
  · exact (hσ _ (.inl x.2)).symm
  · exact (congr_fun (hσy x.1) x.2).symm

/-- Let `y₀, y₁, …` be a coheir sequence over `M` that is indiscernible over `M ∪ W`. Then `W` and
the first `k` members are Kim-independent from the other members over `M`. -/
theorem IsCoheirSeq.kimIndepModel [SmallerThan κ γ] {y : ℕ → γ → 𝕄} (hy : L.IsCoheirSeq M y)
    {W : Set 𝕄} (hW : L.IsIndiscernibleSeq (M ∪ W) y) (k : ℕ) :
    L.KimIndepModel M (W ∪ entries y (Iio k)) (entries y (Ici k)) := by
  have h := (hy.comp_strictMono (g := (k + ·)) fun _ _ h => Nat.add_lt_add_left h k)
    |>.kimIndepModel_entries (W := W ∪ entries y (Iio k)) (by
      rw [← union_assoc]
      exact hW.tail k)
  rw [entries_comp y (k + ·)] at h
  convert h
  ext i
  simp only [mem_Ici, image_univ, mem_range]
  exact ⟨fun hi => ⟨i - k, by omega⟩, by omega⟩

/-- **The chain condition.** Let `b₀, b₁, …` be a coheir sequence over `M`, and let `A` be
Kim-independent from `b₀` over `M`. Then an automorphism over `M` and `b₀` maps the sequence to one
that is indiscernible over `M ∪ A` and Kim-independent from `A` over `M`. -/
theorem KimIndepModel.exists_fixes_isIndiscernibleSeq [SmallerThan κ A] [SmallerThan κ γ]
    {b : ℕ → γ → 𝕄} (h : L.KimIndepModel M A (range (b 0))) (hb : L.IsCoheirSeq M b) :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (M ∪ range (b 0)) ∧
      L.IsIndiscernibleSeq (M ∪ A) (fun i => σ ∘ b i) ∧
      L.KimIndepModel M A (entries (fun i => σ ∘ b i) univ) := by
  -- by Kim's lemma a formula that is true for a tuple from `A` and `b₀` is satisfied by some tuple
  -- together with all `bᵢ`
  obtain ⟨σ, hσ, hσb⟩ := hb.isIndiscernibleSeq.exists_fixes_of_forall_exists (A := A)
    fun n m φ a g ha hφ => by
      have h₁ := h φ a _ ha (sumElim_comp_mem g) hφ
      rwa [kimSmall_iff_of_isCoheirSeq ((hb.sumElim_const fun c : M => c.2).comp_right g),
        not_not] at h₁
  exact ⟨σ, hσ, hσb, (hb.image_of_fixes (hσ.mono subset_union_left)).kimIndepModel_entries hσb⟩

/-- **The chain condition**, in the form where the independent set is moved and not the sequence. -/
theorem KimIndepModel.exists_fixes_isIndiscernibleSeq' [SmallerThan κ A] [SmallerThan κ γ]
    {b : ℕ → γ → 𝕄} (h : L.KimIndepModel M A (range (b 0))) (hb : L.IsCoheirSeq M b) :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (M ∪ range (b 0)) ∧ L.IsIndiscernibleSeq (M ∪ σ '' A) b ∧
      L.KimIndepModel M (σ '' A) (entries b univ) := by
  obtain ⟨σ, hσ, h₁, h₂⟩ := h.exists_fixes_isIndiscernibleSeq hb
  have hσM : σ.symm.Fixes M := hσ.symm.mono subset_union_left
  refine ⟨σ.symm, hσ.symm, ?_, ?_⟩
  · simpa only [image_union, hσM.image_eq, Equiv.symm_comp_comp] using h₁.image σ.symm
  · simpa only [image_entries, Equiv.symm_comp_comp] using
      h₂.image_of_fixes kimSmall_isInvariant hσM

/-- If `A` is Kim-independent from the tuple `b` over `M`, then `b` is the first member of a coheir
sequence over `M` that is indiscernible over `M ∪ A`. -/
theorem KimIndepModel.exists_isCoheirSeq_isIndiscernibleSeq [IsModelSet L M]
    [SmallerThan κ A] [SmallerThan κ γ] {b : γ → 𝕄} (h : L.KimIndepModel M A (range b)) :
    ∃ s : ℕ → γ → 𝕄, L.IsCoheirSeq M s ∧ s 0 = b ∧ L.IsIndiscernibleSeq (M ∪ A) s := by
  obtain ⟨s, hs, rfl⟩ := exists_isCoheirSeq L M b
  obtain ⟨σ, hσ, hs₁, -⟩ := h.exists_fixes_isIndiscernibleSeq hs
  exact ⟨_, hs.image_of_fixes (hσ.mono subset_union_left),
    Equiv.fixes_range_iff.1 (hσ.mono subset_union_right), hs₁⟩

/-! ### Symmetry -/

section Symmetry

variable {m n : ℕ}

omit κ [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ M] [IsNSOP1In L 𝕄]

/-- The object that is constructed by induction on `N` in the proof of symmetry. For each finite set
of formulas and each finite set of parameters, the set `D` contains a tuple `b'` and an array
`(c₀, d₀), …, (c_{N-1}, d_{N-1})` with the following properties. The pairs `(cⱼ, b')`, `(r, b')` and
`(s, b')` have the type of `(a, b)` over `M`. The tuples `dⱼ` have the type of `a` over `M`, and the
type of each of them over `M` and the later ones is finitely satisfiable in `M`. The tuples `cⱼ` and
`dⱼ` agree on the given formulas with parameters from the given set, from `r` and from the earlier
pairs. -/
private def HasSymmArray (M : Set 𝕄) (a : Fin m → 𝕄) (b : Fin n → 𝕄) (D : Set 𝕄) (r s : Fin m → 𝕄)
    (N : ℕ) : Prop :=
  ∀ (Δ : Finset (Σ s : ℕ, L.Formula (Fin m ⊕ Fin s))) (U : Set 𝕄), U.Finite →
    ∃ (b' : Fin n → 𝕄) (c d : ℕ → Fin m → 𝕄), range b' ⊆ D ∧
      L.ConjOver M (Sum.elim a b) (Sum.elim r b') ∧
      L.ConjOver M (Sum.elim a b) (Sum.elim s b') ∧
      ∀ j < N, range (c j) ⊆ D ∧ range (d j) ⊆ D ∧
        L.ConjOver M (Sum.elim a b) (Sum.elim (c j) b') ∧ L.ConjOver M a (d j) ∧
        L.CoheirIndep M (range (d j)) (entries d (Ioo j N)) ∧
        AgreeOn Δ (U ∪ range r ∪ entries c (Iio j) ∪ entries d (Iio j)) (c j) (d j)

/-- The induction step. Let the members of the coheir sequence `y` over `M` be images of `D` under
automorphisms over `M` and `s`. The new set contains `s` and all members of `y`, and the new array
starts with the images of `r` in two members of `y`. -/
private theorem HasSymmArray.succ {a : Fin m → 𝕄} {b : Fin n → 𝕄} {D : Set 𝕄} {r s : Fin m → 𝕄}
    {N : ℕ} (h : HasSymmArray (L := L) M a b D r s N) (hr : range r ⊆ D) {y : ℕ → D → 𝕄}
    (hy : L.IsCoheirSeq M y) {ρ : ℕ → 𝕄 ≃[L] 𝕄} (hρ : ∀ l, (ρ l).Fixes (M ∪ range s))
    (hρy : ∀ l (x : D), ρ l x = y l x) {θ : 𝕄 ≃[L] 𝕄} (hθ : θ.Fixes (M ∪ entries y univ)) :
    HasSymmArray (L := L) M a b (range s ∪ entries y univ) s (θ ∘ s) (N + 1) := by
  intro Δ U hU
  have hρD {k l : ℕ} {e : Fin k → 𝕄} (he : range e ⊆ D) : range (ρ l ∘ e) ⊆ range (y l) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨e i, he ⟨i, rfl⟩⟩, (hρy l _).symm⟩
  -- two of the images of `r` agree on the given formulas; we use the old array in the member `y l`
  obtain ⟨l, l', hl, hrr⟩ := exists_lt_agreeOn Δ (hU.union (finite_range s)) fun l => ρ l ∘ r
  have hρM (l : ℕ) : (ρ l).Fixes M := (hρ l).mono subset_union_left
  have hρs (l : ℕ) : ρ l ∘ s = s := Equiv.fixes_range_iff.1 ((hρ l).mono subset_union_right)
  obtain ⟨b', c, d, hb', hrb, hsb, hcd⟩ := h Δ ((ρ l).symm '' (U ∪ range s ∪ range (ρ l' ∘ r)))
    (((hU.union (finite_range s)).union (finite_range _)).image _)
  have hsub (l : ℕ) : range (y l) ⊆ range s ∪ entries y univ :=
    (range_subset_entries (mem_univ l)).trans subset_union_right
  have himage {e : Fin m → 𝕄} (he : L.ConjOver M (Sum.elim a b) (Sum.elim e b')) :
      L.ConjOver M (Sum.elim a b) (Sum.elim (ρ l ∘ e) (ρ l ∘ b')) := by
    have := he.trans ⟨ρ l, hρM l, rfl⟩
    rwa [Sum.comp_elim] at this
  have hsb' : L.ConjOver M (Sum.elim a b) (Sum.elim s (ρ l ∘ b')) := by
    simpa only [hρs] using himage hsb
  have hb'' : range (ρ l ∘ b') ⊆ range (y l) := hρD hb'
  have hθb : θ ∘ ρ l ∘ b' = ρ l ∘ b' := (hθ.mono subset_union_right).comp_eq fun i =>
    range_subset_entries (mem_univ l) (hb'' ⟨i, rfl⟩)
  let c' : ℕ → Fin m → 𝕄 := fun j => j.casesOn (ρ l ∘ r) fun j => ρ l ∘ c j
  let d' : ℕ → Fin m → 𝕄 := fun j => j.casesOn (ρ l' ∘ r) fun j => ρ l ∘ d j
  refine ⟨ρ l ∘ b', c', d', hb''.trans (hsub l), hsb', ?_, fun j hj => ?_⟩
  · have := hsb'.trans ⟨θ, hθ.mono subset_union_left, rfl⟩
    rwa [Sum.comp_elim, hθb] at this
  rcases j with _ | j
  · -- the new pair
    refine ⟨(hρD hr).trans (hsub l), (hρD hr).trans (hsub l'), himage hrb,
      (hrb.comp Sum.inl).trans ⟨ρ l', hρM l', rfl⟩, ?_, ?_⟩
    · refine (hy.coheirIndep_entries (s := {l'}) (t := {l}) (by simpa using hl)).mono ?_ ?_
      · rw [entries_singleton]
        exact hρD hr
      · rw [entries_singleton]
        rintro _ ⟨j, ⟨hj₀, hj⟩, k, rfl⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀.ne'
        exact .inr (hρD (hcd j (by omega)).2.1 ⟨k, rfl⟩)
    · refine hrr.mono Subset.rfl ?_
      rintro x ((h | ⟨j, hj, -⟩) | ⟨j, hj, -⟩)
      exacts [h, absurd hj (Nat.not_lt_zero j), absurd hj (Nat.not_lt_zero j)]
  · -- the pairs of the old array
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hcd j (Nat.succ_lt_succ_iff.1 hj)
    refine ⟨(hρD h₁).trans (hsub l), (hρD h₂).trans (hsub l), himage h₃,
      h₄.trans ⟨ρ l, hρM l, rfl⟩, ?_, (h₆.image (ρ l)).mono Subset.rfl ?_⟩
    · have := h₅.image_of_fixes coheirSmall_isInvariant (hρM l)
      rw [← range_comp] at this
      refine this.mono_right ?_
      rintro _ ⟨i, ⟨hi, hi'⟩, k, rfl⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hi)
      exact ⟨_, ⟨i, ⟨by omega, by omega⟩, k, rfl⟩, rfl⟩
    · rw [image_union, image_union, image_union, Equiv.image_symm_image]
      rintro x (((h | h) | ⟨i, hi, k, rfl⟩) | ⟨i, hi, k, rfl⟩)
      · exact .inl (.inl (.inl (.inl (.inl h))))
      · exact .inl (.inl (.inl (.inl (.inr h))))
      · rcases i with _ | i
        · exact .inl (.inl (.inr ⟨_, ⟨k, rfl⟩, rfl⟩))
        · exact .inl (.inr ⟨_, ⟨i, Nat.succ_lt_succ_iff.1 hi, k, rfl⟩, rfl⟩)
      · rcases i with _ | i
        · exact .inl (.inl (.inl (.inr ⟨k, rfl⟩)))
        · exact .inr ⟨_, ⟨i, Nat.succ_lt_succ_iff.1 hi, k, rfl⟩, rfl⟩

/-- The construction, for tuples `a` and `b` that are Kim-independent over `M`. -/
private theorem exists_hasSymmArray {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]
    [IsModelSet L M] [SmallerThan κ M] [IsNSOP1In L 𝕄] {a : Fin m → 𝕄} {b : Fin n → 𝕄}
    (h : L.KimIndepModel M (range a) (range b)) (N : ℕ) :
    ∃ (D : Set 𝕄) (r s : Fin m → 𝕄), SmallerThan κ D ∧ range r ⊆ D ∧
      L.KimIndepModel M (range s) D ∧ HasSymmArray (L := L) M a b D r s N := by
  induction N with
  | zero =>
    obtain ⟨σ, hσ, hσa⟩ := h.exists_fixes (kimSmall_isIdealAt M) (range a)
    refine ⟨range b ∪ range a, a, σ ∘ a, inferInstance, subset_union_right,
      by rwa [range_comp], fun Δ U _ => ⟨b, fun _ => a, fun _ => a, subset_union_left, .refl _ _,
        ⟨σ, hσ.mono subset_union_left, ?_⟩, fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩
    rw [Sum.comp_elim, Equiv.fixes_range_iff.1 (hσ.mono subset_union_right)]
  | succ N ih =>
    obtain ⟨D, r, s, hD, hr, hs, h⟩ := ih
    -- by the chain condition `D` starts a coheir sequence that is indiscernible over `M` and `s`
    obtain ⟨e, he, he₀⟩ := exists_isCoheirSeq L M ((↑) : D → 𝕄)
    have hr₀ : range (e 0) = D := by rw [he₀, Subtype.range_coe]
    obtain ⟨σ, hσ, hσe, hσs⟩ := KimIndepModel.exists_fixes_isIndiscernibleSeq (hr₀.symm ▸ hs) he
    have hσ₀ : σ ∘ e 0 = ((↑) : D → 𝕄) :=
      (Equiv.fixes_range_iff.1 (hσ.mono subset_union_right)).trans he₀
    choose ρ hρ hρy using fun l => hσe.conjOver 0 l
    obtain ⟨θ, hθ, hθs⟩ := hσs.exists_fixes (kimSmall_isIdealAt M) (range s)
    refine ⟨range s ∪ entries (fun i => σ ∘ e i) univ, s, θ ∘ s, inferInstance,
      subset_union_left, ?_,
      h.succ hr (he.image_of_fixes (hσ.mono subset_union_left)) hρ (fun l x => ?_) hθ⟩
    · rwa [range_comp, union_comm]
    · have := congr_fun (hρy l) x
      rw [hσ₀] at this
      exact this

end Symmetry

variable [IsModelSet L M]

/-- Elements of the base may be added on the left side. -/
theorem KimIndepModel.union_base_left (h : L.KimIndepModel M A B) :
    L.KimIndepModel M (M ∪ A) B := by
  refine .of_forall_finite_right fun B₀ hB₀ hB => .of_forall_finite_left fun A₀ hA₀ hA => ?_
  have := hB.to_subtype
  have := hA.to_subtype
  obtain ⟨b, hb, hb₀⟩ := FirstOrder.Language.exists_isCoheirSeq L M ((↑) : B₀ → 𝕄)
  have h₀ : range (b 0) = B₀ := by rw [hb₀, Subtype.range_coe]
  obtain ⟨σ, hσ, hσb, -⟩ := KimIndepModel.exists_fixes_isIndiscernibleSeq (A := A₀ ∩ A)
    (h.mono inter_subset_right (by rw [h₀]; exact hB₀.trans subset_union_right)) hb
  refine ((hb.image_of_fixes (hσ.mono subset_union_left)).kimIndepModel_entries (W := M ∪ A₀ ∩ A)
    (by rwa [← union_assoc, union_self])).mono (fun x hx => ?_) fun x hx => ?_
  · exact (hA₀ hx).imp id fun h => ⟨hx, h⟩
  · rw [← h₀] at hx
    obtain ⟨k, rfl⟩ := hx
    exact .inr ⟨0, mem_univ _, k, hσ _ (.inr ⟨k, rfl⟩)⟩

/-- **Symmetry.** If `A` is Kim-independent from `B` over the model `M`, then `B` is Kim-independent
from `A` over `M`. -/
theorem KimIndepModel.symm (h : L.KimIndepModel M A B) : L.KimIndepModel M B A := by
  rintro n m φ b a hb ha hφ ⟨k, hk⟩
  have h₁ : L.KimIndepModel M (range a) (range b) := h.union_base_left.mono (range_subset_iff.2 ha)
    ((range_subset_iff.2 hb).trans subset_union_right)
  obtain ⟨N, Δ, hN⟩ := exists_not_kArray_of_agreeOn (𝕄 := 𝕄) φ k
  obtain ⟨D, r, s, -, -, -, hD⟩ := exists_hasSymmArray h₁ N
  obtain ⟨b', c, d, -, -, -, hcd⟩ := hD Δ ∅ finite_empty
  -- `b'` satisfies all formulas `φ(y; cⱼ)`, so some tuple satisfies `k` of the formulas `φ(y; dⱼ)`
  obtain ⟨g, hgN, hg, a', ha'⟩ := hN c d
    (fun i hi => (hcd i hi).2.2.2.2.2.mono Subset.rfl
      (union_subset_union_left _ subset_union_right)) ⟨b', fun i hi => by
    have := (((hcd i hi).2.2.1.comp Sum.swap).realize_formula_iff φ).1
    rw [Sum.elim_swap, Sum.elim_swap] at this
    exact this hφ⟩
  -- in the reverse order these `k` tuples `dⱼ` are as in the definition of Kim-dividing
  refine hk (fun i => d (g i)) (fun i hi => (hcd _ (hgN i hi)).2.2.2.1) (fun i hi => ?_) ⟨a', ha'⟩
  refine (hcd _ (hgN i hi)).2.2.2.2.1.mono_right ?_
  rintro _ ⟨j, hj, x, rfl⟩
  exact ⟨g j, ⟨hg j i hj hi, hgN j (lt_trans hj hi)⟩, x, rfl⟩

/-- Kim-independence over a model is a symmetric relation. -/
theorem kimIndepModel_comm : L.KimIndepModel M A B ↔ L.KimIndepModel M B A :=
  ⟨fun h => h.symm, fun h => h.symm⟩

/-- Let `s` be a coheir sequence over `M` that is indiscernible over `M ∪ W`. Then `s`, regarded as
one tuple, is Kim-independent from `W` over `M`. -/
theorem IsCoheirSeq.kimIndepModel_range [SmallerThan κ γ] {s : ℕ → γ → 𝕄} (hs : L.IsCoheirSeq M s)
    {W : Set 𝕄} (hW : L.IsIndiscernibleSeq (M ∪ W) s) :
    L.KimIndepModel M (range fun p : ℕ × γ => s p.1 p.2) W := by
  rw [← entries_univ]
  exact KimIndepModel.symm ((hs.kimIndepModel hW 0).mono subset_union_left
    (subset_union_of_subset_right (entries_mono fun i _ => Nat.zero_le i) _))

/-! ### Type-definability -/

omit [SmallerThan κ M] [IsNSOP1In L 𝕄] [IsModelSet L M] in
/-- Let `J` be a notion of smallness that is preserved by automorphisms, and let `E` be a small set.
The set of all pairs `(a, g)` such that `a` realizes a fixed type over `E` and `g` is independent
from `a` over `E` in the sense of `J` is type-definable over `E`. -/
theorem typeDefinable_setOf_indepOf {J : SmallnessNotion L 𝕄} (hJ : J.IsInvariant) (E : Set 𝕄)
    [SmallerThan κ E] {α : Type u₂} {β : Type u₃} [SmallerThan κ α] (p : α → 𝕄) :
    E.TypeDefinable L {x : α ⊕ β → 𝕄 | L.SameTypeOver E (x ∘ Sum.inl) p ∧
      IndepOf J E (range (x ∘ Sum.inr)) (range (x ∘ Sum.inl))} := by
  -- the formulas `ψ(y; z)` together with the places of the variables such that `ψ(y; z)` is small
  -- over `E` if the variables `z` are replaced by elements of `E` and members of `p`
  let I : Type _ := {q : Σ (j k : ℕ), L.Formula (Fin j ⊕ Fin k) × (Fin j → β) × (Fin k → E ⊕ α) //
    J E q.2.2.1 (Sum.elim (↑) p ∘ q.2.2.2.2)}
  let Z (q : I) : Set (α ⊕ β → 𝕄) := {x | ¬ q.1.2.2.1.Realize
    (Sum.elim ((x ∘ Sum.inr) ∘ q.1.2.2.2.1) (Sum.elim (↑) (x ∘ Sum.inl) ∘ q.1.2.2.2.2))}
  have hZ (q : I) : E.Definable L (Z q) := by
    refine definable_iff_exists_formula_sum.2 ⟨(q.1.2.2.1.relabel (Sum.elim
      (Sum.inr ∘ Sum.inr ∘ q.1.2.2.2.1) (Sum.map id Sum.inl ∘ q.1.2.2.2.2))).not, ?_⟩
    ext x
    simp only [Z, mem_ofPred_eq, Formula.realize_not, Formula.realize_relabel, Sum.comp_elim,
      ← Function.comp_assoc, Sum.elim_comp_inr, Sum.elim_comp_map, Function.comp_id]
  have h : {x : α ⊕ β → 𝕄 | L.SameTypeOver E (x ∘ Sum.inl) p ∧
      IndepOf J E (range (x ∘ Sum.inr)) (range (x ∘ Sum.inl))} =
        (fun x => x ∘ Sum.inl) ⁻¹' {y | L.SameTypeOver E p y} ∩ ⋂ q, Z q := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
    have key (hx : L.SameTypeOver E p (x ∘ Sum.inl)) {j k : ℕ} (ψ : L.Formula (Fin j ⊕ Fin k))
        (g : Fin k → E ⊕ α) : J E ψ (Sum.elim (↑) (x ∘ Sum.inl) ∘ g) ↔
          J E ψ (Sum.elim (↑) p ∘ g) := by
      obtain ⟨σ, hσ, hσ'⟩ := conjOver_iff_sameTypeOver.2 hx
      refine hJ.iff_of_conjOver ⟨σ, hσ, ?_⟩
      rw [← Function.comp_assoc, Sum.comp_elim, hσ', hσ.comp_eq fun x : E => x.2]
    refine ⟨fun ⟨hx, hi⟩ => ⟨hx.symm, fun q hq => ?_⟩, fun ⟨hx, hi⟩ => ⟨hx.symm, ?_⟩⟩
    · exact hi _ _ _ (fun i => mem_range_self _) (sumElim_comp_mem _) hq ((key hx.symm _ _).2 q.2)
    · intro j k ψ c b hc hb hψ hsmall
      choose f hf using hc
      obtain rfl : (x ∘ Sum.inr) ∘ f = c := funext hf
      obtain ⟨g, rfl⟩ := exists_sumElim_comp_eq hb
      exact hi ⟨⟨j, k, ψ, f, g⟩, (key hx ψ g).1 hsmall⟩ hψ
  rw [h]
  exact ((typeDefinable_setOf_sameTypeOver p).preimage_comp Sum.inl).inter
    (.iInter fun q => (hZ q).typeDefinable)

variable (M) in
/-- The set of all pairs `(a, g)` such that `a` realizes a fixed type over the model `M` and `a` is
Kim-independent from `g` over `M` is type-definable over `M`. -/
theorem typeDefinable_setOf_kimIndepModel {α : Type u₂} {β : Type u₃} [SmallerThan κ α]
    (p : α → 𝕄) : M.TypeDefinable L {x : α ⊕ β → 𝕄 | L.SameTypeOver M (x ∘ Sum.inl) p ∧
      L.KimIndepModel M (range (x ∘ Sum.inl)) (range (x ∘ Sum.inr))} := by
  simpa only [kimIndepModel_comm (A := range (_ ∘ Sum.inl))] using
    typeDefinable_setOf_indepOf (kimSmall_isInvariant (L := L)) M p

end FirstOrder.Language
