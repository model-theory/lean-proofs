module

public import Formalized.P0046.Defs
public import Formalized.Common.NSOP1.Coheir
import Formalized.Common.FiniteArrays

/-!
# Forking formulas and inconsistent conjugates in NTP₂ theories

Let `T` be an NTP₂ theory, `𝕄` a monster model of `T`, and `M` a small elementary submodel. The main
result of this file says that a formula that forks over `M` has finitely many conjugates over `M`
without a common solution
(`FirstOrder.Language.Formula.Forks.exists_conjOver_not_exists_realize`). For formulas that divide
over `M` this is clear. A. Chernikov and I. Kaplan prove a similar result with their *broom lemma*;
see *Forking and dividing in NTP₂ theories*, J. Symb. Log. 77 (2012), 1–20, Section 3. The proof
here is different.

* `FirstOrder.Language.IsRowSystem`: a sequence of rows of tuples such that all members of a row are
  conjugate over `M` and the rows before, and the type of the first member of each row over `M` and
  the rows before is finitely satisfiable in `M`.
* `FirstOrder.Language.IsRowSystem.exists_fixes_path`: all paths through such rows are conjugate
  over `M`.
* `FirstOrder.Language.Theory.IsNTP2.exists_forall_isRowSystem`: in an NTP₂ theory, if a formula is
  inconsistent along the rows, then it is inconsistent along the sequence of the first members.
* `FirstOrder.Language.Formula.Divides.exists_fixes_coheirIndep`: a formula that divides over `M`
  has finitely many inconsistent conjugates such that the type of each of them, together with a
  given set of parameters, over `M` and the conjugates before is finitely satisfiable in `M`.
* `FirstOrder.Language.exists_reducesTo`: the replacement of the broom lemma.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}}
  {M : Set 𝕄} {γ : Type u₁} {P : Type u₂}

/-! ### Systems of rows -/

variable (L κ) in
/-- A **system of rows** over the set `M`: for every number `j` there is a row of tuples `R j p`,
where the places `p` belong to a set `P` with a fixed element `p₀`, and a small set `D j` that
contains the rows before. All members of the row `R j` have the same type over `M` and `D j`, and
the type of `R j p₀` over `M` and `D j` is finitely satisfiable in `M`. -/
structure IsRowSystem (M : Set 𝕄) (p₀ : P) (R : ℕ → P → γ → 𝕄) (D : ℕ → Set 𝕄) : Prop where
  smallerThan (j : ℕ) : SmallerThan κ (D j)
  range_subset ⦃i j : ℕ⦄ (h : i < j) (p : P) : range (R i p) ⊆ D j
  conjOver (j : ℕ) (p : P) : L.ConjOver (M ∪ D j) (R j p₀) (R j p)
  coheirIndep (j : ℕ) : L.CoheirIndep M (range (R j p₀)) (D j)

variable [BigMonster L κ 𝕄] [RegularUncountable κ]

namespace IsRowSystem

variable {p₀ : P} {R : ℕ → P → γ → 𝕄} {D : ℕ → Set 𝕄}

omit [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- A subsequence of a system of rows is a system of rows. -/
theorem comp_strictMono (h : IsRowSystem L κ M p₀ R D) {g : ℕ → ℕ} (hg : StrictMono g) :
    IsRowSystem L κ M p₀ (fun j => R (g j)) fun j => D (g j) where
  smallerThan j := h.smallerThan (g j)
  range_subset _ _ hij := h.range_subset (hg hij)
  conjOver j := h.conjOver (g j)
  coheirIndep j := h.coheirIndep (g j)

omit [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- We may take a part of each tuple in a system of rows. -/
theorem comp_right (h : IsRowSystem L κ M p₀ R D) {δ : Type*} (f : δ → γ) :
    IsRowSystem L κ M p₀ (fun j p => R j p ∘ f) D where
  smallerThan := h.smallerThan
  range_subset _ _ hij p := (range_comp_subset_range f _).trans (h.range_subset hij p)
  conjOver j p := (h.conjOver j p).comp f
  coheirIndep j := (h.coheirIndep j).mono_left (range_comp_subset_range f _)

/-- **Paths.** All finite paths through a system of rows are conjugate over `M`. -/
theorem exists_fixes_path [SmallerThan κ M] [SmallerThan κ γ] (h : IsRowSystem L κ M p₀ R D)
    (η : ℕ → P) (n : ℕ) :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes M ∧ ∀ j < n, σ ∘ R j p₀ = R j (η j) := by
  induction n with
  | zero => exact ⟨.refl L 𝕄, .refl M, fun j hj => absurd hj j.not_lt_zero⟩
  | succ n ih =>
    obtain ⟨σ, hσ, hR⟩ := ih
    -- the parts of length `n` of the two paths are conjugate over `M`, and hence over `M` and the
    -- first member of the row `n`
    let e : Fin n × γ → 𝕄 := fun x => R x.1 p₀ x.2
    let e' : Fin n × γ → 𝕄 := fun x => R x.1 (η x.1) x.2
    have he : L.ConjOver M e e' := ⟨σ, hσ, funext fun x => congrFun (hR x.1 x.1.2) x.2⟩
    have hsub : range e ∪ range e' ⊆ D n := by
      rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact h.range_subset x.1.2 p₀ (mem_range_self x.2)
      · exact h.range_subset x.1.2 (η x.1) (mem_range_self x.2)
    obtain ⟨τ, hτ, hτe⟩ := CoheirIndep.conjOver ((h.coheirIndep n).mono_right hsub) he
    -- the members of the row `n` are conjugate over `M` and the rows before
    obtain ⟨ρ, hρ, hρR⟩ := h.conjOver n (η n)
    refine ⟨ρ.comp τ, (hρ.mono subset_union_left).comp (hτ.mono subset_union_left), fun j hj => ?_⟩
    rw [Equiv.comp_comp]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have : τ ∘ R j p₀ = R j (η j) := funext fun x => congrFun hτe (⟨j, hj⟩, x)
      rw [this]
      exact hρ.comp_eq fun x => .inr (h.range_subset hj _ (mem_range_self x))
    · rw [hτ.comp_eq fun x => .inr (mem_range_self x), hρR]

end IsRowSystem

/-- **Rows in NTP₂ theories.** For a formula `φ(x; y)` and a number `k` there is a number `N` with
the following property. If the tuples in the rows of a system of rows are parameters for `φ(x; y)`
such that no `k` of the formulas `φ(x; R j t)` in one row have a common solution, then the first
`N` of the formulas `φ(x; R j 0)` have no common solution. -/
theorem Theory.IsNTP2.exists_forall_isRowSystem (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] {n m : ℕ}
    (φ : L.Formula (Fin n ⊕ Fin m)) (k : ℕ) :
    ∃ N : ℕ, ∀ (M : Set 𝕄) (_ : SmallerThan κ M) (R : ℕ → ℕ → Fin m → 𝕄) (D : ℕ → Set 𝕄),
      IsRowSystem L κ M 0 R D →
      (∀ (j : ℕ) (s : Finset ℕ), s.card = k →
        ¬ ∃ a : Fin n → 𝕄, ∀ t ∈ s, φ.Realize (Sum.elim a (R j t))) →
      ¬ ∃ a : Fin n → 𝕄, ∀ j < N, φ.Realize (Sum.elim a (R j 0)) := by
  obtain ⟨N, hN⟩ := hT.exists_forall_not_isArray φ k
  refine ⟨N, fun M hM R D h hR ⟨a, ha⟩ => hN 𝕄 (fun i j => R i j) ⟨fun i s hs => ?_, fun f => ?_⟩⟩
  · rintro ⟨x, hx⟩
    refine hR i (s.map Fin.valEmbedding) (by simpa using hs) ⟨x, fun t ht => ?_⟩
    obtain ⟨t', ht', rfl⟩ := Finset.mem_map.1 ht
    exact hx t' ht'
  · -- the path `f` is conjugate to the path of the first members
    obtain ⟨σ, -, hσ⟩ := h.exists_fixes_path (fun j => if hj : j < N then (f ⟨j, hj⟩ : ℕ) else 0) N
    refine ⟨σ ∘ a, fun i => ?_⟩
    have hi := hσ i i.2
    simp only [i.2, dite_true] at hi
    change φ.Realize (Sum.elim (σ ∘ a) (R i (f i)))
    rw [← hi, ← σ.realize_sumElim_symm, Equiv.symm_comp_comp]
    exact ha i i.2

/-! ### Dividing formulas -/

/-- Let `(aᵢ)` be a sequence that is indiscernible over the model `M`, and let `D` be a small set.
Then there is a conjugate of the sequence over `M` that is indiscernible over `M ∪ D` and whose type
over `M ∪ D` is finitely satisfiable in `M`. -/
theorem IsIndiscernibleSeq.exists_fixes_coheirIndep [IsModelSet L M] [SmallerThan κ M]
    [SmallerThan κ γ] {a : ℕ → γ → 𝕄} (ha : L.IsIndiscernibleSeq M a) (D : Set 𝕄)
    [SmallerThan κ D] :
    ∃ σ : 𝕄 ≃[L] 𝕄, σ.Fixes M ∧ L.IsIndiscernibleSeq (M ∪ D) (fun i => σ ∘ a i) ∧
      L.CoheirIndep M (entries (fun i => σ ∘ a i) univ) D := by
  -- a conjugate of the sequence whose type over `M ∪ D` is finitely satisfiable in `M`
  obtain ⟨σ, hσ, hi⟩ := CoheirIndep.exists_fixes_union
    ((coheirIndep_base_left (L := L) M D).mono_left (empty_subset M)) (entries a univ)
  rw [union_empty, image_entries] at hi
  rw [union_empty] at hσ
  have ha' : L.IsIndiscernibleSeq M fun i => σ ∘ a i := by
    simpa only [hσ.image_eq] using ha.image σ
  -- an indiscernible sequence over `M ∪ D` that is extracted from this conjugate
  obtain ⟨c, hc⟩ := exists_isExtraction L (fun i => σ ∘ a i) (M ∪ D)
  obtain ⟨τ, hτ, hτc⟩ := hc.exists_fixes ha' subset_union_left
  obtain rfl : (fun i => (τ.comp σ) ∘ a i) = c := funext fun i => by rw [Equiv.comp_comp, hτc]
  refine ⟨τ.comp σ, hτ.comp hσ, hc.isIndiscernibleSeq, ?_⟩
  simpa only [empty_union] using hc.indepOf_left subset_union_left subset_union_right
    (empty_subset _) (by rwa [empty_union])

/-- Let `φ(x; b)` divide over the model `M`, and let `Y` be a small set that contains `b`. Then
there are automorphisms `τ₀, …, τₖ₋₁` over `M` such that the formulas `φ(x; τₗ b)` have no common
solution, and the type of `τₗ Y` over `M` and the sets `τᵢ Y` with `i < l` is finitely satisfiable
in `M`. -/
theorem Formula.Divides.exists_fixes_coheirIndep (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    [IsModelSet L M] [SmallerThan κ M] {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄}
    (h : φ.Divides b M) {Y : Set 𝕄} [SmallerThan κ Y] (hY : range b ⊆ Y) :
    ∃ (k : ℕ) (τ : Fin k → 𝕄 ≃[L] 𝕄), (∀ l, (τ l).Fixes M) ∧
      (∀ l, L.CoheirIndep M (τ l '' Y) (⋃ i ∈ Iio l, τ i '' Y)) ∧
      ¬ ∃ a : Fin n → 𝕄, ∀ l, φ.Realize (Sum.elim a (τ l ∘ b)) := by
  -- an indiscernible sequence `c` with `c 0 = b` along which the formula is inconsistent
  obtain ⟨c, hc, rfl, hcφ⟩ := divides_iff_exists_isIndiscernibleSeq.1 h
  obtain ⟨k, hk⟩ := hc.exists_card hcφ
  -- the row `j` is a conjugate `z j` of the sequence `c`
  obtain ⟨z, hz⟩ := exists_seq_of_forall_smallerThan (κ := κ) (Z := 𝕄 ≃[L] 𝕄)
    (fun ρ => ρ '' (entries c univ ∪ Y)) (fun ρ => inferInstance)
    (Q := fun _ D ρ => ρ.Fixes M ∧ L.IsIndiscernibleSeq (M ∪ D) (fun i => ρ ∘ c i) ∧
      L.CoheirIndep M (ρ '' Y) D) fun _ D hD => by
      obtain ⟨σ, hσ, hσc, hi⟩ := hc.exists_fixes_coheirIndep D
      obtain ⟨ρ, hρ, hρi⟩ := CoheirIndep.exists_fixes_union hi (σ '' Y)
      refine ⟨ρ.comp σ, (hρ.mono subset_union_left).comp hσ, ?_, ?_⟩
      · convert hσc using 2 with i
        rw [Equiv.comp_comp]
        exact hρ.comp_eq fun x => .inr (apply_mem_entries (mem_univ i) x)
      · rw [Equiv.image_comp]
        exact hρi.mono_left subset_union_left
  have hD (j : ℕ) : SmallerThan κ (⋃ i ∈ Iio j, z i '' (entries c univ ∪ Y) : Set 𝕄) := by
    rw [biUnion_eq_iUnion]
    infer_instance
  obtain ⟨N, hN⟩ := hT.exists_forall_isRowSystem (κ := κ) (𝕄 := 𝕄) φ k
  refine ⟨N, fun l => z l, fun l => (hz l).1, fun l => ?_, ?_⟩
  · refine (hz l).2.2.mono_right (iUnion₂_subset fun i hi => ?_)
    exact (image_mono subset_union_right).trans (subset_biUnion_of_mem
      (u := fun i => z i '' (entries c univ ∪ Y)) (show (i : ℕ) ∈ Iio ↑l from hi))
  · rintro ⟨a, ha⟩
    refine hN M inferInstance (fun j t => z j ∘ c t)
      (fun j => ⋃ i ∈ Iio j, z i '' (entries c univ ∪ Y)) ?_ ?_ ⟨a, fun j hj => ha ⟨j, hj⟩⟩
    · refine ⟨hD, fun i j hij t => ?_, fun j t => (hz j).2.1.conjOver 0 t,
        fun j => (hz j).2.2.mono_left ?_⟩
      · rw [range_comp]
        exact (image_mono ((range_subset_entries (mem_univ t)).trans subset_union_left)).trans
          (subset_biUnion_of_mem (u := fun i => z i '' (entries c univ ∪ Y)) hij)
      · rw [range_comp]
        exact image_mono hY
    · rintro j s hs ⟨x, hx⟩
      exact hk s hs ⟨(z j).symm ∘ x, fun t ht => ((z j).realize_sumElim_symm x _).2 (hx t ht)⟩

/-! ### The replacement of the broom lemma -/

omit [BigMonster L κ 𝕄] [RegularUncountable κ] in
variable (L) in
/-- The set `E` of tuples **reduces** to the set `X` over `M`: the intersection of finitely many
conjugates of `E` over `M` is contained in `X`. -/
def ReducesTo {α : Type*} (M : Set 𝕄) (E X : Set (α → 𝕄)) : Prop :=
  ∃ (r : ℕ) (σ : Fin r → 𝕄 ≃[L] 𝕄), (∀ i, (σ i).Fixes M) ∧ ∀ x, (∀ i, σ i ∘ x ∈ E) → x ∈ X

omit [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- Reductions can be composed: if `E` reduces to `X`, and every set that is contained in `X`
reduces to `X'`, then `E` reduces to `X'`. -/
theorem ReducesTo.trans {α : Type*} {E X X' : Set (α → 𝕄)} (h : ReducesTo L M E X)
    (h' : ∀ E' ⊆ X, ReducesTo L M E' X') : ReducesTo L M E X' := by
  obtain ⟨r, σ, hσ, hE⟩ := h
  obtain ⟨r', σ', hσ', hE'⟩ := h' {x | ∀ i, σ i ∘ x ∈ E} fun x hx => hE x hx
  refine ⟨r * r', fun i => (σ (finProdFinEquiv.symm i).1).comp (σ' (finProdFinEquiv.symm i).2),
    fun i => (hσ _).comp (hσ' _), fun x hx => hE' x fun j i => ?_⟩
  simpa using hx (finProdFinEquiv (i, j))

omit [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- If a chain of sets is given such that `E` reduces to the first set and every subset of a set of
the chain reduces to the next set, then `E` reduces to the last set. -/
theorem ReducesTo.of_forall_lt {α : Type*} {E : Set (α → 𝕄)} {V : ℕ → Set (α → 𝕄)} {k : ℕ}
    (h₀ : ReducesTo L M E (V 0)) (h : ∀ l < k, ∀ E' ⊆ V l, ReducesTo L M E' (V (l + 1))) :
    ReducesTo L M E (V k) := by
  induction k with
  | zero => exact h₀
  | succ k ih => exact (ih fun l hl => h l (by omega)).trans (h k (by omega))

omit [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- Reductions over `M` are invariant under the automorphisms over `M`. -/
theorem ReducesTo.of_fixes {α : Type*} {E X : Set (α → 𝕄)} {τ : 𝕄 ≃[L] 𝕄} (hτ : τ.Fixes M)
    (h : ReducesTo L M {x | τ ∘ x ∈ E} {x | τ ∘ x ∈ X}) : ReducesTo L M E X := by
  obtain ⟨r, σ, hσ, hE⟩ := h
  refine ⟨r, fun i => (τ.comp (σ i)).comp τ.symm, fun i => (hτ.comp (hσ i)).comp hτ.symm,
    fun x hx => ?_⟩
  simpa using hE (τ.symm ∘ x) fun i => by simpa using hx i

omit [BigMonster L κ 𝕄] [RegularUncountable κ] in
/-- Suppose that the type of each of the sets `τₗ Y` over `M` and the sets `τᵢ Y` with `i < l` is
finitely satisfiable in `M`, and that the same is true for the type of `C` over `M` and all these
sets. Then the type of `C` and the sets `τᵢ Y` with `l < i` over `M` and `τₗ Y` is finitely
satisfiable in `M`. -/
theorem CoheirIndep.union_iUnion_Ioi {I : Type*} [LinearOrder I] {C Y : Set 𝕄}
    {τ : I → 𝕄 ≃[L] 𝕄} (h : ∀ l, L.CoheirIndep M (τ l '' Y) (⋃ i ∈ Iio l, τ i '' Y))
    (hC : L.CoheirIndep M C (⋃ i, τ i '' Y)) (l : I) :
    L.CoheirIndep M (C ∪ ⋃ i ∈ Ioi l, τ i '' Y) (τ l '' Y) := by
  have he (s : Set I) : entries (fun i (y : Y) => τ i y) s = ⋃ i ∈ s, τ i '' Y := by
    ext x
    simp [mem_entries]
  have h' := coheirIndep_entries_of_forall_lt (L := L) (M := M) (a := fun i (y : Y) => τ i y)
    (s := Ioi l) (t := {l}) (fun i _ => by
      rw [he, show range (fun y : Y => τ i y) = τ i '' Y by ext x; simp]
      exact h i) (fun i hi j hj => by rwa [mem_singleton_iff.1 hj])
  rw [he, he, biUnion_singleton] at h'
  rw [union_comm]
  exact CoheirIndep.trans_left h' (hC.mono_right (union_subset
    (iUnion₂_subset fun i _ => subset_iUnion (fun i => τ i '' Y) i)
    (subset_iUnion (fun i => τ i '' Y) l)))

/-- **The replacement of the broom lemma.** Let `S` be a finite list of formulas `ψ(x; d)` that
divide over the model `M`. Then there is a small set `W` with the following property. Let `C` be a
small set whose type over `M ∪ W` is finitely satisfiable in `M`, let `X` be a set of tuples that is
invariant under all automorphisms over `M ∪ C`, and let `E` be a set of tuples such that every
element of `E` belongs to `X` or satisfies a formula in `S`. Then `E` reduces to `X` over `M`.

The proof is by induction on the length of `S`. Let `φ(x; b)` be the first formula, let `W₀` be the
set for the other formulas, and let `Y` contain `W₀` and all parameters. We take automorphisms
`τ₀, …, τₖ₋₁` for `φ(x; b)` and `Y` as in `Formula.Divides.exists_fixes_coheirIndep`, and
`W = Y ∪ τ₀ Y ∪ … ∪ τₖ₋₁ Y`. Over `M ∪ C` the set `Y` is conjugate to each `τₗ Y`, and the formulas
`φ(x; τₗ b)` have no common solution. So `E` reduces to the union of `X` and the conjugates under
`τ₀, …, τₖ₋₁` of the other formulas. The conjugates under `τ₀` are removed first, then those under
`τ₁`, and so on. For the step `l` we apply the induction hypothesis, moved by `τₗ`, to `C` together
with the sets `τᵢ Y` for `l < i`. -/
theorem exists_reducesTo (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T] [IsModelSet L M] [SmallerThan κ M]
    {n : ℕ} (S : List (Σ m : ℕ, L.Formula (Fin n ⊕ Fin m) × (Fin m → 𝕄)))
    (hS : ∀ p ∈ S, p.2.1.Divides p.2.2 M) :
    ∃ W : Set 𝕄, SmallerThan κ W ∧ ∀ C : Set 𝕄, SmallerThan κ C → L.CoheirIndep M C W →
      ∀ E X : Set (Fin n → 𝕄),
        (∀ σ : 𝕄 ≃[L] 𝕄, σ.Fixes (M ∪ C) → ∀ x ∈ X, σ ∘ x ∈ X) →
        (∀ x ∈ E, x ∈ X ∨ ∃ p ∈ S, p.2.1.Realize (Sum.elim x p.2.2)) →
        ReducesTo L M E X := by
  induction S with
  | nil =>
    refine ⟨∅, inferInstance, fun C _ _ E X _ hE => ⟨1, fun _ => .refl L 𝕄, fun _ => .refl M,
      fun x hx => ?_⟩⟩
    simpa using hE x (hx 0)
  | cons q S ih =>
    obtain ⟨W₀, hW₀, hW⟩ := ih fun p hp => hS p (.tail _ hp)
    -- the set `Y` contains `W₀` and the parameters of all formulas in the list
    let Y : Set 𝕄 := W₀ ∪ ⋃ p ∈ {p | p ∈ q :: S}, range p.2.2
    have hYp : ∀ p ∈ q :: S, ∀ i, p.2.2 i ∈ Y := fun p hp i =>
      .inr (mem_biUnion (show p ∈ {p | p ∈ q :: S} from hp) (mem_range_self i))
    have hY : SmallerThan κ Y := by
      have : Countable ↥(⋃ p ∈ {p | p ∈ q :: S}, range p.2.2) :=
        ((List.finite_toSet (q :: S)).biUnion fun p _ => finite_range _).countable.to_subtype
      exact inferInstanceAs (SmallerThan κ ↥(W₀ ∪ _))
    -- finitely many conjugates of the first formula without a common solution
    obtain ⟨k, τ, hτ, hi, hinc⟩ := (hS q (.head _)).exists_fixes_coheirIndep hT
      (Y := Y) (range_subset_iff.2 (hYp q (.head _)))
    refine ⟨Y ∪ ⋃ l, τ l '' Y, inferInstance, fun C hC hCW E X hX hE => ?_⟩
    -- over `M ∪ C` the set `Y` is conjugate to `τ l '' Y`
    have hρ (l : Fin k) : ∃ ρ : 𝕄 ≃[L] 𝕄, ρ.Fixes (M ∪ C) ∧ ∀ y ∈ Y, ρ y = τ l y := by
      have hsub : range ((↑) : Y → 𝕄) ∪ range (τ l ∘ ((↑) : Y → 𝕄)) ⊆ Y ∪ ⋃ l, τ l '' Y := by
        rw [range_comp, Subtype.range_coe]
        exact union_subset_union_right _ (subset_iUnion (fun l => τ l '' Y) l)
      obtain ⟨ρ, hρ, hρY⟩ := CoheirIndep.conjOver (hCW.mono_right hsub) ⟨τ l, hτ l, rfl⟩
      exact ⟨ρ, hρ, fun y hy => congrFun hρY ⟨y, hy⟩⟩
    choose ρ hρ hρY using hρ
    -- the sets of the chain: `X` and the conjugates under `τ i` of the other formulas for `l ≤ i`
    let V (l : ℕ) : Set (Fin n → 𝕄) := {x | x ∈ X ∨ ∃ i : Fin k, l ≤ i ∧ ∃ p ∈ S,
      p.2.1.Realize (Sum.elim x (τ i ∘ p.2.2))}
    have h₀ : ReducesTo L M E (V 0) := by
      refine ⟨k, fun l => (ρ l).symm, fun l => ((hρ l).mono subset_union_left).symm,
        fun x hx => ?_⟩
      by_contra hxV
      refine hinc ⟨x, fun l => ?_⟩
      rcases hE _ (hx l) with h | ⟨p, hp, h⟩
      · exact absurd (.inl (by simpa using hX (ρ l) (hρ l) _ h)) hxV
      · rw [(ρ l).realize_sumElim_symm, show ρ l ∘ p.2.2 = τ l ∘ p.2.2 from
          funext fun i => hρY l _ (hYp p hp i)] at h
        rcases List.mem_cons.1 hp with rfl | hp
        · exact h
        · exact absurd (.inr ⟨l, Nat.zero_le _, p, hp, h⟩) hxV
    have hV (l : Fin k) (σ : 𝕄 ≃[L] 𝕄) (hσ : σ.Fixes (M ∪ (C ∪ ⋃ i ∈ Ioi l, τ i '' Y))) :
        ∀ x ∈ V (l + 1), σ ∘ x ∈ V (l + 1) := by
      rintro x (h | ⟨i, hli, p, hp, h⟩)
      · exact .inl (hX σ (hσ.mono (union_subset_union_right _ subset_union_left)) x h)
      · refine .inr ⟨i, hli, p, hp, ?_⟩
        have hp' : σ ∘ τ i ∘ p.2.2 = τ i ∘ p.2.2 := hσ.comp_eq fun j =>
          .inr (.inr (mem_biUnion (show i ∈ Ioi l from hli)
            (mem_image_of_mem _ (hYp p (.tail _ hp) j))))
        rwa [← hp', ← σ.realize_sumElim_symm, Equiv.symm_comp_comp]
    obtain ⟨r, σ, hσ, h⟩ := ReducesTo.of_forall_lt (V := V) (k := k) h₀ fun l hl E' hE' => by
      -- the induction hypothesis, moved by `τ l`
      let l' : Fin k := ⟨l, hl⟩
      have hD : SmallerThan κ (⋃ i ∈ Ioi l', τ i '' Y : Set 𝕄) := by
        rw [biUnion_eq_iUnion]
        infer_instance
      refine .of_fixes (hτ l') (hW ((τ l').symm '' (C ∪ ⋃ i ∈ Ioi l', τ i '' Y)) inferInstance
        ?_ _ _ ?_ ?_)
      · have := (CoheirIndep.union_iUnion_Ioi hi (hCW.mono_right subset_union_right) l'
          ).image_of_fixes coheirSmall_isInvariant (hτ l').symm
        rw [Equiv.symm_image_image] at this
        exact this.mono_right subset_union_left
      · intro σ hσ x hx
        have hσ' := hσ.conj (τ l')
        rw [image_union, (hτ l').image_eq, Equiv.image_symm_image] at hσ'
        simpa using hV l' _ hσ' _ hx
      · rintro x hx
        rcases hE' hx with h | ⟨i, hli, p, hp, h⟩
        · exact .inl (.inl h)
        · rcases hli.eq_or_lt with hli | hli
          · obtain rfl : l' = i := Fin.ext hli
            refine .inr ⟨p, hp, ?_⟩
            rwa [← (τ l').realize_sumElim_symm, Equiv.symm_comp_comp] at h
          · exact .inl (.inr ⟨i, hli, p, hp, h⟩)
    refine ⟨r, σ, hσ, fun x hx => ?_⟩
    rcases h x hx with h | ⟨i, hi, -⟩
    · exact h
    · exact absurd i.2 hi.not_gt

/-- **Forking formulas and inconsistent conjugates.** Let `T` be an NTP₂ theory, and let `φ(x; b)`
be a formula that forks over the small model `M`. Then finitely many conjugates of the formula over
`M` have no common solution. -/
theorem Formula.Forks.exists_conjOver_not_exists_realize (hT : T.IsNTP2) [Nonempty 𝕄] [𝕄 ⊨ T]
    [IsModelSet L M] [SmallerThan κ M] {n m : ℕ} {φ : L.Formula (Fin n ⊕ Fin m)} {b : Fin m → 𝕄}
    (h : φ.Forks b M) :
    ∃ (r : ℕ) (c : Fin r → Fin m → 𝕄), (∀ i, L.ConjOver M b (c i)) ∧
      ¬ ∃ a : Fin n → 𝕄, ∀ i, φ.Realize (Sum.elim a (c i)) := by
  obtain ⟨r, K, ψ, d, hd, hφ⟩ := forks_iff_exists_divides.1 h
  obtain ⟨W, -, hW⟩ := exists_reducesTo hT (List.ofFn fun l => ⟨K l, ψ l, d l⟩) (by
    simpa [List.mem_ofFn] using hd)
  obtain ⟨r', σ, hσ, hE⟩ := hW ∅ inferInstance
    ((coheirIndep_base_left M W).mono_left (empty_subset M)) {x | φ.Realize (Sum.elim x b)} ∅
    (fun _ _ _ hx => hx.elim) fun x hx => by
      obtain ⟨l, hl⟩ := hφ x hx
      exact .inr ⟨⟨K l, ψ l, d l⟩, List.mem_ofFn.2 ⟨l, rfl⟩, hl⟩
  refine ⟨r', fun i => (σ i).symm ∘ b, fun i => ⟨(σ i).symm, (hσ i).symm, rfl⟩, ?_⟩
  rintro ⟨a, ha⟩
  refine hE a fun i => ?_
  have := ((σ i).symm.realize_sumElim_symm a b).2 (ha i)
  exact this

end FirstOrder.Language
