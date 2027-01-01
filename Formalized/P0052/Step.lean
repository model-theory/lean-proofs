module

public import Formalized.P0052.Control
public import Formalized.P0052.Eliminate
public import Formalized.P0052.Lists
import Formalized.Common.EncardUnion

/-!
# P0052: elimination of one variable

A definable family of subsets of a power of the monster model `𝕄` depends on a point `u` and a tuple
`a`, and it has boundedly many members for all `u` and `a`. We replace it by finitely many definable
families that depend on `a` and on a member `i` of a given finite set `J`, but not on `u`
(`P0052.exists_step`). Every trace on `J` of a member of the given family is the trace of a member
of one of the new families, for some `i ∈ J`.

The combinatorial part of the argument is in `Formalized.P0052.Eliminate`. Here we show that the
relations that occur there are definable. The definitions `P0052.Near`, `P0052.Enlarge`,
`P0052.Generic`, `P0052.Coded` and `P0052.Good` speak of the parameters of balls instead of balls.
So `fun_prop` can prove that they are definable.
-/

@[expose] public section

open Set Cardinal FirstOrder

namespace P0052

universe u v

variable {L : Language.{u, v}} {κ : Cardinal.{max u v}} {𝕄 : Type (max u v)} [L.Structure 𝕄]

/-! ### The relations of the combinatorial part are definable -/

section Relations

variable {M : Type*} {K ω α ε : Type}

/-- The ball `δ c` is near `i`: a definable version of `P0052.IsNear`. -/
def Near (δ : (K → M) → Set M) (θ : (α → M) → (ω → M) → Set (K → M)) (k : ℕ) (a : α → M)
    (i : ω → M) (c : K → M) : Prop :=
  ∃ c' ∈ θ a i, ∃ d : Fin k × K → M,
    (∀ l, (δ fun x => d (l, x)).Nonempty ∧ (δ fun x => d (l, x)) ⊂ δ c) ∧
    (∀ l l', (δ fun x => d (l, x)) = (δ fun x => d (l', x)) ∨
      Disjoint (δ fun x => d (l, x)) (δ fun x => d (l', x))) ∧
    (∀ x ∈ δ c, ∃ l, x ∈ δ fun x => d (l, x)) ∧ ∃ l, (δ fun x => d (l, x)) = δ c'

/-- The ball `δ c` belongs to the enlarged set for `i`: a definable version of `P0052.enlarge`. -/
def Enlarge (δ : (K → M) → Set M) (θ : (α → M) → (ω → M) → Set (K → M)) (k : ℕ) (a : α → M)
    (i : ω → M) (c : K → M) : Prop :=
  (∃ c' ∈ θ a i, δ c' = δ c) ∨ ∃ c₁, (δ c₁).Nonempty ∧ Near δ θ k a i c₁ ∧ (δ c).Nonempty ∧
    δ c ⊂ δ c₁ ∧ ∀ d, (δ d).Nonempty → δ c ⊆ δ d → δ d ⊂ δ c₁ → δ d = δ c

/-- The point `u` of `δ c` is generic for `i`: a definable version of `P0052.IsGeneric`. -/
def Generic (δ : (K → M) → Set M) (θ : (α → M) → (ω → M) → Set (K → M)) (a : α → M) (i : ω → M)
    (c : K → M) (u : M) : Prop := ∀ c' ∈ θ a i, δ c' ⊂ δ c → u ∉ δ c'

/-- A definable version of `P0052.codedSet`. -/
def Coded (δ : (K → M) → Set M) (θ : (α → M) → (ω → M) → Set (K → M)) (k : ℕ)
    (E : (ε → M) → M → (α → M) → Prop) (χ : (ω → M) → (ε → M) → M → (α → M) → Prop)
    (a : α → M) (c : K → M) {r : ℕ} (s : Fin r → ω → M) (b : Fin r → Prop) : Set (ω → M) :=
  {i | ¬ Near δ θ k a i c ∧ ∃ u ∈ δ c, (∀ l, Generic δ θ a (s l) c u) ∧ Generic δ θ a i c u ∧
    ∃ e, E e u a ∧ (∀ l, χ (s l) e u a ↔ b l) ∧ χ i e u a}

/-- A definable version of `P0052.IsGood`. -/
def Good (δ : (K → M) → Set M) (θ : (α → M) → (ω → M) → Set (K → M)) (k : ℕ)
    (E : (ε → M) → M → (α → M) → Prop) (χ : (ω → M) → (ε → M) → M → (α → M) → Prop) (q : ℕ)
    (a : α → M) (c : K → M) (Z : Set (ω → M)) : Prop :=
  (∀ i ∈ Z, ¬ Near δ θ k a i c) ∧
    ∀ s : Fin q × ω → M, (∀ l, ¬ Near δ θ k a (fun x => s (l, x)) c) →
      ∃ u ∈ δ c, (∀ l, Generic δ θ a (fun x => s (l, x)) c u) ∧
        ((∃ e, E e u a ∧ ∀ l, χ (fun x => s (l, x)) e u a ↔ (fun x => s (l, x)) ∈ Z) ∨
          ∀ l, (fun x => s (l, x)) ∉ Z)

variable {δ : (K → M) → Set M} {θ : (α → M) → (ω → M) → Set (K → M)} {k : ℕ}
  {E : (ε → M) → M → (α → M) → Prop} {χ : (ω → M) → (ε → M) → M → (α → M) → Prop} {a : α → M}

theorem near_iff {i : ω → M} {c : K → M} :
    Near δ θ k a i c ↔ IsNear (balls δ) (fun i => δ '' θ a i) k i (δ c) := by
  classical
  constructor
  · rintro ⟨c', hc', d, hd, hdisj, hcov, l, hl⟩
    refine ⟨δ c', ⟨c', hc', rfl⟩, Finset.univ.image fun l => δ fun x => d (l, x),
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simpa using fun l => ⟨(hd l).1, _, rfl⟩
    · simpa using fun l => (hd l).2
    · intro A hA B hB hAB
      simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hA hB
      obtain ⟨l, rfl⟩ := hA
      obtain ⟨l', rfl⟩ := hB
      exact (hdisj l l').resolve_left hAB
    · refine subset_antisymm (sUnion_subset ?_) fun x hx => ?_
      · simpa using fun l => (hd l).2.subset
      · obtain ⟨l, hl⟩ := hcov x hx
        exact ⟨_, by simp, hl⟩
    · simpa using ⟨l, hl⟩
    · exact Finset.card_image_le.trans (by simp)
  · rintro ⟨_, ⟨c', hc', rfl⟩, 𝒞, h𝒞, hmem, hcard⟩
    obtain ⟨g, hg⟩ := exists_tuple_range_eq (.inl ⟨_, hmem⟩) hcard
    have hg' (l : Fin k) : g l ∈ 𝒞 := by
      have : g l ∈ range g := ⟨l, rfl⟩
      rwa [hg] at this
    choose hne d hd using fun l => h𝒞.mem _ (hg' l)
    refine ⟨c', hc', fun x => d x.1 x.2, fun l => ?_, fun l l' => ?_, fun x hx => ?_, ?_⟩
    · change (δ (d l)).Nonempty ∧ δ (d l) ⊂ δ c
      rw [hd l]
      exact ⟨hne l, h𝒞.ssubset _ (hg' l)⟩
    · change δ (d l) = δ (d l') ∨ Disjoint (δ (d l)) (δ (d l'))
      rw [hd l, hd l']
      exact or_iff_not_imp_left.2 (h𝒞.pairwiseDisjoint (hg' l) (hg' l'))
    · obtain ⟨B, hB, hxB⟩ : x ∈ ⋃₀ (𝒞 : Set (Set M)) := h𝒞.sUnion_eq ▸ hx
      rw [← hg] at hB
      obtain ⟨l, rfl⟩ := hB
      exact ⟨l, (hd l).symm ▸ hxB⟩
    · have : δ c' ∈ range g := hg ▸ hmem
      obtain ⟨l, hl⟩ := this
      exact ⟨l, (hd l).trans hl⟩

theorem enlarge_iff {i : ω → M} {c : K → M} :
    Enlarge δ θ k a i c ↔ δ c ∈ enlarge (balls δ) (fun i => δ '' θ a i) k i := by
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨c₁, hne, hnear, hc, hcc₁, hmax⟩
    refine ⟨δ c₁, mem_balls.2 hne, near_iff.1 hnear, mem_balls.2 hc, hcc₁, ?_⟩
    rintro _ ⟨hd, d, rfl⟩ h h'
    exact hmax d hd h h'
  · rintro ⟨_, ⟨hne, c₁, rfl⟩, hnear, hc, hcc₁, hmax⟩
    exact ⟨c₁, hne, near_iff.2 hnear, hc.1, hcc₁, fun d hd h h' => hmax _ (mem_balls.2 hd) h h'⟩

theorem generic_iff {i : ω → M} {c : K → M} {u : M} :
    Generic δ θ a i c u ↔ IsGeneric (fun i => δ '' θ a i) (δ c) i u := by
  simp [Generic, IsGeneric]

theorem coded_eq {q : ℕ} {f : M → Fin q → Set (ω → M)}
    (hf : ∀ u, Enumerates (f u) (familyOf E χ u a)) {c : K → M} {r : ℕ} (s : Fin r → ω → M)
    (b : Fin r → Prop) :
    Coded δ θ k E χ a c s b = codedSet (balls δ) f (fun i => δ '' θ a i) k (δ c) s b := by
  ext i
  simp only [Coded, codedSet, mem_ofPred_eq, near_iff, generic_iff]
  refine and_congr_right fun _ => exists_congr fun u => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨e, he, hb, hi⟩
    obtain ⟨j, hj, -⟩ := (hf u).existsUnique _ ⟨e, he, rfl⟩ ⟨i, hi⟩
    exact ⟨j, by simpa [hj] using hb, by simpa [hj] using hi⟩
  · rintro ⟨j, hb, hi⟩
    obtain ⟨e, he, hj⟩ := (hf u).mem j ⟨i, hi⟩
    rw [← hj] at hb hi
    exact ⟨e, he, hb, hi⟩

theorem good_iff {q : ℕ} {f : M → Fin q → Set (ω → M)}
    (hf : ∀ u, Enumerates (f u) (familyOf E χ u a)) {c : K → M} {Z : Set (ω → M)} :
    Good δ θ k E χ q a c Z ↔ IsGood (balls δ) f (fun i => δ '' θ a i) k (δ c) Z := by
  simp only [Good, IsGood, near_iff, generic_iff, Shows]
  refine and_congr_right fun _ => ?_
  rw [← (Equiv.curry (Fin q) ω M).forall_congr_right]
  refine forall_congr' fun s => imp_congr_right fun _ => exists_congr fun u =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  change _ ↔ ∃ j, ∀ l, (fun x => s (l, x)) ∈ f u j ↔ (fun x => s (l, x)) ∈ Z
  constructor
  · rintro (⟨e, he, h⟩ | h)
    · rcases Set.eq_empty_or_nonempty {i | χ i e u a} with h0 | h0
      · obtain ⟨j, hj⟩ := (hf u).exists_eq_empty
        refine ⟨j, fun l => ?_⟩
        rw [hj, ← h l]
        exact iff_of_false (fun h => h) fun h' => (Set.ext_iff.1 h0 _).1 h'
      · obtain ⟨j, hj, -⟩ := (hf u).existsUnique _ ⟨e, he, rfl⟩ h0
        exact ⟨j, by simpa [hj] using h⟩
    · obtain ⟨j, hj⟩ := (hf u).exists_eq_empty
      exact ⟨j, by simpa [hj] using h⟩
  · rintro ⟨j, hj⟩
    rcases Set.eq_empty_or_nonempty (f u j) with h0 | h0
    · exact .inr fun l hl => by simpa [h0] using (hj l).2 hl
    · obtain ⟨e, he, h⟩ := (hf u).mem j h0
      rw [← h] at hj
      exact .inl ⟨e, he, hj⟩

end Relations

/-! ### Definability -/

section Definability

variable {M : Type*} [L.Structure M] {K ω α ε : Type} [Finite K] [Finite ε]
  {X : Type*} [L.DefinableSpace M X] {δ : (K → M) → Set M}
  {θ : (α → M) → (ω → M) → Set (K → M)} {k : ℕ}
  {E : (ε → M) → M → (α → M) → Prop} {χ : (ω → M) → (ε → M) → M → (α → M) → Prop}
  {a : X → α → M} {i : X → ω → M} {c : X → K → M} {u : X → M}

@[fun_prop]
theorem definableMap_near (hδ : L.DefinableMap M δ)
    (hθ : L.DefinableMap M fun x : (α → M) × (ω → M) => θ x.1 x.2) (ha : L.DefinableMap M a)
    (hi : L.DefinableMap M i) (hc : L.DefinableMap M c) :
    L.DefinableMap M fun x => Near δ θ k (a x) (i x) (c x) := by
  unfold Near
  fun_prop

@[fun_prop]
theorem definableMap_enlarge (hδ : L.DefinableMap M δ)
    (hθ : L.DefinableMap M fun x : (α → M) × (ω → M) => θ x.1 x.2) (ha : L.DefinableMap M a)
    (hi : L.DefinableMap M i) (hc : L.DefinableMap M c) :
    L.DefinableMap M fun x => Enlarge δ θ k (a x) (i x) (c x) := by
  unfold Enlarge
  fun_prop

@[fun_prop]
theorem definableMap_generic (hδ : L.DefinableMap M δ)
    (hθ : L.DefinableMap M fun x : (α → M) × (ω → M) => θ x.1 x.2) (ha : L.DefinableMap M a)
    (hi : L.DefinableMap M i) (hc : L.DefinableMap M c) (hu : L.DefinableMap M u) :
    L.DefinableMap M fun x => Generic δ θ (a x) (i x) (c x) (u x) := by
  unfold Generic
  fun_prop

@[fun_prop]
theorem definableMap_coded (hδ : L.DefinableMap M δ)
    (hθ : L.DefinableMap M fun x : (α → M) × (ω → M) => θ x.1 x.2)
    (hE : L.DefinableMap M fun x : (ε → M) × M × (α → M) => E x.1 x.2.1 x.2.2)
    (hχ : L.DefinableMap M fun x : (ω → M) × (ε → M) × M × (α → M) =>
      χ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (ha : L.DefinableMap M a) (hc : L.DefinableMap M c) {r : ℕ} {s : X → Fin r → ω → M}
    (hs : L.DefinableMap M s) (b : Fin r → Prop) :
    L.DefinableMap M fun x => Coded δ θ k E χ (a x) (c x) (s x) b := by
  unfold Coded
  fun_prop

@[fun_prop]
theorem definableMap_good [Finite ω] (hδ : L.DefinableMap M δ)
    (hθ : L.DefinableMap M fun x : (α → M) × (ω → M) => θ x.1 x.2)
    (hE : L.DefinableMap M fun x : (ε → M) × M × (α → M) => E x.1 x.2.1 x.2.2)
    (hχ : L.DefinableMap M fun x : (ω → M) × (ε → M) × M × (α → M) =>
      χ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (ha : L.DefinableMap M a) (hc : L.DefinableMap M c) {q : ℕ} {Z : X → Set (ω → M)}
    (hZ : L.DefinableMap M Z) :
    L.DefinableMap M fun x => Good δ θ k E χ q (a x) (c x) (Z x) := by
  unfold Good
  fun_prop

end Definability

/-- **Elimination of one variable.** Let a definable family of subsets of a power of `𝕄` depend on a
point `u` and a tuple `a`, and let it have at most `p` members for all `u` and `a`. Then there are
finitely many definable families that depend on `a` and a member `i` of the finite set `J`, but not
on `u`, such that all traces on `J` of members of the given family are traces of members of the new
families. The new families, too, have boundedly many members. -/
theorem exists_step (h𝕄 : L.IsMonster κ 𝕄) (hκ : ℵ₀ < κ) (hL : L.card < κ)
    (hB : HasUniformBalls L 𝕄) {ε ω α : Type} [Finite ε] [Finite ω] [Finite α]
    {E : (ε → 𝕄) → 𝕄 → (α → 𝕄) → Prop} {χ : (ω → 𝕄) → (ε → 𝕄) → 𝕄 → (α → 𝕄) → Prop}
    (hE : L.DefinableMap 𝕄 fun x : (ε → 𝕄) × 𝕄 × (α → 𝕄) => E x.1 x.2.1 x.2.2)
    (hχ : L.DefinableMap 𝕄 fun x : (ω → 𝕄) × (ε → 𝕄) × 𝕄 × (α → 𝕄) =>
      χ x.1 x.2.1 x.2.2.1 x.2.2.2)
    {p : ℕ} (hp : ∀ u a, (familyOf E χ u a).encard ≤ p) :
    ∃ (ε' ι : Type) (_ : Finite ε') (_ : Finite ι)
      (E' : ι → (ε' → 𝕄) → (α → 𝕄) → (ω → 𝕄) → Prop)
      (χ' : ι → (ω → 𝕄) → (ε' → 𝕄) → (α → 𝕄) → (ω → 𝕄) → Prop) (p' : ℕ),
      (∀ b, L.DefinableMap 𝕄 fun x : (ε' → 𝕄) × (α → 𝕄) × (ω → 𝕄) => E' b x.1 x.2.1 x.2.2) ∧
      (∀ b, L.DefinableMap 𝕄 fun x : (ω → 𝕄) × (ε' → 𝕄) × (α → 𝕄) × (ω → 𝕄) =>
        χ' b x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      (∀ b a i, (familyOf (E' b) (χ' b) a i).encard ≤ p') ∧
      ∀ a u e, E e u a → ∀ J : Finset (ω → 𝕄), J.Nonempty →
        ∃ i ∈ J, ∃ b e', E' b e' a i ∧ ∀ i' ∈ J, χ i' e u a ↔ χ' b i' e' a i := by
  -- An enumeration of the family, and sets of balls that control it.
  choose f hf using fun a u => exists_enumerates (hp u a)
  obtain ⟨K, _, δ, θ, m, hδ, hθ, h𝓑, hcontrol⟩ := exists_isControl h𝕄 hκ hL hB hE hχ hf
  let k : ℕ := (2 * (p + 1) - 1) * m
  refine ⟨K ⊕ Fin p × ω, Fin p → Prop, inferInstance, inferInstance,
    fun b e' a i => Enlarge δ θ k a i (fun x => e' (.inl x)) ∧
      Good δ θ k E χ (p + 1) a (fun x => e' (.inl x))
        (Coded δ θ k E χ a (fun x => e' (.inl x)) (fun l x => e' (.inr (l, x))) b),
    fun b i' e' a _ => i' ∈ Coded δ θ k E χ a (fun x => e' (.inl x))
      (fun l x => e' (.inr (l, x))) b,
    (m + m * k * k) * (p + 1), ?_, ?_, ?_, ?_⟩
  · intro b
    fun_prop
  · intro b
    fun_prop
  · -- The new families have boundedly many members.
    intro b a i
    refine le_trans (encard_le_encard ?_) ((encard_biUnion_le_mul
      ((hcontrol a).encard_enlarge_le h𝓑 k i) fun B hB => (hcontrol a).encard_isGood_le h𝓑
        (Nat.le_add_left 1 p) le_rfl ((hcontrol a).enlarge_subset k i hB)).trans
          (le_of_eq (by push_cast; rfl)))
    rintro _ ⟨e', ⟨h₁, h₂⟩, rfl⟩
    exact mem_iUnion₂.2 ⟨_, enlarge_iff.1 h₁, (good_iff (hf a)).1 h₂⟩
  · -- Every trace of the given family is a trace of one of the new families.
    intro a u e he J hJ
    obtain ⟨j, hj⟩ : ∃ j, ∀ i ∈ J, i ∈ f a u j ↔ χ i e u a := by
      rcases Set.eq_empty_or_nonempty {i | χ i e u a} with h0 | h0
      · obtain ⟨j, hj⟩ := (hf a u).exists_eq_empty
        exact ⟨j, fun i _ => by rw [hj]; exact (Set.ext_iff.1 h0 i).symm⟩
      · obtain ⟨j, hj, -⟩ := (hf a u).existsUnique _ ⟨e, he, rfl⟩ h0
        exact ⟨j, fun i _ => by rw [hj]; rfl⟩
    obtain ⟨i, hi, B, hB, s, b, hgood, hcoded⟩ := (hcontrol a).exists_codedSet h𝓑 le_rfl hJ u j
    obtain ⟨-, c, rfl⟩ := (hcontrol a).enlarge_subset k i hB
    refine ⟨i, hi, b, Sum.elim c fun x => s x.1 x.2, ⟨enlarge_iff.2 hB, ?_⟩, fun i' hi' => ?_⟩
    · rw [good_iff (hf a), coded_eq (hf a)]
      exact hgood
    · rw [← hj i' hi', ← hcoded i' hi']
      change _ ↔ i' ∈ Coded δ θ k E χ a c s b
      rw [coded_eq (hf a)]

end P0052
