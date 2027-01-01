module

public import Formalized.P0109.Definable
public import Formalized.P0109.DoubleCover
public import Mathlib.Algebra.Ring.Semireal.Defs
import Formalized.P0109.UnitQuaternions
import Mathlib.Tactic.LinearCombination

/-!
# Definable extensions of a group that has a double cover

Let `F` be a formally real field such that for every `a ∈ F` one of the elements `a` and `-a` is a
square, for example a real closed field. Let `q : K → G` be a double cover, and let `ε` be the
nontrivial element of its kernel. Suppose that `K` and `G` are definable groups in powers of `F`,
that `q` is definable, and that the coordinates of `ε x` are the coordinates of `x` with the
opposite sign. All this without parameters; see `P0109.IsDefinableDoubleCover` for the precise
conditions. In this file we show:

* `P0109.IsDefinableDoubleCover.hasDefinableCocycle`: suppose that `q` lifts to an extension of `G`,
  and that the values of the lift commute with the elements of the kernel. Then the extension has a
  definable cocycle, without parameters.
* `P0109.IsDefinableDoubleCover.hasDefinableModel`: if in addition the kernel is finite, then the
  extension is equivalent to one that is definable without parameters.

The file also contains the simple case of an extension that splits
(`P0109.hasDefinableModel_of_splitting`).

For the proof we need a definable section of `q`. We call a tuple of elements of `F` *normalized* if
its first coordinate different from `0` is a square (`P0109.IsNormalizedTuple`). For every tuple
`w ≠ 0` exactly one of the tuples `w` and `-w` is normalized. So over every `g ∈ G` there is exactly
one element `n(g)` of `K` with normalized coordinates. If `ℓ` is a lift of `q`, then we use the
section `g ↦ ℓ(n(g))`. The product `n(g) n(h)` is `n(gh)` or `ε n(gh)`, and accordingly the value of
the cocycle at `(g,h)` is `1` or the element `ℓ(ε)` of the kernel. It is a definable condition that
the coordinates of `n(g) n(h)` are normalized.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v

namespace P0109

variable {F : Type*} [Field F]

/-! ### Normalized tuples -/

/-- A tuple is *normalized* if its first coordinate that is different from `0` is a square. -/
def IsNormalizedTuple {n : ℕ} (w : Fin n → F) : Prop :=
  ∃ i, (∀ j, j < i → w j = 0) ∧ w i ≠ 0 ∧ IsSquare (w i)

theorem isNormalizedTuple_iff {n : ℕ} {w : Fin n → F} {i : Fin n} (h : ∀ j, j < i → w j = 0)
    (hi : w i ≠ 0) : IsNormalizedTuple w ↔ IsSquare (w i) := by
  refine ⟨?_, fun h' => ⟨i, h, hi, h'⟩⟩
  rintro ⟨k, hk, hk0, hk'⟩
  rcases lt_trichotomy i k with h1 | rfl | h1
  · exact absurd (hk i h1) hi
  · exact hk'
  · exact absurd (h k h1) hk0

theorem exists_first_ne_zero {n : ℕ} {w : Fin n → F} (hw : w ≠ 0) :
    ∃ i, (∀ j, j < i → w j = 0) ∧ w i ≠ 0 := by
  obtain ⟨i, hi, h⟩ := wellFounded_lt.has_min {i | w i ≠ 0} (Function.ne_iff.1 hw)
  exact ⟨i, fun j hj => not_not.1 fun h' => h j h' hj, hi⟩

/-- A tuple whose coordinates are squares is normalized, if it is not zero. -/
theorem isNormalizedTuple_of_isSquare {n : ℕ} {w : Fin n → F} (hw : w ≠ 0)
    (h : ∀ i, IsSquare (w i)) : IsNormalizedTuple w :=
  let ⟨i, hi, hi0⟩ := exists_first_ne_zero hw
  ⟨i, hi, hi0, h i⟩

/-- For every tuple `w ≠ 0`, exactly one of the tuples `w` and `-w` is normalized. -/
theorem isNormalizedTuple_neg_iff [IsSemireal F] (hF : ∀ a : F, IsSquare a ∨ IsSquare (-a)) {n : ℕ}
    {w : Fin n → F} (hw : w ≠ 0) : IsNormalizedTuple (-w) ↔ ¬ IsNormalizedTuple w := by
  obtain ⟨i, hi, hi0⟩ := exists_first_ne_zero hw
  rw [isNormalizedTuple_iff hi hi0, isNormalizedTuple_iff (i := i)
    (fun j hj => by rw [Pi.neg_apply, hi j hj, neg_zero]) (by rwa [Pi.neg_apply, neg_ne_zero]),
    Pi.neg_apply]
  constructor
  · rintro ⟨b, hb⟩ ⟨c, hc⟩
    have h1 : b = 0 := eq_zero_of_mul_self_add_eq_zero (s := c * c) (IsSumSq.mul_self c)
      (by linear_combination -hb - hc)
    exact hi0 (by linear_combination -hb - b * h1)
  · exact (hF _).resolve_left

section Definable

variable {L : Language.{u, v}} [L.Structure F] [DefinableField L F] {A : Set F}

@[fun_prop]
theorem definableOver_isNormalizedTuple {X : Type*} [PlotSpace L F X] {n : ℕ} {f : X → Fin n → F}
    (hf : L.DefinableOver A f) : L.DefinableOver A fun x => IsNormalizedTuple (f x) := by
  unfold IsNormalizedTuple IsSquare
  fun_prop

end Definable

/-! ### Extensions that split -/

variable {α β : Type} {K G : Type*} [Group K] [Group G]

omit [Field F] in
/-- If the multiplication of a group is definable, then the underlying set is definable. -/
theorem isDefinableSetOver_range_of_mul {L : Language.{u, v}} [L.Structure F] [Finite β]
    {κ : K → β → F} (h : L.IsDefinableSetOver (∅ : Set F) {p : (β ⊕ β) ⊕ β → F |
      ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))}) :
    L.IsDefinableSetOver (∅ : Set F) (range κ) := by
  obtain ⟨M, hM⟩ : ∃ M, M = {p : (β ⊕ β) ⊕ β → F |
    ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))} := ⟨_, rfl⟩
  have hM' : L.IsDefinableSetOver (∅ : Set F) M := hM ▸ h
  have h1 : range κ = {p | ∃ w w' : β → F, Sum.elim (Sum.elim p w) w' ∈ M} := by
    ext p
    simp only [mem_ofPred_eq, hM, eq_sumElim_iff]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨κ x, κ (x * x), x, x, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨w, w', x, y, ⟨h2, -⟩, -⟩
      exact ⟨x, h2.symm⟩
  rw [h1]
  unfold IsDefinableSetOver
  simp only [mem_ofPred_eq]
  fun_prop (disch := assumption)

/-- Let `K` be a definable group in a power of a field `F` of characteristic `0`, and consider an
extension of `K` by a finite group `Γ`. If there is a splitting whose values commute with the
elements of `Γ`, then the extension is equivalent to one that is definable without parameters. -/
theorem hasDefinableModel_of_splitting {L : Language.{u, v}} [L.Structure F] [DefinableField L F]
    [CharZero F] [Finite β] {κ : K → β → F} (hκ : Function.Injective κ)
    (h : L.IsDefinableSetOver (∅ : Set F) {p : (β ⊕ β) ⊕ β → F |
      ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))})
    {Γ E : Type*} [Group Γ] [Finite Γ] [Group E] {S : GroupExtension Γ E K} (s : S.Splitting)
    (hs : ∀ (x : K) (γ : Γ), Commute (s x) (S.inl γ)) : HasDefinableModel L (∅ : Set F) S κ :=
  have h1 := isDefinableSetOver_iff_definable.1 (isDefinableSetOver_range_of_mul h)
  (hasDefinableCocycle_of_splitting h1 s hs).hasDefinableModel hκ h1
    (isDefinableSetOver_iff_definable.1 h) (exists_injective_definable Γ)

/-! ### Definable double covers -/

/-- Let `q : K → G` be a double cover, and let `ε` be the nontrivial element of the kernel. Suppose
that the elements of `K` and `G` are given by coordinates in the field `F`. The double cover is
*definable* if the multiplication of `K` and the homomorphism `q` are definable without parameters.
We also require that the coordinates of `ε x` are the coordinates of `x` with the opposite sign, and
that the coordinates of the neutral element of `K` are squares, for example `0` or `1`. -/
structure IsDefinableDoubleCover (L : Language.{u, v}) [L.Structure F] (q : K →* G) (ε : K)
    (κ : K → β → F) (ι : G → α → F) : Prop extends IsDoubleCover q ε where
  /-- An element of `K` is determined by its coordinates. -/
  injective_source : Function.Injective κ
  /-- An element of `G` is determined by its coordinates. -/
  injective_target : Function.Injective ι
  /-- The coordinates of `ε x` are the coordinates of `x` with the opposite sign. -/
  coord_eps_mul : ∀ x, κ (ε * x) = -κ x
  /-- The coordinates of the neutral element are squares. -/
  isSquare_coord_one : ∀ i, IsSquare (κ 1 i)
  /-- The multiplication of `K` is definable. -/
  definable_mul : L.IsDefinableSetOver (∅ : Set F) {p : (β ⊕ β) ⊕ β → F |
    ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))}
  /-- The homomorphism is definable. -/
  definable_map : L.IsDefinableSetOver (∅ : Set F) {p : β ⊕ α → F |
    ∃ x : K, p = Sum.elim (κ x) (ι (q x))}

namespace IsDefinableDoubleCover

variable {L : Language.{u, v}} [L.Structure F] {q : K →* G} {ε : K} {κ : K → β → F} {ι : G → α → F}

theorem coord_ne_zero (hq : IsDefinableDoubleCover L q ε κ ι) (x : K) : κ x ≠ 0 := by
  intro h
  have h1 : κ (ε * x) = κ x := by rw [hq.coord_eps_mul, h, neg_zero]
  exact hq.ne_one (mul_eq_right.1 (hq.injective_source h1))

/-- The underlying set of `G` is definable. -/
theorem isDefinableSetOver_range [Finite β] (hq : IsDefinableDoubleCover L q ε κ ι) :
    L.IsDefinableSetOver (∅ : Set F) (range ι) := by
  obtain ⟨R, hR⟩ : ∃ R, R = {p : β ⊕ α → F | ∃ x : K, p = Sum.elim (κ x) (ι (q x))} := ⟨_, rfl⟩
  have hR' : L.IsDefinableSetOver (∅ : Set F) R := hR ▸ hq.definable_map
  have h : range ι = {p | ∃ w : β → F, Sum.elim w p ∈ R} := by
    ext p
    simp only [mem_ofPred_eq, hR, eq_sumElim_iff]
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨x, rfl⟩ := hq.surjective g
      exact ⟨κ x, x, rfl, rfl⟩
    · rintro ⟨w, x, -, h⟩
      exact ⟨q x, h.symm⟩
  rw [h]
  unfold IsDefinableSetOver
  simp only [mem_ofPred_eq]
  fun_prop (disch := assumption)

/-- The multiplication of `G` is definable. -/
theorem isDefinableSetOver_mul [Finite β] (hq : IsDefinableDoubleCover L q ε κ ι) :
    L.IsDefinableSetOver (∅ : Set F) {p : (α ⊕ α) ⊕ α → F |
      ∃ g h : G, p = Sum.elim (Sum.elim (ι g) (ι h)) (ι (g * h))} := by
  obtain ⟨R, hR⟩ : ∃ R, R = {p : β ⊕ α → F | ∃ x : K, p = Sum.elim (κ x) (ι (q x))} := ⟨_, rfl⟩
  have hR' : L.IsDefinableSetOver (∅ : Set F) R := hR ▸ hq.definable_map
  obtain ⟨M, hM⟩ : ∃ M, M = {p : (β ⊕ β) ⊕ β → F |
    ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))} := ⟨_, rfl⟩
  have hM' : L.IsDefinableSetOver (∅ : Set F) M := hM ▸ hq.definable_mul
  have h : {p : (α ⊕ α) ⊕ α → F | ∃ g h : G, p = Sum.elim (Sum.elim (ι g) (ι h)) (ι (g * h))} =
      {p | ∃ w w' w'' : β → F, Sum.elim (Sum.elim w w') w'' ∈ M ∧
        Sum.elim w (fun a => p (.inl (.inl a))) ∈ R ∧
        Sum.elim w' (fun a => p (.inl (.inr a))) ∈ R ∧
        Sum.elim w'' (fun a => p (.inr a)) ∈ R} := by
    ext p
    simp only [mem_ofPred_eq, hR, hM, eq_sumElim_iff, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨g, h, ⟨h1, h2⟩, h3⟩
      obtain ⟨x, rfl⟩ := hq.surjective g
      obtain ⟨y, rfl⟩ := hq.surjective h
      exact ⟨κ x, κ y, κ (x * y), ⟨x, y, ⟨rfl, rfl⟩, rfl⟩, ⟨x, rfl, h1⟩, ⟨y, rfl, h2⟩,
        ⟨x * y, rfl, by rw [h3, map_mul]⟩⟩
    · rintro ⟨w, w', w'', ⟨x, y, ⟨h1, h2⟩, h3⟩, ⟨x', h4, h5⟩, ⟨y', h6, h7⟩, ⟨u, h8, h9⟩⟩
      obtain rfl := hq.injective_source (h1.symm.trans h4)
      obtain rfl := hq.injective_source (h2.symm.trans h6)
      obtain rfl := hq.injective_source (h3.symm.trans h8)
      exact ⟨q x, q y, ⟨h5, h7⟩, by rw [h9, map_mul]⟩
  rw [h]
  unfold IsDefinableSetOver
  simp only [mem_ofPred_eq]
  fun_prop (disch := assumption)

variable [DefinableField L F] {Γ E : Type*} [Group Γ] [Group E] {S : GroupExtension Γ E G}

/-- **Definable cocycles.** Let `F` be a formally real field such that for every `a ∈ F` one of the
elements `a` and `-a` is a square, and let `q : K → G` be a definable double cover. Suppose that `q`
lifts to an extension of `G`, and that the values of the lift commute with the elements of the
kernel. Then this extension has a cocycle that is definable without parameters. -/
theorem hasDefinableCocycle [Finite β] [Finite α] [IsSemireal F]
    (hF : ∀ a : F, IsSquare a ∨ IsSquare (-a)) (hq : IsDefinableDoubleCover L q ε κ ι) {ℓ : K →* E}
    (hℓ : S.rightHom.comp ℓ = q) (hℓΓ : ∀ (x : K) (γ : Γ), Commute (ℓ x) (S.inl γ)) :
    HasDefinableCocycle L (∅ : Set F) S ι := by
  have hℓ' : ∀ x, S.rightHom (ℓ x) = q x := DFunLike.congr_fun hℓ
  obtain ⟨z, hz, hℓz⟩ := hq.exists_lift_eps_eq hℓ
  -- the elements of `K` with normalized coordinates
  obtain ⟨m, ⟨b⟩⟩ := Finite.exists_equiv_fin β
  let N : (β → F) → Prop := fun w => IsNormalizedTuple fun i => w (b.symm i)
  have hN : ∀ x, N (κ (ε * x)) ↔ ¬ N (κ x) := by
    intro x
    rw [hq.coord_eps_mul]
    refine isNormalizedTuple_neg_iff hF fun h => hq.coord_ne_zero x (funext fun i => ?_)
    have h1 := congrFun h (b i)
    rwa [b.symm_apply_apply] at h1
  have hN1 : N (κ 1) := by
    refine isNormalizedTuple_of_isSquare (fun h => hq.coord_ne_zero 1 (funext fun i => ?_))
      fun i => hq.isSquare_coord_one _
    have h1 := congrFun h (b i)
    rwa [b.symm_apply_apply] at h1
  have hex : ∀ g, ∃ x, q x = g ∧ N (κ x) := by
    intro g
    obtain ⟨x, rfl⟩ := hq.surjective g
    by_cases hx : N (κ x)
    · exact ⟨x, rfl, hx⟩
    · exact ⟨ε * x, by rw [map_mul, hq.map_eps, one_mul], (hN x).2 hx⟩
  choose n hn hnN using hex
  have hn' : ∀ x, N (κ x) → n (q x) = x := by
    intro x hx
    rcases hq.map_eq_map_iff.1 (hn (q x)) with h | h
    · exact h
    · exact absurd hx ((hN x).1 (h ▸ hnN (q x)))
  refine ⟨⟨fun g => ℓ (n g), fun g => (hℓ' _).trans (hn g)⟩, ?_, fun g => hℓΓ (n g), fun γ => ?_⟩
  · have h := hn' 1 hN1
    rw [map_one] at h
    exact (congrArg ℓ h).trans (map_one ℓ)
  · -- for the product of two normalized elements `x` and `y`, either `xy` or `εxy` is normalized
    have key : ∀ x y : K, ℓ x * ℓ y = S.inl γ * ℓ (n (q x * q y)) ↔
        ((N (κ (x * y)) ∧ γ = 1) ∨ (¬ N (κ (x * y)) ∧ γ = z)) := by
      intro x y
      rw [← map_mul q]
      by_cases h1 : N (κ (x * y))
      · rw [hn' (x * y) h1, map_mul ℓ]
        simp only [h1, not_true_eq_false, true_and, false_and, or_false]
        rw [eq_comm, mul_eq_right, S.inl_injective.eq_iff' (map_one _)]
      · have h3 : q (x * y) = q (ε * (x * y)) := by rw [map_mul q ε, hq.map_eps, one_mul]
        rw [h3, hn' _ ((hN (x * y)).2 h1), map_mul ℓ ε, hℓz, map_mul ℓ]
        simp only [h1, not_false_eq_true, true_and, false_and, false_or]
        rw [← mul_assoc, eq_comm, mul_eq_right, ← map_mul, S.inl_injective.eq_iff' (map_one _),
          mul_eq_one_iff_eq_inv, ← mul_eq_one_iff_eq_inv.1 ((sq z).symm.trans hz)]
    -- names for the definable sets
    obtain ⟨R, hR⟩ : ∃ R, R = {p : β ⊕ α → F | ∃ x : K, p = Sum.elim (κ x) (ι (q x))} := ⟨_, rfl⟩
    have hR' : L.IsDefinableSetOver (∅ : Set F) R := hR ▸ hq.definable_map
    obtain ⟨M, hM⟩ : ∃ M, M = {p : (β ⊕ β) ⊕ β → F |
      ∃ x y : K, p = Sum.elim (Sum.elim (κ x) (κ y)) (κ (x * y))} := ⟨_, rfl⟩
    have hM' : L.IsDefinableSetOver (∅ : Set F) M := hM ▸ hq.definable_mul
    have h : {p : α ⊕ α → F | ∃ g h : G, p = Sum.elim (ι g) (ι h) ∧
          ℓ (n g) * ℓ (n h) = S.inl γ * ℓ (n (g * h))} =
        {p | ∃ w w' w'' : β → F, Sum.elim (Sum.elim w w') w'' ∈ M ∧ (N w ∧ N w') ∧
          (Sum.elim w (fun a => p (.inl a)) ∈ R ∧ Sum.elim w' (fun a => p (.inr a)) ∈ R) ∧
          ((N w'' ∧ γ = 1) ∨ (¬ N w'' ∧ γ = z))} := by
      ext p
      simp only [mem_ofPred_eq, hR, hM, eq_sumElim_iff, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨g, h, ⟨h1, h2⟩, h3⟩
        exact ⟨κ (n g), κ (n h), κ (n g * n h), ⟨_, _, ⟨rfl, rfl⟩, rfl⟩, ⟨hnN g, hnN h⟩,
          ⟨⟨n g, rfl, by rw [hn, h1]⟩, ⟨n h, rfl, by rw [hn, h2]⟩⟩,
          (key (n g) (n h)).1 (by rw [hn, hn, h3])⟩
      · rintro ⟨w, w', w'', ⟨x, y, ⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, ⟨⟨x', h6, h7⟩, ⟨y', h8, h9⟩⟩, h10⟩
        obtain rfl := hq.injective_source (h1.symm.trans h6)
        obtain rfl := hq.injective_source (h2.symm.trans h8)
        obtain rfl : w = κ x := h1
        obtain rfl : w' = κ y := h2
        obtain rfl : w'' = κ (x * y) := h3
        exact ⟨q x, q y, ⟨h7, h9⟩, by rw [hn' x h4, hn' y h5]; exact (key x y).2 h10⟩
    refine isDefinableSetOver_iff_definable.1 ?_
    refine (congrArg (L.IsDefinableSetOver (∅ : Set F)) h).mpr ?_
    unfold IsDefinableSetOver
    simp only [mem_ofPred_eq, N]
    fun_prop (disch := assumption)

/-- **Definable extensions.** Let `F` be a formally real field such that for every `a ∈ F` one of
the elements `a` and `-a` is a square, and let `q : K → G` be a definable double cover. Suppose that
`q` lifts to an extension of `G` by a finite group, and that the values of the lift commute with the
elements of the kernel. Then this extension is equivalent to one that is definable without
parameters. -/
theorem hasDefinableModel [Finite β] [Finite α] [Finite Γ] [IsSemireal F] [CharZero F]
    (hF : ∀ a : F, IsSquare a ∨ IsSquare (-a)) (hq : IsDefinableDoubleCover L q ε κ ι) {ℓ : K →* E}
    (hℓ : S.rightHom.comp ℓ = q) (hℓΓ : ∀ (x : K) (γ : Γ), Commute (ℓ x) (S.inl γ)) :
    HasDefinableModel L (∅ : Set F) S ι :=
  (hq.hasDefinableCocycle hF hℓ hℓΓ).hasDefinableModel hq.injective_target
    (isDefinableSetOver_iff_definable.1 hq.isDefinableSetOver_range)
    (isDefinableSetOver_iff_definable.1 hq.isDefinableSetOver_mul) (exists_injective_definable Γ)

end IsDefinableDoubleCover

end P0109
