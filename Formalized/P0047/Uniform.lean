module

public import Formalized.Common.DefinableGroupFamily
public import Formalized.Common.Forking
public import Mathlib.GroupTheory.Index
import Formalized.P0047.Words

/-!
# P0047: the uniform form of the chain condition

Let `Γ` be a group, let `Hᵢ`, for `i ∈ I`, be subgroups of `Γ`, and let `n` be a number. We call an
index `i` *large* if the intersection of all `Hₗ` has infinite index, or index at least `n`, in the
intersection of all `Hₗ` with `l ≠ i`.

* `P0047.exists_forall_encard_lt`: let `T` be an NTP₂ theory. If the subgroups `Hᵢ` are uniformly
  definable in a model of `T`, then there are fewer than `n` large indices, for some number `n` that
  depends only on `T` and on the defining formulas.

## The proof

Let the index `i` be large. If we multiply an element `g` of the group from the right by an element
`b` that belongs to all `Hₗ` with `l ≠ i`, then the left cosets `g Hₗ` with `l ≠ i` do not change.
On the other hand, if fewer than `n` left cosets of `Hᵢ` are given, then we can choose `b` such that
`g b` does not lie in any of them (`P0047.IsLarge.exists_mul_forall_notMem`). So we can construct a
sequence `g₀, g₁, …` step by step, and for finitely many large indices `i` we can decide,
independently of each other, at which steps the left coset of `Hᵢ` changes. No old coset comes back
(`P0047.exists_seq_forall_mem_and_notMem`).

Let `E(x, x'; y, z)` be the formula which says that `x` and `x'` lie in the same left coset of the
subgroup that is defined by `φ(·; y)`, where `z` stands for the parameters of the group
(`P0047.cosetFormula`). By `P0047.exists_forall_exists_isConvexWord_not_reads` there is a number `N`
such that on no sequence of length `N` all convex words are read. We put `n = 2 ^ N`. Suppose that
there are at least `n` large indices. Then we can choose different large indices `i(R)` for all sets
`R` of places in a sequence of length `N`, and we can construct the sequence in such a way that the
left coset of `H_{i(R)}` changes exactly at the places in `R`. Now take any convex word of length
`N`, and let `R` be the set of all places, except the first one, at which a new letter begins. Then
the parameters of `H_{i(R)}` read this word on the sequence. This is a contradiction.
-/

@[expose] public section

universe u v w w' w''

open FirstOrder FirstOrder.Language Set

namespace P0047

variable {L : Language.{u, v}} {T : L.Theory}

/-! ### Sequences of elements with prescribed changes of the left cosets -/

section Group

variable {Γ : Type*} [Group Γ]

/-- If the index of `K ∩ K'` in `K'` is infinite or at least `n`, then `K'` contains `n` elements
that belong to different left cosets of `K`. -/
theorem exists_forall_inv_mul_notMem {K K' : Subgroup Γ} {n : ℕ}
    (h : K.relIndex K' = 0 ∨ n ≤ K.relIndex K') :
    ∃ b : Fin n → Γ, (∀ j, b j ∈ K') ∧ ∀ j j', j ≠ j' → (b j)⁻¹ * b j' ∉ K := by
  obtain ⟨e⟩ : Nonempty (Fin n ↪ K' ⧸ K.subgroupOf K') := by
    rcases finite_or_infinite (K' ⧸ K.subgroupOf K') with hfin | hinf
    · have := Fintype.ofFinite (K' ⧸ K.subgroupOf K')
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact h.resolve_left Subgroup.index_ne_zero_of_finite
    · exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding _)⟩
  refine ⟨fun j => (e j).out, fun j => (e j).out.2, fun j j' hj hK => hj (e.injective ?_)⟩
  rw [← (e j).out_eq', ← (e j').out_eq']
  exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 hK)

variable {I : Type*} {H : I → Subgroup Γ} {n : ℕ}

/-- The index `i` is **large** for the family `H` and the number `n` if the intersection of all
`H l` has infinite index, or index at least `n`, in the intersection of all `H l` with `l ≠ i`. -/
def IsLarge (H : I → Subgroup Γ) (n : ℕ) (i : I) : Prop :=
  (⨅ l, H l).relIndex (⨅ l ≠ i, H l) = 0 ∨ n ≤ (⨅ l, H l).relIndex (⨅ l ≠ i, H l)

/-- Let the index `i` be large, and let `A` be a set of fewer than `n` elements of the group. Then
every element `g` can be multiplied from the right by an element `b` that belongs to all `H l` with
`l ≠ i`, such that the left coset of `H i` that contains `g * b` does not contain any element
of `A`. -/
theorem IsLarge.exists_mul_forall_notMem {i : I} (hi : IsLarge H n i) {A : Finset Γ}
    (hA : A.card < n) (g : Γ) :
    ∃ b : Γ, (∀ l ≠ i, b ∈ H l) ∧ ∀ f ∈ A, f⁻¹ * (g * b) ∉ H i := by
  obtain ⟨b, hb, hb'⟩ := exists_forall_inv_mul_notMem hi
  have hb (j : Fin n) (l : I) (hl : l ≠ i) : b j ∈ H l := by
    have := hb j
    simp only [Subgroup.mem_iInf] at this
    exact this l hl
  by_contra! hc
  choose f hf hf' using fun j => hc (b j) (hb j)
  -- two of the elements `g * b j` lie in the left coset of the same element of `A`
  obtain ⟨j, -, j', -, hj, hjj'⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.univ) (t := A) (by simpa using hA) (f := f) fun j _ => hf j
  refine hb' j j' hj (Subgroup.mem_iInf.2 fun l => ?_)
  rcases eq_or_ne l i with rfl | hl
  · have := mul_mem (inv_mem (hf' j)) (hjj' ▸ hf' j')
    simpa [mul_assoc] using this
  · exact mul_mem (inv_mem (hb j l hl)) (hb j' l hl)

/-- **One step.** Let `S` be a finite set of large indices, let `A` be a set of fewer than `n`
elements of the group, and let `g` be an element. Then there is an element `g'` such that
* `g'` lies in the same left coset of `H i` as `g`, for all `i ∉ S`, and
* the left coset of `H i` that contains `g'` does not contain any element of `A`, for all `i ∈ S`.
-/
theorem exists_forall_mem_and_notMem (S : Finset I) (hS : ∀ i ∈ S, IsLarge H n i) {A : Finset Γ}
    (hA : A.card < n) (g : Γ) :
    ∃ g' : Γ, (∀ i ∉ S, g⁻¹ * g' ∈ H i) ∧ ∀ i ∈ S, ∀ f ∈ A, f⁻¹ * g' ∉ H i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨g, by simp, by simp⟩
  | insert i S hi ih =>
    obtain ⟨g₁, h₁, h₂⟩ := ih fun l hl => hS l (Finset.mem_insert_of_mem hl)
    obtain ⟨b, hb, hb'⟩ := (hS i (Finset.mem_insert_self _ _)).exists_mul_forall_notMem hA g₁
    refine ⟨g₁ * b, fun l hl => ?_, fun l hl f hf => ?_⟩
    · rw [Finset.mem_insert, not_or] at hl
      rw [← mul_assoc]
      exact mul_mem (h₁ l hl.2) (hb l hl.1)
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · exact hb' f hf
      · rw [← mul_assoc, (H l).mul_mem_cancel_right (hb l (ne_of_mem_of_not_mem hl hi))]
        exact h₂ l hl f hf

/-- **The sequence.** Let `N < n`, and let `S 0, S 1, …` be finite sets of large indices. Then there
are elements `g 0, …, g N` of the group with the following property, for all `t < N`. The step from
`g t` to `g (t + 1)` does not change the left coset of `H i` if `i ∉ S t`. If `i ∈ S t`, then it
leads to a left coset of `H i` that does not contain any of the elements `g 0, …, g t`. -/
theorem exists_seq_forall_mem_and_notMem (S : ℕ → Finset I) (hS : ∀ t, ∀ i ∈ S t, IsLarge H n i)
    {N : ℕ} (hN : N < n) : ∃ g : ℕ → Γ, ∀ t < N, (∀ i ∉ S t, (g t)⁻¹ * g (t + 1) ∈ H i) ∧
      ∀ i ∈ S t, ∀ s ≤ t, (g s)⁻¹ * g (t + 1) ∉ H i := by
  classical
  induction N with
  | zero => exact ⟨1, by simp⟩
  | succ N ih =>
    obtain ⟨g, hg⟩ := ih (by omega)
    obtain ⟨g', h₁, h₂⟩ := exists_forall_mem_and_notMem (S N) (hS N)
      (A := (Finset.range (N + 1)).image g)
      (Finset.card_image_le.trans_lt (by rwa [Finset.card_range])) (g N)
    refine ⟨fun t => if t ≤ N then g t else g', fun t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
    · refine ⟨fun i hi => ?_, fun i hi s hs => ?_⟩
      · simpa [ht.le, Nat.succ_le_of_lt ht] using (hg t ht).1 i hi
      · simpa [hs.trans ht.le, Nat.succ_le_of_lt ht] using (hg t ht).2 i hi s hs
    · refine ⟨fun i hi => ?_, fun i hi s hs => ?_⟩
      · simpa using h₁ i hi
      · simpa [hs] using h₂ i hi (g s)
          (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))

end Group

/-! ### The formula for left cosets -/

section Formula

variable {κ π β : Type*} [Finite κ] (F : L.GroupFormulas κ π) (φ : L.Formula (κ ⊕ β))

/-- The formula `θ(x, x'; y, z)` which says that the element represented by `x'` is a product `g k`,
where `g` is represented by `x` and `k` belongs to the set that is defined by `φ(·; y)`. The
variables `z` stand for the parameters of the group. -/
noncomputable def memCosetFormula : L.Formula ((κ ⊕ κ) ⊕ (β ⊕ π)) :=
  F.carrier.relabel (Sum.elim (fun i => .inl (.inr i)) fun i => .inr (.inr i)) ⊓ Formula.iExs κ
    (F.carrier.relabel (Sum.elim Sum.inr fun i => .inl (.inr (.inr i))) ⊓
      (φ.relabel (Sum.elim Sum.inr fun i => .inl (.inr (.inl i))) ⊓
        F.mul.relabel (Sum.elim (Sum.elim (Sum.elim (fun i => .inl (.inl (.inl i))) Sum.inr)
          fun i => .inl (.inl (.inr i))) fun i => .inl (.inr (.inr i)))))

/-- The formula `E(x, x'; y, z)` which says that `θ(x, w; y, z)` and `θ(x', w; y, z)` are equivalent
for all `w`. If `z` stands for the parameters of a group and `φ(·; y)` defines a subgroup, then this
means that `x` and `x'` represent elements of the same left coset
(`P0047.realize_cosetFormula_iff`). But the formula defines an equivalence relation for all values
of `y` and `z` (`P0047.equivalence_cosetFormula`). -/
noncomputable def cosetFormula : L.Formula ((κ ⊕ κ) ⊕ (β ⊕ π)) :=
  Formula.iAlls κ (((memCosetFormula F φ).relabel
      (Sum.elim (Sum.elim (fun i => .inl (.inl (.inl i))) Sum.inr) fun i => .inl (.inr i))).iff
    ((memCosetFormula F φ).relabel
      (Sum.elim (Sum.elim (fun i => .inl (.inl (.inr i))) Sum.inr) fun i => .inl (.inr i))))

variable {F φ} {M : Type w} [L.Structure M]

theorem realize_memCosetFormula {x x' : κ → M} {a : β → M} {c : π → M} :
    (memCosetFormula F φ).Realize (Sum.elim (Sum.elim x x') (Sum.elim a c)) ↔
      F.carrier.Realize (Sum.elim x' c) ∧ ∃ k, F.carrier.Realize (Sum.elim k c) ∧
        φ.Realize (Sum.elim k a) ∧ F.mul.Realize (Sum.elim (Sum.elim (Sum.elim x k) x') c) := by
  simp only [memCosetFormula, Formula.realize_inf, Formula.realize_iExs, Formula.realize_relabel,
    Sum.comp_elim]
  exact Iff.rfl

theorem realize_cosetFormula {x x' : κ → M} {v : β ⊕ π → M} :
    (cosetFormula F φ).Realize (Sum.elim (Sum.elim x x') v) ↔ ∀ z,
      (memCosetFormula F φ).Realize (Sum.elim (Sum.elim x z) v) ↔
        (memCosetFormula F φ).Realize (Sum.elim (Sum.elim x' z) v) := by
  simp only [cosetFormula, Formula.realize_iff, Formula.realize_iAlls, Formula.realize_relabel,
    Sum.comp_elim]
  exact Iff.rfl

theorem equivalence_cosetFormula (v : β ⊕ π → M) :
    Equivalence fun x x' => (cosetFormula F φ).Realize (Sum.elim (Sum.elim x x') v) := by
  simp only [realize_cosetFormula]
  exact ⟨fun _ _ => Iff.rfl, fun h z => (h z).symm, fun h h' z => (h z).trans (h' z)⟩

/-- Let the formulas `F` with the parameters `c` define a group, and let the formula `φ(·; a)`
define the subgroup `H` of this group. Then `E(x, x'; a, c)` says that the elements that are
represented by `x` and `x'` lie in the same left coset of `H`. -/
theorem realize_cosetFormula_iff {Γ : Type w'} [Group Γ] {c : π → M} {proj : (κ → M) → Γ}
    (hF : F.Defines c proj) {a : β → M} {H : Subgroup Γ}
    (hH : ∀ x, F.carrier.Realize (Sum.elim x c) → (proj x ∈ H ↔ φ.Realize (Sum.elim x a)))
    {x x' : κ → M} (hx : F.carrier.Realize (Sum.elim x c))
    (hx' : F.carrier.Realize (Sum.elim x' c)) :
    (cosetFormula F φ).Realize (Sum.elim (Sum.elim x x') (Sum.elim a c)) ↔
      (proj x)⁻¹ * proj x' ∈ H := by
  have key {x z : κ → M} (hx : F.carrier.Realize (Sum.elim x c)) :
      (memCosetFormula F φ).Realize (Sum.elim (Sum.elim x z) (Sum.elim a c)) ↔
        F.carrier.Realize (Sum.elim z c) ∧ (proj x)⁻¹ * proj z ∈ H := by
    refine realize_memCosetFormula.trans (and_congr_right fun hz => ⟨?_, fun h => ?_⟩)
    · rintro ⟨k, hk, hkφ, hmul⟩
      rw [← (hF.realize_mul_iff x k z hx hk hz).1 hmul, inv_mul_cancel_left]
      exact (hH k hk).2 hkφ
    · obtain ⟨k, hk, hk'⟩ := hF.exists_proj_eq ((proj x)⁻¹ * proj z)
      exact ⟨k, hk, (hH k hk).1 (hk' ▸ h),
        (hF.realize_mul_iff x k z hx hk hz).2 (by rw [hk', mul_inv_cancel_left])⟩
  rw [realize_cosetFormula]
  refine ⟨fun h => ((key hx).1 ((h x').2 ((key hx').2 ⟨hx', by simp⟩))).2, fun h z => ?_⟩
  rw [key hx, key hx', ← H.mul_mem_cancel_left h (y := (proj x')⁻¹ * proj z), mul_assoc,
    mul_inv_cancel_left]

end Formula

/-! ### The uniform form -/

/-- **The uniform form of the answer.** Let `T` be an NTP₂ theory, let `F` be formulas for a group,
and let `φ(x; y)` be a formula, all in finitely many variables. Then there is a number `n ≥ 2` with
the following property. Let `Γ` be a group that is defined by the formulas `F` with some parameters
`c` in a model `M` of `T`, and let `H i`, for `i ∈ I`, be subgroups of `Γ` that are defined by the
formulas `φ(x; a i)` with tuples `a i` in `M`. Then there are fewer than `n` indices `i` such that
the index of the intersection of all `H l` in the intersection of all `H l` with `l ≠ i` is infinite
or at least `n`. -/
theorem exists_forall_encard_lt (hT : T.IsNTP2) {κ π β : Type*} [Finite κ] [Finite π] [Finite β]
    (F : L.GroupFormulas κ π) (φ : L.Formula (κ ⊕ β)) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (c : π → M)
      (Γ : Type w') [Group Γ] (proj : (κ → M) → Γ), F.Defines c proj →
      ∀ (I : Type w'') (a : I → β → M) (H : I → Subgroup Γ),
        (∀ i x, F.carrier.Realize (Sum.elim x c) →
          (proj x ∈ H i ↔ φ.Realize (Sum.elim x (a i)))) →
        {i | (⨅ l, H l).relIndex (⨅ l ≠ i, H l) = 0 ∨
          n ≤ (⨅ l, H l).relIndex (⨅ l ≠ i, H l)}.encard < n := by
  classical
  obtain ⟨N, hN, h⟩ := exists_forall_exists_isConvexWord_not_reads hT (cosetFormula F φ)
    fun M _ _ _ => equivalence_cosetFormula
  refine ⟨2 ^ N, Nat.le_self_pow (by omega) 2, fun M _ _ _ c Γ _ proj hF I a H hH => ?_⟩
  by_contra! hn
  -- We choose different large indices `e R` for all sets `R` of places in a word of length `N`.
  obtain ⟨s, hs, hsn⟩ := Set.exists_subset_encard_eq hn
  have hfin : s.Finite := Set.finite_of_encard_eq_coe hsn
  have := hfin.to_subtype
  obtain ⟨e⟩ : Nonempty (Set (Fin N) ≃ s) := Finite.card_eq.1 (by
    rw [Nat.card_coe_set_eq, Set.ncard, hsn, ENat.toNat_natCast, Nat.card_eq_fintype_card,
      Fintype.card_set, Fintype.card_fin])
  -- The left coset of the subgroup number `e R` changes in the step from `t` to `t + 1` if and only
  -- if the place `t + 1` belongs to `R`.
  let S (t : ℕ) : Finset I :=
    {R : Set (Fin N) | ∃ ht : t + 1 < N, ⟨t + 1, ht⟩ ∈ R}.toFinset.image fun R => (e R : I)
  have hS (t : ℕ) (R : Set (Fin N)) : (e R : I) ∈ S t ↔ ∃ ht : t + 1 < N, ⟨t + 1, ht⟩ ∈ R := by
    simp [S, Subtype.val_inj]
  obtain ⟨g, hg⟩ := exists_seq_forall_mem_and_notMem S (fun t i hi => by
    obtain ⟨R, -, rfl⟩ := Finset.mem_image.1 hi
    exact hs (e R).2) N.lt_two_pow_self
  choose x hx hxg using fun t => hF.exists_proj_eq (g t)
  -- Let `w` be a convex word that is not read on `x`, and let `R` be the set of all places, except
  -- the first one, at which a new letter begins.
  obtain ⟨w, hw, hw'⟩ := h M fun t : Fin N => x t
  let R : Set (Fin N) := {t | ∃ s : Fin N, (s : ℕ) + 1 = t ∧ w s ≠ w t}
  have key (s : Fin N) : ∀ t, (s : ℕ) ≤ t → ∀ ht : t < N,
      ((g s)⁻¹ * g t ∈ H (e R) ↔ w s = w ⟨t, ht⟩) := by
    refine Nat.le_induction (by simp) fun t hst ih ht => ?_
    have ht' : t < N := t.lt_succ_self.trans ht
    by_cases hwt : w ⟨t, ht'⟩ = w ⟨t + 1, ht⟩
    · have := (hg t ht').1 (e R) (by
        rw [hS]
        rintro ⟨_, s', hs', hne⟩
        exact hne ((congrArg w (Fin.ext (Nat.succ_injective hs'))).trans hwt))
      rw [← hwt, ← ih ht', ← (H (e R)).mul_mem_cancel_right this (y := (g s)⁻¹ * g t), mul_assoc,
        mul_inv_cancel_left]
    · exact iff_of_false ((hg t ht').2 (e R) ((hS t R).2 ⟨ht, ⟨t, ht'⟩, rfl, hwt⟩) s hst)
        fun h => hwt (hw (Fin.le_def.2 hst) (Fin.le_def.2 t.le_succ) h)
  -- So the parameters of `H (e R)` read `w`.
  refine hw' (Sum.elim (a (e R)) c) fun s t => ?_
  rw [realize_cosetFormula_iff hF (hH (e R)) (hx s) (hx t), hxg, hxg]
  rcases le_total s t with hst | hst
  · exact key s t hst t.2
  · rw [← (H (e R)).inv_mem_iff, mul_inv_rev, inv_inv]
    exact (key t s hst s.2).trans eq_comm

end P0047
