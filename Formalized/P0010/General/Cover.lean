module

public import Formalized.P0010.General.MaxBox
import Formalized.Common.EncardUnion
import Formalized.Common.OMinimalChoice
import Formalized.P0109.General.OMinimal.Dimension

/-!
# The strongly minimal structure is covered by powers of an interval

Let `U` be an o-minimal expansion of a dense linear order without endpoints, and let `M` be a
strongly minimal structure that is a reduct of a structure interpreted in `U`. Suppose that there is
a definable family of plane curves in `M` such that there is a curve through almost any two points.
Let `J` be a definable subset of `U` such that an interval in `J` has an injective definable map to
`M`. We show that `M` is the union of the images of finitely many definable maps from a power of `J`
to `M` (`P0010.MaxBox.exists_cover`).

Let `f` be a map with finite fibres from a box in `J ^ r` to `M`, where `r` is maximal. For almost
every `v` in `M` there is an element `u` in the image of `f` such that through `P = (u, v)` and
almost any other point there is a curve. By `MaxBox.exists_box_curves` there are a pair `z` of
points of the box and a curve `C_t` through `P` and `pt z` such that `C_t` contains infinitely many
points `pt z'`. We choose `z'` such that only finitely many curves contain `pt z` and `pt z'`. Then
`C_t` is one of these curves, and `v` is one of finitely many elements `v'` such that `(u, v')` lies
on one of them. So `v` belongs to a finite set that is definable over `u`, `z` and `z'`. The
elements of such a set are the values of finitely many definable functions of the parameters
(`P0010.exists_enumeration`).

This is Step 2 in the proof of Proposition A.1 in the paper, which follows an idea of B. Castle and
A. Hasson, *Strongly minimal relics of T-convex fields*, Model Theory 5 (2026), Section 3.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language P0109.General

universe u v u' v' w w'

namespace P0010

section Enumeration

variable {L : Language.{u, v}} {U : Type w} [LinearOrder U] [L.IsOrdered] [L.Structure U]
  [L.OrderedStructure U] [L.IsOMinimal U] {X : Type w} [PlotSpace L U X] [IsSort L U X]
  {Y : Type w'} [PlotSpace L U Y] [IsSort L U Y] [Nonempty Y]

/-- In a definable family of sets with at most `K` elements, the elements of the sets are the values
of `K` definable functions of the parameter. -/
theorem exists_enumeration : ∀ (K : ℕ) {E : X → Set Y}, L.DefinableOver (univ : Set U) E →
    (∀ x, (E x).encard ≤ K) → ∃ c : Fin K → X → Y,
      (∀ k, L.DefinableOver (univ : Set U) (c k)) ∧ ∀ x, ∀ y ∈ E x, ∃ k, c k x = y := by
  classical
  intro K
  induction K with
  | zero =>
    intro E _ h
    refine ⟨Fin.elim0, fun k => k.elim0, fun x y hy => ?_⟩
    have h₁ : E x = ∅ := by simpa using h x
    simp [h₁] at hy
  | succ K ih =>
    intro E hE h
    obtain ⟨y₀⟩ := ‹Nonempty Y›
    have hE' : L.DefinableOver (univ : Set U) fun p : X × Y => p.2 ∈ E p.1 := .set_iff.1 hE
    -- choose an element of `E x`, if there is one
    obtain ⟨s, hs, hsE, -⟩ := DefinableOver.exists_choice_of_finite (L := L) (M := U)
      (E := fun x => {y | y ∈ E x ∨ ((∀ y', y' ∉ E x) ∧ y = y₀)})
      (.ofPred (.or hE' (.and (.forall_sort (P := fun (p : X × Y) y' => y' ∉ E p.1)
        (.not (hE'.comp (.prodMk (.comp .fst .fst) .snd)))) (.eq_sort .snd (.const_sort y₀)))))
      (fun x => ((finite_of_encard_le_coe (h x)).union (finite_singleton y₀)).subset fun y hy =>
        hy.imp (fun h => h) fun h => h.2) fun x => by
          by_cases hx : ∃ y, y ∈ E x
          · exact hx.imp fun y hy => .inl hy
          · exact ⟨y₀, .inr ⟨not_exists.1 hx, rfl⟩⟩
    obtain ⟨c, hc, hcE⟩ := ih (E := fun x => {y | y ∈ E x ∧ y ≠ s x})
      (.ofPred (.and hE' (.not (.eq_sort .snd (hs.comp .fst))))) fun x => by
        by_cases hx : ∃ y, y ∈ E x
        · have h₁ : s x ∈ E x := (hsE x).resolve_right fun h => by
            obtain ⟨y, hy⟩ := hx
            exact h.1 y hy
          have h₂ := encard_sdiff_singleton_add_one h₁
          have h₃ : {y | y ∈ E x ∧ y ≠ s x} = E x \ {s x} := rfl
          rw [h₃]
          have h₄ := h x
          rw [← h₂] at h₄
          push_cast at h₄
          exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h₄
        · rw [show {y | y ∈ E x ∧ y ≠ s x} = ∅ from
            eq_empty_of_forall_notMem fun y hy => hx ⟨y, hy.1⟩, encard_empty]
          exact bot_le
    refine ⟨Fin.cons s c, Fin.cases hs hc, fun x y hy => ?_⟩
    by_cases h₁ : y = s x
    · exact ⟨0, h₁.symm⟩
    · obtain ⟨k, hk⟩ := hcE x y ⟨hy, h₁⟩
      exact ⟨k.succ, hk⟩

end Enumeration

namespace MaxBox

variable {L : Language.{u, v}} {U : Type w} [LinearOrder U] [DenselyOrdered U] [NoMinOrder U]
  [NoMaxOrder U] [Nonempty U] [L.IsOrdered] [L.Structure U] [L.OrderedStructure U] [L.IsOMinimal U]
  {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M] [PlotSpace L U M] [IsSort L U M]
  {J : Set U} (S : MaxBox L M J) {T : P0021.PlaneFamily L' M}

/-- The finite set of all `v` such that `(f u, v)` lies on a curve that contains `pt z` and `pt z'`,
if there are at most `N` such curves. Here `u` is a point of the box, and `z` and `z'` are pairs of
points of the box. -/
def near (T : P0021.PlaneFamily L' M)
    (e : (Fin S.r → U) × (Fin (S.r + S.r) → U) × (Fin (S.r + S.r) → U)) : Set M :=
  {v | (T.through (S.pt e.2.1) (S.pt e.2.2)).encard ≤ T.N ∧
    ∃ s ∈ T.through (S.pt e.2.1) (S.pt e.2.2), ((S.f e.1, v), s) ∈ T.I}

theorem definable_near (hT : L.IsDefinableSetOver (univ : Set U) T.I) :
    L.DefinableOver (univ : Set U) (S.near T) := by
  have h₁ : L.DefinableOver (univ : Set U)
      fun p : ((Fin S.r → U) × (Fin (S.r + S.r) → U) × (Fin (S.r + S.r) → U)) × (M × M) =>
        p.2 ∈ T.through (S.pt p.1.2.1) (S.pt p.1.2.2) :=
    .and (DefinableOver.comp hT (.prodMk (S.definable_pt.comp (.comp .fst (.comp .snd .fst))) .snd))
      (DefinableOver.comp hT (.prodMk (S.definable_pt.comp (.comp .snd (.comp .snd .fst))) .snd))
  exact .ofPred (.and (.encard_le (.set_iff.2 (h₁.comp (.prodMk (.comp .fst .fst) .snd))))
    (.exists_sort (.and (h₁.comp (.prodMk (.comp .fst .fst) .snd)) (DefinableOver.comp hT
      (.prodMk (.prodMk (S.definable.comp (.comp .fst (.comp .fst .fst))) (.comp .snd .fst))
        .snd)))))

omit [DenselyOrdered U] [NoMinOrder U] [NoMaxOrder U] [Nonempty U] [L.IsOrdered] [L.OrderedStructure
  U] [L.IsOMinimal U] [L.IsSort U M] in
theorem encard_near_le (e) : (S.near T e).encard ≤ (T.N * T.N : ℕ) := by
  by_cases h : (T.through (S.pt e.2.1) (S.pt e.2.2)).encard ≤ T.N
  · have h₁ : S.near T e ⊆ ⋃ s ∈ T.through (S.pt e.2.1) (S.pt e.2.2),
        {v | ((S.f e.1, v), s) ∈ T.I} := by
      rintro v ⟨-, s, hs, hv⟩
      exact mem_biUnion hs hv
    refine (encard_le_encard h₁).trans ?_
    rw [Nat.cast_mul]
    exact (encard_biUnion_le_mul h fun s _ => T.encard_y_le (S.f e.1) s)
  · rw [show S.near T e = ∅ from eq_empty_of_forall_notMem fun v hv => h hv.1, encard_empty]
    exact bot_le

/-- Almost every element of `M` belongs to one of the finite sets `near e`. -/
theorem exists_mem_near (hT : L.IsDefinableSetOver (univ : Set U) T.I) {v : M}
    (hv : ¬ Set.Infinite
      {u | {x | {y | ∀ t, ¬ (((u, v), t) ∈ T.I ∧ ((x, y), t) ∈ T.I)}.Infinite}.Infinite}) :
    ∃ p ∈ box S.a S.b, ∃ z ∈ box S.a₂ S.b₂, ∃ z' ∈ box S.a₂ S.b₂, v ∈ S.near T (p, z, z') := by
  obtain ⟨_, ⟨p, hp, rfl⟩, hp'⟩ :=
    ((S.infinite_image_f (.refl S.lt)).sdiff (not_infinite.1 hv)).nonempty
  obtain ⟨c, d, hcd, h⟩ := S.exists_box_curves hT (not_infinite.1 hp') (.refl S.lt₂)
  obtain ⟨z, hz⟩ := nonempty_box hcd.lt
  obtain ⟨⟨⟨t, ht⟩, -⟩, h₁⟩ := h z hz
  -- a second point on the curve such that only finitely many curves contain both points
  obtain ⟨_, ⟨z', hz', rfl⟩, h₂⟩ := ((S.infinite_image_pt (A := S.E T t) (fun _ h => h.1)
    (h₁ t ht)).sdiff
    (finite_of_encard_le_coe (T.encard_points_le (S.pt z)))).nonempty
  exact ⟨p, hp, z, hcd.subset hz, z', hz'.1, not_not.1 h₂, t, ⟨ht.2, hz'.2⟩, ht.1⟩

include S in
/-- **The structure `M` is covered by powers of `J`.** There are finitely many definable maps from a
power of `U` to `M` such that every element of `M` is the image of a tuple of elements of `J`. -/
theorem exists_cover (hT : L.IsDefinableSetOver (univ : Set U) T.I) :
    ∃ (K m : ℕ) (c : Fin K → (Fin m → U) → M), (∀ k, L.DefinableOver (univ : Set U) (c k)) ∧
      ∀ v, ∃ k x, (∀ i, x i ∈ J) ∧ c k x = v := by
  obtain ⟨p₀, hp₀⟩ := nonempty_box S.lt
  have _ : Nonempty M := ⟨S.f p₀⟩
  obtain ⟨c, hc, hcE⟩ := exists_enumeration (L := L) (U := U) _ (S.definable_near hT)
    S.encard_near_le
  -- the finitely many elements that do not belong to one of these sets
  obtain ⟨K₀, g, -, hg⟩ := T.generic.fin_param
  let split : (Fin (S.r + ((S.r + S.r) + (S.r + S.r))) → U) →
      (Fin S.r → U) × (Fin (S.r + S.r) → U) × (Fin (S.r + S.r) → U) :=
    fun x => ((halves x).1, halves (halves x).2)
  have hsplit : L.DefinableOver (univ : Set U) split :=
    .prodMk (.comp .fst definableOver_halves)
      (definableOver_halves.comp (.comp .snd definableOver_halves))
  refine ⟨T.N * T.N + K₀, S.r + ((S.r + S.r) + (S.r + S.r)),
    Fin.addCases (fun k x => c k (split x)) fun k _ => g k, fun k => ?_, fun v => ?_⟩
  · induction k using Fin.addCases with
    | left k => simpa using (hc k).comp hsplit
    | right k => simpa using (.const_sort (g k) : L.DefinableOver (univ : Set U)
        fun _ : Fin (S.r + ((S.r + S.r) + (S.r + S.r))) → U => g k)
  · have hJ : ∀ p ∈ box S.a S.b, ∀ z ∈ box S.a₂ S.b₂, ∀ z' ∈ box S.a₂ S.b₂,
        ∀ i, Fin.append p (Fin.append z z') i ∈ J := by
      intro p hp z hz z' hz' i
      induction i using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        exact S.subset i (hp i)
      | right i =>
        rw [Fin.append_right]
        induction i using Fin.addCases with
        | left i =>
          rw [Fin.append_left]
          exact S.subset₂ i (hz i)
        | right i =>
          rw [Fin.append_right]
          exact S.subset₂ i (hz' i)
    by_cases hv : Set.Infinite
        {u | {x | {y | ∀ t, ¬ (((u, v), t) ∈ T.I ∧ ((x, y), t) ∈ T.I)}.Infinite}.Infinite}
    · obtain ⟨z₀, hz₀⟩ := nonempty_box S.lt₂
      obtain ⟨k, hk⟩ : v ∈ range g := by
        rw [hg]
        exact hv
      exact ⟨Fin.natAdd _ k, Fin.append p₀ (Fin.append z₀ z₀), hJ _ hp₀ _ hz₀ _ hz₀, by simpa⟩
    · obtain ⟨p, hp, z, hz, z', hz', h⟩ := S.exists_mem_near hT hv
      obtain ⟨k, hk⟩ := hcE _ v h
      refine ⟨Fin.castAdd _ k, Fin.append p (Fin.append z z'), hJ _ hp _ hz _ hz', ?_⟩
      have h₁ : split (Fin.append p (Fin.append z z')) = (p, z, z') := by
        simp only [split, halves_append]
      simpa [h₁] using hk

end MaxBox

end P0010
