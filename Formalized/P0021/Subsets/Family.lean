module

public import Formalized.P0021.Subsets.Commuting
public import Formalized.P0021.Subsets.Stabilizers
import Formalized.Common.SortOverMap

/-!
# A definable family of correspondences that represent infinitely many scalars

Let `V` be the strongly minimal group that is interpretable in `M` and contains the open unit ball
of `K` by the homomorphism `γ` (`P0021.ScalarGroup`). In this file we construct a family of
subgroups `H i` of `V × V`, indexed by the elements `i` of a sort of `M`, that is definable in `M`,
together with a definable set `T` of indices, such that `H i` is a finite correspondence that
represents a scalar for every `i` in `T`, and such that infinitely many scalars of `K` are
represented in this way (`P0021.ScalarGroup.Family`, `P0021.ScalarGroup.exists_family`).

## The proof

By assumption there is a definable family of relations `E c` on `V` with finite fibres such that for
infinitely many scalars `l` some `E c` contains the pairs `(γ t, γ (l * t))` for all `t` near `0`.
These pairs form a subgroup `Q` of `V × V`. There is an intersection of `E c` with a bounded number
of translates of `E c` by elements of `Q` whose almost stabilizer contains `Q`
(`P0021.Correspondence.exists_le_stab`). So the almost stabilizers of the intersections of `E c`
with a bounded number of translates form a definable family, in which infinitely many scalars are
represented by finite correspondences.

A correspondence of this family that is finite does not have to represent a scalar. But we can
choose two of them that represent scalars `l₁` and `l₂` with `0 < v (l₁ - l₂) < 1`, and we let `T`
be the set of the indices of the finite correspondences that commute with these two. Then all of
them represent scalars (`P0021.ScalarGroup.exists_rep_of_same`), and no scalar is lost.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language TauCeti P0021.Correspondence

universe u u' v' w'

namespace P0021

namespace ScalarGroup

variable {K : Type u} [Field K] [ValuedField K] {L' : Language.{u', v'}} {M : Type w'}
  [L'.Structure M] [PlotSpace valLang K M] {S : ScalarGroup K L' M}

/-! ### Definability of the operations for families of correspondences -/

section Definable

variable {X Y : Type*} [PlotSpace L' M X] [PlotSpace L' M Y] {H H' : X → Subgroup (S.V × S.V)}

/-- The product of two elements of `V × V` is definable. -/
theorem definable_mul_pair {f g : X → S.V × S.V} (hf : L'.DefinableOver (univ : Set M) f)
    (hg : L'.DefinableOver (univ : Set M) g) :
    L'.DefinableOver (univ : Set M) fun x => f x * g x :=
  .prodMk (definable_mul' (.comp .fst hf) (.comp .fst hg))
    (definable_mul' (.comp .snd hf) (.comp .snd hg))

/-- The inverse of an element of `V × V` is definable. -/
theorem definable_inv_pair {f : X → S.V × S.V} (hf : L'.DefinableOver (univ : Set M) f) :
    L'.DefinableOver (univ : Set M) fun x => (f x)⁻¹ :=
  .prodMk (definable_inv' (.comp .fst hf)) (definable_inv' (.comp .snd hf))

/-- For a definable family of correspondences, the condition `f y ∈ H (g y)` is definable. -/
theorem definable_mem (hH : L'.DefinableOver (univ : Set M) fun x => (H x : Set (S.V × S.V)))
    {g : Y → X} {f : Y → S.V × S.V} (hg : L'.DefinableOver (univ : Set M) g)
    (hf : L'.DefinableOver (univ : Set M) f) :
    L'.DefinableOver (univ : Set M) fun y => f y ∈ H (g y) :=
  .mem (hH.comp hg) hf

variable (hH : L'.DefinableOver (univ : Set M) fun x => (H x : Set (S.V × S.V)))
  (hH' : L'.DefinableOver (univ : Set M) fun x => (H' x : Set (S.V × S.V)))

include hH

/-- Every member of a definable family is definable. -/
theorem definable_at [IsSort L' M X] (x : X) :
    L'.IsDefinableSetOver (univ : Set M) (H x : Set (S.V × S.V)) :=
  definable_mem hH (.const_sort x) .id

include hH'

/-- The products of the members of two definable families form a definable family. -/
theorem definable_mul_family :
    L'.DefinableOver (univ : Set M) fun x => (mul (H x) (H' x) : Set (S.V × S.V)) := by
  refine .ofPred (P := fun x (p : S.V × S.V) => ∃ y y', (p.1, y) ∈ H x ∧ (p.1, y') ∈ H' x ∧
    p.2 = y * y') (.exists_sort (.exists_sort (.and ?_ (.and ?_ (.eq_sort ?_ ?_)))))
  · exact definable_mem hH (by fun_prop) (by fun_prop)
  · exact definable_mem hH' (by fun_prop) (by fun_prop)
  · fun_prop
  · fun_prop

/-- The quotients of the members of two definable families form a definable family. -/
theorem definable_div_family :
    L'.DefinableOver (univ : Set M) fun x => (div (H x) (H' x) : Set (S.V × S.V)) := by
  refine .ofPred (P := fun x (p : S.V × S.V) => ∃ y y', (p.1, y) ∈ H x ∧ (p.1, y') ∈ H' x ∧
    p.2 = y * y'⁻¹) (.exists_sort (.exists_sort (.and ?_ (.and ?_ (.eq_sort ?_ ?_)))))
  · exact definable_mem hH (by fun_prop) (by fun_prop)
  · exact definable_mem hH' (by fun_prop) (by fun_prop)
  · fun_prop
  · fun_prop

/-- The compositions of the members of two definable families form a definable family. -/
theorem definable_comp_family :
    L'.DefinableOver (univ : Set M) fun x => (comp (H x) (H' x) : Set (S.V × S.V)) := by
  refine .ofPred (P := fun x (p : S.V × S.V) => ∃ y, (p.1, y) ∈ H' x ∧ (y, p.2) ∈ H x)
    (.exists_sort (.and ?_ ?_))
  · exact definable_mem hH' (by fun_prop) (by fun_prop)
  · exact definable_mem hH (by fun_prop) (by fun_prop)

/-- The compositions of the members of a definable family with the inverses of the members of
another one form a definable family. -/
theorem definable_quot_family :
    L'.DefinableOver (univ : Set M) fun x =>
      (Correspondence.quot (H x) (H' x) : Set (S.V × S.V)) := by
  refine .ofPred (P := fun x (p : S.V × S.V) => ∃ y, (p.1, y) ∈ H x ∧ (p.2, y) ∈ H' x)
    (.exists_sort (.and ?_ ?_))
  · exact definable_mem hH (by fun_prop) (by fun_prop)
  · exact definable_mem hH' (by fun_prop) (by fun_prop)

/-- For two definable families it is a definable condition that the members have a common value at
every element. -/
theorem definable_same_family :
    L'.DefinableOver (univ : Set M) fun x => Same (H x) (H' x) := by
  refine .forall_sort (.exists_sort (.and ?_ ?_))
  · exact definable_mem hH (by fun_prop) (by fun_prop)
  · exact definable_mem hH' (by fun_prop) (by fun_prop)

end Definable

/-! ### Families of correspondences that represent scalars -/

variable (S) in
/-- A definable family of finite correspondences of `V`, indexed by a definable subset `T` of a sort
`I` of `M`, that represent scalars of `K`. -/
structure Family (I : Type*) [PlotSpace L' M I] where
  /-- The correspondences. -/
  H : I → Subgroup (S.V × S.V)
  definable_H : L'.DefinableOver (univ : Set M) fun i => (H i : Set (S.V × S.V))
  /-- The set of the indices that we use. -/
  T : Set I
  definable_T : L'.IsDefinableSetOver (univ : Set M) T
  isFinite : ∀ i ∈ T, IsFinite (H i)
  /-- The scalar that is represented by a correspondence. -/
  scalar : I → K
  rep : ∀ i ∈ T, S.Rep (H i) (scalar i)

variable [IsInduced K L' M] [IsSort valLang K M]

/-- For a definable family of correspondences, the relation that the correspondence represents the
scalar is definable in `K`. -/
theorem def_rep {I : Type*} [PlotSpace L' M I] [PlotSpace valLang K I] [CommonSort K L' M I]
    [IsSort valLang K I] {H : I → Subgroup (S.V × S.V)}
    (hH : L'.DefinableOver (univ : Set M) fun i => (H i : Set (S.V × S.V))) :
    Def[K] fun p : I × K => S.Rep (H p.1) p.2 := by
  have h₁ : Def[K] fun q : I × (S.V × S.V) => q.2 ∈ H q.1 :=
    def_of_definable (L' := L') (definable_mem hH .fst .snd)
  refine .exists_sort (.and (by fun_prop) (.forall_sort (.imp (by fun_prop) ?_)))
  exact h₁.comp (g := fun q : ((I × K) × Γ K) × K => (q.1.1.1, (S.γ q.2, S.γ (q.1.1.2 * q.2))))
    (by fun_prop)

variable [IsAlgClosed K]

variable (S) in
/-- The sort of the parameters for the relations `E c` and for the elements of `V × V` by which we
translate them. -/
abbrev Index : Type w' := (Fin S.m → M) × (Fin S.N → S.V × S.V)

variable (S) in
/-- **The family of correspondences.** There is a definable family of finite correspondences that
represent scalars, such that infinitely many scalars are represented. -/
theorem exists_family : ∃ F : S.Family S.Index, (F.scalar '' F.T).Infinite := by
  let H (i : S.Index) : Subgroup (S.V × S.V) := stab (inter (S.E i.1) i.2)
  have hE := S.definable_E
  have hπ := S.stronglyMinimal
  -- the family is definable
  have hX : L'.DefinableOver (univ : Set M) fun q : S.Index × (S.V × S.V) =>
      q.2 ∈ inter (S.E q.1.1) q.1.2 := by
    refine .and (.mem (hE.comp (by fun_prop)) .snd) (.forall_finite fun i => ?_)
    exact .mem (hE.comp (by fun_prop)) (definable_mul_pair (by fun_prop) .snd)
  have hH : L'.DefinableOver (univ : Set M) fun i => (H i : Set (S.V × S.V)) := by
    refine .ofPred (P := fun (i : S.Index) (h : S.V × S.V) => ∀ᶠ x in cofinite, ∀ y,
      (x, y) ∈ inter (S.E i.1) i.2 → h * (x, y) ∈ inter (S.E i.1) i.2 ∧
        h⁻¹ * (x, y) ∈ inter (S.E i.1) i.2) ?_
    refine hπ.definableOver_eventually (subset_univ _) (P := fun (q : S.Index × (S.V × S.V)) x =>
      ∀ y, (x, y) ∈ inter (S.E q.1.1) q.1.2 → q.2 * (x, y) ∈ inter (S.E q.1.1) q.1.2 ∧
        q.2⁻¹ * (x, y) ∈ inter (S.E q.1.1) q.1.2) (.forall_sort (.imp ?_ (.and ?_ ?_)))
    · exact hX.comp (g := fun p : ((S.Index × (S.V × S.V)) × S.V) × S.V => (p.1.1.1, (p.1.2, p.2)))
        (by fun_prop)
    · exact hX.comp (g := fun p : ((S.Index × (S.V × S.V)) × S.V) × S.V =>
        (p.1.1.1, p.1.1.2 * (p.1.2, p.2)))
          (.prodMk (by fun_prop) (definable_mul_pair (by fun_prop) (by fun_prop)))
    · exact hX.comp (g := fun p : ((S.Index × (S.V × S.V)) × S.V) × S.V =>
        (p.1.1.1, p.1.1.2⁻¹ * (p.1.2, p.2))) (.prodMk (by fun_prop)
          (definable_mul_pair (definable_inv_pair (by fun_prop)) (by fun_prop)))
  -- the indices of the finite correspondences
  let T₀ : Set S.Index := {i | {y | (1, y) ∈ H i}.encard ≤ S.N ∧ ∀ x, ∃ y, (x, y) ∈ H i}
  have hT₀ : L'.IsDefinableSetOver (univ : Set M) T₀ := by
    refine .and (S.sort.definableOver_encard_le (subset_univ _)
      (P := fun i y => ((1 : S.V), y) ∈ H i) ?_ S.N) (.forall_sort (.exists_sort ?_))
    · exact definable_mem hH .fst (.prodMk (.const_sort 1) .snd)
    · exact definable_mem hH (by fun_prop) (by fun_prop)
  have hfin {i : S.Index} (hi : i ∈ T₀) : IsFinite (H i) := ⟨finite_of_encard_le_coe hi.1, hi.2⟩
  -- infinitely many scalars are represented by finite correspondences
  let Λ : Set K := {l | ∃ i ∈ T₀, S.Rep (H i) l}
  have hΛ : Λ.Infinite := by
    refine S.infinite_mul.mono ?_
    rintro l ⟨hl, c, δ, hδ, h⟩
    obtain ⟨δ', hδ', hle⟩ := exists_radius_mul l (one_ne_zero (α := Γ K))
    let r : Γ K := min (min δ δ') 1
    have hr : r ≠ 0 := by simp [r, min_eq_iff, hδ, hδ']
    have hr₁ {t : K} (ht : v t < r) : v t < δ ∧ v (l * t) < 1 ∧ v t < 1 := by
      simp only [r, lt_min_iff] at ht
      exact ⟨ht.1.1, hle t ht.1.2, ht.2⟩
    -- the graph of the multiplication near `0`
    let Q : Subgroup (S.V × S.V) :=
      { carrier := {p | ∃ t, v t < r ∧ p = (S.γ t, S.γ (l * t))}
        mul_mem' := by
          rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
          refine ⟨s + t, v.map_add_lt hs ht, ?_⟩
          rw [mul_add, S.γ_add _ _ (hr₁ hs).2.2 (hr₁ ht).2.2, S.γ_add _ _ (hr₁ hs).2.1
            (hr₁ ht).2.1, Prod.mk_mul_mk]
        one_mem' := ⟨0, by simpa [pos_iff_ne_zero] using hr, by rw [mul_zero, γ_zero]; rfl⟩
        inv_mem' := by
          rintro _ ⟨t, ht, rfl⟩
          refine ⟨-t, by rwa [Valuation.map_neg], ?_⟩
          rw [mul_neg, γ_neg (hr₁ ht).2.2, γ_neg (hr₁ ht).2.1]
          rfl }
    have hQE : (Q : Set (S.V × S.V)) ⊆ S.E c := by
      rintro _ ⟨t, ht, rfl⟩
      exact h t (hr₁ ht).1
    have hcE : L'.IsDefinableSetOver (univ : Set M) (S.E c) :=
      .mem (hE.comp (.const_sort c)) .id
    obtain ⟨q, hq, hQ⟩ := exists_le_stab (N := S.N) (E := S.E c) Q (by
      rintro ⟨u, hu, hu'⟩
      refine hπ.not_exists_disjoint (S.encard_E_le c) ⟨fun i : Fin (S.N + 1) =>
        {p | p ∈ S.E c ∧ (∀ j < (i : ℕ), u j * p ∈ S.E c) ∧ u i * p ∉ S.E c}, fun i =>
          ⟨?_, fun p hp => hp.1, hu' i (Nat.le_of_lt_succ i.2)⟩, fun i j hij => ?_⟩
      · have h₁ (j : ℕ) : L'.DefinableOver (univ : Set M) fun p : S.V × S.V => u j * p ∈ S.E c :=
          DefinableOver.comp hcE (definable_mul_pair (.const_sort _) .id)
        have h₂ : L'.DefinableOver (univ : Set M) fun p : S.V × S.V =>
            p ∈ S.E c ∧ (∀ j : Fin i, u j * p ∈ S.E c) ∧ u i * p ∉ S.E c :=
          .and hcE (.and (.forall_finite fun j => h₁ j) (h₁ i).not)
        refine (congrArg (L'.DefinableOver _) (funext fun p => propext ?_)).mp h₂
        refine and_congr_right fun _ => and_congr_left fun _ => ?_
        exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.2⟩
      · refine disjoint_left.2 fun p hp hp' => ?_
        rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
        · exact hp.2.2 (hp'.2.1 i hlt)
        · exact hp'.2.2 (hp.2.1 j hlt))
    have hinf : (S.γ '' {t | v t < r}).Infinite := by
      refine Set.Infinite.image (S.injOn_γ.mono fun t ht => (hr₁ ht).2.2) ?_
      simpa using infinite_ball (0 : K) hr
    refine ⟨(c, q), ⟨encard_stab_le (fun x => (encard_le_encard ?_).trans (S.encard_E_le c x)) ?_,
      ?_⟩, r, hr, fun t ht => hQ ⟨t, ht, rfl⟩⟩
    · exact fun y hy => inter_subset _ _ hy
    · refine hinf.mono ?_
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨_, subset_inter hQE hq ⟨t, ht, rfl⟩⟩
    · have htop : (H (c, q)).map (MonoidHom.fst S.V S.V) = ⊤ := by
        refine hπ.subgroup_eq_top ?_ (hinf.mono ?_)
        · refine (congrArg (L'.DefinableOver _) (funext fun x => propext ?_)).mp
            (.exists_sort (P := fun x y => (x, y) ∈ H (c, q)) (definable_at hH (c, q)))
          simp [Prod.exists]
        · rintro _ ⟨t, ht, rfl⟩
          exact ⟨_, hQ ⟨t, ht, rfl⟩, rfl⟩
      intro x
      obtain ⟨⟨x', y⟩, hy, rfl⟩ := (htop ▸ Subgroup.mem_top x : x ∈ (H (c, q)).map _)
      exact ⟨y, hy⟩
  -- two of these scalars that are different and near each other
  have hΛd : DefSet[K] Λ := by
    have h₁ : DefSet[K] T₀ := def_of_definable (L' := L') hT₀
    refine .exists_sort (.and (DefinableOver.comp h₁ .snd) ?_)
    exact (def_rep hH).comp (g := fun q : K × S.Index => (q.2, q.1)) (by fun_prop)
  obtain ⟨l₁, ⟨i₁, hi₁, hl₁⟩, ρ, hρ, hball⟩ := exists_ball_subset hΛd hΛ
  obtain ⟨t, ht₀, ht⟩ := exists_ne_zero_v_lt (K := K) (δ := min ρ 1) (by simp [min_eq_iff, hρ])
  rw [lt_min_iff] at ht
  obtain ⟨i₂, hi₂, hl₂⟩ := hball (l₁ - t) (by simpa [Valuation.map_neg] using ht.1)
  have hdef (i : S.Index) := definable_at hH i
  have hdefK (i : S.Index) : DefSet[K] (H i : Set (S.V × S.V)) :=
    def_of_definable (L' := L') (hdef i)
  -- the finite correspondences that commute with these two
  let T : Set S.Index := {i | i ∈ T₀ ∧ Same (comp (H i) (H i₁)) (comp (H i₁) (H i)) ∧
    Same (comp (H i) (H i₂)) (comp (H i₂) (H i))}
  have hT : L'.IsDefinableSetOver (univ : Set M) T := by
    have h₁ (j : S.Index) : L'.DefinableOver (univ : Set M) fun i => Same (comp (H i) (H j))
        (comp (H j) (H i)) := by
      have h₂ : L'.DefinableOver (univ : Set M) fun _ : S.Index => (H j : Set (S.V × S.V)) :=
        hH.comp (.const_sort j)
      exact definable_same_family (definable_comp_family hH h₂) (definable_comp_family h₂ hH)
    exact .and hT₀ (.and (h₁ i₁) (h₁ i₂))
  have hrep : ∀ i ∈ T, ∃ l, S.Rep (H i) l := fun i hi =>
    exists_rep_of_same (hdefK i) (hfin hi.1) (hdefK i₁) (hfin hi₁) hl₁ (hdefK i₂) (hfin hi₂) hl₂
      (fun h => ht₀ (by linear_combination h)) (by simpa using ht.2) hi.2.1 hi.2.2
  choose! f hf using hrep
  refine ⟨{ H := H
            definable_H := hH
            T := T
            definable_T := hT
            isFinite := fun i hi => hfin hi.1
            scalar := f
            rep := hf }, hΛ.mono ?_⟩
  -- no scalar is lost
  rintro l ⟨i, hi, hl⟩
  have hcomm {j : S.Index} {l' : K} (hl' : S.Rep (H j) l') :
      Same (comp (H i) (H j)) (comp (H j) (H i)) := by
    have h₂ (j : S.Index) : L'.DefinableOver (univ : Set M)
        fun _ : S.Index => (H j : Set (S.V × S.V)) := hH.comp (.const_sort j)
    exact same_of_rep (definable_at (definable_comp_family (h₂ i) (h₂ j)) i)
      (definable_at (definable_comp_family (h₂ j) (h₂ i)) i) (hl.comp hl')
        (mul_comm l' l ▸ hl'.comp hl)
  have hiT : i ∈ T := ⟨hi, hcomm hl₁, hcomm hl₂⟩
  exact ⟨i, hiT, (hf i hiT).unique (hfin hi) hl⟩

end ScalarGroup

end P0021
