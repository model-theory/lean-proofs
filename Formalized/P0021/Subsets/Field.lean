module

public import Formalized.Common.Trichotomy.Defs
public import Formalized.P0021.Subsets.Family
public import Formalized.P0021.Subsets.Normal

/-!
# The field

Let `M` be a strongly minimal structure that is a sort of the algebraically closed valued field `K`,
with labels in `M` for the elements of small balls in `K` (`P0021.Labels`). In this file we complete
the proof that the field `K` is interpretable in `M` (`P0021.Labels.nonempty_interpRing`).

By the previous files there is a definable family of finite correspondences `H i` of a strongly
minimal group `V`, indexed by a definable set `T`, that represent infinitely many scalars of `K`
(`P0021.ScalarGroup.exists_family`). The set of these scalars is definable in `K`, so it contains a
ball. Hence every element of `K` has the form `(l₁ - l₂) / (l₃ - l₄)` with scalars `lᵢ` in this set
and `l₃ ≠ l₄`, and it is represented by a finite correspondence that is composed of four members of
the family (`P0021.ScalarGroup.Family.quadruples`). So the elements of `K` are represented by the
quadruples of elements of `T`. Two finite correspondences represent the same scalar if and only if
they have a common value at every element of `V` (`P0021.ScalarGroup.same_iff`). This condition is
definable in `M`. In the same way the sum and the product of scalars are definable in `M`, because
they are represented by the product and the composition of the correspondences
(`P0021.ScalarGroup.Family.exists_interpRing`). The condition that a correspondence represents a
given scalar is definable in `K`, and so the isomorphism from the interpreted field to `K` is
definable in `K` (`P0021.Labels.exists_interpRing`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti P0021.Correspondence

universe u u' v' w' w₁

namespace P0021

namespace ScalarGroup.Family

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K] {L' : Language.{u', v'}}
  {M : Type w'} [L'.Structure M] [PlotSpace valLang K M] [IsInduced K L' M] [IsSort valLang K M]
  {S : ScalarGroup K L' M} {I : Type w₁} [PlotSpace L' M I] [IsSort L' M I] (F : S.Family I)

omit [IsAlgClosed K] [IsInduced K L' M] [IsSort valLang K M] in
/-- Every member of the family is definable. -/
theorem definable_apply (i : I) :
    L'.IsDefinableSetOver (univ : Set M) (F.H i : Set (S.V × S.V)) :=
  definable_at F.definable_H i

/-- Two members of the family represent the same scalar if and only if they have a common value at
every element. -/
theorem same_iff {i j : I} (hi : i ∈ F.T) (hj : j ∈ F.T) :
    Same (F.H i) (F.H j) ↔ F.scalar i = F.scalar j :=
  ScalarGroup.same_iff (F.definable_apply i) (F.definable_apply j) (F.isFinite i hi)
    (F.isFinite j hj) (F.rep i hi) (F.rep j hj)

/-- The family of the correspondences that are composed of four members of a family. They represent
the quotients of differences of two scalars. -/
noncomputable def quadruples : S.Family ((I × I) × (I × I)) where
  H q := Correspondence.quot (div (F.H q.1.1) (F.H q.1.2)) (div (F.H q.2.1) (F.H q.2.2))
  definable_H := by
    have h := F.definable_H
    exact definable_quot_family
      (definable_div_family (h.comp (g := fun q : (I × I) × (I × I) => q.1.1) (by fun_prop))
        (h.comp (g := fun q : (I × I) × (I × I) => q.1.2) (by fun_prop)))
      (definable_div_family (h.comp (g := fun q : (I × I) × (I × I) => q.2.1) (by fun_prop))
        (h.comp (g := fun q : (I × I) × (I × I) => q.2.2) (by fun_prop)))
  T := {q | ((q.1.1 ∈ F.T ∧ q.1.2 ∈ F.T) ∧ q.2.1 ∈ F.T ∧ q.2.2 ∈ F.T) ∧
    ¬ Same (F.H q.2.1) (F.H q.2.2)}
  definable_T := by
    have h := F.definable_H
    have hT := F.definable_T
    refine .and (.and (.and ?_ ?_) (.and ?_ ?_)) (.not (definable_same_family
      (h.comp (g := fun q : (I × I) × (I × I) => q.2.1) (by fun_prop))
        (h.comp (g := fun q : (I × I) × (I × I) => q.2.2) (by fun_prop))))
    · exact DefinableOver.comp hT (g := fun q : (I × I) × (I × I) => q.1.1) (by fun_prop)
    · exact DefinableOver.comp hT (g := fun q : (I × I) × (I × I) => q.1.2) (by fun_prop)
    · exact DefinableOver.comp hT (g := fun q : (I × I) × (I × I) => q.2.1) (by fun_prop)
    · exact DefinableOver.comp hT (g := fun q : (I × I) × (I × I) => q.2.2) (by fun_prop)
  isFinite := by
    rintro q ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅⟩
    have h := F.definable_H
    refine isFinite_quot (definable_at (definable_div_family
      (h.comp (g := fun q : (I × I) × (I × I) => q.2.1) (by fun_prop))
        (h.comp (g := fun q : (I × I) × (I × I) => q.2.2) (by fun_prop))) q)
      ((F.isFinite _ h₁).div (F.isFinite _ h₂)) ((F.isFinite _ h₃).div (F.isFinite _ h₄))
      ((F.rep _ h₃).div (F.rep _ h₄)) (sub_ne_zero.2 fun e => h₅ ((F.same_iff h₃ h₄).2 e))
  scalar q := (F.scalar q.1.1 - F.scalar q.1.2) / (F.scalar q.2.1 - F.scalar q.2.2)
  rep := by
    rintro q ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅⟩
    exact ((F.rep _ h₁).div (F.rep _ h₂)).quot ((F.rep _ h₃).div (F.rep _ h₄))
      (sub_ne_zero.2 fun e => h₅ ((F.same_iff h₃ h₄).2 e))

/-- If a family represents infinitely many scalars, then the quotients of the differences of these
scalars are all elements of `K`. -/
theorem exists_quadruples [PlotSpace valLang K I] [IsSort valLang K I] [CommonSort K L' M I]
    (hF : (F.scalar '' F.T).Infinite) (x : K) :
    ∃ q ∈ F.quadruples.T, F.quadruples.scalar q = x := by
  have hd : DefSet[K] (F.scalar '' F.T) := by
    have h₁ : DefSet[K] F.T := def_of_definable (L' := L') F.definable_T
    have h₂ : Def[K] fun l => ∃ i, i ∈ F.T ∧ S.Rep (F.H i) l :=
      .exists_sort (.and (DefinableOver.comp h₁ .snd)
        ((def_rep F.definable_H).comp (g := fun q : K × I => (q.2, q.1)) (by fun_prop)))
    refine (congrArg Def[K] (funext fun l => propext ?_)).mp h₂
    exact exists_congr fun i => and_congr_right fun hi =>
      ⟨fun h => (F.rep i hi).unique (F.isFinite i hi) h, fun h => h ▸ F.rep i hi⟩
  obtain ⟨a, ha, ρ, hρ, hball⟩ := exists_ball_subset hd hF
  obtain ⟨δ, hδ, h₁⟩ := exists_radius_mul x hρ
  obtain ⟨b, hb₀, hb⟩ := exists_ne_zero_v_lt (K := K) (δ := min ρ δ) (by simp [min_eq_iff, *])
  rw [lt_min_iff] at hb
  obtain ⟨i₀, hi₀, h₀⟩ := ha
  obtain ⟨i₁, hi₁, h₂⟩ := hball (a + b) (by simpa using hb.1)
  obtain ⟨i₂, hi₂, h₃⟩ := hball (a + x * b) (by simpa using h₁ b hb.2)
  refine ⟨((i₂, i₀), (i₁, i₀)), ⟨⟨⟨hi₂, hi₀⟩, hi₁, hi₀⟩, fun h => hb₀ ?_⟩, ?_⟩
  · have h₄ := (F.same_iff hi₁ hi₀).1 h
    rw [h₂, h₀] at h₄
    simpa using h₄
  · change (F.scalar i₂ - F.scalar i₀) / (F.scalar i₁ - F.scalar i₀) = x
    rw [h₀, h₂, h₃, add_sub_cancel_left, add_sub_cancel_left, mul_div_cancel_right₀ _ hb₀]

/-- **The interpretation of the field.** If every element of `K` is represented by a member of the
family, then the field `K` is interpretable in `M`. The map from the tuples of elements of `M` to
`K` is definable in `K`. -/
theorem exists_interpRing [PlotSpace valLang K I] [IsSort valLang K I] [CommonSort K L' M I]
    (hF : ∀ x, ∃ i ∈ F.T, F.scalar i = x) : ∃ D : Trichotomy.InterpRing L' M K,
      Def[K] fun p : (Fin D.n → M) × K => p.1 ∈ D.carrier ∧ D.proj p.1 = p.2 := by
  obtain ⟨n, π, hπ, hπd, hπd'⟩ := CommonSort.exists_proj (K := K) (L' := L') (M := M) (X := I)
  have hH := F.definable_H
  have hT := F.definable_T
  have hfam {α : Type} [Finite α] (e : Fin n → α) :
      L'.DefinableOver (univ : Set M) fun z : α → M => (F.H (π (z ∘ e)) : Set (S.V × S.V)) :=
    hH.comp (hπd.comp (by fun_prop))
  have hmem {α : Type} [Finite α] (e : Fin n → α) :
      L'.DefinableOver (univ : Set M) fun z : α → M => π (z ∘ e) ∈ F.T :=
    DefinableOver.comp hT (hπd.comp (by fun_prop))
  refine ⟨{
    n := n
    carrier := {u | π u ∈ F.T}
    proj := fun u => F.scalar (π u)
    surjOn := fun x _ => ?_
    definable_carrier := definableOver_iff_definable.1 (DefinableOver.comp hT hπd)
    definable_eq := ?_
    definable_add := ?_
    definable_mul := ?_ }, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hF x
    obtain ⟨u, rfl⟩ := hπ i
    exact ⟨u, hi, rfl⟩
  · refine (congrArg _ (Set.ext fun z => ?_)).mp (definableOver_iff_definable.1
      (.and (.and (hmem Sum.inl) (hmem Sum.inr))
        (definable_same_family (hfam Sum.inl) (hfam Sum.inr))))
    exact and_congr_right fun h => F.same_iff h.1 h.2
  · refine (congrArg _ (Set.ext fun z => ?_)).mp (definableOver_iff_definable.1
      (.and (.and (hmem (Sum.inl ∘ Sum.inl)) (.and (hmem (Sum.inl ∘ Sum.inr)) (hmem Sum.inr)))
        (definable_same_family (definable_mul_family (hfam (Sum.inl ∘ Sum.inl))
          (hfam (Sum.inl ∘ Sum.inr))) (hfam Sum.inr))))
    refine and_congr_right fun h => ScalarGroup.same_iff ?_ (F.definable_apply _)
      ((F.isFinite _ h.1).mul (F.isFinite _ h.2.1)) (F.isFinite _ h.2.2)
      ((F.rep _ h.1).mul (F.rep _ h.2.1)) (F.rep _ h.2.2)
    exact definable_at (definable_mul_family (hH.comp (g := fun q : I × I => q.1) .fst)
      (hH.comp (g := fun q : I × I => q.2) .snd)) (_, _)
  · refine (congrArg _ (Set.ext fun z => ?_)).mp (definableOver_iff_definable.1
      (.and (.and (hmem (Sum.inl ∘ Sum.inl)) (.and (hmem (Sum.inl ∘ Sum.inr)) (hmem Sum.inr)))
        (definable_same_family (definable_comp_family (hfam (Sum.inl ∘ Sum.inl))
          (hfam (Sum.inl ∘ Sum.inr))) (hfam Sum.inr))))
    refine and_congr_right fun h => ScalarGroup.same_iff ?_ (F.definable_apply _)
      ((F.isFinite _ h.1).comp (F.isFinite _ h.2.1)) (F.isFinite _ h.2.2)
      ((F.rep _ h.1).comp (F.rep _ h.2.1)) (F.rep _ h.2.2)
    exact definable_at (definable_comp_family (hH.comp (g := fun q : I × I => q.1) .fst)
      (hH.comp (g := fun q : I × I => q.2) .snd)) (_, _)
  · have h₁ : DefSet[K] F.T := def_of_definable (L' := L') hT
    refine (congrArg Def[K] (funext fun p => propext ?_)).mp (DefinableOver.and
      (h₁.comp (g := fun p : (Fin n → M) × K => π p.1) (by fun_prop))
      ((def_rep hH).comp (g := fun p : (Fin n → M) × K => (π p.1, p.2)) (by fun_prop)))
    exact and_congr_right fun h => ⟨fun h' => (F.rep _ h).unique (F.isFinite _ h) h',
      fun h' => h' ▸ F.rep _ h⟩

end ScalarGroup.Family

/-- **The field, with its isomorphism.** Let `M` be a strongly minimal structure that is a sort of
the algebraically closed valued field `K`, such that the relations of `M` are definable in `K`. If
there are labels in `M` for the elements of small balls in `K`, then the field `K` is interpretable
in `M`, and the map from the tuples of elements of `M` to `K` is definable in `K`. -/
theorem Labels.exists_interpRing {K : Type u} [Field K] [IsAlgClosed K] [ValuedField K]
    {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M] [PlotSpace valLang K M]
    [IsSort valLang K M] (hM : L'.IsStronglyMinimal M)
    (hacl : ∀ A : Set M, A.Finite → L'.acl M A ≠ Set.univ)
    (hdef : ∀ {k : ℕ} {S : Set (Fin k → M)}, L'.IsDefinableSetOver (univ : Set M) S → DefSet[K] S)
    (G : Labels K L' M) : ∃ D : Trichotomy.InterpRing L' M K,
      Def[K] fun p : (Fin D.n → M) × K => p.1 ∈ D.carrier ∧ D.proj p.1 = p.2 := by
  have _ : IsInduced K L' M := ⟨hdef⟩
  obtain ⟨G₁⟩ := G.nonempty_ballLabels
  obtain ⟨S⟩ := G₁.nonempty_scalarGroup hM hacl
  obtain ⟨F, hF⟩ := S.exists_family
  exact F.quadruples.exists_interpRing (F.exists_quadruples hF)

/-- **The field.** Let `M` be a strongly minimal structure that is a sort of the algebraically
closed valued field `K`, such that the relations of `M` are definable in `K`. If there are labels in
`M` for the elements of small balls in `K`, then the field `K` is interpretable in `M`. -/
theorem Labels.nonempty_interpRing {K : Type u} [Field K] [IsAlgClosed K] [ValuedField K]
    {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M] [PlotSpace valLang K M]
    [IsSort valLang K M] (hM : L'.IsStronglyMinimal M)
    (hacl : ∀ A : Set M, A.Finite → L'.acl M A ≠ Set.univ)
    (hdef : ∀ {k : ℕ} {S : Set (Fin k → M)}, L'.IsDefinableSetOver (univ : Set M) S → DefSet[K] S)
    (G : Labels K L' M) : Nonempty (Trichotomy.InterpRing L' M K) :=
  ⟨(G.exists_interpRing hM hacl hdef).choose⟩

end P0021
