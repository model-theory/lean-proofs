module

public import Formalized.P0112.ValueOne.ImaginaryElement
import Formalized.P0112.ValueOne.ParallelClasses
import Formalized.Common.Simple.Parallel

/-!
# Imaginary elements if the rank is bounded

We show that the assumptions of `P0112.exists_definable_fibres` are satisfied if `y₀` belongs to a
definable set such that the SU-rank of its elements over `A` has a finite upper bound `N`. Then no
element `x` of this set depends on `N` independent sets, so it is independent from one of the first
`N` pairs of every configuration.

* `FirstOrder.Language.IndepFam.exists_forkIndep`: a set of rank less than `N` over `C` is
  independent from one of `N` independent sets.
* `P0112.exists_imaginary_of_forall_not_forkRankGE`: let `F` be an equivalence relation as in
  `Formalized.P0112.ValueOne.EquivOn` such that no two independent tuples are equivalent. Then there
  is an imaginary element that is not algebraic over `A`, but it is algebraic over all sets `D ⊇ A`
  such that the conjugates over `D` are linked.
* `P0112.exists_imaginary_mem_inter`: let `u` be independent from `b` over `A ∪ {a}` and from `a`
  over `A ∪ {b}`, but not from `a` over `A`. Then there is an imaginary element that is algebraic
  over `A ∪ {a}` and over `A ∪ {b}`, but not over `A`.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set FirstOrder FirstOrder.Language

namespace FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} {C X : Set 𝕄}
  [BigMonster L κ 𝕄] [RegularUncountable κ] [IsSimpleIn L 𝕄] [SmallerThan κ C] [SmallerThan κ X]

include κ

/-- A set `X` of rank less than `N` over `C` is independent from one of `N` independent sets. -/
theorem IndepFam.exists_forkIndep {u : ℕ → Set 𝕄} [∀ i, SmallerThan κ (u i)]
    (hu : L.IndepFam C u) {N : ℕ} (hX : ¬ L.ForkRankGE κ N X C) :
    ∃ j < N, L.ForkIndep C X (u j) := by
  by_contra! hno
  suffices h : ∀ j ≤ N, L.ForkRankGE κ j X (C ∪ ⋃ i ∈ Iio (N - j), u i) from
    hX ((h N le_rfl).mono subset_union_left)
  intro j
  induction j with
  | zero => exact fun _ => trivial
  | succ j ih =>
    intro hj
    obtain ⟨k, hk⟩ : ∃ k, N - j = k + 1 := ⟨N - j - 1, by omega⟩
    have hk' : N - (j + 1) = k := by omega
    have h₁ := ih (by omega)
    rw [hk'] at *
    rw [hk] at h₁
    have h₂ : (⋃ i ∈ Iio (k + 1), u i) = (⋃ i ∈ Iio k, u i) ∪ u k := by
      ext x
      simp only [mem_iUnion, mem_union, mem_Iio, exists_prop]
      constructor
      · rintro ⟨i, hi, hx⟩
        obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
        · exact .inl ⟨i, hi, hx⟩
        · exact .inr hx
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, by omega, hx⟩
        · exact ⟨k, by omega, hx⟩
    have h₃ : L.ForkIndep C (u k) (⋃ i ∈ Iio k, u i) := by
      have := hu {k} (Iio k) (by simp)
      simpa using this
    refine ⟨_, inferInstance, union_subset_union_right C ?_, fun h => hno k (by omega) ?_, h₁⟩
    · rw [h₂]
      exact subset_union_left
    · rw [h₂] at h
      indep only [h, h₃]

end FirstOrder.Language

namespace P0112

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}} {A : Set 𝕄}
  {α : Type u₁} {y₀ : α → 𝕄} {F : (α → 𝕄) → (α → 𝕄) → Prop}
  [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A]

include κ

/-- Let `y₀` belong to a definable set such that the rank of all its elements over `A` is less than
`N`. If no member of the class of `y₀` is independent from `y₀` over `A`, then there is an imaginary
element that is not algebraic over `A`, but algebraic over every set `D ⊇ A` over which the
conjugates of `y₀` are linked. -/
theorem exists_imaginary_of_forall_not_forkRankGE [IsSupersimpleIn L 𝕄] [Finite α] [Nonempty α]
    (hF : IsEquivOn L A y₀ F) (hdep : ∀ x, F x y₀ → ¬ L.ForkIndep A (range x) (range y₀))
    {X : Set (α → 𝕄)} (hX : A.Definable L X) (hy₀ : y₀ ∈ X) {N : ℕ}
    (hN : ∀ x ∈ X, ¬ L.ForkRankGE κ N (range x) A) :
    ∃ e : Imaginary L 𝕄, e ∉ L.aclEq A ∧ ∀ D : Set 𝕄, SmallerThan κ D → A ⊆ D →
      (∀ I : ℕ → α → 𝕄, L.IsIndiscernibleSeq D I → L.ConjOver D y₀ (I 0) →
        Link L A F (I 0) (I 1)) → e ∈ L.aclEq D := by
  obtain ⟨m, hm⟩ := exists_isClassRank hF (hN y₀ hy₀)
  obtain ⟨ψ, hψ, hFψ, hnear⟩ := hF.exists_definable_near
  have hN₀ : 0 < N := Nat.pos_of_ne_zero fun h => hN y₀ hy₀ (h ▸ trivial)
  obtain ⟨R, hR, hlink, hR'⟩ := exists_definable_fibres (β := α) hF hm
    (hψ.inter (hX.preimage_comp Sum.inl)) hN₀
    (fun x y z hy hz hxy hxz => hnear x y z hy hz hxy.1 hxz.1)
    (fun y₁ s h₁ hs => ⟨y₀, fun i _ => ⟨hFψ _ _ (hF.symm (by
      have := hs.rel hF (h₁.rel hF) i
      rcases center_eq_or y₀ y₀ i with h | h <;> rwa [h] at this)), hy₀⟩⟩)
    fun y₁ y z s x h₁ hs hyz hx M _ _ hAM hfam => by
      refine IndepFam.exists_forkIndep (u := fun j => range (s (2 * j)) ∪ range (s (2 * j + 1)))
        (fun S T hST => ?_) fun h => hN x (hx 0 (by omega)).2 (h.mono hAM)
      refine (hfam ((fun i => i / 2) ⁻¹' S) ((fun i => i / 2) ⁻¹' T) (hST.preimage _)).mono ?_
        (Subset.trans ?_ subset_union_right)
      · refine iUnion₂_subset fun j hj => union_subset ?_ ?_
        · exact subset_biUnion_of_mem (u := fun k => range (s k)) (by simpa using hj)
        · exact subset_biUnion_of_mem (u := fun k => range (s k)) (by
            simpa [show (2 * j + 1) / 2 = j by omega] using hj)
      · refine iUnion₂_subset fun j hj => union_subset ?_ ?_
        · exact subset_biUnion_of_mem (u := fun k => range (s k)) (by simpa using hj)
        · exact subset_biUnion_of_mem (u := fun k => range (s k)) (by
            simpa [show (2 * j + 1) / 2 = j by omega] using hj)
  exact exists_imaginary_of_fibres hF hdep hR hlink hR'

/-- Let the tuple `(a, u)` belong to a definable set such that the rank of all its elements over `A`
is bounded. If `u` is independent from `b` over `A ∪ {a}` and from `a` over `A ∪ {b}`, but not from
`a` over `A`, then there is an imaginary element that is algebraic over `A ∪ {a}` and over
`A ∪ {b}`, but not over `A`. -/
theorem exists_imaginary_mem_inter [IsSupersimpleIn L 𝕄] {β : Type u₂} {γ : Type*} [Finite α]
    [Finite γ] [Nonempty α] [SmallerThan κ β] {a : α → 𝕄} {b : β → 𝕄} {u : γ → 𝕄}
    (h₁ : L.ForkIndep (A ∪ range a) (range u) (range b))
    (h₂ : L.ForkIndep (A ∪ range b) (range u) (range a))
    (h₃ : ¬ L.ForkIndep A (range u) (range a)) {X : Set (α ⊕ γ → 𝕄)} (hX : A.Definable L X)
    (hau : Sum.elim a u ∈ X) {N : ℕ} (hN : ∀ x ∈ X, ¬ L.ForkRankGE κ N (range x) A) :
    ∃ e : Imaginary L 𝕄, e ∉ L.aclEq A ∧ e ∈ L.aclEq (A ∪ range a) ∧
      e ∈ L.aclEq (A ∪ range b) := by
  obtain ⟨e, he, heD⟩ := exists_imaginary_of_forall_not_forkRankGE
    (isEquivOn_parallelRel (A := A) (Sum.elim a u)) (fun x hx => hx.not_forkIndep h₃) hX hau hN
  exact ⟨e, he, heD _ inferInstance subset_union_left fun I hI h₀ => link_parallelRel_left hI h₀,
    heD _ inferInstance subset_union_left fun I hI h₀ => link_parallelRel_right h₁ h₂ hI h₀⟩

end P0112
