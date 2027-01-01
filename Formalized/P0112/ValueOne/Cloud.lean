module

public import Formalized.P0112.ValueOne.EquivOn
import Formalized.Common.Simple.Parallel

/-!
# Independence over two classes

We continue to study an equivalence relation `F` as in `Formalized.P0112.ValueOne.EquivOn`. Let `C`
be the union of the classes of two tuples `y` and `z` that are near. Let `m` be the greatest rank of
a member of a class over another member of this class. Then `m` is also an upper bound for the rank
of every member of `C` over every other member of `C`. We say that `v ∈ C` is generic over `W` if it
has rank `m` over `A ∪ W`. Generic members of `C` can take the role of the two classes as a base for
independence.

* `P0112.IsCloud`: the properties of `C` and `m` that we need.
* `P0112.Near.isCloud`: the union of two near classes has these properties.
* `P0112.IsCloud.Free`: a model `M` that contains a member of `C` is independent from `t` over the
  members of `C` that are generic over `M ∪ t`. So for `t` the base `M` is as good as `C`.
* `P0112.IsCloud.Linked`: two tuples have the same strong type over some generic members of `C`.
* `P0112.IsCloud.exists_transfer`: let `c` and `c'` be linked, and let `x` be independent from `c`
  over the model `M`. Then some `x'` with the same type as `x` over `M` is independent from `c'`
  over `M`, and `(x', c')` has the type of `(x, c)` over `A`.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

open Cardinal Set FirstOrder FirstOrder.Language

namespace P0112

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}}
  {A M W W' t : Set 𝕄} {α : Type u₁} {β : Type u₂} {γ : Type u₃} {y₀ x y z v w₀ : α → 𝕄} {m : ℕ}
  {F : (α → 𝕄) → (α → 𝕄) → Prop} {C : Set (α → 𝕄)}

variable (L) in
/-- `m` is the greatest rank of a member of the class of `y₀` over `A` and `y₀`. -/
def IsClassRank (κ : Cardinal.{w}) (A : Set 𝕄) (F : (α → 𝕄) → (α → 𝕄) → Prop) (y₀ : α → 𝕄)
    (m : ℕ) : Prop :=
  (∃ x, F x y₀ ∧ L.ForkRankGE κ m (range x) (A ∪ range y₀)) ∧
    ∀ x, F x y₀ → ¬ L.ForkRankGE κ (m + 1) (range x) (A ∪ range y₀)

variable (L) in
/-- The set `C` of tuples is a **cloud** of rank `m` over `A`: each member has at most the rank `m`
over every other member, and `C` is preserved by all automorphisms that preserve the strong types
over `A` and a member of `C`. -/
structure IsCloud (κ : Cardinal.{w}) (A : Set 𝕄) (m : ℕ) (C : Set (α → 𝕄)) : Prop where
  not_forkRankGE {x y : α → 𝕄} : x ∈ C → y ∈ C → ¬ L.ForkRankGE κ (m + 1) (range x) (A ∪ range y)
  comp_mem {x y : α → 𝕄} {σ : 𝕄 ≃[L] 𝕄} : x ∈ C → y ∈ C → σ.Fixes (A ∪ range x) →
    L.SameLascarType (A ∪ range x) (id : 𝕄 → 𝕄) σ → σ ∘ y ∈ C

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A]

include κ

section ClassRank

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A] in
/-- All classes have the same rank. -/
theorem IsClassRank.of_conjOver (h : IsClassRank L κ A F y₀ m) (hF : IsEquivOn L A y₀ F)
    (hy : L.ConjOver A y₀ y) : IsClassRank L κ A F y m := by
  obtain ⟨σ, hσ, rfl⟩ := hy
  obtain ⟨⟨x, hx, hxm⟩, hmax⟩ := h
  refine ⟨⟨σ ∘ x, hF.image hx hσ, ?_⟩, fun x' hx' h' => hmax (σ.symm ∘ x') ?_ ?_⟩
  · have := hxm.map σ
    rwa [image_union, hσ.image_eq, ← range_comp, ← range_comp] at this
  · have := hF.image hx' hσ.symm
    rwa [Equiv.symm_comp_comp] at this
  · have := h'.map σ.symm
    rwa [image_union, hσ.symm.image_eq, ← range_comp, ← range_comp, Equiv.symm_comp_comp] at this

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A] in
theorem IsClassRank.not_forkRankGE (h : IsClassRank L κ A F y₀ m) (hF : IsEquivOn L A y₀ F)
    (hxy : F x y) : ¬ L.ForkRankGE κ (m + 1) (range x) (A ∪ range y) :=
  (h.of_conjOver hF (hF.conjOver_right hxy)).2 x hxy

/-- If the type of `y₀` over `A` has finite rank, then the classes have a rank. -/
theorem exists_isClassRank [SmallerThan κ α] (hF : IsEquivOn L A y₀ F) {n : ℕ}
    (hn : ¬ L.ForkRankGE κ n (range y₀) A) : ∃ m, IsClassRank L κ A F y₀ m := by
  classical
  have hex : ∃ m, ∀ x, F x y₀ → ¬ L.ForkRankGE κ (m + 1) (range x) (A ∪ range y₀) := by
    refine ⟨n, fun x hx h => hn ?_⟩
    obtain ⟨σ, hσ, rfl⟩ := hF.conjOver hx
    have := (h.of_le n.le_succ).mono subset_union_left
    rw [range_comp] at this
    exact (ForkRankGE.image_iff hσ).1 this
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | m
  · exact ⟨y₀, hF.refl (.refl A y₀), trivial⟩
  · have := Nat.find_min hex (m := m) (by omega)
    push Not at this
    exact this

end ClassRank

omit [L.BigMonster κ 𝕄] [RegularUncountable κ] [SmallerThan κ A] in
omit κ in
theorem Near.symm (h : Near L A F y z) : Near L A F z y := fun _ _ hz hy => (h _ _ hy hz).symm

variable [IsSimpleIn L 𝕄] [SmallerThan κ α]

/-- The union of two near classes is a cloud. -/
theorem Near.isCloud (h : Near L A F y z) (hF : IsEquivOn L A y₀ F)
    (hm : IsClassRank L κ A F y₀ m) : IsCloud L κ A m {x | F x y ∨ F x z} := by
  have key {x x' x₁ : α → 𝕄} (h₁ : F x₁ x) (h₂ : L.ForkIndep (A ∪ range x') (range x₁) (range x)) :
      ¬ L.ForkRankGE κ (m + 1) (range x) (A ∪ range x') := fun h₃ =>
    hm.not_forkRankGE hF (hF.symm h₁) ((h₃.of_forkIndep h₂.symm).mono
      (union_subset_union_left _ subset_union_left))
  have key' {y z x x' : α → 𝕄} {σ : 𝕄 ≃[L] 𝕄} (h : Near L A F y z) (hx : F x y) (hx' : F x' z)
      (hσ : L.SameLascarType (A ∪ range x) (id : 𝕄 → 𝕄) σ) : F (σ ∘ x') z :=
    hF.trans (hF.symm (h.symm.rel_of_sameLascarType hF hx' hx (hσ.comp x'))) hx'
  have key'' {y x x' : α → 𝕄} {σ : 𝕄 ≃[L] 𝕄} (hx : F x y) (hx' : F x' y)
      (hσ : σ.Fixes (A ∪ range x)) : F (σ ∘ x') y :=
    hF.trans (hF.image_left (hF.trans hx' (hF.symm hx)) (hσ.mono subset_union_left)
      (hσ.mono subset_union_right)) hx
  refine ⟨?_, ?_⟩
  · rintro x x' (hx | hx) (hx' | hx')
    · exact hm.not_forkRankGE hF (hF.trans hx (hF.symm hx'))
    · obtain ⟨⟨x₁, h₁, h₂⟩, -⟩ := h x x' hx hx'
      exact key (hF.trans h₁ (hF.symm hx)) h₂
    · obtain ⟨-, x₁, h₁, h₂⟩ := h x' x hx' hx
      exact key (hF.trans h₁ (hF.symm hx)) h₂
    · exact hm.not_forkRankGE hF (hF.trans hx (hF.symm hx'))
  · rintro x x' σ (hx | hx) (hx' | hx') hσ hL
    · exact .inl (key'' hx hx' hσ)
    · exact .inr (key' h hx hx' hL)
    · exact .inl (key' h.symm hx hx' hL)
    · exact .inr (key'' hx hx' hσ)

namespace IsCloud

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A] [IsSimpleIn L 𝕄]
  [SmallerThan κ α] in
/-- A generic member `v` of `C` is independent from the parameters over every member of `C` that
belongs to the parameters. -/
theorem forkIndep (hC : IsCloud L κ A m C) [SmallerThan κ ↥(A ∪ W)] (hv : v ∈ C)
    (hvW : L.ForkRankGE κ m (range v) (A ∪ W)) (hx : x ∈ C) (hxW : range x ⊆ A ∪ W) :
    L.ForkIndep (A ∪ range x) (range v) (A ∪ W) :=
  forkIndep_of_forkRankGE (union_subset subset_union_left hxW) hvW (hC.not_forkRankGE hv hx)

variable (L) in
/-- The set `M` is independent from `t` over all members of `C` that are generic over `M ∪ t`. -/
def Free (κ : Cardinal.{w}) (A : Set 𝕄) (m : ℕ) (C : Set (α → 𝕄)) (M t : Set 𝕄) : Prop :=
  ∀ v ∈ C, L.ForkRankGE κ m (range v) (A ∪ (M ∪ t)) → L.ForkIndep (A ∪ range v) M t

variable (L) in
/-- The tuples `c` and `c'` have the same strong type over some generic members of `C`. -/
def Linked (κ : Cardinal.{w}) (A : Set 𝕄) (m : ℕ) (C : Set (α → 𝕄)) (c c' : γ → 𝕄) : Prop :=
  ∀ W : Set 𝕄, SmallerThan κ W → ∃ v ∈ C, L.ForkRankGE κ m (range v) (A ∪ W) ∧
    L.SameLascarType (A ∪ range v) c c'

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A] [IsSimpleIn L 𝕄]
  [SmallerThan κ α] in
theorem Linked.symm {c c' : γ → 𝕄} (h : Linked L κ A m C c c') : Linked L κ A m C c' c :=
  fun W hW => (h W hW).imp fun _ h => ⟨h.1, h.2.1, h.2.2.symm⟩

variable [SmallerThan κ M] [SmallerThan κ W] [SmallerThan κ t]

/-- Let `w₀ ∈ C` be generic over `W`, where `W` contains a member of `C`. If `M` contains `w₀` and
is independent from `W` over `w₀`, then it is independent from `W` over the generic members of
`C`. -/
theorem free (hC : IsCloud L κ A m C) (hw₀ : w₀ ∈ C) (hw₀M : range w₀ ⊆ M) (hx : x ∈ C)
    (hxW : range x ⊆ W) (hw₀W : L.ForkRankGE κ m (range w₀) (A ∪ W))
    (hM : L.ForkIndep (A ∪ range w₀) M W) : Free L κ A m C M W := by
  intro v hv hvW
  have h₁ := hC.forkIndep hv hvW hw₀ (hw₀M.trans (subset_union_left.trans subset_union_right))
  have h₂ := hC.forkIndep hv hvW hx (hxW.trans (subset_union_right.trans subset_union_right))
  -- the member `w₀` is also generic over `W ∪ {v}`
  have h₃ : L.ForkRankGE κ m (range w₀) (A ∪ (W ∪ range v)) := by
    rw [← union_assoc]
    exact hw₀W.of_forkIndep (by indep only [h₂, hw₀M, hxW])
  have h₄ := hC.forkIndep hw₀ h₃ hv (subset_union_right.trans subset_union_right)
  indep only [h₁, h₄, hM, hw₀M]

variable [IsModelSet L M]

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A] [IsSimpleIn L 𝕄]
  [SmallerThan κ α] [SmallerThan κ M] in
/-- The automorphisms over a model that contains a member of `C` preserve `C`. -/
theorem comp_mem_of_fixes (hC : IsCloud L κ A m C) (hAM : A ⊆ M) (hw₀ : w₀ ∈ C)
    (hw₀M : range w₀ ⊆ M) (hv : v ∈ C) {σ : 𝕄 ≃[L] 𝕄} (hσ : σ.Fixes M) : σ ∘ v ∈ C :=
  hC.comp_mem hw₀ hv (hσ.mono (union_subset hAM hw₀M))
    (SameLascarType.of_fixes (union_subset hAM hw₀M) hσ id)

theorem Free.mono (hC : IsCloud L κ A m C) (hAM : A ⊆ M) (hw₀ : w₀ ∈ C) (hw₀M : range w₀ ⊆ M)
    (h : Free L κ A m C M W) (ht : t ⊆ W) : Free L κ A m C M t := by
  intro v hv hvt
  -- a copy of `v` over `M ∪ t` that is generic over `W`, too
  obtain ⟨σ, hσ, hσW⟩ := exists_fixes_forkIndep L (M ∪ t) (range v) W
  have h₁ : L.ForkRankGE κ m (range (σ ∘ v)) (A ∪ (M ∪ t)) := by
    have hAσ : σ.Fixes (A ∪ (M ∪ t)) := hσ.mono (union_subset (hAM.trans subset_union_left)
      Subset.rfl)
    have := hvt.map σ
    rwa [hAσ.image_eq, ← range_comp] at this
  rw [← range_comp] at hσW
  have h₂ : L.ForkRankGE κ m (range (σ ∘ v)) (A ∪ (M ∪ W)) :=
    (h₁.of_forkIndep (B := W) (by indep only [hσW, hAM])).mono
      (union_subset (subset_union_left.trans subset_union_left) (union_subset
        ((subset_union_left.trans subset_union_right).trans subset_union_left)
          subset_union_right))
  have h₃ := (h _ (hC.comp_mem_of_fixes hAM hw₀ hw₀M hv (hσ.mono subset_union_left)) h₂).mono_right
    ht
  have h₄ := h₃.image forkSmall_isInvariant σ.symm
  rwa [image_union, ← range_comp, Equiv.symm_comp_comp, (hσ.symm.mono subset_union_left).image_eq,
    (hσ.symm.mono subset_union_right).image_eq, (hσ.symm.mono (hAM.trans
      subset_union_left)).image_eq] at h₄

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A] [IsSimpleIn L 𝕄]
  [SmallerThan κ α] [SmallerThan κ M] in
theorem Free.of_conjOver (hC : IsCloud L κ A m C) (hAM : A ⊆ M) (hw₀ : w₀ ∈ C)
    (hw₀M : range w₀ ⊆ M) {c c' : γ → 𝕄} (h : Free L κ A m C M (range c))
    (hc : L.ConjOver M c c') : Free L κ A m C M (range c') := by
  obtain ⟨σ, hσ, rfl⟩ := hc
  intro v hv hvc
  have h₁ := hvc.map σ.symm
  rw [image_union, image_union, (hσ.symm.mono hAM).image_eq, hσ.symm.image_eq, ← range_comp,
    ← range_comp, Equiv.symm_comp_comp] at h₁
  have h₂ := (h _ (hC.comp_mem_of_fixes hAM hw₀ hw₀M hv hσ.symm) h₁).image forkSmall_isInvariant σ
  rwa [image_union, (hσ.mono hAM).image_eq, hσ.image_eq, ← range_comp, ← range_comp,
    Equiv.comp_symm_comp] at h₂

omit [L.IsModelSet M] in
/-- **Transfer.** Let the tuples `c` and `c'` be linked, and let `x` be independent from `c` over
the model `M`. Then there is a tuple `x'` of the same type as `x` over `M` such that `(x', c')` has
the type of `(x, c)` over `A`, and `x'` is independent from `c'` over `M`. -/
theorem exists_transfer [SmallerThan κ β] [SmallerThan κ γ] (hC : IsCloud L κ A m C) (hAM : A ⊆ M)
    (hw₀ : w₀ ∈ C) (hw₀M : range w₀ ⊆ M) {c c' : γ → 𝕄} {x : β → 𝕄} (hcc' : Linked L κ A m C c c')
    (hc : Free L κ A m C M (range c ∪ range c')) (hx : Free L κ A m C M (range x))
    (hxc : L.ForkIndep M (range x) (range c)) :
    ∃ x' : β → 𝕄, L.ConjOver M x x' ∧ L.ConjOver A (Sum.elim x c) (Sum.elim x' c') ∧
      L.ForkIndep M (range x') (range c') := by
  obtain ⟨v, hv, hvW, hL⟩ := hcc' (M ∪ (range x ∪ (range c ∪ range c'))) inferInstance
  have h₁ := hC.forkIndep hv hvW hw₀ (hw₀M.trans (subset_union_left.trans subset_union_right))
  have h₂ := hc v hv (hvW.mono (union_subset_union_right A (union_subset_union_right M
    subset_union_right)))
  have h₃ := hx v hv (hvW.mono (union_subset_union_right A (union_subset_union_right M
    subset_union_left)))
  have h₄ : L.ForkIndep (A ∪ range v) (range x) (M ∪ range c) := by
    indep only [h₁, h₃, hxc, hAM, hw₀M]
  rw [forkIndep_iff_kimIndepSet] at h₂ h₄
  obtain ⟨x', hx₁, hx₂, hx₃⟩ := KimIndepSet.exists_conjOver_of_sameLascarType hL h₂ h₄
  rw [← forkIndep_iff_kimIndepSet] at hx₃
  have h₅ : L.ForkIndep M (range x') (range v) := by
    refine ForkIndep.of_conjOver (a := x) (by indep only [h₁, hAM, hw₀M]) (hx₁.mono ?_)
    exact union_subset subset_union_right (subset_union_right.trans subset_union_left)
  exact ⟨x', hx₁.mono subset_union_right, hx₂.mono subset_union_left,
    by indep only [hx₃, h₅, hAM]⟩

end IsCloud

end P0112
