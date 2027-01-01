module

public import Formalized.P0112.ValueOne.Cloud
public import Formalized.Common.Simple.Families
import Formalized.Common.Simple.Parallel

/-!
# Configurations

Let `F` be an equivalence relation as in `Formalized.P0112.ValueOne.EquivOn`, on the set of the
conjugates of `y₀`, and let `y` and `z` be such conjugates. We consider sequences `s₀, s₁, …` of
generic members of the classes of `y` and `z`: the members with even numbers belong to the class of
`y`, and the members with odd numbers belong to the class of `z`. They are as independent as
possible, and each of them is linked to its centre `y` or `z`.

* `P0112.Link`: the relation that is used for the links. It is type-definable.
* `P0112.IsGenericCopy`, `P0112.exists_isGenericCopy`: a generic copy of `y₀`.
* `P0112.IsConfig`, `P0112.exists_isConfig`: the configurations exist.
* `P0112.IsConfig.indepFam`: they are independent over suitable models.
* `P0112.IsConfig.exists_forall_mem`: let `ψ` be a definable set of pairs. If one configuration for
  `y` and `z` has an element `x` such that `(x, s i)` belongs to `ψ` for all `i < 2N`, and if `x`
  cannot depend on `N` independent pairs, then all configurations for `y` and `z` have such an
  element `x`.
-/

@[expose] public section

universe u v w u₁ u₂

open Cardinal Set FirstOrder FirstOrder.Language

namespace P0112

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {κ : Cardinal.{w}}
  {A M W : Set 𝕄} {α : Type u₁} {β : Type u₂} {y₀ y₁ x y y' z v : α → 𝕄} {m : ℕ}
  {F : (α → 𝕄) → (α → 𝕄) → Prop} {C : Set (α → 𝕄)} {s s' : ℕ → α → 𝕄}

variable (L) in
/-- `y` and `y'` are the first two members of a sequence that is indiscernible over `A` and a member
of the class of `y`. -/
def Link (A : Set 𝕄) (F : (α → 𝕄) → (α → 𝕄) → Prop) (y y' : α → 𝕄) : Prop :=
  ∃ (v : α → 𝕄) (I : ℕ → α → 𝕄), F v y ∧ L.IsIndiscernibleSeq (A ∪ range v) I ∧ I 0 = y ∧ I 1 = y'

variable (L) in
/-- `y₁` is a generic member of the class of `y₀`, and it has the same strong type as `y₀` over some
generic member of this class. -/
structure IsGenericCopy (κ : Cardinal.{w}) (A : Set 𝕄) (F : (α → 𝕄) → (α → 𝕄) → Prop) (m : ℕ)
    (y₀ y₁ : α → 𝕄) : Prop where
  forkRankGE : L.ForkRankGE κ m (range y₁) (A ∪ range y₀)
  link : ∃ v, F v y₀ ∧ L.ForkRankGE κ m (range v) (A ∪ (range y₁ ∪ range y₀)) ∧
    L.SameLascarType (A ∪ range v) y₁ y₀

/-- The centre of the member with number `k`. -/
def center (y z : α → 𝕄) (k : ℕ) : α → 𝕄 := if k % 2 = 0 then y else z

variable (L) in
/-- **Configurations** for `y` and `z`: the pair of `center y z k` and `s k` has the type of
`(y₀, y₁)` over `A`, and `s k` is independent over `center y z k` from `y`, `z` and the members with
smaller numbers. -/
def IsConfig (A : Set 𝕄) (y₀ y₁ y z : α → 𝕄) (s : ℕ → α → 𝕄) : Prop :=
  ∀ k, L.ConjOver A (Sum.elim y₀ y₁) (Sum.elim (center y z k) (s k)) ∧
    L.ForkIndep (A ∪ range (center y z k)) (range (s k)) (range y ∪ range z ∪ entries s (Iio k))

theorem center_even (y z : α → 𝕄) (k : ℕ) : center y z (2 * k) = y := by simp [center]

theorem center_odd (y z : α → 𝕄) (k : ℕ) : center y z (2 * k + 1) = z := by
  simp [center, Nat.add_mod]

theorem center_eq_or (y z : α → 𝕄) (k : ℕ) : center y z k = y ∨ center y z k = z := by
  unfold center
  split_ifs <;> simp

variable [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A] [IsSimpleIn L 𝕄]
  [SmallerThan κ α]

include κ

/-- There is a sequence such that each member has a given property with respect to the set of all
earlier entries. -/
theorem exists_seq_entries (P : ℕ → Set 𝕄 → (α → 𝕄) → Prop)
    (h : ∀ k (D : Set 𝕄), SmallerThan κ D → ∃ x, P k D x) :
    ∃ f : ℕ → α → 𝕄, ∀ k, P k (entries f (Iio k)) (f k) := by
  choose g hg using h
  -- the sequence up to the number `k`
  let G (k : ℕ) (ih : ∀ j < k, α → 𝕄) : α → 𝕄 :=
    g k (⋃ j : Iio k, range (ih j.1 j.2)) inferInstance
  let f : ℕ → α → 𝕄 := WellFounded.fix Nat.lt_wfRel.wf G
  have hf (k : ℕ) : f k = G k fun j _ => f j := WellFounded.fix_eq _ _ _
  refine ⟨f, fun k => ?_⟩
  have h₁ : entries f (Iio k) = ⋃ j : Iio k, range (f j.1) := by
    ext x
    simp [mem_entries]
  rw [h₁, hf k]
  exact hg k _ _

/-- There is a generic copy of `y₀`. -/
theorem exists_isGenericCopy (hF : IsEquivOn L A y₀ F) (hm : IsClassRank L κ A F y₀ m) :
    ∃ y₁, IsGenericCopy L κ A F m y₀ y₁ := by
  -- a pair of members of a class such that each of them is generic over the other one
  obtain ⟨v, hv, hv₁, hv₂⟩ : ∃ v, F v y₀ ∧ L.ForkRankGE κ m (range v) (A ∪ range y₀) ∧
      L.ForkRankGE κ m (range y₀) (A ∪ range v) := by
    obtain ⟨⟨x, hx, hxm⟩, -⟩ := hm
    obtain ⟨σ, hσ, hσx⟩ := exists_fixes_forkIndep L (A ∪ range y₀) (range x) (range x)
    have h₁ : F (σ ∘ x) y₀ :=
      hF.image_left hx (hσ.mono subset_union_left) (hσ.mono subset_union_right)
    have h₂ : L.ForkRankGE κ m (range (σ ∘ x)) (A ∪ range y₀) := by
      rw [range_comp]
      exact hxm.image hσ
    rw [← range_comp] at hσx
    have h₃ := (h₂.of_forkIndep hσx).mono (union_subset_union_left (range x) subset_union_left)
    have h₄ := (hxm.of_forkIndep hσx.symm).mono
      (union_subset_union_left (range (σ ∘ x)) subset_union_left)
    -- we move the pair such that `x` becomes `y₀`
    obtain ⟨τ, hτ, hτx⟩ := (hF.conjOver hx).symm
    refine ⟨τ ∘ σ ∘ x, ?_, ?_, ?_⟩
    · have := hF.image (hF.trans h₁ (hF.symm hx)) hτ
      rwa [hτx] at this
    · have := h₃.map τ
      rwa [image_union, hτ.image_eq, ← range_comp, ← range_comp, hτx] at this
    · have := h₄.map τ
      rwa [image_union, hτ.image_eq, ← range_comp, ← range_comp, hτx] at this
  obtain ⟨σ, hσ, hσL, hσy⟩ := exists_fixes_sameLascarType_forkIndep (L := L) (A ∪ range v)
    (range y₀) (range y₀)
  rw [← range_comp] at hσy
  have h₁ : L.ForkRankGE κ m (range (σ ∘ y₀)) (A ∪ range v) := by
    rw [range_comp]
    exact hv₂.image hσ
  have h₂ := h₁.of_forkIndep hσy
  refine ⟨σ ∘ y₀, h₂.mono (union_subset_union_left _ subset_union_left), v, hv, ?_,
    (hσL.comp y₀).symm⟩
  have hσv : F (σ ∘ y₀) y₀ := hF.trans (hF.image_left (hF.symm hv) (hσ.mono subset_union_left)
    (hσ.mono subset_union_right)) hv
  have h₃ : L.ForkIndep (A ∪ range y₀) (range (σ ∘ y₀)) ((A ∪ range v) ∪ range y₀) :=
    forkIndep_of_forkRankGE (union_subset_union_left _ subset_union_left) h₂
      (hm.not_forkRankGE hF hσv)
  exact (hv₁.of_forkIndep (B := range (σ ∘ y₀)) (by indep only [h₃])).mono
    (union_subset (subset_union_left.trans subset_union_left)
      (union_subset subset_union_right (subset_union_right.trans subset_union_left)))

omit [IsSimpleIn L 𝕄] [SmallerThan κ A] in
/-- A generic copy belongs to the class. -/
theorem IsGenericCopy.rel [SmallerThan κ A] (h : IsGenericCopy L κ A F m y₀ y₁)
    (hF : IsEquivOn L A y₀ F) : F y₁ y₀ := by
  obtain ⟨v, hv, -, hL⟩ := h.link
  obtain ⟨σ, hσ, hσy, -⟩ := hL.symm.exists_fixes
  rw [← hσy]
  exact hF.trans (hF.image_left (hF.symm hv) (hσ.mono subset_union_left)
    (hσ.mono subset_union_right)) hv

/-- Let `C` contain the class of `c`. If `c'` and `c` have the same strong type over one generic
member of this class, then they are linked. -/
theorem linked_of_exists {c c' : α → 𝕄} (hF : IsEquivOn L A y₀ F) (hC : ∀ v, F v c → v ∈ C)
    (h : ∃ v, F v c ∧ L.ForkRankGE κ m (range v) (A ∪ (range c' ∪ range c)) ∧
      L.SameLascarType (A ∪ range v) c' c) : IsCloud.Linked L κ A m C c' c := by
  intro W _
  obtain ⟨v, hv, hvm, hL⟩ := h
  obtain ⟨σ, hσ, hσW⟩ := exists_fixes_forkIndep L (A ∪ (range c' ∪ range c)) (range v) W
  have hσA : σ.Fixes A := hσ.mono subset_union_left
  have hσc' : σ ∘ c' = c' := Equiv.fixes_range_iff.1
    (hσ.mono (subset_union_left.trans subset_union_right))
  have hσc : σ ∘ c = c := Equiv.fixes_range_iff.1
    (hσ.mono (subset_union_right.trans subset_union_right))
  rw [← range_comp] at hσW
  refine ⟨σ ∘ v, hC _ ?_, ?_, ?_⟩
  · have := hF.image hv hσA
    rwa [hσc] at this
  · have : L.ForkRankGE κ m (range (σ ∘ v)) (A ∪ (range c' ∪ range c)) := by
      rw [range_comp]
      exact hvm.image hσ
    exact (this.of_forkIndep hσW).mono (union_subset_union_left W subset_union_left)
  · have := hL.image_comp σ
    rwa [image_union, hσA.image_eq, ← range_comp, hσc, hσc'] at this

omit [IsSimpleIn L 𝕄] in
/-- The relation `Link` is contained in `F`. -/
theorem Link.rel (h : Link L A F y y') (hF : IsEquivOn L A y₀ F) : F y' y := by
  obtain ⟨v, I, hv, hI, rfl, rfl⟩ := h
  obtain ⟨σ, hσ, h⟩ := hI.conjOver 0 1
  rw [← h]
  exact hF.trans (hF.image_left (hF.symm hv) (hσ.mono subset_union_left)
    (hσ.mono subset_union_right)) hv

/-- Linked tuples, for the relation `Link`. -/
theorem Link.linked (h : Link L A F y y') (hF : IsEquivOn L A y₀ F)
    (hm : IsClassRank L κ A F y₀ m) (hC : ∀ v, F v y → v ∈ C) : IsCloud.Linked L κ A m C y y' := by
  obtain ⟨w, I, hw, hI, rfl, rfl⟩ := h
  -- a member of the class that is generic over `w` and the sequence
  obtain ⟨⟨x, hx, hxm⟩, -⟩ := hm.of_conjOver hF (hF.conjOver hw)
  obtain ⟨σ, hσ, hσx⟩ := exists_fixes_forkIndep L (A ∪ range w) (range x) (range (I 0))
  obtain ⟨τ, hτ, hτI, hτx⟩ := ForkIndep.exists_fixes_isIndiscernibleSeq_entries hσx hI
  have hρ : (τ.symm.comp σ).Fixes (A ∪ range w) := (hτ.mono subset_union_left).symm.comp hσ
  have hρx : τ.symm '' (σ '' range x) = range ((τ.symm.comp σ) ∘ x) := by
    rw [Equiv.comp_comp, range_comp, range_comp]
  have hρI : L.IsIndiscernibleSeq (A ∪ range w ∪ range ((τ.symm.comp σ) ∘ x)) I := by
    have := hτI.image τ.symm
    simp only [Equiv.symm_comp_comp] at this
    rwa [image_union, (hτ.mono subset_union_left).symm.image_eq, hρx] at this
  have hρi : L.ForkIndep (A ∪ range w) (range ((τ.symm.comp σ) ∘ x)) (entries I univ) := by
    have := hτx.image forkSmall_isInvariant τ.symm
    rw [(hτ.mono subset_union_left).symm.image_eq, hρx, image_entries] at this
    simpa only [Equiv.symm_comp_comp] using this
  set v := (τ.symm.comp σ) ∘ x
  have hv : F v w := hF.image_left hx (hρ.mono subset_union_left) (hρ.mono subset_union_right)
  have hvm : L.ForkRankGE κ m (range v) (A ∪ range w) := by
    rw [range_comp]
    exact hxm.image hρ
  have hI₁ (i : ℕ) : range (I i) ⊆ entries I univ := by
    rintro _ ⟨k, rfl⟩
    exact ⟨i, mem_univ i, k, rfl⟩
  refine (linked_of_exists hF hC ⟨v, hF.trans hv hw, (hvm.of_forkIndep hρi).mono ?_, ?_⟩).symm
  · exact union_subset (subset_union_left.trans subset_union_left)
      ((union_subset (hI₁ 1) (hI₁ 0)).trans subset_union_right)
  · exact (hρI.mono (union_subset_union_left _ subset_union_left)).sameLascarType 1 0

namespace IsConfig

theorem _root_.P0112.exists_isConfig (y₁ : α → 𝕄) (hy : L.ConjOver A y₀ y)
    (hz : L.ConjOver A y₀ z) : ∃ s, IsConfig L A y₀ y₁ y z s := by
  refine exists_seq_entries (κ := κ) (fun k D x => L.ConjOver A (Sum.elim y₀ y₁)
    (Sum.elim (center y z k) x) ∧ L.ForkIndep (A ∪ range (center y z k)) (range x)
      (range y ∪ range z ∪ D)) fun k D _ => ?_
  have hc : L.ConjOver A y₀ (center y z k) := by
    rcases center_eq_or y z k with h | h <;> rwa [h]
  obtain ⟨x, σ, hσ, hx⟩ := hc.exists_sumElim y₁
  obtain ⟨τ, hτ, hτD⟩ := exists_fixes_forkIndep L (A ∪ range (center y z k)) (range x)
    (range y ∪ range z ∪ D)
  refine ⟨τ ∘ x, ⟨τ.comp σ, (hτ.mono subset_union_left).comp hσ, ?_⟩, by rwa [range_comp]⟩
  rw [Equiv.comp_comp, hx, Sum.comp_elim, Equiv.fixes_range_iff.1 (hτ.mono subset_union_right)]

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A] [IsSimpleIn L 𝕄]
  [SmallerThan κ α] in
omit κ in
/-- The members of a configuration belong to the class of their centre. -/
theorem rel (hs : IsConfig L A y₀ y₁ y z s) (hF : IsEquivOn L A y₀ F) (h₁ : F y₁ y₀) (k : ℕ) :
    F (s k) (center y z k) := by
  obtain ⟨σ, hσ, h⟩ := (hs k).1
  rw [Sum.comp_elim] at h
  have := hF.image h₁ hσ
  rwa [(Sum.elim_eq_iff.1 h).1, (Sum.elim_eq_iff.1 h).2] at this

omit [BigMonster L κ 𝕄] [RegularUncountable κ] [SmallerThan κ A] [IsSimpleIn L 𝕄]
  [SmallerThan κ α] in
/-- The members of a configuration are generic over their centre. -/
theorem forkRankGE (hs : IsConfig L A y₀ y₁ y z s) (h₁ : IsGenericCopy L κ A F m y₀ y₁) (k : ℕ) :
    L.ForkRankGE κ m (range (s k)) (A ∪ range (center y z k)) := by
  obtain ⟨σ, hσ, h⟩ := (hs k).1
  rw [Sum.comp_elim] at h
  have := h₁.forkRankGE.map σ
  rwa [image_union, hσ.image_eq, ← range_comp, ← range_comp, (Sum.elim_eq_iff.1 h).1,
    (Sum.elim_eq_iff.1 h).2] at this

/-- The members of a configuration are linked to their centre. -/
theorem linked (hs : IsConfig L A y₀ y₁ y z s) (hF : IsEquivOn L A y₀ F)
    (h₁ : IsGenericCopy L κ A F m y₀ y₁) (hC : ∀ v, F v y ∨ F v z → v ∈ C) (k : ℕ) :
    IsCloud.Linked L κ A m C (s k) (center y z k) := by
  refine linked_of_exists hF (fun v hv => hC v ?_) ?_
  · rcases center_eq_or y z k with h | h <;> rw [h] at hv <;> simp [hv]
  · obtain ⟨σ, hσ, h⟩ := (hs k).1
    rw [Sum.comp_elim] at h
    obtain ⟨v, hv, hvm, hL⟩ := h₁.link
    refine ⟨σ ∘ v, ?_, ?_, ?_⟩
    · have := hF.image hv hσ
      rwa [(Sum.elim_eq_iff.1 h).1] at this
    · have := hvm.map σ
      rwa [image_union, image_union, hσ.image_eq, ← range_comp, ← range_comp, ← range_comp,
        (Sum.elim_eq_iff.1 h).1, (Sum.elim_eq_iff.1 h).2] at this
    · have := hL.image_comp σ
      rwa [image_union, hσ.image_eq, ← range_comp, (Sum.elim_eq_iff.1 h).1,
        (Sum.elim_eq_iff.1 h).2] at this

/-- Let `w₀` be a member of one of the two classes that is generic over a set `W` that contains `y`,
`z` and the configuration, and let `M` be independent from `W` over `w₀`. Then the configuration is
independent over `M`. -/
theorem indepFam [SmallerThan κ M] [SmallerThan κ W] (hs : IsConfig L A y₀ y₁ y z s)
    (hF : IsEquivOn L A y₀ F) (h₁ : IsGenericCopy L κ A F m y₀ y₁)
    (hC : IsCloud L κ A m {x | F x y ∨ F x z}) (hy : L.ConjOver A y₀ y) (hz : L.ConjOver A y₀ z)
    (hyW : range y ⊆ W) (hzW : range z ⊆ W) (hsW : entries s univ ⊆ W) {w₀ : α → 𝕄}
    (hw₀ : F w₀ y ∨ F w₀ z) (hAM : A ⊆ M) (hw₀M : range w₀ ⊆ M)
    (hw₀W : L.ForkRankGE κ m (range w₀) (A ∪ W)) (hM : L.ForkIndep (A ∪ range w₀) M W) :
    L.IndepFam M fun k => range (s k) := by
  refine .of_forall_lt fun k => ?_
  rw [← entries_eq_biUnion]
  have hcC : F (center y z k) y ∨ F (center y z k) z := by
    rcases center_eq_or y z k with h | h <;> rw [h]
    · exact .inl (hF.refl hy)
    · exact .inr (hF.refl hz)
  have hcW : range (center y z k) ⊆ range y ∪ range z := by
    rcases center_eq_or y z k with h | h <;> rw [h]
    · exact subset_union_left
    · exact subset_union_right
  have hskW : range (s k) ⊆ W := by
    rintro _ ⟨i, rfl⟩
    exact hsW ⟨k, mem_univ k, i, rfl⟩
  have hsW' : entries s (Iio k) ⊆ W := by
    rintro _ ⟨j, -, i, rfl⟩
    exact hsW ⟨j, mem_univ j, i, rfl⟩
  have hcW' : range (center y z k) ⊆ W := hcW.trans (union_subset hyW hzW)
  have hsC : F (s k) y ∨ F (s k) z := hcC.imp (hF.trans (hs.rel hF (h₁.rel hF) k))
    (hF.trans (hs.rel hF (h₁.rel hF) k))
  have h₂ := hC.forkIndep hw₀ hw₀W hcC (hcW'.trans subset_union_right)
  have h₃ := (hs k).2
  -- so `s k` is generic over the other elements, and independent from them over `w₀`
  have h₄ : L.ForkIndep (A ∪ range (center y z k)) (range (s k))
      (entries s (Iio k) ∪ range w₀) := by
    indep only [h₂, h₃, hskW, hsW', hcW']
  have h₅ : L.ForkRankGE κ m (range (s k)) (A ∪ (entries s (Iio k) ∪ range w₀)) :=
    ((hs.forkRankGE h₁ k).of_forkIndep h₄).mono (union_subset_union_left _ subset_union_left)
  have h₆ := hC.forkIndep hsC h₅ hw₀ (subset_union_right.trans subset_union_right)
  indep only [h₆, hM, hskW, hsW', hAM, hw₀M]

/-- **Change of the configuration.** Let `s` be a configuration for `y` and `z`, and let `s'` be a
configuration for `y'` and `z`, where `y` and `y'` are linked. Let `x` be an element such that
`(x, s i)` belongs to the definable set `ψ` for all `i < 2N`. We assume that `x` is independent from
one of the first `N` pairs `(s (2j), s (2j + 1))`, over suitable models `M`. Then there is an
element `x'` such that `(x', s' i)` belongs to `ψ` for all `i < 2N`. -/
theorem exists_forall_mem [SmallerThan κ β] (hF : IsEquivOn L A y₀ F)
    (hm : IsClassRank L κ A F y₀ m) (h₁ : IsGenericCopy L κ A F m y₀ y₁)
    (hyz : Near L A F y z) (hz : L.ConjOver A y₀ z) (hyy' : Link L A F y y' ∨ Link L A F y' y)
    {ψ : Set (β ⊕ α → 𝕄)} (hψ : A.Definable L ψ) {N : ℕ} {x : β → 𝕄}
    (hN : ∀ M : Set 𝕄, SmallerThan κ M → IsModelSet L M → A ⊆ M →
      L.IndepFam M (fun k => range (s k)) →
        ∃ j < N, L.ForkIndep M (range x) (range (s (2 * j)) ∪ range (s (2 * j + 1))))
    (hs : IsConfig L A y₀ y₁ y z s) (hs' : IsConfig L A y₀ y₁ y' z s')
    (hx : ∀ i < 2 * N, Sum.elim x (s i) ∈ ψ) :
    ∃ x' : β → 𝕄, ∀ i < 2 * N, Sum.elim x' (s' i) ∈ ψ := by
  have hy'y : F y' y := hyy'.elim (fun h => h.rel hF) fun h => hF.symm (h.rel hF)
  have hy' := hF.conjOver hy'y
  have hy := hF.conjOver_right hy'y
  have hC := hyz.isCloud hF hm
  set C := {x | F x y ∨ F x z} with hCdef
  have hyC : y ∈ C := .inl (hF.refl hy)
  have hC' (v : α → 𝕄) (hv : F v y' ∨ F v z) : v ∈ C := hv.imp_left fun h => hF.trans h hy'y
  have hlink : IsCloud.Linked L κ A m C y y' := hyy'.elim
    (fun h => h.linked hF hm fun v hv => .inl hv)
    fun h => (h.linked hF hm fun v hv => hC' v (.inl hv)).symm
  -- a generic member `w₀` of the class of `y`, and a model `M` that contains it
  let W : Set 𝕄 := (range y ∪ range y' ∪ range z) ∪ (entries s univ ∪ entries s' univ ∪ range x)
  have hyW : range y ⊆ W := fun _ h => .inl (.inl (.inl h))
  have hy'W : range y' ⊆ W := fun _ h => .inl (.inl (.inr h))
  have hzW : range z ⊆ W := fun _ h => .inl (.inr h)
  have hsW : entries s univ ⊆ W := fun _ h => .inr (.inl (.inl h))
  have hs'W : entries s' univ ⊆ W := fun _ h => .inr (.inl (.inr h))
  have hxW : range x ⊆ W := fun _ h => .inr (.inr h)
  have hsW' (i : ℕ) : range (s i) ⊆ W := by
    rintro _ ⟨k, rfl⟩
    exact hsW ⟨i, mem_univ i, k, rfl⟩
  have hs'W' (i : ℕ) : range (s' i) ⊆ W := by
    rintro _ ⟨k, rfl⟩
    exact hs'W ⟨i, mem_univ i, k, rfl⟩
  have : SmallerThan κ W := inferInstance
  clear_value W
  obtain ⟨w₀, hw₀, hw₀W⟩ : ∃ w₀, F w₀ y ∧ L.ForkRankGE κ m (range w₀) (A ∪ W) := by
    obtain ⟨⟨v, hv, hvm⟩, -⟩ := hm.of_conjOver hF hy
    obtain ⟨σ, hσ, hσW⟩ := exists_fixes_forkIndep L (A ∪ range y) (range v) W
    refine ⟨σ ∘ v, hF.image_left hv (hσ.mono subset_union_left) (hσ.mono subset_union_right), ?_⟩
    rw [range_comp]
    exact ((hvm.image hσ).of_forkIndep hσW).mono (union_subset_union_left _ subset_union_left)
  obtain ⟨M, hM₁, hM₂, hAM, hM⟩ := exists_isModelSet_forkIndep L (A ∪ range w₀) W
  have hw₀M : range w₀ ⊆ M := subset_union_right.trans hAM
  replace hAM : A ⊆ M := subset_union_left.trans hAM
  have hfree := hC.free (.inl hw₀) hw₀M hyC hyW hw₀W hM
  have hfree' {t : Set 𝕄} [SmallerThan κ t] (ht : t ⊆ W) : IsCloud.Free L κ A m C M t :=
    hfree.mono hC hAM (.inl hw₀) hw₀M ht
  -- `x` is independent from one pair
  obtain ⟨j, hj, hxj⟩ := hN M hM₂ hM₁ hAM
    (hs.indepFam hF h₁ hC hy hz hyW hzW hsW (.inl hw₀) hAM hw₀M hw₀W hM)
  have hψA {x x' : β → 𝕄} {c c' : α → 𝕄} (h : L.ConjOver A (Sum.elim x c) (Sum.elim x' c'))
      (hx : Sum.elim x c ∈ ψ) : Sum.elim x' c' ∈ ψ := by
    obtain ⟨σ, hσ, h⟩ := h
    rw [← h]
    exact (hψ.equiv_comp_mem_iff σ hσ _).2 hx
  -- one step along a link
  have step {c c' : α → 𝕄} {x₁ : β → 𝕄} (hcc' : IsCloud.Linked L κ A m C c c')
      (hc : range c ⊆ W) (hc' : range c' ⊆ W) (h : L.ConjOver M x x₁ ∧
        L.ForkIndep M (range x₁) (range c) ∧ Sum.elim x₁ c ∈ ψ) :
      ∃ x₂ : β → 𝕄, L.ConjOver M x x₂ ∧ L.ForkIndep M (range x₂) (range c') ∧
        Sum.elim x₂ c' ∈ ψ := by
    obtain ⟨x₂, h₂, h₃, h₄⟩ := hC.exists_transfer hAM (.inl hw₀) hw₀M hcc'
      (hfree' (union_subset hc hc')) ((hfree' hxW).of_conjOver hC hAM (.inl hw₀) hw₀M h.1) h.2.1
    exact ⟨x₂, h.1.trans h₂, h₄, hψA h₃ h.2.2⟩
  -- we go from the members of this pair to all members of the other configuration
  have key (i : Fin (2 * N)) : ∃ x' : β → 𝕄, L.ConjOver M x x' ∧
      L.ForkIndep M (range x') (range (s' i)) ∧ Sum.elim x' (s' i) ∈ ψ := by
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (i : ℕ)
    · have h₂ := hs.linked hF h₁ (C := C) (fun _ h => h) (2 * j)
      have h₃ := (hs'.linked hF h₁ hC' (2 * k)).symm
      rw [center_even] at h₂ h₃
      obtain ⟨x₁, hx₁⟩ := step h₂ (hsW' _) hyW ⟨.refl M x, hxj.mono_right subset_union_left,
        hx _ (by omega)⟩
      obtain ⟨x₂, hx₂⟩ := step hlink hyW hy'W hx₁
      rw [hk]
      exact step h₃ hy'W (hs'W' _) hx₂
    · have h₂ := hs.linked hF h₁ (C := C) (fun _ h => h) (2 * j + 1)
      have h₃ := (hs'.linked hF h₁ hC' (2 * k + 1)).symm
      rw [center_odd] at h₂ h₃
      obtain ⟨x₁, hx₁⟩ := step h₂ (hsW' _) hzW ⟨.refl M x, hxj.mono_right subset_union_right,
        hx _ (by omega)⟩
      rw [hk]
      exact step h₃ hzW (hs'W' _) hx₁
  choose x' hx' using key
  have hnear' : Near L A F y' z := fun a b ha hb => by
    obtain ⟨⟨c, hc, hc'⟩, d⟩ := hyz a b (hF.trans ha hy'y) hb
    exact ⟨⟨c, hF.trans hc (hF.symm hy'y), hc'⟩, d⟩
  have hfam := hs'.indepFam hF h₁ (hnear'.isCloud hF hm) hy' hz hy'W hzW hs'W
    (.inl (hF.trans hw₀ (hF.symm hy'y))) hAM hw₀M hw₀W hM
  obtain ⟨x'', -, h₂, -⟩ := (hfam.comp_injective (Fin.val_injective (n := 2 * N))).exists_conjOver
    (x₀ := x) (x := x') (fun i => (hx' i).1) fun i => (hx' i).2.1
  refine ⟨x'', fun i hi => ?_⟩
  obtain ⟨σ, hσ, hσx⟩ := h₂ ⟨i, hi⟩
  refine hψA ⟨σ, hσ.mono (hAM.trans subset_union_left), ?_⟩ (hx' ⟨i, hi⟩).2.2
  rw [Sum.comp_elim, hσx, Equiv.fixes_range_iff.1 (hσ.mono subset_union_right)]

end IsConfig

end P0112
