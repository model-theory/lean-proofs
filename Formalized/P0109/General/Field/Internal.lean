module

public import Formalized.P0109.General.Field.Coding
public import Formalized.P0109.General.Field.Splitting
import Formalized.P0109.General.Field.Translates
import Mathlib.Tactic.Group

/-!
# A factor with coordinates in the field

Let `π : G → S` be a definable homomorphism from a definable group without proper definable
subgroups of finite index onto an interpretable group whose centre is trivial, and let `U` be a
definable subset of `M` such that there is a definable injective map from `U` to `S` that can be
lifted to `G`. Then `S` is a direct product of definable subgroups `S₁ ≠ 1` and `S₂` such that the
elements of `S₁` are given by tuples of elements of `U` (`exists_internal_factor`). In the file
`Main` the set `U` is the universe of the definable field.

The subgroups come from the two kinds of coordinates of `G` (`IsSplitting`). Let `ψ x` be the
elements of `S₁` that belong to the coordinates of the first kind. An element `g` of `S₁` is
determined by the set of all `(x, y, x', y')` with `g * (ψ x * (ψ y)⁻¹) * g⁻¹ = ψ x' * (ψ y')⁻¹`,
because an element that commutes with a set of full dimension is central (`mem_center_of_commute`,
`IsSplitting.eq_of_forall_conj`). This is a definable family of subsets of a power of `U`, so it has
parameters in `U` (`exists_parameters`, `isInternal_of_injOn`). For this reason no derivatives are
necessary.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

/-! ### Two subgroups that commute with each other -/

/-- If the elements `a` lie in `S₁` and the elements `s` in `S₂`, then the quotient of two products
`a * s` is the product of the quotients. -/
theorem mul_mul_mul_inv_eq_of_commute {S : Type*} [Group S] {S₁ S₂ : Subgroup S}
    (hcomm : ∀ x ∈ S₁, ∀ y ∈ S₂, Commute x y) {a a' s s' : S} (ha' : a' ∈ S₁) (hs : s ∈ S₂)
    (hs' : s' ∈ S₂) : a * s * (a' * s')⁻¹ = a * a'⁻¹ * (s * s'⁻¹) := by
  have h := (hcomm _ (S₁.inv_mem ha') _ (S₂.mul_mem hs (S₂.inv_mem hs'))).eq
  calc a * s * (a' * s')⁻¹ = a * (s * s'⁻¹ * a'⁻¹) := by group
    _ = a * a'⁻¹ * (s * s'⁻¹) := by rw [← h, mul_assoc]

/-- Let `S₁` and `S₂` be subgroups that commute with each other and meet only in `1`. If elements
`a * s` and `a' * s'` with `a, a' ∈ S₁` and `s, s' ∈ S₂` are conjugated by an element `g` of `S₁`,
then `a` and `a'` are conjugated by `g`. -/
theorem conj_eq_of_conj_mul_eq {S : Type*} [Group S] {S₁ S₂ : Subgroup S}
    (hcomm : ∀ x ∈ S₁, ∀ y ∈ S₂, Commute x y) (hbot : ∀ x ∈ S₁, x ∈ S₂ → x = 1) {g a a' s s' : S}
    (hg : g ∈ S₁) (ha : a ∈ S₁) (ha' : a' ∈ S₁) (hs : s ∈ S₂) (hs' : s' ∈ S₂)
    (h : g * (a * s) * g⁻¹ = a' * s') : g * a * g⁻¹ = a' := by
  have h₁ : g * a * g⁻¹ * s = a' * s' := by
    rw [← h, mul_assoc (g * a), (hcomm _ (S₁.inv_mem hg) s hs).eq]
    group
  have h₂ : a'⁻¹ * (g * a * g⁻¹) = s' * s⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h₁, mul_inv_cancel_right]
  exact (inv_mul_eq_one.1 (hbot _ (S₁.mul_mem (S₁.inv_mem ha') (S₁.mul_mem (S₁.mul_mem hg ha)
    (S₁.inv_mem hg))) (h₂ ▸ S₂.mul_mem hs' (S₂.inv_mem hs)))).symm

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {G : Type w} [Group G] [PlotSpace L M G] [IsSort L M G] [HasCoordinates L M G]
  [DefinableMul L M G] {S : Type w} [Group S] [PlotSpace L M S] [IsSort L M S]
  [DefinableMul L M S] {U : Set M}

/-! ### Elements that are determined by their action on a set of full dimension -/

/-- Let `G` be a definable group without proper definable subgroups of finite index, and let `π` be
a definable homomorphism from `G` onto `S`. If an element of `S` commutes with the image of a set of
full dimension, then it lies in the centre of `S`. -/
theorem mem_center_of_commute
    (hc : ∀ H : Subgroup G, L.IsDefinableSetOver (univ : Set M) (H : Set G) → H.index ≠ 0 → H = ⊤)
    {π : G →* S} (hπ : L.DefinableOver (univ : Set M) π) (hsurj : Function.Surjective π)
    {A : Set G} (hA : L.dimension M A = L.dimension M (univ : Set G)) {h : S}
    (hcomm : ∀ x ∈ A, Commute h (π x)) : h ∈ Subgroup.center S := by
  let H : Subgroup G := (Subgroup.centralizer {h}).comap π
  have hmem (x : G) : x ∈ H ↔ h * π x = π x * h := by
    rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
    exact eq_comm
  have hH : L.IsDefinableSetOver (univ : Set M) (H : Set G) := by
    refine (congrArg _ (funext fun x => propext (hmem x).symm)).mp
      (?_ : L.DefinableOver (univ : Set M) fun x : G => h * π x = π x * h)
    exact .eq_sort (.mul_group (.const_sort _) hπ) (.mul_group hπ (.const_sort _))
  have hd : L.dimension M (H : Set G) = L.dimension M (univ : Set G) :=
    (dimension_mono (subset_univ _)).antisymm
      (hA ▸ dimension_mono fun x hx => (hmem x).2 (hcomm x hx).eq)
  obtain ⟨k, hk⟩ := exists_index_le L M G
  have htop := hc H hH (hk H hH hd).1
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨x, rfl⟩ := hsurj g
  exact ((hmem x).1 (htop ▸ Subgroup.mem_top x)).symm

/-- Let `ψ x = π (p x)`, for `x` in a box, be the elements of `S₁` that belong to the coordinates of
the first kind. An element `g` of `S₁` is determined by the relation
`g * (ψ x₁ * (ψ x₂)⁻¹) * g⁻¹ = ψ x₃ * (ψ x₄)⁻¹` between the points `x₁`, `x₂`, `x₃`, `x₄` of the
box. -/
theorem IsSplitting.eq_of_forall_conj {d₁ d₂ : ℕ} {a₁ b₁ : Fin d₁ → M} {a₂ b₂ : Fin d₂ → M}
    {p : (Fin d₁ → M) → G} {r : (Fin d₂ → M) → G} (h : IsSplitting L U a₁ b₁ a₂ b₂ p r)
    (hc : ∀ H : Subgroup G, L.IsDefinableSetOver (univ : Set M) (H : Set G) → H.index ≠ 0 → H = ⊤)
    {π : G →* S} (hπ : L.DefinableOver (univ : Set M) π) (hsurj : Function.Surjective π)
    (hS : Subgroup.center S = ⊥) {S₁ S₂ : Subgroup S}
    (hcomm : ∀ x ∈ S₁, ∀ y ∈ S₂, Commute x y) (hsup : S₁ ⊔ S₂ = ⊤)
    (hp : ∀ x ∈ box a₁ b₁, π (p x) ∈ S₁) (hr : ∀ y ∈ box a₂ b₂, π (r y) ∈ S₂) {g g' : S}
    (hg : g ∈ S₁) (hg' : g' ∈ S₁) (heq : ∀ x₁ ∈ box a₁ b₁, ∀ x₂ ∈ box a₁ b₁, ∀ x₃ ∈ box a₁ b₁,
      ∀ x₄ ∈ box a₁ b₁, g * (π (p x₁) * (π (p x₂))⁻¹) * g⁻¹ = π (p x₃) * (π (p x₄))⁻¹ →
        g' * (π (p x₁) * (π (p x₂))⁻¹) * g'⁻¹ = π (p x₃) * (π (p x₄))⁻¹) : g = g' := by
  -- The subgroups `S₁` and `S₂` meet only in `1`.
  have hbot : ∀ x ∈ S₁, x ∈ S₂ → x = 1 := by
    intro x hx hx'
    have h₁ : S₁ ⊔ S₂ ≤ Subgroup.centralizer {x} :=
      sup_le (fun y hy => Subgroup.mem_centralizer_singleton_iff.2 (hcomm y hy x hx').eq)
        fun y hy => Subgroup.mem_centralizer_singleton_iff.2 (hcomm x hx y hy).symm.eq
    rw [← Subgroup.mem_bot, ← hS, Subgroup.mem_center_iff]
    exact fun y => Subgroup.mem_centralizer_singleton_iff.1 (h₁ (hsup ▸ Subgroup.mem_top y))
  obtain ⟨k, rfl⟩ := hsurj g
  -- The set `E` of all products `p x * r y` has full dimension. So for some `w` the set `Z` of all
  -- `z` with `k * c z * w ∈ E` has full dimension.
  let c (z : (Fin d₁ → M) × (Fin d₂ → M)) : G := p z.1 * r z.2
  have hcd : L.DefinableOver (univ : Set M) c := h.definableOver_mul
  have hB : L.IsDefinableSetOver (univ : Set M) (box a₁ b₁ ×ˢ box a₂ b₂) :=
    isDefinableSetOver_box.prod isDefinableSetOver_box
  have hBd : L.dimension M (box a₁ b₁ ×ˢ box a₂ b₂) = L.dimension M (univ : Set G) := by
    rw [dimension_box_prod h.lt₁ h.lt₂, h.dimension_eq]
  obtain ⟨w, hw⟩ := exists_dimension_translate_eq h.isDefinableSetOver_image h.dimension_image hB
    (u := fun z => k * c z) (v := fun _ => 1) (.mul_group (.const_sort k) hcd) (.const_sort 1)
  simp only [mul_one] at hw
  set Z := {z | z ∈ box a₁ b₁ ×ˢ box a₂ b₂ ∧ k * c z * w ∈ c '' (box a₁ b₁ ×ˢ box a₂ b₂)}
  have hZ : L.IsDefinableSetOver (univ : Set M) Z :=
    .and hB (h.isDefinableSetOver_image.comp (.mul_group (.mul_group (.const_sort k) hcd)
      (.const_sort w)))
  obtain ⟨z₀, hz₀⟩ : Z.Nonempty := by
    rw [← ne_empty_iff_nonempty, Ne, ← dimension_eq_bot_iff (L := L) (M := M), hw, hBd,
      dimension_eq_bot_iff]
    exact univ_nonempty.ne_empty
  -- For `z ∈ Z` the element `g'⁻¹ * g` commutes with the image of `c z * (c z₀)⁻¹`.
  have hA : L.dimension M ((fun z => c z * (c z₀)⁻¹) '' Z) = L.dimension M (univ : Set G) := by
    rw [dimension_image_of_injOn (.mul_group hcd (.const_sort _)) hZ, hw, hBd]
    exact fun z hz z' hz' h' => h.injOn hz.1 hz'.1 (mul_right_cancel h')
  have hcen := mem_center_of_commute hc hπ hsurj hA (h := g'⁻¹ * π k) ?_
  · rw [hS, Subgroup.mem_bot] at hcen
    exact (inv_mul_eq_one.1 hcen).symm
  rintro _ ⟨z, hz, rfl⟩
  have hprod {z z' : (Fin d₁ → M) × (Fin d₂ → M)} (hz : z ∈ box a₁ b₁ ×ˢ box a₂ b₂)
      (hz' : z' ∈ box a₁ b₁ ×ˢ box a₂ b₂) : π (c z * (c z')⁻¹) =
        π (p z.1) * (π (p z'.1))⁻¹ * (π (r z.2) * (π (r z'.2))⁻¹) := by
    rw [← mul_mul_mul_inv_eq_of_commute hcomm (hp _ hz'.1) (hr _ hz.2) (hr _ hz'.2), ← map_mul,
      ← map_mul, ← map_inv, ← map_mul]
  obtain ⟨z₁, hz₁, h₁⟩ := hz.2
  obtain ⟨z₂, hz₂, h₂⟩ := hz₀.2
  have hs {z z' : (Fin d₁ → M) × (Fin d₂ → M)} (hz : z ∈ box a₁ b₁ ×ˢ box a₂ b₂)
      (hz' : z' ∈ box a₁ b₁ ×ˢ box a₂ b₂) : π (p z.1) * (π (p z'.1))⁻¹ ∈ S₁ ∧
        π (r z.2) * (π (r z'.2))⁻¹ ∈ S₂ :=
    ⟨S₁.mul_mem (hp _ hz.1) (S₁.inv_mem (hp _ hz'.1)),
      S₂.mul_mem (hr _ hz.2) (S₂.inv_mem (hr _ hz'.2))⟩
  have h₃ : π k * π (c z * (c z₀)⁻¹) * (π k)⁻¹ = π (c z₁ * (c z₂)⁻¹) := by
    rw [h₁, h₂, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg π (by group)
  rw [hprod hz.1 hz₀.1, hprod hz₁ hz₂] at h₃
  have h₄ := conj_eq_of_conj_mul_eq hcomm hbot hg (hs hz.1 hz₀.1).1 (hs hz₁ hz₂).1
    (hs hz.1 hz₀.1).2 (hs hz₁ hz₂).2 h₃
  have h₅ := (heq _ hz.1.1 _ hz₀.1.1 _ hz₁.1 _ hz₂.1 h₄).trans h₄.symm
  rw [hprod hz.1 hz₀.1]
  refine .mul_right ?_ (hcomm _ (S₁.mul_mem (S₁.inv_mem hg') hg) _ (hs hz.1 hz₀.1).2)
  set e := π (p z.1) * (π (p z₀.1))⁻¹
  calc g'⁻¹ * π k * e = g'⁻¹ * (π k * e * (π k)⁻¹) * π k := by group
    _ = e * (g'⁻¹ * π k) := by
      rw [← h₅]
      group

/-! ### The elements of the factor as tuples -/

variable (L) in
/-- The elements of the set `A` are given by tuples of elements of `U`: there is a definable map
from a definable subset of a power of `U` onto `A`. -/
def IsInternal (U : Set M) (A : Set S) : Prop :=
  ∃ (m : ℕ) (T : Set (Fin m → M)) (τ : (Fin m → M) → S), L.IsDefinableSetOver (univ : Set M) T ∧
    (∀ x ∈ T, ∀ i, x i ∈ U) ∧ L.DefinableOver (univ : Set M) τ ∧ τ '' T = A

omit [Nonempty M] [DefinableMul L M S] in
/-- If the elements of a definable set `A` are determined by the members of a definable family of
subsets of a power of `U`, then `A` is internal to `U`. -/
theorem isInternal_of_injOn (hU : L.IsDefinableSetOver (univ : Set M) U) (hinf : U.Infinite)
    {A : Set S} (hA : L.IsDefinableSetOver (univ : Set M) A) {ι : Type} [Finite ι]
    {X : S → Set (ι → M)} (hX : L.DefinableOver (univ : Set M) X)
    (hXU : ∀ g, ∀ w ∈ X g, ∀ i, w i ∈ U) (hinj : InjOn X A) : IsInternal L U A := by
  classical
  obtain ⟨m, Y, hY, hXY⟩ := exists_parameters hU hinf hX hXU
  let τ (t : Fin m → M) : S := if h : ∃ g ∈ A, X g = Y t then h.choose else 1
  have hτ {t : Fin m → M} {g : S} (hg : g ∈ A) (hgt : X g = Y t) : τ t = g := by
    have h : ∃ g ∈ A, X g = Y t := ⟨g, hg, hgt⟩
    have h₁ : τ t = h.choose := dite_eq_left h
    rw [h₁]
    exact hinj h.choose_spec.1 hg (h.choose_spec.2.trans hgt.symm)
  have hrel : L.DefinableOver (univ : Set M) fun q : (Fin m → M) × S =>
      q.2 ∈ A ∧ X q.2 = Y q.1 := by
    simp only [Set.ext_iff]
    exact .and (hA.comp .snd) (.forall_tuple (.iff ((hX.comp (.comp .snd .fst)).mem .snd)
      ((hY.comp (.comp .fst .fst)).mem .snd)))
  refine ⟨m, {t | (∀ i, t i ∈ U) ∧ ∃ g, g ∈ A ∧ X g = Y t}, τ, ?_, fun t ht => ht.1, ?_, ?_⟩
  · exact .and (.forall_finite fun i => hU.comp (.apply i)) (.exists_sort hrel)
  · refine .of_graph_sort ((congrArg _ (funext fun q => propext ?_)).mp
      (?_ : L.DefinableOver (univ : Set M) fun q : (Fin m → M) × S => (q.2 ∈ A ∧ X q.2 = Y q.1) ∨
        (¬ (∃ g, g ∈ A ∧ X g = Y q.1) ∧ 1 = q.2)))
    · constructor
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
        · exact hτ h h'
        · exact (dite_eq_right h).trans h'
      · intro h
        by_cases h' : ∃ g, g ∈ A ∧ X g = Y q.1
        · obtain ⟨g, hg, hgq⟩ := h'
          rw [← h, hτ hg hgq]
          exact .inl ⟨hg, hgq⟩
        · exact .inr ⟨h', (dite_eq_right h').symm.trans h⟩
    · exact .or hrel (.and (.not (.exists_sort (hrel.comp
        (g := fun q : ((Fin m → M) × S) × S => (q.1.1, q.2)) (by fun_prop))))
          (.eq_sort (.const_sort 1) .snd))
  · ext g
    constructor
    · rintro ⟨t, ⟨-, g', hg', h⟩, rfl⟩
      rwa [hτ hg' h]
    · intro hg
      obtain ⟨t, ht, h⟩ := hXY g
      exact ⟨t, ⟨ht, g, hg, h⟩, hτ hg h⟩

/-- **The factor that belongs to the coordinates of the first kind is internal to `U`.** -/
theorem IsSplitting.isInternal {d₁ d₂ : ℕ} {a₁ b₁ : Fin d₁ → M} {a₂ b₂ : Fin d₂ → M}
    {p : (Fin d₁ → M) → G} {r : (Fin d₂ → M) → G} (h : IsSplitting L U a₁ b₁ a₂ b₂ p r)
    (hc : ∀ H : Subgroup G, L.IsDefinableSetOver (univ : Set M) (H : Set G) → H.index ≠ 0 → H = ⊤)
    (hU : L.IsDefinableSetOver (univ : Set M) U) (hinf : U.Infinite) {π : G →* S}
    (hπ : L.DefinableOver (univ : Set M) π) (hsurj : Function.Surjective π)
    (hS : Subgroup.center S = ⊥) {S₁ S₂ : Subgroup S}
    (h₁ : L.IsDefinableSetOver (univ : Set M) (S₁ : Set S))
    (hcomm : ∀ x ∈ S₁, ∀ y ∈ S₂, Commute x y) (hsup : S₁ ⊔ S₂ = ⊤)
    (hp : ∀ x ∈ box a₁ b₁, π (p x) ∈ S₁) (hr : ∀ y ∈ box a₂ b₂, π (r y) ∈ S₂) :
    IsInternal L U (S₁ : Set S) := by
  choose f hf hinj hmaps using h.isLike
  -- The set `X g` contains the points `x` of the fourth power of the box such that `g` conjugates
  -- `ψ (x 0) * (ψ (x 1))⁻¹` to `ψ (x 2) * (ψ (x 3))⁻¹`. The box is embedded into a power of `U`.
  let X (g : S) : Set (Fin 4 × Fin d₁ → M) := {w | ∃ x : Fin 4 → Fin d₁ → M,
    (∀ j, x j ∈ box a₁ b₁) ∧ (∀ q, w q = f q.2 (x q.1 q.2)) ∧
      g * (π (p (x 0)) * (π (p (x 1)))⁻¹) * g⁻¹ = π (p (x 2)) * (π (p (x 3)))⁻¹}
  refine isInternal_of_injOn hU hinf h₁ (X := X) (.ofPred (.exists_sort (.and
    (.forall_finite fun j => ?_) (.and (.forall_finite fun q => ?_) ?_)))) ?_ ?_
  · exact isDefinableSetOver_box.comp (.comp (.apply j) .snd)
  · exact .eq (.comp (.apply q) (.comp .snd .fst))
      ((hf q.2).comp (.comp (.apply q.2) (.comp (.apply q.1) .snd)))
  · have hj (j : Fin 4) : L.DefinableOver (univ : Set M) fun q :
        (S × (Fin 4 × Fin d₁ → M)) × (Fin 4 → Fin d₁ → M) => π (p (q.2 j)) :=
      hπ.comp (h.definable₁.comp (.comp (.apply j) .snd))
    have hg : L.DefinableOver (univ : Set M) fun q :
        (S × (Fin 4 × Fin d₁ → M)) × (Fin 4 → Fin d₁ → M) => q.1.1 := .comp .fst .fst
    exact .eq_sort (.mul_group (.mul_group hg (.mul_group (hj 0) (.inv_group (hj 1))))
      (.inv_group hg)) (.mul_group (hj 2) (.inv_group (hj 3)))
  · rintro g w ⟨x, hx, hw, -⟩ q
    rw [hw]
    exact hmaps q.2 (hx q.1 q.2)
  · intro g hg g' hg' hgg'
    refine h.eq_of_forall_conj hc hπ hsurj hS hcomm hsup hp hr hg hg'
      fun x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ heq => ?_
    have hx' (j : Fin 4) : (![x₁, x₂, x₃, x₄] : Fin 4 → Fin d₁ → M) j ∈ box a₁ b₁ := by
      fin_cases j <;> assumption
    have hmem : (fun q : Fin 4 × Fin d₁ => f q.2 (![x₁, x₂, x₃, x₄] q.1 q.2)) ∈ X g :=
      ⟨![x₁, x₂, x₃, x₄], hx', fun q => rfl, heq⟩
    rw [hgg'] at hmem
    obtain ⟨x, hx, hw, heq'⟩ := hmem
    obtain rfl : x = ![x₁, x₂, x₃, x₄] :=
      funext fun j => funext fun i => hinj i (hx j i) (hx' j i) (hw (j, i)).symm
    exact heq'

/-- **A factor with coordinates in `U`.** -/
theorem exists_internal_factor
    (hc : ∀ H : Subgroup G, L.IsDefinableSetOver (univ : Set M) (H : Set G) → H.index ≠ 0 → H = ⊤)
    (hU : L.IsDefinableSetOver (univ : Set M) U) (hinf : U.Infinite) {π : G →* S}
    (hπ : L.DefinableOver (univ : Set M) π) (hsurj : Function.Surjective π)
    (hS : Subgroup.center S = ⊥) {a : M → G} (ha : L.DefinableOver (univ : Set M) a)
    (hinj : InjOn (fun t => π (a t)) U) :
    ∃ S₁ S₂ : Subgroup S, L.IsDefinableSetOver (univ : Set M) (S₁ : Set S) ∧
      L.IsDefinableSetOver (univ : Set M) (S₂ : Set S) ∧ (∀ x ∈ S₁, ∀ y ∈ S₂, Commute x y) ∧
        S₁ ⊔ S₂ = ⊤ ∧ S₁ ≠ ⊥ ∧ IsInternal L U (S₁ : Set S) := by
  obtain ⟨d₁, d₂, a₁, b₁, a₂, b₂, p, r, h⟩ := exists_isSplitting L G U
  obtain ⟨G₁, G₂, hG₁, hG₂, hcomm, hsup, hp, hr⟩ := h.exists_subgroups hc
  have hmap : ∀ {H : Subgroup G}, L.IsDefinableSetOver (univ : Set M) (H : Set G) →
      L.IsDefinableSetOver (univ : Set M) (H.map π : Set S) := fun hH =>
    .exists_sort (.and (hH.comp .snd) (.eq_sort (hπ.comp .snd) .fst))
  have hcomm' : ∀ x ∈ G₁.map π, ∀ y ∈ G₂.map π, Commute x y := by
    rintro - ⟨x, hx, rfl⟩ - ⟨y, hy, rfl⟩
    exact (hcomm x hx y hy).map π
  have hsup' : G₁.map π ⊔ G₂.map π = ⊤ := by
    rw [← Subgroup.map_sup, hsup, Subgroup.map_top_of_surjective π hsurj]
  have hp' : ∀ x ∈ box a₁ b₁, π (p x) ∈ G₁.map π := fun x hx =>
    Subgroup.mem_map_of_mem π (hp x hx)
  refine ⟨G₁.map π, G₂.map π, hmap hG₁, hmap hG₂, hcomm', hsup', fun hbot => ?_,
    h.isInternal hc hU hinf hπ hsurj hS (hmap hG₁) hcomm' hsup' hp' fun y hy =>
      Subgroup.mem_map_of_mem π (hr y hy)⟩
  obtain ⟨t, ht, t', ht', hne, x, hx, x', hx', heq⟩ := h.exists_mul_inv_eq hU hinf ha
  have h₁ : ∀ x ∈ box a₁ b₁, π (p x) = 1 := fun x hx => by
    have h₂ := hp' x hx
    rwa [hbot, Subgroup.mem_bot] at h₂
  refine hne (hinj ht ht' ?_)
  have h₂ := congrArg π heq
  rw [map_mul, map_mul, map_inv, map_inv, h₁ x hx, h₁ x' hx', inv_one, mul_one] at h₂
  exact mul_inv_eq_one.1 h₂

end P0109.General
