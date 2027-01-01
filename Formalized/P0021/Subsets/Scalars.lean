module

public import Formalized.P0021.Subsets.Correspondences
public import Formalized.P0021.Subsets.ScalarGroup
import Formalized.P0021.Planes

/-!
# Correspondences that are given by scalars near the unit element

Let `V` be the strongly minimal group that is interpretable in `M` and contains the open unit ball
of `K` by the homomorphism `γ` (`P0021.ScalarGroup`). A correspondence of `V`, that is, a subgroup
`H` of `V × V`, *represents* the scalar `l : K` if it contains the pairs `(γ t, γ (l * t))` for all
`t` near `0` (`ScalarGroup.Rep`).

* `ScalarGroup.Rep.unique`: a finite correspondence represents at most one scalar.
* `ScalarGroup.Rep.mul`, `ScalarGroup.Rep.div`, `ScalarGroup.Rep.comp`, `ScalarGroup.Rep.quot`: the
  operations for correspondences represent the operations for scalars.
* `ScalarGroup.exists_near`: every finite correspondence that is definable in `K` has a value `γ t`
  with `t` near `0` at all elements `γ s` with `s` near `0`. Here we use that `V` has no pattern
  with two rows. Otherwise the products of the values of the correspondence and the elements `γ z`
  for `z` near `0` would give such a pattern.
* `ScalarGroup.same_iff`: two definable finite correspondences that represent scalars represent the
  same scalar if and only if they have a common value at every element.
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language TauCeti P0021.Correspondence

universe u u' v' w'

namespace P0021

/-! ### Small neighbourhoods of zero -/

section Radii

variable {K : Type u} [Field K] [ValuedField K]

/-- If `t` is small enough, then `a * t` is small. -/
theorem exists_radius_mul (a : K) {δ : Γ K} (hδ : δ ≠ 0) :
    ∃ δ' : Γ K, δ' ≠ 0 ∧ ∀ t, v t < δ' → v (a * t) < δ := by
  by_cases ha : a = 0
  · exact ⟨1, one_ne_zero, fun t _ => by simpa [ha] using pos_iff_ne_zero.2 hδ⟩
  · refine ⟨δ * (v a)⁻¹, mul_ne_zero hδ (inv_ne_zero (v_ne_zero ha)), fun t ht => ?_⟩
    rw [map_mul, mul_comm]
    rwa [← div_eq_mul_inv, lt_div_iff₀ (v_pos ha)] at ht

/-- There are arbitrarily small elements that are not zero. -/
theorem exists_ne_zero_v_lt [IsAlgClosed K] {δ : Γ K} (hδ : δ ≠ 0) : ∃ t : K, t ≠ 0 ∧ v t < δ := by
  obtain ⟨t, ht, ht'⟩ := ((infinite_ball (0 : K) hδ).sdiff (finite_singleton 0)).nonempty
  exact ⟨t, ht', by simpa using ht⟩

end Radii

variable {K : Type u} [Field K] [ValuedField K] {L' : Language.{u', v'}} {M : Type w'}
  [L'.Structure M] [PlotSpace valLang K M]

namespace ScalarGroup

variable (S : ScalarGroup K L' M)

/-! ### The group as a sort -/

noncomputable instance : PlotSpace L' M S.V := S.sort.plotSpace

noncomputable instance : PlotSpace valLang K S.V := S.sortK.plotSpace

instance : IsSort L' M S.V := S.sort.isSort'

instance : IsSort valLang K S.V := S.sortK.isSort

instance : CommonSort K L' M S.V :=
  ⟨S.sort.n, S.sort.proj, S.sort.surjective, S.sort.definableOver_proj subset_rfl, S.def_proj⟩

instance : Infinite S.V := S.stronglyMinimal.1

variable {S} {X : Type*}

@[fun_prop]
theorem definable_mul' [PlotSpace L' M X] {f g : X → S.V}
    (hf : L'.DefinableOver (univ : Set M) f) (hg : L'.DefinableOver (univ : Set M) g) :
    L'.DefinableOver (univ : Set M) fun x => f x * g x :=
  DefinableOver.comp (f := fun p : S.V × S.V => p.1 * p.2) S.definable_mul (hf.prodMk hg)

@[fun_prop]
theorem definable_inv' [PlotSpace L' M X] {f : X → S.V}
    (hf : L'.DefinableOver (univ : Set M) f) :
    L'.DefinableOver (univ : Set M) fun x => (f x)⁻¹ :=
  DefinableOver.comp (f := fun g : S.V => g⁻¹) S.definable_inv hf

@[fun_prop]
theorem def_γ' [PlotSpace valLang K X] {f : X → K} (hf : Def[K] f) :
    Def[K] fun x => S.γ (f x) :=
  DefinableOver.comp (f := S.γ) S.def_γ hf

/-- The multiplication of the group is definable in `K`. -/
theorem def_mul' [IsInduced K L' M] [IsSort valLang K M] [PlotSpace valLang K X] {f g : X → S.V}
    (hf : Def[K] f) (hg : Def[K] g) : Def[K] fun x => f x * g x :=
  DefinableOver.comp (f := fun p : S.V × S.V => p.1 * p.2)
    (def_map_of_definable (L' := L') S.definable_mul) (hf.prodMk hg)

/-! ### Rules for the homomorphism -/

variable {s t l l' : K} {H H' : Subgroup (S.V × S.V)}

theorem γ_zero : S.γ 0 = 1 := by
  have h := S.γ_add 0 0 (by simp) (by simp)
  rwa [add_zero, left_eq_mul] at h

theorem γ_neg (ht : v t < 1) : S.γ (-t) = (S.γ t)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← S.γ_add _ _ (by rwa [Valuation.map_neg]) ht, neg_add_cancel, γ_zero]

theorem γ_sub (hs : v s < 1) (ht : v t < 1) : S.γ (s - t) = S.γ s * (S.γ t)⁻¹ := by
  rw [sub_eq_add_neg, S.γ_add _ _ hs (by rwa [Valuation.map_neg]), γ_neg ht]

variable (S) in
/-- Near `0` a finite set of elements of the group contains at most the value of `γ` at `0`. -/
theorem exists_radius_finite {T : Set S.V} (hT : T.Finite) :
    ∃ δ : Γ K, δ ≠ 0 ∧ δ ≤ 1 ∧ ∀ t, v t < δ → S.γ t ∈ T → t = 0 := by
  have h : {t | v t < 1 ∧ S.γ t ∈ T}.Finite :=
    Set.Finite.of_finite_image (hT.subset (by rintro _ ⟨x, hx, rfl⟩; exact hx.2))
      (S.injOn_γ.mono fun x hx => hx.1)
  obtain ⟨δ, hδ, hle⟩ := exists_ne_zero_forall_le (K := K)
    (s := insert 1 (v '' ({t | v t < 1 ∧ S.γ t ∈ T} \ {0})))
    (((h.subset sdiff_subset).image _).insert 1) (by
      rintro γ (rfl | ⟨t, ht, rfl⟩)
      · exact one_ne_zero
      · exact v_ne_zero ht.2)
  refine ⟨δ, hδ, hle 1 (mem_insert _ _), fun t ht hT => ?_⟩
  by_contra hne
  exact (hle (v t) (mem_insert_of_mem _ ⟨t, ⟨⟨ht.trans_le (hle 1 (mem_insert _ _)), hT⟩, hne⟩,
    rfl⟩)).not_gt ht

/-! ### Correspondences that represent a scalar -/

variable (S) in
/-- The correspondence `H` represents the scalar `l`: it contains the pairs `(γ t, γ (l * t))` for
all `t` near `0`. -/
def Rep (H : Subgroup (S.V × S.V)) (l : K) : Prop :=
  ∃ δ : Γ K, δ ≠ 0 ∧ ∀ t, v t < δ → (S.γ t, S.γ (l * t)) ∈ H

/-- For a finite correspondence, a value near `1` is determined by the argument. -/
theorem exists_radius_unique (h : IsFinite H) : ∃ δ : Γ K, δ ≠ 0 ∧ δ ≤ 1 ∧ ∀ (x : S.V) (s t : K),
    v s < δ → v t < δ → (x, S.γ s) ∈ H → (x, S.γ t) ∈ H → s = t := by
  obtain ⟨δ, hδ, hδ₁, hδ'⟩ := S.exists_radius_finite h.finite_one
  refine ⟨δ, hδ, hδ₁, fun x s t hs ht h₁ h₂ => sub_eq_zero.1 (hδ' _ (v.map_sub_lt hs ht) ?_)⟩
  rw [mem_ofPred_eq, γ_sub (hs.trans_le hδ₁) (ht.trans_le hδ₁)]
  simpa using H.mul_mem h₁ (H.inv_mem h₂)

/-- A finite correspondence represents at most one scalar. -/
theorem Rep.unique [IsAlgClosed K] (h : IsFinite H) (hl : S.Rep H l) (hl' : S.Rep H l') :
    l = l' := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := hl
  obtain ⟨δ₂, hδ₂, h₂⟩ := hl'
  obtain ⟨δ, hδ, -, hδ'⟩ := exists_radius_unique h
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_radius_mul l hδ
  obtain ⟨δ₄, hδ₄, h₄⟩ := exists_radius_mul l' hδ
  obtain ⟨t, ht₀, ht⟩ := exists_ne_zero_v_lt (K := K) (δ := min (min δ₁ δ₂) (min δ₃ δ₄))
    (by simp [min_eq_iff, *])
  simp only [lt_min_iff] at ht
  exact mul_right_cancel₀ ht₀
    (hδ' _ _ _ (h₃ t ht.2.1) (h₄ t ht.2.2) (h₁ t ht.1.1) (h₂ t ht.1.2))

/-- A correspondence that contains a correspondence that represents `l` represents `l`. -/
theorem Rep.mono (hl : S.Rep H l) (hle : H ≤ H') : S.Rep H' l :=
  let ⟨δ, hδ, h⟩ := hl
  ⟨δ, hδ, fun t ht => hle (h t ht)⟩

/-- The product of two correspondences represents the sum of the scalars. -/
theorem Rep.mul (hl : S.Rep H l) (hl' : S.Rep H' l') :
    S.Rep (Correspondence.mul H H') (l + l') := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := hl
  obtain ⟨δ₂, hδ₂, h₂⟩ := hl'
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_radius_mul l (one_ne_zero (α := Γ K))
  obtain ⟨δ₄, hδ₄, h₄⟩ := exists_radius_mul l' (one_ne_zero (α := Γ K))
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), by simp [min_eq_iff, *], fun t ht => ?_⟩
  simp only [lt_min_iff] at ht
  exact ⟨_, _, h₁ t ht.1.1, h₂ t ht.1.2, by
    rw [add_mul, S.γ_add _ _ (h₃ t ht.2.1) (h₄ t ht.2.2)]⟩

/-- The quotient of two correspondences represents the difference of the scalars. -/
theorem Rep.div (hl : S.Rep H l) (hl' : S.Rep H' l') :
    S.Rep (Correspondence.div H H') (l - l') := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := hl
  obtain ⟨δ₂, hδ₂, h₂⟩ := hl'
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_radius_mul l (one_ne_zero (α := Γ K))
  obtain ⟨δ₄, hδ₄, h₄⟩ := exists_radius_mul l' (one_ne_zero (α := Γ K))
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), by simp [min_eq_iff, *], fun t ht => ?_⟩
  simp only [lt_min_iff] at ht
  exact ⟨_, _, h₁ t ht.1.1, h₂ t ht.1.2, by
    rw [sub_mul, γ_sub (h₃ t ht.2.1) (h₄ t ht.2.2)]⟩

/-- The composition of two correspondences represents the product of the scalars. -/
theorem Rep.comp (hl : S.Rep H l) (hl' : S.Rep H' l') :
    S.Rep (Correspondence.comp H H') (l * l') := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := hl
  obtain ⟨δ₂, hδ₂, h₂⟩ := hl'
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_radius_mul l' hδ₁
  refine ⟨min δ₂ δ₃, by simp [min_eq_iff, *], fun t ht => ?_⟩
  simp only [lt_min_iff] at ht
  exact ⟨_, h₂ t ht.1, by simpa only [mul_assoc] using h₁ _ (h₃ t ht.2)⟩

/-- The composition of a correspondence with the inverse of another one represents the quotient of
the scalars. -/
theorem Rep.quot (hl : S.Rep H l) (hl' : S.Rep H' l') (h₀ : l' ≠ 0) :
    S.Rep (Correspondence.quot H H') (l / l') := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := hl
  obtain ⟨δ₂, hδ₂, h₂⟩ := hl'
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_radius_mul (l / l') hδ₂
  refine ⟨min δ₁ δ₃, by simp [min_eq_iff, *], fun t ht => ?_⟩
  simp only [lt_min_iff] at ht
  refine ⟨_, h₁ t ht.1, ?_⟩
  have h := h₂ _ (h₃ t ht.2)
  rwa [← mul_assoc, mul_div_cancel₀ _ h₀] at h

/-! ### Values near the unit element -/

variable [IsInduced K L' M] [IsSort valLang K M] [IsAlgClosed K]

/-- **Values near the unit element.** Let `H` be a finite correspondence that is definable in `K`.
Then for every neighbourhood of `0` and all `s` near `0` the correspondence has a value `γ t` at
`γ s` with `t` in this neighbourhood. -/
theorem exists_near (hH : DefSet[K] (H : Set (S.V × S.V))) (h : IsFinite H) {δ : Γ K}
    (hδ : δ ≠ 0) : ∃ ρ : Γ K, ρ ≠ 0 ∧ ρ ≤ 1 ∧ ∀ s, v s < ρ →
      ∃ t, (v t < 1 ∧ v t < δ) ∧ (S.γ s, S.γ t) ∈ H := by
  have hH' : Def[K] fun p : S.V × S.V => p ∈ H := hH
  -- the elements `s` that have such a value form a definable subgroup
  let U : AddSubgroup K :=
    { carrier := {s | v s < 1 ∧ ∃ t, (v t < 1 ∧ v t < δ) ∧ (S.γ s, S.γ t) ∈ H}
      add_mem' := by
        rintro s s' ⟨hs, t, ht, h₁⟩ ⟨hs', t', ht', h₂⟩
        refine ⟨v.map_add_lt hs hs', t + t', ⟨v.map_add_lt ht.1 ht'.1, v.map_add_lt ht.2 ht'.2⟩, ?_⟩
        rw [S.γ_add _ _ hs hs', S.γ_add _ _ ht.1 ht'.1]
        exact H.mul_mem h₁ h₂
      zero_mem' := ⟨by simp, 0, ⟨by simp, by simpa [pos_iff_ne_zero] using hδ⟩, by
        rw [γ_zero]; exact H.one_mem⟩
      neg_mem' := by
        rintro s ⟨hs, t, ht, h₁⟩
        refine ⟨by rwa [Valuation.map_neg], -t, by rwa [Valuation.map_neg], ?_⟩
        rw [γ_neg hs, γ_neg ht.1]
        exact H.inv_mem h₁ }
  have hU : DefSet[K] (U : Set K) := by
    change Def[K] fun s => v s < 1 ∧ ∃ t, (v t < 1 ∧ v t < δ) ∧ (S.γ s, S.γ t) ∈ H
    refine .and (by fun_prop) (.exists_sort (.and (by fun_prop) ?_))
    exact hH'.comp (g := fun p : K × K => (S.γ p.1, S.γ p.2)) (by fun_prop)
  by_cases hinf : (U : Set K).Infinite
  · obtain ⟨ρ, hρ, h₁⟩ := exists_ball_subset_of_addSubgroup hU hinf
    exact ⟨min ρ 1, by simp [min_eq_iff, hρ], min_le_right _ _, fun s hs =>
      (h₁ s (hs.trans_le (min_le_left _ _))).2⟩
  -- otherwise the group would have a pattern with two rows
  exfalso
  have hfin := not_infinite.1 hinf
  obtain ⟨N₁, hN₁⟩ := ENat.ne_top_iff_exists.1 hfin.encard_lt_top.ne
  obtain ⟨N₂, hN₂⟩ := ENat.ne_top_iff_exists.1 h.finite_one.encard_lt_top.ne
  let A : Set K := {s | v s < 1}
  let B : Set K := {z | v z < 1 ∧ v z < δ}
  have hA : A.Infinite := infinite_of_eventually_ball eventually_ball
  have hB : B.Infinite := by
    refine (infinite_ball (0 : K) (ρ := min 1 δ) (by simp [min_eq_iff, hδ])).mono fun z hz => ?_
    simpa [B] using hz
  have hpat : HasPattern K (A ×ˢ B) 2 := (hasPattern_one_iff.2 hA).prod (hasPattern_one_iff.2 hB)
  let R : Set ((K × K) × S.V) := {q | (q.1.1 ∈ A ∧ q.1.2 ∈ B) ∧
    ∃ h, (S.γ q.1.1, h) ∈ H ∧ q.2 = h * S.γ q.1.2}
  have hR : DefSet[K] R := by
    refine .and (.and ?_ ?_) (.exists_sort (.and ?_ (.eq_sort (by fun_prop) ?_)))
    · change Def[K] fun q : (K × K) × S.V => v q.1.1 < 1
      fun_prop
    · change Def[K] fun q : (K × K) × S.V => v q.1.2 < 1 ∧ v q.1.2 < δ
      fun_prop
    · exact hH'.comp (g := fun p : ((K × K) × S.V) × S.V => (S.γ p.1.1.1, p.2)) (by fun_prop)
    · exact def_mul' (by fun_prop) (by fun_prop)
  refine S.not_hasPattern (hpat.of_relation (G := R) hR (N₀ := N₁ * N₂) (fun y => ?_) ?_)
  · rcases {p | (p, y) ∈ R}.eq_empty_or_nonempty with h₀ | ⟨⟨s₀, z₀⟩, ⟨⟨hs₀, hz₀⟩, h₀, hh₀, hy₀⟩⟩
    · simp [h₀]
    refine (encard_le_encard ?_).trans (encard_exists_le (P := fun u => u ∈ U)
      (Q := fun u p => p.1 = s₀ + u ∧ (p, y) ∈ R) hN₁.symm.le fun u => ?_)
    · rintro ⟨s, z⟩ ⟨⟨hs, hz⟩, h₁, hh₁, hy₁⟩
      refine ⟨s - s₀, ⟨v.map_sub_lt hs hs₀, z₀ - z, ⟨v.map_sub_lt hz₀.1 hz.1,
        v.map_sub_lt hz₀.2 hz.2⟩, ?_⟩, by simp, ⟨⟨hs, hz⟩, h₁, hh₁, hy₁⟩⟩
      rw [γ_sub hs hs₀, γ_sub hz₀.1 hz.1]
      have h₂ : h₁ * h₀⁻¹ = S.γ z₀ * (S.γ z)⁻¹ := by
        have h₃ : h₁ * S.γ z = h₀ * S.γ z₀ := hy₁.symm.trans hy₀
        rw [eq_mul_inv_iff_mul_eq, mul_right_comm, h₃, mul_right_comm, mul_inv_cancel, one_mul]
      rw [← h₂]
      exact H.mul_mem hh₁ (H.inv_mem hh₀)
    · refine (encard_le_encard_of_injOn (f := fun p : K × K => y * (S.γ p.2)⁻¹)
        (t := {h | (S.γ (s₀ + u), h) ∈ H}) ?_ ?_).trans ((encard_fibre_le H _).trans hN₂.symm.le)
      · rintro ⟨s, z⟩ ⟨rfl, -, h₁, hh₁, hy₁⟩
        have hy₁ : y = h₁ * S.γ z := hy₁
        simpa [hy₁] using hh₁
      · rintro ⟨s, z⟩ ⟨hs, ⟨⟨-, hz⟩, -⟩⟩ ⟨s', z'⟩ ⟨hs', ⟨⟨-, hz'⟩, -⟩⟩ h₁
        exact Prod.ext (hs.trans hs'.symm) (S.injOn_γ hz.1 hz'.1
          (inv_injective (mul_left_cancel h₁)))
  · rintro ⟨s, z⟩ hsz
    obtain ⟨y, hy⟩ := h.total (S.γ s)
    exact ⟨y * S.γ z, mem_univ _, hsz, y, hy, rfl⟩

/-- Two correspondences have a common value at every element. -/
def _root_.P0021.Correspondence.Same {V : Type*} [CommGroup V] (H H' : Subgroup (V × V)) : Prop :=
  ∀ x, ∃ y, (x, y) ∈ H ∧ (x, y) ∈ H'

omit [IsInduced K L' M] [IsSort valLang K M] in
/-- A definable subgroup of `V` that contains `γ t` for all `t` near `0` is the whole group. -/
theorem eq_top_of_near {U : Subgroup S.V} (hU : L'.IsDefinableSetOver (univ : Set M) (U : Set S.V))
    {δ : Γ K} (hδ : δ ≠ 0) (h : ∀ t, v t < δ → S.γ t ∈ U) : U = ⊤ := by
  refine S.stronglyMinimal.subgroup_eq_top hU ?_
  have h₁ : (S.γ '' {t | v t < min δ 1}).Infinite := by
    refine Set.Infinite.image (S.injOn_γ.mono fun t (ht : v t < min δ 1) =>
      (lt_min_iff.1 ht).2) ?_
    simpa using infinite_ball (0 : K) (ρ := min δ 1) (by simp [min_eq_iff, hδ])
  refine h₁.mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact h t (lt_min_iff.1 ht).1

omit [IsInduced K L' M] [IsSort valLang K M] in
/-- Two definable correspondences that represent the same scalar have a common value at every
element. -/
theorem same_of_rep (hH : L'.IsDefinableSetOver (univ : Set M) (H : Set (S.V × S.V)))
    (hH' : L'.IsDefinableSetOver (univ : Set M) (H' : Set (S.V × S.V))) (hl : S.Rep H l)
    (hl' : S.Rep H' l) : Same H H' := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := hl
  obtain ⟨δ₂, hδ₂, h₂⟩ := hl'
  have h : (H ⊓ H').map (MonoidHom.fst S.V S.V) = ⊤ := by
    refine eq_top_of_near (δ := min δ₁ δ₂) ?_ (by simp [min_eq_iff, *]) fun t ht => ?_
    · refine (congrArg (L'.DefinableOver _) (funext fun x => propext ?_)).mp
        (.exists_sort (P := fun x y => (x, y) ∈ H ∧ (x, y) ∈ H') (.and hH hH'))
      simp [Prod.exists]
    · rw [lt_min_iff] at ht
      exact ⟨_, ⟨h₁ t ht.1, h₂ t ht.2⟩, rfl⟩
  intro x
  obtain ⟨⟨x', y⟩, hy, rfl⟩ := (h ▸ Subgroup.mem_top x : x ∈ (H ⊓ H').map _)
  exact ⟨y, hy⟩

/-- **Equality of scalars.** Two definable finite correspondences that represent scalars represent
the same scalar if and only if they have a common value at every element. -/
theorem same_iff (hH : L'.IsDefinableSetOver (univ : Set M) (H : Set (S.V × S.V)))
    (hH' : L'.IsDefinableSetOver (univ : Set M) (H' : Set (S.V × S.V))) (h : IsFinite H)
    (h' : IsFinite H') (hl : S.Rep H l) (hl' : S.Rep H' l') : Same H H' ↔ l = l' := by
  refine ⟨fun hs => ?_, fun hll' => same_of_rep hH hH' hl (hll' ▸ hl')⟩
  -- the intersection has values near the unit element, and these are given by both scalars
  have hK : DefSet[K] ((H ⊓ H' : Subgroup (S.V × S.V)) : Set (S.V × S.V)) :=
    def_of_definable (L' := L') (.and hH hH')
  have hJ : IsFinite (H ⊓ H') := h.of_le inf_le_left hs
  obtain ⟨δ₁, hδ₁, h₁⟩ := hl
  obtain ⟨δ₂, hδ₂, h₂⟩ := hl'
  obtain ⟨δ₃, hδ₃, -, h₃⟩ := exists_radius_unique h
  obtain ⟨δ₄, hδ₄, -, h₄⟩ := exists_radius_unique h'
  obtain ⟨δ₅, hδ₅, h₅⟩ := exists_radius_mul l hδ₃
  obtain ⟨δ₆, hδ₆, h₆⟩ := exists_radius_mul l' hδ₄
  obtain ⟨ρ, hρ, -, hρ'⟩ := exists_near hK hJ (δ := min δ₃ δ₄) (by simp [min_eq_iff, *])
  obtain ⟨s, hs₀, hs⟩ := exists_ne_zero_v_lt (K := K)
    (δ := min (min (min δ₁ δ₂) (min δ₅ δ₆)) ρ) (by simp [min_eq_iff, *])
  simp only [lt_min_iff] at hs
  obtain ⟨t, ⟨-, ht⟩, htJ⟩ := hρ' s hs.2
  rw [lt_min_iff] at ht
  have e₁ := h₃ _ _ _ ht.1 (h₅ s hs.1.2.1) htJ.1 (h₁ s hs.1.1.1)
  have e₂ := h₄ _ _ _ ht.2 (h₆ s hs.1.2.2) htJ.2 (h₂ s hs.1.1.2)
  exact mul_right_cancel₀ hs₀ (e₁.symm.trans e₂)

omit [IsInduced K L' M] [IsSort valLang K M] in
/-- The composition of a finite correspondence with the inverse of a correspondence that represents
a scalar that is not zero is finite. -/
theorem isFinite_quot (hH' : L'.IsDefinableSetOver (univ : Set M) (H' : Set (S.V × S.V)))
    (h : IsFinite H) (h' : IsFinite H') (hl' : S.Rep H' l') (h₀ : l' ≠ 0) :
    IsFinite (Correspondence.quot H H') := by
  have hu (x : S.V) : L'.DefinableOver (univ : Set M) fun _ : S.V => x := .const_sort x
  -- the kernel of `H'` is finite
  have hker : (H'.comap (MonoidHom.inl S.V S.V) : Set S.V).Finite := by
    by_contra hinf
    have htop : H'.comap (MonoidHom.inl S.V S.V) = ⊤ := S.stronglyMinimal.subgroup_eq_top
      (DefinableOver.comp hH' (g := fun x : S.V => (x, (1 : S.V))) (.prodMk .id (hu 1))) hinf
    refine h₀ (hl'.unique h' ⟨1, one_ne_zero, fun t _ => ?_⟩)
    rw [zero_mul, γ_zero]
    exact (htop ▸ Subgroup.mem_top (S.γ t) : S.γ t ∈ H'.comap (MonoidHom.inl S.V S.V))
  -- every element is a value of `H'`
  have hran : H'.map (MonoidHom.snd S.V S.V) = ⊤ := by
    obtain ⟨δ, hδ, h₁⟩ := hl'
    obtain ⟨δ', hδ', h₂⟩ := exists_radius_mul l'⁻¹ hδ
    refine eq_top_of_near (δ := δ') ?_ hδ' fun t ht => ⟨_, h₁ _ (h₂ t ht), ?_⟩
    · refine (congrArg (L'.DefinableOver _) (funext fun x => propext ?_)).mp
        (.exists_sort (P := fun y x => (x, y) ∈ H')
          (DefinableOver.comp hH' (g := fun p : S.V × S.V => (p.2, p.1)) (by fun_prop)))
      simp [Prod.exists]
    · change S.γ (l' * (l'⁻¹ * t)) = S.γ t
      rw [mul_inv_cancel_left₀ h₀]
  refine ⟨(h.finite_one.biUnion (t := fun y => {z | (z, y) ∈ H'}) fun y _ => ?_).subset ?_,
    fun x => ?_⟩
  · rcases {z | (z, y) ∈ H'}.eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
    · rw [he]
      exact finite_empty
    · refine (hker.image fun z => z * z₀).subset fun z hz => ⟨z * z₀⁻¹, ?_, by simp⟩
      have h₁ := H'.mul_mem hz (H'.inv_mem hz₀)
      simpa using h₁
  · rintro z ⟨y, h₁, h₂⟩
    exact mem_biUnion (x := y) h₁ h₂
  · obtain ⟨y, hy⟩ := h.total x
    obtain ⟨⟨z, y'⟩, hz, rfl⟩ := (hran ▸ Subgroup.mem_top y : y ∈ H'.map (MonoidHom.snd S.V S.V))
    exact ⟨z, y', hy, hz⟩

end ScalarGroup

end P0021
