module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Filter.Finite
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# The generic points of a closed ball in a valued field

Let `K` be a field with a nontrivial valuation `v`, written multiplicatively (`P0070.ValField`). The
sets that contain all points of the closed ball with centre `p` and radius `γ`, with the exception
of those in finitely many open balls of radius `γ`, form a filter `P0070.gen p γ`. We read
`∀ᶠ x in gen p γ, P x` as: the generic points `x` of the closed ball have the property `P`.

If the residue field of `K` is infinite, then a closed ball of radius `γ` is not the union of
finitely many open balls of radius `γ`, so there are generic points. We say that `K` is *ample* if
the residue field is infinite and the value group is dense (`P0070.Ample`).
-/

@[expose] public section

open Set Filter

universe u

namespace P0070

/-- A field with a nontrivial valuation ring. -/
class ValField (K : Type u) [Field K] where
  /-- The valuation ring. -/
  V : ValuationSubring K
  /-- The valuation is not trivial. -/
  ne_top : V ≠ ⊤

variable (K : Type u) [Field K] [ValField K]

/-- The value group, written multiplicatively, together with `0`. -/
abbrev Γ : Type u := (ValField.V : ValuationSubring K).ValueGroup

variable {K}

/-- The valuation of `K`, written multiplicatively. -/
noncomputable abbrev v : Valuation K (Γ K) := (ValField.V : ValuationSubring K).valuation

variable (K) in
/-- The value group of `K` is dense, and the residue field is infinite. -/
class Ample : Prop where
  /-- The value group is dense. -/
  dense : DenselyOrdered (Γ K)
  /-- The residue field is infinite. -/
  infinite : Infinite (IsLocalRing.ResidueField (ValField.V : ValuationSubring K))

instance [Ample K] : DenselyOrdered (Γ K) := Ample.dense

instance [Ample K] : Infinite (IsLocalRing.ResidueField (ValField.V : ValuationSubring K)) :=
  Ample.infinite

theorem exists_v_eq (γ : Γ K) : ∃ x : K, v x = γ := ValuationSubring.valuation_surjective _ γ

instance : NoMaxOrder (Γ K) where
  exists_gt α := by
    obtain ⟨t, ht⟩ : ∃ t : K, t ∉ (ValField.V : ValuationSubring K) := by
      by_contra! h
      exact ValField.ne_top (K := K) (eq_top_iff.2 fun x _ => h x)
    have ht : 1 < v t := not_le.1 fun h => ht ((ValuationSubring.valuation_le_one_iff _ t).1 h)
    rcases eq_or_ne α 0 with rfl | hα
    · exact ⟨1, zero_lt_one⟩
    · exact ⟨α * v t, lt_mul_of_one_lt_right (pos_iff_ne_zero.2 hα) ht⟩

/-! ### Distances -/

variable {p x y z a : K} {γ δ : Γ K}

theorem v_sub_comm (x y : K) : v (x - y) = v (y - x) := Valuation.map_sub_swap v x y

/-- If `y` is closer to `x` than `a`, then `x` and `y` have the same distance from `a`. -/
theorem v_sub_eq_of_lt (h : v (y - x) < v (x - a)) : v (y - a) = v (x - a) := by
  rw [← sub_add_sub_cancel y x a]
  exact Valuation.map_add_eq_of_lt_right v h

theorem v_sub_lt (h₁ : v (x - y) < γ) (h₂ : v (y - z) < γ) : v (x - z) < γ := by
  rw [← sub_add_sub_cancel x y z]
  exact Valuation.map_add_lt v h₁ h₂

theorem v_sub_le (h₁ : v (x - y) ≤ γ) (h₂ : v (y - z) ≤ γ) : v (x - z) ≤ γ := by
  rw [← sub_add_sub_cancel x y z]
  exact Valuation.map_add_le v h₁ h₂

/-- There is a point with a given distance from a given point. -/
theorem exists_v_sub_eq (p : K) (γ : Γ K) : ∃ x, v (x - p) = γ := by
  obtain ⟨x, hx⟩ := exists_v_eq γ
  exact ⟨x + p, by simpa using hx⟩

/-! ### Generic points -/

/-- The filter of the sets that contain all points of the closed ball with centre `p` and radius
`γ`, with the exception of those in finitely many open balls of radius `γ`. -/
def gen (p : K) (γ : Γ K) : Filter K where
  sets := {S | ∃ A : Set K, A.Finite ∧ ∀ x, v (x - p) ≤ γ → (∀ a ∈ A, γ ≤ v (x - a)) → x ∈ S}
  univ_sets := ⟨∅, finite_empty, by simp⟩
  sets_of_superset := by
    rintro S T ⟨A, hA, h⟩ hST
    exact ⟨A, hA, fun x hx hxA => hST (h x hx hxA)⟩
  inter_sets := by
    rintro S T ⟨A, hA, h⟩ ⟨B, hB, h'⟩
    exact ⟨A ∪ B, hA.union hB, fun x hx hxA => ⟨h x hx fun a ha => hxA a (.inl ha),
      h' x hx fun a ha => hxA a (.inr ha)⟩⟩

theorem eventually_gen {P : K → Prop} : (∀ᶠ x in gen p γ, P x) ↔
    ∃ A : Set K, A.Finite ∧ ∀ x, v (x - p) ≤ γ → (∀ a ∈ A, γ ≤ v (x - a)) → P x := Iff.rfl

theorem eventually_gen_le : ∀ᶠ x in gen p γ, v (x - p) ≤ γ :=
  ⟨∅, finite_empty, fun _ hx _ => hx⟩

/-- A generic point of a closed ball is not in a given smaller open ball. -/
theorem eventually_gen_ge (a : K) : ∀ᶠ x in gen p γ, γ ≤ v (x - a) :=
  ⟨{a}, finite_singleton a, fun _ _ hx => hx a rfl⟩

theorem eventually_gen_eq : ∀ᶠ x in gen p γ, v (x - p) = γ := by
  filter_upwards [eventually_gen_le, eventually_gen_ge p] with x h₁ h₂ using h₁.antisymm h₂

/-- The distance of a generic point from a given point. -/
theorem eventually_gen_max (a : K) : ∀ᶠ x in gen p γ, v (x - a) = max γ (v (p - a)) := by
  rcases lt_or_ge γ (v (p - a)) with h | h
  · filter_upwards [eventually_gen_le] with x hx
    rw [max_eq_right h.le]
    exact v_sub_eq_of_lt (hx.trans_lt h)
  · filter_upwards [eventually_gen_le, eventually_gen_ge a] with x h₁ h₂
    rw [max_eq_left h]
    exact (v_sub_le h₁ h).antisymm h₂

/-- If the generic points have a property, then all points of almost all open balls of radius `γ`
in the closed ball have this property. -/
theorem eventually_gen_ball {P : K → Prop} (h : ∀ᶠ x in gen p γ, P x) :
    ∀ᶠ x in gen p γ, ∀ y, v (y - x) < γ → P y := by
  obtain ⟨A, hA, h⟩ := eventually_gen.1 h
  refine eventually_gen.2 ⟨A, hA, fun x hx hxA y hy => h y (v_sub_le hy.le hx) fun a ha => ?_⟩
  exact not_lt.1 fun h' => (hxA a ha).not_gt (v_sub_lt (v_sub_comm x y ▸ hy) h')

/-- Generic points do not belong to a given finite set. -/
theorem eventually_gen_notMem (hγ : γ ≠ 0) {S : Set K} (hS : S.Finite) :
    ∀ᶠ x in gen p γ, x ∉ S :=
  ⟨S, hS, fun x _ h hx => hγ (nonpos_iff_eq_zero.1 (by simpa using h x hx))⟩

variable [Ample K]

instance : (gen p γ).NeBot := by
  refine ⟨fun h => ?_⟩
  obtain ⟨A, hA, h⟩ : ∃ A : Set K, A.Finite ∧ ∀ x, v (x - p) ≤ γ → (∀ a ∈ A, γ ≤ v (x - a)) →
      False := eventually_gen.1 (h ▸ eventually_bot)
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact h p (by simp) fun a _ => zero_le
  obtain ⟨c, rfl⟩ := exists_v_eq γ
  have hc : c ≠ 0 := by rintro rfl; simp at hγ
  -- a residue that is different from those of the points `(a - p) / c`
  let V : ValuationSubring K := ValField.V
  let B : Set V := {b | ∃ a ∈ A, (b : K) = (a - p) / c}
  have hB : B.Finite := by
    refine Finite.of_finite_image (f := ((↑) : V → K)) ((hA.image fun a => (a - p) / c).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨b, ⟨a, ha, hab⟩, rfl⟩
    exact ⟨a, ha, hab.symm⟩
  obtain ⟨r, hr⟩ := (hB.image (IsLocalRing.residue V)).infinite_compl.nonempty
  obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective r
  have hu : v (u : K) ≤ 1 := (ValuationSubring.valuation_le_one_iff V _).2 u.2
  refine h (p + c * u) ?_ fun a ha => ?_
  · simpa using mul_le_of_le_one_right' hu
  · have h₁ : p + c * u - a = c * (u - (a - p) / c) := by field_simp; ring
    rw [h₁, map_mul]
    refine le_mul_of_one_le_right' (not_lt.1 fun h₂ => ?_)
    have h₃ : (a - p) / c ∈ V := by
      refine (ValuationSubring.valuation_le_one_iff V _).1 ?_
      have h₄ := Valuation.map_sub v (u : K) (u - (a - p) / c)
      rw [sub_sub_cancel] at h₄
      exact h₄.trans (max_le hu h₂.le)
    refine hr ⟨⟨_, h₃⟩, ⟨a, ha, rfl⟩, ?_⟩
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    refine (ValuationSubring.valuation_lt_one_iff V _).2 ?_
    change v ((a - p) / c - u) < 1
    rwa [v_sub_comm]

theorem infinite_of_eventually_gen (hγ : γ ≠ 0) {S : Set K} (h : ∀ᶠ x in gen p γ, x ∈ S) :
    S.Infinite := fun hS =>
  let ⟨_, h₁, h₂⟩ := (h.and (eventually_gen_notMem hγ hS)).exists
  h₂ h₁

/-- Open balls are infinite. -/
theorem infinite_of_ball (hγ : γ ≠ 0) {S : Set K} (h : ∀ x, v (x - p) < γ → x ∈ S) :
    S.Infinite := by
  obtain ⟨δ, h₀, h₁⟩ := exists_between (pos_iff_ne_zero.2 hγ)
  exact infinite_of_eventually_gen (p := p) h₀.ne'
    (eventually_gen_le.mono fun x hx => h x (hx.trans_lt h₁))

end P0070
