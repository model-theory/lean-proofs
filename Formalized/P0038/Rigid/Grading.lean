module

public import Formalized.P0038.Rigid.Series
public import Mathlib.Tactic.Group

/-!
# Gradings

Let `G` be a left-ordered group. A **grading** (`P0038.Grading`) consists of a subgroup `K` with a
homomorphism `h : K → ℝ` and a subset `C` of `G` with a monotone function `H : C → ℝ`, such that `C`
is invariant under `K` and `H (k x) = h k + H x`. The values of `h` and `H` are called degrees. For
a formal series `s` on `G` we consider its parts of degree `c`, for real numbers `c`. They form a
Hahn series with real exponents whose coefficients are formal series (`P0038.Grading.hat`), and the
restriction of `s` to `C` is determined by it. The operators on the formal series that map the part
of degree `c` to the part of degree `r + c`, for all `c`, are the operators of degree `r`
(`P0038.Grading.homog`).

Suppose that every nontrivial finitely generated subgroup `K` has a nontrivial homomorphism
`h : K → ℝ` such that `h k > 0` implies `k > 1`. Then for every element `w` of `G` there is a
grading with the group `K` on the convex hull of the orbit `K w` whose degrees are not all `0`
(`P0038.exists_grading`). *Proof.* We can take `w = 1`, because we can replace `K` by `w⁻¹ K w`. Put
`H x = sup {h k | k ≤ x}`.
-/

@[expose] public section

universe u

open HahnSeries

namespace P0038

/-- A **grading**: a subgroup `K` of the left-ordered group `G` with a homomorphism `h : K → ℝ`, and
a subset `C` of `G` that is invariant under `K`, with a monotone function `H : C → ℝ` such that
`H (k x) = h k + H x` for `k ∈ K` and `x ∈ C`. We say that `H x` is the degree of `x`. -/
structure Grading (G : Type u) [Group G] [LinearOrder G] where
  /-- the subgroup -/
  K : Subgroup G
  /-- the invariant set -/
  C : Set G
  /-- the degrees of the elements of `K` -/
  h : G → ℝ
  /-- the degrees of the elements of `C` -/
  H : G → ℝ
  hom : IsHomOn K h
  mul_mem : ∀ k ∈ K, ∀ x ∈ C, k * x ∈ C
  mono : MonotoneOn H C
  map_mul : ∀ k ∈ K, ∀ x ∈ C, H (k * x) = h k + H x

variable {G : Type u} [Group G] [LinearOrder G]

namespace Grading

variable (𝔤 : Grading G)

/-- The set of the elements of `C` of degree `c`. -/
def level (c : ℝ) : Set G := {x | x ∈ 𝔤.C ∧ 𝔤.H x = c}

/-- The part of degree `c` of a series. -/
noncomputable def proj (c : ℝ) : Module.End ℚ ℚ⟦G⟧ := restrict (𝔤.level c)

/-- A series, restricted to `C`, as the sum of its parts of the different degrees. -/
noncomputable def hat : ℚ⟦G⟧ →+ ℚ⟦G⟧⟦ℝ⟧ where
  toFun s := ⟨fun c => 𝔤.proj c s, by
    refine ((s.isPWO_support.mono Set.inter_subset_left).image_of_monotoneOn
      (𝔤.mono.mono Set.inter_subset_right)).mono fun c hc => ?_
    obtain ⟨x, hx⟩ : ∃ x, (𝔤.proj c s).coeff x ≠ 0 := by
      by_contra! h₀
      exact hc (HahnSeries.ext (funext h₀))
    have hxc : x ∈ 𝔤.level c := by
      by_contra h₀
      exact hx (coeff_restrict_of_notMem s h₀)
    exact ⟨x, ⟨fun h₀ => hx ((coeff_restrict_of_mem s hxc).trans h₀), hxc.1⟩, hxc.2⟩⟩
  map_zero' := HahnSeries.ext (funext fun c => map_zero (𝔤.proj c))
  map_add' s t := HahnSeries.ext (funext fun c => map_add (𝔤.proj c) s t)

theorem coeff_hat (s : ℚ⟦G⟧) (c : ℝ) : (𝔤.hat s).coeff c = 𝔤.proj c s := rfl

theorem coeff_eq_of_mem (s : ℚ⟦G⟧) {x : G} (hx : x ∈ 𝔤.C) :
    s.coeff x = ((𝔤.hat s).coeff (𝔤.H x)).coeff x :=
  (coeff_restrict_of_mem s (show x ∈ 𝔤.level (𝔤.H x) from ⟨hx, rfl⟩)).symm

/-- A family of series of degree `c`, for `c` in a well-ordered set of real numbers, has a sum. -/
theorem exists_hat_eq {u : ℚ⟦G⟧⟦ℝ⟧} (hu : ∀ c, 𝔤.proj c (u.coeff c) = u.coeff c) :
    ∃ s, restrict 𝔤.C s = s ∧ 𝔤.hat s = u := by
  let f : G → ℚ := 𝔤.C.indicator fun x => (u.coeff (𝔤.H x)).coeff x
  have hf : ∀ {x}, f x ≠ 0 → x ∈ 𝔤.C ∧ (u.coeff (𝔤.H x)).coeff x ≠ 0 := fun {x} hx => by
    have hxC : x ∈ 𝔤.C := Set.mem_of_indicator_ne_zero hx
    exact ⟨hxC, fun h₀ => hx ((Set.indicator_of_mem hxC _).trans h₀)⟩
  have hpwo : (Function.support f).IsPWO :=
    isPWO_of_fibers (f := 𝔤.H) (𝔤.mono.mono fun x hx => (hf hx).1) u.isPWO_support
      (fun x hx h₀ => (hf hx).2 (by rw [h₀]; rfl)) fun b =>
        (u.coeff b).isPWO_support.mono fun x hx => by
          obtain ⟨hx, rfl⟩ := hx
          exact (hf hx).2
  refine ⟨⟨f, hpwo⟩, ?_, ?_⟩
  · ext x
    change 𝔤.C.indicator f x = f x
    exact congrFun (Set.indicator_indicator 𝔤.C 𝔤.C _ |>.trans (by rw [Set.inter_self])) x
  · refine HahnSeries.ext (funext fun c => HahnSeries.ext (funext fun x => ?_))
    by_cases hx : x ∈ 𝔤.level c
    · obtain ⟨hxC, rfl⟩ := hx
      exact (coeff_restrict_of_mem (Y := 𝔤.level (𝔤.H x)) _ ⟨hxC, rfl⟩).trans
        (Set.indicator_of_mem hxC _)
    · rw [← hu c]
      exact (coeff_restrict_of_notMem _ hx).trans (coeff_restrict_of_notMem _ hx).symm

/-- The operators of degree `r`. -/
def homog (r : ℝ) : AddSubgroup (Module.End ℚ ℚ⟦G⟧) where
  carrier := {α | ∀ c, α * 𝔤.proj c = 𝔤.proj (r + c) * α}
  zero_mem' c := by rw [zero_mul, mul_zero]
  add_mem' ha hb c := by rw [add_mul, mul_add, ha c, hb c]
  neg_mem' ha c :=
    (neg_mul _ _).trans ((congrArg Neg.neg (ha c)).trans (mul_neg _ _).symm)

variable {𝔤}

theorem one_mem_homog : (1 : Module.End ℚ ℚ⟦G⟧) ∈ 𝔤.homog 0 := fun c => by
  rw [one_mul, mul_one, zero_add]

theorem mul_mem_homog {r s : ℝ} {α β : Module.End ℚ ℚ⟦G⟧} (hα : α ∈ 𝔤.homog r)
    (hβ : β ∈ 𝔤.homog s) : α * β ∈ 𝔤.homog (r + s) := fun c => by
  rw [mul_assoc, hβ c, ← mul_assoc, hα, mul_assoc, add_assoc]

theorem inv_mem_homog {r : ℝ} {α β : Module.End ℚ ℚ⟦G⟧} (hα : α ∈ 𝔤.homog r) (h₁ : α * β = 1)
    (h₂ : β * α = 1) : β ∈ 𝔤.homog (-r) := fun c => by
  have h := hα (-r + c)
  rw [add_neg_cancel_left] at h
  calc β * 𝔤.proj c = β * (𝔤.proj c * α) * β := by rw [mul_assoc, mul_assoc, h₁, mul_one]
    _ = 𝔤.proj (-r + c) * β := by rw [← h, ← mul_assoc, h₂, one_mul]

theorem translate_mem_homog [MulLeftMono G] {k : G} (hk : k ∈ 𝔤.K) :
    translate k ∈ 𝔤.homog (𝔤.h k) := fun c => by
  rw [proj, translate_mul_restrict, proj]
  congr 2
  ext x
  have h₁ : k⁻¹ * x ∈ 𝔤.C ↔ x ∈ 𝔤.C :=
    ⟨fun h => by simpa using 𝔤.mul_mem k hk _ h, 𝔤.mul_mem _ (𝔤.K.inv_mem hk) x⟩
  refine and_congr_right_iff.2 ?_ |>.trans (and_congr_left' h₁)
  intro hx
  rw [𝔤.map_mul _ (𝔤.K.inv_mem hk) x (h₁.1 hx), 𝔤.hom.map_inv hk]
  constructor <;> intro h <;> linarith

end Grading

/-! ### Convex hulls of orbits -/

/-- The convex hull of the orbit `K w`. -/
def hull (K : Subgroup G) (w : G) : Set G := {x | (∃ k ∈ K, k * w ≤ x) ∧ ∃ k ∈ K, x ≤ k * w}

theorem mem_hull_self (K : Subgroup G) (w : G) : w ∈ hull K w :=
  ⟨⟨1, K.one_mem, by rw [one_mul]⟩, 1, K.one_mem, by rw [one_mul]⟩

variable [MulLeftMono G] {K : Subgroup G}

theorem mul_mem_hull {k w x : G} (hk : k ∈ K) (hx : x ∈ hull K w) : k * x ∈ hull K w := by
  obtain ⟨⟨a, ha, hax⟩, b, hb, hbx⟩ := hx
  exact ⟨⟨k * a, K.mul_mem hk ha, by rw [mul_assoc]; exact mul_le_mul_right hax k⟩,
    k * b, K.mul_mem hk hb, by rw [mul_assoc]; exact mul_le_mul_right hbx k⟩

theorem hull_subset {w x : G} (hx : x ∈ hull K w) : hull K x ⊆ hull K w := by
  rintro y ⟨⟨a, ha, hay⟩, b, hb, hby⟩
  obtain ⟨⟨c, hc, hcx⟩, -⟩ := mul_mem_hull ha hx
  obtain ⟨-, d, hd, hdx⟩ := mul_mem_hull hb hx
  exact ⟨⟨c, hc, hcx.trans hay⟩, d, hd, hby.trans hdx⟩

theorem mem_hull_comm {w x : G} (hx : x ∈ hull K w) : w ∈ hull K x := by
  obtain ⟨⟨a, ha, hax⟩, b, hb, hbx⟩ := hx
  refine ⟨⟨b⁻¹, K.inv_mem hb, ?_⟩, a⁻¹, K.inv_mem ha, ?_⟩
  · simpa using mul_le_mul_right hbx b⁻¹
  · simpa using mul_le_mul_right hax a⁻¹

theorem hull_eq {w x : G} (hx : x ∈ hull K w) : hull K x = hull K w :=
  (hull_subset hx).antisymm (hull_subset (mem_hull_comm hx))

/-- Different convex hulls of orbits are ordered like their elements. -/
theorem lt_of_hull_ne {x y x' y' : G} (hxy : x ≤ y) (hne : hull K x ≠ hull K y)
    (hx' : x' ∈ hull K x) (hy' : y' ∈ hull K y) : x' < y' := by
  by_contra! h
  obtain ⟨-, a, ha, hax⟩ := hx'
  obtain ⟨-, b, hb, hby⟩ := mem_hull_comm hy'
  refine hne (hull_eq (mem_hull_comm
    ⟨⟨1, K.one_mem, by rwa [one_mul]⟩, b * a, K.mul_mem hb ha, ?_⟩))
  rw [mul_assoc]
  exact hby.trans (mul_le_mul_right (h.trans hax) b)

/-- The order of `G` has enough homomorphisms to `ℝ`: for every nontrivial finitely generated
subgroup `K` there is a nontrivial homomorphism `h : K → ℝ` such that `h k > 0` implies `k > 1`. -/
def HasRealHoms (G : Type u) [Group G] [LinearOrder G] : Prop :=
  ∀ K : Subgroup G, K.FG → K ≠ ⊥ → ∃ h : G → ℝ, IsHomOn K h ∧ (∃ k ∈ K, h k ≠ 0) ∧
    ∀ k ∈ K, 0 < h k → 1 < k

/-- Let `K` be a nontrivial finitely generated subgroup of `G` and `w` an element of `G`. There is a
grading with the group `K` on the convex hull of `K w` such that the degrees of the elements of `K`
are not all `0`. -/
theorem exists_grading (hG : HasRealHoms G) (hK : K.FG) (hK' : K ≠ ⊥) (w : G) :
    ∃ 𝔤 : Grading G, 𝔤.K = K ∧ 𝔤.C = hull K w ∧ ∃ k ∈ K, 𝔤.h k ≠ 0 := by
  have : IsMulFG K := hK
  obtain ⟨h', hh', ⟨k₀, hk₀, hk₀'⟩, hpos'⟩ := hG (K.map (MulAut.conj w⁻¹).toMonoidHom)
    (inferInstanceAs (IsMulFG (K.map (MulAut.conj w⁻¹).toMonoidHom)))
    fun h₀ => hK' ((Subgroup.map_eq_bot_iff_of_injective K (MulAut.conj w⁻¹).injective).1 h₀)
  let h : G → ℝ := fun k => h' (w⁻¹ * k * w)
  have hmem : ∀ {k}, k ∈ K → w⁻¹ * k * w ∈ K.map (MulAut.conj w⁻¹).toMonoidHom := fun {k} hk =>
    ⟨k, hk, by simp⟩
  have hh : IsHomOn K h := fun a ha b hb => by
    have h₁ := hh' _ (hmem ha) _ (hmem hb)
    rw [show w⁻¹ * a * w * (w⁻¹ * b * w) = w⁻¹ * (a * b) * w by group] at h₁
    exact h₁
  have hpos : ∀ k ∈ K, 0 < h k → w < k * w := fun k hk hk' => by
    have h₁ := mul_lt_mul_right (hpos' _ (hmem hk) hk') w
    rwa [mul_one, ← mul_assoc, mul_inv_cancel_left] at h₁
  have hle : ∀ a ∈ K, ∀ b ∈ K, a * w ≤ b * w → h a ≤ h b := fun a ha b hb hab => by
    by_contra! h₁
    have h₂ := hpos (b⁻¹ * a) (K.mul_mem (K.inv_mem hb) ha) (by
      rw [hh _ (K.inv_mem hb) _ ha, hh.map_inv hb]; linarith)
    have h₃ := mul_lt_mul_right h₂ b
    rw [← mul_assoc, mul_inv_cancel_left] at h₃
    exact h₃.not_ge hab
  -- the degree of an element of the convex hull
  let A : G → Set ℝ := fun x => {r | ∃ k ∈ K, k * w ≤ x ∧ h k = r}
  have hA : ∀ {x}, x ∈ hull K w → (A x).Nonempty ∧ BddAbove (A x) := by
    rintro x ⟨⟨a, ha, hax⟩, b, hb, hbx⟩
    refine ⟨⟨h a, a, ha, hax, rfl⟩, h b, ?_⟩
    rintro _ ⟨k, hk, hkx, rfl⟩
    exact hle k hk b hb (hkx.trans hbx)
  have hmul : ∀ k ∈ K, ∀ x ∈ hull K w, h k + sSup (A x) ≤ sSup (A (k * x)) := by
    intro k hk x hx
    rw [← le_sub_iff_add_le']
    refine csSup_le (hA hx).1 ?_
    rintro _ ⟨a, ha, hax, rfl⟩
    rw [le_sub_iff_add_le', ← hh k hk a ha]
    exact le_csSup (hA (mul_mem_hull hk hx)).2
      ⟨k * a, K.mul_mem hk ha, by rw [mul_assoc]; exact mul_le_mul_right hax k, rfl⟩
  refine ⟨⟨K, hull K w, h, fun x => sSup (A x), hh, fun k hk x hx => mul_mem_hull hk hx,
    fun x hx y hy hxy => csSup_le_csSup (hA hy).2 (hA hx).1 ?_, fun k hk x hx =>
      le_antisymm ?_ (hmul k hk x hx)⟩, rfl, rfl, ?_⟩
  · rintro _ ⟨k, hk, hkx, rfl⟩
    exact ⟨k, hk, hkx.trans hxy, rfl⟩
  · have h₁ := hmul k⁻¹ (K.inv_mem hk) (k * x) (mul_mem_hull hk hx)
    rw [inv_mul_cancel_left, hh.map_inv hk] at h₁
    linarith
  · obtain ⟨k, hk, rfl⟩ := hk₀
    refine ⟨k, hk, fun h₀ => hk₀' ?_⟩
    rw [← h₀]
    simp [h]

end P0038
