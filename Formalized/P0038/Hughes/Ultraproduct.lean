module

public import Formalized.P0038.Hughes.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The closure operator is local

Let the group `G` be the directed union of subgroups `H_i` that contain the set `A` and the element
`x`. If `x` is in the closure of `A` in `G`, then it is in the closure of `A` in one of the groups
`H_i` (`P0038.exists_mem_hughesClosure_of_directed`). Otherwise, for every `i` there are a
Hughes-free division ring of `H_i` and a derivation that vanishes on `A` and has the value `1` at
`x`, and an ultraproduct of them has the same properties for `G`
(`P0038.exists_hughesEmb_of_directed`).

* `P0038.exists_ultraproduct`: the ultraproduct of a family of division rings.
* `P0038.exists_isHughesEmb_of_directed`: a directed union of groups with Hughes-free division rings
  has a Hughes-free division ring.
-/

@[expose] public section

universe u v w

open Filter

namespace P0038

/-- The ultraproduct of a family of division rings. -/
theorem exists_ultraproduct {ι : Type v} (𝒰 : Ultrafilter ι) (D : ι → Type w)
    [∀ i, DivisionRing (D i)] :
    ∃ (E : Type (max v w)) (_ : DivisionRing E) (π : (∀ i, D i) →+* E), Function.Surjective π ∧
      ∀ f, π f = 0 ↔ ∀ᶠ i in 𝒰, f i = 0 := by
  let I : Ideal (∀ i, D i) :=
    { carrier := {f | ∀ᶠ i in 𝒰, f i = 0}
      add_mem' := fun {f g} hf hg => by
        filter_upwards [hf, hg] with i h₁ h₂
        rw [Pi.add_apply, h₁, h₂, add_zero]
      zero_mem' := Eventually.of_forall fun _ => rfl
      smul_mem' := fun c f hf => by
        filter_upwards [hf] with i h
        rw [smul_eq_mul, Pi.mul_apply, h, mul_zero] }
  have hmem : ∀ f, f ∈ I ↔ ∀ᶠ i in 𝒰, f i = 0 := fun _ => Iff.rfl
  have : I.IsTwoSided := ⟨fun {a} b ha => by
    rw [hmem] at ha ⊢
    filter_upwards [ha] with i h
    rw [Pi.mul_apply, h, zero_mul]⟩
  have h0 : ∀ f, Ideal.Quotient.mk I f = 0 ↔ ∀ᶠ i in 𝒰, f i = 0 := fun f => by
    rw [Ideal.Quotient.eq_zero_iff_mem, hmem]
  have : Nontrivial ((∀ i, D i) ⧸ I) := ⟨Ideal.Quotient.mk I 1, 0, fun h => by
    obtain ⟨i, hi⟩ := ((h0 1).1 h).exists
    exact one_ne_zero hi⟩
  refine ⟨(∀ i, D i) ⧸ I, .ofIsUnitOrEqZero fun x => ?_, Ideal.Quotient.mk I,
    Ideal.Quotient.mk_surjective, h0⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine or_iff_not_imp_right.2 fun hf => ?_
  rw [h0, ← Ultrafilter.eventually_not] at hf
  refine isUnit_iff_exists.2 ⟨Ideal.Quotient.mk I fun i => (f i)⁻¹, ?_, ?_⟩ <;>
  · rw [← map_mul, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub, h0]
    filter_upwards [hf] with i hi
    simp [hi]

/-- The group `G` is the union of the groups `H_i`, and for every `i` in a directed set `I` there
are a Hughes-free division ring of `H_i` and a derivation `δ_i` on `H_i`. Then there are a
Hughes-free division ring of `G` and a derivation on `G` that vanishes wherever all `δ_i` vanish and
has the value `1` wherever all `δ_i` have the value `1`. -/
theorem exists_hughesEmb_of_directed {G : Type u} [Group G] {ι : Type u} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {H : ι → Subgroup G} (hH : Monotone H) (hG : ∀ g, ∃ i, g ∈ H i)
    (D : ι → Type u) [∀ i, DivisionRing (D i)] (γ : ∀ i, MonoidAlgebra ℚ (H i) →+* D i)
    (hγ : ∀ i, IsHughesEmb (γ i)) (δ : ∀ i, H i → D i) (hδ : ∀ i, IsDerivation (γ i) (δ i)) :
    ∃ (E : Type u) (_ : DivisionRing E) (Γ : MonoidAlgebra ℚ G →+* E) (δ' : G → E),
      IsHughesEmb Γ ∧ IsDerivation Γ δ' ∧ (∀ g, (∀ i h, δ i ⟨g, h⟩ = 0) → δ' g = 0) ∧
        ∀ g, (∀ i h, δ i ⟨g, h⟩ = 1) → δ' g = 1 := by
  classical
  let 𝒰 : Ultrafilter ι := Ultrafilter.of atTop
  have hU : ∀ g, ∀ᶠ i in 𝒰, g ∈ H i := fun g => by
    obtain ⟨i, hi⟩ := hG g
    exact Ultrafilter.of_le _ ((eventually_ge_atTop i).mono fun j hj => hH hj hi)
  obtain ⟨E, _, π, -, hπ⟩ := exists_ultraproduct 𝒰 D
  have hπ1 : ∀ f f', (∀ᶠ i in 𝒰, f i = f' i) → π f = π f' := fun f f' h => by
    rw [← sub_eq_zero, ← map_sub, hπ]
    exact h.mono fun i hi => sub_eq_zero.2 hi
  have hD : ∀ i, CharZero (D i) := fun i => (hγ i).charZero
  let q : ℚ →+* E := π.comp (RingHom.pi fun i => Rat.castHom (D i))
  have hE : CharZero E := charZero_of_injective_ringHom q.injective
  -- the elements of the group
  let f : G → ∀ i, D i := fun g i => if h : g ∈ H i then groupHom (γ i) ⟨g, h⟩ else 1
  have hf : ∀ {g i} (h : g ∈ H i), f g i = groupHom (γ i) ⟨g, h⟩ := fun h => dite_eq_left h
  let Γ₀ : G →* E :=
    { toFun := fun g => π (f g)
      map_one' := by
        rw [← map_one π]
        refine congrArg π (funext fun i => ?_)
        rw [hf (one_mem (H i))]
        exact map_one (groupHom (γ i))
      map_mul' := fun g g' => by
        rw [← map_mul]
        refine hπ1 _ _ ?_
        filter_upwards [hU g, hU g'] with i h h'
        rw [Pi.mul_apply, hf h, hf h', hf (mul_mem h h'), ← map_mul]
        rfl }
  let Γ := ringHomOf Γ₀
  have hΓ : ∀ g, groupHom Γ g = π (f g) := fun g => by rw [groupHom_ringHomOf]; rfl
  -- the elements of the division subring that is generated by a subgroup
  have hcl : ∀ (N : Subgroup G) (z : E), z ∈ Subfield.closure (groupHom Γ '' N) →
      ∃ a : ∀ i, D i, π a = z ∧
        ∀ i, a i ∈ Subfield.closure (groupHom (γ i) '' (N.subgroupOf (H i))) := by
    intro N z hz
    induction hz using Subfield.closure_induction with
    | mem x hx =>
      obtain ⟨n, hn, rfl⟩ := hx
      refine ⟨f n, (hΓ n).symm, fun i => ?_⟩
      by_cases h : n ∈ H i
      · rw [hf h]
        exact Subfield.subset_closure ⟨⟨n, h⟩, hn, rfl⟩
      · change dite _ _ _ ∈ _
        rw [dite_eq_right h]
        exact one_mem _
    | one => exact ⟨1, map_one π, fun i => one_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨a, rfl, ha⟩, b, rfl, hb⟩ := hx, hy
      exact ⟨a + b, map_add .., fun i => add_mem (ha i) (hb i)⟩
    | neg x _ hx =>
      obtain ⟨a, rfl, ha⟩ := hx
      exact ⟨-a, map_neg .., fun i => neg_mem (ha i)⟩
    | inv x _ hx =>
      obtain ⟨a, rfl, ha⟩ := hx
      refine ⟨fun i => (a i)⁻¹, ?_, fun i => inv_mem (ha i)⟩
      by_cases h : π a = 0
      · rw [h, inv_zero, hπ]
        filter_upwards [(hπ a).1 h] with i hi
        rw [hi, inv_zero]
      · refine eq_inv_of_mul_eq_one_left ?_
        rw [← map_mul, ← map_one π]
        refine hπ1 _ _ ?_
        rw [hπ, ← Ultrafilter.eventually_not] at h
        filter_upwards [h] with i hi
        exact inv_mul_cancel₀ hi
    | mul x y _ _ hx hy =>
      obtain ⟨⟨a, rfl, ha⟩, b, rfl, hb⟩ := hx, hy
      exact ⟨a * b, map_mul .., fun i => mul_mem (ha i) (hb i)⟩
  -- the derivation
  let d : G → ∀ i, D i := fun g i => if h : g ∈ H i then δ i ⟨g, h⟩ else 0
  have hd : ∀ {g i} (h : g ∈ H i), d g i = δ i ⟨g, h⟩ := fun h => dite_eq_left h
  refine ⟨E, _, Γ, fun g => π (d g), ⟨?_, ?_⟩, fun g g' => ?_, fun g hg => ?_, fun g hg => ?_⟩
  · refine (injective_iff_sum Γ).2 fun s a hs g hg => ?_
    have h₁ : π (∑ g ∈ s, (fun i => (a g : D i)) * f g) = 0 := by
      rw [← hs, map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_mul, hΓ]
      exact congrArg (· * π (f g)) (show π (fun i => (a g : D i)) = _ from eq_ratCast q (a g))
    rw [hπ] at h₁
    obtain ⟨i, hi, hsi⟩ := (h₁.and ((Finset.eventually_all s).2 fun g _ => hU g)).exists
    refine (injective_iff_sum (γ i)).1 (hγ i).injective
      (s.attach.image fun g : s => (⟨g, hsi g g.2⟩ : H i)) (fun g => a g) ?_ ⟨g, hsi g hg⟩
      (Finset.mem_image.2 ⟨⟨g, hg⟩, Finset.mem_attach .., rfl⟩)
    have hinj : Set.InjOn (fun g : s => (⟨g, hsi g g.2⟩ : H i)) s.attach := fun x _ y _ hxy =>
      Subtype.ext (congrArg (fun z : H i => (z : G)) hxy)
    rw [Finset.sum_image hinj, ← hi, Finset.sum_apply, ← Finset.sum_attach s]
    exact Finset.sum_congr rfl fun g _ => by rw [Pi.mul_apply, hf (hsi g g.2)]
  · intro K N t hK hN hn ht h₁ h₂ s a ha hs k hk
    choose! b hb hb' using fun k (hk : k ∈ s) => hcl N (a k) (ha k hk)
    have h₃ : π (∑ k ∈ s, b k * f (t ^ k)) = 0 := by
      rw [← hs, map_sum]
      exact Finset.sum_congr rfl fun k hk => by rw [map_mul, hb k hk, hΓ]
    rw [hπ] at h₃
    obtain ⟨S, hS⟩ := Subgroup.exists_of_isMulFG (H := K)
    have hKi : ∀ᶠ i in 𝒰, K ≤ H i :=
      ((Finset.eventually_all S).2 fun g _ => hU g).mono fun i hi => by
        rw [← hS, Subgroup.closure_le]
        exact hi
    rw [← hb k hk, hπ]
    filter_upwards [h₃, hKi] with i hi hKi
    have hK' : (K.subgroupOf (H i)).FG :=
      have : IsMulFG K := hK
      .of_surjective (Subgroup.subgroupOfEquivOfLe hKi).symm
        (Subgroup.subgroupOfEquivOfLe hKi).symm.surjective
    refine (hγ i).eq_zero_of_sum (K.subgroupOf (H i)) (N.subgroupOf (H i)) ⟨t, hKi ht⟩ hK'
      (fun x hx => hN hx) (fun x hx n hn' => hn x hx n hn') ht (fun x hx => h₁ x hx)
      (fun k hk => h₂ k (by simpa [Subgroup.mem_subgroupOf] using hk)) s (fun k => b k i)
      (fun k hk => hb' k hk i) ?_ k hk
    rw [← hi, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.mul_apply, hf (zpow_mem (hKi ht) k)]
    rfl
  · change π (d (g * g')) = π (d g) + groupHom Γ g * π (d g')
    rw [hΓ, ← map_mul, ← map_add]
    refine hπ1 _ _ ?_
    filter_upwards [hU g, hU g'] with i h h'
    rw [Pi.add_apply, Pi.mul_apply, hd h, hd h', hd (mul_mem h h'), hf h]
    exact hδ i ⟨g, h⟩ ⟨g', h'⟩
  · rw [hπ]
    filter_upwards [hU g] with i h
    rw [hd h, hg i h]
  · change π (d g) = 1
    rw [← map_one π]
    refine hπ1 _ _ ?_
    filter_upwards [hU g] with i h
    rw [hd h, hg i h]
    rfl

/-- A directed union of groups that have Hughes-free division rings has a Hughes-free division
ring. -/
theorem exists_isHughesEmb_of_directed {G : Type u} [Group G] {ι : Type u} [Preorder ι]
    [Nonempty ι] [IsDirectedOrder ι] {H : ι → Subgroup G} (hH : Monotone H)
    (hG : ∀ g, ∃ i, g ∈ H i) (h : ∀ i, ∃ (D : Type u) (_ : DivisionRing D)
      (γ : MonoidAlgebra ℚ (H i) →+* D), IsHughesEmb γ) :
    ∃ (E : Type u) (_ : DivisionRing E) (Γ : MonoidAlgebra ℚ G →+* E), IsHughesEmb Γ := by
  choose D _ γ hγ using h
  obtain ⟨E, _, Γ, -, hΓ, -⟩ := exists_hughesEmb_of_directed hH hG D γ hγ (fun _ _ => 0)
    fun _ _ _ => by simp
  exact ⟨E, _, Γ, hΓ⟩

/-- **The closure operator is local.** Let `G` be the directed union of subgroups `H_i` that contain
`A` and `x`. If `x` is in the closure of `A` in `G`, then it is in the closure of `A` in some
`H_i`. -/
theorem exists_mem_hughesClosure_of_directed {G : Type u} [Group G] {ι : Type u} [Preorder ι]
    [Nonempty ι] [IsDirectedOrder ι] {H : ι → Subgroup G} (hH : Monotone H)
    (hG : ∀ g, ∃ i, g ∈ H i) {A : Set G} {x : G} (hx : ∀ i, x ∈ H i)
    (h : x ∈ hughesClosure A) : ∃ i, (⟨x, hx i⟩ : H i) ∈ hughesClosure {a : H i | (a : G) ∈ A} := by
  by_contra! h'
  choose D _ γ δ hγ hδ hA hx' using fun i => exists_derivation_of_notMem (h' i)
  obtain ⟨E, _, Γ, δ', hΓ, hδ', h₀, h₁⟩ := exists_hughesEmb_of_directed hH hG D γ hγ δ hδ
  have h₂ := hΓ.eq_zero_of_mem hδ' (fun a ha => h₀ a fun i hi => hA i _ ha) h
  rw [h₁ x fun i _ => hx' i] at h₂
  exact one_ne_zero h₂

end P0038
