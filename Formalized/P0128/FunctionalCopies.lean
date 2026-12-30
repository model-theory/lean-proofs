module

public import Formalized.P0128.Copies
public import Formalized.P0128.Functionals

/-!
# P0128: common solutions and independent copies in spaces with functionals

This file contains the linear algebra behind the theorem that the theory of spaces with alternating
forms and linear functionals is simple. The two theorems are those of `Formalized.P0128.Copies`,
with functionals. Let `W` be an infinite space with the property (S).

* `P0128.MixedForms.Separates.exists_common_copy`: let `d` be a finite tuple, and let `c₀, c₁, …` be
  tuples of `W` that are isometric to `d`. Let `a` be a finite tuple such that the common vectors of
  the subspaces `⟨a⟩` and `⟨d⟩` correspond to the same vectors in all subspaces `⟨cₗ⟩`. Then for
  every `n` there are `n` indices `l` and one tuple `x` such that `(x, cₗ)` is isometric to `(a, d)`
  for all of these indices `l`.
* `P0128.MixedForms.Separates.exists_independent_copy`: for finite tuples `a`, `b` and `d` there is
  a tuple `x` such that `(x, b)` is isometric to `(a, b)`, and `⟨x⟩ ∩ ⟨d⟩ ⊆ ⟨b⟩`.

The proofs are the same as without functionals. On the sum `V × W` of two spaces one takes the
functionals `(x, u) ↦ fⱼ(x) + fⱼ(u)` together with the forms of `P0128.Forms.twist`.
-/

@[expose] public section

namespace P0128

open Module Finset

variable {K : Type*} [Field K] {I J : Type*} {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Let `ρ : W → V` be a linear map between spaces with forms and functionals. We take the forms
`P0128.Forms.twist` on `V × W` and the functionals `(x, u) ↦ fⱼ(x) + fⱼ(u)`. -/
def MixedForms.twist (F : MixedForms K I J V) (H : MixedForms K I J W) (ρ : W →ₗ[K] V) :
    MixedForms K I J (V × W) where
  toForms := F.toForms.twist H.toForms ρ
  f j := (F.f j).coprod (H.f j)

variable {F : MixedForms K I J V} {H : MixedForms K I J W} {ρ : W →ₗ[K] V}

/-- The second space is a subspace of the sum. -/
theorem mixedIsometric_inr {ι : Type*} [Fintype ι] (v : ι → W) :
    MixedIsometric H (F.twist H ρ) v fun k => (0, v k) :=
  ⟨isometric_inr v, fun j k => by simp [MixedForms.twist]⟩

/-- Let `T : V → W` be a linear map, and let `π` be a projection of `V` onto a subspace on which `T`
is an isometry with the left inverse `ρ`. Then `w ↦ (w - π w, T (π w))` is an embedding of the first
space into the sum. -/
theorem mixedIsometric_twist {T : V →ₗ[K] W} {π : V →ₗ[K] V} (hρ : ∀ x, ρ (T (π x)) = π x)
    (hT : ∀ i x y, H.B i (T (π x)) (T (π y)) = F.B i (π x) (π y))
    (hT' : ∀ j x, H.f j (T (π x)) = F.f j (π x)) {ι : Type*} [Fintype ι] (v : ι → V) :
    MixedIsometric F (F.twist H ρ) v fun k => (v k - π (v k), T (π (v k))) :=
  ⟨isometric_twist hρ hT v, fun j k => by simp [MixedForms.twist, hT']⟩

variable [Finite K] [Fintype I] [Fintype J] [Infinite W] {α β δ : Type*} [Fintype α] [Fintype β]
  [Fintype δ]

/-- **Common solutions.** Let `(a, d)` be a finite tuple in a space with forms and functionals, and
let `c 0, c 1, …` be tuples of an infinite space with (S) that are isometric to `d`. Suppose that
every vector that is a linear combination of `a` and also a linear combination of `d` corresponds to
the same vector for all tuples `c l`. Then for every `n` there are `n` indices `l` and one tuple `x`
such that `(x, c l)` is isometric to `(a, d)` for all of these indices. -/
theorem MixedForms.Separates.exists_common_copy (hH : H.Separates) (a : α → V) (d : β → V)
    (c : ℕ → β → W) (hc : ∀ l, MixedIsometric F H d (c l))
    (h : ∀ (s : α → K) (t : β → K), ∑ i, s i • a i = ∑ i, t i • d i →
      ∀ l l', ∑ i, t i • c l i = ∑ i, t i • c l' i) (n : ℕ) :
    ∃ (s : Finset ℕ) (x : α → W), #s = n ∧
      ∀ l ∈ s, MixedIsometric F H (Sum.elim a d) (Sum.elim x (c l)) := by
  classical
  choose T hT using fun l => (hc l).toIsometric.exists_linearMap
  let D := Submodule.span K (Set.range d)
  let A := Submodule.span K (Set.range a)
  have hD : ∀ x ∈ D, ∃ t : β → K, ∑ i, t i • d i = x := fun x hx =>
    (Submodule.mem_span_range_iff_exists_fun K).1 hx
  have hTD : ∀ l (t : β → K), T l (∑ i, t i • d i) = ∑ i, t i • c l i := fun l t => by
    simp only [map_sum, map_smul, hT]
  have : FiniteDimensional K D := FiniteDimensional.span_of_finite K (Set.finite_range d)
  -- a common retraction for `n` of the maps, and a projection onto the span of `d`
  obtain ⟨s, ρ, hs, hρ⟩ := exists_retraction T D (fun l x hx h0 => by
    obtain ⟨t, rfl⟩ := hD x hx
    exact ((hc l).lin t).2 ((hTD l t).symm.trans h0)) n
  obtain ⟨π, hπ, hπD, hπA⟩ := exists_projection A D
  -- `(a, d)` is isometric to `(y l, (0, c l))`, and `y l` does not depend on `l`
  have h₁ : ∀ l ∈ s, MixedIsometric F (F.twist H ρ) (Sum.elim a d)
      fun k => (Sum.elim a d k - π (Sum.elim a d k), T l (π (Sum.elim a d k))) := fun l hl => by
    refine mixedIsometric_twist (fun x => hρ l hl _ (hπD x)) (fun i x y => ?_) (fun j x => ?_) _
    · obtain ⟨t, ht⟩ := hD _ (hπD x)
      obtain ⟨t', ht'⟩ := hD _ (hπD y)
      rw [← ht, ← ht', hTD, hTD, (hc l).form_sum]
    · obtain ⟨t, ht⟩ := hD _ (hπD x)
      rw [← ht, hTD, (hc l).func_sum]
  have h₂ : ∀ l l' k, T l (π (a k)) = T l' (π (a k)) := fun l l' k => by
    obtain ⟨t, ht⟩ := hD _ (hπD (a k))
    obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
      (hπA _ (Submodule.subset_span ⟨k, rfl⟩))
    rw [← ht, hTD, hTD]
    exact h u t (hu.trans ht.symm) l l'
  -- the tuple in `V × W` is isometric to a tuple of `W`
  obtain ⟨x, hx⟩ := ((mixedIsometric_inr (F := F) (H := H) (ρ := ρ)
    fun q : s × β => c q.1 q.2).symm).exists_extend_tuple hH
      fun k => (a k - π (a k), T 0 (π (a k)))
  refine ⟨s, x, hs, fun l hl => (h₁ l hl).trans ?_⟩
  convert hx.comp (Sum.elim (fun k => Sum.inr k) fun k => Sum.inl (⟨l, hl⟩, k)) using 1
  · ext k : 1
    rcases k with k | k
    · simp [h₂ l 0]
    · simp [hπ _ (Submodule.subset_span ⟨k, rfl⟩ : d k ∈ D), hT]
  · ext (k | k) <;> rfl

/-- **Independent copies.** Let `a`, `b` and `d` be finite tuples of an infinite space with (S).
Then there is a tuple `x` such that `(x, b)` is isometric to `(a, b)` and such that every vector
that is a linear combination of `x` and also a linear combination of `d` is a linear combination of
`b`. More precisely, it is the same linear combination of `a`. -/
theorem MixedForms.Separates.exists_independent_copy (hH : H.Separates) (a : α → W) (b : β → W)
    (d : δ → W) : ∃ x : α → W, MixedIsometric H H (Sum.elim a b) (Sum.elim x b) ∧
      ∀ (s : α → K) (t : δ → K), ∑ i, s i • x i = ∑ i, t i • d i →
        ∑ i, s i • a i = ∑ i, t i • d i ∧
          ∑ i, s i • a i ∈ Submodule.span K (Set.range b) := by
  obtain ⟨π, hπ, hπB, -⟩ := exists_projection ⊥ (Submodule.span K (Set.range b))
  have h₁ := mixedIsometric_twist (F := H) (H := H) (ρ := LinearMap.id) (T := LinearMap.id)
    (π := π) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (Sum.elim a b)
  obtain ⟨x, hx⟩ := ((mixedIsometric_inr (F := H) (H := H) (ρ := LinearMap.id)
    (Sum.elim b d)).symm).exists_extend_tuple hH fun k => (a k - π (a k), π (a k))
  refine ⟨x, h₁.trans ?_, fun s t hst => ?_⟩
  · convert hx.comp (Sum.elim (fun k => Sum.inr k) fun k => Sum.inl (Sum.inl k)) using 1
    · ext k : 1
      rcases k with k | k
      · simp
      · simp [hπ _ (Submodule.subset_span ⟨k, rfl⟩ : b k ∈ Submodule.span K (Set.range b))]
    · ext (k | k) <;> rfl
  · have h₂ := (hx.toIsometric.sum_eq_sum_iff (Sum.elim 0 s) (Sum.elim (Sum.elim 0 t) 0)).2
      (by simpa using hst)
    have h₃ : ∑ i, s i • (a i - π (a i), π (a i)) = ∑ i, t i • ((0, d i) : W × W) := by
      simpa [← Prod.zero_eq_mk] using h₂
    obtain ⟨h₄, h₅⟩ := Prod.ext_iff.1 h₃
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_zero, Finset.sum_const_zero,
      smul_sub, Finset.sum_sub_distrib, sub_eq_zero] at h₄ h₅
    refine ⟨h₄.trans h₅, h₄ ▸ ?_⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hπB _)

end P0128
