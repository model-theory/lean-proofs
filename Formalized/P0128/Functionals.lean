module

public import Formalized.P0128.Forms
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# P0128: vector spaces with alternating forms and linear functionals

Let `K` be a finite field and let `I` and `J` be finite sets. We consider vector spaces `V` over `K`
with alternating bilinear forms `Bᵢ`, for `i ∈ I`, and linear functionals `fⱼ`, for `j ∈ J`. The
axiom (S) for such a space says: for every family `(aᵢ)` of vectors and every family `(lⱼ)` of
scalars that are not all zero there is a vector `x` with `∑ᵢ Bᵢ(x, aᵢ) + ∑ⱼ lⱼ fⱼ(x) ≠ 0`
(`P0128.MixedForms.Separates`). Without functionals this is the axiom of `Formalized.P0128.Forms`,
and the proofs in this file are similar to those in that file.

* `P0128.MixedForms.Separates.infinite`: if there are a form and a functional, then a space with (S)
  is infinite.
* `P0128.MixedForms.Separates.infinite_values`: the extension property. In an infinite space with
  (S) the values of the functionals at a new vector, and the values of the forms between this vector
  and given linearly independent vectors, can be prescribed.
* `P0128.MixedIsometric`: two finite tuples are isometric if they satisfy the same linear equations
  and if the forms and the functionals have the same values at their entries.
* `P0128.MixedIsometric.exists_extend`, `P0128.MixedIsometric.exists_extend_tuple`: if two finite
  tuples are isometric, and if the second space is infinite and satisfies (S), then every extension
  of the first tuple is isometric to an extension of the second one.
-/

@[expose] public section

namespace P0128

open Module

/-- Alternating bilinear forms `Bᵢ`, for `i ∈ I`, and linear functionals `fⱼ`, for `j ∈ J`, on a
vector space `V` over `K`. -/
structure MixedForms (K : Type*) [Field K] (I J : Type*) (V : Type*) [AddCommGroup V] [Module K V]
    extends Forms K I V where
  /-- The functionals. -/
  f : J → V →ₗ[K] K

variable {K : Type*} [Field K] {I J : Type*} {V W X : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]

/-- The axiom (S): for every family `(aᵢ)` of vectors and every family `(lⱼ)` of scalars that are
not all zero there is a vector `x` with `∑ᵢ Bᵢ(x, aᵢ) + ∑ⱼ lⱼ fⱼ(x) ≠ 0`. -/
def MixedForms.Separates [Fintype I] [Fintype J] (F : MixedForms K I J V) : Prop :=
  ∀ (a : I → V) (l : J → K), a ≠ 0 ∨ l ≠ 0 → ∃ x, ∑ i, F.B i x (a i) + ∑ j, l j * F.f j x ≠ 0

/-! ### Consequences of (S) -/

/-- **Duality.** Linear functionals `gₖ` have the values `eₖ` at some vector, if every linear
relation between the functionals also holds for the numbers `eₖ`. -/
theorem exists_forall_apply_eq {κ : Type*} [Fintype κ] (g : κ → V →ₗ[K] K) (e : κ → K)
    (h : ∀ c : κ → K, (∀ x, ∑ k, c k * g k x = 0) → ∑ k, c k * e k = 0) :
    ∃ x, ∀ k, g k x = e k := by
  classical
  suffices hmem : e ∈ LinearMap.range (LinearMap.pi g) by
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, fun k => congrFun hx k⟩
  by_contra hne
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem hne
  have hfc (y : κ → K) : f y = ∑ k, f (fun k' => if k = k' then 1 else 0) * y k := by
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, mul_comm]
  exact hf ((hfc e).trans (h _ fun x => (hfc _).symm.trans (hf' ⟨x, rfl⟩)))

section Separates

variable [Fintype I] [Fintype J] {F : MixedForms K I J V}

/-- Let `v` be a finite tuple in a space with (S), let `e i` be tuples of scalars that satisfy all
linear equations that hold for `v`, and let `d` be any tuple of scalars. Then there is a vector `x`
with `Bᵢ(x, vₖ) = e i k` and `fⱼ(x) = d j`. -/
theorem MixedForms.Separates.exists_values (h : F.Separates) {ι : Type*} [Fintype ι] (v : ι → V)
    (e : I → ι → K) (d : J → K)
    (he : ∀ i (c : ι → K), ∑ k, c k • v k = 0 → ∑ k, c k * e i k = 0) :
    ∃ x : V, (∀ i k, F.B i x (v k) = e i k) ∧ ∀ j, F.f j x = d j := by
  obtain ⟨x, hx⟩ := exists_forall_apply_eq (κ := (I × ι) ⊕ J)
    (Sum.elim (fun q => (F.B q.1).flip (v q.2)) F.f) (Sum.elim (fun q => e q.1 q.2) d)
    fun c hc => by
      have h0 : (fun i => ∑ k, c (.inl (i, k)) • v k) = 0 ∧ c ∘ Sum.inr = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := h _ _ (not_and_or.1 hne)
        exact hx (by simpa [map_sum, Fintype.sum_prod_type] using hc x)
      have h₁ (j : J) : c (.inr j) = 0 := congrFun h0.2 j
      simp [Fintype.sum_prod_type, h₁, fun i => he i _ (congrFun h0.1 i)]
  exact ⟨x, fun i k => hx (.inl (i, k)), fun j => hx (.inr j)⟩

/-- **There are no finite spaces.** If there are a form and a functional, then a space with (S) is
infinite. In a finite space of dimension `d` the values of `n` forms at a basis and the values of
`m` functionals could be prescribed, and so `n d + m ≤ d`. -/
theorem MixedForms.Separates.infinite [Nonempty I] [Nonempty J] (h : F.Separates) :
    Infinite V := by
  by_contra hV
  rw [not_infinite_iff_finite] at hV
  let b := finBasis K V
  let Φ : V →ₗ[K] ((I × Fin (finrank K V)) ⊕ J → K) :=
    LinearMap.pi (Sum.elim (fun q => (F.B q.1).flip (b q.2)) F.f)
  have hΦ : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.2 fun y => by
    obtain ⟨x, hx, hx'⟩ := h.exists_values b (fun i k => y (.inl (i, k))) (fun j => y (.inr j))
      fun i c hc => by simp [Fintype.linearIndependent_iff.1 b.linearIndependent c hc]
    exact ⟨x, funext fun | .inl q => hx q.1 q.2 | .inr j => hx' j⟩
  have h₁ := LinearMap.finrank_range_le Φ
  rw [hΦ, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin] at h₁
  have h₂ := Nat.le_mul_of_pos_left (finrank K V) (Fintype.card_pos (α := I))
  have h₃ : 0 < Fintype.card J := Fintype.card_pos
  omega

/-- **The extension property.** In an infinite space with (S) there are infinitely many vectors `x`
as in `P0128.MixedForms.Separates.exists_values`. -/
theorem MixedForms.Separates.infinite_values [Finite K] [Infinite V] (h : F.Separates) {ι : Type*}
    [Fintype ι] (v : ι → V) (e : I → ι → K) (d : J → K)
    (he : ∀ i (c : ι → K), ∑ k, c k • v k = 0 → ∑ k, c k * e i k = 0) :
    {x : V | (∀ i k, F.B i x (v k) = e i k) ∧ ∀ j, F.f j x = d j}.Infinite := by
  obtain ⟨x₀, hx₀, hx₀'⟩ := h.exists_values v e d he
  -- there are infinitely many vectors with the same values, and we shift them
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber
    fun x : V => ((fun i k => F.B i x (v k), fun j => F.f j x) : (I → ι → K) × (J → K))
  have hy' := Set.infinite_coe_iff.1 hy
  obtain ⟨x₁, hx₁⟩ := hy'.nonempty
  refine (hy'.image (f := fun x => x - x₁ + x₀) fun x _ x' _ hxx' => by simpa using hxx').mono ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hx.trans hx₁.symm)
  refine ⟨fun i k => ?_, fun j => ?_⟩
  · have h₃ : F.B i x (v k) = F.B i x₁ (v k) := congrFun (congrFun h₁ i) k
    simp [h₃, hx₀]
  · have h₃ : F.f j x = F.f j x₁ := congrFun h₂ j
    simp [h₃, hx₀']

end Separates

/-! ### Isometric tuples -/

/-- The tuples `v` and `w` are isometric: they satisfy the same linear equations, and the forms and
the functionals have the same values at their entries. In other words, there is an isomorphism
between the subspaces that they generate that maps `v` to `w` and preserves the forms and the
functionals. -/
structure MixedIsometric (F : MixedForms K I J V) (H : MixedForms K I J W) {ι : Type*} [Fintype ι]
    (v : ι → V) (w : ι → W) : Prop extends Isometric F.toForms H.toForms v w where
  func : ∀ j k, F.f j (v k) = H.f j (w k)

namespace MixedIsometric

variable {F : MixedForms K I J V} {H : MixedForms K I J W} {E : MixedForms K I J X} {ι κ : Type*}
  [Fintype ι] [Fintype κ] {v : ι → V} {w : ι → W} {x : ι → X}

theorem refl (F : MixedForms K I J V) (v : ι → V) : MixedIsometric F F v v :=
  ⟨.refl _ v, fun _ _ => rfl⟩

theorem symm (h : MixedIsometric F H v w) : MixedIsometric H F w v :=
  ⟨h.toIsometric.symm, fun j k => (h.func j k).symm⟩

theorem trans (h : MixedIsometric F H v w) (h' : MixedIsometric H E w x) :
    MixedIsometric F E v x :=
  ⟨h.toIsometric.trans h'.toIsometric, fun j k => (h.func j k).trans (h'.func j k)⟩

/-- Both tuples can be reindexed, and entries can be left out or repeated. -/
theorem comp (h : MixedIsometric F H v w) (g : κ → ι) : MixedIsometric F H (v ∘ g) (w ∘ g) :=
  ⟨h.toIsometric.comp g, fun j k => h.func j (g k)⟩

/-- The functionals have the same values at linear combinations. -/
theorem func_sum (h : MixedIsometric F H v w) (j : J) (c : ι → K) :
    F.f j (∑ k, c k • v k) = H.f j (∑ k, c k • w k) := by
  simp only [map_sum, map_smul, h.func]

/-- Suppose that the tuples `v` and `w` are isometric and that the second space is infinite and
satisfies (S). If `b` is a vector of the first space that is no linear combination of `v`, then
there are infinitely many vectors `c` of the second space such that the longer tuples `(v, b)` and
`(w, c)` are isometric. -/
theorem infinite_extend [Finite K] [Fintype I] [Fintype J] [Infinite W] (hH : H.Separates)
    (h : MixedIsometric F H v w) {b : V} (hb : ¬ ∃ d : ι → K, b = ∑ k, d k • v k) :
    {c : W | MixedIsometric F H (Sum.elim v fun _ : Unit => b)
      (Sum.elim w fun _ : Unit => c)}.Infinite := by
  have hinf := hH.infinite_values w (fun i k => F.B i b (v k)) (fun j => F.f j b) fun i c hc => by
    have h0 : F.B i b (∑ k, c k • v k) = 0 := by rw [(h.lin c).2 hc, map_zero]
    simpa [map_sum] using h0
  have hfin : (Set.range fun d : ι → K => ∑ k, d k • w k).Finite := Set.finite_range _
  refine (hinf.sdiff hfin).mono ?_
  rintro c ⟨⟨hc, hc'⟩, hcw⟩
  refine ⟨h.toIsometric.elim_unit hc fun d =>
    ⟨fun hd => (hb ⟨d, hd⟩).elim, fun hd => (hcw ⟨d, hd.symm⟩).elim⟩, ?_⟩
  rintro j (k | _)
  exacts [h.func j k, (hc' j).symm]

/-- **The one-step extension.** Suppose that the tuples `v` and `w` are isometric and that the
second space is infinite and satisfies (S). Then for every vector `b` of the first space there is a
vector `c` of the second one such that the longer tuples `(v, b)` and `(w, c)` are isometric. -/
theorem exists_extend [Finite K] [Fintype I] [Fintype J] [Infinite W] (hH : H.Separates)
    (h : MixedIsometric F H v w) (b : V) :
    ∃ c : W, MixedIsometric F H (Sum.elim v fun _ : Unit => b) (Sum.elim w fun _ : Unit => c) := by
  by_cases hb : ∃ d : ι → K, b = ∑ k, d k • v k
  · obtain ⟨d, rfl⟩ := hb
    refine ⟨∑ k, d k • w k,
      h.toIsometric.elim_unit (fun i k => ?_) fun c => h.toIsometric.sum_eq_sum_iff d c, ?_⟩
    · simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h.form]
    · rintro j (k | _)
      · exact h.func j k
      · exact h.func_sum j d
  · exact (h.infinite_extend hH hb).nonempty

/-- The one-step extension for tuples that consist of two parts. -/
theorem exists_snoc [Finite K] [Fintype I] [Fintype J] [Infinite W] (hH : H.Separates) {m : ℕ}
    {xs : Fin m → V} {ys : Fin m → W} (h : MixedIsometric F H (Sum.elim v xs) (Sum.elim w ys))
    (b : V) : ∃ c : W, MixedIsometric F H (Sum.elim v (Fin.snoc xs b : Fin (m + 1) → V))
      (Sum.elim w (Fin.snoc ys c : Fin (m + 1) → W)) := by
  obtain ⟨c, hc⟩ := h.exists_extend hH b
  refine ⟨c, ?_⟩
  convert hc.comp (Sum.elim (Sum.inl ∘ Sum.inl)
    (Fin.snoc (Sum.inl ∘ Sum.inr) (Sum.inr ()))) using 1
  · ext (j | j)
    · rfl
    · induction j using Fin.lastCases <;> simp
  · ext (j | j)
    · rfl
    · induction j using Fin.lastCases <;> simp

/-- **Extension by a finite tuple.** Suppose that the tuples `v` and `w` are isometric and that the
second space is infinite and satisfies (S). Then for every finite tuple `y` of the first space there
is a tuple `z` of the second one such that `(v, y)` and `(w, z)` are isometric. -/
theorem exists_extend_tuple [Finite K] [Fintype I] [Fintype J] [Infinite W] (hH : H.Separates)
    (h : MixedIsometric F H v w) (y : κ → V) :
    ∃ z : κ → W, MixedIsometric F H (Sum.elim v y) (Sum.elim w z) := by
  suffices key : ∀ (n : ℕ) (y : Fin n → V),
      ∃ z : Fin n → W, MixedIsometric F H (Sum.elim v y) (Sum.elim w z) by
    let e := Fintype.equivFin κ
    obtain ⟨z, hz⟩ := key _ (y ∘ e.symm)
    refine ⟨z ∘ e, ?_⟩
    have := hz.comp (Sum.map id e)
    rwa [Sum.elim_comp_map, Sum.elim_comp_map, Function.comp_assoc, e.symm_comp_self] at this
  intro n
  induction n with
  | zero =>
    refine fun y => ⟨Fin.elim0, ?_⟩
    convert h.comp (Sum.elim id Fin.elim0) using 1 <;> ext (j | j)
    exacts [rfl, j.elim0, rfl, j.elim0]
  | succ n ih =>
    intro y
    obtain ⟨z, hz⟩ := ih (y ∘ Fin.castSucc)
    obtain ⟨c, hc⟩ := hz.exists_snoc hH (y (Fin.last n))
    refine ⟨Fin.snoc z c, ?_⟩
    rwa [show (Fin.snoc (y ∘ Fin.castSucc) (y (Fin.last n)) : Fin (n + 1) → V) = y from
      Fin.snoc_init_self y] at hc

end MixedIsometric

end P0128
