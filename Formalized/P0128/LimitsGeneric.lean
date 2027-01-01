module

public import Formalized.P0128.Forms
public import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# P0128: generic alternating maps

Let `K` be a finite field, let `V` and `W` be vector spaces over `K`, and let `r` be a natural
number. An alternating map `C : V^(r+1) → W` is *generic* (`P0128.IsGenericMap`) if `V` is infinite
and if for every finite subspace `A` of `V` every alternating map `A^r → W` has the form
`(a₁, …, a_r) ↦ C(x, a₁, …, a_r)` for some `x` in `V`. In the paper the number of variables is
`k = r + 1`.

* `P0128.GenericUpTo C d` is the statement `(G_d)` of the paper: the condition for the subspaces `A`
  of dimension at most `d`. The map `C` is generic if and only if `V` is infinite and `(G_d)` is
  true for all `d` (`P0128.isGenericMap_iff`).
* `P0128.genericUpTo_iff`: instead of the subspaces `A` one can take the injective linear maps
  `Kᵐ → V` for `m ≤ d`. In this form the statement will be written as a sentence.
* `P0128.GenericUpTo.finrank_le`: **a large finite space does not satisfy `(G_{r+2})`**, except for
  one form in two variables. Let `V` have finite dimension, and let `(G_{r+2})` be true. If `r ≥ 1`
  and `W` has finite dimension at least `2`, or if `r ≥ 2` and `W ≠ 0`, then the dimension of `V` is
  at most `2r` (Proposition 7.2).
* `P0128.isGenericMap_iff_separates`: for two variables and `W = K^w`, a map is generic if and only
  if `V` is infinite and the components of the map satisfy the condition (S) for `w` alternating
  forms (Lemma 2.1).
-/

@[expose] public section

namespace P0128

open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {r : ℕ}

/-- An alternating map `C : V^(r+1) → W` is **generic** if `V` is infinite and if for every finite
subspace `A` of `V` every alternating map `δ : A^r → W` has the form
`(a₁, …, a_r) ↦ C(x, a₁, …, a_r)` for some `x` in `V`. -/
structure IsGenericMap (C : V [⋀^Fin (r + 1)]→ₗ[K] W) : Prop where
  infinite : Infinite V
  exists_eq : ∀ A : Submodule K V, Finite A → ∀ δ : A [⋀^Fin r]→ₗ[K] W,
    ∃ x : V, ∀ a : Fin r → A, C (Fin.cons x fun i => (a i : V)) = δ a

/-- The statement `(G_d)`: for every finite subspace `A` of `V` of dimension at most `d` every
alternating map `δ : A^r → W` has the form `(a₁, …, a_r) ↦ C(x, a₁, …, a_r)` for some `x` in `V`. -/
def GenericUpTo (C : V [⋀^Fin (r + 1)]→ₗ[K] W) (d : ℕ) : Prop :=
  ∀ A : Submodule K V, Finite A → finrank K A ≤ d → ∀ δ : A [⋀^Fin r]→ₗ[K] W,
    ∃ x : V, ∀ a : Fin r → A, C (Fin.cons x fun i => (a i : V)) = δ a

theorem GenericUpTo.mono {C : V [⋀^Fin (r + 1)]→ₗ[K] W} {d d' : ℕ} (h : GenericUpTo C d')
    (hd : d ≤ d') : GenericUpTo C d :=
  fun A hA hA' => h A hA (hA'.trans hd)

/-- The statement `(G_d)` does not change if one replaces `W` by an isomorphic space. -/
theorem GenericUpTo.comp_equiv {W' : Type*} [AddCommGroup W'] [Module K W']
    {C : V [⋀^Fin (r + 1)]→ₗ[K] W} {d : ℕ} (h : GenericUpTo C d) (e : W ≃ₗ[K] W') :
    GenericUpTo (e.toLinearMap.compAlternatingMap C) d := fun A hA hd δ => by
  obtain ⟨x, hx⟩ := h A hA hd (e.symm.toLinearMap.compAlternatingMap δ)
  exact ⟨x, fun a => by simp [hx a]⟩

/-- A map is generic if and only if `V` is infinite and `(G_d)` is true for all `d`. -/
theorem isGenericMap_iff {C : V [⋀^Fin (r + 1)]→ₗ[K] W} :
    IsGenericMap C ↔ Infinite V ∧ ∀ d, GenericUpTo C d :=
  ⟨fun h => ⟨h.infinite, fun _ A hA _ => h.exists_eq A hA⟩,
    fun h => ⟨h.1, fun A hA => h.2 _ A hA le_rfl⟩⟩

/-- **`(G_d)` with maps instead of subspaces.** The statement `(G_d)` says that for all injective
linear maps `a : Kᵐ → V` with `m ≤ d` and all alternating maps `δ : (Kᵐ)^r → W` there is an `x` in
`V` with `C(x, a(c₁), …, a(c_r)) = δ(c₁, …, c_r)` for all `cᵢ` in `Kᵐ`. -/
theorem genericUpTo_iff [Finite K] {C : V [⋀^Fin (r + 1)]→ₗ[K] W} {d : ℕ} :
    GenericUpTo C d ↔ ∀ m ≤ d, ∀ a : (Fin m → K) →ₗ[K] V, Function.Injective a →
      ∀ δ : (Fin m → K) [⋀^Fin r]→ₗ[K] W,
        ∃ x : V, ∀ c : Fin r → Fin m → K, C (Fin.cons x (a ∘ c)) = δ c := by
  constructor
  · intro h m hm a ha δ
    let e := LinearEquiv.ofInjective a ha
    obtain ⟨x, hx⟩ := h (LinearMap.range a) (Finite.of_equiv _ e.toEquiv)
      (by rw [← e.finrank_eq, finrank_fin_fun]; exact hm) (δ.compLinearMap e.symm)
    refine ⟨x, fun c => (hx fun i => e (c i)).trans ?_⟩
    simp
  · intro h A hA hd δ
    let e := (Module.finBasis K A).equivFun
    obtain ⟨x, hx⟩ := h _ hd (A.subtype ∘ₗ e.symm)
      (A.injective_subtype.comp e.symm.injective) (δ.compLinearMap e.symm)
    refine ⟨x, fun a => ?_⟩
    have := hx fun i => e (a i)
    simpa [Function.comp_def] using this

/-! ### Finite spaces -/

/-- Linearly independent vectors have coordinates: there is a linear map to `K^ι` that maps them to
the standard basis. -/
theorem exists_coordinates {ι : Type*} [Finite ι] [DecidableEq ι] {v : ι → V}
    (hv : LinearIndependent K v) : ∃ g : V →ₗ[K] ι → K, ∀ i, g (v i) = Pi.single i 1 := by
  have := Fintype.ofFinite ι
  obtain ⟨g, hg⟩ := (Fintype.linearCombination K v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hv))
  exact ⟨g, fun i => by simpa using LinearMap.congr_fun hg (Pi.single i 1)⟩

/-- **Alternating forms with given values.** Let `v` be a finite family of linearly independent
vectors, and let `v_{t(1)}, …, v_{t(n)}` be different members of it. There is an alternating map
`δ : V^n → K` with the value `1` at this tuple that is `0` if one of its arguments is another member
of the family. It is a determinant of linear functionals. -/
theorem exists_alternating {ι : Type*} [Finite ι] {v : ι → V} (hv : LinearIndependent K v) {n : ℕ}
    {t : Fin n → ι} (ht : Function.Injective t) :
    ∃ δ : V [⋀^Fin n]→ₗ[K] K, δ (v ∘ t) = 1 ∧
      ∀ (u : Fin n → V) (j : Fin n) (i : ι), i ∉ Set.range t → u j = v i → δ u = 0 := by
  classical
  obtain ⟨g, hg⟩ := exists_coordinates hv
  refine ⟨(Matrix.detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).compLinearMap
    (LinearMap.funLeft K K t ∘ₗ g), ?_, fun u j i hi hj => ?_⟩
  · have : (fun i => (LinearMap.funLeft K K t ∘ₗ g) ((v ∘ t) i)) =
        (1 : Matrix (Fin n) (Fin n) K) := by
      ext i j
      simp [LinearMap.funLeft_apply, hg, Matrix.one_apply, Pi.single_apply, ht.eq_iff, eq_comm]
    rw [AlternatingMap.compLinearMap_apply, this]
    exact Matrix.det_one
  · rw [AlternatingMap.compLinearMap_apply]
    refine AlternatingMap.map_coord_zero _ j (funext fun l => ?_)
    have : t l ≠ i := fun h => hi ⟨l, h⟩
    simp [LinearMap.funLeft_apply, hj, hg, this]

/-- **Comparison of dimensions.** Let `B` and `B'` be two bilinear forms on a space `V` of finite
dimension such that `B(·, y) + B'(·, y') = 0` is possible only for `y` and `y'` in the subspace `S`.
Then the dimension of `V` is at most twice the dimension of `S`. -/
theorem finrank_le_of_forall_mem [FiniteDimensional K V] (B B' : V →ₗ[K] V →ₗ[K] K)
    (S : Submodule K V) (h : ∀ y y', (∀ x, B x y + B' x y' = 0) → y ∈ S ∧ y' ∈ S) :
    finrank K V ≤ 2 * finrank K S := by
  let Φ : V × V →ₗ[K] V →ₗ[K] K := B.flip.coprod B'.flip
  have hker : LinearMap.ker Φ ≤ S.prod S := fun p hp =>
    Submodule.mem_prod.2 (h p.1 p.2 fun x => LinearMap.congr_fun (LinearMap.mem_ker.1 hp) x)
  have h₁ := LinearMap.finrank_range_add_finrank_ker Φ
  have h₂ := Submodule.finrank_mono hker
  have h₃ := Submodule.finrank_le (LinearMap.range Φ)
  have h₄ : finrank K (V →ₗ[K] K) = finrank K V := Subspace.dual_finrank_eq
  have h₅ : finrank K (S.prod S) = finrank K S + finrank K S :=
    (S.prodEquiv S).finrank_eq.trans finrank_prod
  rw [finrank_prod] at h₁
  omega

private theorem finrank_span_range_le {n : ℕ} (v : Fin n → V) :
    finrank K (Submodule.span K (Set.range v)) ≤ n :=
  (finrank_range_le_card v).trans_eq (Fintype.card_fin n)

/-- The bilinear form `(x, y) ↦ D(x, y, z₁, …, z_s)`. -/
def slotForm {s : ℕ} (D : V [⋀^Fin (s + 2)]→ₗ[K] K) (z : Fin s → V) : V →ₗ[K] V →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y => D (Fin.cons x (Fin.cons y z)))
    (fun x x' _ => D.toMultilinearMap.cons_add _ x x')
    (fun c x _ => D.toMultilinearMap.cons_smul _ c x)
    (fun x y y' => (D.curryLeft x).toMultilinearMap.cons_add z y y')
    (fun c x y => (D.curryLeft x).toMultilinearMap.cons_smul z c y)

/-- `(G_d)` for alternating maps that are given on the whole space. -/
theorem GenericUpTo.exists_forall_mem {C : V [⋀^Fin (r + 1)]→ₗ[K] W} {d : ℕ}
    (hC : GenericUpTo C d) {A : Submodule K V} (hA : Finite A) (hd : finrank K A ≤ d)
    (δ : V [⋀^Fin r]→ₗ[K] W) :
    ∃ x, ∀ a : Fin r → V, (∀ i, a i ∈ A) → C (Fin.cons x a) = δ a := by
  obtain ⟨x, hx⟩ := hC A hA hd (δ.compLinearMap A.subtype)
  exact ⟨x, fun a ha => hx fun i => ⟨a i, ha i⟩⟩

/-- The common part of the two cases of Proposition 7.2. The two bilinear forms are
`l(C(x, y, z))` and `l'(C(x, y, z'))`. -/
private theorem GenericUpTo.finrank_le_aux [Finite K] [FiniteDimensional K V] {s : ℕ}
    {C : V [⋀^Fin (s + 2)]→ₗ[K] W} (hC : GenericUpTo C (s + 3)) (l l' : W →ₗ[K] K)
    (z z' : Fin s → V) (S : Submodule K V) (hS : finrank K S ≤ s + 1) (hz : ∀ i, z i ∈ S)
    (hz' : ∀ i, z' i ∈ S)
    (h : ∀ y y', y ∉ S ∨ y' ∉ S → ∃ (w : W) (δ : V [⋀^Fin (s + 1)]→ₗ[K] K),
      δ (Fin.cons y z) * l w + δ (Fin.cons y' z') * l' w ≠ 0) :
    finrank K V ≤ 2 * finrank K S := by
  refine finrank_le_of_forall_mem (slotForm (l.compAlternatingMap C) z)
    (slotForm (l'.compAlternatingMap C) z') S fun y y' hy => ?_
  by_contra hne
  obtain ⟨w, δ, hδ⟩ := h y y' (by tauto)
  -- all vectors that occur belong to a subspace of dimension at most `s + 3`
  let A := Submodule.span K (Set.range ![y, y']) ⊔ S
  have hA : finrank K A ≤ s + 3 := by
    have h₁ : finrank K A ≤ _ + _ := Submodule.finrank_add_le_finrank_add_finrank _ _
    have h₂ := finrank_span_range_le (K := K) ![y, y']
    omega
  obtain ⟨x, hx⟩ := hC.exists_forall_mem (Module.finite_of_finite K) hA
    ((LinearMap.toSpanSingleton K W w).compAlternatingMap δ)
  have hy₁ : y ∈ A := Submodule.mem_sup_left (Submodule.subset_span ⟨0, rfl⟩)
  have hy₂ : y' ∈ A := Submodule.mem_sup_left (Submodule.subset_span ⟨1, rfl⟩)
  have h₁ := hx (Fin.cons y z)
    (Fin.cases hy₁ fun i => Submodule.mem_sup_right (hz i))
  have h₂ := hx (Fin.cons y' z')
    (Fin.cases hy₂ fun i => Submodule.mem_sup_right (hz' i))
  refine hδ (Eq.trans ?_ (hy x))
  simp [slotForm, h₁, h₂]

/-- **Large finite spaces do not satisfy `(G_{r+2})`** (Proposition 7.2), except for one form in two
variables. Let `C : V^(r+1) → W` be an alternating map with `(G_{r+2})` on a space of finite
dimension. If `r ≥ 1` and `W` has finite dimension at least `2`, or if `r ≥ 2` and `W ≠ 0`, then the
dimension of `V` is at most `2r`. -/
theorem GenericUpTo.finrank_le [Finite K] [FiniteDimensional K V] {C : V [⋀^Fin (r + 1)]→ₗ[K] W}
    (hC : GenericUpTo C (r + 2)) (h : 1 ≤ r ∧ 2 ≤ finrank K W ∨ 2 ≤ r ∧ Nontrivial W) :
    finrank K V ≤ 2 * r := by
  by_contra! hlt
  refine hlt.not_ge ?_
  rcases h with ⟨hr, hW⟩ | ⟨hr, hW⟩
  · -- two functionals on `W`, and the same vectors `c`
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    obtain ⟨c, hc⟩ := exists_linearIndependent_of_le_finrank (R := K) (M := V) (n := s) (by omega)
    obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank hW
    obtain ⟨g, hg⟩ := exists_coordinates hu
    have hS := finrank_span_range_le (K := K) c
    have hc' {y : V} (hy : y ∉ Submodule.span K (Set.range c)) :
        ∃ δ : V [⋀^Fin (s + 1)]→ₗ[K] K, δ (Fin.cons y c) = 1 := by
      obtain ⟨δ, hδ, -⟩ := exists_alternating (hc.finCons hy) Function.injective_id
      exact ⟨δ, hδ⟩
    have := hC.finrank_le_aux (LinearMap.proj 0 ∘ₗ g) (LinearMap.proj 1 ∘ₗ g) c c _
      (hS.trans (Nat.le_succ s)) (fun i => Submodule.subset_span ⟨i, rfl⟩)
      (fun i => Submodule.subset_span ⟨i, rfl⟩) fun y y' hy => by
        rcases hy with hy | hy
        · obtain ⟨δ, hδ⟩ := hc' hy
          exact ⟨u 0, δ, by simp [hδ, hg]⟩
        · obtain ⟨δ, hδ⟩ := hc' hy
          exact ⟨u 1, δ, by simp [hδ, hg]⟩
    omega
  · -- one functional on `W`, and the vectors `u` without `u₁` and without `u₀`
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank (R := K) (M := V) (n := s + 2)
      (by omega)
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero K hw
    have hS := finrank_span_range_le (K := K) u
    have hu' {p q : Fin (s + 2)} (hpq : p ≠ q) {y : V}
        (hy : y ∉ Submodule.span K (Set.range u)) :
        ∃ δ : V [⋀^Fin (s + 2)]→ₗ[K] K, δ (Fin.cons y (u ∘ p.succAbove)) = 1 ∧
          ∀ y', δ (Fin.cons y' (u ∘ q.succAbove)) = 0 := by
      obtain ⟨δ, hδ, hδ'⟩ := exists_alternating (hu.finCons hy)
        (Fin.succAbove_right_injective (p := p.succ))
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hpq
      refine ⟨δ, ?_, fun y' => hδ' _ j.succ p.succ (by simp) (by simp [hj])⟩
      rw [← hδ]
      exact congrArg δ (funext (Fin.cases (by simp) fun i => by simp))
    have := hC.finrank_le_aux l l (u ∘ Fin.succAbove 1) (u ∘ Fin.succAbove 0) _ hS
      (fun i => Submodule.subset_span ⟨_, rfl⟩) (fun i => Submodule.subset_span ⟨_, rfl⟩)
      fun y y' hy => by
        rcases hy with hy | hy
        · obtain ⟨δ, h₁, h₂⟩ := hu' one_ne_zero hy
          exact ⟨w, δ, by rwa [h₁, h₂, one_mul, zero_mul, add_zero]⟩
        · obtain ⟨δ, h₁, h₂⟩ := hu' zero_ne_one hy
          exact ⟨w, δ, by rwa [h₁, h₂, one_mul, zero_mul, zero_add]⟩
    omega

/-! ### Two variables and a target of finite dimension -/

section TwoVariables

variable {w : ℕ}

/-- The components of an alternating bilinear map `C : V² → K^w` are `w` alternating bilinear
forms. -/
def componentForms (C : V [⋀^Fin (1 + 1)]→ₗ[K] (Fin w → K)) : Forms K (Fin w) V where
  B i := slotForm ((LinearMap.proj i).compAlternatingMap C) ![]
  alt i x := congrFun (C.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl zero_ne_one) i

theorem componentForms_apply (C : V [⋀^Fin (1 + 1)]→ₗ[K] (Fin w → K)) (i : Fin w) (x y : V) :
    (componentForms C).B i x y = C ![x, y] i :=
  rfl

/-- All families of `w` alternating bilinear forms are obtained in this way. -/
theorem exists_componentForms_eq (F : Forms K (Fin w) V) :
    ∃ C : V [⋀^Fin (1 + 1)]→ₗ[K] (Fin w → K), componentForms C = F := by
  refine ⟨{ toFun := fun v i => F.B i (v 0) (v 1)
            map_update_add' := ?_
            map_update_smul' := ?_
            map_eq_zero_of_eq' := ?_ }, ?_⟩
  · rintro _ v j x y
    ext i
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp
  · rintro _ v j c x
    ext i
    revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp
  · intro v i j h hij
    ext l
    have : v 0 = v 1 := by
      revert i j
      simp [Fin.forall_fin_two, eq_comm]
    simp [this, F.alt]
  · rfl

/-- **Two variables** (Lemma 2.1). Let `C : V² → K^w` be an alternating bilinear map. If its
components satisfy (S), then `(G_d)` is true for all `d`. -/
theorem GenericUpTo.of_separates {C : V [⋀^Fin (1 + 1)]→ₗ[K] (Fin w → K)}
    (h : (componentForms C).Separates) (d : ℕ) : GenericUpTo C d := by
  intro A hA _ δ
  have : FiniteDimensional K A := Module.Finite.of_finite
  have h' : ∀ A : Submodule K V, FiniteDimensional K A →
      Function.Surjective ((componentForms C).ev A) :=
    ((componentForms C).separates_tfae.out 1 2).1 h
  obtain ⟨x, hx⟩ := h' A this fun i =>
    LinearMap.proj i ∘ₗ (AlternatingMap.ofSubsingleton K A (Fin w → K) (0 : Fin 1)).symm δ
  refine ⟨x, fun a => funext fun i => ?_⟩
  have h₁ := LinearMap.congr_fun (congrFun hx i) (a 0)
  have h₂ : (fun i => (a i : V)) = ![(a 0 : V)] := funext (Fin.forall_fin_one.2 rfl)
  have h₃ : a = fun _ => a 0 := funext (Fin.forall_fin_one.2 rfl)
  rw [h₂]
  refine Eq.trans h₁ ?_
  rw [h₃]
  rfl

/-- If `(G_w)` is true, then the `w` components satisfy (S). -/
theorem GenericUpTo.separates [Finite K] {C : V [⋀^Fin (1 + 1)]→ₗ[K] (Fin w → K)}
    (h : GenericUpTo C w) : (componentForms C).Separates := by
  have h' : (∀ A : Submodule K V, FiniteDimensional K A → finrank K A ≤ Fintype.card (Fin w) →
      Function.Surjective ((componentForms C).ev A)) → (componentForms C).Separates :=
    ((componentForms C).separates_tfae.out 1 3).2
  refine h' fun A hA hd φ => ?_
  obtain ⟨x, hx⟩ := h A (Module.finite_of_finite K) (hd.trans_eq (Fintype.card_fin w))
    (AlternatingMap.ofSubsingleton K A (Fin w → K) (0 : Fin 1) (LinearMap.pi φ))
  refine ⟨x, funext fun i => LinearMap.ext fun a => ?_⟩
  have h₁ := congrFun (hx fun _ => a) i
  have h₂ : (fun _ : Fin 1 => (a : V)) = ![(a : V)] := funext (Fin.forall_fin_one.2 rfl)
  rw [h₂] at h₁
  exact h₁

/-- An alternating bilinear map `C : V² → K^w` is generic if and only if `V` is infinite and the
components of `C` satisfy (S). -/
theorem isGenericMap_iff_separates [Finite K] {C : V [⋀^Fin (1 + 1)]→ₗ[K] (Fin w → K)} :
    IsGenericMap C ↔ Infinite V ∧ (componentForms C).Separates :=
  isGenericMap_iff.trans (and_congr_right fun _ => ⟨fun h => (h w).separates, .of_separates⟩)

end TwoVariables

end P0128
