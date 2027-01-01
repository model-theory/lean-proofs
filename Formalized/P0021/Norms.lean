module

public import Formalized.P0021.Covering
public import Formalized.P0021.Limits

/-!
# Definable seminorms

Let `K` be an algebraically closed field with a nontrivial valuation. A seminorm on `K ^ m` is a map
to the value group, with `0`, that is ultrametric and homogeneous with respect to the valuation
(`P0021.IsSeminorm`). The main result `P0021.exists_finite_forms` is about a definable family of
seminorms that is covered by the residue field, up to equality of the seminorms: it consists of only
finitely many seminorms, and each of them has the form `R ↦ max (v (ℓ₁ R), …, v (ℓ_n R))` for
linear forms `ℓ₁`, …, `ℓ_n` that are linearly independent.

For one seminorm this says that `K ^ m` has an orthogonal basis. The proof is by induction on `m`.
The distance of a vector from a subspace of codimension one is attained, because definable chains of
balls have common points. The distance is an element of the value group, and the nearest vector is
determined up to elements of a ball, so that we get a tuple of elements of `K/O`. Since the residue
field is orthogonal to the value group and to `K/O`, there are only finitely many possibilities.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K]

/-- A seminorm on `K ^ m`. -/
structure IsSeminorm {m : ℕ} (ν : (Fin m → K) → Γ K) : Prop where
  add_le : ∀ R S, ν (R + S) ≤ max (ν R) (ν S)
  smul : ∀ (c : K) R, ν (c • R) = v c * ν R

namespace IsSeminorm

variable {m : ℕ} {ν : (Fin m → K) → Γ K}

theorem map_zero (h : IsSeminorm ν) : ν 0 = 0 := by
  have := h.smul 0 0
  rwa [zero_smul, _root_.map_zero, zero_mul] at this

theorem map_neg (h : IsSeminorm ν) (R : Fin m → K) : ν (-R) = ν R := by
  have := h.smul (-1) R
  rwa [neg_one_smul, v.map_neg, map_one, one_mul] at this

theorem sub_le (h : IsSeminorm ν) (R S : Fin m → K) : ν (R - S) ≤ max (ν R) (ν S) := by
  have := h.add_le R (-S)
  rwa [← sub_eq_add_neg, h.map_neg] at this

end IsSeminorm

theorem isSeminorm_nrm (m : ℕ) : IsSeminorm (nrm : (Fin m → K) → Γ K) :=
  ⟨nrm_add_le, nrm_smul⟩

theorem nrm_vecCons {m : ℕ} (a : K) (w : Fin m → K) :
    nrm (Matrix.vecCons a w) = max (v a) (nrm w) := by
  refine le_antisymm (nrm_le_iff.2 fun i => ?_) (max_le ?_ (nrm_le_iff.2 fun i => ?_))
  · refine Fin.cases ?_ (fun i => ?_) i
    · exact le_max_left _ _
    · exact (v_le_nrm w i).trans (le_max_right _ _)
  · exact v_le_nrm (Matrix.vecCons a w) 0
  · exact v_le_nrm (Matrix.vecCons a w) i.succ

/-- Linear maps are definable. -/
theorem def_linearMap {m n : ℕ} (ℓ : (Fin m → K) →ₗ[K] (Fin n → K)) : Def[K] ℓ := by
  have h : ⇑ℓ = fun R i => ∑ j, R j * ℓ (fun j' => if j = j' then 1 else 0) i := by
    ext R i
    rw [LinearMap.pi_apply_eq_sum_univ ℓ R]
    simp
  rw [h]
  exact .pi fun i => def_finset_sum _ fun j => by fun_prop

variable [IsAlgClosed K]

/-! ### Nearest vectors -/

/-- **The distance is attained.** Let `ν` be a definable seminorm on `K ^ (m + 1)` whose restriction
to the vectors `(0, R)` is the maximum of the values of linearly independent linear forms. Then
there is an `R` such that the value of `ν` at `(1, R)` is as small as possible. -/
theorem exists_nearest {m n : ℕ} {ν : (Fin (m + 1) → K) → Γ K} (hν : Def[K] ν) (h : IsSeminorm ν)
    {ℓ : (Fin m → K) →ₗ[K] (Fin n → K)} (hℓ : Function.Surjective ℓ)
    (hr : ∀ R : Fin m → K, ν (Fin.cons 0 R) = nrm (ℓ R)) :
    ∃ R₀ : Fin m → K, ∀ R : Fin m → K, ν (Fin.cons 1 R₀) ≤ ν (Fin.cons 1 R) := by
  have hℓdef := def_linearMap ℓ
  have hadd (R S : Fin m → K) : ν (Fin.cons 1 (R + S)) ≤ max (ν (Fin.cons 1 R)) (nrm (ℓ S)) := by
    have h₁ : (Fin.cons 1 (R + S) : Fin (m + 1) → K) = Fin.cons 1 R + Fin.cons 0 S := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [h₁, ← hr]
    exact h.add_le _ _
  have hsub (R S : Fin m → K) :
      nrm (ℓ (R - S)) ≤ max (ν (Fin.cons 1 R)) (ν (Fin.cons 1 S)) := by
    have h₁ : (Fin.cons 0 (R - S) : Fin (m + 1) → K) = Fin.cons 1 R - Fin.cons 1 S := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [← hr, h₁]
    exact h.sub_le _ _
  obtain ⟨δ, hδ⟩ := exists_isGLB (S := {γ | ∃ R : Fin m → K, ν (Fin.cons 1 R) = γ}) (by def_set)
    ⟨_, 0, rfl⟩
  by_contra! hcon
  have hδ' (R : Fin m → K) : δ < ν (Fin.cons 1 R) := by
    obtain ⟨S, hS⟩ := hcon R
    exact (hδ.1 ⟨S, rfl⟩).trans_lt hS
  -- the coordinates of the vectors with a small distance form balls
  have hball (i : Fin n) : ∃ y, ∀ γ, δ < γ → y ∈ {y | ∃ R, ν (Fin.cons 1 R) ≤ γ ∧ ℓ R i = y} := by
    refine exists_forall_mem_ball (B := fun γ => {y | ∃ R, ν (Fin.cons 1 R) ≤ γ ∧ ℓ R i = y})
      (by fun_prop) (fun γ hγ => ?_) (fun γ γ' _ h => ?_) (fun γ _ => ?_) fun γ _ => ?_
    · by_contra hne
      refine (hδ.2 (?_ : γ ∈ _)).not_gt hγ
      rintro _ ⟨R, rfl⟩
      exact (not_le.1 fun h => hne ⟨_, R, h, rfl⟩).le
    · rintro _ ⟨R, hR, rfl⟩
      exact ⟨R, hR.trans h, rfl⟩
    · rintro _ ⟨R, hR, rfl⟩ _ ⟨S, hS, rfl⟩
      have h₁ := v_le_nrm (ℓ (R - S)) i
      rw [map_sub, Pi.sub_apply] at h₁
      rw [← map_sub ℓ] at h₁
      exact h₁.trans ((hsub R S).trans (max_le hR hS))
    · rintro _ ⟨R, hR, rfl⟩ t ht
      obtain ⟨S, hS⟩ := hℓ (Pi.single i t)
      refine ⟨R + S, (hadd R S).trans (max_le hR ?_), by simp [hS]⟩
      rw [hS, nrm_le_iff]
      intro j
      by_cases hj : j = i
      · subst hj
        simpa using ht
      · simp [hj]
  choose y hy using hball
  obtain ⟨R₀, hR₀⟩ := hℓ y
  -- the vector with these coordinates has a distance that is too small
  obtain ⟨γ, hγ, hγ'⟩ := exists_between_Γ (hδ' R₀)
  obtain ⟨R, hR⟩ : ∃ R : Fin m → K, ν (Fin.cons 1 R) ≤ γ := by
    by_contra! hne
    refine (hδ.2 (?_ : γ ∈ _)).not_gt hγ
    rintro _ ⟨R, rfl⟩
    exact (hne R).le
  refine hγ'.not_ge ?_
  have h₁ : ν (Fin.cons 1 R₀) ≤ max (ν (Fin.cons 1 R)) (nrm (ℓ (R₀ - R))) := by
    have := hadd R (R₀ - R)
    rwa [add_sub_cancel] at this
  refine h₁.trans (max_le hR (nrm_le_iff.2 fun i => ?_))
  obtain ⟨S, hS, hSi⟩ := hy i γ hγ
  have h₂ := (v_le_nrm (ℓ (S - R)) i).trans ((hsub S R).trans (max_le hS hR))
  rwa [map_sub, Pi.sub_apply, hSi, ← hR₀, ← Pi.sub_apply, ← map_sub] at h₂

/-- The linear map `(c, R) ↦ ℓ R - c • y`. -/
def subForm {m n : ℕ} (ℓ : (Fin m → K) →ₗ[K] (Fin n → K)) (y : Fin n → K) :
    (Fin (m + 1) → K) →ₗ[K] (Fin n → K) :=
  ℓ.comp (LinearMap.funLeft K K Fin.succ) - (LinearMap.proj 0).smulRight y

omit [ValuedField K] [IsAlgClosed K] in
theorem subForm_apply {m n : ℕ} (ℓ : (Fin m → K) →ₗ[K] (Fin n → K)) (y : Fin n → K)
    (R : Fin (m + 1) → K) : subForm ℓ y R = ℓ (fun i => R i.succ) - R 0 • y := rfl

omit [IsAlgClosed K] in
/-- The seminorm is determined by its restriction, by the distance, and by the nearest vector up to
vectors that are not larger than the distance. -/
theorem seminorm_eq_max {m n : ℕ} {ν : (Fin (m + 1) → K) → Γ K} (h : IsSeminorm ν)
    {ℓ : (Fin m → K) →ₗ[K] (Fin n → K)} (hr : ∀ R : Fin m → K, ν (Fin.cons 0 R) = nrm (ℓ R))
    {R₀ : Fin m → K} (hR₀ : ∀ R : Fin m → K, ν (Fin.cons 1 R₀) ≤ ν (Fin.cons 1 R)) {y : Fin n → K}
    (hy : nrm (ℓ R₀ - y) ≤ ν (Fin.cons 1 R₀)) (R : Fin (m + 1) → K) :
    ν R = max (v (R 0) * ν (Fin.cons 1 R₀)) (nrm (subForm ℓ y R)) := by
  -- the case of the vectors `(1, S)`
  have key (S : Fin m → K) :
      ν (Fin.cons 1 S) = max (ν (Fin.cons 1 R₀)) (nrm (ℓ S - y)) := by
    have h₁ : (Fin.cons 0 (S - R₀) : Fin (m + 1) → K) = Fin.cons 1 S - Fin.cons 1 R₀ := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    have h₂ : (Fin.cons 1 S : Fin (m + 1) → K) = Fin.cons 1 R₀ + Fin.cons 0 (S - R₀) := by
      rw [h₁, add_sub_cancel]
    have h₃ : ℓ S - y = ℓ (S - R₀) + (ℓ R₀ - y) := by rw [map_sub]; abel
    have h₄ : ℓ (S - R₀) = (ℓ S - y) - (ℓ R₀ - y) := by rw [map_sub]; abel
    refine le_antisymm ?_ (max_le (hR₀ S) ?_)
    · rw [h₂]
      refine (h.add_le _ _).trans (max_le (le_max_left _ _) ?_)
      rw [hr, h₄]
      exact (nrm_sub_le _ _).trans (max_le (le_max_right _ _) (hy.trans (le_max_left _ _)))
    · rw [h₃]
      refine (nrm_add_le _ _).trans (max_le ?_ (hy.trans (hR₀ S)))
      rw [← hr, h₁]
      exact (h.sub_le _ _).trans (max_le le_rfl (hR₀ S))
  by_cases hc : R 0 = 0
  · have h₁ : R = Fin.cons 0 fun i => R i.succ := by
      rw [← hc]
      exact (Fin.cons_self_tail R).symm
    rw [subForm_apply, hc, map_zero, zero_mul, zero_smul, sub_zero, max_eq_right zero_le, ← hr,
      ← h₁]
  · have h₁ : R = R 0 • (Fin.cons 1 fun i => (R 0)⁻¹ * R i.succ : Fin (m + 1) → K) := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp [hc]
    have h₂ : ℓ (fun i => (R 0)⁻¹ * R i.succ) = (R 0)⁻¹ • ℓ fun i => R i.succ := by
      rw [← map_smul]
      rfl
    have h₃ : subForm ℓ y R = R 0 • ((R 0)⁻¹ • ℓ (fun i => R i.succ) - y) := by
      rw [subForm_apply, smul_sub, smul_inv_smul₀ hc]
    conv_lhs => rw [h₁]
    rw [h.smul, key, h₂, h₃, nrm_smul]
    exact (mul_right_mono (a := v (R 0))).map_max

/-! ### Families of seminorms -/

section Family

variable {T : Type*} [PlotSpace valLang K T] [IsSort valLang K T] {r N : ℕ}

/-- The set `Λ` of indices is covered by the residue field, up to equality of the seminorms: it is
the union of a definable family of sets that is indexed by a power of the residue field, such that
the seminorms `ν t` for the elements `t` of a member of the family have at most `N` different
values. -/
structure CovNorms {m : ℕ} (ν : T → (Fin m → K) → Γ K) (Λ : Set T) (N : ℕ)
    (Z : (Fin r → k K) → Set T) : Prop where
  definable : Def[K] Z
  subset : Λ ⊆ ⋃ α, Z α
  exists_eq : ∀ α, ∀ f : Fin (N + 1) → T, (∀ i, f i ∈ Z α ∧ f i ∈ Λ) →
    ∃ i j, i ≠ j ∧ ν (f i) = ν (f j)

omit [IsAlgClosed K] [IsSort valLang K T] in
/-- A set that depends only on the seminorms of the family is covered by the residue field. -/
theorem CovNorms.cov {m : ℕ} {ν : T → (Fin m → K) → Γ K} {Λ : Set T} {Z : (Fin r → k K) → Set T}
    (h : CovNorms ν Λ N Z) [IsSort valLang K T] (hΛ : DefSet[K] Λ) {Y : Type*}
    [PlotSpace valLang K Y] {g : T → Set Y} (hg : Def[K] g)
    (huniq : ∀ t ∈ Λ, ∀ t' ∈ Λ, ν t = ν t' → ∀ y ∈ g t, ∀ y' ∈ g t', y = y') :
    Cov K {y | ∃ t, t ∈ Λ ∧ y ∈ g t} := by
  have hZ := h.definable
  refine ⟨r, N, fun α => {y | ∃ t, (t ∈ Z α ∧ t ∈ Λ) ∧ y ∈ g t},
    by fun_prop (disch := assumption), fun α => ?_, ?_⟩
  · by_contra hN
    obtain ⟨y, hy, hy'⟩ := encard_gt_iff_exists_fin.1 hN
    choose t ht ht' using hy'
    obtain ⟨i, j, hij, h₁⟩ := h.exists_eq α t ht
    exact hy i j hij (huniq _ (ht i).2 _ (ht j).2 h₁ _ (ht' i) _ (ht' j))
  · rintro y ⟨t, ht, hy⟩
    obtain ⟨α, hα⟩ := mem_iUnion.1 (h.subset ht)
    exact mem_iUnion.2 ⟨α, t, ⟨hα, ht⟩, hy⟩

omit [IsAlgClosed K] [IsSort valLang K T] in
theorem CovNorms.mono {m : ℕ} {ν : T → (Fin m → K) → Γ K} {Λ Λ' : Set T}
    {Z : (Fin r → k K) → Set T} (h : CovNorms ν Λ N Z) (hΛ : Λ' ⊆ Λ) : CovNorms ν Λ' N Z :=
  ⟨h.definable, hΛ.trans h.subset, fun α f hf => h.exists_eq α f fun i => ⟨(hf i).1, hΛ (hf i).2⟩⟩

/-- The induction step: the seminorms of the family have the same restriction `ℓ` to the vectors
`(0, R)`. -/
private theorem exists_finite_forms_step {m : ℕ} {ν : T → (Fin (m + 1) → K) → Γ K}
    (hν : Def[K] fun p : T × (Fin (m + 1) → K) => ν p.1 p.2) {Λ : Set T} (hΛ : DefSet[K] Λ)
    (hsemi : ∀ t ∈ Λ, IsSeminorm (ν t)) {Z : (Fin r → k K) → Set T} (hZ : CovNorms ν Λ N Z)
    {n : ℕ} {ℓ : (Fin m → K) →ₗ[K] (Fin n → K)} (hℓ : Function.Surjective ℓ)
    (hr : ∀ t ∈ Λ, ∀ R : Fin m → K, ν t (Fin.cons 0 R) = nrm (ℓ R)) :
    ∃ 𝓛 : Set (Σ n, (Fin (m + 1) → K) →ₗ[K] (Fin n → K)), 𝓛.Finite ∧
      (∀ ℓ ∈ 𝓛, Function.Surjective ℓ.2) ∧ ∀ t ∈ Λ, ∃ ℓ ∈ 𝓛, ∀ R, ν t R = nrm (ℓ.2 R) := by
  have hℓdef := def_linearMap ℓ
  -- the nearest vectors
  let best (t : T) : Set (Fin m → K) :=
    {R₀ | ∀ R : Fin m → K, ν t (Fin.cons 1 R₀) ≤ ν t (Fin.cons 1 R)}
  have hν' : Def[K] fun p : T × (Fin m → K) => ν p.1 (Fin.cons 1 p.2) :=
    hν.comp (g := fun p : T × (Fin m → K) => (p.1, (Fin.cons 1 p.2 : Fin (m + 1) → K)))
      (by fun_prop)
  have hbest : Def[K] best := .ofPred (.forall_sort (def_Γ_le (hν'.comp .fst)
    (hν'.comp (g := fun q : (T × (Fin m → K)) × (Fin m → K) => (q.1.1, q.2)) (by fun_prop))))
  have hne (t) (ht : t ∈ Λ) : (best t).Nonempty :=
    exists_nearest (hν.comp (g := fun R => (t, R)) (by fun_prop)) (hsemi t ht) hℓ (hr t ht)
  have hdist {t} {R₀ R₁ : Fin m → K} (h₀ : R₀ ∈ best t) (h₁ : R₁ ∈ best t) :
      ν t (Fin.cons 1 R₀) = ν t (Fin.cons 1 R₁) := le_antisymm (h₀ R₁) (h₁ R₀)
  have hclose {t} (ht : t ∈ Λ) {R₀ R₁ : Fin m → K} (h₀ : R₀ ∈ best t) (h₁ : R₁ ∈ best t) :
      nrm (ℓ R₀ - ℓ R₁) ≤ ν t (Fin.cons 1 R₀) := by
    have h₂ : (Fin.cons 0 (R₀ - R₁) : Fin (m + 1) → K) = Fin.cons 1 R₀ - Fin.cons 1 R₁ := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [← map_sub, ← hr t ht, h₂]
    exact ((hsemi t ht).sub_le _ _).trans (max_le le_rfl (hdist h₀ h₁).ge)
  -- the distances
  let rad (t : T) : Set (Γ K) := {δ | ∃ R₀, R₀ ∈ best t ∧ ν t (Fin.cons 1 R₀) = δ}
  have hrad : Def[K] rad := .ofPred (.exists_sort (.and (.mem (hbest.comp (.comp .fst .fst)) .snd)
    (.eq_sort (hν'.comp (g := fun q : (T × Γ K) × (Fin m → K) => (q.1.1, q.2)) (by fun_prop))
      (by fun_prop))))
  have hradfin : {δ | ∃ t, t ∈ Λ ∧ δ ∈ rad t}.Finite := by
    refine finite_of_cov_Γ (by def_set) (hZ.cov hΛ hrad ?_)
    rintro t - t' - h _ ⟨R₀, h₀, rfl⟩ _ ⟨R₁, h₁, rfl⟩
    have h₁' : R₁ ∈ best t := by
      change ∀ R : Fin m → K, ν t (Fin.cons 1 R₁) ≤ ν t (Fin.cons 1 R)
      rw [h]
      exact h₁
    rw [hdist h₀ h₁', h]
  -- it is enough to consider one distance
  have hstep (δ : Γ K) : ∃ 𝓛 : Set (Σ n, (Fin (m + 1) → K) →ₗ[K] (Fin n → K)), 𝓛.Finite ∧
      (∀ ℓ ∈ 𝓛, Function.Surjective ℓ.2) ∧
        ∀ t ∈ Λ, δ ∈ rad t → ∃ ℓ ∈ 𝓛, ∀ R, ν t R = nrm (ℓ.2 R) := by
    let Λ₂ : Set T := {t | t ∈ Λ ∧ δ ∈ rad t}
    have hΛ₂ : DefSet[K] Λ₂ := by def_set
    have hZ₂ : CovNorms ν Λ₂ N Z := hZ.mono (sep_subset _ _)
    have hval {t} (ht : t ∈ Λ₂) {R₀ : Fin m → K} (h₀ : R₀ ∈ best t) :
        ν t (Fin.cons 1 R₀) = δ := by
      obtain ⟨-, R₁, h₁, rfl⟩ := ht
      exact hdist h₀ h₁
    have hbest' {t t'} (h : ν t = ν t') : best t = best t' := by
      change {R₀ | ∀ R : Fin m → K, ν t (Fin.cons 1 R₀) ≤ ν t (Fin.cons 1 R)} = _
      rw [h]
    have hclose' {t t'} (ht : t ∈ Λ₂) (h : ν t = ν t') {R₀ R₁ : Fin m → K} (h₀ : R₀ ∈ best t)
        (h₁ : R₁ ∈ best t') : nrm (ℓ R₀ - ℓ R₁) ≤ δ :=
      (hclose ht.1 h₀ (hbest' h ▸ h₁)).trans (hval ht h₀).le
    obtain ⟨h, rfl⟩ := v_surjective δ
    by_cases hh : h = 0
    · -- the distance is zero, and the nearest vectors are unique modulo the kernel
      subst hh
      rw [map_zero] at hval hclose'
      let pts (t : T) : Set (Fin n → K) := {y | ∃ R₀, R₀ ∈ best t ∧ ℓ R₀ = y}
      have hpts : Def[K] pts := by fun_prop
      have hcov : Cov K {y | ∃ t, t ∈ Λ₂ ∧ y ∈ pts t} := by
        refine hZ₂.cov hΛ₂ hpts ?_
        rintro t ht t' - h _ ⟨R₀, h₀, rfl⟩ _ ⟨R₁, h₁, rfl⟩
        have := hclose' ht h h₀ h₁
        rwa [nonpos_iff_eq_zero, nrm_eq_zero_iff, sub_eq_zero] at this
      have hfin : {y | ∃ t, t ∈ Λ₂ ∧ y ∈ pts t}.Finite := by
        refine (Finite.pi' fun i => finite_of_cov_K (S := (fun y : Fin n → K => y i) ''
          {y | ∃ t, t ∈ Λ₂ ∧ y ∈ pts t}) ?_ (hcov.image (by fun_prop))).subset
            fun y hy i => ⟨y, hy, rfl⟩
        change Def[K] fun x => ∃ y, y ∈ {y | ∃ t, t ∈ Λ₂ ∧ y ∈ pts t} ∧ y i = x
        fun_prop (disch := assumption)
      refine ⟨(fun y => ⟨n, subForm ℓ y⟩) '' {y | ∃ t, t ∈ Λ₂ ∧ y ∈ pts t}, hfin.image _, ?_,
        fun t ht htδ => ?_⟩
      · rintro _ ⟨y, -, rfl⟩ w
        obtain ⟨R, rfl⟩ := hℓ w
        exact ⟨Fin.cons 0 R, by simp [subForm_apply]⟩
      · obtain ⟨R₀, h₀⟩ := hne t ht
        refine ⟨_, ⟨ℓ R₀, ⟨t, ⟨ht, htδ⟩, R₀, h₀, rfl⟩, rfl⟩, fun R => ?_⟩
        rw [seminorm_eq_max (hsemi t ht) (hr t ht) h₀ (y := ℓ R₀) (by
          rw [sub_self, nrm_eq_zero_iff.2 rfl]; exact zero_le), hval ⟨ht, htδ⟩ h₀, mul_zero,
          max_eq_right zero_le]
    · -- the nearest vectors are determined modulo vectors of size `v h`
      have hvh := v_pos hh
      let pts (t : T) : Set (Fin n → D K) :=
        {b | ∃ R₀, R₀ ∈ best t ∧ (fun i => mkD (h⁻¹ * ℓ R₀ i)) = b}
      have hpts : Def[K] pts := by fun_prop
      have hdiv {w w' : Fin n → K} (hw : nrm (w - w') ≤ v h) (i : Fin n) :
          mkD (h⁻¹ * w i) = mkD (h⁻¹ * w' i) := by
        rw [mkD_eq_mkD, ← mul_sub, map_mul, map_inv₀, inv_mul_eq_div, div_le_one₀ hvh]
        exact (v_le_nrm (w - w') i).trans hw
      have hcov : Cov K {b | ∃ t, t ∈ Λ₂ ∧ b ∈ pts t} := by
        refine hZ₂.cov hΛ₂ hpts ?_
        rintro t ht t' - h _ ⟨R₀, h₀, rfl⟩ _ ⟨R₁, h₁, rfl⟩
        exact funext (hdiv (hclose' ht h h₀ h₁))
      have hfin : {b | ∃ t, t ∈ Λ₂ ∧ b ∈ pts t}.Finite := by
        refine (Finite.pi' fun i => finite_of_cov_D (S := (fun b : Fin n → D K => b i) ''
          {b | ∃ t, t ∈ Λ₂ ∧ b ∈ pts t}) ?_ (hcov.image (by fun_prop))).subset
            fun b hb i => ⟨b, hb, rfl⟩
        change Def[K] fun x => ∃ b, b ∈ {b | ∃ t, t ∈ Λ₂ ∧ b ∈ pts t} ∧ b i = x
        fun_prop (disch := assumption)
      choose y hy using fun b : D K => mkD_surjective b
      let Y (b : Fin n → D K) (i : Fin n) : K := h * y (b i)
      have hY (b : Fin n → D K) (i : Fin n) : mkD (h⁻¹ * Y b i) = b i := by
        rw [inv_mul_cancel_left₀ hh, hy]
      refine ⟨(fun b => ⟨n + 1, LinearMap.vecCons (h • LinearMap.proj 0) (subForm ℓ (Y b))⟩) ''
        {b | ∃ t, t ∈ Λ₂ ∧ b ∈ pts t}, hfin.image _, ?_, fun t ht htδ => ?_⟩
      · rintro _ ⟨b, -, rfl⟩ w
        obtain ⟨R, hR⟩ := hℓ ((fun i => w i.succ) + (h⁻¹ * w 0) • Y b)
        refine ⟨Fin.cons (h⁻¹ * w 0) R, ?_⟩
        ext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [hh]
        · simp [subForm_apply, hR]
      · obtain ⟨R₀, h₀⟩ := hne t ht
        refine ⟨_, ⟨_, ⟨t, ⟨ht, htδ⟩, R₀, h₀, rfl⟩, rfl⟩, fun R => ?_⟩
        have h₁ : nrm (ℓ R₀ - Y fun i => mkD (h⁻¹ * ℓ R₀ i)) ≤ v h := by
          refine nrm_le_iff.2 fun i => ?_
          have h₂ := mkD_eq_mkD.1 (hY (fun i => mkD (h⁻¹ * ℓ R₀ i)) i).symm
          rwa [← mul_sub, map_mul, map_inv₀, inv_mul_eq_div, div_le_one₀ hvh] at h₂
        rw [seminorm_eq_max (hsemi t ht) (hr t ht) h₀ (h₁.trans (hval ⟨ht, htδ⟩ h₀).ge),
          hval ⟨ht, htδ⟩ h₀, LinearMap.vecCons_apply, nrm_vecCons]
        simp [mul_comm]
  choose 𝓛 h𝓛 h𝓛' h𝓛'' using hstep
  refine ⟨⋃ δ ∈ {δ | ∃ t, t ∈ Λ ∧ δ ∈ rad t}, 𝓛 δ, hradfin.biUnion fun δ _ => h𝓛 δ,
    fun ℓ hℓ => ?_, fun t ht => ?_⟩
  · obtain ⟨δ, -, hℓ⟩ := mem_iUnion₂.1 hℓ
    exact h𝓛' δ ℓ hℓ
  · obtain ⟨R₀, hR₀⟩ := hne t ht
    have h₁ : ν t (Fin.cons 1 R₀) ∈ rad t := ⟨R₀, hR₀, rfl⟩
    obtain ⟨ℓ, hℓ, h⟩ := h𝓛'' _ t ht h₁
    exact ⟨ℓ, mem_iUnion₂.2 ⟨_, ⟨t, ht, h₁⟩, hℓ⟩, h⟩

/-- **Families of seminorms.** A definable family of seminorms on `K ^ m` that is covered by the
residue field, up to equality of the seminorms, consists of finitely many seminorms, and each of
them is the maximum of the values of linearly independent linear forms. -/
theorem exists_finite_forms {m : ℕ} {ν : T → (Fin m → K) → Γ K}
    (hν : Def[K] fun p : T × (Fin m → K) => ν p.1 p.2) {Λ : Set T} (hΛ : DefSet[K] Λ)
    (hsemi : ∀ t ∈ Λ, IsSeminorm (ν t)) {Z : (Fin r → k K) → Set T} (hZ : CovNorms ν Λ N Z) :
    ∃ 𝓛 : Set (Σ n, (Fin m → K) →ₗ[K] (Fin n → K)), 𝓛.Finite ∧
      (∀ ℓ ∈ 𝓛, Function.Surjective ℓ.2) ∧ ∀ t ∈ Λ, ∃ ℓ ∈ 𝓛, ∀ R, ν t R = nrm (ℓ.2 R) := by
  induction m generalizing Λ with
  | zero =>
    refine ⟨{⟨0, 0⟩}, finite_singleton _, ?_, fun t ht => ⟨_, rfl, fun R => ?_⟩⟩
    · rintro _ rfl w
      exact ⟨0, Subsingleton.elim _ _⟩
    · rw [Subsingleton.elim R 0, (hsemi t ht).map_zero]
      exact (nrm_eq_zero_iff.2 (Subsingleton.elim _ _)).symm
  | succ m ih =>
    -- the restrictions to the vectors `(0, R)`
    have hν₀ : Def[K] fun p : T × (Fin m → K) => ν p.1 (Fin.cons 0 p.2) :=
      hν.comp (g := fun p : T × (Fin m → K) => (p.1, (Fin.cons 0 p.2 : Fin (m + 1) → K)))
        (by fun_prop)
    have hadd (R S : Fin m → K) :
        (Fin.cons 0 (R + S) : Fin (m + 1) → K) = Fin.cons 0 R + Fin.cons 0 S := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    have hsmul (c : K) (R : Fin m → K) :
        (Fin.cons 0 (c • R) : Fin (m + 1) → K) = c • Fin.cons 0 R := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    obtain ⟨𝓛, h𝓛, h𝓛', h𝓛''⟩ := ih (ν := fun t R => ν t (Fin.cons 0 R)) hν₀ hΛ
      (fun t ht => ⟨fun R S => by rw [hadd]; exact (hsemi t ht).add_le _ _, fun c R => by
        rw [hsmul]; exact (hsemi t ht).smul _ _⟩)
      ⟨hZ.definable, hZ.subset, fun α f hf => by
        obtain ⟨i, j, hij, h⟩ := hZ.exists_eq α f hf
        exact ⟨i, j, hij, by simp only [h]⟩⟩
    -- the seminorms with a given restriction
    have hstep (ℓ : Σ n, (Fin m → K) →ₗ[K] (Fin n → K)) (hℓ : ℓ ∈ 𝓛) :
        ∃ 𝓛' : Set (Σ n, (Fin (m + 1) → K) →ₗ[K] (Fin n → K)), 𝓛'.Finite ∧
          (∀ ℓ' ∈ 𝓛', Function.Surjective ℓ'.2) ∧ ∀ t ∈ Λ,
            (∀ R : Fin m → K, ν t (Fin.cons 0 R) = nrm (ℓ.2 R)) →
              ∃ ℓ' ∈ 𝓛', ∀ R, ν t R = nrm (ℓ'.2 R) := by
      have hℓdef := def_linearMap ℓ.2
      obtain ⟨𝓛', h₁, h₂, h₃⟩ := exists_finite_forms_step hν
        (Λ := {t | t ∈ Λ ∧ ∀ R : Fin m → K, ν t (Fin.cons 0 R) = nrm (ℓ.2 R)})
        (.and (by fun_prop (disch := assumption)) (.forall_sort (.eq_sort hν₀ (by fun_prop))))
        (fun t ht => hsemi t ht.1) (hZ.mono (sep_subset _ _)) (h𝓛' ℓ hℓ) fun t ht => ht.2
      exact ⟨𝓛', h₁, h₂, fun t ht h => h₃ t ⟨ht, h⟩⟩
    choose! 𝓛' h₁ h₂ h₃ using hstep
    refine ⟨⋃ ℓ ∈ 𝓛, 𝓛' ℓ, h𝓛.biUnion h₁, fun ℓ' hℓ' => ?_, fun t ht => ?_⟩
    · obtain ⟨ℓ, hℓ, hℓ'⟩ := mem_iUnion₂.1 hℓ'
      exact h₂ ℓ hℓ ℓ' hℓ'
    · obtain ⟨ℓ, hℓ, h⟩ := h𝓛'' t ht
      obtain ⟨ℓ', hℓ', h'⟩ := h₃ ℓ hℓ t ht h
      exact ⟨ℓ', mem_iUnion₂.2 ⟨ℓ, hℓ, hℓ'⟩, h'⟩

end Family

end P0021
