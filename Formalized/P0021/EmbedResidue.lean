module

public import Formalized.P0021.Codes
public import Formalized.P0021.LimitNorms

/-!
# Embeddings into powers of the residue field

Let `K` be an algebraically closed field with a nontrivial valuation. If a sort `M` of `K` is
covered by the residue field, then there is a definable embedding of `M` into a power of the residue
field (`P0021.exists_embedding_k`). This is the second case of Theorem 1.2 (i) of the paper.

An element `w` of `M` is represented by the tuples `s` in a definable set `[w]`, and a tuple `x`
belongs to `[w]` if and only if a certain Boolean combination of comparisons
`v (P s x) ≤ v (Q s x)` is true, where `P s` and `Q s` are polynomials whose coefficients depend on
`s`. By `P0021.exists_finite_limitForms` there are representatives `x` of `w` such that the values
of polynomials at `x` are close to a seminorm from a finite list, and this seminorm is given by
linearly independent linear forms. If `s'` is a tuple such that the coefficients of the polynomials
for `s` and for `s'` with respect to these linear forms have the same residues, up to scalar
factors, then the comparisons for `s` and for `s'` have the same truth values at `x`
(`P0021.exists_forall_le_iff`). So `s'` represents `w`, too. Hence `w` is determined by the
residues that belong to a representative `s`, and these residues form a point of a power of the
residue field. By finite definable choice and by codes for finite sets we get an embedding.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language TauCeti

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K] [IsAlgClosed K]

/-! ### Comparisons near a seminorm -/

/-- Let `p`, `q` and `p'`, `q'` be vectors such that the images under the linear map `ℓ` have the
same data. Let `φ` be a seminorm that is close to the maximum of the values of the coordinates of
`ℓ R`, for six vectors `R`. Then the comparisons of `φ p`, `φ q` and of `φ p'`, `φ q'` have the same
truth value. -/
theorem exists_forall_le_iff {m n : ℕ} (ℓ : (Fin m → K) →ₗ[K] (Fin n → K)) {p q p' q' : Fin m → K}
    (h : SameData (ℓ p) (ℓ q) (ℓ p') (ℓ q')) : ∃ (σ₀ : Γ K) (R : Fin 6 → Fin m → K), 1 < σ₀ ∧
      ∀ φ : (Fin m → K) → Γ K, IsSeminorm φ → ∀ σ : Γ K, 1 < σ → σ ≤ σ₀ →
        (∀ i, NearΓ σ (φ (R i)) (nrm (ℓ (R i)))) → (φ p ≤ φ q ↔ φ p' ≤ φ q') := by
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ := h
  -- the case that the norms are different
  have key {p q : Fin m → K} (h : nrm (ℓ p) < nrm (ℓ q)) : ∃ σ₀ : Γ K, 1 < σ₀ ∧
      ∀ φ : (Fin m → K) → Γ K, ∀ σ : Γ K, 1 < σ → σ ≤ σ₀ → NearΓ σ (φ p) (nrm (ℓ p)) →
        NearΓ σ (φ q) (nrm (ℓ q)) → φ p < φ q := by
    have hq : 0 < nrm (ℓ q) := zero_le.trans_lt h
    obtain ⟨σ₀, hσ₀, h'⟩ := exists_mul_sq_lt_one (finite_singleton (nrm (ℓ p) / nrm (ℓ q))) (by
      rintro _ rfl
      exact (div_lt_one₀ hq).2 h)
    refine ⟨σ₀, hσ₀, fun φ σ hσ hσ' hp hq' => ?_⟩
    have hσ₁ : 0 < σ := zero_lt_one.trans hσ
    have h₁ : nrm (ℓ p) * σ * σ < nrm (ℓ q) := by
      have h₂ := h' _ rfl
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_one₀ hq] at h₂
      exact lt_of_le_of_lt (by gcongr) h₂
    by_contra! h₂
    refine h₁.not_ge (hq'.2.trans ?_)
    calc σ * φ q ≤ σ * (σ * nrm (ℓ p)) := by gcongr; exact h₂.trans hp.1
      _ = nrm (ℓ p) * σ * σ := by ac_rfl
  -- the case that the vectors are equal up to scalar factors and up to the maximal ideal
  have key' {p p' : Fin m → K} {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0) (hp : v c = nrm (ℓ p))
      {φ : (Fin m → K) → Γ K} (hφ : IsSeminorm φ) {σ : Γ K} (hσ : 1 < σ)
      (h : nrm (c⁻¹ • ℓ p - c'⁻¹ • ℓ p') * σ * σ < 1) (h₁ : NearΓ σ (φ p) (nrm (ℓ p)))
      (h₂ : NearΓ σ (φ (c⁻¹ • p - c'⁻¹ • p')) (nrm (ℓ (c⁻¹ • p - c'⁻¹ • p')))) :
      φ p * v c' = φ p' * v c := by
    have hvc := v_ne_zero hc
    have hvc' := v_ne_zero hc'
    have h₃ : φ (c⁻¹ • p - c'⁻¹ • p') < φ (c⁻¹ • p) := by
      have h₄ : 1 ≤ σ * φ (c⁻¹ • p) := by
        rw [hφ.smul, map_inv₀, mul_left_comm, ← inv_mul_cancel₀ hvc]
        gcongr
        rw [hp]
        exact h₁.2
      have h₅ : φ (c⁻¹ • p - c'⁻¹ • p') ≤ σ * nrm (c⁻¹ • ℓ p - c'⁻¹ • ℓ p') := by
        have := h₂.1
        rwa [map_sub, map_smul, map_smul] at this
      by_contra! h₆
      refine h.not_ge (h₄.trans ?_)
      calc σ * φ (c⁻¹ • p) ≤ σ * (σ * nrm (c⁻¹ • ℓ p - c'⁻¹ • ℓ p')) := by
            gcongr; exact h₆.trans h₅
        _ = _ := by ac_rfl
    have h₄ : φ (c⁻¹ • p) = φ (c'⁻¹ • p') := by
      refine le_antisymm ?_ ?_
      · have h₅ := hφ.add_le (c⁻¹ • p - c'⁻¹ • p') (c'⁻¹ • p')
        rw [sub_add_cancel] at h₅
        exact (le_max_iff.1 h₅).resolve_left h₃.not_ge
      · have h₅ := hφ.sub_le (c⁻¹ • p) (c⁻¹ • p - c'⁻¹ • p')
        rw [sub_sub_cancel] at h₅
        exact h₅.trans (max_le le_rfl h₃.le)
    rw [hφ.smul, hφ.smul, map_inv₀, map_inv₀] at h₄
    field_simp at h₄
    rw [mul_comm (φ p')]
    exact h₄
  rcases lt_trichotomy (nrm (ℓ p)) (nrm (ℓ q)) with hpq | hpq | hpq
  · obtain ⟨σ₀, hσ₀, h⟩ := key hpq
    obtain ⟨σ₁, hσ₁, h'⟩ := key (h₅.1 hpq)
    refine ⟨min σ₀ σ₁, ![p, q, p', q', 0, 0], lt_min hσ₀ hσ₁, fun φ hφ σ hσ hσ' hR => ?_⟩
    exact iff_of_true (h φ σ hσ (hσ'.trans (min_le_left _ _)) (hR 0) (hR 1)).le
      (h' φ σ hσ (hσ'.trans (min_le_right _ _)) (hR 2) (hR 3)).le
  · have hpq' : nrm (ℓ p') = nrm (ℓ q') :=
      le_antisymm (not_lt.1 (h₆.not.1 hpq.not_gt)) (not_lt.1 (h₅.not.1 hpq.not_lt))
    by_cases hp : ℓ p = 0
    · -- the images of all four vectors are zero
      have hq : ℓ q = 0 := nrm_eq_zero_iff.1 (hpq ▸ nrm_eq_zero_iff.2 hp)
      have hp' := (eq_zero_iff_of_lead h₂).1 hp
      have hq' := (eq_zero_iff_of_lead h₄).1 hq
      obtain ⟨σ₀, hσ₀⟩ := exists_one_lt (K := K)
      refine ⟨σ₀, ![p, q, p', q', 0, 0], hσ₀, fun φ hφ σ hσ hσ' hR => ?_⟩
      have h₀ {R : Fin m → K} (h : NearΓ σ (φ R) (nrm (ℓ R))) (hR : ℓ R = 0) : φ R = 0 := by
        have h₁ := h.1
        rw [hR, nrm_eq_zero_iff.2 rfl, mul_zero] at h₁
        exact nonpos_iff_eq_zero.1 h₁
      have e₁ : φ p = 0 := h₀ (hR 0) hp
      have e₂ : φ q = 0 := h₀ (hR 1) hq
      have e₃ : φ p' = 0 := h₀ (hR 2) hp'
      have e₄ : φ q' = 0 := h₀ (hR 3) hq'
      rw [e₁, e₂, e₃, e₄]
    have hq : ℓ q ≠ 0 := fun hq => hp (nrm_eq_zero_iff.1 (hpq ▸ nrm_eq_zero_iff.2 hq))
    obtain ⟨c, c', hc, hc', hcp, hcp', hlt⟩ := exists_scale h₁ h₂ hp
    obtain ⟨e, e', he, he', heq, heq', hlt'⟩ := exists_scale h₃ h₄ hq
    obtain ⟨σ₀, hσ₀, h⟩ := exists_mul_sq_lt_one
      (s := {nrm (c⁻¹ • ℓ p - c'⁻¹ • ℓ p'), nrm (e⁻¹ • ℓ q - e'⁻¹ • ℓ q')}) (toFinite _) (by
        rintro _ (rfl | rfl)
        · exact hlt
        · exact hlt')
    refine ⟨σ₀, ![p, q, p', q', c⁻¹ • p - c'⁻¹ • p', e⁻¹ • q - e'⁻¹ • q'], hσ₀,
      fun φ hφ σ hσ hσ' hR => ?_⟩
    have h₇ := key' hc hc' hcp hφ hσ (lt_of_le_of_lt (by gcongr) (h _ (mem_insert _ _))) (hR 0)
      (hR 4)
    have h₈ := key' he he' heq hφ hσ
      (lt_of_le_of_lt (by gcongr) (h _ (mem_insert_of_mem _ rfl))) (hR 1) (hR 5)
    rw [heq, heq', ← hpq, ← hpq', ← hcp, ← hcp'] at h₈
    rw [← mul_le_mul_iff_left₀ (v_pos hc'), h₇, h₈, mul_le_mul_iff_left₀ (v_pos hc)]
  · obtain ⟨σ₀, hσ₀, h⟩ := key hpq
    obtain ⟨σ₁, hσ₁, h'⟩ := key (h₆.1 hpq)
    refine ⟨min σ₀ σ₁, ![p, q, p', q', 0, 0], lt_min hσ₀ hσ₁, fun φ hφ σ hσ hσ' hR => ?_⟩
    exact iff_of_false (h φ σ hσ (hσ'.trans (min_le_left _ _)) (hR 1) (hR 0)).not_ge
      (h' φ σ hσ (hσ'.trans (min_le_right _ _)) (hR 3) (hR 2)).not_ge

/-! ### The embedding -/

instance : UniformlyFinite K (k K) := by
  refine ⟨fun {l A} hA => ?_⟩
  obtain ⟨N, hN⟩ := exists_encard_le_k hA
  refine ⟨N, fun c => (hN c).symm.imp_left fun h hfin => ?_⟩
  have h₁ := hfin.union (finite_of_encard_le_coe h)
  rw [union_compl_self] at h₁
  exact infinite_univ h₁

/-- **Embeddings into a power of the residue field.** If the sort `M` of `K` is covered by the
residue field, then there is a definable embedding of `M` into a power of the residue field. -/
theorem exists_embedding_k {M : Type*} [PlotSpace valLang K M] [IsSort valLang K M]
    (h : Cov K (univ : Set M)) :
    ∃ (n : ℕ) (e : M → Fin n → k K), Function.Injective e ∧ Def[K] e := by
  classical
  obtain ⟨n, π, hπ, hπ'⟩ := IsSort.exists_param valLang K M
  obtain ⟨r, Q, hQ, hQfin, hrep⟩ := exists_representatives h hπ hπ'
  -- the description of the set of the representatives of an element
  obtain ⟨q, d, P, P', θ, hP, hP', hθ⟩ := exists_description
    (S := fun s : Fin n → K => {x | π x = π s})
    (.ofPred (.eq_sort (hπ'.comp .snd) (hπ'.comp .fst)))
  let e := Fintype.equivFin (Fin n → Fin (d + 1))
  let m := Fintype.card (Fin n → Fin (d + 1))
  let p (i : Fin q) (s : Fin n → K) : Fin m → K := fun j => P i s (e.symm j)
  let p' (i : Fin q) (s : Fin n → K) : Fin m → K := fun j => P' i s (e.symm j)
  have hp (i) (s x : Fin n → K) : evl e (p i s) x = pol (P i s) x := by simp [evl, p]
  have hp' (i) (s x : Fin n → K) : evl e (p' i s) x = pol (P' i s) x := by simp [evl, p']
  have hpdef (i) : Def[K] (p i) := by
    have := hP i
    fun_prop
  have hpdef' (i) : Def[K] (p' i) := by
    have := hP' i
    fun_prop
  -- the finitely many seminorms
  obtain ⟨𝓛, h𝓛, hlim⟩ := exists_finite_limitForms e hπ' hQ hQfin hrep (Fin q × Fin 6)
  have := h𝓛.to_subtype
  -- the residues that belong to a representative and to a seminorm
  let I (ℓ : 𝓛) : Type := Fin q × ((Fin ℓ.1.1 × Fin ℓ.1.1 ⊕ Fin ℓ.1.1) ⊕
    (Fin ℓ.1.1 × Fin ℓ.1.1 ⊕ Fin ℓ.1.1) ⊕ Bool)
  let g (ℓ : 𝓛) (s : Fin n → K) : Fin (Fintype.card (I ℓ)) → k K := fun j =>
    pairData (ℓ.1.2 (p ((Fintype.equivFin (I ℓ)).symm j).1 s))
      (ℓ.1.2 (p' ((Fintype.equivFin (I ℓ)).symm j).1 s)) ((Fintype.equivFin (I ℓ)).symm j).2
  have hg (ℓ) : Def[K] (g ℓ) := by
    refine .pi fun j => ?_
    have h₁ := hpdef ((Fintype.equivFin (I ℓ)).symm j).1
    have h₂ := hpdef' ((Fintype.equivFin (I ℓ)).symm j).1
    have h₃ := def_linearMap ℓ.1.2
    have h₄ : Def[K] fun s => pairData (ℓ.1.2 (p ((Fintype.equivFin (I ℓ)).symm j).1 s))
        (ℓ.1.2 (p' ((Fintype.equivFin (I ℓ)).symm j).1 s)) :=
      def_pairData (h₃.comp h₁) (h₃.comp h₂)
    fun_prop
  -- the residues determine the element
  let Lim (ℓ : 𝓛) (w : M) : Prop :=
    ∃ a, HasLimit e Q π (Fin q × Fin 6) a w fun R => nrm (ℓ.1.2 R)
  have key (ℓ : 𝓛) {s s' : Fin n → K} (hs : Lim ℓ (π s)) (hss' : g ℓ s = g ℓ s') : π s = π s' := by
    have hdata (i : Fin q) : SameData (ℓ.1.2 (p i s)) (ℓ.1.2 (p' i s)) (ℓ.1.2 (p i s'))
        (ℓ.1.2 (p' i s')) := by
      refine sameData_of_pairData_eq (funext fun j => ?_)
      simpa [g] using congrFun hss' (Fintype.equivFin (I ℓ) (i, j))
    choose σ R hσ hR using fun i => exists_forall_le_iff ℓ.1.2 (hdata i)
    obtain ⟨σ₀, hσ₀, h₀⟩ := exists_one_lt_forall_le (finite_range σ) (by
      rintro _ ⟨i, rfl⟩
      exact hσ i)
    obtain ⟨a, ha⟩ := hs
    obtain ⟨z, x, ⟨-, hx⟩, hx'⟩ := Filter.Eventually.exists (ha (fun i => R i.1 i.2) σ₀ hσ₀)
    have h₁ : x ∈ {x | π x = π s} := hx
    rw [hθ] at h₁
    have h₂ : x ∈ {x | π x = π s'} := by
      rw [hθ]
      refine (iff_of_eq (congrArg θ (Set.ext fun i => ?_))).1 h₁
      have h₃ := hR i (fun R => v (evl e R x)) (isSeminorm_evl e x) σ₀ hσ₀
        (h₀ _ (mem_range_self i)) fun j => hx' (i, j)
      simpa only [mem_ofPred_eq, hp, hp'] using h₃
    exact hx.symm.trans h₂
  -- finite sets of residues
  have hstep (ℓ : 𝓛) : ∃ (m : ℕ) (q : M → Fin m → k K), Def[K] q ∧
      ∀ w w', q w = q w' → Lim ℓ w → w = w' := by
    have hLim : Def[K] (Lim ℓ) := by
      have h₃ := def_linearMap ℓ.1.2
      have : IsSort valLang K (Fin q × Fin 6 → Fin m → K) := inferInstance
      refine .exists_sort (.forall_sort (.forall_sort (.imp (by fun_prop) (def_mem_genFilter
        (.ofPred (.exists_sort (.and (.and (by fun_prop) (.eq_sort (hπ'.comp .snd) (by fun_prop)))
          (.forall_finite fun i => ?_)))) (by fun_prop)))))
      unfold NearΓ
      fun_prop
    obtain ⟨A, hA, hA'⟩ := exists_finite_choice_k (X := M)
      (S := fun w => {ζ | Lim ℓ w ∧ ∃ s, π s = w ∧ g ℓ s = ζ}) (.ofPred (.and (hLim.comp .fst)
        (.exists_sort (.and (.eq_sort (hπ'.comp .snd) (by fun_prop))
          (.eq_sort ((hg ℓ).comp .snd) (by fun_prop))))))
    obtain ⟨N, hN⟩ := exists_infinite_or_encard_le hA
    obtain ⟨m, q, hq, hq'⟩ := exists_code (F := k K) (by fun_prop) (by fun_prop) hA
      fun w => (hN w).resolve_left (not_infinite.2 (hA' w).2.1)
    refine ⟨m, q, hq, fun w w' hww' hw => ?_⟩
    obtain ⟨s, rfl⟩ := hπ w
    obtain ⟨ζ, hζ, hζ'⟩ := hq' _ w' hww' ((hA' _).2.2 ⟨g ℓ s, hw, s, rfl, rfl⟩)
    obtain ⟨-, s₁, hs₁, h₁⟩ := (hA' _).1 hζ
    obtain ⟨-, s₂, rfl, h₂⟩ := (hA' _).1 hζ'
    rw [← hs₁]
    exact key ℓ (hs₁ ▸ hw) (h₁.trans h₂.symm)
  choose m' q' hq hq' using hstep
  have := Fintype.ofFinite 𝓛
  let E := Fintype.equivFin (Σ ℓ : 𝓛, Fin (m' ℓ))
  refine ⟨_, fun w j => q' (E.symm j).1 w (E.symm j).2, fun w w' hww' => ?_, .pi fun j => ?_⟩
  · obtain ⟨ℓ, hℓ, hℓ'⟩ := hlim w
    refine hq' ⟨ℓ, hℓ⟩ w w' (funext fun j => ?_) hℓ'
    have h₁ := congrFun hww' (E ⟨⟨ℓ, hℓ⟩, j⟩)
    beta_reduce at h₁
    rwa [E.symm_apply_apply] at h₁
  · have := hq (E.symm j).1
    fun_prop

end P0021
