module

public import Formalized.P0080.Chain

/-!
# Unions over small index sets

Let `M` be a tame structure with a dense linear order without endpoints, and let `R` be a definable
family of subsets of `M` with empty interior. We show that the union of the family has empty
interior in the following two cases.

* The index set is a definable subset of `M` with empty interior (`P0080.Tame.interior_biUnion`).
* The index set is a definable set of `n`-tuples, and its images under the `n` coordinate functions
  have empty interior (`P0080.Tame.interior_iUnion_tuple`).

The second statement follows from the first one by induction on `n`. The proof of the first one goes
from local to global. Let us say that a point `x` is *good* if there is an open interval `I` around
`x` such that the union of the sets `R d` with `d ∈ I` has empty interior. If all points of a
definable convex set `J` are good, then the union of the sets `R d` with `d ∈ J` has empty interior
(`P0080.Tame.interior_biUnion_of_local`). This follows from definable completeness and from the
theorem on chains (`P0080.Tame.interior_iUnion_of_chain`). Now consider the set of the points that
are not good. It is definable, and it is contained in the closure of the index set. So it has empty
interior. If it had an isolated point `x`, then the points close to `x` on both sides would be good,
and it would follow that `x` is good. So the set has no isolated points. In a tame structure, a
definable set with empty interior and without isolated points is empty. Hence all points are good,
and we can take `J = M`.

This proof does not use a group structure on `M`.
-/

@[expose] public section

open Set Topology

namespace P0080

open FirstOrder FirstOrder.Language

variable {L : Language} [L.IsOrdered] {M : Type*} [LinearOrder M] [TopologicalSpace M]
  [OrderTopology M] [L.Structure M] [L.OrderedStructure M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M]

namespace Tame

/-- In a tame structure, the union of a definable chain of subsets of `M` with empty interior has
empty interior. Here the index set is a definable subset of `M`. -/
theorem interior_biUnion_of_chain (h : Tame L M) {J : Set M} (hJ : L.IsDefinableSet M J)
    {A : M → Set M} (hA : L.DefinableMap M A) (hc : ∀ s ∈ J, ∀ t ∈ J, A s ⊆ A t ∨ A t ⊆ A s)
    (hA' : ∀ t ∈ J, interior (A t) = ∅) : interior (⋃ t ∈ J, A t) = ∅ := by
  refine h.interior_iUnion_of_chain (by fun_prop (disch := assumption)) (fun s t => ?_) fun t => ?_
  · by_cases hs : s ∈ J
    · by_cases ht : t ∈ J
      · simpa [hs, ht] using hc s hs t ht
      · simp [ht]
    · simp [hs]
  · by_cases ht : t ∈ J
    · simpa [ht] using hA' t ht
    · simp [ht]

/-- **From local to global.** Let `R` be a definable family of subsets of `M`, and let `J` be a
definable convex set. Suppose that every point of `J` lies in an open interval `I` such that the
union of the sets `R d` with `d ∈ I` has empty interior. Then the union of the sets `R d` with
`d ∈ J` has empty interior. -/
theorem interior_biUnion_of_local (h : Tame L M) {R : M → Set M} (hR : L.DefinableMap M R)
    {J : Set M} (hJ : L.IsDefinableSet M J) (hJ' : J.OrdConnected)
    (hloc : ∀ x ∈ J, ∃ a b, a < x ∧ x < b ∧ interior (⋃ d ∈ Ioo a b, R d) = ∅) :
    interior (⋃ d ∈ J, R d) = ∅ := by
  -- the union over a closed interval with endpoints in `J`
  have h₁ : ∀ c ∈ J, ∀ d ∈ J, interior (⋃ e ∈ Icc c d, R e) = ∅ := by
    intro c hc d hd
    by_contra hne
    let B : Set M := {t | interior (⋃ e ∈ Icc c t, R e) ≠ ∅}
    have hB : L.IsDefinableSet M B := by
      simp only [IsDefinableSet, B, mem_ofPred_eq, mem_Icc, ne_eq]
      fun_prop
    have hcB : c ∈ lowerBounds B := fun t ht => by
      by_contra! htc
      exact ht (by simp [Icc_eq_empty_of_lt htc])
    -- let `τ` be the infimum of all `t` for which the union over `[c, t]` has an interior point
    obtain ⟨τ, hτ⟩ := h.exists_isGLB hB ⟨d, hne⟩ ⟨c, hcB⟩
    obtain ⟨a, b, haτ, hτb, hab⟩ := hloc τ (hJ'.out hc hd ⟨hτ.2 hcB, hτ.1 hne⟩)
    obtain ⟨t, ht, htb⟩ := (isGLB_lt_iff hτ).1 hτb
    obtain ⟨s, has, hsτ⟩ := exists_between haτ
    have hs : interior (⋃ e ∈ Icc c s, R e) = ∅ := by
      by_contra hs
      exact (hτ.1 hs).not_gt hsτ
    have h₂ := h.interior_union_eq_empty (by simp only [IsDefinableSet, mem_Icc]; fun_prop)
      (by simp only [IsDefinableSet, mem_Ioo]; fun_prop) hs hab
    rw [← biUnion_union] at h₂
    refine ht (eq_empty_of_subset (interior_mono (biUnion_subset_biUnion_left fun e he => ?_)) h₂)
    exact (le_or_gt e s).imp (fun hes => ⟨he.1, hes⟩)
      fun hse => ⟨has.trans hse, he.2.trans_lt htb⟩
  -- the union over all `e ∈ J` with `c ≤ e`
  have h₂ : ∀ c ∈ J, interior (⋃ e ∈ J ∩ Ici c, R e) = ∅ := by
    intro c hc
    have := h.interior_biUnion_of_chain hJ (A := fun d => ⋃ e ∈ Icc c d, R e)
      (by simp only [mem_Icc]; fun_prop)
      (fun s _ t _ => (le_total s t).imp
        (fun hst => biUnion_subset_biUnion_left (Icc_subset_Icc_right hst))
        fun hts => biUnion_subset_biUnion_left (Icc_subset_Icc_right hts)) (h₁ c hc)
    refine eq_empty_of_subset (interior_mono fun y hy => ?_) this
    obtain ⟨e, he, hy⟩ := mem_iUnion₂.1 hy
    exact mem_biUnion he.1 (mem_biUnion (⟨he.2, le_rfl⟩ : e ∈ Icc c e) hy)
  have := h.interior_biUnion_of_chain hJ (A := fun c => ⋃ e ∈ J ∩ Ici c, R e)
    (by simp only [mem_inter_iff, mem_Ici]; fun_prop (disch := assumption))
    (fun s _ t _ => (le_total t s).imp
      (fun hts => biUnion_subset_biUnion_left (inter_subset_inter_right J (Ici_subset_Ici.2 hts)))
      fun hst => biUnion_subset_biUnion_left (inter_subset_inter_right J (Ici_subset_Ici.2 hst))) h₂
  refine eq_empty_of_subset (interior_mono fun y hy => ?_) this
  obtain ⟨e, he, hy⟩ := mem_iUnion₂.1 hy
  exact mem_biUnion he (mem_biUnion (⟨he, le_rfl⟩ : e ∈ J ∩ Ici e) hy)

/-- In a tame structure, let `R` be a definable family of subsets of `M` with empty interior that is
indexed by the elements of `M`. If the set of all `d` for which `R d` is not empty has empty
interior, then the union of the family has empty interior. -/
theorem interior_iUnion (h : Tame L M) {R : M → Set M} (hR : L.DefinableMap M R)
    (hR' : ∀ d, interior (R d) = ∅) (hD : interior {d | (R d).Nonempty} = ∅) :
    interior (⋃ d, R d) = ∅ := by
  -- let `B` be the set of the points that are not good
  let B : Set M := {x | ∀ a b, a < x → x < b → interior (⋃ d ∈ Ioo a b, R d) ≠ ∅}
  have hgood : ∀ {x}, x ∉ B → ∃ a b, a < x ∧ x < b ∧ interior (⋃ d ∈ Ioo a b, R d) = ∅ :=
    fun {x} hx => by
      simpa only [B, mem_ofPred_eq, not_forall, not_not, exists_prop, ne_eq] using hx
  have hB : L.IsDefinableSet M B := by
    simp only [IsDefinableSet, B, mem_ofPred_eq, mem_Ioo, ne_eq]
    fun_prop
  -- `B` is contained in the closure of `{d | (R d).Nonempty}`, so it has empty interior
  have hB' : interior B = ∅ := by
    have hD' : L.IsDefinableSet M {d | (R d).Nonempty} := by
      simp only [IsDefinableSet, Set.Nonempty, mem_ofPred_eq]
      fun_prop
    refine eq_empty_of_subset (interior_mono fun x hx => ?_) (h.isNowhereDense hD' hD)
    rw [mem_closure_iff_forall_lt]
    intro a b hax hxb
    by_contra! hne
    refine hx a b hax hxb (eq_empty_of_subset interior_subset ?_)
    simp only [iUnion_eq_empty]
    intro d hd
    by_contra hd'
    exact (hne d (ne_empty_iff_nonempty.1 hd') hd.1).not_gt hd.2
  -- `B` has no isolated points
  have hfix : relDerivedSet B = B := by
    refine relDerivedSet_subset.antisymm fun x hx => mem_relDerivedSet_iff.2 ⟨hx, ?_⟩
    intro a b hax hxb
    by_contra! hne
    have h₁ := h.interior_biUnion_of_local hR (J := Ioo a x)
      (by simp only [IsDefinableSet, mem_Ioo]; fun_prop) ordConnected_Ioo
      fun y hy => hgood fun hyB => (hne y hyB hy.2.ne hy.1).not_gt (hy.2.trans hxb)
    have h₂ := h.interior_biUnion_of_local hR (J := Ioo x b)
      (by simp only [IsDefinableSet, mem_Ioo]; fun_prop) ordConnected_Ioo
      fun y hy => hgood fun hyB => (hne y hyB hy.1.ne' (hax.trans hy.1)).not_gt hy.2
    have h₃ := h.interior_union_eq_empty (by simp only [IsDefinableSet, mem_Ioo]; fun_prop)
      (by simp only [IsDefinableSet, mem_Ioo]; fun_prop) h₁ h₂
    have h₄ := h.interior_union_eq_empty
      (by simp only [IsDefinableSet, mem_union, mem_Ioo]; fun_prop)
      (by unfold IsDefinableSet; fun_prop) h₃ (hR' x)
    refine hx a b hax hxb (eq_empty_of_subset (interior_mono fun y hy => ?_) h₄)
    obtain ⟨d, hd, hy⟩ := mem_iUnion₂.1 hy
    obtain hdx | rfl | hxd := lt_trichotomy d x
    · exact .inl (.inl (mem_biUnion (⟨hd.1, hdx⟩ : d ∈ Ioo a x) hy))
    · exact .inr hy
    · exact .inl (.inr (mem_biUnion (⟨hxd, hd.2⟩ : d ∈ Ioo x b) hy))
  -- so `B` is empty, and all points are good
  obtain ⟨N, hN⟩ := h.exists_iterate_eq_empty (E := fun _ => B) (.const_set hB)
  have hempty : ∀ x, x ∉ B := fun x hx => by
    have := hN x hB'
    rw [Function.iterate_fixed hfix N] at this
    exact this.subset hx
  simpa using h.interior_biUnion_of_local hR (J := univ)
    (by simp only [IsDefinableSet, mem_univ]; fun_prop) ordConnected_univ
    fun x _ => hgood (hempty x)

/-- **Unions over small index sets.** In a tame structure, let `D` be a definable subset of `M` with
empty interior, and let `R` be a definable family of subsets of `M` such that `R d` has empty
interior for all `d ∈ D`. Then the union of the sets `R d` with `d ∈ D` has empty interior. -/
theorem interior_biUnion (h : Tame L M) {D : Set M} (hD : L.IsDefinableSet M D)
    (hD' : interior D = ∅) {R : M → Set M} (hR : L.DefinableMap M R)
    (hR' : ∀ d ∈ D, interior (R d) = ∅) : interior (⋃ d ∈ D, R d) = ∅ := by
  refine h.interior_iUnion (by fun_prop (disch := assumption)) (fun d => ?_)
    (eq_empty_of_subset (interior_mono fun d ⟨y, hy⟩ => (mem_iUnion.1 hy).1) hD')
  by_cases hd : d ∈ D
  · simpa [hd] using hR' d hd
  · simp [hd]

/-- **Unions over small sets of tuples.** In a tame structure, let `R` be a definable family of
subsets of `M` with empty interior that is indexed by `n`-tuples. Suppose that, for every `k`, the
`k`-th coordinates of the tuples `a` for which `R a` is not empty form a set with empty interior.
Then the union of the family has empty interior. -/
theorem interior_iUnion_tuple (h : Tame L M) {n : ℕ} {R : (Fin n → M) → Set M}
    (hR : L.DefinableMap M R) (hR' : ∀ a, interior (R a) = ∅)
    (hR'' : ∀ k, interior {t | ∃ a, a k = t ∧ (R a).Nonempty} = ∅) :
    interior (⋃ a, R a) = ∅ := by
  induction n with
  | zero =>
    refine eq_empty_of_subset (interior_mono (iUnion_subset fun a => ?_)) (hR' finZeroElim)
    rw [Subsingleton.elim a finZeroElim]
  | succ n ih =>
    -- first take the union over all tuples with a fixed last coordinate `t`
    let R' : M → Set M := fun t => {y | ∃ a : Fin n → M, y ∈ R (Fin.snoc a t)}
    have h₁ : ∀ t, interior (R' t) = ∅ := fun t => by
      refine eq_empty_of_subset (interior_mono fun y hy => mem_iUnion.2 hy)
        (ih (R := fun a => R (Fin.snoc a t)) (by fun_prop) (fun a => hR' _) fun k => ?_)
      refine eq_empty_of_subset (interior_mono ?_) (hR'' k.castSucc)
      rintro s ⟨a, rfl, ha⟩
      exact ⟨Fin.snoc a t, by simp, ha⟩
    -- then take the union over all `t`
    refine eq_empty_of_subset (interior_mono (iUnion_subset fun a y hy => ?_))
      (h.interior_iUnion (R := R') (by fun_prop) h₁
        (eq_empty_of_subset (interior_mono ?_) (hR'' (Fin.last n))))
    · exact mem_iUnion.2 ⟨a (Fin.last n), Fin.init a, by rwa [Fin.snoc_init_self]⟩
    · rintro t ⟨y, a, hy⟩
      exact ⟨Fin.snoc a t, by simp, y, hy⟩

end Tame

end P0080
