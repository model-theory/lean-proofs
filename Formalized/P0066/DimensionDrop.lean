module

public import Formalized.Common.OMinimalFrontier

/-!
# P0066: the dimension drops

Let `E` be the union of a definable family of sets `X t` that increases as `t > 0` decreases to `0`,
and let `L` be a definable set. In the proof that the complement of `E` is again a union of this
kind, we pass from `L` to the set `L'` of all points that are for every `t > 0` in the closure of
`K \ X t`, where `K` is the closure of `E ∩ L`. We show that the dimension of `L'` is smaller than
the dimension of `L`, and that `L'` is empty if `L` is finite. So this process ends after finitely
many steps.

A point of `L'` is either a point of `K` outside of `E ∩ L`, or it belongs to some `X t`, and then
it is a point of the closure of `K \ X t` outside of `K \ X t`. Both kinds of points are covered by
the frontier inequality `Real.OMinimalStructure.hasDimLe_closure_sdiff`.
-/

@[expose] public section

namespace P0066

open Set Filter Topology Real Real.OMinimalStructure

variable {D : Real.OMinimalStructure} {d e : ℕ} {X : ℝ → Set (Fin d → ℝ)}

/-- **The dimension drops.** Let `X t` be a definable family of sets that increases as `t` decreases
to `0`, and let `E` be its union. Let `L` be a definable set of dimension at most `e + 1`, and let
`K` be the closure of `E ∩ L`. Then the points that are for every `t > 0` in the closure of
`K \ X t` form a set of dimension at most `e`. -/
theorem HasDimLe.drop (hmono : ∀ s t, 0 < s → s ≤ t → X t ⊆ X s)
    (hdef : D.IsDefinable {y : Fin (d + 1) → ℝ |
      0 < y (Fin.last d) ∧ Fin.init y ∈ X (y (Fin.last d))})
    {L : Set (Fin d → ℝ)} (hL : D.IsDefinable L) (hdim : HasDimLe L (e + 1)) :
    HasDimLe (⋂ t ∈ Ioi (0 : ℝ), closure (closure ((⋃ s ∈ Ioi (0 : ℝ), X s) ∩ L) \ X t)) e := by
  set E := ⋃ s ∈ Ioi (0 : ℝ), X s with hE
  have hX : ∀ t, 0 < t → D.IsDefinable (X t) := fun t ht ↦ by
    refine (isDefinable_preimage hdef (g := fun x ↦ Fin.snoc x t) fun i ↦ ?_).of_eq
      (by ext x; simp [ht])
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using isDefinableFun_const D d t
    · simpa using isDefinableFun_apply D j
  have hEL : D.IsDefinable (E ∩ L) := (hdef.exists_snoc.of_eq (by ext x; simp [hE])).inter hL
  have hELd : HasDimLe (E ∩ L) (e + 1) := hdim.subset inter_subset_right
  have hK : ∀ n : ℕ, D.IsDefinable (closure (E ∩ L) \ X (1 / (n + 1))) := fun n ↦
    hEL.closure.sdiff (hX _ Nat.one_div_pos_of_nat)
  -- the limit points of `E ∩ L` outside of `E ∩ L`, and the limit points of `K \ X t` in `X t`
  have h : HasDimLe (⋃ o : Option ℕ, o.elim (closure (E ∩ L) \ (E ∩ L)) fun n ↦
      closure (closure (E ∩ L) \ X (1 / (n + 1))) \ (closure (E ∩ L) \ X (1 / (n + 1)))) e := by
    refine hasDimLe_iUnion (D := D) ?_ ?_
    · rintro (_ | n)
      · exact hEL.closure.sdiff hEL
      · exact (hK n).closure.sdiff (hK n)
    · rintro (_ | n)
      · exact hasDimLe_closure_sdiff hEL hELd
      · exact hasDimLe_closure_sdiff (hK n) ((hasDimLe_closure hEL hELd).subset sdiff_subset)
  refine h.subset fun x hx ↦ ?_
  rw [mem_iInter₂] at hx
  have hxK : x ∈ closure (E ∩ L) :=
    closure_minimal sdiff_subset isClosed_closure (hx 1 (mem_Ioi.2 one_pos))
  by_cases hxE : x ∈ E ∩ L
  · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hxE.1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mem_Ioi.1 ht)
    exact mem_iUnion.2 ⟨some n, hx _ Nat.one_div_pos_of_nat,
      fun h ↦ h.2 (hmono _ t Nat.one_div_pos_of_nat hn.le hxt)⟩
  · exact mem_iUnion.2 ⟨none, hxK, hxE⟩

/-- If `L` is finite, then the set of the previous theorem is empty. -/
theorem drop_finite (hmono : ∀ s t, 0 < s → s ≤ t → X t ⊆ X s)
    {L : Set (Fin d → ℝ)} (hL : L.Finite) :
    ⋂ t ∈ Ioi (0 : ℝ), closure (closure ((⋃ s ∈ Ioi (0 : ℝ), X s) ∩ L) \ X t) = ∅ := by
  set E := ⋃ s ∈ Ioi (0 : ℝ), X s
  have hfin : (E ∩ L).Finite := hL.subset inter_subset_right
  -- all points of the finite set `E ∩ L` belong to the same set `X t`
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ E ∩ L, x ∈ X t := by
    refine hfin.eventually_all.2 fun x hx ↦ ?_
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx.1
    filter_upwards [Ioc_mem_nhdsGT (mem_Ioi.1 hs)] with t ht using hmono t s ht.1 ht.2 hxs
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  refine eq_empty_of_subset (biInter_subset_of_mem ht0) ?_
  rw [hfin.isClosed.closure_eq, sdiff_eq_empty.2 ht, closure_empty]

end P0066
