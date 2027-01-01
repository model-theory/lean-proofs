module

public import Mathlib.GroupTheory.Index

/-!
# P0048: a delta system of subgroups

Let `Λ 0, Λ 1, …` be normal subgroups of a group `Γ` that lie in a subgroup `D` and have bounded
index in `D`. Then there are a subgroup `S` and an infinite set `J` of indices such that the groups
`Λ j`, for `j ∈ J`, lie in `S` and are independent over `S` in the following sense. Every infinite
subset of `J` contains indices `j 0 < ⋯ < j (k - 1)` such that elements `γ 0, …, γ (k - 1)` of one
coset of `S` always have a common approximation: there is an element `g` with
`g ∈ γ r * Λ (j r)` for all `r` (`P0048.exists_delta_system`).

In the application `Γ` is a Galois group and the groups `Λ j` belong to finite Galois extensions of
bounded degree. The theorem says that infinitely many of them are linearly disjoint over a common
subextension.
-/

@[expose] public section

namespace P0048

variable {Γ : Type*} [Group Γ]

/-- There are only finitely many groups between a subgroup of finite index and the whole group. -/
theorem finite_setOf_le_le {W D : Subgroup Γ} (h : (W.subgroupOf D).FiniteIndex) :
    {T : Subgroup Γ | W ≤ T ∧ T ≤ D}.Finite := by
  have : Finite (D ⧸ W.subgroupOf D) := Subgroup.finite_quotient_of_finiteIndex
  refine Set.Finite.of_injOn (t := Set.univ)
    (f := fun T : Subgroup Γ => (QuotientGroup.mk '' {x : D | (x : Γ) ∈ T} :
      Set (D ⧸ W.subgroupOf D))) (fun _ _ => Set.mem_univ _) ?_ Set.finite_univ
  have key : ∀ T T' : Subgroup Γ, W ≤ T' → T ≤ D →
      (QuotientGroup.mk '' {x : D | (x : Γ) ∈ T} : Set (D ⧸ W.subgroupOf D)) =
        QuotientGroup.mk '' {x : D | (x : Γ) ∈ T'} → T ≤ T' := by
    intro T T' hW hD heq x hx
    have hx' : (QuotientGroup.mk (⟨x, hD hx⟩ : D) : D ⧸ W.subgroupOf D) ∈
        (QuotientGroup.mk '' {x : D | (x : Γ) ∈ T'} : Set (D ⧸ W.subgroupOf D)) :=
      heq ▸ Set.mem_image_of_mem _ hx
    obtain ⟨y, hy, hyx⟩ := hx'
    have := hW (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 hyx))
    simpa using T'.mul_mem hy this
  exact fun T hT T' hT' heq => le_antisymm (key T T' hT'.1 hT.2 heq) (key T' T hT.1 hT'.2 heq.symm)

/-- The groups `Λ j` of bounded index in `D` contain a system that is maximal in the following
sense: infinitely many of them lie in `S`, and every subgroup `W` of `S` of finite index generates
`S` together with all but finitely many of them. -/
theorem exists_maximal_bound (Λ : ℕ → Subgroup Γ) {D : Subgroup Γ} (hD : ∀ j, Λ j ≤ D) {b : ℕ}
    (hb : ∀ j, (Λ j).relIndex D ≠ 0 ∧ (Λ j).relIndex D ≤ b) :
    ∃ S ≤ D, {j | Λ j ≤ S}.Infinite ∧
      ∀ W ≤ S, W.relIndex D ≠ 0 → {j | Λ j ≤ S ∧ Λ j ⊔ W ≠ S}.Finite := by
  let P (e : ℕ) : Prop := ∃ S ≤ D, {j | Λ j ≤ S}.Infinite ∧ S.relIndex D = e
  have hle : ∀ S ≤ D, {j | Λ j ≤ S}.Infinite → S.relIndex D ≤ b := by
    intro S hS hinf
    obtain ⟨j, hj⟩ := hinf.nonempty
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (hb j).1)
      (Subgroup.relIndex_dvd_of_le_left D hj)).trans (hb j).2
  have hP : ∃ e, P e := ⟨_, D, le_rfl, by simpa [hD] using Set.infinite_univ, rfl⟩
  obtain ⟨e, he, hmax⟩ : ∃ e, P e ∧ ∀ e', P e' → e' ≤ e := by
    classical
    have hbd : ∀ e, P e → e ≤ b := fun e ⟨S, hS, hinf, hSe⟩ => hSe ▸ hle S hS hinf
    exact ⟨Nat.findGreatest P b, Nat.findGreatest_spec (hbd _ hP.choose_spec) hP.choose_spec,
      fun e' he' => Nat.le_findGreatest (hbd _ he') he'⟩
  obtain ⟨S, hS, hinf, rfl⟩ := he
  refine ⟨S, hS, hinf, fun W hW hWD => by_contra fun hbad => ?_⟩
  have hfin := finite_setOf_le_le (W := W) (D := D) ⟨hWD⟩
  obtain ⟨T, hT, hTinf⟩ : ∃ T ∈ {T : Subgroup Γ | W ≤ T ∧ T ≤ D},
      {j ∈ {j | Λ j ≤ S ∧ Λ j ⊔ W ≠ S} | Λ j ⊔ W = T}.Infinite := by
    by_contra! hcon
    refine hbad ((hfin.biUnion fun T hT => hcon T hT).subset fun j hj => ?_)
    exact Set.mem_biUnion (show Λ j ⊔ W ∈ {T : Subgroup Γ | W ≤ T ∧ T ≤ D} from
      ⟨le_sup_right, sup_le (hD j) (hW.trans hS)⟩) ⟨hj, rfl⟩
  obtain ⟨j, ⟨hj, hj'⟩, rfl⟩ := hTinf.nonempty
  have hlt : Λ j ⊔ W < S := lt_of_le_of_ne (sup_le hj hW) hj'
  have hinf' : {i | Λ i ≤ Λ j ⊔ W}.Infinite := by
    refine hTinf.mono ?_
    rintro i ⟨-, hi⟩
    exact le_sup_left.trans_eq hi
  have h₁ := hmax _ ⟨_, hT.2, hinf', rfl⟩
  have h₂ : (Λ j ⊔ W).relIndex S * S.relIndex D = (Λ j ⊔ W).relIndex D :=
    Subgroup.relIndex_mul_relIndex _ _ _ hlt.le hS
  have h₃ : (Λ j ⊔ W).relIndex D ≠ 0 := fun h =>
    (hb j).1 (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.relIndex_dvd_of_le_left D le_sup_left))
  have h₄ : (Λ j ⊔ W).relIndex S ≠ 1 := fun h => hlt.not_ge (Subgroup.relIndex_eq_one.1 h)
  have h₅ : S.relIndex D ≠ 0 := fun h => h₃ (by rw [← h₂, h, mul_zero])
  have h₆ : (Λ j ⊔ W).relIndex S ≠ 0 := fun h => h₃ (by rw [← h₂, h, zero_mul])
  have : 2 * S.relIndex D ≤ (Λ j ⊔ W).relIndex D :=
    h₂ ▸ Nat.mul_le_mul_right _ (by lia)
  lia

/-- **A delta system of subgroups.** Let the groups `Λ j` be normal in `Γ`, contained in `D` and of
bounded index in `D`. There are a subgroup `S` of `D` and an infinite set `J` of indices `j` with
`Λ j ≤ S` such that every infinite subset `J'` of `J` contains, for every `k`, indices
`j 0 < ⋯ < j (k - 1)` with the following property. If elements `γ r` lie in the coset `c S`, then
there is an element `g` of this coset with `(γ r)⁻¹ g ∈ Λ (j r)` for all `r`. -/
theorem exists_delta_system (Λ : ℕ → Subgroup Γ) [∀ j, (Λ j).Normal] {D : Subgroup Γ}
    (hD : ∀ j, Λ j ≤ D) {b : ℕ} (hb : ∀ j, (Λ j).relIndex D ≠ 0 ∧ (Λ j).relIndex D ≤ b) :
    ∃ S ≤ D, ∃ J : Set ℕ, J.Infinite ∧ (∀ j ∈ J, Λ j ≤ S) ∧ ∀ J' ⊆ J, J'.Infinite → ∀ k,
      ∃ j : Fin k → ℕ, StrictMono j ∧ (∀ r, j r ∈ J') ∧ ∀ (c : Γ) (γ : Fin k → Γ),
        (∀ r, c⁻¹ * γ r ∈ S) → ∃ g, c⁻¹ * g ∈ S ∧ ∀ r, (γ r)⁻¹ * g ∈ Λ (j r) := by
  obtain ⟨S, hS, hinf, hfin⟩ := exists_maximal_bound Λ hD hb
  refine ⟨S, hS, _, hinf, fun _ => id, fun J' hJ' hJ'inf k => ?_⟩
  induction k with
  | zero => exact ⟨Fin.elim0, fun r => r.elim0, fun r => r.elim0, fun c _ _ =>
      ⟨c, by simp, fun r => r.elim0⟩⟩
  | succ k ih =>
    obtain ⟨j, hj, hjJ, hlift⟩ := ih
    -- The intersection of the groups that have been chosen.
    let W : Subgroup Γ := S ⊓ ⨅ r, Λ (j r)
    have hWD : W.relIndex D ≠ 0 := by
      refine Subgroup.relIndex_inf_ne_zero (fun h => ?_)
        (Subgroup.relIndex_iInf_ne_zero fun r => (hb (j r)).1)
      obtain ⟨i, hi⟩ := hinf.nonempty
      exact (hb i).1 (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.relIndex_dvd_of_le_left D hi))
    obtain ⟨i, hiJ, hi⟩ := (hJ'inf.sdiff ((hfin W inf_le_left hWD).union
      (Set.finite_Iic (Finset.univ.sup j)))).nonempty
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Iic, not_or, not_and, not_not,
      not_le] at hi
    have hiS : Λ i ⊔ W = S := hi.1 (hJ' hiJ)
    refine ⟨Fin.snoc j i, ?_, ?_, fun c γ hγ => ?_⟩
    · intro r
      refine Fin.lastCases (fun h => ?_) (fun r' h => ?_)
      · obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 h.ne
        simpa using (Finset.le_sup (Finset.mem_univ r)).trans_lt hi.2
      · obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans (Fin.castSucc_lt_last r')).ne
        simpa using hj (Fin.castSucc_lt_castSucc_iff.1 h)
    · intro r
      refine Fin.lastCases ?_ (fun r => ?_) r
      · simpa using hiJ
      · simpa using hjJ r
    · obtain ⟨g₀, hg₀, hg₀'⟩ := hlift c (fun r => γ r.castSucc) fun r => hγ _
      have hmem : g₀⁻¹ * γ (Fin.last k) ∈ W ⊔ Λ i := by
        rw [sup_comm, hiS]
        simpa [mul_assoc] using S.mul_mem (S.inv_mem hg₀) (hγ (Fin.last k))
      obtain ⟨μ, hμ, ν, hν, hμν⟩ := Subgroup.mem_sup_of_normal_right.1 hmem
      refine ⟨g₀ * μ, by simpa [mul_assoc] using S.mul_mem hg₀ hμ.1, fun r => ?_⟩
      refine Fin.lastCases ?_ (fun r => ?_) r
      · have : (γ (Fin.last k))⁻¹ * (g₀ * μ) = ν⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, mul_assoc, mul_assoc, hμν]
          simp
        simpa [this] using hν
      · have := (Λ (j r)).mul_mem (hg₀' r) ((Subgroup.mem_iInf.1 hμ.2) r)
        simpa [mul_assoc] using this

end P0048
