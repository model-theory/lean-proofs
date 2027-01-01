module

public import Formalized.Common.Forking
public import Formalized.P0086.Tame.Bounded
public import Mathlib.RingTheory.Henselian
import Formalized.Common.HahnField.Models
import Formalized.Common.IndependenceSentence
import Formalized.Common.UncountableRows
import Formalized.Common.ValuedFieldNIP
import Formalized.P0086.General.ElementaryEmbedding
import Formalized.P0086.General.Rows
import Formalized.P0086.Tame.BoundedCopies
import Formalized.P0086.Tame.BoundedModels

/-!
# P0086: bounded fields are NTP₂

Let `(K, V)` be a perfect henselian field of characteristic `p` with a finite residue field and a
nontrivial divisible archimedean value group. We show that the valued field `K` is NTP₂ if it has
only finitely many extensions of each degree (`P0086.Tame.isNTP2_of_isBoundedOver`).

Suppose that the theory is not NTP₂. Then there is an inp-pattern with infinitely many rows, all of
which belong to the same formula `φ(x; y)` and the same number `k`.

* By `Formalized.Common.UncountableRows` there is a pattern of this kind with uncountably many rows
  and with columns indexed by `ℤ` in a saturated model `(U, W)`. The parameters are in a small
  elementary submodel `N`, and the shift of the row `i` is induced by an automorphism `g i` of `N`.
  There is a tuple `a` in `U` that satisfies the formulas `φ(x; d i 0)` for all `i`.
* By `Formalized.P0086.General.Rows` some `g i` extends to an automorphism `G` of the valued field
  `N(a)` that fixes the entries of `a`.
* By `Formalized.P0086.Tame.BoundedCopies` there is a tuple in `U` that satisfies `φ(x; d i j)` for
  `k` different numbers `j`. This contradicts the choice of `k`.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language HahnField IsLocalRing Set TauCeti ValuationSubring

universe u

namespace P0086.Tame

/-- The models of the complete theory of a structure are elementarily equivalent to it. -/
theorem elementarilyEquivalent_of_model {L : Language} {K M : Type*} [L.Structure K] [L.Structure M]
    (h : M ⊨ L.completeTheory K) : K ≅[L] M := by
  refine elementarilyEquivalent_iff.2 fun φ => ⟨fun h1 => h.realize_of_mem φ h1, fun h1 => ?_⟩
  by_contra h2
  have h3 : M ⊨ ∼φ := h.realize_of_mem (∼φ) (Sentence.realize_not K |>.2 h2)
  exact (Sentence.realize_not M).1 h3 h1

/-- **Automorphisms of saturated models.** Let `N` be a small elementary subfield of the monster
model `U`, and let `g` be an automorphism of the valued field `N`. Then there is an automorphism `s`
of the valued field `U` that extends `g`. -/
theorem exists_ringEquiv_of_isMonster {U : Type u} [S : valLang.Structure U] {κ : Cardinal.{u}}
    (hU : valLang.IsMonster κ U) [Field U] {W : ValuationSubring U} (hW : W.valStructure = S)
    (N : valLang.ElementarySubstructure U) (hN : #N < κ) (g : N ≃[valLang] N) :
    ∃ s : U ≃+* U, W.comap (s : U →+* U) = W ∧ ∀ c : N, s c = g c := by
  subst hW
  let := W.valStructure
  obtain ⟨σ, hσ⟩ := hU.exists_equiv (fun c : N => (c : U)) (fun c : N => (g c : U)) hN fun φ => by
    have h1 := N.subtype.map_formula φ id
    have h2 := N.subtype.map_formula φ g
    have h3 := g.toElementaryEmbedding.map_formula φ id
    exact h1.trans (h3.symm.trans h2.symm)
  obtain ⟨e, he, heW, -⟩ := exists_ringHom_of_elementaryEmbedding σ.toElementaryEmbedding
  refine ⟨RingEquiv.ofBijective e ⟨e.injective, fun y => ⟨σ.symm y, ?_⟩⟩, heW, fun c => ?_⟩
  · exact (he _).trans (σ.apply_symm_apply y)
  · exact (he _).trans (hσ c)

/-- **Bounded fields are NTP₂.** Let `(K, V)` be a perfect henselian field of characteristic `p`
with a finite residue field and a nontrivial divisible archimedean value group, and let `K` be
bounded. Then the valued field `K` is NTP₂. -/
theorem isNTP2_of_isBoundedOver {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectField K] {V : ValuationSubring K} [HenselianLocalRing V] [Finite (ResidueField V)]
    [MulArchimedean V.ValueGroup] (hV : V ≠ ⊤)
    (hdiv : ∀ (x : K) (n : ℕ), n ≠ 0 → ∃ y : K, V.valuation (y ^ n) = V.valuation x)
    (hb : IsBoundedOver K K) : (letI := V.valStructure; valLang.completeTheory K).IsNTP2 := by
  let := V.valStructure
  intro n m φ ⟨M, _, _, hMT, k, c, hrow, hpath⟩
  have h : IsInpPattern (fun _ : ℕ => φ) (fun _ => k) c := ⟨hrow, fun η s =>
    (hpath η (s.sup id + 1)).imp fun a ha i hi =>
      ha i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  obtain ⟨ι, _, U, _, hMU, hU, N, g, d, a, hNcard, -, hfix, hd, -, ha, hk, hψ⟩ :=
    h.exists_uncountable_shift_isMonster (Order.succ ℵ₁)
  have hKM : K ≅[valLang] M := elementarilyEquivalent_of_model hMT
  have hKU : K ≅[valLang] U := hKM.trans hMU
  have : U ⊨ Theory.valuedField := hKU.theory_model_iff.1 inferInstance
  obtain ⟨_, W, rfl⟩ := exists_valStructure_eq U
  let := W.valStructure
  have hκ : ℵ₀ < Order.succ (ℵ₁ : Cardinal.{0}) := aleph0_lt_aleph_one.trans (Order.lt_succ _)
  obtain ⟨hUb, hWne⟩ := isBoundedField_of_elementarilyEquivalent p hV hdiv hb hU.isSaturated hκ hKU
  have hNκ : #N < Order.succ (ℵ₁ : Cardinal.{0}) := by
    refine Order.lt_succ_of_le (hNcard.trans (max_le le_rfl ?_))
    exact (lift_le_aleph0.2 card_valLang_le).trans aleph0_lt_aleph_one.le
  -- the elementary submodel is an elementary subfield
  obtain ⟨N', hN'N, hN'⟩ := exists_subfield_eq_of_isModelSet (W := W) (S := N) ⟨N, rfl⟩
  have hmem (x : U) : x ∈ N' ↔ x ∈ N := by
    have h1 : x ∈ (N' : Set U) ↔ x ∈ (N : Set U) := by rw [hN'N]
    exact h1
  let ν : N' ≃ N := Equiv.subtypeEquivRight hmem
  let g' (i : ι) : N' ≃ N' := ν.trans ((g i).toEquiv.trans ν.symm)
  have hfix' (x : N') : {i | g' i x ≠ x}.Countable := by
    refine ((hfix (ν x)).subset ?_).countable
    intro i hi hi'
    exact hi ((congrArg ν.symm hi').trans (ν.symm_apply_apply x))
  -- the choice of a row
  let Ω := AlgebraicClosure U
  have := hUb.henselianLocalRing
  let O : ValuationSubring Ω := W.algebraicExtension Ω
  obtain ⟨i, E, hNE, haE, G, hEcard, hG, hGa, hGt⟩ := exists_ringAut_sameValueType (V := O)
    (e := algebraMap U Ω) (comap_algebraicExtension _) a g' hfix' fun r l ψ hψt b => by
      refine (hψ r l ψ ?_ b).mono ?_
      · exact hψt.imp fun t ht => by rwa [hMU.hasIndependencePropertyAt_iff]
      · rintro i ⟨c, hc⟩
        exact ⟨ν ∘ c, hc⟩
  have hEκ : #E < Order.succ (ℵ₁ : Cardinal.{0}) := by
    refine Order.lt_succ_of_le (hEcard.trans (max_le ?_ aleph0_lt_aleph_one.le))
    rw [mk_congr ν]
    exact Order.lt_succ_iff.1 hNκ
  have hGW : (W.comap E.subtype).comap (G : E →+* E) = W.comap E.subtype :=
    SameValueType.comap_eq (i := E.subtype) (g := E.subtype.comp (G : E →+* E)) hGt
  -- the automorphisms of the saturated model
  obtain ⟨s, hsW, hs⟩ := exists_ringEquiv_of_isMonster hU rfl N hNκ (g i)
  have hsG (c : N') : s c = G (Subfield.inclusion hNE c) := by
    rw [hG]
    exact hs (ν c)
  have hsN (c : U) (hc : c ∈ N') : s c ∈ N' ∧ s.symm c ∈ N' := by
    refine ⟨?_, ?_⟩
    · rw [hmem]
      have h1 := hs ⟨c, (hmem c).1 hc⟩
      rw [show s c = _ from h1]
      exact (g i _).2
    · rw [hmem]
      have h1 := hs ((g i).symm ⟨c, (hmem c).1 hc⟩)
      rw [(g i).apply_symm_apply] at h1
      rw [show s.symm c = _ from s.symm_apply_eq.2 h1.symm]
      exact ((g i).symm _).2
  let Γ : Subgroup ((U ≃+* U) × (E ≃+* E)) :=
    { carrier := {q | W.comap (q.1 : U →+* U) = W ∧ (∀ c ∈ N', q.1 c ∈ N' ∧ q.1.symm c ∈ N') ∧
        ∀ c : N', q.1 c = q.2 (Subfield.inclusion hNE c)}
      one_mem' := ⟨rfl, fun c hc => ⟨hc, hc⟩, fun _ => rfl⟩
      mul_mem' := by
        rintro ⟨t, q⟩ ⟨t', q'⟩ ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
        refine ⟨?_, fun c hc => ⟨(h2 _ (h2' c hc).1).1, (h2' _ (h2 c hc).2).2⟩, fun c => ?_⟩
        · have h4 : (W.comap (t : U →+* U)).comap (t' : U →+* U) = W := by
            rw [show W.comap (t : U →+* U) = W from h1]
            exact h1'
          exact h4
        · have h4 := h3 ⟨t' c, (h2' c c.2).1⟩
          refine h4.trans (congrArg (fun y : E => ((q y : E) : U)) (Subtype.ext (h3' c)))
      inv_mem' := by
        rintro ⟨t, q⟩ ⟨h1, h2, h3⟩
        refine ⟨?_, fun c hc => ⟨(h2 c hc).2, (h2 c hc).1⟩, fun c => ?_⟩
        · ext y
          have h4 : t⁻¹ y ∈ W.comap (t : U →+* U) ↔ t⁻¹ y ∈ W := by
            rw [show W.comap (t : U →+* U) = W from h1]
          have h5 : (t : U →+* U) (t⁻¹ y) = y := t.apply_symm_apply y
          rw [ValuationSubring.mem_comap, h5] at h4
          exact h4.symm
        · have h4 := h3 ⟨t.symm c, (h2 c c.2).2⟩
          have h5 : Subfield.inclusion hNE c = q (Subfield.inclusion hNE ⟨t.symm c, _⟩) :=
            Subtype.ext ((t.apply_symm_apply (c : U)).symm.trans h4)
          change t.symm c = (q.symm (Subfield.inclusion hNE c) : U)
          rw [h5, q.symm_apply_apply]
          rfl }
  have hΓ (j : ℤ) : ((s, G) ^ j : (U ≃+* U) × (E ≃+* E)) ∈ Γ :=
    Γ.zpow_mem ⟨hsW, hsN, hsG⟩ j
  -- the powers shift the row
  have hds (j : ℤ) (y : Fin m) : (s ^ j) (d i 0 y : U) = d i j y := by
    have h1 (j : ℤ) : s (d i j y : U) = d i (j + 1) y := (hs _).trans (congrArg _ (hd i j y))
    induction j using Int.induction_on with
    | zero => rfl
    | succ j ih =>
      rw [zpow_add_one, ← h1, ← ih, (Commute.zpow_self s (j : ℤ)).eq]
      rfl
    | pred j ih =>
      have h2 := h1 (-(j : ℤ) - 1)
      rw [sub_add_cancel, ← ih] at h2
      refine s.injective (Eq.trans ?_ h2.symm)
      change (s * s ^ (-(j : ℤ) - 1)) _ = _
      rw [← zpow_one_add, add_sub_cancel]
  obtain ⟨J, hJ, x, hx⟩ := hUb.exists_realize_copies hU.isSaturated hκ hWne hN' hEκ hNE
    (a := fun k => ⟨a k, haE k⟩) hGW hGa (σ := fun j => s ^ j) (fun j => (hΓ j).1)
    (fun j c hc => ((hΓ j).2.1 c hc).1) (fun j c => ((hΓ j).2.2 c).symm) φ
    (fun y => ν.symm (d i 0 y)) (ha i) k
  refine hk i J hJ ⟨x, fun j hj => ?_⟩
  have h1 := hx j hj
  have h2 : (fun y => (s ^ j) ((ν.symm (d i 0 y) : N') : U)) = fun y => (d i j y : U) :=
    funext fun y => hds j y
  rwa [h2] at h1

end P0086.Tame
