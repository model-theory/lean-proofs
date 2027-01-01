module

public import Formalized.Common.Monster.Types
public import Formalized.P0057.Group
import Mathlib.Combinatorics.Pigeonhole

/-!
# P0057: an invariant measure for which few parameters decide almost everything

Let `X` be a definably amenable group that is definable over the small elementary substructure `M`
of the monster model `U` of an NIP theory. Let finitely many `M`-definable relations `R j` between
tuples of elements of `U` and elements of `X` be given, and let `ε > 0`. This file shows that there
are an invariant Keisler measure `μ` and a finite tuple `d` such that

`μ (R j b △ R j b') ≤ 2 ε`, if the tuples `b` and `b'` have the same type over `M` and `d`

(`P0057.exists_forall_symmDiff_le`). Here `R j b` is the set of all `x` with `(b, x) ∈ R j`.

Consider the finite families of sets `R j b` whose members have pairwise distance greater than `ε`
for *some* invariant measure. By NIP the size of these families is bounded. Take a family of the
greatest possible size, let `μ` be its measure and let `d` consist of its parameters. An
automorphism `σ` that fixes `M` and `d` maps every member of the family to itself. So the family is
also separated for the average of `μ` and its image under `σ`. As it cannot be made larger, each set
`R j b'` has distance at most `ε` from one of its members for the average, and this gives the claim
if `σ` maps `b` to `b'`. Averages of two measures are used in a similar way in the proof of
Lemma 5.8 of E. Hrushovski and A. Pillay, *On NIP and invariant measures*, arXiv:0710.2330.
-/

@[expose] public section

universe u v w

open Cardinal FirstOrder FirstOrder.Language Set

open scoped symmDiff

namespace P0057

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {n : ℕ} {X : Set (Fin n → U)} [Group X]
  {M : L.ElementarySubstructure U} [hX : Fact (IsDefinableGroup L X (M : Set U))]

/-! ### Automorphisms -/

/-- An automorphism of `U` that fixes the elements of `M` acts on `X`. -/
def autMap (σ : U ≃[L] U) (hσ : ∀ c ∈ (M : Set U), σ c = c) (x : X) : X :=
  ⟨σ ∘ x, (Definable.equiv_comp_mem_iff (show (M : Set U).Definable L X from hX.out.1) σ hσ _).2
    x.2⟩

section AutMap

variable {σ : U ≃[L] U} {hσ : ∀ c ∈ (M : Set U), σ c = c}

/-- An automorphism that fixes `M` respects the `M`-definable relations. -/
theorem autMap_mem_iff {ι : Type} [Finite ι] {R : Set ((ι → U) × X)}
    (hR : L.IsDefinableSetOver (M : Set U) R) {c : ι → U} {x : X} :
    (σ ∘ c, autMap σ hσ x) ∈ R ↔ (c, x) ∈ R := by
  obtain ⟨r, hr, hr'⟩ := exists_retraction M (isDefinableSetOver_group (X := X) M) ⟨_, (1 : X).2⟩
  have h₁ : L.IsDefinableSetOver (M : Set U)
      {w : ι ⊕ Fin n → U | ((fun i => w (.inl i)), r fun i => w (.inr i)) ∈ R} :=
    hR.preimage (by fun_prop)
  have h₂ := (isDefinableSetOver_iff_definable.1 h₁).equiv_comp_mem_iff σ hσ
    (Sum.elim c (x : Fin n → U))
  have h₃ : r (fun i => σ ((x : Fin n → U) i)) = autMap σ hσ x := hr' (autMap σ hσ x)
  have h₄ : r (fun i => (x : Fin n → U) i) = x := hr' x
  simp only [mem_ofPred_eq, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, h₃, h₄] at h₂
  exact h₂

theorem autMap_mul (x y : X) : autMap σ hσ (x * y) = autMap σ hσ x * autMap σ hσ y := by
  obtain ⟨a, b, ha, hb, hab⟩ := (Definable.equiv_comp_mem_iff
    (show (M : Set U).Definable L _ from hX.out.2) σ hσ (Sum.elim (Sum.elim x y) (x * y : X))).2
      ⟨x, y, rfl, rfl, rfl⟩
  have ha' : autMap σ hσ x = a := Subtype.ext ha
  have hb' : autMap σ hσ y = b := Subtype.ext hb
  rw [ha', hb']
  exact Subtype.ext hab

theorem autMap_surjective : Function.Surjective (autMap σ hσ : X → X) := fun x =>
  ⟨autMap σ.symm (σ.symm_apply_eq_self hσ) x, Subtype.ext <| funext fun _ => σ.apply_symm_apply _⟩

theorem preimage_autMap {ι : Type} [Finite ι] {R : Set ((ι → U) × X)}
    (hR : L.IsDefinableSetOver (M : Set U) R) {c c' : ι → U} (hc : σ ∘ c = c') :
    autMap σ hσ ⁻¹' {x | (c', x) ∈ R} = {x | (c, x) ∈ R} := by
  ext x
  change (c', autMap σ hσ x) ∈ R ↔ (c, x) ∈ R
  rw [← hc]
  exact autMap_mem_iff hR

theorem isDefinableSubset_preimage_autMap {S : Set X} (hS : IsDefinableSubset L univ S) :
    IsDefinableSubset L univ (autMap σ hσ ⁻¹' S) := by
  obtain ⟨m, c, R, hR, rfl⟩ := exists_fiber M hS
  rw [preimage_autMap hR (c := σ.symm ∘ c) (funext fun i => σ.apply_symm_apply _)]
  exact isDefinableSubset_fiber hR _

end AutMap

namespace IsInvariantMeasure

variable {μ μ' : Set X → ℝ}

/-- The image of an invariant measure under an automorphism that fixes `M`. -/
theorem autMap (hμ : IsInvariantMeasure M μ) (σ : U ≃[L] U) (hσ : ∀ c ∈ (M : Set U), σ c = c) :
    IsInvariantMeasure M fun S => μ (P0057.autMap σ hσ ⁻¹' S) where
  isFinAddProb :=
    { eq_one := hμ.isFinAddProb.eq_one
      nonneg := fun S hS => hμ.isFinAddProb.nonneg _ (isDefinableSubset_preimage_autMap hS)
      union := fun S hS S' hS' hd =>
        hμ.isFinAddProb.union _ (isDefinableSubset_preimage_autMap hS) _
          (isDefinableSubset_preimage_autMap hS') (hd.preimage _) }
  preimage_mul g S hS := by
    obtain ⟨g, rfl⟩ := autMap_surjective (σ := σ) (hσ := hσ) g
    rw [← hμ.preimage_mul g _ (isDefinableSubset_preimage_autMap hS)]
    congr 1
    ext x
    simp [autMap_mul]

/-- The average of two invariant measures. -/
theorem average (hμ : IsInvariantMeasure M μ) (hμ' : IsInvariantMeasure M μ') :
    IsInvariantMeasure M fun S => (μ S + μ' S) / 2 where
  isFinAddProb :=
    { eq_one := by rw [hμ.isFinAddProb.eq_one, hμ'.isFinAddProb.eq_one]; norm_num
      nonneg := fun S hS => by
        linarith [hμ.isFinAddProb.nonneg S hS, hμ'.isFinAddProb.nonneg S hS]
      union := fun S hS S' hS' hd => by
        rw [hμ.isFinAddProb.union S hS S' hS' hd, hμ'.isFinAddProb.union S hS S' hS' hd]
        ring }
  preimage_mul g S hS := by rw [hμ.preimage_mul g S hS, hμ'.preimage_mul g S hS]

end IsInvariantMeasure

/-- If the tuples `(b, d)` and `(b', d)` have the same type over `M`, then an automorphism that
fixes `M` and `d` maps `b` to `b'`. -/
theorem exists_aut {κ : Cardinal.{w}} (hU : L.IsMonster κ U) (hκ : ℵ₀ ≤ κ) (hM : #M < κ)
    {ι ι' : Type} [Finite ι] [Finite ι'] {b b' : ι → U} {d : ι' → U}
    (h : L.SameTypePt (M : Set U) (b, d) (b', d)) :
    ∃ σ : U ≃[L] U, (∀ c ∈ (M : Set U), σ c = c) ∧ σ ∘ b = b' ∧ σ ∘ d = d := by
  have h₁ : L.SameTypeOver (M : Set U) (Sum.elim b d) (Sum.elim b' d) := by
    rw [sameTypeOver_iff_forall_definable]
    intro S hS
    exact h {p | Sum.elim p.1 p.2 ∈ S}
      ((isDefinableSetOver_iff_definable.2 hS).preimage (by fun_prop))
  obtain ⟨σ, hσ, hσ'⟩ := (hU.sameTypeOver_iff_of_finite hκ hM).1 h₁
  exact ⟨σ, hσ, funext fun i => hσ' (.inl i), funext fun i => hσ' (.inr i)⟩

/-! ### Separated families -/

section Separated

variable {J : Type} {m : J → ℕ} (R : ∀ j, Set ((Fin (m j) → U) × X))

/-- The member of the family `R` of relations that belongs to the index `p.1` and the parameter
`p.2`. -/
def familySet (p : Σ j, (Fin (m j) → U)) : Set X := {x | (p.2, x) ∈ R p.1}

/-- The sets with the parameters `c i` have pairwise distance greater than `ε` for some invariant
measure. -/
def IsSeparated (M : L.ElementarySubstructure U) [Fact (IsDefinableGroup L X (M : Set U))] (ε : ℝ)
    {N : ℕ} (c : Fin N → Σ j, (Fin (m j) → U)) (μ : Set X → ℝ) : Prop :=
  IsInvariantMeasure M μ ∧
    ∀ i k, i ≠ k → ε < μ (familySet R (c i) ∆ familySet R (c k))

variable {R}

theorem isDefinableSubset_familySet (hR : ∀ j, L.IsDefinableSetOver (M : Set U) (R j))
    (p : Σ j, (Fin (m j) → U)) : IsDefinableSubset L univ (familySet R p) :=
  isDefinableSubset_fiber (hR p.1) p.2

/-- There is a separated family of the greatest possible size. -/
theorem exists_isSeparated_max {T : L.Theory} (hT : T.IsNIP) [Nonempty U] [U ⊨ T] [Finite J]
    (hR : ∀ j, L.IsDefinableSetOver (M : Set U) (R j)) {ε : ℝ} (hε : 0 < ε) {μ₀ : Set X → ℝ}
    (hμ₀ : IsInvariantMeasure M μ₀) :
    ∃ (N : ℕ) (c : Fin N → Σ j, (Fin (m j) → U)) (μ : Set X → ℝ), IsSeparated R M ε c μ ∧
      ∀ (c : Fin (N + 1) → Σ j, (Fin (m j) → U)) (μ : Set X → ℝ), ¬ IsSeparated R M ε c μ := by
  classical
  have := Fintype.ofFinite J
  by_contra! hcon
  have hall (N : ℕ) : ∃ (c : Fin N → Σ j, (Fin (m j) → U)) (μ : Set X → ℝ),
      IsSeparated R M ε c μ := by
    induction N with
    | zero => exact ⟨finZeroElim, μ₀, hμ₀, fun i => i.elim0⟩
    | succ N ih =>
      obtain ⟨c, μ, h⟩ := ih
      exact hcon N c μ h
  choose d hd using fun j => hT.exists_not_shattered (U := U) (hR j)
  choose N hN using fun j => IsFinAddProb.exists_forall_exists_shattered.{w} (d j) hε
  obtain ⟨K, hK⟩ := (Set.finite_range N).bddAbove
  obtain ⟨c, μ, hμ, hc⟩ := hall (Fintype.card J * K + 1)
  obtain ⟨j, hj⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun i => (c i).1) (n := K)
    (by simp)
  obtain ⟨e⟩ : Nonempty (Fin (N j) ↪ {i // (c i).1 = j}) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, Fintype.card_subtype]
    exact (hK ⟨j, rfl⟩).trans hj.le
  obtain ⟨x, hx⟩ := hN j X (definableSubsets L X M) μ hμ.isFinAddProb
    (fun t => familySet R (c (e t))) (fun t => isDefinableSubset_familySet hR _)
    fun s t hst => hc _ _ fun h => hst (e.injective (Subtype.ext h))
  refine hd j ⟨x, fun I => ?_⟩
  obtain ⟨t, ht⟩ := hx I
  obtain ⟨y, hy⟩ : ∃ y : Fin (m j) → U, familySet R (c (e t)) = {x | (y, x) ∈ R j} := by
    have h₁ := (e t).2
    revert h₁
    generalize c (e t) = p
    rintro rfl
    exact ⟨p.2, rfl⟩
  exact ⟨y, fun s => by rw [← ht s, hy]; rfl⟩

/-- **An invariant measure for which few parameters decide almost everything.** -/
theorem exists_forall_symmDiff_le {T : L.Theory} (hT : T.IsNIP) [Nonempty U] [U ⊨ T] [Finite J]
    {κ : Cardinal.{w}} (hU : L.IsMonster κ U) (hκ : ℵ₀ ≤ κ) (hM : #M < κ)
    (hR : ∀ j, L.IsDefinableSetOver (M : Set U) (R j)) {ε : ℝ} (hε : 0 < ε) {μ₀ : Set X → ℝ}
    (hμ₀ : IsInvariantMeasure M μ₀) :
    ∃ μ : Set X → ℝ, IsInvariantMeasure M μ ∧ ∃ (ι : Type) (_ : Finite ι) (d : ι → U),
      ∀ (j : J) (b b' : Fin (m j) → U), L.SameTypePt (M : Set U) (b, d) (b', d) →
        μ ({x | (b, x) ∈ R j} ∆ {x | (b', x) ∈ R j}) ≤ 2 * ε := by
  obtain ⟨N, c, μ, ⟨hμ, hc⟩, hmax⟩ := exists_isSeparated_max hT hR hε hμ₀
  refine ⟨μ, hμ, Σ i : Fin N, Fin (m (c i).1), inferInstance, fun p => (c p.1).2 p.2,
    fun j b b' hbb' => ?_⟩
  obtain ⟨σ, hσ, hb, hd⟩ := exists_aut hU hκ hM hbb'
  have hfix (i : Fin N) : autMap σ hσ ⁻¹' familySet R (c i) = familySet R (c i) :=
    preimage_autMap (hR _) (funext fun k => congrFun hd ⟨i, k⟩)
  have hb' : autMap σ hσ ⁻¹' {x | (b', x) ∈ R j} = {x | (b, x) ∈ R j} := preimage_autMap (hR j) hb
  -- the average, for which the family is still separated
  let μ' : Set X → ℝ := fun S => (μ S + μ (autMap σ hσ ⁻¹' S)) / 2
  have hμ' : IsInvariantMeasure M μ' := hμ.average (hμ.autMap σ hσ)
  obtain ⟨i, hi⟩ : ∃ i, μ' ({x | (b', x) ∈ R j} ∆ familySet R (c i)) ≤ ε := by
    by_contra! hcon
    refine hmax (Fin.cons ⟨j, b'⟩ c) μ' ⟨hμ', fun i k hik => ?_⟩
    induction i using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => exact absurd rfl hik
      | succ k => exact hcon k
    | succ i =>
      induction k using Fin.cases with
      | zero =>
        rw [symmDiff_comm]
        exact hcon i
      | succ k =>
        simp only [Fin.cons_succ, μ', preimage_symmDiff, hfix]
        linarith [hc i k fun h => hik (h ▸ rfl)]
  simp only [μ', preimage_symmDiff, hfix, hb'] at hi
  -- the triangle inequality
  have hd₀ := isDefinableSubset_fiber (hR j) b
  have hd₁ := isDefinableSubset_fiber (hR j) b'
  have hd₂ := isDefinableSubset_familySet hR (c i)
  have hsymm {S S' : Set X} (hS : IsDefinableSubset L univ S) (hS' : IsDefinableSubset L univ S') :
      S ∆ S' ∈ definableSubsets L X M :=
    BooleanSubalgebra.sup_mem (BooleanSubalgebra.sdiff_mem hS hS')
      (BooleanSubalgebra.sdiff_mem hS' hS)
  have h₁ := hμ.isFinAddProb.mono (hsymm hd₀ hd₁)
    (BooleanSubalgebra.sup_mem (hsymm hd₀ hd₂) (hsymm hd₂ hd₁)) (symmDiff_triangle _ _ _)
  have h₂ := hμ.isFinAddProb.union_le (hsymm hd₀ hd₂) (hsymm hd₂ hd₁)
  rw [symmDiff_comm (familySet R (c i))] at h₁ h₂
  exact (h₁.trans h₂).trans (by linarith)

end Separated

end P0057
