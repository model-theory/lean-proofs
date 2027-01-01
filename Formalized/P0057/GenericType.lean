module

public import Formalized.P0057.Measure
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# P0057: a type all of whose translates are invariant, and its stabilizer

Let `X` be a definably amenable group that is definable over the small elementary substructure `M`
of the monster model `U` of an NIP theory.

* `P0057.exists_isInvariantType`: there is an ultrafilter `p` on `X` such that for every
  `M`-definable relation `R` and every `g ∈ X` the condition `{x | (b, g x) ∈ R} ∈ p` depends only
  on the type of `b` over `M` (`P0057.IsInvariantType`). So `p` gives a global type all of whose
  left translates are invariant over `M`. The existence of such a type is a theorem of E. Hrushovski
  and A. Pillay (*On NIP and invariant measures*, arXiv:0710.2330, Proposition 5.9). Here it follows
  from the measure of `Formalized.P0057.Measure` by compactness.
* `P0057.stab`: the left stabilizer `N` of this type. `P0057.inv_mul_mem_stab`: if `g` and `h` have
  the same type over `M`, then `g⁻¹ h ∈ N`. `P0057.mem_stab_iff`: the elements of `N` are the
  quotients `a' a⁻¹` of elements `a`, `a'` with the same type over `M`. The proofs are those of
  Claims I and II in the proof of Proposition 5.6 of the same paper.
* `P0057.exists_definable_of_notMem_stab`: for `g ∈ X(M)`, the coset `gN` is an intersection of
  `M`-definable sets.
* `P0057.exists_realization`: every ultrafilter on `X` is realized over small sets of parameters.
-/

@[expose] public section

universe u v w

open Cardinal Filter FirstOrder FirstOrder.Language Set

open scoped symmDiff

namespace P0057

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {n : ℕ} {X : Set (Fin n → U)} [Group X]

/-! ### The invariant type -/

/-- All left translates of the global type that is given by the ultrafilter `p` are **invariant over
`M`**: for every relation `R` that is definable over `M` and every `g ∈ X`, the condition
`{x | (b, g x) ∈ R} ∈ p` depends only on the type of `b` over `M`. -/
def IsInvariantType (M : L.ElementarySubstructure U) (p : Ultrafilter X) : Prop :=
  ∀ (m : ℕ) (R : Set ((Fin m → U) × X)), L.IsDefinableSetOver (M : Set U) R →
    ∀ (g : X) (b b' : Fin m → U), L.SameTypePt (M : Set U) b b' →
      ({x | (b, g * x) ∈ R} ∈ p ↔ {x | (b', g * x) ∈ R} ∈ p)

variable {M : L.ElementarySubstructure U} [hX : Fact (IsDefinableGroup L X (M : Set U))]

/-- The space of the data in the next theorem: `k` elements of `X` and `k` pairs of tuples. -/
abbrev DataSpace (X : Set (Fin n → U)) {k : ℕ} (m : Fin k → ℕ) : Type _ :=
  (Fin k → X) × ((Σ j, Fin (m j)) → U) × ((Σ j, Fin (m j)) → U)

/-- Let finitely many relations `R j`, elements `g j` and tuples `b j`, `b' j` with the same type
over `M` be given. Then there is `x ∈ X` such that for all `j` the conditions `(b j, g j x) ∈ R j`
and `(b' j, g j x) ∈ R j` are equivalent. -/
theorem exists_forall_iff {T : L.Theory} (hT : T.IsNIP) [Nonempty U] [U ⊨ T] {κ : Cardinal.{w}}
    (hU : L.IsMonster κ U) (hκ : ℵ₀ ≤ κ) (hM : #M < κ) {μ₀ : Set X → ℝ}
    (hμ₀ : IsInvariantMeasure M μ₀) {k : ℕ} {m : Fin k → ℕ}
    {R : ∀ j, Set ((Fin (m j) → U) × X)} (hR : ∀ j, L.IsDefinableSetOver (M : Set U) (R j))
    (g : Fin k → X) {b b' : ∀ j, Fin (m j) → U}
    (hb : ∀ j, L.SameTypePt (M : Set U) (b j) (b' j)) :
    ∃ x : X, ∀ j, (b j, g j * x) ∈ R j ↔ (b' j, g j * x) ∈ R j := by
  by_contra! hcov
  have hs : L.SaturatedOver (M : Set U) := ⟨κ, hκ, hM, hU.isSaturated⟩
  have hε : (0 : ℝ) < 1 / (2 * (k + 1)) := by positivity
  obtain ⟨μ, hμ, ι, hι, d, hd⟩ := exists_forall_symmDiff_le hT hU hκ hM hR hε hμ₀
  -- The space of all data, and the set of the data that are a counterexample.
  have hpart (j : Fin k) : L.DefinableOver (M : Set U) fun q : DataSpace X m × X =>
      ((fun i => q.1.2.1 ⟨j, i⟩ : Fin (m j) → U), q.1.1 j * q.2) := by fun_prop
  have hpart' (j : Fin k) : L.DefinableOver (M : Set U) fun q : DataSpace X m × X =>
      ((fun i => q.1.2.2 ⟨j, i⟩ : Fin (m j) → U), q.1.1 j * q.2) := by fun_prop
  let W : Set (DataSpace X m) := {e | ∀ x : X, ∃ j, ¬ (((fun i => e.2.1 ⟨j, i⟩), e.1 j * x) ∈ R j ↔
    ((fun i => e.2.2 ⟨j, i⟩), e.1 j * x) ∈ R j)}
  have hW : L.IsDefinableSetOver (M : Set U) W :=
    .forall_point (.exists_finite fun j =>
      (((hR j).preimage (hpart j)).iff ((hR j).preimage (hpart' j))).not)
  let S (j : Fin k) (θ : Set ((Fin (m j) → U) × (ι → U))) : Set ((ι → U) × DataSpace X m) :=
    {q | ((fun i => q.2.2.1 ⟨j, i⟩), q.1) ∈ θ ↔ ((fun i => q.2.2.2 ⟨j, i⟩), q.1) ∈ θ}
  -- There is a counterexample such that the tuples have the same type over `M` and `d`.
  let 𝓢 : Set (Set ((ι → U) × DataSpace X m)) :=
    {S' | S' = Prod.snd ⁻¹' W ∨ ∃ j θ, L.IsDefinableSetOver (M : Set U) θ ∧ S' = S j θ}
  obtain ⟨e, he⟩ : ∃ e : DataSpace X m, ∀ S' ∈ 𝓢, (d, e) ∈ S' := by
    have hdef : ∀ S' ∈ 𝓢, L.IsDefinableSetOver (M : Set U) S' := by
      rintro _ (rfl | ⟨j, θ, hθ, rfl⟩)
      · exact hW.preimage .snd
      · exact (hθ.preimage (f := fun q : (ι → U) × DataSpace X m =>
          ((fun i => q.2.2.1 ⟨j, i⟩ : Fin (m j) → U), q.1)) (by fun_prop)).iff
          (hθ.preimage (f := fun q : (ι → U) × DataSpace X m =>
            ((fun i => q.2.2.2 ⟨j, i⟩ : Fin (m j) → U), q.1)) (by fun_prop))
    refine hs.exists_forall_mem_of_finset d hdef fun t ht => ?_
    by_contra hno
    have hbad : L.IsDefinableSetOver (M : Set U)
        {z : ι → U | ¬ ∃ e : DataSpace X m, ∀ S' ∈ t, (z, e) ∈ S'} :=
      (DefinableOver.exists_point
        (P := fun (z : ι → U) (e : DataSpace X m) => ∀ S' ∈ t, (z, e) ∈ S')
        (IsDefinableSetOver.biInter t fun S' hS' => hdef S' (ht hS'))).not
    obtain ⟨z, hz, hzM⟩ := exists_isPointOver_mem M hbad ⟨d, hno⟩
    refine hz ⟨(g, (fun p => b p.1 p.2), fun p => b' p.1 p.2), fun S' hS' => ?_⟩
    obtain rfl | ⟨j, θ, hθ, rfl⟩ := ht hS'
    · intro x
      obtain ⟨j, hj⟩ := hcov x
      exact ⟨j, by tauto⟩
    · exact hb j _ (hθ.preimage (f := fun y => (y, z)) (.prodMk .id hzM.const))
  -- The sets that belong to this counterexample have small measure, and they cover `X`.
  have hcov' : ∀ x : X, ∃ j, ¬ (((fun i => e.2.1 ⟨j, i⟩), e.1 j * x) ∈ R j ↔
      ((fun i => e.2.2 ⟨j, i⟩), e.1 j * x) ∈ R j) := he _ (.inl rfl)
  let A (j : Fin k) : Set X := {x | ((fun i => e.2.1 ⟨j, i⟩), x) ∈ R j} ∆
    {x | ((fun i => e.2.2 ⟨j, i⟩), x) ∈ R j}
  have hA (j : Fin k) : IsDefinableSubset L univ (A j) :=
    BooleanSubalgebra.sup_mem (L := definableSubsets L X M)
      (BooleanSubalgebra.sdiff_mem (isDefinableSubset_fiber (hR j) _)
        (isDefinableSubset_fiber (hR j) _))
      (BooleanSubalgebra.sdiff_mem (isDefinableSubset_fiber (hR j) _)
        (isDefinableSubset_fiber (hR j) _))
  have hμA (j : Fin k) : μ ((e.1 j * ·) ⁻¹' A j) ≤ 2 * (1 / (2 * (k + 1))) := by
    rw [hμ.preimage_mul _ _ (hA j)]
    exact hd j _ _ fun θ hθ => he _ (.inr ⟨j, θ, hθ, rfl⟩)
  have hA' (j : Fin k) : (e.1 j * ·) ⁻¹' A j ∈ definableSubsets L X M := by
    obtain ⟨s, c, R', hR', h⟩ := exists_fiber M (hA j)
    rw [← h]
    exact isDefinableSubset_fiber (Y := (Fin s → U) × X) (R := {q | (q.1.1, q.1.2 * q.2) ∈ R'})
      (hR'.preimage (by fun_prop)) (c, e.1 j)
  have huniv : (univ : Set X) = ⋃ j ∈ (Finset.univ : Finset (Fin k)), (e.1 j * ·) ⁻¹' A j := by
    refine (eq_univ_of_forall fun x => ?_).symm
    obtain ⟨j, hj⟩ := hcov' x
    refine mem_iUnion₂.2 ⟨j, Finset.mem_univ j, ?_⟩
    simp only [A, mem_preimage, mem_symmDiff, mem_ofPred_eq]
    tauto
  have h₁ := (hμ.isFinAddProb.biUnion_le Finset.univ fun j _ => hA' j).2
  rw [← huniv, hμ.isFinAddProb.eq_one] at h₁
  have h₂ := h₁.trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => hμA j)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₂
  have h₃ : (k : ℝ) * (2 * (1 / (2 * (k + 1)))) < 1 := by
    have hk : (0 : ℝ) < k + 1 := by positivity
    rw [show (k : ℝ) * (2 * (1 / (2 * (k + 1)))) = k / (k + 1) by field_simp, div_lt_one hk]
    linarith
  linarith

/-- **Existence of a type all of whose translates are invariant over `M`.** -/
theorem exists_isInvariantType {T : L.Theory} (hT : T.IsNIP) [Nonempty U] [U ⊨ T]
    {κ : Cardinal.{w}} (hU : L.IsMonster κ U) (hκ : ℵ₀ ≤ κ) (hM : #M < κ)
    (h : IsDefinablyAmenable L X) : ∃ p : Ultrafilter X, IsInvariantType M p := by
  obtain ⟨μ₀, hμ₀⟩ := h.exists_isInvariantMeasure M
  obtain ⟨p, hp⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty
    {E : Set X | ∃ (m : ℕ) (R : Set ((Fin m → U) × X)) (g : X) (b b' : Fin m → U),
      L.IsDefinableSetOver (M : Set U) R ∧ L.SameTypePt (M : Set U) b b' ∧
        E = {x | (b, g * x) ∈ R ↔ (b', g * x) ∈ R}} fun t ht => by
    choose m R g b b' hR hb hE using fun j : Fin t.card => ht (t.equivFin.symm j).2
    obtain ⟨x, hx⟩ := exists_forall_iff hT hU hκ hM hμ₀ hR g hb
    refine ⟨x, fun E hEt => ?_⟩
    have h₁ := hE (t.equivFin ⟨E, hEt⟩)
    rw [_root_.Equiv.symm_apply_apply] at h₁
    change E = _ at h₁
    rw [h₁]
    exact hx _
  refine ⟨p, fun m R hR g b b' hb => ?_⟩
  have h₁ : {x | (b, g * x) ∈ R ↔ (b', g * x) ∈ R} ∈ p := hp ⟨m, R, g, b, b', hR, hb, rfl⟩
  exact ⟨fun h => mem_of_superset (inter_mem h₁ h) fun x hx => hx.1.1 hx.2,
    fun h => mem_of_superset (inter_mem h₁ h) fun x hx => hx.1.2 hx.2⟩

variable {p : Ultrafilter X} {Y : Type*} [PlotSpace L U Y] [TupleSpace L (M : Set U) Y]

omit hX in
/-- The invariance for parameters in an arbitrary space of tuples. -/
theorem IsInvariantType.mem_iff (hp : IsInvariantType M p) {R : Set (Y × X)}
    (hR : L.IsDefinableSetOver (M : Set U) R) (g : X) {y y' : Y}
    (h : L.SameTypePt (M : Set U) y y') :
    {x | (y, g * x) ∈ R} ∈ p ↔ {x | (y', g * x) ∈ R} ∈ p := by
  obtain ⟨ι, hι, s, π, hs, hπ, hsπ⟩ := TupleSpace.exists_coding (L := L) (A := (M : Set U)) (X := Y)
  let e := Finite.equivFin ι
  have h₁ : L.IsDefinableSetOver (M : Set U)
      {q : (Fin (Nat.card ι) → U) × X | (π fun i => q.1 (e i), q.2) ∈ R} :=
    hR.preimage (by fun_prop)
  have h₂ := hp _ _ h₁ g _ _ (h.map (f := fun y i => s y (e.symm i)) (by fun_prop))
  simpa [hsπ] using h₂

/-! ### Realizations -/

/-- **Realizations of ultrafilters.** Let `U` be saturated over the set `B` of parameters. For every
ultrafilter `q` on `X` and every point `y` there is `a ∈ X` such that a relation `R` that is
definable over `B` holds for `(y, a)` if and only if it holds for `(y, x)` for almost all `x`. -/
theorem exists_realization {B : Set U} (hs : L.SaturatedOver B) {Y Z : Type*} [PlotSpace L U Y]
    [PlotSpace L U Z] [TupleSpace L B Y] [TupleSpace L B Z] (q : Ultrafilter Z) (y : Y) :
    ∃ a : Z, ∀ R : Set (Y × Z), L.IsDefinableSetOver B R → ((y, a) ∈ R ↔ {x | (y, x) ∈ R} ∈ q) := by
  obtain ⟨a, ha⟩ := hs.exists_forall_mem y
    (𝓢 := {R | L.IsDefinableSetOver B R ∧ {x | (y, x) ∈ R} ∈ q}) (fun R hR => hR.1)
    ⟨univ, .univ, univ_mem⟩ (fun R hR R' hR' => ⟨hR.1.inter hR'.1, inter_mem hR.2 hR'.2⟩)
    fun R hR => q.nonempty_of_mem hR.2
  refine ⟨a, fun R hR => ⟨fun h => ?_, fun h => ha R ⟨hR, h⟩⟩⟩
  by_contra hcon
  exact ha Rᶜ ⟨hR.compl, Ultrafilter.compl_mem_iff_notMem.2 hcon⟩ h

/-! ### The stabilizer -/

theorem isDefinableSubset_preimage_mul (M : L.ElementarySubstructure U)
    [Fact (IsDefinableGroup L X (M : Set U))] (g : X) {S : Set X}
    (hS : IsDefinableSubset L univ S) : IsDefinableSubset L univ ((g * ·) ⁻¹' S) := by
  obtain ⟨m, c, R, hR, rfl⟩ := exists_fiber M hS
  exact isDefinableSubset_fiber (Y := (Fin m → U) × X) (R := {q | (q.1.1, q.1.2 * q.2) ∈ R})
    (hR.preimage (by fun_prop)) (c, g)

variable (M p) in
/-- The left stabilizer of the global type that is given by the ultrafilter `p`. -/
def stab : Subgroup X where
  carrier := {g | ∀ S : Set X, IsDefinableSubset L univ S → ((g * ·) ⁻¹' S ∈ p ↔ S ∈ p)}
  mul_mem' {g h} hg hh S hS := by
    rw [← hg S hS, ← hh _ (isDefinableSubset_preimage_mul M g hS)]
    simp only [preimage_preimage, mul_assoc]
  one_mem' S _ := by simp
  inv_mem' {g} hg S hS := by
    rw [← hg _ (isDefinableSubset_preimage_mul M g⁻¹ hS)]
    simp only [preimage_preimage, inv_mul_cancel_left, preimage_id']

theorem mem_stab {g : X} : g ∈ stab M p ↔
    ∀ S : Set X, IsDefinableSubset L univ S → ((g * ·) ⁻¹' S ∈ p ↔ S ∈ p) := Iff.rfl

/-- If `g` and `h` have the same type over `M`, then they belong to the same coset of the
stabilizer. -/
theorem inv_mul_mem_stab (hs : L.SaturatedOver (M : Set U)) (hp : IsInvariantType M p) {g h : X}
    (hgh : L.SameTypePt (M : Set U) g h) : g⁻¹ * h ∈ stab M p := by
  have key (S : Set X) (hS : IsDefinableSubset L univ S) :
      (g * ·) ⁻¹' S ∈ p ↔ (h * ·) ⁻¹' S ∈ p := by
    obtain ⟨m, c, R, hR, rfl⟩ := exists_fiber M hS
    obtain ⟨c', hc'⟩ := hgh.exists_prodMk hs c
    have h₁ := hp.mem_iff (R := {q : (X × (Fin m → U)) × X | (q.1.2, q.1.1 * q.2) ∈ R})
      (hR.preimage (by fun_prop)) 1 hc'
    have h₂ := hp.mem_iff hR h (hc'.map .snd)
    simp only [one_mul, mem_ofPred_eq] at h₁
    exact h₁.trans h₂.symm
  intro S hS
  have h₁ := key _ (isDefinableSubset_preimage_mul M g⁻¹ hS)
  have h₂ : (g * ·) ⁻¹' ((g⁻¹ * ·) ⁻¹' S) = S := by ext x; simp
  have h₃ : (h * ·) ⁻¹' ((g⁻¹ * ·) ⁻¹' S) = (g⁻¹ * h * ·) ⁻¹' S := by ext x; simp [mul_assoc]
  rw [h₂, h₃] at h₁
  exact h₁.symm

/-- The elements of the stabilizer are the quotients of elements with the same type over `M`. -/
theorem mem_stab_iff (hs : L.SaturatedOver (M : Set U)) (hp : IsInvariantType M p) {g : X} :
    g ∈ stab M p ↔ ∃ a : X, L.SameTypePt (M : Set U) a (g * a) := by
  constructor
  · intro hg
    obtain ⟨a, ha⟩ := exists_realization hs p g
    refine ⟨a, fun S hS => ?_⟩
    have h₁ := ha (Prod.snd ⁻¹' S) (hS.preimage .snd)
    have h₂ := ha {q | q.1 * q.2 ∈ S} (hS.preimage (f := fun q : X × X => q.1 * q.2) (by fun_prop))
    have h₃ := hg S ((isDefinableSubset_univ_iff M).2 (hS.mono (subset_univ _)))
    exact h₁.trans (h₃.symm.trans h₂.symm)
  · rintro ⟨a, ha⟩
    have h₁ := inv_mul_mem_stab hs hp (ha.map (f := fun x : X => x⁻¹) (by fun_prop))
    rw [inv_inv, mul_inv_rev, mul_inv_cancel_left] at h₁
    exact inv_mem_iff.1 h₁

/-- For `g ∈ X(M)` the coset `gN` of the stabilizer `N` is the intersection of the `M`-definable
sets that contain it. -/
theorem exists_definable_of_notMem_stab (hs : L.SaturatedOver (M : Set U))
    (hp : IsInvariantType M p) {g x : X} (hg : L.IsPointOver (M : Set U) g)
    (hx : g⁻¹ * x ∉ stab M p) :
    ∃ W : Set X, L.IsDefinableSetOver (M : Set U) W ∧ (∀ h ∈ stab M p, g * h ∈ W) ∧ x ∉ W := by
  rw [mem_stab_iff hs hp] at hx
  let S (V : Set X) : Set (X × X) := {q | q.2 ∈ V ↔ g⁻¹ * q.1 * q.2 ∈ V}
  have hS (V : Set X) (hV : L.IsDefinableSetOver (M : Set U) V) :
      L.IsDefinableSetOver (M : Set U) (S V) := by
    have hg' : L.DefinableOver (M : Set U) fun _ : X × X => g := hg.const
    exact (hV.preimage .snd).iff
      (hV.preimage (f := fun q : X × X => g⁻¹ * q.1 * q.2) (by fun_prop))
  have h₁ : ¬ ∀ t : Finset (Set (X × X)), ↑t ⊆ {S' | ∃ V, L.IsDefinableSetOver (M : Set U) V ∧
      S' = S V} → ∃ a, ∀ S' ∈ t, (x, a) ∈ S' := by
    intro hcon
    obtain ⟨a, ha⟩ := hs.exists_forall_mem_of_finset x
      (by rintro _ ⟨V, hV, rfl⟩; exact hS V hV) hcon
    exact hx ⟨a, fun V hV => ha _ ⟨V, hV, rfl⟩⟩
  push Not at h₁
  obtain ⟨t, ht, hta⟩ := h₁
  have htd (S' : Set (X × X)) (hS' : S' ∈ t) : L.IsDefinableSetOver (M : Set U) S' := by
    obtain ⟨V, hV, rfl⟩ := ht hS'
    exact hS V hV
  refine ⟨{x | ∃ a, ∀ S' ∈ t, (x, a) ∈ S'}, DefinableOver.exists_point
    (P := fun x a => ∀ S' ∈ t, (x, a) ∈ S') (IsDefinableSetOver.biInter t htd), fun h hh => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (mem_stab_iff hs hp).1 hh
    refine ⟨a, fun S' hS' => ?_⟩
    obtain ⟨V, hV, rfl⟩ := ht hS'
    change a ∈ V ↔ g⁻¹ * (g * h) * a ∈ V
    rw [inv_mul_cancel_left]
    exact ha V hV
  · rintro ⟨a, ha⟩
    obtain ⟨S', hS', h⟩ := hta a
    exact h (ha S' hS')

end P0057
