module

public import Formalized.P0109.General.Linear.AutGroup
public import Formalized.P0109.General.Noncompact.Orbits
import Mathlib.Tactic.Linarith

/-!
# Finitely many orbits

Let `F` be a real closed field that is definable in an o-minimal structure `M`, let `𝔰` be a
semisimple Lie algebra over `F`, and let `φ` be a definable homomorphism from the group `Q` to the
automorphism group of `𝔰` whose image has finite index. We consider the elements of `Q` that fix an
element `h` of `𝔰`, and their orbits on the eigenspace of `ad h` for the eigenvalue `1`. If
`[𝔰⁰, X]` is the whole eigenspace for all elements `X ≠ 0` of the eigenspace, where `𝔰⁰` is the
centralizer of `h`, then all orbits of elements `X ≠ 0` are open. The set of all `X ≠ 0` is a finite
union of convex sets, so there are only finitely many orbits (`exists_finite_orbits`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Module

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [L.IsOrdered]
  [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M] {F : Type w} [Field F] [LinearOrder F]
  [IsStrictOrderedRing F] (C : DefField L M F)

omit [IsStrictOrderedRing F] in
/-- Definable sets of elements of a definable field have least upper bounds. -/
theorem DefField.exists_isLUB {H : Set F}
    (hH : letI := C.plotSpace; L.IsDefinableSetOver (univ : Set M) H) (hne : H.Nonempty)
    (hb : BddAbove H) : ∃ s, IsLUB H s := by
  let := C.plotSpace
  have h₁ : (univ : Set M).Definable₁ L (C.code '' H) :=
    definableOver_iff_definable.1 ((C.isDefinableSetOver_iff.1 hH).comp
      (g := fun x : Fin 1 → M => x 0) (by fun_prop))
  obtain ⟨u, hu⟩ := hb
  obtain ⟨a, ha⟩ := hne
  have hu' : C.code u ∈ upperBounds (C.code '' H) := by
    rintro _ ⟨x, hx, rfl⟩
    exact C.strictMono.monotone (hu hx)
  obtain ⟨c, hc⟩ := exists_isLUB_of_definable₁ h₁ ⟨_, a, ha, rfl⟩ ⟨_, hu'⟩
  obtain ⟨s, rfl⟩ := C.ordConnected.out ⟨a, rfl⟩ ⟨u, rfl⟩ ⟨hc.1 ⟨a, ha, rfl⟩, hc.2 hu'⟩
  refine ⟨s, fun x hx => C.strictMono.le_iff_le.1 (hc.1 ⟨x, hx, rfl⟩), fun v hv => ?_⟩
  refine C.strictMono.le_iff_le.1 (hc.2 ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact C.strictMono.monotone (hv hx)

/-- A definable subset of a definable field that contains `0`, and whose trace on the interval from
`0` to `1` is open and closed, contains `1`. -/
theorem DefField.one_mem {H : Set F}
    (hH : letI := C.plotSpace; L.IsDefinableSetOver (univ : Set M) H) (h0 : 0 ∈ H)
    (hopen : ∀ t, 0 ≤ t → t ≤ 1 → ∃ ε > 0, ∀ s, 0 ≤ s → s ≤ 1 → |s - t| < ε → (s ∈ H ↔ t ∈ H)) :
    1 ∈ H := by
  let := C.plotSpace
  have := C.isFieldSort
  -- The least upper bound of all `t ≤ 1` such that the interval from `0` to `t` lies in `H`.
  let A : Set F := {t | (0 ≤ t ∧ t ≤ 1) ∧ ∀ s, 0 ≤ s → s ≤ t → s ∈ H}
  have hA : L.IsDefinableSetOver (univ : Set M) A := by
    change L.DefinableOver (univ : Set M) fun t : F =>
      (0 ≤ t ∧ t ≤ 1) ∧ ∀ s, 0 ≤ s → s ≤ t → s ∈ H
    have hH' : L.DefinableOver (univ : Set M) fun p : F × F => p.2 ∈ H := hH.comp .snd
    fun_prop
  have h0A : (0 : F) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, fun s hs hs' => le_antisymm hs' hs ▸ h0⟩
  obtain ⟨s, hs⟩ := C.exists_isLUB hA ⟨0, h0A⟩ ⟨1, fun t ht => ht.1.2⟩
  have hs0 : 0 ≤ s := hs.1 h0A
  have hs1 : s ≤ 1 := hs.2 fun t ht => ht.1.2
  obtain ⟨ε, hε, h⟩ := hopen s hs0 hs1
  obtain ⟨a, ha, has⟩ : ∃ a ∈ A, s - ε < a := by
    by_contra hcon
    push Not at hcon
    exact absurd (hs.2 hcon) (by linarith)
  have hsH : s ∈ H := (h a ha.1.1 ha.1.2 (by
    rw [abs_lt]
    constructor <;> linarith [hs.1 ha])).1 (ha.2 a ha.1.1 le_rfl)
  have hmin : min 1 (s + ε / 2) ∈ A := by
    refine ⟨⟨le_min zero_le_one (by linarith), min_le_left _ _⟩, fun u hu hu' => ?_⟩
    rcases le_total u a with h' | h'
    · exact ha.2 u hu h'
    · refine (h u hu (hu'.trans (min_le_left _ _)) ?_).2 hsH
      have h₁ := hu'.trans (min_le_right _ _)
      rw [abs_lt]
      constructor <;> linarith
  have h₂ : s = 1 := by
    rcases min_le_iff.1 (hs.1 hmin) with h' | h'
    · exact le_antisymm hs1 h'
    · linarith
  exact h₂ ▸ hsH

variable {C} {𝔰 : Type w} [LieRing 𝔰] [LieAlgebra F 𝔰] {Q : Type w} [Group Q]
  {D : L.InterpGroup M Q} {φ : Q →* (𝔰 ≃ₗ⁅F⁆ 𝔰)}

/-- **Finitely many orbits.** -/
theorem exists_finite_orbits (hφ : IsSemisimpleQuotient C D φ) {h : 𝔰}
    (hsurj : ∀ X : 𝔰, ⁅h, X⁆ = X → X ≠ 0 → ∀ z, ⁅h, z⁆ = z → ∃ y : 𝔰, ⁅h, y⁆ = 0 ∧ ⁅y, X⁆ = z) :
    ∃ T : Set 𝔰, T.Finite ∧ (∀ X ∈ T, ⁅h, X⁆ = X ∧ X ≠ 0) ∧
      ∀ X : 𝔰, ⁅h, X⁆ = X → X ≠ 0 → ∃ X' ∈ T, ∃ q : Q, φ q h = h ∧ φ q X' = X := by
  have := hφ.isRealClosed
  have := hφ.finite
  have := hφ.finiteIndex
  let b := Module.finBasis F 𝔰
  let W := Noncompact.eig h {(1 : F)}
  have hW : ∀ {x}, x ∈ W ↔ ⁅h, x⁆ = x := fun {x} => by
    rw [Noncompact.mem_eig_singleton, one_smul]
  let w := Module.finBasis F W
  -- Two elements in the same half-space lie in the same orbit.
  have key : ∀ X X' : 𝔰, ⁅h, X⁆ = X → ⁅h, X'⁆ = X' →
      (∀ t : F, 0 ≤ t → t ≤ 1 → X + t • (X' - X) ≠ 0) → ∃ q : Q, φ q h = h ∧ φ q X = X' := by
    intro X X' hX hX' hne
    let := C.plotSpace
    have := C.isFieldSort
    let := vectorPlotSpace L M F 𝔰
    have : IsVectorSort L M F 𝔰 := isVectorSort_vectorPlotSpace
    have := IsVectorSort.isLieSort (L := L) (M := M) F (𝔰 := 𝔰)
    let := plots D
    have := isSort_plots D
    have hφ' := C.isDefinableRep_iff.1 hφ.isDefinableRep
    let Z : F → 𝔰 := fun t => X + t • (X' - X)
    have hZ : ∀ t, ⁅h, Z t⁆ = Z t := fun t => by
      simp only [Z, lie_add, lie_smul, lie_sub, hX, hX']
    have h₁ : (1 : F) ∈ {t : F | ∃ q : Q, φ q h = h ∧ φ q X = Z t} := by
      refine C.one_mem (?_ : L.DefinableOver (univ : Set M) fun t : F =>
        ∃ q : Q, φ q h = h ∧ φ q X = X + t • (X' - X)) ⟨1, by simp, by simp [Z]⟩ fun t ht ht' => ?_
      · fun_prop
      -- The orbit of `Z t` contains a box around `Z t`.
      have hm : 0 < φ.range.index.factorial := Nat.factorial_pos _
      obtain ⟨r, hr, hbox⟩ := Noncompact.exists_box_subset_orbit b hm (hZ t)
        (hsurj (Z t) (hZ t) (hne t ht ht'))
      let K : F := 1 + ∑ i, |b.equivFun (X' - X) i|
      have hK : 0 < K :=
        add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => abs_nonneg _)
      refine ⟨r / K, div_pos hr hK, fun s hs hs' hst => ?_⟩
      have hcoord : ∀ i, |b.equivFun (Z s) i - b.equivFun (Z t) i| < r := fun i => by
        have h₂ : Z s - Z t = (s - t) • (X' - X) := by
          simp only [Z, sub_smul]
          abel
        rw [← Pi.sub_apply, ← map_sub, h₂, map_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
        calc |s - t| * |b.equivFun (X' - X) i| ≤ |s - t| * K := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have h₃ := Finset.single_le_sum (f := fun i => |b.equivFun (X' - X) i|)
                (fun i _ => abs_nonneg _) (Finset.mem_univ i)
              have h₄ : |b.equivFun (X' - X) i| ≤ ∑ i, |b.equivFun (X' - X) i| := h₃
              linarith
          _ < r := (lt_div_iff₀ hK).1 hst
      obtain ⟨g, hgh, hgZ⟩ := hbox (Z s) (hZ s) fun i => by
        have h₃ := abs_lt.1 (hcoord i)
        constructor <;> linarith [h₃.1, h₃.2]
      obtain ⟨q, hq⟩ : g ^ φ.range.index.factorial ∈ φ.range :=
        Subgroup.pow_mem_of_index_ne_zero_of_dvd Subgroup.FiniteIndex.index_ne_zero _
          fun k hk hk' => Nat.dvd_factorial hk hk'
      have hqh : φ q h = h := by
        rw [hq]
        generalize φ.range.index.factorial = k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, mul_apply_eq_comp, hgh, ih]
      have hqZ : φ q (Z t) = Z s := by rw [hq, hgZ]
      constructor
      · rintro ⟨q', h₁, h₂⟩
        refine ⟨q⁻¹ * q', ?_, ?_⟩
        · rw [map_mul, mul_apply_eq_comp, h₁, map_inv, LieEquiv.coe_inv, LieEquiv.symm_apply_eq,
            hqh]
        · rw [map_mul, mul_apply_eq_comp, h₂, map_inv, LieEquiv.coe_inv, LieEquiv.symm_apply_eq,
            hqZ]
      · rintro ⟨q', h₁, h₂⟩
        exact ⟨q * q', by rw [map_mul, mul_apply_eq_comp, h₁, hqh],
          by rw [map_mul, mul_apply_eq_comp, h₂, hqZ]⟩
    obtain ⟨q, hq, hq'⟩ := h₁
    exact ⟨q, hq, by rw [hq']; simp [Z]⟩
  refine ⟨range (fun i => (w i : 𝔰)) ∪ range (fun i => -(w i : 𝔰)),
    (finite_range _).union (finite_range _), ?_, fun X hX hX0 => ?_⟩
  · rintro X (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨hW.1 (w i).2, fun h₀ => w.ne_zero i (Subtype.ext h₀)⟩
    · refine ⟨by rw [lie_neg, hW.1 (w i).2], fun h₀ => w.ne_zero i (Subtype.ext ?_)⟩
      simpa using h₀
  · -- One of the coordinates of `X` is not zero.
    let x : W := ⟨X, hW.2 hX⟩
    obtain ⟨i, hi⟩ : ∃ i, w.repr x i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h₁ : x = 0 := w.ext_elem fun i => by rw [hcon i]; simp
      exact hX0 (congrArg Subtype.val h₁)
    -- The segment between two vectors whose coordinates have the same sign.
    have hseg : ∀ (y : W), 0 < w.repr y i * w.repr x i → ∀ t : F, 0 ≤ t → t ≤ 1 →
        (y : 𝔰) + t • (X - y) ≠ 0 := by
      intro y hy t ht ht' h₀
      have h₁ : y + t • (x - y) = 0 := Subtype.ext h₀
      have h₂ := congrArg (fun z => w.repr z i * w.repr x i) h₁
      simp only [map_add, map_smul, map_sub, add_apply, smul_apply,
        sub_apply, smul_eq_mul, map_zero, zero_apply, zero_mul] at h₂
      have h₃ : (1 - t) * (w.repr y i * w.repr x i) + t * (w.repr x i * w.repr x i) = 0 := by
        linarith
      have h₄ : 0 < w.repr x i * w.repr x i := mul_self_pos.2 hi
      rcases ht'.lt_or_eq with h₅ | h₅
      · have h₆ := mul_pos (sub_pos.2 h₅) hy
        have h₇ := mul_nonneg ht h₄.le
        linarith
      · rw [h₅] at h₃
        linarith
    rcases hi.lt_or_gt with h' | h'
    · refine ⟨-(w i : 𝔰), .inr ⟨i, rfl⟩, key _ _ (by rw [lie_neg, hW.1 (w i).2]) hX ?_⟩
      exact hseg (-w i) (by simpa using h')
    · refine ⟨(w i : 𝔰), .inl ⟨i, rfl⟩, key _ _ (hW.1 (w i).2) hX ?_⟩
      exact hseg (w i) (by simpa using h')

end P0109.General
