module

public import Formalized.P0036.RankOne

/-!
# A generic point of a line over the dual numbers

Let `K` be an algebraically closed field of characteristic zero such that the ring `K[ε]` of dual
numbers is a monster model. Consider the lines `Y = A X + B` with `A` and `B` in `K[ε]`, and a point
`(X, Y)` on such a line. We use the residues of `X` and `A`, which are imaginaries. This file
contains the three facts that are needed for the failure of the canonical base property.

* `P0036.exists_equiv_of_independent`: suppose that the residue of `X` has infinitely many
  conjugates over `(A, B)`. Then the type of `(X, Y)` over `(A, B)` is stationary.
* `P0036.fixes_of_stationary`: in this case `(A, B)` is the canonical base.
* `P0036.false_of_almostInternal`: suppose that the residue of `A` has infinitely many conjugates
  over `(X, Y)`. Then the type of `(A, B)` over `(X, Y)` is not almost internal to the family of all
  types of U-rank `1`.

For the first two statements let `k` be a small algebraically closed subfield of `K` that contains
the coordinates of `A` and `B`. A realization of the type of `(X, Y)` over `(A, B)` that is
independent from `k[ε]` has a first coordinate with a residue outside of `k`. All points of the line
with this property are conjugate over `k[ε]`. Such a point lies on no other line with coefficients
in `k[ε]`.

For the last statement let `T` be a small set that is independent from `(A, B)` over `(X, Y)`. Let
`k` be a small algebraically closed subfield such that the automorphisms over `k[ε]` fix `T`. We can
assume that the residue of `A` is not in `k`. So there is a derivation `d` of `K` that vanishes on
`k` and maps this residue to `1`. The automorphisms `x + yε ↦ x + (y + q d(x))ε`, for rational
numbers `q`, fix `T` and all elements with a type over `T` of rank at most `1`, but they map `A` to
`A + qε`. So `A` is not algebraic over `T` and such elements.

The pairs `(X, Y)` and `(A, B)` are given here by arbitrary small sets `E` and `S` of
hyperimaginaries that are interdefinable with them.
-/

@[expose] public section

universe l

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Ring Set TrivSqZeroExt Hyperimaginary

namespace P0036

/-! ### Lines -/

section Lines

variable {K : Type*} [Field K] {σ τ : DualNumber K ≃[Language.ring] DualNumber K}
  {A B X Y : DualNumber K}

/-- Let `(X, Y)` be a point of the line with the coefficients `(A, B)`. If two automorphisms agree
on the coefficients and on `X`, then they agree on `Y`. -/
theorem equiv_line (hY : Y = A * X + B) (hA : σ A = τ A) (hB : σ B = τ B) (hX : σ X = τ X) :
    σ Y = τ Y := by
  rw [hY, equiv_add, equiv_mul, equiv_add, equiv_mul, hA, hB, hX]

/-- Two lines with coefficients in `k[ε]` that have a common point whose first coordinate has a
residue outside of `k` are equal. -/
theorem eq_of_common_point {k : Subfield K} {A' B' : DualNumber K} (hA : A ∈ pts k)
    (hB : B ∈ pts k) (hA' : A' ∈ pts k) (hB' : B' ∈ pts k) (hX : X.fst ∉ k)
    (h : A * X + B = A' * X + B') : A = A' ∧ B = B' := by
  have h₁ : (A.fst - A'.fst) * X.fst = B'.fst - B.fst := by
    have := congrArg fst h
    simp only [fst_add, fst_mul] at this
    linear_combination this
  have h₂ : (A.fst - A'.fst) * X.snd + (A.snd - A'.snd) * X.fst = B'.snd - B.snd := by
    have := congrArg snd h
    simp only [snd_add, DualNumber.snd_mul] at this
    linear_combination this
  -- a product `u * X.fst` with `u ∈ k` belongs to `k` only for `u = 0`
  have key {u v : K} (hu : u ∈ k) (hv : v ∈ k) (huv : u * X.fst = v) : u = 0 := by
    by_contra hu₀
    refine hX ?_
    have : X.fst = u⁻¹ * v := by rw [← huv, inv_mul_cancel_left₀ hu₀]
    exact this ▸ mul_mem (inv_mem hu) hv
  have hu := key (sub_mem hA.1 hA'.1) (sub_mem hB'.1 hB.1) h₁
  rw [hu, zero_mul, eq_comm, sub_eq_zero] at h₁
  rw [hu, zero_mul, zero_add] at h₂
  have hv := key (sub_mem hA.2 hA'.2) (sub_mem hB'.2 hB.2) h₂
  rw [hv, zero_mul, eq_comm, sub_eq_zero] at h₂
  exact ⟨TrivSqZeroExt.ext (sub_eq_zero.1 hu) (sub_eq_zero.1 hv),
    TrivSqZeroExt.ext h₁.symm h₂.symm⟩

end Lines

/-! ### Independence and residues -/

section Independence

variable {K : Type (l + 1)} [Field K]
  {E S C D : Set (Hyperimaginary.{0, 0, l + 1, l} Language.ring (DualNumber K))}
  {A B X Y : DualNumber K}

/-- The set of the conjugates of `e` over `S`. -/
def conjugates (S : Set (Hyperimaginary.{0, 0, l + 1, l} Language.ring (DualNumber K)))
    (e : Hyperimaginary.{0, 0, l + 1, l} Language.ring (DualNumber K)) :
    Set (Hyperimaginary.{0, 0, l + 1, l} Language.ring (DualNumber K)) :=
  {e' | ∃ σ : DualNumber K ≃[Language.ring] DualNumber K, FixesAll σ S ∧ e.map σ = e'}

variable (E A B) in
/-- The set `E` is interdefinable with the pair `(A, B)`: the same automorphisms fix them. -/
def IsPair : Prop :=
  ∀ σ : DualNumber K ≃[Language.ring] DualNumber K, FixesAll σ E ↔ σ A = A ∧ σ B = B

theorem image_map_comp (τ σ : DualNumber K ≃[Language.ring] DualNumber K) :
    Hyperimaginary.map (τ.comp σ) '' E = Hyperimaginary.map τ '' (Hyperimaginary.map σ '' E) := by
  rw [image_image]
  exact image_congr fun e _ => map_comp τ σ e

/-- If two automorphisms agree on the pair `(X, Y)`, then they agree on a set that is interdefinable
with it. -/
theorem IsPair.image_eq (hE : IsPair E X Y) {σ τ : DualNumber K ≃[Language.ring] DualNumber K}
    (hX : σ X = τ X) (hY : σ Y = τ Y) :
    Hyperimaginary.map σ '' E = Hyperimaginary.map τ '' E := by
  refine image_congr fun e he => ?_
  have := (hE (τ.symm.comp σ)).2 ⟨by
    change τ.symm (σ X) = X
    rw [hX, τ.symm_apply_apply], by
    change τ.symm (σ Y) = Y
    rw [hY, τ.symm_apply_apply]⟩ e he
  rwa [map_comp, map_symm_eq_iff] at this

/-- Let `σ` be an automorphism over `S` such that the type of `σ(E)` over `S ∪ D` does not divide
over `S`. Let `z` be an element of `K[ε]` that is fixed by the automorphisms over `E`. If the
residue of `z` has infinitely many conjugates over `S` and the set `D` contains `k[ε]`, then the
residue of `σ(z)` does not belong to `k`. -/
theorem fst_notMem_of_notDivides [BigMonster Language.ring Cardinal.univ.{l, l + 1} (DualNumber K)]
    [Small.{l} S] [Small.{l} D] {σ : DualNumber K ≃[Language.ring] DualNumber K}
    (hσ : FixesAll σ S) (hnd : NotDivides (Hyperimaginary.map σ '' E) S D) {z : DualNumber K}
    (hz : ∀ τ : DualNumber K ≃[Language.ring] DualNumber K, FixesAll τ E → τ z = z)
    (hinf : (conjugates S (res z)).Infinite) {k : Subfield K}
    (hk : ofSet Language.ring (pts k) ⊆ D) : (σ z).fst ∉ k := by
  intro hzk
  have hfin := BigMonster.isMonster.finite_orbit_of_notDivides hnd (isImaginary_res (σ z))
    (fun τ hτ => by
      have : σ.symm (τ (σ z)) = z := hz _ hτ.conj_symm
      rw [map_res]
      conv_rhs => rw [← this, σ.apply_symm_apply])
    fun τ hτ => by
      rw [map_res, res_eq_res]
      have h₁ : τ (inl (σ z).fst) = inl (σ z).fst := fixesAll_ofSet_iff.1
        (hτ.mono (hk.trans subset_union_right)) _ (inl_mem_pts hzk)
      have h₂ := (fst_equiv_eq_iff τ (z := σ z) (z' := inl (σ z).fst)).2 (fst_inl _ _).symm
      rw [h₂, h₁, fst_inl]
  refine hinf (hfin.subset ?_)
  rintro _ ⟨τ, hτ, rfl⟩
  refine ⟨τ.comp σ.symm, hτ.comp hσ.symm, ?_⟩
  rw [map_comp, ← map_res, map_symm_map]

variable [IsAlgClosed K] [CharZero K]
  [BigMonster Language.ring Cardinal.univ.{l, l + 1} (DualNumber K)]

/-! ### The type of the point is stationary -/

/-- **The type of a generic point is stationary.** Let `(X, Y)` be a point of the line with the
coefficients `(A, B)`, and suppose that the residue of `X` has infinitely many conjugates over
`(A, B)`. Let `σ(X, Y)` and `τ(X, Y)` be two realizations of the type of `(X, Y)` over `(A, B)` that
are independent over `(A, B)` from the small set `D`. Then they are conjugate over `(A, B)` and
`D`. -/
theorem exists_equiv_of_independent (hY : Y = A * X + B) (hE : IsPair E X Y) (hS : IsPair S A B)
    [Small.{l} S] (hX : (conjugates S (res X)).Infinite) [Small.{l} D]
    {σ τ : DualNumber K ≃[Language.ring] DualNumber K} (hσ : FixesAll σ S) (hτ : FixesAll τ S)
    (hσD : Independent (Hyperimaginary.map σ '' E) S D)
    (hτD : Independent (Hyperimaginary.map τ '' E) S D) :
    ∃ ρ : DualNumber K ≃[Language.ring] DualNumber K, FixesAll ρ (S ∪ D) ∧
      ρ (σ X) = τ X ∧ ρ (σ Y) = τ Y := by
  obtain ⟨k, _, _, -, hk⟩ := exists_subfield (S ∪ D) ∅
  have := small_pts k
  -- a realization that is independent from `D` has a conjugate over `D` that is generic over `k`
  have key {σ : DualNumber K ≃[Language.ring] DualNumber K} (hσ : FixesAll σ S)
      (h : Independent (Hyperimaginary.map σ '' E) S D) :
      ∃ σ₁ : DualNumber K ≃[Language.ring] DualNumber K, FixesAll σ₁ (S ∪ D) ∧
        (σ₁ (σ X)).fst ∉ k := by
    obtain ⟨σ₁, hσ₁, hdiv⟩ := h (D ∪ ofSet Language.ring (pts k)) inferInstance subset_union_left
    rw [← image_map_comp] at hdiv
    exact ⟨σ₁, hσ₁, fst_notMem_of_notDivides ((hσ₁.mono subset_union_left).comp hσ) hdiv
      (fun τ hτ => ((hE τ).1 hτ).1) hX subset_union_right⟩
  obtain ⟨σ₁, hσ₁, hσk⟩ := key hσ hσD
  obtain ⟨τ₁, hτ₁, hτk⟩ := key hτ hτD
  obtain ⟨ρ, hρ, hρz⟩ := exists_fixes_pts_of_fst_notMem hσk hτk
  have hfix : FixesAll (τ₁.symm.comp (ρ.comp σ₁)) (S ∪ D) := hτ₁.symm.comp ((hk ρ hρ).comp hσ₁)
  have hXX : ((τ₁.symm.comp (ρ.comp σ₁)).comp σ) X = τ X := by
    change τ₁.symm (ρ (σ₁ (σ X))) = _
    rw [hρz, τ₁.symm_apply_apply]
  have h₁ := (hS _).1 ((hfix.mono subset_union_left).comp hσ)
  have h₂ := (hS _).1 hτ
  exact ⟨_, hfix, hXX, equiv_line hY (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm) hXX⟩

/-! ### The line is the canonical base -/

/-- Let `C` be a small set that is fixed by the automorphisms over `(A, B)`, such that the type of
`(X, Y)` over `(A, B)` does not fork over `C`. Let `k` be a small algebraically closed field that
contains the coordinates of `A` and `B`. Then every point of the line whose first coordinate `z` has
a residue outside of `k` realizes the type of `(X, Y)` over `(A, B)` and is independent from `k[ε]`
over `C`. -/
theorem exists_independent_point (hY : Y = A * X + B) (hE : IsPair E X Y) (hS : IsPair S A B)
    [Small.{l} S] (hX : (conjugates S (res X)).Infinite) [Small.{l} C]
    (hC : ∀ σ : DualNumber K ≃[Language.ring] DualNumber K, FixesAll σ S → FixesAll σ C)
    (hind : Independent E C S) {k : Subfield K} [IsAlgClosed k] [Small.{l} k] (hA : A ∈ pts k)
    (hB : B ∈ pts k) {z : DualNumber K} (hz : z.fst ∉ k) :
    ∃ σ : DualNumber K ≃[Language.ring] DualNumber K, FixesAll σ S ∧ σ X = z ∧
      Independent (Hyperimaginary.map σ '' E) C (ofSet Language.ring (pts k)) := by
  have hX' : (conjugates C (res X)).Infinite := hX.mono (by
    rintro _ ⟨σ, hσ, h⟩
    exact ⟨σ, hC σ hσ, h⟩)
  have hfix {ρ : DualNumber K ≃[Language.ring] DualNumber K} (hρ : ρ.Fixes (pts k)) :
      FixesAll ρ S := (hS ρ).2 ⟨hρ A hA, hρ B hB⟩
  -- nonforking extensions over arbitrary small sets are generic
  have key (D : Set (Hyperimaginary.{0, 0, l + 1, l} Language.ring (DualNumber K)))
      (hD : Small.{l} D) (k' : Subfield K) (hk' : Small.{l} k') :
      ∃ σ : DualNumber K ≃[Language.ring] DualNumber K, FixesAll σ S ∧ (σ X).fst ∉ k' ∧
        NotDivides (Hyperimaginary.map σ '' E) C D := by
    have := small_pts k'
    have hD' : Small.{l} ↥(S ∪ D ∪ ofSet.{0, 0, l} Language.ring (pts k')) := inferInstance
    obtain ⟨σ, hσ, hdiv⟩ := hind _ hD' (subset_union_left.trans subset_union_left)
    have : SmallerThan Cardinal.univ.{l, l + 1} C := smallerThan_univ_iff.2 inferInstance
    have : SmallerThan Cardinal.univ.{l, l + 1} D := smallerThan_univ_iff.2 hD
    have := smallerThan_univ_iff.2 hD'
    exact ⟨σ, hσ.mono subset_union_right, fst_notMem_of_notDivides (hσ.mono subset_union_left) hdiv
      (fun τ hτ => ((hE τ).1 hτ).1) hX' subset_union_right,
      hdiv.mono_right (subset_union_right.trans subset_union_left)⟩
  obtain ⟨σ₁, hσ₁, hσ₁k, -⟩ := key ∅ inferInstance k inferInstance
  obtain ⟨ρ, hρ, hρz⟩ := exists_fixes_pts_of_fst_notMem hσ₁k hz
  refine ⟨ρ.comp σ₁, (hfix hρ).comp hσ₁, hρz, fun D hD hkD => ?_⟩
  obtain ⟨σ₂, hσ₂, hσ₂k, hdiv⟩ := key D hD k inferInstance
  obtain ⟨η, hη, hηz⟩ := exists_fixes_pts_of_fst_notMem hz hσ₂k
  refine ⟨η, fixesAll_union.2 ⟨hC η (hfix hη), fixesAll_ofSet_iff.2 hη⟩, ?_⟩
  have h₁ := (hS _).1 ((hfix hη).comp ((hfix hρ).comp hσ₁))
  have h₂ := (hS _).1 hσ₂
  have hXX : (η.comp (ρ.comp σ₁)) X = σ₂ X := by
    change η (ρ (σ₁ X)) = _
    rw [hρz, hηz]
  have hYY := equiv_line hY (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm) hXX
  rwa [← image_map_comp, hE.image_eq hXX hYY]

/-- **The line is the canonical base of the type of the point.** Let `(X, Y)` be a point of the line
with the coefficients `(A, B)`, and suppose that the residue of `X` has infinitely many conjugates
over `(A, B)`. Let `C` be a small set that is fixed by the automorphisms over `(A, B)`. If the type
of `(X, Y)` over `(A, B)` does not fork over `C` and its restriction to `C` is stationary, then the
automorphisms over `C` fix `A` and `B`. That the restriction is stationary is used only for
extensions to small sets `W` of elements of `K[ε]`. -/
theorem fixes_of_stationary (hY : Y = A * X + B) (hE : IsPair E X Y) (hS : IsPair S A B)
    [Small.{l} S] (hX : (conjugates S (res X)).Infinite) [Small.{l} C]
    (hC : ∀ σ : DualNumber K ≃[Language.ring] DualNumber K, FixesAll σ S → FixesAll σ C)
    (hind : Independent E C S)
    (hst : ∀ W : Set (DualNumber K), Small.{l} W →
      ∀ σ τ : DualNumber K ≃[Language.ring] DualNumber K, FixesAll σ C → FixesAll τ C →
        Independent (Hyperimaginary.map σ '' E) C (ofSet Language.ring W) →
          Independent (Hyperimaginary.map τ '' E) C (ofSet Language.ring W) →
            ∃ ρ : DualNumber K ≃[Language.ring] DualNumber K, ρ.Fixes W ∧
              ρ (σ X) = τ X ∧ ρ (σ Y) = τ Y)
    {ρ : DualNumber K ≃[Language.ring] DualNumber K} (hρ : FixesAll ρ C) :
    ρ A = A ∧ ρ B = B := by
  -- a field `k` that contains the coordinates of both lines
  let F : Set K := {A.fst, A.snd, B.fst, B.snd, (ρ A).fst, (ρ A).snd, (ρ B).fst, (ρ B).snd}
  have hF : Small.{l} F := by
    have : Finite F := (toFinite _ : F.Finite).to_subtype
    infer_instance
  obtain ⟨k, _, _, hFk, -⟩ := exists_subfield (∅ : Set (Hyperimaginary.{0, 0, l + 1, l}
    Language.ring (DualNumber K))) F
  have := small_pts k
  have hA : A ∈ pts k := ⟨hFk (by simp [F]), hFk (by simp [F])⟩
  have hB : B ∈ pts k := ⟨hFk (by simp [F]), hFk (by simp [F])⟩
  have hA' : ρ A ∈ pts k := ⟨hFk (by simp [F]), hFk (by simp [F])⟩
  have hB' : ρ B ∈ pts k := ⟨hFk (by simp [F]), hFk (by simp [F])⟩
  -- a point of the line with the coefficients `(A, B)` that is independent from `k[ε]` over `C`
  obtain ⟨z, hz⟩ := exists_notMem k
  obtain ⟨σ₁, hσ₁, hσ₁X, hind₁⟩ :=
    exists_independent_point hY hE hS hX hC hind hA hB (z := inl z) (by rwa [fst_inl])
  -- a point of the line with the coefficients `(ρ(A), ρ(B))` with the same property
  obtain ⟨k', _, _, hFk', hk'⟩ :=
    exists_subfield (Hyperimaginary.map ρ.symm '' ofSet Language.ring (pts k)) F
  have := small_pts k'
  obtain ⟨z', hz'⟩ := exists_notMem k'
  obtain ⟨σ₂, hσ₂, -, hind₂⟩ := exists_independent_point hY hE hS hX hC hind (k := k')
    ⟨hFk' (by simp [F]), hFk' (by simp [F])⟩ ⟨hFk' (by simp [F]), hFk' (by simp [F])⟩
    (z := inl z') (by rwa [fst_inl])
  have : SmallerThan Cardinal.univ.{l, l + 1} C := smallerThan_univ_iff.2 inferInstance
  have : SmallerThan Cardinal.univ.{l, l + 1} ↥(ofSet.{0, 0, l} Language.ring (pts k')) :=
    smallerThan_univ_iff.2 inferInstance
  have hind₃ : Independent (Hyperimaginary.map (ρ.comp σ₂) '' E) C
      (ofSet Language.ring (pts k)) := by
    have h := (hind₂.mono_right (D₂ := Hyperimaginary.map ρ.symm '' ofSet Language.ring (pts k))
      fun σ hσ => hk' σ (fixesAll_ofSet_iff.1 (hσ.mono subset_union_right))).map ρ
    have h₁ : Hyperimaginary.map ρ '' C = C := (image_congr hρ).trans (image_id' C)
    rw [← image_map_comp, h₁, image_image] at h
    simpa only [map_map_symm, image_id'] using h
  -- since the type over `C` is stationary, an automorphism over `k[ε]` maps one point to the other
  obtain ⟨τ, hτk, h₁, h₂⟩ := hst _ inferInstance σ₁ (ρ.comp σ₂) (hC _ hσ₁) (hρ.comp (hC _ hσ₂))
    hind₁ hind₃
  have hσ₁' := (hS _).1 hσ₁
  have hσ₂' := (hS _).1 hσ₂
  have hl₁ : τ (σ₁ Y) = A * τ (σ₁ X) + B := by
    rw [hY, equiv_add, equiv_mul, hσ₁'.1, hσ₁'.2, equiv_add, equiv_mul, hτk A hA, hτk B hB]
  have hl₂ : ρ (σ₂ Y) = ρ A * ρ (σ₂ X) + ρ B := by
    rw [hY, equiv_add, equiv_mul, hσ₂'.1, hσ₂'.2, equiv_add, equiv_mul]
  have hk : (τ (σ₁ X)).fst ∉ k := by
    rwa [fst_mem_iff_of_fixes hτk, hσ₁X, fst_inl]
  have h₁ : τ (σ₁ X) = ρ (σ₂ X) := h₁
  have h₂ : τ (σ₁ Y) = ρ (σ₂ Y) := h₂
  have h := eq_of_common_point hA hB hA' hB' hk (by rw [← hl₁, h₂, hl₂, h₁])
  exact ⟨h.1.symm, h.2.symm⟩

/-! ### The type of the line is not almost internal -/

/-- **The type of the line over the point is not almost internal to the types of rank one.** Suppose
that the residue of `A` has infinitely many conjugates over the small set `E`, which represents the
point `(X, Y)`. Let `T` be a small set whose definable closure contains `E`, such that `(A, B)` and
`T` are independent over `E`. Let `C` be a set of hyperimaginaries such that the conjugates of its
members over `T` are fixed by all automorphisms that are given by derivations over `k`, whenever the
automorphisms over `k[ε]` fix `T`. This holds if all members of `C` have types of U-rank at most `1`
over `T`. Then `A` is not algebraic over `T ∪ C`. -/
theorem false_of_almostInternal (hS : IsPair S A B) [Small.{l} E]
    (hA : (conjugates E (res A)).Infinite)
    {T : Set (Hyperimaginary.{0, 0, l + 1, l} Language.ring (DualNumber K))} [Small.{l} T]
    (hT : ∀ σ : DualNumber K ≃[Language.ring] DualNumber K, FixesAll σ T → FixesAll σ E)
    (hind : Independent S E T)
    (hC : ∀ c ∈ C, ∀ σ : DualNumber K ≃[Language.ring] DualNumber K, FixesAll σ T →
      ∀ k : Subfield K, IsAlgClosed k → Small.{l} k →
        (∀ τ : DualNumber K ≃[Language.ring] DualNumber K, τ.Fixes (pts k) → FixesAll τ T) →
          FixedByShifts k (c.map σ))
    (hfin : {z | ∃ σ : DualNumber K ≃[Language.ring] DualNumber K,
      FixesAll σ (T ∪ C) ∧ σ A = z}.Finite) : False := by
  obtain ⟨k, _, _, -, hk⟩ := exists_subfield T ∅
  have := small_pts k
  -- after a conjugation over `T` the residue of `A` is not in `k`
  obtain ⟨σ, hσ, hdiv⟩ := hind (T ∪ ofSet Language.ring (pts k)) inferInstance subset_union_left
  have hσT : FixesAll σ T := hσ.mono subset_union_right
  have hσA : (σ A).fst ∉ k := fst_notMem_of_notDivides (hT σ hσT) hdiv
    (fun τ hτ => ((hS τ).1 hτ).1) hA subset_union_right
  -- a derivation over `k` that maps this residue to `1`
  obtain ⟨d, hd, hdA⟩ := exists_derivation (v := fun _ : Fin 1 => (σ A).fst)
    (algebraicIndependent_unique_type_iff.2 (transcendental_of_notMem hσA)) fun _ => 1
  have hd' (q : ℚ) : ∀ x ∈ k, ((q : K) • d) x = 0 := fun x hx => by
    rw [smul_apply, hd x hx, smul_zero]
  -- the automorphisms that belong to its multiples fix the images of the members of `C`
  let τ (q : ℚ) := σ.symm.comp ((shift ((q : K) • d)).comp σ)
  have hτ (q : ℚ) : FixesAll (τ q) (T ∪ C) := by
    refine fixesAll_union.2 ⟨hσT.symm.comp ((hk _ (shift_fixes (hd' q))).comp hσT), fun c hc => ?_⟩
    rw [map_comp, map_comp, hC c hc σ hσT k inferInstance inferInstance hk _ (hd' q), map_symm_map]
  -- but they map `A` to infinitely many elements
  have hinj : Function.Injective fun q : ℚ => τ q A := by
    intro q q' h
    have h₁ : shift ((q : K) • d) (σ A) = shift ((q' : K) • d) (σ A) := σ.symm.injective h
    have h₂ := congrArg snd h₁
    have h₃ : d (σ A).fst = 1 := hdA 0
    rw [snd_shift, snd_shift, smul_apply, smul_apply, h₃, add_right_inj, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at h₂
    exact_mod_cast h₂
  refine infinite_range_of_injective hinj (hfin.subset ?_)
  rintro _ ⟨q, rfl⟩
  exact ⟨τ q, hτ q, rfl⟩

end Independence

end P0036
