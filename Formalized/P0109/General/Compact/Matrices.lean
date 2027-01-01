module

public import Formalized.P0109.General.Compact.GroupData
import Formalized.Common.RealClosedComplete
import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Tables of compact Lie algebras over real closed fields

Let `K` be an ordered field. A Lie algebra over `K` with a basis `e₁, …, eₙ` is given by the table
of the matrices `c i` of the endomorphisms `ad eᵢ`. We consider the Lie algebras whose Killing form
is negative definite, with a basis that is orthonormal for the negative of the Killing form
(`IsCompactTable`), their automorphisms (`matAut`), and the balls around `1` in the group of all
invertible matrices, for the operator norm (`matBall`).

All these notions are expressed by formulas in the language of rings. So statements about them can
be transferred from `ℝ` to every real closed field:

* `transfer_groupData`: the existence of the local data of `P0109.Twist.GroupData`;
* `transfer_roots`: the existence of roots of the elements near `1`;
* `transfer_ne_one`: the existence of automorphisms different from `1` in every ball.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set
open scoped Matrix

namespace P0109.Twist

section Defs

variable {K : Type*} [Field K] {n : ℕ}

/-- The matrix of the endomorphism `ad v`, for the Lie algebra with the table `c`. -/
def tableAd (c : Fin n → Matrix (Fin n) (Fin n) K) (v : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  ∑ k, v k • c k

/-- The table `c` defines a Lie algebra on `Kⁿ` such that the standard scalar product is the
negative of the Killing form. -/
structure IsCompactTable (c : Fin n → Matrix (Fin n) (Fin n) K) : Prop where
  skew : ∀ x y, tableAd c x *ᵥ y = -(tableAd c y *ᵥ x)
  jacobi : ∀ x y, tableAd c (tableAd c x *ᵥ y) =
    tableAd c x * tableAd c y - tableAd c y * tableAd c x
  trace : ∀ x y, (tableAd c x * tableAd c y).trace = -(x ⬝ᵥ y)

theorem isCompactTable_iff {c : Fin n → Matrix (Fin n) (Fin n) K} : IsCompactTable c ↔
    (∀ x y, tableAd c x *ᵥ y = -(tableAd c y *ᵥ x)) ∧
    (∀ x y, tableAd c (tableAd c x *ᵥ y) = tableAd c x * tableAd c y - tableAd c y * tableAd c x) ∧
      ∀ x y, (tableAd c x * tableAd c y).trace = -(x ⬝ᵥ y) :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The group of the automorphisms of the Lie algebra with the table `c`. -/
def matAut (c : Fin n → Matrix (Fin n) (Fin n) K) : Subgroup (Matrix (Fin n) (Fin n) K)ˣ where
  carrier := {g | ∀ v, tableAd c ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) =
    (g : Matrix (Fin n) (Fin n) K) * tableAd c v * (g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ)}
  one_mem' v := by simp
  mul_mem' {g h} hg hh v := by
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, hg, hh, mul_inv_rev, Units.val_mul]
    simp only [mul_assoc]
  inv_mem' {g} hg v := by
    have h := hg (((g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) *ᵥ v)
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at h
    rw [h, inv_inv]
    simp [← mul_assoc]

theorem mem_matAut {c : Fin n → Matrix (Fin n) (Fin n) K} {g : (Matrix (Fin n) (Fin n) K)ˣ} :
    g ∈ matAut c ↔ ∀ v, tableAd c ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) =
      (g : Matrix (Fin n) (Fin n) K) * tableAd c v * (g⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) := Iff.rfl

/-- The open ball of radius `r` around `1` in the group of all invertible matrices, for the operator
norm that belongs to the standard scalar product. -/
def matBall [LinearOrder K] (r : K) : Set (Matrix (Fin n) (Fin n) K)ˣ :=
  {g | ∃ s, 0 ≤ s ∧ s < r ∧ ∀ v : Fin n → K,
    ((g : Matrix (Fin n) (Fin n) K) *ᵥ v - v) ⬝ᵥ ((g : Matrix (Fin n) (Fin n) K) *ᵥ v - v) ≤
      s ^ 2 * (v ⬝ᵥ v)}

end Defs

/-! ### The same formulas in two real closed fields -/

section Same

universe u₁ u₂

variable {K₁ : Type u₁} {K₂ : Type u₂} [Field K₁] [LinearOrder K₁] [IsStrictOrderedRing K₁]
  [IsRealClosed K₁] [Field K₂] [LinearOrder K₂] [IsStrictOrderedRing K₂] [IsRealClosed K₂]
  [Ring.CompatibleRing K₁] [Ring.CompatibleRing K₂] {n : ℕ}

section Maps

variable {X₁ X₂ : Type*} [PairSort Language.ring K₁ K₂ X₁ X₂]

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [IsRealClosed K₁] [LinearOrder K₂]
  [IsStrictOrderedRing K₂] [IsRealClosed K₂] in
theorem sameMap_tableAd {c₁ : X₁ → Fin n → Matrix (Fin n) (Fin n) K₁}
    {c₂ : X₂ → Fin n → Matrix (Fin n) (Fin n) K₂} {v₁ : X₁ → Fin n → K₁} {v₂ : X₂ → Fin n → K₂}
    (hc : SameMap Language.ring K₁ K₂ c₁ c₂) (hv : SameMap Language.ring K₁ K₂ v₁ v₂) :
    SameMap Language.ring K₁ K₂ (fun x => tableAd (c₁ x) (v₁ x))
      fun x => tableAd (c₂ x) (v₂ x) := by
  refine .matrix fun i j => ?_
  simp only [tableAd, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact .sum fun k => (hv.apply k).mul ((hc.apply k).entry i j)

end Maps

local macro_rules
  | `(tactic| same_formula_step) => `(tactic| apply sameMap_tableAd)

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [IsRealClosed K₁] [LinearOrder K₂]
  [IsStrictOrderedRing K₂] [IsRealClosed K₂] in
theorem sameFormula_isCompactTable : SameFormula Language.ring K₁ K₂
    (fun c : Fin n → Matrix (Fin n) (Fin n) K₁ => IsCompactTable c)
    fun c : Fin n → Matrix (Fin n) (Fin n) K₂ => IsCompactTable c := by
  simp only [isCompactTable_iff]
  same_formula

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [IsRealClosed K₁] [LinearOrder K₂]
  [IsStrictOrderedRing K₂] [IsRealClosed K₂] in
theorem sameFormula_mem_matAut : SameFormula Language.ring K₁ K₂
    (fun p : (Fin n → Matrix (Fin n) (Fin n) K₁) × (Matrix (Fin n) (Fin n) K₁)ˣ => p.2 ∈ matAut p.1)
    fun p : (Fin n → Matrix (Fin n) (Fin n) K₂) × (Matrix (Fin n) (Fin n) K₂)ˣ =>
      p.2 ∈ matAut p.1 := by
  simp only [mem_matAut]
  same_formula

theorem sameFormula_mem_matBall (r : ℚ) : SameFormula Language.ring K₁ K₂
    (fun g : (Matrix (Fin n) (Fin n) K₁)ˣ => g ∈ matBall (r : K₁))
    fun g : (Matrix (Fin n) (Fin n) K₂)ˣ => g ∈ matBall (r : K₂) := by
  simp only [matBall, mem_ofPred_eq]
  same_formula

section Maps

variable {X₁ X₂ : Type*} [PairSort Language.ring K₁ K₂ X₁ X₂]
  {c₁ : X₁ → Fin n → Matrix (Fin n) (Fin n) K₁} {c₂ : X₂ → Fin n → Matrix (Fin n) (Fin n) K₂}
  {g₁ : X₁ → (Matrix (Fin n) (Fin n) K₁)ˣ} {g₂ : X₂ → (Matrix (Fin n) (Fin n) K₂)ˣ}

omit [LinearOrder K₁] [IsStrictOrderedRing K₁] [IsRealClosed K₁] [LinearOrder K₂]
  [IsStrictOrderedRing K₂] [IsRealClosed K₂] in
theorem sameFormula_matAut (hc : SameMap Language.ring K₁ K₂ c₁ c₂)
    (hg : SameMap Language.ring K₁ K₂ g₁ g₂) :
    SameFormula Language.ring K₁ K₂ (fun x => g₁ x ∈ matAut (c₁ x)) fun x => g₂ x ∈ matAut (c₂ x) :=
  sameFormula_mem_matAut.comp (hc.prodMk hg)

theorem sameFormula_matBall (r : ℚ) (hg : SameMap Language.ring K₁ K₂ g₁ g₂) :
    SameFormula Language.ring K₁ K₂ (fun x => g₁ x ∈ matBall (r : K₁))
      fun x => g₂ x ∈ matBall (r : K₂) :=
  (sameFormula_mem_matBall r).comp hg

end Maps

end Same

/-! ### The three statements, and their transfer -/

section Transfer

/-- For every table one of the triples in the finite set `J` gives local data. -/
def HasGroupData (K : Type*) [Field K] [LinearOrder K] (n m : ℕ) (J : Finset (ℕ × ℚ × ℚ)) : Prop :=
  ∀ c : Fin n → Matrix (Fin n) (Fin n) K, IsCompactTable c →
    ∃ j : J, GroupData (matAut c) (matBall (j.1.2.1 : K)) (matBall (j.1.2.2 : K)) m j.1.1

/-- Every automorphism `g` in the ball of radius `r` is the `m`-th power of an automorphism `a` that
commutes with all automorphisms that commute with `g`. -/
def HasRoots (K : Type*) [Field K] [LinearOrder K] (n m : ℕ) (r : ℚ) : Prop :=
  ∀ c : Fin n → Matrix (Fin n) (Fin n) K, IsCompactTable c →
    ∀ g, g ∈ matAut c → g ∈ matBall (r : K) →
      ∃ a, a ∈ matAut c ∧ a ^ m = g ∧ ∀ h, h ∈ matAut c → Commute h g → Commute h a

/-- There are automorphisms different from `1` in the ball of radius `r`. -/
def HasNeOne (K : Type*) [Field K] [LinearOrder K] (n : ℕ) (r : ℚ) : Prop :=
  ∀ c : Fin n → Matrix (Fin n) (Fin n) K, IsCompactTable c →
    ∃ g, g ∈ matAut c ∧ g ∈ matBall (r : K) ∧ ¬ g = 1

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {n : ℕ}

theorem transfer_groupData {m : ℕ} {J : Finset (ℕ × ℚ × ℚ)} (h : HasGroupData ℝ n m J) :
    HasGroupData K n m J := by
  let := Ring.compatibleRingOfRing ℝ
  let := Ring.compatibleRingOfRing K
  refine (SameFormula.iff_of_elementarilyEquivalent (L := Language.ring) (M₁ := K) (M₂ := ℝ)
    (P₁ := fun _ => HasGroupData K n m J) (P₂ := fun _ => HasGroupData ℝ n m J) ?_
    (elementarilyEquivalent_ring_of_isRealClosed K ℝ)).2 h
  refine .forall (.imp (sameFormula_isCompactTable.comp SameMap.id.snd) (.exists_finite fun j =>
    sameFormula_groupData _ _ ?_ (sameFormula_mem_matBall _) (sameFormula_mem_matBall _)))
  exact sameFormula_matAut SameMap.id.fst.snd SameMap.id.snd

theorem transfer_roots {m : ℕ} {r : ℚ} (h : HasRoots ℝ n m r) : HasRoots K n m r := by
  let := Ring.compatibleRingOfRing ℝ
  let := Ring.compatibleRingOfRing K
  refine (SameFormula.iff_of_elementarilyEquivalent (L := Language.ring) (M₁ := K) (M₂ := ℝ)
    (P₁ := fun _ => HasRoots K n m r) (P₂ := fun _ => HasRoots ℝ n m r) ?_
    (elementarilyEquivalent_ring_of_isRealClosed K ℝ)).2 h
  refine .forall (.imp (sameFormula_isCompactTable.comp SameMap.id.snd) (.forall (.imp ?_
    (.imp ?_ (.exists (.and ?_ (.and ?_ (.forall (.imp ?_ (.imp ?_ ?_))))))))))
  · exact sameFormula_matAut SameMap.id.fst.snd SameMap.id.snd
  · exact sameFormula_matBall r SameMap.id.snd
  · exact sameFormula_matAut SameMap.id.fst.fst.snd SameMap.id.snd
  · exact .eq (SameMap.id.snd.group_pow m) SameMap.id.fst.snd
  · exact sameFormula_matAut SameMap.id.fst.fst.fst.snd SameMap.id.snd
  · exact .commute SameMap.id.snd SameMap.id.fst.fst.snd
  · exact .commute SameMap.id.snd SameMap.id.fst.snd

theorem transfer_ne_one {r : ℚ} (h : HasNeOne ℝ n r) : HasNeOne K n r := by
  let := Ring.compatibleRingOfRing ℝ
  let := Ring.compatibleRingOfRing K
  refine (SameFormula.iff_of_elementarilyEquivalent (L := Language.ring) (M₁ := K) (M₂ := ℝ)
    (P₁ := fun _ => HasNeOne K n r) (P₂ := fun _ => HasNeOne ℝ n r) ?_
    (elementarilyEquivalent_ring_of_isRealClosed K ℝ)).2 h
  refine .forall (.imp (sameFormula_isCompactTable.comp SameMap.id.snd) (.exists (.and ?_
    (.and ?_ (.not (.eq SameMap.id.snd .group_one))))))
  · exact sameFormula_matAut SameMap.id.fst.snd SameMap.id.snd
  · exact sameFormula_matBall r SameMap.id.snd

end Transfer

end P0109.Twist
