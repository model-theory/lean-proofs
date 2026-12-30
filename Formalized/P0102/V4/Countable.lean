module

public import Formalized.P0102.V4.Easy
public import Mathlib.Tactic.DeriveCountable
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Countable subfields with the same bounds for the defects

Let `K` be an algebraically closed globally valued field and `A` a countable subset of `K`. Then
there is a countable algebraically closed subfield of `K` that contains `A` and satisfies every
bound for a defect that `K` satisfies. This is Lemma 6.1 of the paper on P0102.

The subfield is the smallest subset of `K` that contains `A` and is closed under countably many
operations with finitely many arguments: the operations of a field, the operations that map the
coefficients of a polynomial to its roots, and the operations that map a matrix `Y` to the
entries of an invertible matrix `C` over `K` such that the sum of the heights of the columns of
`Y C` is at most the infimum of these sums over all invertible `C` plus `1 / (j + 1)`, for every
`j`. The paper builds the same field as the union of a chain of subfields.

* `P0102.exists_countable_closed`: a countable set is contained in a countable set that is closed
  under a countable family of operations with finitely many arguments.
* `P0102.GVFHeight.exists_countable_isAlgClosed`: the lemma.
-/

@[expose] public section

open FirstOrder GaugedLogic

universe w

namespace P0102

/-- A countable subset of a type is contained in a countable subset that is closed under a given
countable family of operations, each with finitely many arguments. -/
theorem exists_countable_closed {K : Type*} {Op : Type*} [Countable Op] (ι : Op → Type*)
    [∀ o, Finite (ι o)] (f : ∀ o, (ι o → K) → K) {A : Set K} (hA : A.Countable) :
    ∃ T : Set K, A ⊆ T ∧ T.Countable ∧ ∀ (o : Op) (x : ι o → K), (∀ i, x i ∈ T) → f o x ∈ T := by
  let step : Set K → Set K := fun S => S ∪ ⋃ o, f o '' {x | ∀ i, x i ∈ S}
  let S : ℕ → Set K := fun n => step^[n] A
  have hS (n : ℕ) : S (n + 1) = step (S n) := Function.iterate_succ_apply' step n A
  have hmono : Monotone S := monotone_nat_of_le_succ fun n => by
    rw [hS]
    exact Set.subset_union_left
  have hcount (n : ℕ) : (S n).Countable := by
    induction n with
    | zero => exact hA
    | succ n ih =>
      rw [hS]
      exact ih.union (Set.countable_iUnion fun o => (Set.countable_pi fun _ => ih).image _)
  refine ⟨⋃ n, S n, Set.subset_iUnion S 0, Set.countable_iUnion hcount, fun o x hx => ?_⟩
  choose n hn using fun i => Set.mem_iUnion.1 (hx i)
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine Set.mem_iUnion.2 ⟨N + 1, ?_⟩
  rw [hS]
  exact Or.inr (Set.mem_iUnion.2 ⟨o, x, fun i => hmono (hN ⟨i, rfl⟩) (hn i), rfl⟩)

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K]

/-- For every matrix `Y` and every `j` there is an invertible matrix `C` such that the sum of the
heights of the columns of `Y C` is at most the same sum for every other invertible matrix plus
`1 / (j + 1)`. -/
theorem exists_colSum_le_add (H : GVFHeight e K) {m r : ℕ} (Y : Matrix (Fin m) (Fin r) K)
    (j : ℕ) : ∃ C : Matrix (Fin r) (Fin r) K, C.det ≠ 0 ∧
      ∀ C' : Matrix (Fin r) (Fin r) K, C'.det ≠ 0 →
        H.colSum (Y * C) ≤ H.colSum (Y * C') + 1 / (j + 1) := by
  let s : Set ℝ := {a | ∃ C : Matrix (Fin r) (Fin r) K, C.det ≠ 0 ∧ H.colSum (Y * C) = a}
  have hne : s.Nonempty := ⟨_, 1, by simp, rfl⟩
  have hbdd : BddBelow s := by
    refine ⟨∑ _ : Fin r, (-1 : ℝ), ?_⟩
    rintro a ⟨C, -, rfl⟩
    exact Finset.sum_le_sum fun i _ => H.neg_one_le_height _
  have hpos : (0 : ℝ) < 1 / (j + 1) := by positivity
  obtain ⟨a, ⟨C, hC, rfl⟩, ha⟩ := Real.lt_sInf_add_pos hne hpos
  refine ⟨C, hC, fun C' hC' => ?_⟩
  have h1 : sInf s ≤ H.colSum (Y * C') := csInf_le hbdd ⟨C', hC', rfl⟩
  linarith

/-- The operations under which the subfield is closed: the operations of a field, the roots of
the polynomials with `n + 1` coefficients, and the entries of the matrices that are chosen for
the matrices with `m` rows and `r` columns. -/
inductive ClosureOp : Type
  | zero
  | one
  | add
  | mul
  | neg
  | inv
  | root (n k : ℕ)
  | entry (m r j : ℕ) (a b : Fin r)
  deriving Countable

/-- The type of the arguments of an operation. -/
def ClosureOp.Arg : ClosureOp → Type
  | .zero => Empty
  | .one => Empty
  | .add => Bool
  | .mul => Bool
  | .neg => Unit
  | .inv => Unit
  | .root n _ => Fin (n + 1)
  | .entry m r _ _ _ => Fin m × Fin r

instance (o : ClosureOp) : Finite o.Arg := by
  cases o <;> unfold ClosureOp.Arg <;> infer_instance

/-- The polynomial with given coefficients. -/
noncomputable def polyOfCoeffs {n : ℕ} (c : Fin n → K) : Polynomial K :=
  ∑ i : Fin n, Polynomial.monomial (i : ℕ) (c i)

/-- A polynomial is the polynomial of its coefficients. -/
theorem polyOfCoeffs_coeff (p : Polynomial K) :
    polyOfCoeffs (fun i : Fin (p.natDegree + 1) => p.coeff i) = p := by
  rw [polyOfCoeffs, Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial i (p.coeff i)),
    ← p.as_sum_range]

/-- The operations under which the subfield is closed. For a matrix `Y` and `j`, the operations
`entry` give the entries of one invertible matrix `C` as in `exists_colSum_le_add`. -/
noncomputable def closureOp (H : GVFHeight e K) : ∀ o : ClosureOp, (o.Arg → K) → K
  | .zero, _ => 0
  | .one, _ => 1
  | .add, x => x true + x false
  | .mul, x => x true * x false
  | .neg, x => -x ()
  | .inv, x => (x ())⁻¹
  | .root _ k, x => (polyOfCoeffs x).roots.toList.getD k 0
  | .entry _ _ j a b, x =>
    (H.exists_colSum_le_add (Matrix.of fun i l => x (i, l)) j).choose a b

variable [IsAlgClosed K]

/-- A countable subset of an algebraically closed globally valued field is contained in a
countable algebraically closed subfield that satisfies every bound for a defect that the field
satisfies. -/
theorem exists_countable_isAlgClosed (H : GVFHeight e K) {A : Set K} (hA : A.Countable) :
    ∃ (K₀ : Type w) (_ : Field K₀) (_ : Countable K₀) (_ : IsAlgClosed K₀) (i : K₀ →+* K),
      A ⊆ Set.range i ∧ ∀ (r : ℕ) (c : ℝ), H.DefectLE r c → (H.comap i).DefectLE r c := by
  obtain ⟨T, hAT, hT, hcl⟩ := exists_countable_closed ClosureOp.Arg H.closureOp hA
  -- the set `T` is a subfield
  let F : Subfield K :=
    { carrier := T
      zero_mem' := hcl .zero (fun _ => 0) fun i => i.elim
      one_mem' := hcl .one (fun _ => 0) fun i => i.elim
      add_mem' := fun {a b} ha hb => by
        have := hcl .add (fun i => bif i then a else b) fun i => by cases i <;> assumption
        exact this
      mul_mem' := fun {a b} ha hb => by
        have := hcl .mul (fun i => bif i then a else b) fun i => by cases i <;> assumption
        exact this
      neg_mem' := fun {a} ha => hcl .neg (fun _ => a) fun _ => ha
      inv_mem' := fun a ha => hcl .inv (fun _ => a) fun _ => ha }
  have hF (a : K) : a ∈ F ↔ a ∈ T := Iff.rfl
  have : Countable F := hT.to_subtype
  -- it is algebraically closed
  have hac : IsAlgClosed F := by
    refine IsAlgClosed.of_exists_root F fun p hp hirr => ?_
    let q : Polynomial K := p.map F.subtype
    have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff F.subtype.injective).2 hp.ne_zero
    have hdeg : q.degree ≠ 0 := by
      rw [Polynomial.degree_map]
      exact Polynomial.degree_ne_of_natDegree_ne hirr.natDegree_pos.ne'
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q hdeg
    have hx' : x ∈ q.roots.toList :=
      Multiset.mem_toList.2 ((Polynomial.mem_roots hq).2 hx)
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.1 hx'
    have h1 := hcl (.root q.natDegree k) (fun i : Fin (q.natDegree + 1) => q.coeff i)
      fun i : Fin (q.natDegree + 1) => by
        rw [Polynomial.coeff_map]
        exact (p.coeff i).2
    have h2 : H.closureOp (.root q.natDegree k)
        (fun i : Fin (q.natDegree + 1) => q.coeff i) = x := by
      change (polyOfCoeffs fun i : Fin (q.natDegree + 1) => q.coeff i).roots.toList.getD k 0 = x
      rw [polyOfCoeffs_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hkx]
      rfl
    rw [h2] at h1
    refine ⟨⟨x, h1⟩, F.subtype.injective ?_⟩
    rw [map_zero, ← Polynomial.eval_map_apply]
    exact hx
  refine ⟨F, inferInstance, this, hac, F.subtype, fun a ha => ⟨⟨a, hAT ha⟩, rfl⟩, ?_⟩
  -- the bounds for the defects
  intro r c hK m Y hY ε hε
  let i : F →+* K := F.subtype
  have hf : ∀ {n : ℕ} (x : Fin n → F), H.toFun (i ∘ x) = (H.comap i).toFun x := fun _ => rfl
  obtain ⟨Q, hQ⟩ := exists_mul_eq_one hY
  have hQ' : Q.map i * Y.map i = 1 := by
    rw [← Matrix.map_mul, hQ, Matrix.map_one i i.map_zero i.map_one]
  have hY' : LinearIndependent K (Y.map i).col := by
    refine Matrix.mulVec_injective_iff.1 (Function.LeftInverse.injective
      (g := (Q.map i).mulVec) fun x => ?_)
    rw [Matrix.mulVec_mulVec, hQ', Matrix.one_mulVec]
  obtain ⟨C', hC', h1⟩ := hK m (Y.map i) hY' (ε / 2) (half_pos hε)
  rw [plucker_map hf] at h1
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
  -- the matrix that was chosen for `Y` and `j` has its entries in the subfield
  have hch := H.exists_colSum_le_add (Y.map i) j
  have hmem (a b : Fin r) : hch.choose a b ∈ F :=
    hcl (.entry m r j a b) (fun p => i (Y p.1 p.2)) fun p => (Y p.1 p.2).2
  let C : Matrix (Fin r) (Fin r) F := Matrix.of fun a b => ⟨hch.choose a b, hmem a b⟩
  have hC : C.map i = hch.choose := rfl
  refine ⟨C, fun h0 => hch.choose_spec.1 ?_, ?_⟩
  · rw [← hC, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  · have h2 : (H.comap i).colSum (Y * C) = H.colSum (Y.map i * hch.choose) := by
      rw [← hC, ← Matrix.map_mul]
      exact Finset.sum_congr rfl fun l _ => (height_comp_ringHom hf _).symm
    have h3 := hch.choose_spec.2 C' hC'
    rw [h2]
    linarith

end GVFHeight

end P0102
