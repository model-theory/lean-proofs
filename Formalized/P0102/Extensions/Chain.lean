module

public import Formalized.P0102.Extensions.Relative
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Algebra.Polynomial.Lifts

/-!
# An extension with small defects

Assume the statement `P0102.HasPlaneLift` on planes. Then every globally valued field has an
algebraically closed extension `U` whose defect in every rank `r` is at most `c_r ρ`, with the
constants `c_r = P0102.siegelConst r` (`P0102.GVFHeight.exists_extension_defectLE`). If
`ht 2 = 0`, then `ρ = 0`, and all defects of `U` are `0`.

By `P0102.GVFHeight.exists_extension_relative` every globally valued field has an algebraically
closed extension in which the subspaces over the small field have short bases. We repeat this and
get a chain of fields `U_0 ⊆ U_1 ⊆ …` (`P0102.GVFHeight.chain`). The field `U` is the union of the
chain, that is, its direct limit (`P0102.GVFHeight.Lim`), with the height that is given by the
heights of the fields `U_n` (`P0102.GVFHeight.limHeight`). A subspace over `U` is defined over
some `U_n` and has a short basis over `U_(n + 1)`.
-/

@[expose] public section

universe w

namespace P0102

open scoped Matrix

namespace GVFHeight

variable {e : ℝ}

/-- An algebraically closed globally valued field. -/
structure Obj (e : ℝ) where
  /-- The field. -/
  F : Type w
  [field : Field F]
  [isAlgClosed : IsAlgClosed F]
  /-- The height. -/
  height : GVFHeight e F

attribute [instance] Obj.field Obj.isAlgClosed

/-- An algebraically closed extension in which all subspaces over the small field have bases with
small sums of heights. -/
structure Obj.Next (B : Obj.{w} e) where
  /-- The larger field. -/
  C : Obj.{w} e
  /-- The embedding. -/
  hom : B.F →+* C.F
  toFun_hom : ∀ {n : ℕ} (x : Fin n → B.F), C.height.toFun (hom ∘ x) = B.height.toFun x
  good : ∀ (m r : ℕ) (Y : Matrix (Fin m) (Fin r) B.F), LinearIndependent B.F Y.col →
    ∀ ε : ℝ, 0 < ε → ∃ D : Matrix (Fin r) (Fin r) C.F, D.det ≠ 0 ∧
      C.height.colSum (Y.map hom * D) ≤ B.height.plucker Y + siegelConst r * B.height.rho + ε

theorem Obj.nonempty_next (hL : HasPlaneLift.{w}) (B : Obj.{w} e) : Nonempty B.Next := by
  obtain ⟨U, _, _, H', g, hg, h⟩ := exists_extension_relative hL B.height
  exact ⟨⟨⟨U, H'⟩, g, hg, h⟩⟩

section Chain

variable (hL : HasPlaneLift.{w}) (B₀ : Obj.{w} e)

/-- The chain of extensions that starts with `B₀`. -/
noncomputable def chain : ℕ → Obj.{w} e
  | 0 => B₀
  | n + 1 => (Classical.choice (Obj.nonempty_next hL (chain n))).C

/-- The step from a field of the chain to the next one. -/
noncomputable def chainNext (n : ℕ) : (chain hL B₀ n).Next :=
  Classical.choice (Obj.nonempty_next hL (chain hL B₀ n))

/-- The embedding of a field of the chain into the next one. -/
noncomputable def step (n : ℕ) : (chain hL B₀ n).F →+* (chain hL B₀ (n + 1)).F :=
  (chainNext hL B₀ n).hom

theorem toFun_step (n : ℕ) {k : ℕ} (x : Fin k → (chain hL B₀ n).F) :
    (chain hL B₀ (n + 1)).height.toFun (step hL B₀ n ∘ x) = (chain hL B₀ n).height.toFun x :=
  (chainNext hL B₀ n).toFun_hom x

theorem good_step (n m r : ℕ) (Y : Matrix (Fin m) (Fin r) (chain hL B₀ n).F)
    (hY : LinearIndependent (chain hL B₀ n).F Y.col) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Matrix (Fin r) (Fin r) (chain hL B₀ (n + 1)).F, D.det ≠ 0 ∧
      (chain hL B₀ (n + 1)).height.colSum (Y.map (step hL B₀ n) * D) ≤
        (chain hL B₀ n).height.plucker Y + siegelConst r * (chain hL B₀ n).height.rho + ε :=
  (chainNext hL B₀ n).good m r Y hY ε hε

/-- The embedding of a field of the chain into a later one. -/
noncomputable def trans (i j : ℕ) (h : i ≤ j) : (chain hL B₀ i).F →+* (chain hL B₀ j).F :=
  Nat.leRecOn h (fun {k} φ => (step hL B₀ k).comp φ) (RingHom.id _)

theorem trans_self (i : ℕ) : trans hL B₀ i i le_rfl = RingHom.id _ :=
  Nat.leRecOn_self _

theorem trans_succ {i j : ℕ} (h : i ≤ j) :
    trans hL B₀ i (j + 1) (Nat.le_succ_of_le h) = (step hL B₀ j).comp (trans hL B₀ i j h) :=
  Nat.leRecOn_succ h _

theorem trans_trans {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : (chain hL B₀ i).F) :
    trans hL B₀ j k hjk (trans hL B₀ i j hij x) = trans hL B₀ i k (hij.trans hjk) x := by
  induction k, hjk using Nat.le_induction with
  | base =>
    rw [trans_self]
    rfl
  | succ k hjk ih =>
    rw [trans_succ hL B₀ hjk, trans_succ hL B₀ (hij.trans hjk)]
    exact congrArg (step hL B₀ k) ih

theorem trans_toFun {i j : ℕ} (h : i ≤ j) {n : ℕ} (y : Fin n → (chain hL B₀ i).F) :
    (chain hL B₀ j).height.toFun (trans hL B₀ i j h ∘ y) = (chain hL B₀ i).height.toFun y := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [trans_self]
    rfl
  | succ j h ih =>
    rw [trans_succ hL B₀ h]
    exact (toFun_step hL B₀ j (trans hL B₀ i j h ∘ y)).trans ih

instance : DirectedSystem (fun n => (chain hL B₀ n).F) (trans hL B₀ · · ·) where
  map_self i x := by
    rw [trans_self]
    rfl
  map_map _ _ _ hij hjk x := trans_trans hL B₀ hij hjk x

/-- The union of the chain. -/
abbrev Lim : Type w := DirectLimit (fun n => (chain hL B₀ n).F) (trans hL B₀)

/-- The embedding of a field of the chain into the union. -/
noncomputable def of (i : ℕ) : (chain hL B₀ i).F →+* Lim hL B₀ where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def (f := trans hL B₀) i).symm
  map_mul' x y :=
    (DirectLimit.mul_def (G := fun n => (chain hL B₀ n).F) (f := trans hL B₀) i x y).symm
  map_zero' := (DirectLimit.zero_def (f := trans hL B₀) i).symm
  map_add' x y :=
    (DirectLimit.add_def (G := fun n => (chain hL B₀ n).F) (f := trans hL B₀) i x y).symm

theorem of_trans {i j : ℕ} (h : i ≤ j) (x : (chain hL B₀ i).F) :
    of hL B₀ j (trans hL B₀ i j h x) = of hL B₀ i x :=
  (DirectLimit.eq_of_le (F := fun n => (chain hL B₀ n).F) (f := trans hL B₀) ⟨i, x⟩ j h).symm

theorem of_step (i : ℕ) (x : (chain hL B₀ i).F) :
    of hL B₀ (i + 1) (step hL B₀ i x) = of hL B₀ i x := by
  have h := of_trans hL B₀ (Nat.le_succ_of_le (le_refl i)) x
  rw [trans_succ hL B₀ (le_refl i), trans_self] at h
  exact h

theorem exists_of (z : Lim hL B₀) : ∃ (i : ℕ) (x : (chain hL B₀ i).F), z = of hL B₀ i x :=
  by
  obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk _ z
  exact ⟨i, x, rfl⟩

/-- Finitely many elements of the union lie in one field of the chain. -/
theorem exists_subset_range_of (s : Set (Lim hL B₀)) (hs : s.Finite) :
    ∃ i, s ⊆ Set.range (of hL B₀ i) := by
  classical
  choose n x hx using fun z : Lim hL B₀ => exists_of hL B₀ z
  refine ⟨hs.toFinset.sup n, fun z hz => ?_⟩
  have h : n z ≤ hs.toFinset.sup n := Finset.le_sup (hs.mem_toFinset.2 hz)
  exact ⟨trans hL B₀ (n z) _ h (x z), (of_trans hL B₀ h (x z)).trans (hx z).symm⟩

/-- The height of a tuple of the union: its height in a field of the chain that contains it. -/
noncomputable def limFun {n : ℕ} (x : Fin n → Lim hL B₀) : ℝ :=
  open Classical in
  if hx : ∃ (i : ℕ) (y : Fin n → (chain hL B₀ i).F), x = of hL B₀ i ∘ y then
    (chain hL B₀ hx.choose).height.toFun hx.choose_spec.choose
  else 0

theorem limFun_of (i : ℕ) {n : ℕ} (y : Fin n → (chain hL B₀ i).F) :
    limFun hL B₀ (of hL B₀ i ∘ y) = (chain hL B₀ i).height.toFun y := by
  have hx : ∃ (i' : ℕ) (y' : Fin n → (chain hL B₀ i').F), of hL B₀ i ∘ y = of hL B₀ i' ∘ y' :=
    ⟨i, y, rfl⟩
  unfold limFun
  rw [dite_eq_left hx]
  have heq : of hL B₀ i ∘ y = of hL B₀ hx.choose ∘ hx.choose_spec.choose :=
    hx.choose_spec.choose_spec
  generalize hx.choose_spec.choose = y' at heq ⊢
  generalize hx.choose = i' at y' heq ⊢
  have key : trans hL B₀ i (max i i') (le_max_left _ _) ∘ y =
      trans hL B₀ i' (max i i') (le_max_right _ _) ∘ y' :=
    funext fun c => (of hL B₀ (max i i')).injective (by
      rw [Function.comp, Function.comp, of_trans, of_trans]
      exact congrFun heq c)
  rw [← trans_toFun hL B₀ (le_max_right i i') y', ← key, trans_toFun]

/-- The height of the union of the chain. -/
noncomputable def limHeight : GVFHeight e (Lim hL B₀) :=
  ofLocal (limFun hL B₀) fun s hs => by
    obtain ⟨i, hi⟩ := exists_subset_range_of hL B₀ s hs
    exact ⟨(chain hL B₀ i).F, inferInstance, (chain hL B₀ i).height, of hL B₀ i, hi,
      fun x => limFun_of hL B₀ i x⟩

theorem limHeight_of (i : ℕ) {n : ℕ} (y : Fin n → (chain hL B₀ i).F) :
    (limHeight hL B₀).toFun (of hL B₀ i ∘ y) = (chain hL B₀ i).height.toFun y :=
  limFun_of hL B₀ i y

/-- The union of the chain is algebraically closed. -/
theorem isAlgClosed_lim : IsAlgClosed (Lim hL B₀) := by
  refine IsAlgClosed.of_exists_root _ fun p _ hp => ?_
  obtain ⟨i, hi⟩ := exists_subset_range_of hL B₀ (p.coeffs : Set _) p.coeffs.finite_toSet
  obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeffs_subset_range _).2 hi)
  have hq : q.degree ≠ 0 := by
    have h := Polynomial.degree_pos_of_irreducible hp
    rw [Polynomial.degree_map_eq_of_injective (of hL B₀ i).injective] at h
    exact h.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root q hq
  exact ⟨of hL B₀ i z, by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom, show q.eval z = 0 from hz, map_zero]⟩

/-- The defect of the union of the chain in rank `r` is at most `c_r ρ`. -/
theorem defectLE_lim (r : ℕ) :
    (limHeight hL B₀).DefectLE r (siegelConst r * (limHeight hL B₀).rho) := by
  intro m Y hY ε hε
  obtain ⟨i, hi⟩ := exists_subset_range_of hL B₀
    (Set.range fun p : Fin m × Fin r => Y p.1 p.2) (Set.finite_range _)
  choose Y₀ hY₀ using fun a b => hi ⟨(a, b), rfl⟩
  have hmap : (Matrix.of Y₀).map (of hL B₀ i) = Y := by
    ext a b
    exact hY₀ a b
  have hLI : LinearIndependent (chain hL B₀ i).F (Matrix.of Y₀).col := by
    rw [linearIndependent_col_iff] at hY ⊢
    obtain ⟨f, hf⟩ := Function.ne_iff.1 hY
    refine Function.ne_iff.2 ⟨f, fun h0 => hf ?_⟩
    have h4 : minors Y f = of hL B₀ i (minors (Matrix.of Y₀) f) :=
      (congrArg (fun M => minors M f) hmap).symm.trans (RingHom.map_det (of hL B₀ i) _).symm
    rw [h4, h0]
    exact map_zero _
  obtain ⟨D, hD, hle⟩ := good_step hL B₀ i m r (Matrix.of Y₀) hLI ε hε
  refine ⟨D.map (of hL B₀ (i + 1)), ?_, ?_⟩
  · have h1 : (D.map (of hL B₀ (i + 1))).det = of hL B₀ (i + 1) D.det :=
      (RingHom.map_det _ D).symm
    rw [h1]
    exact (map_ne_zero _).2 hD
  · have h1 : Y * D.map (of hL B₀ (i + 1)) =
        ((Matrix.of Y₀).map (step hL B₀ i) * D).map (of hL B₀ (i + 1)) := by
      rw [Matrix.map_mul, ← hmap]
      congr 1
      ext a b
      exact (of_step hL B₀ i (Y₀ a b)).symm
    have h2 : (limHeight hL B₀).colSum
        (((Matrix.of Y₀).map (step hL B₀ i) * D).map (of hL B₀ (i + 1))) =
        (chain hL B₀ (i + 1)).height.colSum ((Matrix.of Y₀).map (step hL B₀ i) * D) :=
      Finset.sum_congr rfl fun j _ => height_comp_ringHom (limHeight_of hL B₀ (i + 1)) _
    rw [h1, h2, ← hmap, plucker_map (limHeight_of hL B₀ i),
      rho_eq_of_ringHom _ (limHeight_of hL B₀ i)]
    exact hle

end Chain

/-- **Extensions with small defects.** If planes have the lifting property
`P0102.HasPlaneLift`, then every globally valued field has an algebraically closed extension
whose defect in every rank `r` is at most `c_r ρ`, where `c_r` depends only on `r`. -/
theorem exists_extension_defectLE (hL : HasPlaneLift.{w}) {L : Type w} [Field L]
    (H : GVFHeight e L) :
    ∃ (U : Type w) (_ : Field U) (_ : IsAlgClosed U) (H' : GVFHeight e U) (g : L →+* U),
      (∀ {n : ℕ} (x : Fin n → L), H'.toFun (g ∘ x) = H.toFun x) ∧
        ∀ r : ℕ, H'.DefectLE r (siegelConst r * H'.rho) := by
  obtain ⟨U₁, _, _, H₁, g₁, hg₁, -⟩ := exists_extension_relative hL H
  exact ⟨Lim hL ⟨U₁, H₁⟩, inferInstance, isAlgClosed_lim hL ⟨U₁, H₁⟩, limHeight hL ⟨U₁, H₁⟩,
    (of hL ⟨U₁, H₁⟩ 0).comp g₁, fun x => (limHeight_of hL ⟨U₁, H₁⟩ 0 _).trans (hg₁ x),
    defectLE_lim hL ⟨U₁, H₁⟩⟩

end GVFHeight

end P0102
