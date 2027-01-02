module

public import Formalized.P0093.Model
public import Formalized.P0093.Witness
public import Formalized.P0096.Bridge
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# P0093: points of the line and of a curve of genus two

Two facts on the field `K` of a structure without vertices and edges. First, all points of the curve
`y² = x⁵ - 1` in `K` have coordinates in the field `k` of constants, because the curve is of general
type and `K` is an admissible extension of `k`. Second, there is an element `t` of `K` that is
transcendental over `k`, such that `f(t)` is not a square in `K` for every polynomial `f` over `k`
with a simple zero in `k`. For this let `t` be one of the generic points of the affine line in the
construction. Then `K` is an admissible extension of a field `F(t)`, and so `F(t)` is relatively
algebraically closed in `K`. This is the argument of [CFT, Corollary 4.8], where [CFT] is G. Conant,
J. Freitag, C. Terry, C.-M. Tran, E. Walsberg and J. Ye, *A new stable field*, arXiv:2612.31953v1.

## Main statements

* `P0093.mem_of_curve`: the points of the curve.
* `P0093.exists_generic`: the generic point of the line.
* `P0093.exists_nonsquares`: the element `t`.
* `P0093.exists_witness`: the field satisfies the conditions in `P0093.Witness`.
-/

@[expose] public section

namespace P0093

open P0096

variable {G : GeneralTypeFacts} {Ω : Type} [Field Ω] {k₀ : Subfield Ω} {M : HField 0 Ω}

/-- If `c` is a simple zero of the polynomial `f`, then `f(t)` is not a square in `F(t)`, where `t`
is transcendental over `F`. -/
theorem sq_ne_aeval {F : Subfield Ω} {t : Ω} (ht : Transcendental F t) {f : Polynomial F} {c : F}
    (hf : f.rootMultiplicity c = 1) {z : Ω} (hz : z ∈ F ⊔ Subfield.closure {t}) :
    z ^ 2 ≠ Polynomial.aeval t f := by
  intro h
  have hinj := transcendental_iff_injective.1 ht
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hft : Polynomial.aeval t f ≠ 0 := fun h0 ↦ hf0 (hinj (by rw [h0, map_zero]))
  rw [sup_closure_eq] at hz
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff F z).1 hz
  have hq : Polynomial.aeval t q ≠ 0 := by
    intro hq
    rw [hpq, hq, div_zero] at h
    exact hft (by rw [← h]; simp)
  have h1 : p ^ 2 = f * q ^ 2 := by
    refine hinj ?_
    change Polynomial.aeval t _ = Polynomial.aeval t _
    rw [map_mul, map_pow, map_pow, ← h, hpq]
    field_simp
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hq (map_zero _)
  have hr : f * q ^ 2 ≠ 0 := mul_ne_zero hf0 (pow_ne_zero 2 hq0)
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hr (by rw [← h1]; simp)
  have h2 := congrArg (Polynomial.rootMultiplicity c) h1
  rw [Polynomial.rootMultiplicity_mul hr, hf, sq, sq,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hp0 hp0),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hq0 hq0)] at h2
  omega

theorem rootMultiplicity_eq_one {F : Type*} [Field F] (c : F) :
    (Polynomial.X - Polynomial.C c).rootMultiplicity c = 1 :=
  Polynomial.rootMultiplicity_X_sub_C_self

/-- Different elements are simple zeros of the product of the linear factors. -/
theorem rootMultiplicity_mul_eq_one {F : Type*} [Field F] {c d : F} (h : c ≠ d) :
    ((Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C d)).rootMultiplicity c = 1 := by
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C_self,
    Polynomial.rootMultiplicity_eq_zero, add_zero]
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 h

variable [CharZero Ω]

/-- The affine line is an admissible variety. Here it is the hypersurface `W = 0` in the plane. -/
theorem admHyp_line : G.AdmHyp (Ω := Ω) (r := 1) (d := 1) (s := 0) Fin.elim0 Fin.elim0
    Fin.elim0 := by
  have hc : CharZero (RatFunc Ω) :=
    charZero_of_injective_algebraMap (algebraMap Ω (RatFunc Ω)).injective
  let F := (algebraMap Ω (RatFunc Ω)).fieldRange
  have h1 : AlgebraicIndependent F fun _ : Fin 1 ↦ (RatFunc.X : RatFunc Ω) := by
    have h4 : AlgebraicIndependent Ω fun _ : Fin 1 ↦ (RatFunc.X : RatFunc Ω) :=
      algebraicIndependent_unique_type_iff.2 RatFunc.transcendental_X
    rw [algebraicIndependent_iff] at h4 ⊢
    intro p hp
    obtain ⟨q, h6, h7⟩ := exists_map_fieldRange p
    exact h6.2 (h4 q ((h7 _).symm.trans hp))
  have h2 : Transcendental F (RatFunc.X : RatFunc Ω) := algebraicIndependent_unique_type_iff.1 h1
  have h3 : F ⊔ Subfield.closure (insert 0 (Set.range fun _ : Fin 1 ↦ (RatFunc.X : RatFunc Ω))) =
      F ⊔ Subfield.closure {(RatFunc.X : RatFunc Ω)} := by
    refine le_antisymm (sup_closure_le.2 ⟨le_sup_left, ?_⟩) (sup_closure_le.2 ⟨le_sup_left, ?_⟩)
    · rintro _ (rfl | ⟨-, rfl⟩)
      · exact Subfield.zero_mem _
      · exact mem_sup_closure rfl
    · rintro _ rfl
      exact mem_sup_closure (Or.inr ⟨0, rfl⟩)
  have h5 : GenPt F (r := 1) (d := 1) (s := 0) Fin.elim0 Fin.elim0
      (fun j ↦ algebraMap Ω (RatFunc Ω) ((Fin.elim0 : Fin 0 → Ω) j)) (fun _ ↦ RatFunc.X) 0 := by
    refine ⟨fun j ↦ j.elim0, h1, by simp [hyp], ?_⟩
    rw [linearIndependent_unique_iff]
    simp
  refine (GeneralTypeCore.admHyp_hom (algebraMap Ω (RatFunc Ω))).1
    (GeneralTypeCore.admHyp_of_adm h5 ?_)
  rw [h3]
  exact G.line F _ h2

/-- There is a generic point of the affine line such that the field is an admissible extension of
the field that the point generates. -/
theorem exists_generic (h : IsModel G k₀ M) : ∃ (F : Subfield Ω) (t : Ω), M.k ≤ F ∧ t ∈ M.K ∧
    Transcendental F t ∧ G.Adm (F ⊔ Subfield.closure {t}) M.K := by
  obtain ⟨F, t, w, hB, -, -, -, ht, hw, hind, hroot, hadm⟩ := h.rich ∅ (by simp) (r := 1) (d := 1)
    (s := 0) Fin.elim0 Fin.elim0 Fin.elim0 one_pos (fun j ↦ j.elim0) admHyp_line
  have hw0 : w = 0 := by simpa [hyp] using hroot
  have h1 : F ⊔ Subfield.closure (insert w (Set.range t)) = F ⊔ Subfield.closure {t 0} := by
    refine le_antisymm (sup_closure_le.2 ⟨le_sup_left, ?_⟩) (sup_closure_le.2 ⟨le_sup_left, ?_⟩)
    · rintro _ (rfl | ⟨i, rfl⟩)
      · rw [hw0]
        exact Subfield.zero_mem _
      · rw [Subsingleton.elim i 0]
        exact mem_sup_closure rfl
    · rintro _ rfl
      exact mem_sup_closure (Or.inr ⟨0, rfl⟩)
  rw [h1] at hadm
  exact ⟨F, t 0, (IsModel.k_le_B M).trans hB, ht 0, algebraicIndependent_unique_type_iff.1 hind,
    hadm⟩

/-- There is an element `t` such that `f(t)` is not a square in the field for every polynomial `f`
over the field of constants with a simple zero in the field of constants. -/
theorem exists_nonsquares (h : IsModel G k₀ M) : ∃ t ∈ M.K, ∀ (f : Polynomial M.k) (c : M.k),
    f.rootMultiplicity c = 1 → ∀ z ∈ M.K, z ^ 2 ≠ Polynomial.aeval t f := by
  obtain ⟨F, t, hk, ht, htr, hadm⟩ := exists_generic h
  refine ⟨t, ht, fun f c hf z hz hzf ↦ ?_⟩
  have h1 : Polynomial.aeval t f =
      Polynomial.aeval t (f.map (Subfield.inclusion hk)) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  have h2 : (f.map (Subfield.inclusion hk)).rootMultiplicity (Subfield.inclusion hk c) = 1 := by
    rw [← Polynomial.eq_rootMultiplicity_map (Subfield.inclusion hk).injective, hf]
  rw [h1] at hzf
  have h3 : Polynomial.aeval t (f.map (Subfield.inclusion hk)) ∈ F ⊔ Subfield.closure {t} := by
    have h4 : ∀ q : Polynomial F, Polynomial.aeval t q ∈ F ⊔ Subfield.closure {t} := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact Subfield.add_mem _ hp hq
      | monomial n a =>
        rw [Polynomial.aeval_monomial]
        exact Subfield.mul_mem _ ((le_sup_left : F ≤ _) a.2)
          (Subfield.pow_mem _ (mem_sup_closure rfl) n)
    exact h4 _
  refine sq_ne_aeval htr h2 (hadm.mem_of_isAlgebraic hz ?_) hzf
  refine IsAlgebraic.of_pow (n := 2) (by norm_num) ?_
  rw [hzf]
  exact isAlgebraic_algebraMap (⟨_, h3⟩ : ↥(F ⊔ Subfield.closure {t}))

variable [IsAlgClosed Ω] [IsAlgClosed k₀]

/-- The points of the curve `y² = x⁵ - 1` in the field have constant coordinates. -/
theorem mem_of_curve (h : IsModel G k₀ M) (hE : M.E = ∅) {x y : Ω} (hx : x ∈ M.K) (hy : y ∈ M.K)
    (hxy : y ^ 2 = x ^ 5 - 1) : x ∈ M.k := by
  have h1 := h.adm
  rw [B_eq hE] at h1
  exact h1.2 _ (sup_closure_le.2 ⟨h1.1, by rintro _ (rfl | rfl) <;> assumption⟩)
    (G.curve₅ M.k x y hxy) (mem_sup_closure (Or.inl rfl))

/-- The field of a structure without vertices and edges satisfies the conditions in
`P0093.Witness`. -/
theorem exists_witness (h : IsModel G k₀ M) (hE : M.E = ∅) :
    ∃ t : M.K, Witness (M.k.comap M.K.subtype) t := by
  obtain ⟨t, ht, htsq⟩ := exists_nonsquares h
  refine ⟨⟨t, ht⟩, ?_, fun x y hxy ↦ ?_, fun c hc ↦ ?_, fun c hc d hd hcd ↦ ?_⟩
  · have hk : IsAlgClosed M.k := isAlgClosed_of_closed h.closed
    let f : M.k →+* M.k.comap M.K.subtype :=
      { toFun x := ⟨⟨x, h.k_le x.2⟩, x.2⟩
        map_one' := rfl
        map_zero' := rfl
        map_add' _ _ := rfl
        map_mul' _ _ := rfl }
    have hf : Function.Bijective f := by
      refine ⟨f.injective, fun x ↦ ⟨⟨x.1.1, x.2⟩, rfl⟩⟩
    exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective f hf)
  · exact mem_of_curve h hE x.2 y.2 (by simpa using congrArg Subtype.val hxy)
  · rintro ⟨z, hz⟩
    have hc' : (c : Ω) ∈ M.k := hc
    refine htsq _ _ (rootMultiplicity_eq_one (⟨c, hc'⟩ : M.k)) z z.2 ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sq]
    exact (congrArg Subtype.val hz).symm
  · rintro ⟨z, hz⟩
    refine htsq _ _ (rootMultiplicity_mul_eq_one (c := ⟨c, hc⟩) (d := ⟨d, hd⟩) fun h1 ↦
      hcd (Subtype.ext (congrArg (Subtype.val : M.k → Ω) h1))) z z.2 ?_
    rw [map_mul, map_sub, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C, sq]
    exact (congrArg Subtype.val hz).symm

end P0093
