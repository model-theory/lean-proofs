module

public import Formalized.Common.FieldRank
public import Formalized.Common.Monster
public import Formalized.P0021.Basic
import Formalized.Common.Monster.Saturated
import Formalized.Common.ValuedFieldQE
import Formalized.Common.ValuedFieldZeros
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Points that are infinitely near to each other

Let `K` be a valued field and let `E` be a subfield. Two elements `x` and `y` of `K` are *infinitely
near over `E`* (`P0021.Near`) if `v (x - y)` is smaller than all nonzero values of elements of `E`.
This means that `x` and `y` are congruent modulo the maximal ideal of the valuation ring
`P0021.coarse E` of all elements whose value is bounded by the value of an element of `E`.

Let `K` be algebraically closed, and let `E'` be a subfield that contains the coordinates of the
points in question. The ideal of a point over a subfield is `FieldClosure.ideal`.

* `P0021.exists_near_lift`: let `(a, b)` be a point, and let `a'` be infinitely near to `a` and
  satisfy all polynomial relations over a subfield `E₀` of `E'` that hold for `a`. Then there is a
  point `b'` infinitely near to `b` such that `(a', b')` satisfies all relations over `E₀` that hold
  for `(a, b)`.
* `P0021.exists_near_generic`: let `K` be saturated, and let the prime ideal `c` over the
  algebraically closed small field `E` be contained in the ideal of the point `ρ`. Then there is a
  point infinitely near to `ρ` whose ideal over `E` is `c` and whose rank over `E'` is the dimension
  of the variety of `c`.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language FieldClosure TauCeti
open scoped TensorProduct

universe u

namespace P0021

variable {K : Type u} [Field K] [ValuedField K]

/-- The valuation ring of all elements of `K` whose value is bounded by the value of an element of
the subfield `E`. -/
def coarse (E : Subfield K) : ValuationSubring K :=
  (O K).ofLE
    { carrier := {x | ∃ e ∈ E, v x ≤ v e}
      mul_mem' := by
        rintro x y ⟨e, he, hx⟩ ⟨f, hf, hy⟩
        exact ⟨e * f, E.mul_mem he hf, by rw [map_mul, map_mul]; exact mul_le_mul' hx hy⟩
      one_mem' := ⟨1, E.one_mem, le_rfl⟩
      add_mem' := by
        rintro x y ⟨e, he, hx⟩ ⟨f, hf, hy⟩
        rcases le_total (v e) (v f) with h | h
        · exact ⟨f, hf, (v.map_add x y).trans (max_le (hx.trans h) hy)⟩
        · exact ⟨e, he, (v.map_add x y).trans (max_le hx (hy.trans h))⟩
      zero_mem' := ⟨0, E.zero_mem, le_rfl⟩
      neg_mem' := by
        rintro x ⟨e, he, hx⟩
        exact ⟨e, he, by rwa [Valuation.map_neg]⟩ }
    fun x hx => ⟨1, E.one_mem, by rw [map_one]; exact ((O K).valuation_le_one_iff x).2 hx⟩

variable {E E' : Subfield K} {x y z : K}

theorem mem_coarse : x ∈ coarse E ↔ ∃ e ∈ E, v x ≤ v e := Iff.rfl

theorem mem_coarse_of_mem (h : x ∈ E) : x ∈ coarse E := ⟨x, h, le_rfl⟩

/-- The elements `x` and `y` are infinitely near over `E`: the value of `x - y` is smaller than all
nonzero values of elements of `E`. -/
def Near (E : Subfield K) (x y : K) : Prop := ∀ e ∈ E, e ≠ 0 → v (x - y) < v e

theorem near_iff : Near E x y ↔ (coarse E).valuation (x - y) < 1 := by
  rw [Near]
  generalize x - y = z
  rcases eq_or_ne z 0 with rfl | hz
  · refine iff_of_true (fun e _ he => ?_) (by simp)
    rw [map_zero]
    exact (Valuation.pos_iff v).2 he
  constructor
  · intro h
    by_contra h'
    have h₁ : z⁻¹ ∈ coarse E := by
      rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
      exact inv_le_one_of_one_le₀ (not_lt.1 h')
    obtain ⟨e, he, hze⟩ := h₁
    have he₀ : e ≠ 0 := by
      rintro rfl
      rw [map_zero, nonpos_iff_eq_zero, map_eq_zero] at hze
      exact hz (inv_eq_zero.1 hze)
    refine (h e⁻¹ (E.inv_mem he) (inv_ne_zero he₀)).not_ge ?_
    rw [map_inv₀] at hze ⊢
    exact inv_le_of_inv_le₀ ((Valuation.pos_iff v).2 hz) hze
  · intro h e he he₀
    by_contra h'
    have h₁ : z⁻¹ ∈ coarse E := by
      refine ⟨e⁻¹, E.inv_mem he, ?_⟩
      rw [map_inv₀, map_inv₀]
      exact inv_anti₀ ((Valuation.pos_iff v).2 he₀) (not_lt.1 h')
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀] at h₁
    exact ((one_lt_inv₀ ((Valuation.pos_iff _).2 hz)).2 h).not_ge h₁

/-! ### Rules for infinitely near elements -/

theorem Near.refl (x : K) : Near E x x := fun e _ he => by
  rw [sub_self, map_zero]
  exact (Valuation.pos_iff v).2 he

theorem Near.symm (h : Near E x y) : Near E y x := fun e he he₀ => by
  rw [Valuation.map_sub_swap]
  exact h e he he₀

theorem Near.trans (h : Near E x y) (h' : Near E y z) : Near E x z := fun e he he₀ => by
  rw [← sub_add_sub_cancel x y z]
  exact v.map_add_lt (h e he he₀) (h' e he he₀)

theorem Near.mono (hE : E ≤ E') (h : Near E' x y) : Near E x y := fun e he => h e (hE he)

theorem Near.eq (h : Near E x y) (hx : x ∈ E) (hy : y ∈ E) : x = y := by
  by_contra hne
  exact lt_irrefl _ (h _ (E.sub_mem hx hy) (sub_ne_zero.2 hne))

/-- An element that is infinitely near to an element of `E` belongs to the ring `coarse E`. -/
theorem Near.mem_coarse (h : Near E x y) (hy : y ∈ coarse E) : x ∈ coarse E := by
  have h₁ : x - y ∈ coarse E := ((coarse E).valuation_le_one_iff _).1 (near_iff.1 h).le
  simpa using add_mem h₁ hy

/-- Two elements of the ring `coarse E` are infinitely near if and only if they have the same
residue. -/
theorem near_iff_residue {x y : coarse E} : Near E (x : K) y ↔
    IsLocalRing.residue (coarse E) x = IsLocalRing.residue (coarse E) y := by
  rw [near_iff, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact ((coarse E).valuation_lt_one_iff (x - y)).symm

/-- An element of `E` with residue zero is zero. -/
theorem residue_eq_zero_iff_of_mem {x : coarse E} (hx : (x : K) ∈ E) :
    IsLocalRing.residue (coarse E) x = 0 ↔ (x : K) = 0 := by
  constructor
  · intro h
    refine Near.eq (E := E) ?_ hx E.zero_mem
    exact near_iff_residue (y := 0).2 (by rw [h, map_zero])
  · intro h
    rw [show x = 0 from Subtype.ext h, map_zero]

/-! ### Lifting along projections at generic points -/

/-- The inclusion of a subfield of `E` in the ring `coarse E`. -/
def inclCoarse {E₀ : Subfield K} (h : E₀ ≤ E) : E₀ →+* coarse E :=
  E₀.subtype.codRestrict (coarse E) fun x => mem_coarse_of_mem (h x.2)

@[simp] theorem coe_inclCoarse {E₀ : Subfield K} (h : E₀ ≤ E) (x : E₀) :
    (inclCoarse h x : K) = x := rfl

/-- **Lifting along a projection at a generic point.** Let `(a, b)` be a point with coordinates in
`E'`, and let `a'` be a point infinitely near to `a` over `E'` that satisfies all polynomial
relations over the smaller field `E₀` that hold for `a`. Then there is a point `b'` infinitely near
to `b` such that `(a', b')` satisfies all polynomial relations over `E₀` that hold for `(a, b)`. -/
theorem exists_near_lift [IsAlgClosed K] {E₀ : Subfield K} (hE : E₀ ≤ E') (hE' : coarse E' ≠ ⊤)
    {α β : Type} [Finite β] {a a' : α → K} {b : β → K} (ha : ∀ i, a i ∈ E') (hb : ∀ i, b i ∈ E')
    (hnear : ∀ i, Near E' (a' i) (a i)) (hid : ideal E₀ a ≤ ideal E₀ a') :
    ∃ b' : β → K, (∀ i, Near E' (b' i) (b i)) ∧
      ideal E₀ (Sum.elim a b) ≤ ideal E₀ (Sum.elim a' b') := by
  set P := ideal E₀ a with hP
  have ha' (i) : a' i ∈ coarse E' := (hnear i).mem_coarse (mem_coarse_of_mem (ha i))
  -- the field `P.ResidueField` is generated by `a` over `E₀`; it is mapped to `E'` by `g` and to
  -- the ring `coarse E'` by `f`
  let g₁ : MvPolynomial α E₀ →+* coarse E' :=
    MvPolynomial.eval₂Hom (inclCoarse hE) fun i => ⟨a' i, ha' i⟩
  let g₂ : MvPolynomial α E₀ →+* E' :=
    MvPolynomial.eval₂Hom (Subfield.inclusion hE) fun i => ⟨a i, ha i⟩
  have hg₁ (H) : (g₁ H : K) = MvPolynomial.aeval a' H := by
    have h : (coarse E').subtype.comp g₁ = (MvPolynomial.aeval (R := E₀) a').toRingHom :=
      MvPolynomial.ringHom_ext (fun x => by simp [g₁]; rfl) fun i => by simp [g₁]
    exact DFunLike.congr_fun h H
  have hg₂ (H) : (g₂ H : K) = MvPolynomial.aeval a H := by
    have h : E'.subtype.comp g₂ = (MvPolynomial.aeval (R := E₀) a).toRingHom :=
      MvPolynomial.ringHom_ext (fun x => by simp [g₂]; rfl) fun i => by simp [g₂]
    exact DFunLike.congr_fun h H
  let r : E' →+* IsLocalRing.ResidueField (coarse E') :=
    (IsLocalRing.residue (coarse E')).comp (inclCoarse le_rfl)
  have hres (H) : r (g₂ H) = IsLocalRing.residue (coarse E') (g₁ H) := by
    have h : r.comp g₂ = (IsLocalRing.residue (coarse E')).comp g₁ :=
      MvPolynomial.ringHom_ext (fun x => by simp [g₁, g₂, r]; rfl) fun i => by
        simp only [g₁, g₂, r, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X]
        exact (near_iff_residue.1 (hnear i)).symm
    exact DFunLike.congr_fun h H
  have hker₁ : P ≤ RingHom.ker g₁ := fun H hH => Subtype.ext ((hg₁ H).trans (hid hH))
  have hker₂ : P ≤ RingHom.ker g₂ := fun H hH => Subtype.ext ((hg₂ H).trans hH)
  have hne (H) (hH : H ∉ P) : g₂ H ≠ 0 := fun h => hH ((hg₂ H).symm.trans (by rw [h]; rfl))
  let f : P.ResidueField →+* coarse E' := Ideal.ResidueField.lift P g₁ hker₁ fun H hH => by
    change IsUnit (g₁ H)
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← hres, map_ne_zero]
    exact hne H hH
  let g : P.ResidueField →+* E' := Ideal.ResidueField.lift P g₂ hker₂ fun H hH =>
    (hne H hH).isUnit
  have hf (H) : f (algebraMap _ _ H) = g₁ H := Ideal.ResidueField.lift_algebraMap _ _ _ _ H
  have hg (H) : g (algebraMap _ _ H) = g₂ H := Ideal.ResidueField.lift_algebraMap _ _ _ _ H
  have hfg (x) : r (g x) = IsLocalRing.residue (coarse E') (f x) := by
    have h : r.comp g = (IsLocalRing.residue (coarse E')).comp f := by
      refine Ideal.ResidueField.ringHom_ext (RingHom.ext fun H => ?_)
      simp only [RingHom.comp_apply]
      rw [hf, hg]
      exact hres H
    exact DFunLike.congr_fun h x
  -- lift the point `b`
  obtain ⟨z, hz, hz₀, -⟩ := (coarse E').exists_eval₂_eq_zero_of_eval₂_eq_zero hE' f g r hfg
    (fun i : β => ⟨b i, hb i⟩) (fun i => inclCoarse le_rfl ⟨b i, hb i⟩) (fun i => rfl) 1 (by simp)
  refine ⟨z, fun i => near_iff.2 (hz i), fun H hH => ?_⟩
  -- regard `H` as a polynomial over the field `P.ResidueField`
  let ι : MvPolynomial (α ⊕ β) E₀ →+* MvPolynomial β P.ResidueField := MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp ((algebraMap (MvPolynomial α E₀) P.ResidueField).comp MvPolynomial.C))
    (Sum.elim (fun i => MvPolynomial.C (algebraMap (MvPolynomial α E₀) P.ResidueField
      (MvPolynomial.X i))) MvPolynomial.X)
  have h₁ : (E'.subtype.comp (MvPolynomial.eval₂Hom g fun i : β => ⟨b i, hb i⟩)).comp ι =
      (MvPolynomial.aeval (R := E₀) (Sum.elim a b)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) ?_
    · simp only [RingHom.comp_apply, ι, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, hg]
      rw [show E'.subtype (g₂ (MvPolynomial.C x)) = _ from hg₂ _]
      simp
    · rintro (i | i)
      · simp only [RingHom.comp_apply, ι, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
          MvPolynomial.eval₂_X, Sum.elim_inl, hg]
        rw [show E'.subtype (g₂ (MvPolynomial.X i)) = _ from hg₂ _]
        simp
      · simp [ι]
  have h₂ : (MvPolynomial.eval₂Hom ((algebraMap (coarse E') K).comp f) z).comp ι =
      (MvPolynomial.aeval (R := E₀) (Sum.elim a' z)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) ?_
    · simp only [RingHom.comp_apply, ι, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, hf]
      rw [show algebraMap (coarse E') K (g₁ (MvPolynomial.C x)) = _ from hg₁ _]
      simp
    · rintro (i | i)
      · simp only [RingHom.comp_apply, ι, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
          MvPolynomial.eval₂_X, Sum.elim_inl, hf]
        rw [show algebraMap (coarse E') K (g₁ (MvPolynomial.X i)) = _ from hg₁ _]
        simp
      · simp [ι]
  have h₃ := DFunLike.congr_fun h₁ H
  refine (DFunLike.congr_fun h₂ H).symm.trans (hz₀ (ι H) (Subtype.ext ?_))
  exact h₃.trans hH

/-! ### Generic points near a given point -/

omit [ValuedField K] in
/-- The value of a polynomial does not change if its coefficients are regarded as elements of a
larger subfield. -/
theorem aeval_map_inclusion (hE : E ≤ E') {σ : Type*} (z : σ → K) (H : MvPolynomial σ E) :
    MvPolynomial.aeval z (MvPolynomial.map (Subfield.inclusion hE) H) =
      MvPolynomial.aeval z H := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  rfl

/-- The value of a polynomial over `E` is definable over `E`. -/
theorem definableOver_aeval (E : Subfield K) {σ : Type*} (H : MvPolynomial σ E) :
    valLang.DefinableOver (E : Set K) fun x : σ → K => MvPolynomial.aeval x H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact .const ((valLang.dcl K).le_closure _ a.2)
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (.apply i)

/-- Let `c` be a prime ideal of polynomials over `E'` that vanish at a point `ρ` with coordinates in
`E'`, and let `G` be a polynomial that does not belong to `c`. Then there is a point infinitely near
to `ρ` over `E'` that is a zero of `c` but not of `G`. -/
theorem exists_near_zero [IsAlgClosed K] (hE' : coarse E' ≠ ⊤) {σ : Type} [Finite σ] {ρ : σ → K}
    (hρ : ∀ i, ρ i ∈ E') {c : Ideal (MvPolynomial σ E')} [c.IsPrime] (hc : c ≤ ideal E' ρ)
    {G : MvPolynomial σ E'} (hG : G ∉ c) :
    ∃ z : σ → K, (∀ i, Near E' (z i) (ρ i)) ∧ c ≤ ideal E' z ∧ MvPolynomial.aeval z G ≠ 0 := by
  obtain ⟨B, _, _, π, hπ, hker⟩ : ∃ (B : Type _) (_ : CommRing B) (_ : IsDomain B)
      (π : MvPolynomial σ E' →+* B), Function.Surjective π ∧ RingHom.ker π = c :=
    ⟨MvPolynomial σ E' ⧸ c, inferInstance, inferInstance, Ideal.Quotient.mk c,
      Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  let f : E' →+* coarse E' := inclCoarse le_rfl
  let w (i : σ) : coarse E' := inclCoarse le_rfl ⟨ρ i, hρ i⟩
  -- the evaluation at `ρ` modulo the maximal ideal
  let ψ : MvPolynomial σ E' →+* IsLocalRing.ResidueField (coarse E') :=
    (IsLocalRing.residue (coarse E')).comp (MvPolynomial.eval₂Hom f w)
  have hψ : RingHom.ker π ≤ RingHom.ker ψ := fun H hH => by
    have h₁ : (coarse E').subtype.comp (MvPolynomial.eval₂Hom f w) =
        (MvPolynomial.aeval (R := E') ρ).toRingHom :=
      MvPolynomial.ringHom_ext (fun x => by simp [f]; rfl) fun i => by simp [w]
    have h₂ : MvPolynomial.eval₂Hom f w H = 0 :=
      Subtype.ext ((DFunLike.congr_fun h₁ H).trans (hc (hker.le hH)))
    rw [RingHom.mem_ker]
    exact (congrArg (IsLocalRing.residue (coarse E')) h₂).trans (map_zero _)
  let r : B →+* IsLocalRing.ResidueField (coarse E') := π.liftOfSurjective hπ ⟨ψ, hψ⟩
  have hr (H) : r (π H) = ψ H := π.liftOfRightInverse_comp_apply _ _ ⟨ψ, hψ⟩ H
  have hev (H) : MvPolynomial.eval₂ (π.comp MvPolynomial.C) (fun i => π (MvPolynomial.X i)) H =
      π H := by
    have h₁ : MvPolynomial.eval₂Hom (π.comp MvPolynomial.C) (fun i => π (MvPolynomial.X i)) = π :=
      MvPolynomial.ringHom_ext (fun x => by simp) fun i => by simp
    exact DFunLike.congr_fun h₁ H
  obtain ⟨z, hz, hz₀, hzG⟩ := (coarse E').exists_eval₂_eq_zero_of_eval₂_eq_zero hE' f
    (π.comp MvPolynomial.C) r (fun x => by rw [RingHom.comp_apply, hr]; simp [ψ])
    (fun i => π (MvPolynomial.X i)) w (fun i => by rw [hr]; simp [ψ]) G (fun s hs => by
      rw [hev] at hs
      refine (mul_eq_zero.1 hs).resolve_left fun h => hG (hker.le h))
  have hz₁ : c ≤ ideal E' z := fun H hH => hz₀ H (by rw [hev]; exact hker.ge hH)
  exact ⟨z, fun i => near_iff.2 (hz i), hz₁, hzG⟩

variable {κ : Cardinal.{u}}

/-- In a saturated field there are elements whose value is larger than the values of all elements of
a given small subfield. -/
theorem coarse_ne_top [IsAlgClosed K] (hK : valLang.IsSaturated κ K) (hκ : ℵ₀ ≤ κ)
    (hE : #E < κ) : coarse E ≠ ⊤ := by
  intro h
  have hne : (⋂ e : E, {x : Fin 1 → K | v (e : K) < v (x 0)}).Nonempty := by
    refine hK.iInter_nonempty hκ (A := (E : Set K)) hE (Cardinal.lift_mk_lt_of_finite hκ)
      (fun e => definableOver_iff_definable.1 (definableOver_v_lt
        (.const ((valLang.dcl K).le_closure _ e.2)) (.apply 0))) fun s => ?_
    -- choose an element of `s` with the largest value
    obtain ⟨a, ha⟩ : ∃ a : K, ∀ e ∈ s, v (e : K) ≤ v a := by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨0, by simp⟩
      · obtain ⟨a, -, ha⟩ := s.exists_max_image (fun e => v (e : K)) hs
        exact ⟨a, ha⟩
    obtain ⟨x, hx⟩ := (O K).exists_lt_valuation ValuedField.ne_top a
    exact ⟨fun _ => x, mem_iInter₂.2 fun e he => (ha e he).trans_lt hx⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨e, he, hxe⟩ : x 0 ∈ coarse E := h ▸ trivial
  exact (mem_iInter.1 hx ⟨e, he⟩).not_ge hxe

/-- **Generic points near a given point.** Let `E` be a small subfield of the saturated field `K`,
and let `c` be a prime ideal of polynomials over `E` that vanish at a point `ρ` with coordinates in
`E`. Then there is a point infinitely near to `ρ` over `E` with the ideal `c` over `E`. -/
theorem exists_near_ideal_eq [IsAlgClosed K] (hK : valLang.IsSaturated κ K) (hκ : ℵ₀ ≤ κ)
    (hE : #E < κ) {σ : Type} [Finite σ] {ρ : σ → K} (hρ : ∀ i, ρ i ∈ E)
    {c : Ideal (MvPolynomial σ E)} [c.IsPrime] (hc : c ≤ ideal E ρ) :
    ∃ z : σ → K, (∀ i, Near E (z i) (ρ i)) ∧ ideal E z = c := by
  classical
  have hE' := coarse_ne_top hK hκ hE
  have hle := (valLang.dcl K).le_closure (E : Set K)
  -- the conditions for the point `z`
  let X : (σ × {e : E // e ≠ 0}) ⊕ (c ⊕ {G // G ∉ c}) → Set (σ → K) :=
    Sum.elim (fun p => {z | v (z p.1 - ρ p.1) < v (p.2.1 : K)})
      (Sum.elim (fun H => {z | MvPolynomial.aeval z H.1 = 0})
        fun G => {z | ¬ MvPolynomial.aeval z G.1 = 0})
  have hne : (⋂ i, X i).Nonempty := by
    refine hK.iInter_nonempty hκ (A := (E : Set K)) hE (Cardinal.lift_mk_lt_of_finite hκ) ?_
      fun s => ?_
    · rintro (⟨i, e⟩ | H | G) <;> refine definableOver_iff_definable.1 ?_
      · exact definableOver_v_lt (.sub (.apply i) (.const (hle (hρ i)))) (.const (hle e.1.2))
      · exact (definableOver_aeval E H.1).eq .zero
      · exact ((definableOver_aeval E G.1).eq .zero).not
    · -- the product of the finitely many polynomials that must not vanish
      let g : (σ × {e : E // e ≠ 0}) ⊕ (c ⊕ {G // G ∉ c}) → MvPolynomial σ E :=
        Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) fun G => G.1)
      have hg (i) : g i ∉ c := by
        have h₁ : (1 : MvPolynomial σ E) ∉ c :=
          (Ideal.ne_top_iff_one c).1 (Ideal.IsPrime.ne_top inferInstance)
        rcases i with i | i | G
        exacts [h₁, h₁, G.2]
      have hG : ∏ i ∈ s, g i ∉ c := fun h => by
        obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff).1 h
        exact hg i hi
      obtain ⟨z, hz, hz₀, hzG⟩ := exists_near_zero hE' hρ hc hG
      refine ⟨z, mem_iInter₂.2 ?_⟩
      rintro (⟨i, e⟩ | H | G) hi
      · exact hz i e.1 e.1.2 fun h => e.2 (Subtype.ext h)
      · exact hz₀ H.2
      · intro h
        refine hzG ?_
        rw [map_prod]
        exact Finset.prod_eq_zero hi h
  obtain ⟨z, hz⟩ := hne
  have hz := mem_iInter.1 hz
  refine ⟨z, fun i e he he₀ => hz (.inl (i, ⟨⟨e, he⟩, fun h => he₀ (congrArg Subtype.val h)⟩)),
    le_antisymm (fun H hH => ?_) fun H hH => hz (.inr (.inl ⟨H, hH⟩))⟩
  by_contra h
  exact hz (.inr (.inr ⟨H, h⟩)) hH

omit [ValuedField K] in
/-- Let `E` be an algebraically closed subfield of `E'`, and let `c` be a prime ideal of polynomials
over `E` that vanish at a point `ρ` with coordinates in `E'`. Then there is a prime ideal of
polynomials over `E'` that vanish at `ρ`, which contains `c` and has the same height. -/
theorem exists_isPrime_extension (hE : E ≤ E') [IsAlgClosed E] {σ : Type} [Finite σ] {ρ : σ → K}
    (hρ : ∀ i, ρ i ∈ E') {c : Ideal (MvPolynomial σ E)} [c.IsPrime] (hc : c ≤ ideal E ρ) :
    ∃ c' : Ideal (MvPolynomial σ E'), c'.IsPrime ∧ c' ≤ ideal E' ρ ∧
      c ≤ c'.comap (MvPolynomial.map (Subfield.inclusion hE)) ∧ c'.height = c.height := by
  obtain ⟨A, _, _, π, hπ, hker⟩ : ∃ (A : Type _) (_ : CommRing A) (_ : IsDomain A)
      (π : MvPolynomial σ E →+* A), Function.Surjective π ∧ RingHom.ker π = c :=
    ⟨MvPolynomial σ E ⧸ c, inferInstance, inferInstance, Ideal.Quotient.mk c,
      Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  let := (π.comp MvPolynomial.C).toAlgebra
  let := (Subfield.inclusion hE).toAlgebra
  -- the ideal of the relations of the variables in the extension of scalars, which is a domain
  let Ψ : MvPolynomial σ E' →+* E' ⊗[E] A := MvPolynomial.eval₂Hom
    Algebra.TensorProduct.includeLeftRingHom fun i => 1 ⊗ₜ π (MvPolynomial.X i)
  have hΨ (H : MvPolynomial σ E) :
      Ψ (MvPolynomial.map (Subfield.inclusion hE) H) = 1 ⊗ₜ π H := by
    have h₁ : Ψ.comp (MvPolynomial.map (Subfield.inclusion hE)) =
        (Algebra.TensorProduct.includeRight : A →ₐ[E] E' ⊗[E] A).toRingHom.comp π := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => by simp [Ψ]
      have h₂ : (Subfield.inclusion hE a) ⊗ₜ[E] (1 : A) = (1 : E') ⊗ₜ[E] (π (MvPolynomial.C a)) :=
        Algebra.TensorProduct.tmul_one_eq_one_tmul a
      simpa [Ψ] using h₂
    exact DFunLike.congr_fun h₁ H
  refine ⟨RingHom.ker Ψ, RingHom.ker_isPrime Ψ, ?_, ?_, ?_⟩
  · -- the evaluation at `ρ` factors through the extension of scalars
    let ψ : MvPolynomial σ E →+* E' :=
      MvPolynomial.eval₂Hom (Subfield.inclusion hE) fun i => ⟨ρ i, hρ i⟩
    have hψ (H) : (ψ H : K) = MvPolynomial.aeval ρ H := by
      have h : E'.subtype.comp ψ = (MvPolynomial.aeval (R := E) ρ).toRingHom :=
        MvPolynomial.ringHom_ext (fun x => by simp [ψ]; rfl) fun i => by simp [ψ]
      exact DFunLike.congr_fun h H
    have hψ' : RingHom.ker π ≤ RingHom.ker ψ := fun H hH =>
      Subtype.ext ((hψ H).trans (hc (hker.le hH)))
    let r : A →+* E' := π.liftOfSurjective hπ ⟨ψ, hψ'⟩
    have hr (H) : r (π H) = ψ H := π.liftOfRightInverse_comp_apply _ _ ⟨ψ, hψ'⟩ H
    let r₂ : A →ₐ[E] E' := { r with commutes' := fun x => (hr _).trans (by simp [ψ]; rfl) }
    let δ : E' ⊗[E] A →ₐ[E] E' := Algebra.TensorProduct.productMap (AlgHom.id E E') r₂
    have hδ (H) : (δ (Ψ H) : K) = MvPolynomial.aeval ρ H := by
      have h : (E'.subtype.comp (δ : E' ⊗[E] A →+* E')).comp Ψ =
          (MvPolynomial.aeval (R := E') ρ).toRingHom := by
        refine MvPolynomial.ringHom_ext (fun x => by simp [Ψ, δ]; rfl) fun i => ?_
        have h₁ : r (π (MvPolynomial.X i)) = ⟨ρ i, hρ i⟩ := by rw [hr]; simp [ψ]
        simp [Ψ, δ, r₂, h₁]
      exact DFunLike.congr_fun h H
    intro H hH
    rw [mem_ideal, ← hδ, RingHom.mem_ker.1 hH, map_zero]
    rfl
  · intro H hH
    rw [Ideal.mem_comap, RingHom.mem_ker, hΨ, show π H = 0 from hker.ge hH,
      TensorProduct.tmul_zero]
  · -- the extension of scalars does not change the dimension
    have hsurj : Function.Surjective Ψ := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul e a =>
        obtain ⟨H, rfl⟩ := hπ a
        refine ⟨MvPolynomial.C e * MvPolynomial.map (Subfield.inclusion hE) H, ?_⟩
        rw [map_mul, hΨ]
        simp [Ψ]
      | add x y hx hy =>
        obtain ⟨H, rfl⟩ := hx
        obtain ⟨H', rfl⟩ := hy
        exact ⟨H + H', map_add _ _ _⟩
    let π' : MvPolynomial σ E →ₐ[E] A := { π with commutes' := fun _ => rfl }
    have : Algebra.FiniteType E A := .of_surjective π' hπ
    have hp := RingHom.ker_isPrime Ψ
    have h₁ : ringKrullDim (MvPolynomial σ E' ⧸ RingHom.ker Ψ) = ringKrullDim (E' ⊗[E] A) :=
      ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)
    have h₂ : ringKrullDim (MvPolynomial σ E ⧸ RingHom.ker π) = ringKrullDim A :=
      ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hπ)
    have h₃ : ringKrullDim (E' ⊗[E] A) = ringKrullDim A :=
      ringKrullDim_tensorProduct_field_of_finiteType E' A
    have h₄ := (RingHom.ker Ψ).height_add_ringKrullDim_quotient_of_finiteType E'
    have h₅ := c.height_add_ringKrullDim_quotient_of_finiteType E
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add] at h₄ h₅
    rw [h₁, h₃] at h₄
    rw [hker] at h₂
    rw [h₂] at h₅
    have := finiteRingKrullDim_of_finiteType E A
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim A = d := by
      obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.1 (ringKrullDim_ne_bot (R := A))
      have he' : e ≠ ⊤ := fun h => ringKrullDim_ne_top (R := A) (by rw [← he, h]; rfl)
      obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.1 he'
      exact ⟨d, he.symm⟩
    rw [hd] at h₄ h₅
    lift c.height to ℕ using c.height_ne_top (Ideal.IsPrime.ne_top inferInstance) with p
    lift (RingHom.ker Ψ).height to ℕ using (RingHom.ker Ψ).height_ne_top hp.ne_top with q
    norm_cast at h₄ h₅ ⊢
    omega

/-- **Generic points of a larger variety near a given point.** Let `E ≤ E'` be small subfields of
the saturated field `K`, let `E` be algebraically closed, and let `c` be a prime ideal of
polynomials over `E` that vanish at a point `ρ` with coordinates in `E'`. Then there is a point `z`
infinitely near to `ρ` over `E'` with the ideal `c` over `E`, whose rank over `E'` is not smaller
than its rank over `E`. -/
theorem exists_near_generic [IsAlgClosed K] (hK : valLang.IsSaturated κ K) (hκ : ℵ₀ ≤ κ)
    (hE : E ≤ E') (hE' : #E' < κ) [IsAlgClosed E] {σ : Type} [Finite σ] {ρ : σ → K}
    (hρ : ∀ i, ρ i ∈ E') {c : Ideal (MvPolynomial σ E)} [c.IsPrime] (hc : c ≤ ideal E ρ) :
    ∃ z : σ → K, (∀ i, Near E' (z i) (ρ i)) ∧ ideal E z = c ∧
      c.height + (fcl K).rk E' (range z) = Nat.card σ := by
  obtain ⟨c', hc', hc'ρ, hcc', hh⟩ := exists_isPrime_extension hE hρ hc
  obtain ⟨z, hz, hzc'⟩ := exists_near_ideal_eq hK hκ hE' hρ hc'ρ
  have h₁ := height_ideal_add_rk E' z
  have h₂ := height_ideal_add_rk E z
  rw [hzc', hh] at h₁
  refine ⟨z, hz, ?_, h₁⟩
  have h₃ : c ≤ ideal E z := fun H hH => by
    have h := hzc'.ge (hcc' hH)
    rwa [mem_ideal, aeval_map_inclusion] at h
  have h₄ : (fcl K).rk E' (range z) ≤ (fcl K).rk E (range z) :=
    (isPregeometry_fcl K).rk_anti (finite_range z)
      (Subset.trans hE ((fcl K).le_closure (E' : Set K)))
  refine (Ideal.eq_of_le_of_height_le (I := c) h₃ ?_).symm
  lift c.height to ℕ using c.height_ne_top (Ideal.IsPrime.ne_top inferInstance) with p
  lift (ideal E z).height to ℕ using
    (ideal E z).height_ne_top (Ideal.IsPrime.ne_top inferInstance) with q
  norm_cast at h₁ h₂ ⊢
  omega

end P0021
