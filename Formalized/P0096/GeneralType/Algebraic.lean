module

public import Formalized.P0096.GeneralType.Curve
public import Formalized.P0096.GeneralType.Mono
public import Formalized.P0096.GeneralType.Span
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Trace.Basic

/-!
# P0096: regular forms and algebraic extensions of the base field

Let `L` be an algebraic extension of `F`, and let `V` be a valuation ring of `E` that contains `F`.
An element of `L ⊔ E` that is integral over `V` is a linear combination of powers of an element of
`L` with coefficients in `V`. This is proved with traces. It follows that the derivations of `E`
that preserve `V`, extended to `L ⊔ E` by zero on `L`, preserve the valuation rings of `L ⊔ E` over
`V`, and that the regular forms on `L ⊔ E` over `L` are linear combinations of regular forms on `E`
over `F` with coefficients in `L`.

## Main statements

* `P0096.exists_coeff`: the statement on integral elements.
* `P0096.stable_algebraic`: the statement on derivations.
* `P0096.regForm_algebraic`: the statement on regular forms.
-/

@[expose] public section

namespace P0096

open scoped IntermediateField

variable {Ω : Type} [Field Ω] [CharZero Ω] {F L E : Subfield Ω} {V : Subring Ω}

/-- Let `θ` be algebraic over `F`. Every element `x` of `E(θ)` is a linear combination of powers of
`θ` with coefficients `e i` in `E` such that the following holds for every valuation ring `V` of `E`
over `F` and every `c ∈ E`: if `c * x` is integral over `V`, then the products `c * e i` belong to
`V`. -/
theorem exists_coeff (hFE : F ≤ E) {θ : Ω} (hθ : IsAlgebraic F θ) {x : Ω}
    (hx : x ∈ E ⊔ Subfield.closure {θ}) :
    ∃ (n : ℕ) (e : Fin n → Ω), (∀ i, e i ∈ E) ∧ x = ∑ i, e i * θ ^ (i : ℕ) ∧
      ∀ V, IsValRing E V → (∀ x ∈ F, x ∈ V) → ∀ c ∈ E, IsIntegral V (c * x) →
        ∀ i, c * e i ∈ V := by
  classical
  let _ : Algebra F E := (Subfield.inclusion hFE).toAlgebra
  have hθE : IsIntegral E θ := (isAlgebraic_mono hFE hθ).isIntegral
  let K : IntermediateField E Ω := E⟮θ⟯
  let pb := IntermediateField.adjoin.powerBasis hθE
  have hfin : FiniteDimensional E K := pb.finite
  let _ : Algebra F K := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
  have hFK : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [sup_closure_eq] at hx
  let x' : K := ⟨x, hx⟩
  have hpow : ∀ j, ((pb.basis j : K) : Ω) = θ ^ (j : ℕ) := by
    intro j
    rw [pb.basis_eq_pow, IntermediateField.adjoin.powerBasis_gen]
    rfl
  have hθF : IsIntegral F θ := hθ.isIntegral
  have hbF : ∀ j, IsIntegral F (pb.basis j) := by
    intro j
    obtain ⟨p, hp, hpθ⟩ := hθF.pow (j : ℕ)
    refine ⟨p, hp, Subtype.ext ?_⟩
    have h1 := Polynomial.hom_eval₂ p (algebraMap F K) (algebraMap K Ω) (pb.basis j)
    refine h1.trans ?_
    change p.eval₂ (algebraMap F Ω) ((pb.basis j : K) : Ω) = 0
    rw [hpow]
    exact hpθ
  -- the matrix of the trace form
  let T := Algebra.traceMatrix E pb.basis
  have hT0 : T.det ≠ 0 := det_traceMatrix_ne_zero' pb
  have hTF : ∀ i j, IsIntegral F (T i j) := fun i j ↦ by
    change IsIntegral F (Algebra.trace E K (pb.basis i * pb.basis j))
    exact Algebra.isIntegral_trace ((hbF i).mul (hbF j))
  have hdet : IsIntegral F T.det := by
    let T₀ : Matrix (Fin pb.dim) (Fin pb.dim) (integralClosure F E) :=
      Matrix.of fun i j ↦ ⟨T i j, hTF i j⟩
    have h1 : ((T₀.det : integralClosure F E) : E) = T.det :=
      RingHom.map_det (algebraMap (integralClosure F E) E) T₀
    rw [← h1]
    exact T₀.det.2
  refine ⟨pb.dim, fun i ↦ pb.basis.equivFun x' i, fun i ↦ Subtype.prop _, ?_,
    fun V h hF c hc hi i ↦ ?_⟩
  · have h1 := congrArg (fun y : K ↦ (y : Ω)) (pb.basis.sum_equivFun x')
    rw [← show ((x' : K) : Ω) = x from rfl, ← h1]
    simp only [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hpow i]
    rfl
  -- the valuation ring
  let _ : Algebra V E := (V.subtype.codRestrict E fun v ↦ h.le v v.2).toAlgebra
  let _ : Algebra V K := ((algebraMap E K).comp (algebraMap V E)).toAlgebra
  have hVK : IsScalarTower V E K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hVE : ∀ e : E, IsIntegral V e → (e : Ω) ∈ V := by
    intro e he
    refine h.mem_of_isIntegral (fun _ hv ↦ hv) e.2 ?_
    obtain ⟨p, hp, hpe⟩ := he
    refine ⟨p, hp, ?_⟩
    have h1 := Polynomial.hom_eval₂ p (algebraMap V E) E.subtype e
    rw [hpe, map_zero] at h1
    exact h1.symm
  have hFV : ∀ e : E, IsIntegral F e → (e : Ω) ∈ V := by
    intro e he
    refine h.mem_of_isIntegral (B := F.toSubring) hF e.2 ?_
    obtain ⟨p, hp, hpe⟩ := he
    refine ⟨p, hp, ?_⟩
    have h1 := Polynomial.hom_eval₂ p (algebraMap F E) E.subtype e
    rw [hpe, map_zero] at h1
    exact h1.symm
  have hint : ∀ (y : K), IsIntegral V (y : Ω) → IsIntegral V y := by
    intro y hy
    obtain ⟨p, hp, hpy⟩ := hy
    refine ⟨p, hp, Subtype.ext ?_⟩
    have h1 := Polynomial.hom_eval₂ p (algebraMap V K) (algebraMap K Ω) y
    exact h1.trans hpy
  have hθV : IsIntegral V θ := by
    obtain ⟨p, hp, hpθ⟩ := hθF
    let j : F →+* V := F.subtype.codRestrict V fun a ↦ hF a a.2
    exact ⟨p.map j, hp.map j, by rw [Polynomial.eval₂_map]; exact hpθ⟩
  have hdetV : ((T.det⁻¹ : E) : Ω) ∈ V := hFV _ hdet.inv
  let TV : Matrix (Fin pb.dim) (Fin pb.dim) V := Matrix.of fun i j ↦ ⟨T i j, hFV _ (hTF i j)⟩
  have hadj : ∀ i j, ((T.adjugate i j : E) : Ω) ∈ V := by
    intro i j
    have h1 : (algebraMap V E).mapMatrix TV.adjugate = T.adjugate :=
      RingHom.map_adjugate (algebraMap V E) TV
    rw [← h1]
    exact (TV.adjugate i j).2
  let c' : E := ⟨c, hc⟩
  have h1 : T.mulVec (pb.basis.equivFun (c' • x')) =
      fun j ↦ Algebra.trace E K (c' • x' * pb.basis j) :=
    Algebra.traceMatrix_of_basis_mulVec pb.basis (c' • x')
  have h2 : ∀ j, ((Algebra.trace E K (c' • x' * pb.basis j) : E) : Ω) ∈ V := by
    intro j
    refine hVE _ (Algebra.isIntegral_trace (hint _ ?_))
    have h3 : ((c' • x' * pb.basis j : K) : Ω) = c * x * θ ^ (j : ℕ) := by
      rw [← hpow]
      rfl
    rw [h3]
    exact hi.mul (hθV.pow _)
  have h3 : T.det • pb.basis.equivFun (c' • x') =
      T.adjugate.mulVec fun j ↦ Algebra.trace E K (c' • x' * pb.basis j) := by
    rw [← h1, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h4 : c' * pb.basis.equivFun x' i =
      T.det⁻¹ * ∑ j, T.adjugate i j * Algebra.trace E K (c' • x' * pb.basis j) := by
    have h5 := congrFun h3 i
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h5
    rw [← h5, ← mul_assoc, inv_mul_cancel₀ hT0, one_mul]
  have h5 := congrArg (fun y : E ↦ (y : Ω)) h4
  change c * (pb.basis.equivFun x' i : Ω) = _ at h5
  rw [h5]
  change ((T.det⁻¹ : E) : Ω) *
    ((∑ j, T.adjugate i j * Algebra.trace E K (c' • x' * pb.basis j) : E) : Ω) ∈ V
  refine V.mul_mem hdetV ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  exact V.sum_mem fun j _ ↦ V.mul_mem (hadj i j) (h2 j)

/-- Every element of `L ⊔ E` lies in `E(θ)` for some `θ ∈ L`. -/
theorem exists_generator (hFL : F ≤ L) (hL : ∀ x ∈ L, IsAlgebraic F x) (hFE : F ≤ E) {x : Ω}
    (hx : x ∈ L ⊔ E) : ∃ θ ∈ L, x ∈ E ⊔ Subfield.closure {θ} := by
  classical
  have h1 : L ⊔ E = Subfield.closure ((E : Set Ω) ∪ L) := by
    rw [Subfield.closure_union, Subfield.closure_eq, Subfield.closure_eq, sup_comm]
  rw [h1] at hx
  obtain ⟨R, hR, hxR⟩ := exists_finset_mem_closure hx
  let R₁ := R.filter (· ∈ L)
  have hR₁ : ∀ y ∈ (R₁ : Set Ω), y ∈ L := fun y hy ↦
    (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
  let K := IntermediateField.adjoin F (R₁ : Set Ω)
  have hfin : FiniteDimensional F K :=
    IntermediateField.finiteDimensional_adjoin fun y hy ↦ (hL y (hR₁ y hy)).isIntegral
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K
  have hKL : K.toSubfield ≤ L := by
    rw [← sup_closure_eq]
    exact sup_closure_le.2 ⟨hFL, hR₁⟩
  refine ⟨α, hKL α.2, (Subfield.closure_le.2 fun y hy ↦ ?_ : Subfield.closure (R : Set Ω) ≤ _) hxR⟩
  by_cases hyL : y ∈ L
  · have hyK : y ∈ K := IntermediateField.subset_adjoin F _
      (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hy, hyL⟩))
    have h2 : (⟨y, hyK⟩ : K) ∈ F⟮α⟯ := by
      rw [hα]
      trivial
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff F _).1 h2
    have h3 : y = Polynomial.aeval (α : Ω) p / Polynomial.aeval (α : Ω) q := by
      have h4 := congrArg (algebraMap K Ω) hpq
      rw [map_div₀, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply] at h4
      exact h4
    have h4 : F ⊔ Subfield.closure {(α : Ω)} ≤ E ⊔ Subfield.closure {(α : Ω)} :=
      sup_le_sup_right hFE _
    rw [h3]
    exact Subfield.div_mem _ (h4 (aeval_mem_sup p)) (h4 (aeval_mem_sup q))
  · exact (le_sup_left : E ≤ _) ((hR hy).resolve_right hyL)

omit [CharZero Ω] in
/-- Algebraically independent residues over `F` are algebraically independent over algebraic
extensions of `F`. -/
theorem resInd_of_isAlgebraic (h : IsValRing E V) (hFL : F ≤ L) (hL : ∀ x ∈ L, IsAlgebraic F x)
    (hLV : ∀ x ∈ L, x ∈ V) {n : ℕ} {w : Fin n → Ω} (hw : ResInd F V w) : ResInd L V w := by
  obtain ⟨κ, _, ρ, hρ⟩ := h.exists_residue
  have hF : ∀ x ∈ F, x ∈ V := fun x hx ↦ hLV x (hFL hx)
  let w' : Fin n → V := fun i ↦ ⟨w i, hw.1 i⟩
  refine (resInd_iff hρ hLV w').2 (algebraicIndependent_of_isAlgebraic ?_
    ((resInd_iff hρ hF w').1 hw))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p, hp, hpx⟩ := hL x hx
  let j : F →+* V := F.subtype.codRestrict V fun a ↦ hF a a.2
  let j' : F →+* resF hρ F :=
    (ρ.comp j).codRestrict (resF hρ F) fun a ↦ ⟨j a, a.2, rfl⟩
  refine ⟨p.map j', (Polynomial.map_ne_zero_iff j'.injective).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have h1 : p.eval₂ j x = 0 := Subtype.ext ((Polynomial.hom_eval₂ p j V.subtype x).trans hpx)
  have h2 := Polynomial.hom_eval₂ p j ρ x
  rw [h1, map_zero] at h2
  exact h2.symm

/-- Let `L` be algebraic over `F`, and let `V` be a valuation ring of `E` over `F`. A derivation of
`L ⊔ E` that vanishes on `L` and preserves `V` preserves all valuation rings of `L ⊔ E` over `V`. -/
theorem stable_algebraic (h : IsValRing E V) (hFE : F ≤ E) (hF : ∀ x ∈ F, x ∈ V) (hFL : F ≤ L)
    (hL : ∀ x ∈ L, IsAlgebraic F x) {W : Subring Ω} (hW : IsValRing (L ⊔ E) W)
    (hVW : ∀ x ∈ V, x ∈ W) {F₀ : Subfield Ω} {D : Ω → Ω} (hD : IsDer F₀ (L ⊔ E) D)
    (hDL : ∀ x ∈ L, D x = 0) (hDV : ∀ v ∈ V, D v ∈ V) : ∀ x ∈ W, D x ∈ W := by
  classical
  have hEK : E ≤ L ⊔ E := le_sup_right
  have hLK : L ≤ L ⊔ E := le_sup_left
  have hLW : ∀ x ∈ L, x ∈ W := fun x hx ↦
    hW.mem_of_isIntegral (B := F.toSubring) (fun y hy ↦ hVW y (hF y hy)) (hLK hx)
      (hL x hx).isIntegral
  -- elements that are integral over `V`
  have key : ∀ y ∈ L ⊔ E, IsIntegral V y → y ∈ W ∧ D y ∈ W := by
    intro y hy hyi
    obtain ⟨θ, hθ, hyθ⟩ := exists_generator hFL hL hFE hy
    obtain ⟨n, e, he, hye, hc⟩ := exists_coeff hFE (hL θ hθ) hyθ
    have heV : ∀ i, e i ∈ V := fun i ↦ by
      have h1 := hc V h hF 1 E.one_mem (by rwa [one_mul]) i
      rwa [one_mul] at h1
    refine ⟨hW.mem_of_isIntegral hVW hy hyi, ?_⟩
    rw [hye, hD.sum _ fun i _ ↦ Subfield.mul_mem _ (hEK (he i)) (Subfield.pow_mem _ (hLK hθ) _)]
    refine W.sum_mem fun i _ ↦ ?_
    rw [hD.mul _ (hEK (he i)) _ (Subfield.pow_mem _ (hLK hθ) _), hDL _ (L.pow_mem hθ _), mul_zero,
      zero_add]
    exact W.mul_mem (W.pow_mem (hLW θ hθ) _) (hVW _ (hDV _ (heV i)))
  intro x hx
  have hxK := hW.le x hx
  -- an equation for `x` over `V`
  have halg : IsAlgebraic E x := by
    have h1 : L ⊔ E = E ⊔ Subfield.closure (L : Set Ω) := by rw [Subfield.closure_eq, sup_comm]
    rw [h1] at hxK
    exact isAlgebraic_sup_closure (fun y hy ↦ isAlgebraic_mono hFE (hL y hy)) hxK
  obtain ⟨P, hP, hPx⟩ := halg
  obtain ⟨c, hc, hcV⟩ := h.exists_max (S := P.support.image fun i ↦ (P.coeff i : Ω)) (by
      simpa using hP) (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨(P.coeff i).2, fun h1 ↦ Polynomial.mem_support_iff.1 hi (Subtype.ext h1)⟩)
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hc
  have hc0 : (P.coeff i₀ : Ω) ≠ 0 := fun h1 ↦ Polynomial.mem_support_iff.1 hi₀ (Subtype.ext h1)
  have hqV : ∀ i ∈ P.support, (P.coeff i : Ω) * (P.coeff i₀ : Ω)⁻¹ ∈ V := fun i hi ↦
    hcV _ (Finset.mem_image_of_mem _ hi)
  obtain ⟨s, hsW, hs0, hsi, hs⟩ := hW.exists_denominator hx (S := P.support)
    (q := fun i ↦ (P.coeff i : Ω) * (P.coeff i₀ : Ω)⁻¹) (fun i hi ↦ hVW _ (hqV i hi)) (by
      have h1 : ∑ i ∈ P.support, (P.coeff i : Ω) * x ^ i = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hPx
        exact hPx
      have h2 : ∑ i ∈ P.support, (P.coeff i : Ω) * (P.coeff i₀ : Ω)⁻¹ * x ^ i =
          (P.coeff i₀ : Ω)⁻¹ * ∑ i ∈ P.support, (P.coeff i : Ω) * x ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h2, h1, mul_zero]) ⟨i₀, hi₀, by
      rw [mul_inv_cancel₀ hc0]
      exact ⟨one_ne_zero, by rw [inv_one]; exact W.one_mem⟩⟩
  have hsK := hW.le s hsW
  have hVK : (V : Set Ω) ⊆ (L ⊔ E : Subfield Ω) := fun y hy ↦ hEK (h.le y hy)
  have h1 := (key s hsK (isIntegral_of_forall hVK (fun _ hy ↦ hy) hsK fun W' hW' hVW' ↦
    (hs W' hW' fun i hi ↦ hVW' (hqV i hi)).1)).2
  have h2 := (key (s * x) (Subfield.mul_mem _ hsK hxK) (isIntegral_of_forall hVK (fun _ hy ↦ hy)
    (Subfield.mul_mem _ hsK hxK) fun W' hW' hVW' ↦
      (hs W' hW' fun i hi ↦ hVW' (hqV i hi)).2)).2
  have h3 : D x = s⁻¹ * (D (s * x) - x * D s) := by
    rw [hD.mul s hsK x hxK]
    field_simp
    ring
  rw [h3]
  exact W.mul_mem hsi (W.sub_mem h2 (W.mul_mem hx h1))

/-- Let `L` be algebraic over `F`. The regular forms on `L ⊔ E` over `L` are linear combinations of
regular forms on `E` over `F` with coefficients in `L`. -/
theorem regForm_algebraic (hFL : F ≤ L) (hL : ∀ x ∈ L, IsAlgebraic F x) {d : ℕ} {t : Fin d → Ω}
    {δ δ' : Fin d → Ω → Ω} (hC : Coord F E t δ) (hfg : ∃ S : Finset Ω, E = F ⊔ Subfield.closure S)
    (hC' : Coord L (L ⊔ E) t δ') {m : ℕ} {g : Ω} (hg : RegForm L (L ⊔ E) δ' m g) :
    IsComb F E L δ m g := by
  have hEK : E ≤ L ⊔ E := le_sup_right
  have hLK : L ≤ L ⊔ E := le_sup_left
  obtain ⟨θ, hθ, hgθ⟩ := exists_generator hFL hL hC.le hg.1
  obtain ⟨n, e, he, hge, hc⟩ := exists_coeff hC.le (hL θ hθ) hgθ
  refine ⟨n, fun i ↦ θ ^ (i : ℕ), e, fun i ↦ L.pow_mem hθ _, fun i ↦ ⟨he i, fun V hV ↦ ?_⟩, by
    rw [hge]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _⟩
  obtain ⟨k, rfl, w, hw⟩ := hV.res
  obtain ⟨π, hπ⟩ := hV.val.exists_uniformizer hV.const hV.ne hw hC hfg
  obtain ⟨D, hD, hDV⟩ := hV.val.stable_coord hV.const hV.ne hw hC hfg hπ
  let s : Fin (k + 1) → Ω := Fin.snoc w π
  have hsV : ∀ j, s j ∈ V := fun j ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simpa [s] using hπ.mem
    · simpa [s] using hw.1 j
  have hsE : ∀ j, s j ∈ E := fun j ↦ hV.val.le _ (hsV j)
  have hEalg : ∀ x ∈ L ⊔ E, IsAlgebraic E x := by
    have h1 : L ⊔ E = E ⊔ Subfield.closure (L : Set Ω) := by rw [Subfield.closure_eq, sup_comm]
    intro x hx
    rw [h1] at hx
    exact isAlgebraic_sup_closure (fun y hy ↦ isAlgebraic_mono hC.le (hL y hy)) hx
  -- the derivations on the larger field
  obtain ⟨D', hD'⟩ := exists_coord (F := L) (E := L ⊔ E) (t := s) hLK (fun j ↦ hEK (hsE j))
    (algebraicIndependent_of_isAlgebraic hL hD.algebraicIndependent) (by
      intro x hx
      let K := L ⊔ Subfield.closure (Set.range s)
      have h1 : ∀ a ∈ K ⊔ Subfield.closure (E : Set Ω), IsAlgebraic K a := fun a ha ↦
        isAlgebraic_sup_closure (fun z hz ↦ isAlgebraic_mono
          (sup_le_sup_right hFL _) (hD.alg z hz)) ha
      refine h1 x ((?_ : L ⊔ E ≤ _) hx)
      rw [Subfield.closure_eq]
      exact sup_le_sup_right le_sup_left _)
  have hJ : jac δ s ≠ 0 := hD.jac_ne_zero hC
  have hJE : jac δ s ∈ E := hC.jac_mem hsE
  have hcE : (jac δ s ^ m)⁻¹ ∈ E := E.inv_mem (E.pow_mem hJE m)
  have hgi : IsIntegral V ((jac δ s ^ m)⁻¹ * g) := by
    refine isIntegral_of_forall (E := L ⊔ E) (S := (V : Set Ω)) (fun x hx ↦ hEK (hV.val.le x hx))
      (fun _ hx ↦ hx) (Subfield.mul_mem _ (hEK hcE) hg.1) fun W hW hVW ↦ ?_
    have hLW : ∀ x ∈ L, x ∈ W := fun x hx ↦
      hW.mem_of_isIntegral (B := F.toSubring) (fun y hy ↦ hVW (hV.const y hy)) (hLK hx)
        (hL x hx).isIntegral
    by_cases hne : ∃ x ∈ E, x ∉ W
    · obtain ⟨x, hxE, hxW⟩ := hne
      have hwF : ResInd F W w :=
        ⟨fun i ↦ hVW (hw.1 i), fun p hp ↦ ⟨(hw.2 p hp).1, hVW (hw.2 p hp).2⟩⟩
      obtain ⟨h, hh, u, hu, hgu⟩ := hg.2 W ⟨hW, hLW, ⟨x, hEK hxE, hxW⟩, k, rfl, w,
        resInd_of_isAlgebraic hW hFL hL hLW hwF⟩
      have hD'W : ∀ i, ∀ v ∈ W, D' i v ∈ W := fun i ↦
        stable_algebraic hV.val hC.le hV.const hFL hL hW (fun x hx ↦ hVW hx) (hD'.der i)
          (hD'.der i).const fun v hv ↦ by
            rw [hD.eqOn hD' hFL hEK i (hV.val.le v hv)]
            exact hDV i v hv
      have h1 : (jac δ s ^ m)⁻¹ * g = h * jac D' u ^ m := by
        rw [hgu, hD'.jac_chain hC'.der fun j ↦ hW.le _ (hu j), hC.jac_eq hC' hFL hEK hsE, mul_pow,
          mul_left_comm, inv_mul_cancel_left₀ (pow_ne_zero m hJ)]
      rw [h1]
      exact W.mul_mem hh (W.pow_mem (jac_mem fun i j ↦ hD'W i _ (hu j)) m)
    · push Not at hne
      exact hW.mem_of_isIntegral (B := E.toSubring) hne (Subfield.mul_mem _ (hEK hcE) hg.1)
        (hEalg _ (Subfield.mul_mem _ (hEK hcE) hg.1)).isIntegral
  refine ⟨_, hc V hV.val hV.const _ hcE hgi i, s, hsV, ?_⟩
  field_simp

end P0096
