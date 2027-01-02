module

public import Formalized.P0102.BigLift.Companion
public import Formalized.P0102.V4.StandardFields
public import Formalized.P0160.LowerBound
public import Formalized.P0160.Positions
public import Formalized.P0160.Ultrapower

/-!
# The iterated ultrapowers of a model of the model companion

Let `K` be a model of the model companion of the theory of globally valued fields. We show that the
fields `S F` of an iterated ultrapower `S` of `K` have small bases in the sense of
`P0160.System.HasSmallBases` (`P0160.hasSmallBases_iteratedUltrapower`), because `S F` is an
ordinary ultrapower of `K` with the index set `F → J`.

Every countable set of elements of a system with small bases is contained in a countable subsystem
with small bases (`P0160.System.exists_countable_hasSmallBases`). In such a system all fields of
elements with a given finite set of positions, which may also have a support outside of an interval,
are models of the model companion (`P0160.System.models_sector`).
-/

@[expose] public section

open FirstOrder GaugedLogic P0102 Function Filter Topology

universe u v w w'

namespace P0160

/-! ### Ultrapowers with respect to images of ultrafilters -/

section Pull

variable {L : Language.{u, v}} {Δ : Moduli L} {I I' : Type w'} (r : I' → I) (D : Ultrafilter I')
  (M : Str.{u, v, w} Δ)

/-- The composition of a bounded family with a map of the index sets. -/
def pullSeq (a : BddSeq (fun _ : I => M) (D.map r)) : BddSeq (fun _ : I' => M) D :=
  ⟨fun i => a.eval (r i), a.2⟩

/-- The embedding of the ultrapower with respect to the image of an ultrafilter. -/
noncomputable def pullEmb :
    Emb L (Ultraproduct (fun _ : I => M) (D.map r)) (Ultraproduct (fun _ : I' => M) D) where
  toFun := Quotient.map (pullSeq r D M) fun _ _ h => h
  injective' := by
    intro x y h
    obtain ⟨a, rfl⟩ := Ultraproduct.mk_surjective x
    obtain ⟨b, rfl⟩ := Ultraproduct.mk_surjective y
    have h1 : Ultraproduct.mk (pullSeq r D M a) = Ultraproduct.mk (pullSeq r D M b) := h
    have h2 := Ultraproduct.mk_eq_mk.1 h1
    exact Ultraproduct.mk_eq_mk.2 h2
  map_funMap' f x := by
    choose a ha using fun i => Ultraproduct.mk_surjective (x i)
    obtain rfl : (fun i => Ultraproduct.mk (a i)) = x := funext ha
    rw [Ultraproduct.funMap_mk]
    exact (Ultraproduct.funMap_mk f fun i => pullSeq r D M (a i)).symm
  relMap_map' R x := by
    choose a ha using fun i => Ultraproduct.mk_surjective (x i)
    obtain rfl : (fun i => Ultraproduct.mk (a i)) = x := funext ha
    exact tendsto_nhds_unique (Ultraproduct.tendsto_relMap R fun i => pullSeq r D M (a i))
      (tendsto_map'_iff.1 (Ultraproduct.tendsto_relMap R a))
  gauge_map' x := by
    obtain ⟨a, rfl⟩ := Ultraproduct.mk_surjective x
    exact tendsto_nhds_unique (Ultraproduct.tendsto_gauge (pullSeq r D M a))
      (tendsto_map'_iff.1 (Ultraproduct.tendsto_gauge a))

theorem exists_emb_of_eq {A : Type w} {B : Type w'} {s s' : Structure L A} {t t' : Structure L B}
    (hs : s = s') (ht : t = t') (f : @Emb L A B s t) :
    ∃ g : @Emb L A B s' t', ∀ x, @Emb.toFun L A B s' t' g x = @Emb.toFun L A B s t f x := by
  subst hs ht
  exact ⟨f, fun _ => rfl⟩

theorem pullEmb_mk (a : BddSeq (fun _ : I => M) (D.map r)) :
    pullEmb r D M (Ultraproduct.mk a) = Ultraproduct.mk (pullSeq r D M a) :=
  rfl

end Pull

/-! ### Models of the model companion -/

section Models

variable {e : ℝ} {K : Type w} [Field K] {H : GVFHeight e K}

theorem models_axB_iff_defectLE (he : 0 ≤ e) : Models H.toStr (axB e) ↔
    IsAlgClosed K ∧ (∃ x, 0 < H.ht x) ∧ ∀ r : ℕ, 1 ≤ r → H.DefectLE r (H.rho * r * Real.log r) := by
  constructor
  · intro h
    obtain ⟨h1, h2, -⟩ := (models_axB_iff H).1 h
    exact ⟨h1, h2, ((BigLift.linear_criterion he H h2).out 1 4).1
      ((BigLift.isExistentiallyClosedModel_iff_models_axB he H.toStr).2 h)⟩
  · rintro ⟨h1, h2, h3⟩
    exact (BigLift.isExistentiallyClosedModel_iff_models_axB he H.toStr).1
      (((BigLift.linear_criterion he H h2).out 1 4).2 h3)

theorem rho_eq_of_surjective {K' : Type w'} [Field K'] {H' : GVFHeight e K'} {φ : K ≃+* K'}
    (hφ : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (φ ∘ x) = H.toFun x) {r : ℕ}
    (h : H.DefectLE r (H.rho * r * Real.log r)) : H'.DefectLE r (H'.rho * r * Real.log r) := by
  have h1 {n : ℕ} (x : Fin n → K') : H.toFun (φ.symm.toRingHom ∘ x) = H'.toFun x := by
    rw [← hφ]
    congr 1
    funext i
    simp
  rw [← H'.rho_eq_of_ringHom h1]
  exact GVFHeight.DefectLE.of_surjective h1 φ.symm.surjective h

end Models

/-! ### The iterated ultrapower -/

section Ultrapower

variable {e : ℝ} {K : Type w} [Field K] {H : GVFHeight e K} {J : Type} {D : Ultrafilter J}

/-- The field of the elements with support in `F` is an ultrapower of `K` with the index set
`F → J`. -/
theorem exists_ringEquiv_supp [Nonempty J] (F : Finset ℚ) :
    ∃ φ : Ultraproduct (fun _ : F → J => H.toStr) ((D.iter ℚ).map fun x (i : F) => x i) ≃+*
        (iteratedUltrapower H D).supp F,
      ∀ {n : ℕ} (x : Fin n → Ultraproduct (fun _ : F → J => H.toStr)
        ((D.iter ℚ).map fun x (i : F) => x i)),
        ((iteratedUltrapower H D).H.comap ((iteratedUltrapower H D).supp F).subtype).toFun (φ ∘ x) =
          (GVFHeight.ultraproduct (fun _ : F → J => H)
            ((D.iter ℚ).map fun x (i : F) => x i)).toFun x := by
  classical
  let r : (ℚ → J) → (F → J) := fun x i => x i
  obtain ⟨g, hg⟩ := exists_emb_of_eq
    (GVFHeight.toStructure_ultraproduct (fun _ : F → J => H) ((D.iter ℚ).map r)).symm
    (GVFHeight.toStructure_ultraproduct (fun _ : ℚ → J => H) (D.iter ℚ)).symm
    (pullEmb r (D.iter ℚ) H.toStr)
  let θ := GVFHeight.ringHomOfEmb (H := GVFHeight.ultraproduct (fun _ : F → J => H) _)
    (H' := ultraHeight H D) g
  have hθ (a) : θ (Ultraproduct.mk a) = cls (pullSeq r (D.iter ℚ) H.toStr a) := hg _
  have hmem (x) : θ x ∈ ultraSupp H D F := by
    obtain ⟨a, rfl⟩ := Ultraproduct.mk_surjective x
    rw [hθ]
    refine ⟨pullSeq r (D.iter ℚ) H.toStr a, fun x y hxy => ?_, rfl⟩
    exact congrArg a.eval (funext fun i => hxy i i.2)
  let ψ : Ultraproduct (fun _ : F → J => H.toStr) ((D.iter ℚ).map r) →+*
      (iteratedUltrapower H D).supp F :=
    (θ.codRestrict (ultraFin H D) fun x => mem_ultraFin.2 ⟨F, hmem x⟩).codRestrict
      ((iteratedUltrapower H D).supp F) fun x => hmem x
  have hψ : Bijective ψ := by
    refine ⟨ψ.injective, fun z => ?_⟩
    obtain ⟨a, ha, haz⟩ : ∃ a : Fam H D, HasSupp a F ∧ cls a = z.1.1 := mem_ultraSupp.1 z.2
    let E (y : F → J) : ℚ → J := fun q => if h : q ∈ F then y ⟨q, h⟩ else Classical.arbitrary J
    have hE (x : ℚ → J) : famVal a (E (r x)) = famVal a x := ha fun q hq => by
      have hq' : q ∈ F := hq
      simp [E, r, hq']
    let a' : BddSeq (fun _ : F → J => H.toStr) ((D.iter ℚ).map r) :=
      ⟨fun y => (show K from famVal a (E y)), by
        obtain ⟨C, hC⟩ := a.2
        refine ⟨C, hC.mono fun x hx => ?_⟩
        change H.ht (famVal a (E (r x))) ≤ C
        rw [hE]
        exact hx⟩
    refine ⟨Ultraproduct.mk a', Subtype.ext (Subtype.ext ?_)⟩
    change θ (Ultraproduct.mk a') = z.1.1
    rw [hθ, ← haz]
    exact cls_eq_cls.2 (.of_forall fun x => (show famVal a (E (r x)) = famVal a x from hE x))
  exact ⟨RingEquiv.ofBijective ψ hψ, fun x => GVFHeight.toFun_ringHomOfEmb
    (H := GVFHeight.ultraproduct (fun _ : F → J => H) _) (H' := ultraHeight H D) g x⟩

/-- **The iterated ultrapowers of a model of the model companion have small bases.** -/
theorem hasSmallBases_iteratedUltrapower [Nonempty J] (he : 0 ≤ e) (hK : Models H.toStr (axB e)) :
    (iteratedUltrapower H D).HasSmallBases := by
  intro F r hr
  obtain ⟨φ, hφ⟩ := exists_ringEquiv_supp (H := H) (D := D) F
  have h1 : Models (GVFHeight.ultraproduct (fun _ : F → J => H)
      ((D.iter ℚ).map fun x (i : F) => x i)).toStr (axB e) := by
    rw [GVFHeight.toStr_ultraproduct]
    exact models_ultrapower hK _
  have h2 : (iteratedUltrapower H D).H.rho = ((iteratedUltrapower H D).H.comap
      ((iteratedUltrapower H D).supp F).subtype).rho :=
    GVFHeight.rho_eq_of_ringHom _ (f := ((iteratedUltrapower H D).supp F).subtype) fun _ => rfl
  rw [h2]
  exact rho_eq_of_surjective hφ (((models_axB_iff_defectLE he).1 h1).2.2 r hr)

end Ultrapower

/-! ### Countable subsystems -/

section Bases

variable {e : ℝ} {K : Type w} {L : Type w'} [Field K] [Field L] {H : GVFHeight e K}
  {H' : GVFHeight e L} {φ : K →+* L}

/-- If the entries of the matrix `C'` belong to the smaller field, then it gives a basis over this
field. -/
theorem exists_colSum_le_of_mem_range
    (hφ : ∀ {n : ℕ} (x : Fin n → K), H'.toFun (φ ∘ x) = H.toFun x) {m r : ℕ}
    {Y : Matrix (Fin m) (Fin r) K} {C' : Matrix (Fin r) (Fin r) L} {c : ℝ} (hC' : C'.det ≠ 0)
    (hle : H'.colSum (Y.map φ * C') ≤ H'.plucker (Y.map φ) + c) (hr : ∀ i j, ∃ x, φ x = C' i j) :
    ∃ C : Matrix (Fin r) (Fin r) K, C.det ≠ 0 ∧ H.colSum (Y * C) ≤ H.plucker Y + c := by
  choose C hC using hr
  have h1 : (Matrix.of C).map φ = C' := Matrix.ext hC
  refine ⟨Matrix.of C, fun h0 => hC' ?_, ?_⟩
  · rw [← h1, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  · rw [← h1, ← Matrix.map_mul, GVFHeight.plucker_map hφ] at hle
    refine le_trans (le_of_eq ?_) hle
    exact Finset.sum_congr rfl fun j _ => (GVFHeight.height_comp_ringHom hφ _).symm

theorem linearIndependent_col_map (φ : K →+* L) {ι : Type*} [Finite ι] {r : ℕ}
    {Y : Matrix ι (Fin r) K} (hY : LinearIndependent K Y.col) :
    LinearIndependent L (Y.map φ).col := by
  rw [linearIndependent_col_iff] at hY ⊢
  rw [minors_map]
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hY
  exact Function.ne_iff.2 ⟨g, (map_ne_zero _).2 hg⟩

end Bases

namespace System

variable {e : ℝ} {S : System.{w} e}

theorem rho_comap (T : Subfield S.L) : (S.H.comap T.subtype).rho = S.H.rho :=
  (GVFHeight.rho_eq_of_ringHom _ (f := T.subtype) fun _ => rfl).symm

/-- Every countable set of elements of a closed system with small bases is contained in a countable
closed subsystem with small bases. -/
theorem exists_countable_hasSmallBases (hS : S.IsClosed) (hM : S.HasSmallBases) {A : Set S.L}
    (hA : A.Countable) : ∃ (T : Subfield S.L) (hT : ∀ σ, ∀ c ∈ T, S.shift σ c ∈ T),
      Countable T ∧ A ⊆ T ∧ (S.restrict T hT).IsClosed ∧ (S.restrict T hT).HasSmallBases := by
  classical
  -- a choice of small bases
  have hex (F : Finset ℚ) (r m : ℕ) (Y : Matrix (Fin m) (Fin r) (S.supp F)) (k : ℕ) :
      ∃ C : Matrix (Fin r) (Fin r) (S.supp F), 1 ≤ r → LinearIndependent (S.supp F) Y.col →
        C.det ≠ 0 ∧ (S.H.comap (S.supp F).subtype).colSum (Y * C) ≤
          (S.H.comap (S.supp F).subtype).plucker Y +
            (S.H.rho * r * Real.log r + 1 / ((k : ℝ) + 1)) := by
    by_cases h : 1 ≤ r ∧ LinearIndependent (S.supp F) Y.col
    · obtain ⟨C, h1, h2⟩ := hM F r h.1 m Y h.2 (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨C, fun _ _ => ⟨h1, h2.trans_eq (add_assoc _ _ _)⟩⟩
    · exact ⟨0, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose G hG using hex
  let Op : Type := Finset ℚ × ℕ × (Σ r : ℕ, Fin r × Fin r) × ℕ
  let f (o : Op) (y : Fin o.2.1 × Fin o.2.2.1.1 → S.L) : S.L :=
    if h : ∀ p, y p ∈ S.supp o.1 then
      (G o.1 o.2.2.1.1 o.2.1 (Matrix.of fun i j => ⟨y (i, j), h (i, j)⟩) o.2.2.2
        o.2.2.1.2.1 o.2.2.1.2.2 : S.L)
    else 0
  obtain ⟨T, hT, hTc, hAT, hcl, hop⟩ := exists_countable hS
    (ι := fun o : Op => Fin o.2.1 × Fin o.2.2.1.1) f hA
  refine ⟨T, hT, hTc, hAT, hcl, fun F r hr m Y hY ε hε => ?_⟩
  let φ : (S.restrict T hT).supp F →+* S.supp F :=
    (T.subtype.comp ((S.restrict T hT).supp F).subtype).codRestrict (S.supp F) fun c => c.2
  have hφ {n : ℕ} (x : Fin n → (S.restrict T hT).supp F) :
      (S.H.comap (S.supp F).subtype).toFun (φ ∘ x) =
        ((S.restrict T hT).H.comap ((S.restrict T hT).supp F).subtype).toFun x := rfl
  have hρ : (S.restrict T hT).H.rho = S.H.rho := rho_comap T
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨h1, h2⟩ := hG F r m (Y.map φ) k hr (linearIndependent_col_map φ hY)
  obtain ⟨C, hC, hle⟩ := exists_colSum_le_of_mem_range hφ h1 h2 fun i j => by
    have h3 := hop (F, m, ⟨r, i, j⟩, k) (fun p => T.subtype (Y p.1 p.2).1)
      fun p => Subtype.property (p := fun c : S.L => c ∈ T) (Y p.1 p.2).1
    have h4 : ∀ p : Fin m × Fin r, T.subtype (Y p.1 p.2).1 ∈ S.supp F := fun p => (Y p.1 p.2).2
    have h5 : f (F, m, ⟨r, i, j⟩, k) (fun p => T.subtype (Y p.1 p.2).1) =
        (G F r m (Y.map φ) k i j : S.L) := by
      simp only [f]
      rw [dite_eq_left h4]
      rfl
    rw [h5] at h3
    exact ⟨⟨⟨_, h3⟩, (G F r m (Y.map φ) k i j).2⟩, rfl⟩
  refine ⟨C, hC, hle.trans ?_⟩
  rw [hρ]
  linarith

/-! ### The fields of elements with given positions -/

variable {a b : ℚ}

/-- The field of the elements with support in `J` and outside of an interval is a model of the model
companion, if the fields `S F` are closed and have small bases. -/
theorem models_sector (he : 0 ≤ e) (hS : S.IsClosed) (hM : S.HasSmallBases)
    (hpos : ∃ c ∈ S.supp ∅, 0 < S.H.ht c) (J : Finset ℚ) :
    Models (S.H.comap (S.sector a b J).subtype).toStr (axB e) := by
  refine (models_axB_iff_defectLE he).2 ⟨isAlgClosed_sector hS J, ?_, fun r hr => ?_⟩
  · obtain ⟨c, hc, hc'⟩ := hpos
    have h1 : c ∈ S.sector a b J :=
      sector_mono (Finset.empty_subset J) (mem_sector_of_mem_supp hc)
    exact ⟨⟨c, h1⟩, by rwa [GVFHeight.comap_ht]⟩
  · rw [rho_comap]
    intro m Y hY ε hε
    obtain ⟨F, hF, hYF⟩ := exists_forall_mem_sector (S := S) (a := a) (b := b) (J := J)
      (c := fun p : Fin m × Fin r => (Y p.1 p.2 : S.L)) Finset.univ fun p _ => (Y p.1 p.2).2
    let φ : S.supp (J ∪ F) →+* S.sector a b J :=
      (S.supp (J ∪ F)).subtype.codRestrict (S.sector a b J) fun c => mem_sector.2 ⟨F, hF, c.2⟩
    have hφ {n : ℕ} (x : Fin n → S.supp (J ∪ F)) :
        (S.H.comap (S.sector a b J).subtype).toFun (φ ∘ x) =
          (S.H.comap (S.supp (J ∪ F)).subtype).toFun x := rfl
    let Y₀ : Matrix (Fin m) (Fin r) (S.supp (J ∪ F)) :=
      Matrix.of fun i j => ⟨Y i j, hYF (i, j) (Finset.mem_univ _)⟩
    have hY₀ : Y₀.map φ = Y := rfl
    have hY₀' : LinearIndependent (S.supp (J ∪ F)) Y₀.col := by
      rw [linearIndependent_col_iff] at hY ⊢
      rw [← hY₀, minors_map] at hY
      intro h0
      refine hY ?_
      rw [h0]
      ext
      simp
    obtain ⟨C, hC, hle⟩ := hM (J ∪ F) r hr m Y₀ hY₀' ε hε
    refine ⟨C.map φ, ?_, ?_⟩
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero φ).2 hC
    · rw [← hY₀, ← Matrix.map_mul, GVFHeight.plucker_map hφ]
      refine le_trans (le_of_eq ?_) hle
      exact Finset.sum_congr rfl fun j _ => GVFHeight.height_comp_ringHom hφ _

end System

end P0160
