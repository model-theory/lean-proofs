module

public import Formalized.P0096.Additivity.Frames
public import Formalized.P0096.GeneralType.Algebraic

/-!
# Finite algebraic steps in towers of subfields

For F ≤ M ≤ E one can lower a finite field of constants from M to F,
or extend the function field from M to a finite extension E. Both
operations preserve general type in characteristic zero.
-/

@[expose] public section

namespace P0096.Cover

variable {Ω : Type} [Field Ω] {F M E : Subfield Ω}

/-- Compose finite sets of generators for two steps in a tower. -/
theorem fg_trans (hM : ∃ S : Finset Ω, M = F ⊔ Subfield.closure S)
    (hE : ∃ T : Finset Ω, E = M ⊔ Subfield.closure T) :
    ∃ R : Finset Ω, E = F ⊔ Subfield.closure R := by
  classical
  obtain ⟨S, hS⟩ := hM
  obtain ⟨T, hT⟩ := hE
  exact ⟨S ∪ T, by rw [hT, hS, Finset.coe_union, Subfield.closure_union, sup_assoc]⟩

/-- Over algebraic constants, the same coordinates and derivations work over
the smaller field. -/
theorem coord_of_algebraic_base (hFM : F ≤ M) (halg : ∀ x ∈ M, IsAlgebraic F x)
    {d : ℕ} {t : Fin d → Ω} {δ : Fin d → Ω → Ω} (hC : Coord M E t δ) :
    Coord F E t δ := by
  refine ⟨hFM.trans hC.le, hC.mem, ?_, fun i ↦ (hC.der i).mono hFM le_rfl, hC.maps, hC.dual⟩
  let K := F ⊔ Subfield.closure (Set.range t)
  have hK : ∀ y ∈ K ⊔ Subfield.closure (M : Set Ω), IsAlgebraic K y :=
    fun _ hy ↦ isAlgebraic_sup_closure (fun z hz ↦ isAlgebraic_mono le_sup_left (halg z hz)) hy
  intro x hx
  refine isAlgebraic_trans le_sup_left hK (isAlgebraic_mono ?_ (hC.alg x hx))
  rw [Subfield.closure_eq]
  exact sup_le le_sup_right (le_sup_right.trans le_sup_left)

/-- Every prime divisor over F is a prime divisor over the algebraic
intermediate field M. Regularity therefore descends with the same coefficient. -/
theorem regForm_of_algebraic_base (hFM : F ≤ M) (hME : M ≤ E)
    (halg : ∀ x ∈ M, IsAlgebraic F x) {d : ℕ} {δ : Fin d → Ω → Ω} {m : ℕ} {g : Ω}
    (hg : RegForm M E δ m g) : RegForm F E δ m g := by
  refine ⟨hg.1, fun V hV ↦ hg.2 V ?_⟩
  have hMV : ∀ x ∈ M, x ∈ V := fun x hx ↦
    hV.val.mem_of_isIntegral (B := F.toSubring) hV.const (hME hx) (halg x hx).isIntegral
  obtain ⟨n, hn, w, hw⟩ := hV.res
  exact ⟨hV.val, hMV, hV.ne, n, hn, w, resInd_of_isAlgebraic hV.val hFM halg hMV hw⟩

variable [CharZero Ω]

/-- Lower the constant field across a finite algebraic extension. -/
theorem isGeneralType_of_finite_base (hFM : F ≤ M) (hME : M ≤ E)
    (halg : ∀ x ∈ M, IsAlgebraic F x) (hfg : ∃ S : Finset Ω, M = F ⊔ Subfield.closure S)
    (hG : IsGeneralType M E) : IsGeneralType F E := by
  obtain ⟨_, _, _, _, _, hC, hm, hg0, hg, hgt⟩ := exists_frame hG
  exact isGeneralType_of_frame (fg_trans hfg hG.1) (coord_of_algebraic_base hFM halg hC)
    hm hg0 (regForm_of_algebraic_base hFM hME halg hg)
    (fun i ↦ regForm_of_algebraic_base hFM hME halg (hgt i))

end P0096.Cover
