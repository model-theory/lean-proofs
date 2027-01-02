module

public import Formalized.P0160.TensorEstimate
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# A lower bound with a constant depending on finitely many coefficients

The vectors are independent over the whole field `D`. For the coefficient matrix we fix a
finitely generated subfield of `D` before choosing the constant. If an intermediate field
over this smaller field is linearly disjoint from `D`, the usual lower bound holds on it.
-/

@[expose] public section

open P0102 P0102.GVFHeight Function

universe w w' w''

namespace P0160

variable {e : ℝ} {D : Type w} {U : Type w'} [Field D] [Field U] {j : D →+* U}
  {H : GVFHeight e U} {C : ℝ}

/-- The lower bound for matrices with entries in a given subfield. -/
def EstimateAt (j : D →+* U) (H : GVFHeight e U) (K : Subfield D) (C : ℝ) : Prop :=
  ∀ (n m : ℕ) (Y : Matrix (Fin m) (Fin (n + 1)) D) (u : Fin (n + 1) → U),
    (∀ i k, Y i k ∈ K) → LinearIndependent D Y.col →
    (∀ c : Fin (n + 1) → D, ∑ i, j (c i) * u i = 0 → c = 0) →
      n * H.plucker (Y.map j) ≤ (n + 1) * H.height (rowDet u (Y.map j)) +
        C * ((n + 1) * Real.log (n + 1))

/-- Once the coefficient field is fixed, one constant works for every matrix size. -/
def HasLocalEstimate (j : D →+* U) (H : GVFHeight e U) : Prop :=
  ∀ B : Finset D, ∃ C, EstimateAt j H (Subfield.closure (B : Set D)) C

theorem HasEstimate.localize (h : HasEstimate j H C) : HasLocalEstimate j H :=
  fun _ => ⟨C, fun n m Y u _ => h n m Y u⟩

theorem HasLocalEstimate.comp_surjective (h : HasLocalEstimate j H) {D' : Type w''} [Field D']
    {φ : D' →+* D} (hφ : Surjective φ) : HasLocalEstimate (j.comp φ) H := by
  classical
  intro B
  obtain ⟨C, hC⟩ := h (B.image φ)
  have hB : Subfield.closure (B : Set D') ≤
      (Subfield.closure (B.image φ : Set D)).comap φ :=
    Subfield.closure_le.2 fun _ hx => Subfield.subset_closure (Finset.mem_image_of_mem φ hx)
  refine ⟨C, fun n m Y u hY hi hu => hC n m (Y.map φ) u (fun i k => hB (hY i k))
    (linearIndependent_col_iff.2 (minors_map_ne_zero φ (linearIndependent_col_iff.1 hi))) ?_⟩
  intro c hc
  choose c' hc' using fun i => hφ (c i)
  have h1 := hu c' (by simpa [hc'] using hc)
  funext i
  rw [← hc', h1, Pi.zero_apply, map_zero, Pi.zero_apply]

theorem comap_plucker_eq {F : Type*} [Field F] (f : F →+* U) (H : GVFHeight e U)
    {n m : ℕ} (Y : Matrix (Fin m) (Fin (n + 1)) F) :
    (H.comap f).plucker Y = H.plucker (Y.map f) := by
  rw [plucker, plucker, minors_map, comap_height]

theorem comap_rowDet_eq {F : Type*} [Field F] (f : F →+* U) (H : GVFHeight e U)
    {n m : ℕ} (u : Fin (n + 1) → F) (Y : Matrix (Fin m) (Fin (n + 1)) F) :
    (H.comap f).height (rowDet u Y) = H.height (rowDet (f ∘ u) (Y.map f)) := by
  rw [comap_height, funext (rowDet_map f u Y)]
  rfl

variable [Algebra D U] {K : Subfield D} {E : IntermediateField K U}

/-- The hypothesis on `E` says that independence of finite tuples in `E` is preserved upon
extending the scalars from `K` to `D`. -/
theorem EstimateAt.restrict (h : EstimateAt (algebraMap D U) H K C)
    (hE : ∀ (n : ℕ) (f : Fin n → E), LinearIndependent K f →
      LinearIndependent D (fun i => (f i : U))) :
    HasEstimate (algebraMap K E) (H.comap E.val.toRingHom) C := by
  intro n m Y u hY hu
  have hi : LinearIndependent K u := Fintype.linearIndependent_iff.2 fun c hc =>
    congrFun (hu c (by simpa only [Algebra.smul_def] using hc))
  have hi' := hE _ _ hi
  have h1 := h n m (Y.map K.subtype) (fun i => (u i : U)) (fun i k => (Y i k).2)
    (linearIndependent_col_iff.2 (minors_map_ne_zero K.subtype (linearIndependent_col_iff.1 hY)))
    (fun c hc => funext (Fintype.linearIndependent_iff.1 hi' c
      (by simpa only [Algebra.smul_def] using hc)))
  change n * (H.comap E.val.toRingHom).plucker (Y.map (algebraMap K E)) ≤
    (n + 1) * (H.comap E.val.toRingHom).height (rowDet u (Y.map (algebraMap K E))) + _
  rw [comap_plucker_eq, comap_rowDet_eq]
  exact h1

end P0160
