module

public import Formalized.P0160.Amalgam
public import Formalized.P0160.CurveFamily
public import Formalized.P0160.CurveSpecialization

/-!
# The copies of points of a curve for all positions

Let `T` be an algebraically closed field of elements with the position `0`, and let `X` be a generic
point of a plane curve over `T`, with the position `0` (`P0160.System.GenericPoint`). Let `Ω` be a
common algebraically closed field for all positions (`P0160.System.Amalgam`), and let `P r` be
finitely many points of the curve over `Ω` that are not defined over `T`. Then the images of these
points for all positions form a family as in `P0160.System.CurveFamily`
(`P0160.System.GenericPoint.exists_curveFamily`).
-/

@[expose] public section

open MvPolynomial P0102 Function

universe w

namespace P0160.System

variable {e : ℝ} {S : System.{w} e} {a b : ℚ} {T : Subfield S.L}

/-- A generic point of a plane curve over `T`, with the position `0`. -/
structure GenericPoint (S : System.{w} e) (a b : ℚ) (T : Subfield S.L) where
  /-- The coordinates. -/
  x : Fin 2 → S.L
  x_mem : ∀ k, x k ∈ S.sector a b {0}
  x_notMem : x 0 ∉ T
  /-- The equation of the curve. -/
  G : MvPolynomial (Fin 2) T
  monic : ((Polynomial.Bivariate.equivMvPolynomial T).symm G).Monic
  /-- The degree of the equation in the second variable. -/
  D : ℕ
  natDegree_eq : ((Polynomial.Bivariate.equivMvPolynomial T).symm G).natDegree = D
  aeval_eq : aeval x G = 0
  aeval_pderiv : aeval x (pderiv 1 G) ≠ 0
  linearIndependent : LinearIndependent T fun ν : ℕ × Fin D => x 0 ^ ν.1 * x 1 ^ (ν.2 : ℕ)

namespace Amalgam

variable (𝔄 : Amalgam S a b T)

/-- The constants. -/
noncomputable def const : T →+* 𝔄.Ω :=
  𝔄.ι.comp { toFun := fun c => ⟨fun _ => (c : S.L), const_mem_rep c.2⟩, map_one' := rfl,
             map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem θ_const (p : Pos a b) (c : T) : 𝔄.θ p (𝔄.const c) = c :=
  𝔄.θ_ι p _

theorem θ_comp_const (p : Pos a b) : (𝔄.θ p).comp 𝔄.const = T.subtype :=
  RingHom.ext (𝔄.θ_const p)

/-- The images of elements that are not constant are transcendental over the field of the
position `0`. -/
theorem transcendental_θ (hS : S.IsClosed) (hK : S.sector a b ∅ ≤ T) (hT : T ≤ S.sector a b {0})
    [IsAlgClosed T] {c : 𝔄.Ω} (hc : c ∉ Set.range 𝔄.const) (p : Pos a b) :
    Transcendental (S.sector a b {0}) (𝔄.θ p c) := by
  intro h
  have := isAlgClosed_sector (a := a) (b := b) hS {0}
  have h1 := mem_of_mem_acomp hK hT (mem_of_isAlgebraic h) (𝔄.θ_mem p c)
  exact hc ⟨⟨_, h1⟩, (𝔄.θ p).injective (𝔄.θ_const p _)⟩

/-- The images of an element for all positions have a common support outside of the interval. -/
theorem exists_support (hS : S.IsClosed) (h0 : a < 0 ∧ 0 < b) (hT : T ≤ S.sector a b {0})
    (c : 𝔄.Ω) : ∃ F : Finset ℚ, IsOuter a b F ∧
      ∀ p : Pos a b, 𝔄.θ p c ∈ S.supp (insert 0 (insert p.1 F)) := by
  obtain ⟨base, hbase, hbase'⟩ := exists_base h0
  have key (p₀ : Pos a b) : ∃ F : Finset ℚ, IsOuter a b F ∧
      ∀ p : Pos a b, SameSide a b p₀ p → 𝔄.θ p c ∈ S.supp (insert 0 (insert p.1 F)) := by
    obtain ⟨F, hF, h1⟩ := acomp_le_sector hS hT _ (𝔄.θ_mem p₀ c)
    refine ⟨F, hF, fun p hp => ?_⟩
    obtain ⟨ρ, hρ, hρ0, hρp⟩ := hp.exists_shift_zero h0
    rw [← 𝔄.shift_θ hρ hρ0 hρp]
    refine mem_supp_of_subset (fun f hf => ?_) (S.shift_mem_supp ρ h1)
    obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hf
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
    rcases hg with (rfl | rfl) | hg
    · exact .inl hρ0
    · exact .inr (.inl hρp)
    · refine .inr (.inr ?_)
      rwa [show ρ.toEmbedding g = g from hρ g (hF g hg)]
  let p₁ : Pos a b := ⟨b / 2, ⟨by linarith, by linarith⟩, by linarith [h0.2]⟩
  let p₂ : Pos a b := ⟨a / 2, ⟨by linarith, by linarith⟩, by linarith [h0.1]⟩
  obtain ⟨F, hF, h1⟩ := key p₁
  obtain ⟨F', hF', h2⟩ := key p₂
  refine ⟨F ∪ F', hF.union hF', fun p => ?_⟩
  rcases p.2.2.lt_or_gt with h | h
  · refine mem_supp_of_subset ?_ (h2 p (.inl ⟨p₂.2.1.1, by change a / 2 < 0; linarith, p.2.1.1, h⟩))
    exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ Finset.subset_union_right)
  · refine mem_supp_of_subset ?_ (h1 p (.inr ⟨by change 0 < b / 2; linarith, p₁.2.1.2, h, p.2.1.2⟩))
    exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ Finset.subset_union_left)

end Amalgam

namespace GenericPoint

variable (X : GenericPoint S a b T) (𝔄 : Amalgam S a b T)

/-- The points of the curve over the common field that are not defined over `T`. -/
structure IsPoint (P : Fin 2 → 𝔄.Ω) : Prop where
  eval_eq : eval₂ 𝔄.const P X.G = 0
  notMem : P 0 ∉ Set.range 𝔄.const

variable {X 𝔄}

theorem IsPoint.aeval_θ {P : Fin 2 → 𝔄.Ω} (hP : X.IsPoint 𝔄 P) (p : Pos a b) :
    aeval (fun k => 𝔄.θ p (P k)) X.G = 0 := by
  have h1 := congrArg (𝔄.θ p) hP.eval_eq
  rw [map_zero, ← MvPolynomial.coe_eval₂Hom, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom] at h1
  rw [𝔄.θ_comp_const] at h1
  exact h1

/-- The images of the points are generic points over `T`. -/
theorem IsPoint.linearIndependent_base (hS : S.IsClosed) (hK : S.sector a b ∅ ≤ T)
    (hT : T ≤ S.sector a b {0}) [IsAlgClosed T] {P : Fin 2 → 𝔄.Ω} (hP : X.IsPoint 𝔄 P)
    (p : Pos a b) : LinearIndependent T fun ν : ℕ × Fin X.D =>
      𝔄.θ p (P 0) ^ ν.1 * 𝔄.θ p (P 1) ^ (ν.2 : ℕ) := by
  have h1 : Transcendental T (𝔄.θ p (P 0)) := fun h =>
    𝔄.transcendental_θ hS hK hT hP.notMem p (h.ringHom_of_comp_eq
      (Subfield.inclusion hT) (RingHom.id S.L) (Subfield.inclusion hT).injective rfl)
  exact linearIndependent_of_transcendental_coordinate X.monic X.natDegree_eq X.aeval_eq
    X.linearIndependent (y := fun k => 𝔄.θ p (P k)) (hP.aeval_θ p) h1

/-- The images of the points are generic points over the field of the position `0`. -/
theorem IsPoint.linearIndependent (hS : S.IsClosed) (hK : S.sector a b ∅ ≤ T)
    (hT : T ≤ S.sector a b {0}) [IsAlgClosed T] {P : Fin 2 → 𝔄.Ω} (hP : X.IsPoint 𝔄 P)
    (p : Pos a b) : LinearIndependent (S.sector a b {0}) fun ν : ℕ × Fin X.D =>
      𝔄.θ p (P 0) ^ ν.1 * 𝔄.θ p (P 1) ^ (ν.2 : ℕ) :=
  linearIndependent_extend hT X.monic (x := fun k => 𝔄.θ p (P k)) (hP.aeval_θ p)
    (hP.linearIndependent_base hS hK hT p) (𝔄.transcendental_θ hS hK hT hP.notMem p)

/-- The value of a polynomial over `T` at the image of a point vanishes only if the value at the
generic point vanishes. -/
theorem IsPoint.aeval_eq_zero_iff (hS : S.IsClosed) (hK : S.sector a b ∅ ≤ T)
    (hT : T ≤ S.sector a b {0}) [IsAlgClosed T] {P : Fin 2 → 𝔄.Ω} (hP : X.IsPoint 𝔄 P)
    (p : Pos a b) (Φ : MvPolynomial (Fin 2) T) :
    aeval (fun k => 𝔄.θ p (P k)) Φ = 0 ↔ aeval X.x Φ = 0 := by
  have h1 := aeval_eq_zero_iff_mem_span X.monic X.natDegree_eq (x := fun k => 𝔄.θ p (P k))
    (hP.aeval_θ p) (hP.linearIndependent_base hS hK hT p) Φ
  have h2 := aeval_eq_zero_iff_mem_span X.monic X.natDegree_eq X.aeval_eq X.linearIndependent Φ
  rw [h1, h2]

variable (X) in
/-- **The family of the images of finitely many points.** -/
theorem exists_curveFamily (hS : S.IsClosed) (h0 : a < 0 ∧ 0 < b) (hK : S.sector a b ∅ ≤ T)
    (hT : T ≤ S.sector a b {0}) [IsAlgClosed T] {s : ℕ} {P : Fin s → Fin 2 → 𝔄.Ω}
    (hP : ∀ r, X.IsPoint 𝔄 (P r)) : ∃ Y : CurveFamily S a b (Fin s),
      ∀ (p : Pos a b) r k, Y.pt (p.1, r) k = 𝔄.θ p (P r k) := by
  classical
  choose F hF hFP using fun x : Fin s × Fin 2 => 𝔄.exists_support hS h0 hT (P x.1 x.2)
  let pt (x : ℚ × Fin s) (k : Fin 2) : S.L :=
    if h : (a < x.1 ∧ x.1 < b) ∧ x.1 ≠ 0 then 𝔄.θ ⟨x.1, h⟩ (P x.2 k) else 0
  have hpt (x : ℚ × Fin s) (h : (a < x.1 ∧ x.1 < b) ∧ x.1 ≠ 0) :
      pt x = fun k => 𝔄.θ ⟨x.1, h⟩ (P x.2 k) := funext fun k => dite_eq_left h
  have haeval (y : Fin 2 → S.L) (Φ : MvPolynomial (Fin 2) T) :
      aeval y (map (Subfield.inclusion hT) Φ) = aeval y Φ := by
    rw [aeval_def, aeval_def, eval₂_map]
    rfl
  refine ⟨{ pt := pt, F := Finset.univ.biUnion F, isOuter := fun f hf => ?_, pt_mem := ?_,
            shift_pt := ?_, equation := map (Subfield.inclusion hT) X.G, monic := ?_, D := X.D,
            natDegree_eq := ?_, aeval_equation := ?_, aeval_pderiv := ?_,
            linearIndependent := ?_ }, fun p r k => ?_⟩
  · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.1 hf
    exact hF x f hx
  · intro x hx hx0 k
    rw [hpt x ⟨hx, hx0⟩]
    exact mem_supp_of_subset (Finset.insert_subset_insert _ (Finset.insert_subset_insert _
      (Finset.subset_biUnion_of_mem F (Finset.mem_univ (x.2, k))))) (hFP (x.2, k) ⟨x.1, hx, hx0⟩)
  · intro σ hσF hσ0 x hx hx0 hσx k
    have hσx0 : σ x.1 ≠ 0 := fun h => hx0 (σ.injective (h.trans hσ0.symm))
    rw [hpt x ⟨hx, hx0⟩, hpt (σ x.1, x.2) ⟨hσx, hσx0⟩]
    change S.shift σ (𝔄.θ ⟨x.1, hx, hx0⟩ (P x.2 k)) = 𝔄.θ ⟨σ x.1, hσx, hσx0⟩ (P x.2 k)
    have hside : SameSide a b x.1 (σ x.1) := by
      rcases hx0.lt_or_gt with h | h
      · have h1 := σ.strictMono h
        rw [hσ0] at h1
        exact .inl ⟨hx.1, h, hσx.1, h1⟩
      · have h1 := σ.strictMono h
        rw [hσ0] at h1
        exact .inr ⟨h, hx.2, h1, hσx.2⟩
    obtain ⟨ρ, hρ, hρ0, hρx⟩ := hside.exists_shift_zero h0
    rw [← 𝔄.shift_θ (p := ⟨x.1, hx, hx0⟩) (p' := ⟨σ x.1, hσx, hσx0⟩) hρ hρ0 hρx]
    refine S.shift_congr (hFP (x.2, k) ⟨x.1, hx, hx0⟩) fun f hf => ?_
    rcases Finset.mem_insert.1 hf with rfl | hf
    · rw [hσ0, hρ0]
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · exact hρx.symm
      · rw [hσF f (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ (x.2, k), hf⟩),
          hρ f (hF (x.2, k) f hf)]
  · rw [equivMvPolynomial_symm_map]
    exact X.monic.map _
  · rw [equivMvPolynomial_symm_map, X.monic.natDegree_map]
    exact X.natDegree_eq
  · intro x hx hx0
    rw [hpt x ⟨hx, hx0⟩, haeval]
    exact (hP x.2).aeval_θ _
  · intro x hx hx0
    rw [hpt x ⟨hx, hx0⟩, pderiv_map, haeval]
    exact ((hP x.2).aeval_eq_zero_iff hS hK hT _ _).not.2 X.aeval_pderiv
  · intro x hx hx0
    rw [hpt x ⟨hx, hx0⟩]
    exact (hP x.2).linearIndependent hS hK hT _
  · exact congrFun (hpt (p.1, r) p.2) k

end GenericPoint

end P0160.System
