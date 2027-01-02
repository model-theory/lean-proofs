module

public import Formalized.P0096.Additivity.ArcTensor
public import Formalized.P0096.Additivity.SlopeNormalize
public import Formalized.P0096.Additivity.ArcHeight
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Arc.EffectivityTheorem
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Arc.DeterminantBound

/-! # Applying the arc criterion with empty boundary -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Vojta.Geometry

namespace P0096.ArcCover

variable {Ω : Type} [Field Ω] [CharZero Ω] {F : Subfield Ω} {S : Finset Ω} {d r : ℕ}
  {t : Fin d → Ω} {δ : Fin d → Ω → Ω}
  {T : MultilinearMap (RingHom.id Ω) (fun _ : Fin r => Derivation F Ω Ω) Ω}

/-- At the prime divisors we use a basis of derivations preserving the entire
valuation ring. At all other places the specified finite test set suffices. -/
theorem exists_adapted_frame (hgen : (⊤ : Subfield Ω) = F ⊔ Subfield.closure S)
    (hC : Coord F ⊤ t δ) (H : Height F S) (h : Bounded F S T) (v : Places F) :
    ∃ (y : Fin d → Ω) (D : Fin d → Ω → Ω) (hY : Coord F ⊤ y D) (hy : ∀ i, y i ≠ 0),
      (∀ i, y i ∈ v.val ∧ (y i)⁻¹ ∈ v.val) ∧
      (IsPrimeDiv F ⊤ d v.val.toSubring → ∀ i x, x ∈ v.val → logDerivBasis hY hy i x ∈ v.val) ∧
      ∀ j : Fin r → Fin d, H.pivot v * T (fun l => logDerivBasis hY hy (j l)) ∈ v.val := by
  obtain ⟨s,hs,hb⟩ := h v
  obtain ⟨y,D,hY,hy,he,hp⟩ := exists_local_frame hC ⟨S,hgen⟩ v.val v.property s hs
  refine ⟨y,D,hY,fun i => (hy i).1,fun i => (hy i).2,?_,?_⟩
  · intro hv i x hx
    rw [logDerivBasis_apply]
    exact mul_mem (hy i).2.1 (hp hv i x hx)
  intro j
  refine (hb _ ?_).2 (H.pivot v) (H.mem v)
  intro l x hx
  rw [logDerivBasis_apply]
  exact mul_mem (hy _).2.1 (he _ _ hx)

omit [CharZero Ω] in
theorem adjoin_generators (hgen : (⊤ : Subfield Ω) = F ⊔ Subfield.closure S) :
    IntermediateField.adjoin F (Set.range fun i : S => (i : Ω)) = ⊤ := by
  have hS : Set.range (fun i : S => (i : Ω)) = (S : Set Ω) := by ext; simp
  rw [hS]
  rw [sup_closure_eq] at hgen
  exact top_unique fun x _ => show x ∈ (IntermediateField.adjoin F (S : Set Ω)).toSubfield from
    hgen ▸ (show x ∈ (⊤ : Subfield Ω) from trivial)

/-- A nonzero tensor bounded by homogeneous coordinates gives a positive
power of the canonical divisor dominating their height. -/
theorem slope_of_tensor (h1 : 1 ∈ S) (hgen : (⊤ : Subfield Ω) = F ⊔ Subfield.closure S)
    (hC : Coord F ⊤ t δ) (H : Height F S) (hT : T ≠ 0) (hb : Bounded F S T) :
    ∃ (m : ℕ) (c : Ω), 0 < m ∧ c ≠ 0 ∧ ∀ v : Places F,
      IsPrimeDiv F ⊤ d v.val.toSubring → ∃ y : Fin d → Ω,
        (∀ i, y i ∈ v.val) ∧ jac δ y ≠ 0 ∧
          (H.pivot v / jac δ y ^ (r+1)) ^ m * c ∈ v.val := by
  classical
  choose y D hY hy hu hg ht using exists_adapted_frame hgen hC H hb
  let p : Places F → S := fun v => ⟨H.pivot v, H.mem v⟩
  let A : Arc.Data F Ω (↥S) (Places F) :=
    { x := fun i => i.val
      one := ⟨1,h1⟩
      x_one := rfl
      gen := adjoin_generators hgen
      B := Set.univ
      good := fun v => IsPrimeDiv F ⊤ d v.val.toSubring
      O := fun v => v.val
      base_mem := fun v a => v.property _ a.property
      cover := fun O ho => ⟨⟨O,fun x hx => ho ⟨x,hx⟩⟩, rfl⟩
      p := p
      xp_ne := H.ne
      xp_pivot := fun v i => H.dvd v i i.property
      q := p
      q_mem := fun _ => trivial
      xq_ne := H.ne
      xq_pivot := fun v i _ => H.dvd v i i.property
      r := d
      e := fun v => logDerivBasis (hY v) (hy v)
      y := y
      y_ne := hy
      y_mem := fun v i => (hu v i).1
      y_inv_mem := fun v i _ => (hu v i).2
      dlog_y := fun v => dlog_y (hY v) (hy v)
      good_mem := hg
      good_boundary := by
        intro v _ i
        change logDerivBasis (hY v) (hy v) i (H.pivot v / H.pivot v) /
          (H.pivot v / H.pivot v) ∈ v.val
        rw [div_self (H.ne v), div_one, Derivation.map_one_eq_zero]
        exact zero_mem _
      h := fun v => (H.pivot v)⁻¹
      h_ne := fun v => inv_ne_zero (H.ne v)
      big := fun hs => H.big hs
      d := r
      t := T
      t_ne := hT
      N := 1
      t_cost := by
        intro v i
        rw [pow_one,inv_inv]
        exact ht v i }
  obtain ⟨m,c,hm,hc,h⟩ := Arc.arc InvariantTheory.tensorPrinciple
    Arc.HeightFiltration.cheapDeterminant A (r+1) (by change r < 1*(r+1); omega) (derivBasis hC)
  refine ⟨m,c,hm,hc,fun v hv => ⟨y v,fun i => (hu v i).1,(hY v).jac_ne_zero hC,?_⟩⟩
  exact slope_normalize hC (hY v) (hy v) (fun i => (hu v i).2) (h v hv)

end P0096.ArcCover
