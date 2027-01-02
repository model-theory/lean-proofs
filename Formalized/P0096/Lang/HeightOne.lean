module

public import Formalized.P0096.Lang.FrameComparison
public import Mathlib.RingTheory.MvPolynomial.Tower
public import PaperLib.AlgebraicGeometry.Divisor.WeilCartier.Hartogs
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
public import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Height-one localizations of normal affine charts

A height-one localization detects poles of regular pluricanonical forms.
The residue-field condition in P0096 follows from the dimension formula over
a field. We use the Krull intersection theorem from PaperLib for the reverse
inclusion.
-/

@[expose] public section
noncomputable section

namespace P0096.RatioCriterion

open MvPolynomial

variable {k K : Type} [Field k] [Field K] [Algebra k K] {d : ℕ}

section AtPrime

variable {A : Subring K} [IsFractionRing A K] (p : Ideal A) [p.IsPrime]

/-- Inside the function field, the local ring at a prime of an affine chart. -/
abbrev chartLocal : Subalgebra A K :=
  (Localization.mapToFractionRing K p.primeCompl (Localization.AtPrime p)
    p.primeCompl_le_nonZeroDivisors).range

theorem mem_chartLocal (x : K) :
    x ∈ chartLocal p ↔ ∃ a b : A, b ∈ p.primeCompl ∧ x = (a : K) / (b : K) := by
  rw [chartLocal, Localization.mem_range_mapToFractionRing_iff]
  simp only [IsFractionRing.mk'_eq_div]
  constructor <;> rintro ⟨a, b, hb, h⟩ <;> exact ⟨a, b, hb, h⟩

theorem inv_mem_chartLocal (b : A) (hb : b ∈ p.primeCompl) : (b : K)⁻¹ ∈ chartLocal p := by
  exact (mem_chartLocal p _).2 ⟨1, b, hb, by simp⟩

theorem chartLocal_localizes : Localizes A (chartLocal p).toSubring := by
  refine ⟨fun x hx ↦ (chartLocal p).algebraMap_mem ⟨x, hx⟩, fun x hx ↦ ?_⟩
  obtain ⟨a, b, hb, hx'⟩ := (mem_chartLocal p x).1 hx
  exact ⟨a, a.property, b, b.property, inv_mem_chartLocal p b hb, hx'⟩

variable [IsIntegrallyClosed A] [IsNoetherianRing A]

/-- The subring at a height-one prime is a valuation subring. -/
def chartVal (hp : p.height = 1) : ValuationSubring K :=
  ValuationSubring.ofSubring (chartLocal p).toSubring (by
    have : IsDiscreteValuationRing (chartLocal p) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hp _
    have hf : IsFractionRing (chartLocal p) K := inferInstance
    intro x
    obtain ⟨a, ha | ha⟩ := (ValuationRing.isFractionRing_iff.mp hf).1 x
    · exact Or.inl (ha.symm ▸ a.2)
    · exact Or.inr (ha.symm ▸ a.2))

end AtPrime

section Residues

variable {A : Subring K} [Algebra k A] [IsScalarTower k A K]
  [IsFractionRing A K] [Algebra.FiniteType k A]
  (c : Coordinates k K d) (p : Ideal A) [p.IsPrime]

include c in
theorem chart_dimension (hp : p.height = 1) :
    (Algebra.trdeg k (A ⧸ p)).toNat + 1 = d := by
  have hdim := p.height_add_ringKrullDim_quotient_of_finiteType k
  rw [hp, TauCeti.ringKrullDim_eq_toNat_trdeg k (A ⧸ p),
    TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing k A K,
    ← c.isTranscendenceBasis.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.toNat_natCast] at hdim
  rw [add_comm]
  norm_cast at hdim

include c in
theorem chart_residues (hp : p.height = 1) :
    ∃ n, n + 1 = d ∧ ∃ w : Fin n → A, ∀ q : MvPolynomial (Fin n) k,
      q ≠ 0 → aeval w q ∈ p.primeCompl := by
  let n := (Algebra.trdeg k (A ⧸ p)).toNat
  obtain ⟨x, hx⟩ := TauCeti.exists_algebraicIndependent_fin
    (Cardinal.natCast_toNat_le (Algebra.trdeg k (A ⧸ p)))
  choose w hw using fun i ↦ Ideal.Quotient.mk_surjective (x i)
  refine ⟨n, chart_dimension c p hp, w, fun q hq hbad ↦ hq ?_⟩
  have hzero := Ideal.Quotient.eq_zero_iff_mem.mpr hbad
  refine algebraicIndependent_iff.1 hx q ?_
  have heq : x = algebraMap A (A ⧸ p) ∘ w := funext fun i ↦ (hw i).symm
  rw [heq, MvPolynomial.aeval_algebraMap_apply]
  exact hzero

end Residues

section Prime

variable {A : Subring K} [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A]
  (p : Ideal A) [p.IsPrime]

theorem chartVal_ne_top (hp : p.height = 1) : chartVal p hp ≠ ⊤ := by
  intro htop
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p.ne_bot_of_height_eq_one hp)
  have h : (a : K)⁻¹ ∈ chartVal p hp := htop ▸ by trivial
  have hn : (a : K) ≠ 0 := fun hz ↦ ha0 (Subtype.ext hz)
  have hu : IsUnit (algebraMap A (chartLocal p) a) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨_, h⟩, Subtype.ext ?_⟩
    exact mul_inv_cancel₀ hn
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (chartLocal p) p a).1 hu ha

variable [Algebra k A] [IsScalarTower k A K] [Algebra.FiniteType k A]

/-- The discrete valuation of a height-one prime is a prime divisor in
the precise sense used by `P0096.Coordinates.IsRegular`. -/
theorem chartVal_prime (c : Coordinates k K d) (hp : p.height = 1) :
    IsPrimeDivisor k d (chartVal p hp) := by
  refine ⟨fun a ↦ ?_, chartVal_ne_top p hp, ?_⟩
  · rw [IsScalarTower.algebraMap_apply k A K]
    exact (chartLocal p).algebraMap_mem _
  obtain ⟨n, hn, w, hw⟩ := chart_residues c p hp
  refine ⟨n, algebraMap A K ∘ w, hn, fun q hq ↦ ?_⟩
  rw [MvPolynomial.aeval_algebraMap_apply, valuation_eq_one_iff]
  have hnz : aeval w q ≠ 0 := by
    intro heq
    exact hw q hq (heq ▸ p.zero_mem)
  exact ⟨(chartLocal p).algebraMap_mem _, fun hz ↦ hnz (Subtype.ext hz),
    inv_mem_chartLocal p _ (hw q hq)⟩

end Prime

section Hartogs

variable {A : Subring K} [Algebra k A] [IsScalarTower k A K]
  [IsFractionRing A K] [Algebra.FiniteType k A] [IsIntegrallyClosed A]
  [CharZero K]

/-- A regular pluricanonical form is regular on every normal affine chart
carrying a frame. -/
theorem Frame.regular_on_chart (u : Frame k A d) (c : Coordinates k K d)
    {m : ℕ} {g : K} (hg : c.IsRegular m g) : g / c.jacobian u.x ^ m ∈ A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hmem : g / c.jacobian u.x ^ m ∈ (algebraMap A K).range := by
    refine (IsIntegrallyClosed.mem_range_algebraMap_iff_forall_height_eq_one _).2 ?_
    intro p _ hp
    exact u.regular_at_localization c (chartLocal_localizes p) (chartVal_prime p c hp) hg
  obtain ⟨a, ha⟩ := hmem
  exact ha ▸ a.2

end Hartogs

end P0096.RatioCriterion
