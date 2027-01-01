module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Means

A *mean* on a set `X` is a finitely additive probability measure on the family of all subsets of
`X`. We describe it by the integral that it defines, that is, by a positive linear functional on the
space of bounded real functions on `X` with the value `1` at the constant function `1`. For
convenience, the functional is extended to a linear functional on the space of all real functions
on `X`; its values at unbounded functions have no meaning.

Means are easier to handle than measures, since all bounded functions can be integrated. We need the
following constructions.

* `P0140.Mean.map Q h`: the image of a probability measure `Q` under a function `h` with finitely
  many values.
* `P0140.Mean.exists_tendsto`: a limit of means along an ultrafilter.
* `P0140.Mean.pow m n`: the `n`-th power of `m`, a mean on `Xⁿ`. It is an iterated integral, in
  which the first variable is integrated first. The order matters: the theorem of Fubini does not
  hold for means.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace P0140

/-- A mean on `X`: a finitely additive probability measure, described by its integral. -/
structure Mean (X : Type*) where
  /-- The integral. Its values are meaningful for bounded functions only. -/
  toLinearMap : (X → ℝ) →ₗ[ℝ] ℝ
  nonneg' : ∀ F : X → ℝ, (∃ C, ∀ x, F x ≤ C) → (∀ x, 0 ≤ F x) → 0 ≤ toLinearMap F
  one' : toLinearMap 1 = 1

namespace Mean

variable {X : Type*}

instance : FunLike (Mean X) (X → ℝ) ℝ where
  coe m := m.toLinearMap
  coe_injective := by
    rintro ⟨a, _, _⟩ ⟨b, _, _⟩ h
    congr
    exact DFunLike.coe_injective h

instance : LinearMapClass (Mean X) ℝ (X → ℝ) ℝ where
  map_add m := m.toLinearMap.map_add
  map_smulₛₗ m := m.toLinearMap.map_smul

variable (m : Mean X) {F G : X → ℝ} {C D : ℝ}

@[simp]
theorem map_const (c : ℝ) : m (fun _ => c) = c := by
  have : (fun _ => c : X → ℝ) = c • 1 := by ext; simp
  rw [this, map_smul]
  exact (congrArg _ m.one').trans (by simp)

theorem map_fun_add : m (fun x => F x + G x) = m F + m G := map_add m F G

theorem map_fun_sub : m (fun x => F x - G x) = m F - m G := map_sub m F G

theorem map_const_mul (c : ℝ) : m (fun x => c * F x) = c * m F := map_smul m c F

theorem map_fun_sum {ι : Type*} (s : Finset ι) (F : ι → X → ℝ) :
    m (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, m (F i) := by
  rw [← map_sum]
  congr 1
  ext x
  simp

theorem mono (hF : ∀ x, |F x| ≤ C) (hG : ∀ x, |G x| ≤ D) (h : ∀ x, F x ≤ G x) : m F ≤ m G := by
  rw [← sub_nonneg, ← map_sub]
  refine m.nonneg' _ ⟨D + C, fun x => ?_⟩ fun x => sub_nonneg.2 (h x)
  change G x - F x ≤ D + C
  linarith [(abs_le.1 (hF x)).1, (abs_le.1 (hG x)).2]

theorem abs_map_le (h : ∀ x, |F x| ≤ C) : |m F| ≤ C := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · have h1 : (1 : X → ℝ) = 0 := Subsingleton.elim _ _
    have h2 := m.one'
    rw [h1, _root_.map_zero] at h2
    exact absurd h2 zero_ne_one
  · have hC : 0 ≤ C := (abs_nonneg _).trans (h x)
    have hC' : ∀ x : X, |(fun _ => C) x| ≤ C := fun _ => (abs_of_nonneg hC).le
    have hC'' : ∀ x : X, |(fun _ => -C) x| ≤ C := fun _ => by simp [abs_of_nonneg hC]
    refine abs_le.2 ⟨?_, ?_⟩
    · simpa using m.mono hC'' h fun x => (abs_le.1 (h x)).1
    · simpa using m.mono h hC' fun x => (abs_le.1 (h x)).2

theorem nonneg (h : ∀ x, 0 ≤ F x) (hF : ∀ x, |F x| ≤ C) : 0 ≤ m F :=
  m.nonneg' F ⟨C, fun x => (le_abs_self _).trans (hF x)⟩ h

theorem abs_map_le_map (h : ∀ x, |F x| ≤ G x) (hG : ∀ x, |G x| ≤ D) : |m F| ≤ m G := by
  have hF : ∀ x, |F x| ≤ D := fun x => (h x).trans ((le_abs_self _).trans (hG x))
  refine abs_le.2 ⟨?_, m.mono hF hG fun x => (abs_le.1 (h x)).2⟩
  have h1 := m.mono (F := fun x => -1 * F x) (fun x => by simpa using hF x) hG fun x => by
    linarith [(abs_le.1 (h x)).1]
  rw [map_const_mul] at h1
  linarith

/-- The mean that is concentrated at one point. -/
def dirac (x : X) : Mean X where
  toLinearMap := LinearMap.proj x
  nonneg' _ _ h := h x
  one' := rfl

@[simp]
theorem dirac_apply (x : X) : dirac x F = F x := rfl

/-- The image of a probability measure under a function with finitely many values. -/
noncomputable def map {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (h : SimpleFunc Ω X) : Mean X where
  toLinearMap :=
    { toFun F := ∫ ω, F (h ω) ∂Q
      map_add' F G := integral_add (h.map F).integrable_of_isFiniteMeasure
        (h.map G).integrable_of_isFiniteMeasure
      map_smul' c F := integral_const_mul c _ }
  nonneg' F _ hF := integral_nonneg fun ω => hF (h ω)
  one' := by simp

theorem map_apply {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (h : SimpleFunc Ω X) : map Q h F = ∫ ω, F (h ω) ∂Q := rfl

/-- The limit of a family of means along an ultrafilter. -/
theorem exists_tendsto {I : Type*} (V : Ultrafilter I) (m : I → Mean X) :
    ∃ M : Mean X, ∀ F : X → ℝ, (∃ C, ∀ x, |F x| ≤ C) →
      Tendsto (fun i => m i F) V (𝓝 (M F)) := by
  -- the limit on the space of bounded functions
  let B : Submodule ℝ (X → ℝ) :=
    { carrier := {F | ∃ C, ∀ x, |F x| ≤ C}
      add_mem' := by
        rintro F G ⟨C, hC⟩ ⟨D, hD⟩
        exact ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
      zero_mem' := ⟨0, fun x => by simp⟩
      smul_mem' := by
        rintro c F ⟨C, hC⟩
        exact ⟨|c| * C, fun x => by
          simpa [abs_mul] using mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩ }
  have h : ∀ F : B, ∃ r, Tendsto (fun i => m i F) V (𝓝 r) := by
    rintro ⟨F, C, hC⟩
    obtain ⟨r, -, hr⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
      (V.map fun i => m i F) (tendsto_principal.2 (Eventually.of_forall fun i =>
        abs_le.1 ((m i).abs_map_le hC)))
    exact ⟨r, hr⟩
  choose ℓ hℓ using h
  let ℓ' : B →ₗ[ℝ] ℝ :=
    { toFun := ℓ
      map_add' F G := tendsto_nhds_unique (hℓ (F + G))
        (((hℓ F).add (hℓ G)).congr fun i => (map_add (m i) (F : X → ℝ) G).symm)
      map_smul' c F := tendsto_nhds_unique (hℓ (c • F))
        (((hℓ F).const_mul c).congr fun i => (map_smul (m i) c (F : X → ℝ)).symm) }
  obtain ⟨M, hM⟩ := ℓ'.exists_extend
  have hM' : ∀ F : X → ℝ, (∃ C, ∀ x, |F x| ≤ C) → Tendsto (fun i => m i F) V (𝓝 (M F)) := by
    intro F hF
    have := hℓ ⟨F, hF⟩
    rwa [show ℓ ⟨F, hF⟩ = M F from (LinearMap.congr_fun hM ⟨F, hF⟩).symm] at this
  refine ⟨⟨M, ?_, ?_⟩, hM'⟩
  · rintro F ⟨C, hC⟩ hF
    refine ge_of_tendsto' (hM' F ⟨C, fun x => ?_⟩) fun i => (m i).nonneg' F ⟨C, hC⟩ hF
    rw [abs_of_nonneg (hF x)]
    exact hC x
  · exact tendsto_nhds_unique (hM' 1 ⟨1, fun x => by simp⟩)
      (tendsto_const_nhds.congr fun i => (m i).one'.symm)

/-- The product of a mean on `X` and a mean on `Xⁿ`, where the first variable is integrated
first. -/
def cons {n : ℕ} (m : Mean X) (M : Mean (Fin n → X)) : Mean (Fin (n + 1) → X) where
  toLinearMap :=
    { toFun F := M fun c => m fun a => F (Fin.cons a c)
      map_add' F G := by
        rw [← map_add]
        congr 1
        ext c
        exact map_add m _ _
      map_smul' r F := by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext c
        exact map_smul m r _ }
  nonneg' F := by
    rintro ⟨C, hC⟩ hF
    refine M.nonneg' _ ⟨C, fun c => ?_⟩ fun c => m.nonneg' _ ⟨C, fun a => hC _⟩ fun a => hF _
    refine (le_abs_self _).trans (m.abs_map_le fun a => ?_)
    rw [abs_of_nonneg (hF _)]
    exact hC _
  one' := by
    change M (fun _ => m fun _ => 1) = 1
    simp

theorem cons_apply {n : ℕ} (M : Mean (Fin n → X)) (F : (Fin (n + 1) → X) → ℝ) :
    m.cons M F = M fun c => m fun a => F (Fin.cons a c) := rfl

/-- The `n`-th power of a mean, where the first variable is integrated first. -/
def pow (m : Mean X) : ∀ n : ℕ, Mean (Fin n → X)
  | 0 => dirac Fin.elim0
  | n + 1 => m.cons (m.pow n)

theorem pow_zero_apply (F : (Fin 0 → X) → ℝ) : m.pow 0 F = F Fin.elim0 := rfl

theorem pow_succ_apply {n : ℕ} (F : (Fin (n + 1) → X) → ℝ) :
    m.pow (n + 1) F = m.pow n fun c => m fun a => F (Fin.cons a c) := rfl

end Mean

end P0140
