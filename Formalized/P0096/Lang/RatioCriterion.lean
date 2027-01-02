module

public import Formalized.P0096.Bridge

/-!
# The rational-section characterization of general type

This is the function-field side of the comparison with the criterion
`OAI.NumberTheory.Vojta.Geometry.big_iff` in `openai/math`
(Geometry/LineBundle/RationalFunctions, commit d8a83e95f278).
The comparison with sections on smooth models is proved in `CanonicalBundle`.
-/

@[expose] public section

namespace P0096.RatioCriterion

variable {Ω : Type} [Field Ω] {F E : Subfield Ω} {d : ℕ}
  {t : Fin d → Ω} {δ : Fin d → Ω → Ω}

/-- A single nonzero positive-degree form clears any finite list of ratios, after
increasing its degree. Denominators of degree zero cause no problem. -/
theorem clear_finset (hC : Coord F E t δ)
    (heff : ∃ m, 0 < m ∧ ∃ b ≠ (0 : Ω), RegForm F E δ m b)
    (S : Finset Ω) (hS : ∀ x ∈ S, x ∈ formQuot hC) :
    ∃ n, 0 < n ∧ ∃ a ≠ (0 : Ω), RegForm F E δ n a ∧
      ∀ x ∈ S, RegForm F E δ n (a * x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨m, hm, b, hb, hreg⟩ := heff
    exact ⟨m, hm, b, hb, hreg, by simp⟩
  | insert x S _ ih =>
    obtain ⟨n, hn, a, ha, hreg, hall⟩ := ih fun y hy ↦ hS y (Finset.mem_insert_of_mem hy)
    obtain ⟨m, u, v, hu, hv, hv0, hx⟩ := mem_formQuot.1 (hS x (Finset.mem_insert_self _ _))
    refine ⟨n + m, by omega, a * v, mul_ne_zero ha hv0, hreg.mul hC hv, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [hx, mul_assoc, mul_div_cancel₀ _ hv0]
      exact hreg.mul hC hu
    · rw [mul_right_comm]
      exact (hall y hy).mul hC hv

/-- General type guarantees a nonzero regular form in some positive degree,
including the case of transcendence degree zero. -/
theorem exists_regular [CharZero Ω] (hC : Coord F E t δ) (h : IsGeneralType F E) :
    ∃ m, 0 < m ∧ ∃ b ≠ (0 : Ω), RegForm F E δ m b := by
  obtain ⟨m, hm, halg⟩ := h.coord hC
  refine ⟨m, hm, ?_⟩
  cases d with
  | zero =>
    refine ⟨1, one_ne_zero, E.one_mem, fun V hV ↦ ?_⟩
    obtain ⟨n, hn, -⟩ := hV.res
    exact absurd hn (Nat.succ_ne_zero _)
  | succ d =>
    by_contra hnone
    have hle : formField F E δ m ≤ F := by
      refine sup_closure_le.2 ⟨le_rfl, ?_⟩
      rintro _ ⟨g, b, -, hb, hb0, -⟩
      exact (hnone ⟨b, hb0, hb⟩).elim
    exact hC.algebraicIndependent.transcendental 0 (isAlgebraic_mono hle (halg _ (hC.mem 0)))

/-- Function-field analogue of the line-bundle criterion. The algebraicity
on the right concerns quotients of *all* degrees together. -/
theorem isGeneralType_iff [CharZero Ω] (hC : Coord F E t δ)
    (hfg : ∃ S : Finset Ω, E = F ⊔ Subfield.closure S) :
    IsGeneralType F E ↔
      (∃ m, 0 < m ∧ ∃ b ≠ (0 : Ω), RegForm F E δ m b) ∧
      ∀ x ∈ E, IsAlgebraic (formQuot hC) x := by
  constructor
  · intro h
    obtain ⟨m, -, halg⟩ := h.coord hC
    exact ⟨exists_regular hC h,
      fun x hx ↦ isAlgebraic_mono (formField_le_formQuot hC m) (halg _ hx)⟩
  rintro ⟨heff, halg⟩
  refine ⟨hfg, d, t, δ, hC, ?_⟩
  obtain ⟨S, hS⟩ := hfg
  have hQ : ∀ x ∈ S, x ∈ formQuot hC := by
    intro x hx
    have hE : x ∈ E := hS.symm ▸ mem_sup_closure hx
    exact mem_formQuot_of_isAlgebraic hC hE (halg _ hE)
  obtain ⟨m, hm, a, ha, hreg, hall⟩ := clear_finset hC heff S hQ
  have hle : E ≤ formField F E δ m := by
    conv_lhs => rw [hS]
    refine sup_closure_le.2 ⟨le_sup_left, fun x hx ↦ ?_⟩
    exact mem_sup_closure ⟨a * x, a, hall x hx, hreg, ha, (mul_div_cancel_left₀ x ha).symm⟩
  exact ⟨m, hm, fun x hx ↦ isAlgebraic_algebraMap (⟨x, hle hx⟩ : formField F E δ m)⟩

end P0096.RatioCriterion

namespace P0096.RatioCriterion

variable {k K : Type} [Field k] [Field K] [Algebra k K] {d : ℕ}
  (c : Coordinates k K d)

/-- The form of the criterion with the public definition of `GeneralType`.
The ratios lie in the whole ambient function field, so we can use the
same algebraicity class as the criterion for big line bundles. -/
theorem generalType_iff [CharZero K] (hfg : (⊤ : IntermediateField k K).FG) :
    GeneralType k K ↔ (∃ m, 0 < m ∧ ∃ b ≠ (0 : K), c.IsRegular m b) ∧
      Algebra.IsAlgebraic (formQuot c.coord) K := by
  rw [generalType_iff_top, isGeneralType_iff c.coord (fg_iff.1 hfg)]
  simp only [Coordinates.isRegular_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨fun x ↦ h _ trivial⟩, fun h x _ ↦ h.isAlgebraic x⟩

variable {Raw : Type} (atGen : Raw → K) (reg : ℕ → Raw → Prop)
  (R : Subfield K)
  (hratio : ∀ x, x ∈ R ↔ ∃ (m : ℕ) (s t : Raw), reg m s ∧ reg m t ∧
    atGen s ≠ 0 ∧ atGen t = x * atGen s)
  (b : K) (hb : b ≠ 0)
  (hreg : ∀ m f, (∃ s, reg m s ∧ atGen s = f) ↔ c.IsRegular m (f * b ^ m))

include hratio hb hreg in
/-- Changing the rational frame by a factor `b` in degree one does not
alter the ratio field. The hypothesis `hratio` uses `ratioField` from `openai/math`. -/
theorem ratio_eq : R = formQuot c.coord := by
  apply Subfield.ext
  intro x
  rw [hratio, mem_formQuot]
  constructor
  · rintro ⟨m, s, t, hs, ht, hs0, hts⟩
    refine ⟨m, atGen t * b ^ m, atGen s * b ^ m,
      c.isRegular_iff.1 ((hreg m _).1 ⟨t, ht, rfl⟩),
      c.isRegular_iff.1 ((hreg m _).1 ⟨s, hs, rfl⟩),
      mul_ne_zero hs0 (pow_ne_zero _ hb), ?_⟩
    rw [mul_div_mul_right _ _ (pow_ne_zero _ hb), hts, mul_div_cancel_right₀ _ hs0]
  · rintro ⟨m, u, v, hu, hv, hv0, rfl⟩
    have hbm := pow_ne_zero m hb
    obtain ⟨s, hs, hs'⟩ := (hreg m (v / b ^ m)).2 (by
      rw [div_mul_cancel₀ _ hbm]
      exact c.isRegular_iff.2 hv)
    obtain ⟨t, ht, ht'⟩ := (hreg m (u / b ^ m)).2 (by
      rw [div_mul_cancel₀ _ hbm]
      exact c.isRegular_iff.2 hu)
    refine ⟨m, s, t, hs, ht, hs' ▸ div_ne_zero hv0 hbm, ?_⟩
    rw [hs', ht', ← mul_div_assoc, div_mul_cancel₀ _ hv0]

include hb hreg in
theorem effective_iff :
    (∃ m, 0 < m ∧ ∃ s, reg m s ∧ atGen s ≠ 0) ↔
      (∃ m, 0 < m ∧ ∃ g ≠ (0 : K), c.IsRegular m g) := by
  constructor
  · rintro ⟨m, hm, s, hs, hs0⟩
    exact ⟨m, hm, _, mul_ne_zero hs0 (pow_ne_zero m hb), (hreg m _).1 ⟨s, hs, rfl⟩⟩
  · rintro ⟨m, hm, g, hg, h⟩
    have hbm := pow_ne_zero m hb
    obtain ⟨s, hs, hs'⟩ := (hreg m (g / b ^ m)).2 (by rwa [div_mul_cancel₀ _ hbm])
    exact ⟨m, hm, s, hs, hs' ▸ div_ne_zero hg hbm⟩

include hratio hb hreg in
/-- The two numerical notions of general type agree as soon as the regular
sections in each degree agree in one rational frame. -/
theorem generalType_iff_raw [CharZero K] (hfg : (⊤ : IntermediateField k K).FG) :
    GeneralType k K ↔ (∃ m, 0 < m ∧ ∃ s, reg m s ∧ atGen s ≠ 0) ∧
      Algebra.IsAlgebraic R K := by
  rw [generalType_iff c hfg, ratio_eq c atGen reg R hratio b hb hreg,
    effective_iff c atGen reg b hb hreg]

end P0096.RatioCriterion
