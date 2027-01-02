module

public import Formalized.P0096.Additivity.ArcBase
public import Formalized.P0096.Additivity.AbsoluteCoordinates
public import Formalized.P0096.Additivity.BaseFinite
public import Formalized.P0096.Additivity.TwoCharts

/-! A relative pluricanonical form providing a common denominator for any
finite family, with a single uniform bound on poles above infinity. -/

@[expose] public section

namespace P0096.ArcCover

open P0096.Cover P0096.RatioCriterion

variable {Ω : Type} [Field Ω] [CharZero Ω] {F M E : Subfield Ω} {V : Subring Ω}
  {d m n : ℕ} {δ : Fin d → Ω → Ω} {t : Fin d → Ω} {x g : Ω}
  {D : Fin (d + 1) → Ω → Ω}

theorem at_pencil_finite (hM : M = F ⊔ Subfield.closure {x})
    (hC : Coord M E t δ) (hD : Coord F E (Fin.cons x t : Fin (d+1) → Ω) D)
    (hV : IsValRing E V) (hx : x ∈ V) (hg : At V δ m g) : At V D m g := by
  obtain ⟨a, ha, u, hu, rfl⟩ := hg
  refine ⟨a, ha, Fin.cons x u, fun i ↦ ?_, ?_⟩
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hx
    · simpa using hu j
  · rw [jac_cons hM hD hC (fun j ↦ hV.le _ (hu j))]

theorem at_pencil_infty (hM : M = F ⊔ Subfield.closure {x})
    (hC : Coord M E t δ) (hD : Coord F E (Fin.cons x t : Fin (d+1) → Ω) D)
    (hV : IsValRing E V) (hx0 : x ≠ 0) (hx : x⁻¹ ∈ V)
    (hg : At V δ m (x⁻¹ ^ n * g)) : At V D m (x⁻¹ ^ (2*m + n) * g) := by
  obtain ⟨a, ha, u, hu, he⟩ := hg
  have hxE : x ∈ E := by simpa using hD.mem 0
  have hder : ∀ i, D i x⁻¹ = (-(x⁻¹ ^ 2)) * D i x := fun i ↦ by
    rw [(hD.der i).inv hxE hx0, div_eq_mul_inv, inv_pow]
    ring
  refine ⟨(-1 : Ω) ^ m * a, V.mul_mem (V.pow_mem (V.neg_mem V.one_mem) _) ha,
    Fin.cons x⁻¹ u, fun i ↦ ?_, ?_⟩
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hx
    · simpa using hu j
  · rw [jac_cons_scaled hder, jac_cons hM hD hC (fun j ↦ hV.le _ (hu j)), pow_add, mul_assoc, he]
    rw [neg_eq_neg_one_mul (x⁻¹ ^ 2), mul_pow, mul_pow, ← pow_mul]
    have h1 : (-1 : Ω) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    linear_combination -(x⁻¹ ^ (2*m) * a * jac δ u ^ m) * h1

omit [CharZero Ω] in
/-- Common Jacobian for all the multiples of a single coefficient, after
rescaling by an arbitrary nonzero scalar. -/
theorem common_coefficient (hC : Coord F E t δ) (hV : IsValRing E V)
    {S : Finset Ω} (h1 : 1 ∈ S) (hg : g ≠ 0) {q : Ω} (hq : q ≠ 0)
    (h : ∀ z ∈ S, At V δ m (q * (g * z))) :
    ∃ (b : Ω) (u : Fin d → Ω), (∀ i, u i ∈ V) ∧ g = b * jac δ u ^ m ∧
      ∀ z ∈ S, q * (b * z) ∈ V := by
  classical
  obtain ⟨u, hu, ha⟩ := exists_common_jac hC hV S
    (m := fun _ ↦ m) (g := fun z ↦ q * (g * z)) h
  obtain ⟨a, _, he⟩ := ha 1 h1
  rw [mul_one] at he
  have hJ : jac δ u ^ m ≠ 0 := right_ne_zero_of_mul (he ▸ mul_ne_zero hq hg)
  have heq : g = (a / q) * jac δ u ^ m := by
    rw [div_mul_eq_mul_div, eq_div_iff hq, mul_comm g, he]
  refine ⟨a / q, u, hu, heq, fun z hz ↦ ?_⟩
  obtain ⟨r, hr, hez⟩ := ha z hz
  have h' : q * (a / q * z) = r := by
    apply mul_right_cancel₀ hJ
    rw [← hez, heq]
    ring
  rwa [h']

omit [CharZero Ω] in
/-- The two-chart bounds hold for the same choice of coefficient and tuple,
including when both parameters belong to the ring. -/
theorem common_two_charts (hC : Coord F E t δ) (hV : IsValRing E V)
    {S : Finset Ω} (h1 : 1 ∈ S) (hg : g ≠ 0) (hx : x ∈ E) (hx0 : x ≠ 0)
    (h : ∀ z ∈ S, (x ∈ V → At V δ m (g * z)) ∧
        (x⁻¹ ∈ V → At V δ m (x⁻¹ ^ n * (g * z)))) :
    ∃ (b : Ω) (u : Fin d → Ω), (∀ i, u i ∈ V) ∧ g = b * jac δ u ^ m ∧
      (x ∈ V → ∀ z ∈ S, b * z ∈ V) ∧
      (x⁻¹ ∈ V → ∀ z ∈ S, x⁻¹ ^ n * (b * z) ∈ V) := by
  by_cases hfin : x ∈ V
  · obtain ⟨b, u, hu, he, hb⟩ := common_coefficient (m := m) hC hV h1 hg one_ne_zero
      (fun z hz ↦ by simpa only [one_mul] using (h z hz).1 hfin)
    simp only [one_mul] at hb
    exact ⟨b, u, hu, he, fun _ ↦ hb, fun hi z hz ↦ V.mul_mem (V.pow_mem hi _) (hb z hz)⟩
  · have hi := (hV.total _ hx).resolve_left hfin
    obtain ⟨b, u, hu, he, hb⟩ := common_coefficient (m := m) hC hV h1 hg
      (pow_ne_zero n (inv_ne_zero hx0)) (fun z hz ↦ (h z hz).2 hi)
    exact ⟨b, u, hu, he, fun h' ↦ (hfin h').elim, fun _ ↦ hb⟩

theorem relative_frame (hG : IsGeneralType (F ⊔ Subfield.closure {x}) ⊤)
    (hx : Transcendental F x) {S : Finset Ω} (h1 : 1 ∈ S) :
    ∃ (n d : ℕ) (t : Fin d → Ω) (δ : Fin d → Ω → Ω) (m : ℕ) (g : Ω),
      Coord F ⊤ t δ ∧ 0 < m ∧ g ≠ 0 ∧
      ∀ v : Places F, ∃ (b : Ω) (u : Fin d → Ω), (∀ i, u i ∈ v.val) ∧
        g = b * jac δ u ^ m ∧ (x ∈ v.val → ∀ z ∈ S, b * z ∈ v.val) ∧
        (x⁻¹ ∈ v.val → ∀ z ∈ S, x⁻¹ ^ n * (b * z) ∈ v.val) := by
  classical
  obtain ⟨d, t, δ, hC, _⟩ := hG.2
  obtain ⟨heff, halg⟩ := (isGeneralType_iff hC hG.1).mp hG
  obtain ⟨m, hm, g, hg0, _, hgz⟩ := clear_finset hC heff S
    (fun z _ ↦ mem_formQuot_of_isAlgebraic hC trivial (halg z trivial))
  have hx0 : x ≠ 0 := by rintro rfl; exact hx isAlgebraic_zero
  obtain ⟨D, hD⟩ := exists_abs_coord rfl hx hC
  obtain ⟨c, _, hc0, n, h⟩ := clear_two_charts hx0 rfl hG.1 hC
    (fun z : S ↦ g * z.val) (fun z ↦ hgz _ z.property)
  refine ⟨2*m+n, d+1, _, D, m, c*g, hD, hm, mul_ne_zero hc0 hg0, fun v ↦ ?_⟩
  have hV : IsValRing ⊤ v.val.toSubring :=
    ⟨fun _ _ ↦ trivial, fun z _ ↦ v.val.mem_or_inv_mem z⟩
  refine common_two_charts hD hV h1 (mul_ne_zero hc0 hg0) trivial hx0 (fun z hz ↦ ?_)
  rw [mul_assoc c]
  have hh := h _ hV v.property ⟨z, hz⟩
  exact ⟨fun hf ↦ at_pencil_finite rfl hC hD hV hf (hh.1 hf),
    fun hi ↦ at_pencil_infty rfl hC hD hV hx0 hi (hh.2 hi)⟩

theorem exists_relative_frame (hG : IsGeneralType (F ⊔ Subfield.closure {x}) ⊤)
    (hx : Transcendental F x) :
    ∃ (n : ℕ) (S : Finset Ω) (d : ℕ) (t : Fin d → Ω) (δ : Fin d → Ω → Ω) (m : ℕ) (g : Ω),
      1 ∈ S ∧ ⊤ = F ⊔ Subfield.closure S ∧ Coord F ⊤ t δ ∧ 0 < m ∧ g ≠ 0 ∧
      ∀ v : Places F, ∃ (b : Ω) (u : Fin d → Ω), (∀ i, u i ∈ v.val) ∧
        g = b * jac δ u ^ m ∧ (x ∈ v.val → ∀ z ∈ S, b * z ∈ v.val) ∧
        (x⁻¹ ∈ v.val → ∀ z ∈ S, x⁻¹ ^ n * (b * z) ∈ v.val) := by
  classical
  obtain ⟨S, hS⟩ := fg_trans
    (show ∃ T : Finset Ω, F ⊔ Subfield.closure {x} = F ⊔ Subfield.closure T from
      ⟨{x}, by simp⟩) hG.1
  have h1 := Finset.mem_insert_self (1 : Ω) S
  obtain ⟨n, d, t, δ, m, g, h⟩ := relative_frame hG hx h1
  refine ⟨n, insert 1 S, d, t, δ, m, g, h1, ?_, h⟩
  exact Eq.symm <| top_unique (hS.le.trans (sup_le_sup_left (Subfield.closure_mono
    (show (S : Set Ω) ⊆ (↑(insert 1 S : Finset Ω) : Set Ω) from
      fun _ hz ↦ Finset.mem_insert_of_mem hz)) F))

end P0096.ArcCover
