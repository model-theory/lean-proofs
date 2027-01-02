module

public import Formalized.P0096.GeneralType.Arc
public import Formalized.P0096.GeneralType.FormGerms
public import Formalized.P0096.GeneralType.Taylor
public import Formalized.P0096.GeneralType.Transfer

/-!
# P0096: the limit of regular forms is regular

Let `E i` be function fields over `F i`, and let `E'` be a function field over the ultraproduct `F'`
of the fields `F i` such that every finite set of generators of `E'` gives generators of `E i` for
almost all `i`. Suppose that pluricanonical forms on `E i` are given by germs of elements of `E'`.
If they are regular for almost all `i`, then their limit is a regular form on `E'`.

For the proof let `V` be a prime divisor of `E'` at which the limit has a pole. The Taylor series at
`V` maps generators of `E'` to power series over an ultrapower of `Ω`. They are approximated by
solutions of the corresponding equations over `Ω`, and so one gets prime divisors of `E i` for
almost all `i` at which the forms have a pole.

## Main statements

* `P0096.germ_jac_eq`: Jacobian determinants of germs.
* `P0096.regForm_germ`.
-/

@[expose] public section

namespace P0096

open Filter

variable {Ω : Type} [Field Ω]

/-- As many elements as an algebraically independent family has, over which this family is
algebraic, are algebraically independent. -/
theorem algebraicIndependent_of_card {F : Subfield Ω} {n : ℕ} {s t : Fin n → Ω}
    (hs : AlgebraicIndependent F s)
    (h : ∀ i, IsAlgebraic ↥(F ⊔ Subfield.closure (Set.range t)) (s i)) :
    AlgebraicIndependent F t := by
  have h1 : (n : ℕ∞) ≤ rk F (Set.range t) := by
    rw [← rk_range hs]
    exact rk_le_of_isAlgebraic (by rintro _ ⟨i, rfl⟩; exact h i)
  obtain ⟨x, hxt, hx⟩ := exists_of_le_rk h1
  choose σ hσ using hxt
  have hσi : Function.Injective σ := fun i j hij ↦ hx.injective (by rw [← hσ, ← hσ, hij])
  let τ := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)
  convert hx.comp τ.symm τ.symm.injective using 1
  funext i
  simp only [Function.comp_apply]
  rw [← hσ]
  exact congrArg t (τ.apply_symm_apply i).symm

variable {ι : Type} {U : Ultrafilter ι} [CharZero Ω]

/-- The derivations of the limit field are the limits of the derivations, and so the Jacobian
determinants of germs are the germs of the Jacobian determinants. -/
theorem germ_jac_eq {F E : ι → Subfield Ω} {E' : Subfield (UP U Ω)} (hE' : E' ≤ prodField U E)
    {n : ℕ} {t : Fin n → ι → Ω} {D : ι → Fin n → Ω → Ω}
    (hD : ∀ᶠ i in U, Coord (F i) (E i) (fun b ↦ t b i) (D i)) {D' : Fin n → UP U Ω → UP U Ω}
    (hD' : Coord (prodField U F) E' (fun b ↦ germ U (t b)) D') {s : Fin n → ι → Ω}
    (hs : ∀ b, germ U (s b) ∈ E') :
    jac D' (fun b ↦ germ U (s b)) = germ U fun i ↦ jac (D i) fun b ↦ s b i := by
  let δ : Fin n → UP U Ω → UP U Ω := fun b x ↦ germ U fun i ↦ D i b (rep x i)
  have hδ : ∀ b, IsDer (prodField U F) (prodField U E) (δ b) := fun b ↦
    isDer_germ (hD.mono fun i hi ↦ hi.der b)
  have h1 : ∀ b, ∀ x ∈ E', D' b x = δ b x := by
    intro b x hx
    have h2 := (hD'.der b).sub_der ((hδ b).mono le_rfl hE')
    refine sub_eq_zero.1 (h2.eq_zero hD'.le hD'.range_subset ?_ hx (hD'.alg x hx))
    rintro _ ⟨b', rfl⟩
    have h3 : δ b (germ U (t b')) = if b = b' then 1 else 0 := by
      change (germ U fun i ↦ D i b (rep (germ U (t b')) i)) = _
      rw [germ_der]
      have h4 : (germ U fun _ : ι ↦ if b = b' then (1 : Ω) else 0) = if b = b' then 1 else 0 := by
        split_ifs
        · exact map_one (germ U)
        · exact map_zero (germ U)
      rw [← h4]
      exact germ_eq.2 (hD.mono fun i hi ↦ hi.dual b b')
    rw [hD'.dual, h3, sub_self]
  have h2 : (fun i ↦ jac (D i) fun b ↦ s b i) =
      (Matrix.of fun b b' ↦ fun i ↦ D i b (s b' i)).det := by
    funext i
    exact ((Pi.evalRingHom (fun _ : ι ↦ Ω) i).map_det
      (Matrix.of fun b b' ↦ fun i ↦ D i b (s b' i))).symm
  rw [h2, RingHom.map_det, jac]
  congr 1
  ext b b'
  change D' b (germ U (s b')) = germ U fun i ↦ D i b (s b' i)
  rw [h1 b _ (hs b')]
  exact germ_der (D := fun i ↦ D i b) (s b')

/-- At the index `i`: the conclusion of the argument. If the form with the coefficient `f` is
regular, then no power series can satisfy the conditions that come from a pole of the limit. -/
theorem not_regForm_of_root {F E : Subfield Ω} {n : ℕ} {s : Fin (n + 1) → Ω}
    {D D₁ : Fin (n + 1) → Ω → Ω} (hC : Coord F E s D) {w : Fin n → Ω} {π θ : Ω}
    (hD₁ : Coord F E (Fin.snoc w π : Fin (n + 1) → Ω) D₁)
    (hE : E = F ⊔ Subfield.closure (insert θ (Set.range (Fin.snoc w π : Fin (n + 1) → Ω))))
    {d a : ℕ} {α : Fin a → Fin (n + 1) → ℕ} {κ : Fin a → Fin d} {e : Fin a → Ω}
    (h : GenPt F α κ e (Fin.snoc w π : Fin (n + 1) → Ω) θ) {b : PowerSeries Ω}
    (hb : hyp α κ (fun j ↦ PowerSeries.C (e j)) (arcPt w) b = 0)
    {d₁ s₁ : ℕ} {α₁ : Fin s₁ → Fin (n + 1) → ℕ} {κ₁ : Fin s₁ → Fin d₁} {e₁ : Fin s₁ → Ω}
    (he₁ : ∀ j, e₁ j ∈ F)
    {d₂ s₂ : ℕ} {α₂ : Fin s₂ → Fin (n + 1) → ℕ} {κ₂ : Fin s₂ → Fin d₂} {e₂ : Fin s₂ → Ω}
    (he₂ : ∀ j, e₂ j ∈ F)
    (h1 : hyp α₁ κ₁ (fun j ↦ PowerSeries.C (e₁ j)) (arcPt w) 0 ≠ 0)
    (h2 : PowerSeries.X * hyp α₁ κ₁ (fun j ↦ PowerSeries.C (e₁ j)) (arcPt w) 0 ∣
      hyp α₂ κ₂ (fun j ↦ PowerSeries.C (e₂ j)) (arcPt w) b - b ^ d₂) {m : ℕ} {f : Ω}
    (hf0 : f * jac D₁ s ^ m ≠ 0)
    (hfe : (f * jac D₁ s ^ m)⁻¹ * hyp α₁ κ₁ e₁ (Fin.snoc w π : Fin (n + 1) → Ω) 0 =
      hyp α₂ κ₂ e₂ (Fin.snoc w π : Fin (n + 1) → Ω) θ - θ ^ d₂) :
    ¬ RegForm F E D m f := by
  intro hf
  let t : Fin (n + 1) → Ω := Fin.snoc w π
  obtain ⟨ψ, V, hψ, hψF, hψw, hψπ, hψθ, hV, hprime, hres, hunif⟩ := h.exists_arc hb
  rw [← hE] at hψ hV hprime hunif
  have hfg : ∃ S : Finset Ω, E = F ⊔ Subfield.closure S := by
    classical
    refine ⟨insert θ (Finset.univ.image t), ?_⟩
    rw [hE]
    simp [t]
  have hθE : θ ∈ E := by
    rw [hE]
    exact mem_sup_closure (Set.mem_insert _ _)
  -- the coefficient belongs to `V`
  let y := f * jac D₁ s ^ m
  have hyV : y ∈ V := by
    obtain ⟨D₂, hD₂, hD₂V⟩ := hprime.val.stable_coord hprime.const hprime.ne hres hC hfg hunif
    obtain ⟨x, hx, u, hu, hfu⟩ := hf.2 V hprime
    have h3 : jac D₁ u = jac D₁ s * jac D u := hC.jac_chain hD₁.der fun j ↦ hprime.val.le _ (hu j)
    have h4 : y = x * jac D₁ u ^ m := by
      change f * jac D₁ s ^ m = _
      rw [hfu, h3]
      ring
    rw [h4]
    refine V.mul_mem hx (V.pow_mem (jac_mem fun i j ↦ ?_) m)
    rw [hD₂.eqOn hD₁ le_rfl le_rfl i (hprime.val.le _ (hu j))]
    exact hD₂V i _ (hu j)
  have hyE := hprime.val.le y hyV
  obtain ⟨g, hg⟩ := ((hV y).1 hyV).2
  -- the values of the equations
  have hval : ∀ {d' s' : ℕ} (α' : Fin s' → Fin (n + 1) → ℕ) (κ' : Fin s' → Fin d')
      (e' : Fin s' → Ω) (_ : ∀ j, e' j ∈ F) (z : Ω) (_ : z ∈ E) (z' : PowerSeries Ω)
      (_ : ψ z = toL Ω z'), ψ (hyp α' κ' e' t z) =
        toL Ω (hyp α' κ' (fun j ↦ PowerSeries.C (e' j)) (arcPt w) z') := by
    intro d' s' α' κ' e' he' z hz z' hzz
    rw [← hyp_map (R := E.toSubring) hψ α' κ' (fun j ↦ hC.le (he' j)) (fun i ↦ hD₁.mem i) hz, hzz,
      ← hyp_hom]
    have h3 : (fun j ↦ ψ (e' j)) = fun j ↦ toL Ω (PowerSeries.C (e' j)) :=
      funext fun j ↦ hψF _ (he' j)
    have h4 : (fun i ↦ ψ (t i)) = fun i ↦ toL Ω (arcPt w i) := by
      funext i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · simpa [t, arcPt] using hψπ
      · simp only [t, arcPt, Fin.snoc_castSucc]
        exact hψw i
    rw [h3, h4]
  have h3 := congrArg ψ hfe
  have hmem : ∀ {d' s' : ℕ} (α' : Fin s' → Fin (n + 1) → ℕ) (κ' : Fin s' → Fin d')
      (e' : Fin s' → Ω) (_ : ∀ j, e' j ∈ F) (z : Ω) (_ : z ∈ E), hyp α' κ' e' t z ∈ E := by
    intro d' s' α' κ' e' he' z hz
    exact E.add_mem (E.pow_mem hz _) (E.sum_mem fun j _ ↦ E.mul_mem (E.mul_mem (hC.le (he' j))
      (E.prod_mem fun i _ ↦ E.pow_mem (hD₁.mem i) _)) (E.pow_mem hz _))
  rw [hψ.mul _ (E.inv_mem hyE) _ (hmem α₁ κ₁ e₁ he₁ 0 E.zero_mem), hψ.inv hyE,
    hval α₁ κ₁ e₁ he₁ 0 E.zero_mem 0 (by rw [hψ.zero', map_zero]),
    hψ.toSubring.sub (hmem α₂ κ₂ e₂ he₂ θ hθE) (E.pow_mem hθE _), hψ.toSubring.pow hθE,
    hval α₂ κ₂ e₂ he₂ θ hθE b hψθ, hψθ, ← hg, ← map_pow, ← map_sub] at h3
  obtain ⟨r, hr⟩ := h2
  rw [hr] at h3
  have hg0 : toL Ω g ≠ 0 := by
    rw [hg]
    exact fun h4 ↦ hf0 ((hψ.eq_zero hyE).1 h4)
  have hq0 : toL Ω (hyp α₁ κ₁ (fun j ↦ PowerSeries.C (e₁ j)) (arcPt w) 0) ≠ 0 := by
    rw [← map_zero (toL Ω)]
    exact toL_injective.ne h1
  have h4 : toL Ω (g * (PowerSeries.X * r)) = toL Ω 1 := by
    refine mul_right_cancel₀ hq0 ?_
    rw [map_one, one_mul]
    rw [inv_mul_eq_iff_eq_mul₀ hg0] at h3
    refine Eq.trans ?_ h3.symm
    rw [← map_mul, ← map_mul]
    congr 1
    ring
  have h5 := congrArg PowerSeries.constantCoeff (toL_injective h4)
  simp at h5

/-- The limit of regular forms is a regular form. -/
theorem regForm_germ (G : GeneralTypeCrit) [IsAlgClosed Ω] {k₀ : Subfield Ω} [IsAlgClosed k₀]
    {F E : ι → Subfield Ω} (hk : ∀ᶠ i in U, k₀ ≤ F i) {n : ℕ} {s : Fin (n + 1) → ι → Ω}
    {D : ι → Fin (n + 1) → Ω → Ω} (hC : ∀ᶠ i in U, Coord (F i) (E i) (fun b ↦ s b i) (D i))
    {E' : Subfield (UP U Ω)} {D' : Fin (n + 1) → UP U Ω → UP U Ω}
    (hC' : Coord (prodField U F) E' (fun b ↦ germ U (s b)) D') (hE' : E' ≤ prodField U E)
    (hfg' : ∃ S : Finset (UP U Ω), E' = prodField U F ⊔ Subfield.closure S)
    (hgen : ∀ {r : ℕ} (t : Fin r → ι → Ω) (w : ι → Ω), E' = prodField U F ⊔
      Subfield.closure (insert (germ U w) (Set.range fun b ↦ germ U (t b))) →
        ∀ᶠ i in U, E i = F i ⊔ Subfield.closure (insert (w i) (Set.range fun b ↦ t b i)))
    {m : ℕ} {f : ι → Ω} (hf' : germ U f ∈ E')
    (hf : ∀ᶠ i in U, RegForm (F i) (E i) (D i) m (f i)) :
    RegForm (prodField U F) E' D' m (germ U f) := by
  classical
  refine ⟨hf', fun V hV ↦ ?_⟩
  obtain ⟨n', hn', w₀, hw⟩ := hV.res
  obtain rfl : n' = n := by omega
  obtain ⟨π₀, hπ⟩ := hV.val.exists_uniformizer hV.const hV.ne hw hC' hfg'
  obtain ⟨D₀, hD₀', hD₀V⟩ := hV.val.stable_coord hV.const hV.ne hw hC' hfg' hπ
  obtain ⟨w, rfl⟩ : ∃ w : Fin n' → ι → Ω, w₀ = fun b ↦ germ U (w b) :=
    ⟨fun b ↦ rep (w₀ b), funext fun b ↦ (germ_rep _).symm⟩
  obtain ⟨π, rfl⟩ : ∃ π, π₀ = germ U π := ⟨rep π₀, (germ_rep _).symm⟩
  let t : Fin (n' + 1) → ι → Ω := Fin.snoc w π
  have ht : (Fin.snoc (fun b ↦ germ U (w b)) (germ U π) : Fin (n' + 1) → UP U Ω) =
      fun b ↦ germ U (t b) := by
    funext b
    refine Fin.lastCases ?_ (fun b ↦ ?_) b <;> simp [t]
  have hti : ∀ i, (fun b ↦ t b i) = (Fin.snoc (fun b ↦ w b i) (π i) : Fin (n' + 1) → Ω) := by
    intro i
    funext b
    refine Fin.lastCases ?_ (fun b ↦ ?_) b <;> simp [t]
  have hD₀ := hD₀'
  rw [ht] at hD₀
  have htV : ∀ b, germ U (t b) ∈ V := by
    intro b
    refine Fin.lastCases ?_ (fun b ↦ ?_) b
    · simpa [t] using hπ.mem
    · simpa [t] using hw.1 b
  let J := jac D₀ fun b ↦ germ U (s b)
  have hJ : J * jac D' (fun b ↦ germ U (t b)) = 1 := by
    have h1 := hC'.jac_chain hD₀.der hD₀.mem
    rw [hD₀.jac_self] at h1
    exact h1.symm
  let f₁ := germ U f * J ^ m
  by_cases hfV : f₁ ∈ V
  · refine ⟨f₁, hfV, fun b ↦ germ U (t b), htV, ?_⟩
    have h1 : f₁ * jac D' (fun b ↦ germ U (t b)) ^ m =
        germ U f * (J * jac D' (fun b ↦ germ U (t b))) ^ m := by
      simp only [f₁]
      ring
    rw [h1, hJ, one_pow, mul_one]
  exfalso
  have hJE : J ∈ E' := hD₀.jac_mem hC'.mem
  have hf₁E : f₁ ∈ E' := E'.mul_mem hf' (E'.pow_mem hJE m)
  have hf₁0 : f₁ ≠ 0 := fun h ↦ hfV (h ▸ V.zero_mem)
  -- a generic point that generates `E'`
  obtain ⟨S, hS⟩ := hfg'
  obtain ⟨d, a, α, κ, e₀, θ₀, hgp, hgpE⟩ := exists_genPt_of_basis (prodField U F) S
    hD₀.algebraicIndependent (fun b ↦ hS ▸ hD₀.mem b) fun x hx ↦
      hD₀.alg x (hS ▸ mem_sup_closure hx)
  rw [← hS] at hgpE
  obtain ⟨θ, rfl⟩ : ∃ θ, θ₀ = germ U θ := ⟨rep θ₀, (germ_rep _).symm⟩
  choose e heF he using fun j ↦ exists_rep (hgp.coef j)
  obtain rfl : e₀ = fun j ↦ germ U (e j) := funext fun j ↦ (he j).symm
  have hθE : germ U θ ∈ E' := hgpE ▸ mem_sup_closure (Set.mem_insert _ _)
  have hθV : germ U θ ∈ V := by
    have h1 := hgp.root
    rw [hyp_eq] at h1
    refine hV.val.mem_of_monic (fun k ↦ V.sum_mem fun j _ ↦ V.mul_mem ?_ ?_) hθE h1
    · exact hV.const _ (hgp.coef j)
    · exact V.prod_mem fun b _ ↦ V.pow_mem (htV b) _
  -- the inverse of the coefficient as a fraction
  have hvE : f₁⁻¹ ∈ E' := E'.inv_mem hf₁E
  obtain ⟨c, hc, hcw⟩ := GenPt.exists_coeff hgp.coef hgp.root
  obtain ⟨g, hg, hgv⟩ := (mem_sup_closure_singleton hc hcw).1 (by
    rw [← sup_closure_insert, hgpE]
    exact hvE)
  obtain ⟨P, Q, hQ, hPQ⟩ := exists_common_aeval hg
  obtain ⟨s₂, α₂, κ₂, e₂₀, he₂₀, hh₂⟩ := exists_hyp P
  obtain ⟨s₁, α₁, κ₁, e₁₀, he₁₀, hh₁⟩ := exists_hyp (d := 1) fun _ ↦ Q
  choose e₁ he₁F he₁ using fun j ↦ exists_rep (he₁₀ j)
  choose e₂ he₂F he₂ using fun j ↦ exists_rep (he₂₀ j)
  obtain rfl : e₁₀ = fun j ↦ germ U (e₁ j) := funext fun j ↦ (he₁ j).symm
  obtain rfl : e₂₀ = fun j ↦ germ U (e₂ j) := funext fun j ↦ (he₂ j).symm
  have hq : hyp α₁ κ₁ (fun j ↦ germ U (e₁ j)) (fun b ↦ germ U (t b)) 0 =
      MvPolynomial.aeval (fun b ↦ germ U (t b)) Q := by
    rw [hh₁]
    simp
  have hpv : f₁⁻¹ * hyp α₁ κ₁ (fun j ↦ germ U (e₁ j)) (fun b ↦ germ U (t b)) 0 =
      hyp α₂ κ₂ (fun j ↦ germ U (e₂ j)) (fun b ↦ germ U (t b)) (germ U θ) - germ U θ ^ d := by
    rw [hq, hh₂, add_sub_cancel_left, hgv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hPQ k]
    ring
  -- the Taylor series
  obtain ⟨T, hTF, hTw, hTπ, hTX, hTinj⟩ := hV.val.exists_powerSeries hV.const hw hπ hD₀' hD₀V
  have hTt : ∀ b, T ⟨germ U (t b), htV b⟩ = arcPt (fun b ↦ germ U (w b)) b := by
    intro b
    refine Fin.lastCases ?_ (fun b ↦ ?_) b
    · have h1 : (⟨germ U (t (Fin.last n')), htV _⟩ : V) = ⟨germ U π, hπ.mem⟩ :=
        Subtype.ext (by simp [t])
      rw [h1, hTπ]
      simp [arcPt]
    · have h1 : (⟨germ U (t b.castSucc), htV _⟩ : V) = ⟨germ U (w b), hw.1 b⟩ :=
        Subtype.ext (by simp [t])
      rw [h1, hTw]
      simp [arcPt]
  have hThyp : ∀ {d' s' : ℕ} (α' : Fin s' → Fin (n' + 1) → ℕ) (κ' : Fin s' → Fin d')
      (e' : Fin s' → UP U Ω) (_ : ∀ j, e' j ∈ prodField U F) (z y : V),
      (y : UP U Ω) = hyp α' κ' e' (fun b ↦ germ U (t b)) z →
        T y = hyp α' κ' (fun j ↦ PowerSeries.C (e' j)) (arcPt fun b ↦ germ U (w b)) (T z) := by
    intro d' s' α' κ' e' he' z y hy
    have h1 : y = hyp α' κ' (fun j ↦ (⟨e' j, hV.const _ (he' j)⟩ : V))
        (fun b ↦ ⟨germ U (t b), htV b⟩) z := by
      refine Subtype.ext ?_
      rw [hy]
      exact hyp_hom V.subtype α' κ' (fun j ↦ (⟨e' j, hV.const _ (he' j)⟩ : V))
        (fun b ↦ ⟨germ U (t b), htV b⟩) z
    rw [h1, ← hyp_hom]
    congr 1
    · funext j
      exact hTF _ (he' j)
    · funext b
      exact hTt b
  let θ' := T ⟨germ U θ, hθV⟩
  have h0 : hyp α κ (fun j ↦ PowerSeries.C (germ U (e j))) (arcPt fun b ↦ germ U (w b)) θ' = 0 := by
    rw [← hThyp α κ _ hgp.coef ⟨germ U θ, hθV⟩ 0 hgp.root.symm, map_zero]
  have h1 : hypD α κ (fun j ↦ PowerSeries.C (germ U (e j))) (arcPt fun b ↦ germ U (w b)) θ' ≠
      0 := by
    let y : V := hypD α κ (fun j ↦ (⟨germ U (e j), hV.const _ (hgp.coef j)⟩ : V))
      (fun b ↦ ⟨germ U (t b), htV b⟩) ⟨germ U θ, hθV⟩
    have h2 : (y : UP U Ω) ≠ 0 := by
      have h3 : hypD α κ (fun j ↦ germ U (e j)) (fun b ↦ germ U (t b)) (germ U θ) = y :=
        hypD_hom V.subtype α κ (fun j ↦ (⟨germ U (e j), hV.const _ (hgp.coef j)⟩ : V))
          (fun b ↦ ⟨germ U (t b), htV b⟩) ⟨germ U θ, hθV⟩
      rw [← h3]
      exact hgp.hypD_ne_zero
    have h3 : T y = hypD α κ (fun j ↦ PowerSeries.C (germ U (e j)))
        (arcPt fun b ↦ germ U (w b)) θ' := by
      rw [← hypD_hom]
      congr 1
      · funext j
        exact hTF _ (hgp.coef j)
      · funext b
        exact hTt b
    rw [← h3]
    exact (map_ne_zero_iff T hTinj).2 fun h4 ↦ h2 (congrArg Subtype.val h4)
  have hvV : f₁⁻¹ ∈ V := (hV.val.total f₁ hf₁E).resolve_left hfV
  let q : V := hyp α₁ κ₁ (fun j ↦ (⟨germ U (e₁ j), hV.const _ (he₁₀ j)⟩ : V))
    (fun b ↦ ⟨germ U (t b), htV b⟩) 0
  have hqv : (q : UP U Ω) = hyp α₁ κ₁ (fun j ↦ germ U (e₁ j)) (fun b ↦ germ U (t b)) 0 :=
    (hyp_hom V.subtype α₁ κ₁ (fun j ↦ (⟨germ U (e₁ j), hV.const _ (he₁₀ j)⟩ : V))
      (fun b ↦ ⟨germ U (t b), htV b⟩) 0).symm
  have hTq := hThyp α₁ κ₁ _ he₁₀ 0 q hqv
  rw [map_zero] at hTq
  have h2 : hyp α₁ κ₁ (fun j ↦ PowerSeries.C (germ U (e₁ j))) (arcPt fun b ↦ germ U (w b)) 0 ≠
      0 := by
    rw [← hTq]
    refine (map_ne_zero_iff T hTinj).2 fun h4 ↦ hQ ?_
    rw [← hq, ← hqv, h4]
    rfl
  have h3 : PowerSeries.X * hyp α₁ κ₁ (fun j ↦ PowerSeries.C (germ U (e₁ j)))
      (arcPt fun b ↦ germ U (w b)) 0 ∣ hyp α₂ κ₂ (fun j ↦ PowerSeries.C (germ U (e₂ j)))
        (arcPt fun b ↦ germ U (w b)) θ' - θ' ^ d := by
    rw [← hTq]
    have h4 : ⟨f₁⁻¹, hvV⟩ * q + (⟨germ U θ, hθV⟩ : V) ^ d =
        hyp α₂ κ₂ (fun j ↦ (⟨germ U (e₂ j), hV.const _ (he₂₀ j)⟩ : V))
          (fun b ↦ ⟨germ U (t b), htV b⟩) ⟨germ U θ, hθV⟩ := by
      refine Subtype.ext ?_
      have h5 := hyp_hom V.subtype α₂ κ₂ (fun j ↦ (⟨germ U (e₂ j), hV.const _ (he₂₀ j)⟩ : V))
        (fun b ↦ ⟨germ U (t b), htV b⟩) ⟨germ U θ, hθV⟩
      refine Eq.trans ?_ h5
      push_cast
      rw [hqv, hpv]
      exact sub_add_cancel _ _
    have h5 := hThyp α₂ κ₂ _ he₂₀ ⟨germ U θ, hθV⟩ (⟨f₁⁻¹, hvV⟩ * q + (⟨germ U θ, hθV⟩ : V) ^ d) (by
      rw [h4]
      exact (hyp_hom V.subtype α₂ κ₂ (fun j ↦ (⟨germ U (e₂ j), hV.const _ (he₂₀ j)⟩ : V))
        (fun b ↦ ⟨germ U (t b), htV b⟩) ⟨germ U θ, hθV⟩).symm)
    rw [← h5, map_add, map_mul, map_pow, add_sub_cancel_right]
    exact mul_dvd_mul_right (hTX _ (by rw [inv_inv]; exact hfV)) _
  have hroots := exists_power_series_roots h0 h1 h2 h3
  -- the objects at the index `i`
  have hi1 := hgen t θ hgpE.symm
  have hi2 : ∀ᶠ i in U, ∀ b, IsAlgebraic ↥(F i ⊔ Subfield.closure (Set.range fun b ↦ t b i))
      (s b i) := eventually_forall.2 fun b ↦ eventually_isAlgebraic
    (isAlgebraic_mono (prodField_sup_closure_le F t) (hD₀.alg _ (hC'.mem b)))
  have hi3 : ∀ᶠ i in U, AlgebraicIndependent (F i) fun b ↦ t b i := by
    filter_upwards [hC, hi2] with i h4 h5
    exact algebraicIndependent_of_card h4.algebraicIndependent h5
  have hi4 := GeneralTypeCore.genPt_eventually G hk hi3 hgp
  have hi5 : ∀ᶠ i in U, ∃ D₁ : Fin (n' + 1) → Ω → Ω, Coord (F i) (E i) (fun b ↦ t b i) D₁ := by
    filter_upwards [hi1, hi3, hi4, hC] with i h4 h5 h6 h7
    refine exists_coord h7.le (fun b ↦ ?_) h5 fun x hx ↦ ?_
    · rw [h4]
      exact mem_sup_closure (Set.mem_insert_of_mem _ (Set.mem_range_self b))
    · rw [h4] at hx
      exact isAlgebraic_of_hyp h6.coef h6.root hx
  obtain ⟨D₁, hD₁⟩ := hi5.choice
  have hJg : J = germ U fun i ↦ jac (D₁ i) fun b ↦ s b i := germ_jac_eq hE' hD₁ hD₀ hC'.mem
  have hf₁g : f₁ = germ U fun i ↦ f i * jac (D₁ i) (fun b ↦ s b i) ^ m := by
    simp only [f₁]
    rw [hJg, ← map_pow, ← map_mul]
    rfl
  have hi6 : ∀ᶠ i in U, f i * jac (D₁ i) (fun b ↦ s b i) ^ m ≠ 0 :=
    germ_ne_zero.1 (hf₁g ▸ hf₁0)
  have hi7 : ∀ᶠ i in U, (f i * jac (D₁ i) (fun b ↦ s b i) ^ m)⁻¹ *
      hyp α₁ κ₁ (fun j ↦ e₁ j i) (fun b ↦ t b i) 0 =
        hyp α₂ κ₂ (fun j ↦ e₂ j i) (fun b ↦ t b i) (θ i) - θ i ^ d := by
    refine germ_eq.1 ?_
    have h4 : (0 : UP U Ω) = germ U 0 := (map_zero _).symm
    rw [hf₁g, h4, hyp_germ, hyp_germ, ← germ_inv, ← map_mul, ← map_pow, ← map_sub] at hpv
    exact hpv
  obtain ⟨i, h4, h5, h6, h7, h8, h9, h10, b, h11, h12, h13⟩ := (hi1.and (hi4.and (hD₁.and
    (hi6.and (hi7.and (hC.and (hf.and hroots))))))).exists
  rw [hti] at h4 h5 h6 h8
  exact not_regForm_of_root h9 h6 h4 h5 h11 (fun j ↦ he₁F j i) (fun j ↦ he₂F j i) h12 h13 h7 h8
    h10

end P0096
