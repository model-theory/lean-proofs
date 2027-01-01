module

public import Formalized.P0158.AtomSystem
public import Formalized.P0158.Witness

/-!
# A witness that depends on both points

`P0158.exists_event` is the lemma on the event of the paper. There are one of the four witnesses
`Z = Z s`, formulas `DX(w; v, z)` and `DY(w; v, z)` with fixed elements as parameters `z`, and
tuples of terms `f` and `g` such that with a probability that is bounded from below at almost all
stages:

* `DX(Z; f(X), dX)` and `DY(Z; g(Y), dY)` are true;
* `f(X)` and `g(Y)` realize given finite parts of `p`, which depend only on `DX` and `DY`;
* `DX(Z; c, dX)` and `DY(Z; c, dY)` are false for the finitely many given tuples `c` of fixed
  elements.

The data are collected in `P0158.EvChoice`, and the event is `P0158.EvChoice.holds`.

For the proof suppose that no choice of the data has this property. Then the negations of the
events, for all choices, can be realized in the limit together with the requirements of
`P0158.exists_atom_system`. In the limit the witnesses realize over the model `M` of the fixed
elements a generically stable type, and one of them does not realize it over the models of the
terms in `X` and in `Y`. So `P0158.exists_formula_of_not_realizes` gives one of the choices, and
its event holds in the limit.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Filter Cardinal Finset

namespace P0158

/-- The data of an event: one of the four witnesses, two formulas with fixed elements as
parameters, and two tuples of terms in the coordinates of a point. -/
structure EvChoice (L : Language.{u, v}) (l m : ℕ) where
  /-- The index of the witness. -/
  s : Bool × Bool
  /-- The number of parameters of the first formula. -/
  rX : ℕ
  /-- The first formula. -/
  DX : L.Formula (Fin l ⊕ (Fin l ⊕ Fin rX))
  /-- The parameters of the first formula. -/
  dX : Fin rX → (opLang L l).Term Empty
  /-- The number of parameters of the second formula. -/
  rY : ℕ
  /-- The second formula. -/
  DY : L.Formula (Fin l ⊕ (Fin l ⊕ Fin rY))
  /-- The parameters of the second formula. -/
  dY : Fin rY → (opLang L l).Term Empty
  /-- The terms in the coordinates of the first point. -/
  f : Fin l → (opLang L l).Term (Fin m)
  /-- The terms in the coordinates of the second point. -/
  g : Fin l → (opLang L l).Term (Fin m)

instance (L : Language.{u, v}) (l m : ℕ) [Countable L.Symbols] : Countable (EvChoice L l m) := by
  let dec : ((Σ rX : ℕ, L.Formula (Fin l ⊕ (Fin l ⊕ Fin rX)) ×
        (Fin rX → (opLang L l).Term Empty)) ×
      (Σ rY : ℕ, L.Formula (Fin l ⊕ (Fin l ⊕ Fin rY)) × (Fin rY → (opLang L l).Term Empty)) ×
      ((Bool × Bool) × (Fin l → (opLang L l).Term (Fin m)) ×
        (Fin l → (opLang L l).Term (Fin m)))) → EvChoice L l m :=
    fun x => ⟨x.2.2.1, x.1.1, x.1.2.1, x.1.2.2, x.2.1.1, x.2.1.2.1, x.2.1.2.2, x.2.2.2.1,
      x.2.2.2.2⟩
  have hdec : Function.Surjective dec := by
    rintro ⟨s, rX, DX, dX, rY, DY, dY, f, g⟩
    exact ⟨⟨⟨rX, DX, dX⟩, ⟨rY, DY, dY⟩, s, f, g⟩, rfl⟩
  exact hdec.countable

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] {l m : ℕ}

/-- The event of a choice, for values `fixv` of the fixed elements, values `fX` and `gY` of the
two tuples of terms and a tuple `z`. -/
def EvChoice.holds (k : EvChoice L l m) (pX pY : Finset (L.Formula (Fin l)))
    (Cs : Finset (Fin l → (opLang L l).Term Empty)) (fixv : (opLang L l).Term Empty → 𝕄)
    (fX gY z : Fin l → 𝕄) : Prop :=
  k.DX.Realize (Sum.elim z (Sum.elim fX fun i => fixv (k.dX i))) ∧
  k.DY.Realize (Sum.elim z (Sum.elim gY fun i => fixv (k.dY i))) ∧
  (∀ χ ∈ pX, χ.Realize fX) ∧ (∀ χ ∈ pY, χ.Realize gY) ∧
  ∀ c ∈ Cs, ¬ k.DX.Realize (Sum.elim z (Sum.elim (fun i => fixv (c i)) fun i => fixv (k.dX i))) ∧
    ¬ k.DY.Realize (Sum.elim z (Sum.elim (fun i => fixv (c i)) fun i => fixv (k.dY i)))

/-- The event for more tuples of fixed elements is smaller. -/
theorem EvChoice.holds_mono {k : EvChoice L l m} {pX pY : Finset (L.Formula (Fin l))}
    {Cs Cs' : Finset (Fin l → (opLang L l).Term Empty)} (h : Cs ⊆ Cs')
    {fixv : (opLang L l).Term Empty → 𝕄} {fX gY z : Fin l → 𝕄}
    (hk : k.holds pX pY Cs' fixv fX gY z) : k.holds pX pY Cs fixv fX gY z :=
  ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, fun c hc => hk.2.2.2.2 c (h hc)⟩

/-- A formula that is the conjunction of finitely many formulas. -/
theorem exists_formula_forall_mem {V : Type*} (S : Finset (L.Formula V)) :
    ∃ γ : L.Formula V, ∀ σ : V → 𝕄, γ.Realize σ ↔ ∀ ψ ∈ S, ψ.Realize σ :=
  ⟨Formula.iInf fun ψ : S => ψ.1, fun σ => by
    rw [Formula.realize_iInf]
    exact ⟨fun h ψ hψ => h ⟨ψ, hψ⟩, fun h ψ => h ψ.1 ψ.2⟩⟩

/-- The event of a choice as a formula in the variables of a scenario. -/
theorem EvChoice.exists_formula (k : EvChoice L l m) (pX pY : Finset (L.Formula (Fin l)))
    (Cs : Finset (Fin l → (opLang L l).Term Empty)) {I K : Type} (iX iY : I) (kz : K) :
    ∃ γ : L.Formula (Var L l m I K), ∀ σ : Var L l m I K → 𝕄, γ.Realize σ ↔
      k.holds pX pY Cs (fun t => σ (fixedVar t)) (fun i => σ (ptVar iX (k.f i)))
        (fun i => σ (ptVar iY (k.g i))) (fun c => σ (wVar kz c)) := by
  classical
  obtain ⟨A, hA⟩ := exists_formula_forall_mem (𝕄 := 𝕄)
    (pX.image fun χ => (χ.relabel fun i => ptVar iX (k.f i) : L.Formula (Var L l m I K)))
  obtain ⟨B, hB⟩ := exists_formula_forall_mem (𝕄 := 𝕄)
    (pY.image fun χ => (χ.relabel fun i => ptVar iY (k.g i) : L.Formula (Var L l m I K)))
  obtain ⟨N, hN⟩ := exists_formula_forall_mem (𝕄 := 𝕄)
    (Cs.image fun c => ((instW k.DX kz (Sum.elim (fun i => fixedVar (c i))
        fun i => fixedVar (k.dX i))).not ⊓
      (instW k.DY kz (Sum.elim (fun i => fixedVar (c i)) fun i => fixedVar (k.dY i))).not :
        L.Formula (Var L l m I K)))
  refine ⟨instW k.DX kz (Sum.elim (fun i => ptVar iX (k.f i)) fun i => fixedVar (k.dX i)) ⊓
    (instW k.DY kz (Sum.elim (fun i => ptVar iY (k.g i)) fun i => fixedVar (k.dY i)) ⊓
    (A ⊓ (B ⊓ N))), fun σ => ?_⟩
  have e : ∀ (x y : Fin l → Var L l m I K) {r : ℕ} (d : Fin r → Var L l m I K),
      (fun i => σ (Sum.elim x d i)) = Sum.elim (fun i => σ (x i)) fun i => σ (d i) := by
    intro x y r d
    funext i
    rcases i with i | i <;> rfl
  simp only [Formula.realize_inf, realize_instW, hA, hB, hN, forall_mem_image,
    Formula.realize_not, Formula.realize_relabel, EvChoice.holds]
  refine and_congr (by rw [e _ (fun i => ptVar iX (k.f i))])
    (and_congr (by rw [e _ (fun i => ptVar iY (k.g i))]) (and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun c => forall_congr' fun _ => ?_))))
  rw [e _ (fun i => fixedVar (c i)), e _ (fun i => fixedVar (c i))]

/-- A formula with parameters indexed by a finite type, written with parameters indexed by
`Fin r`. -/
theorem exists_fin_formula {δ : Type} [Finite δ] (D : L.Formula (Fin l ⊕ (Fin l ⊕ δ)))
    (d : δ → 𝕄) :
    ∃ (r : ℕ) (D' : L.Formula (Fin l ⊕ (Fin l ⊕ Fin r))) (d' : Fin r → 𝕄),
      (∀ i, ∃ i', d' i = d i') ∧ ∀ w c : Fin l → 𝕄,
        D'.Realize (Sum.elim w (Sum.elim c d')) ↔ D.Realize (Sum.elim w (Sum.elim c d)) := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin δ
  refine ⟨r, D.relabel (Sum.map id (Sum.map id e)), d ∘ e.symm, fun i => ⟨_, rfl⟩, fun w c => ?_⟩
  rw [Formula.realize_relabel]
  congr! 1
  funext x
  rcases x with x | x | x <;> simp

variable [Nonempty 𝕄] [𝕄 ⊨ T] {κ : Cardinal.{max u v}} {p : Set (L.Formula (Fin l))}
  {φ : L.Formula (Fin l ⊕ Fin m)} {lam C : ℝ} {st : Stages (𝕄 := 𝕄) p φ lam C}
  [Countable L.Symbols]

/-- **A witness that depends on both points.** -/
theorem exists_event (fr : Frame st) (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    (hdp : T.DpRankLE p 1)
    (hNIP : ∀ (α β : Type) [Finite α] [Finite β] (θ : L.Formula (α ⊕ β)),
      ∃ n, ¬ θ.HasIndependencePropertyAt 𝕄 n)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (pfin : ∀ r : ℕ, L.Formula (Fin l ⊕ (Fin l ⊕ Fin r)) → Finset (L.Formula (Fin l)))
    (hpfin : ∀ r D, (↑(pfin r D) : Set (L.Formula (Fin l))) ⊆ p) :
    ∃ (k : EvChoice L l m) (δ : ℝ), 0 < δ ∧
      ∀ Cs : Finset (Fin l → (opLang L l).Term Empty), ∀ᶠ j in (𝒰 : Filter ℕ),
        δ ≤ cprob (st.P j) (fun ω => k.holds (pfin k.rX k.DX) (pfin k.rY k.DY) Cs (fr.fix j)
          (fun i => fr.val j (st.X j ω) (k.f i)) (fun i => fr.val j (st.Y j ω) (k.g i))
          (st.Z j ω k.s)) := by
  classical
  by_contra hcon
  have hcon' : ∀ (k : EvChoice L l m) (δ : ℝ), 0 < δ →
      ∃ Cs : Finset (Fin l → (opLang L l).Term Empty), ∀ᶠ j in (𝒰 : Filter ℕ),
        cprob (st.P j) (fun ω => k.holds (pfin k.rX k.DX) (pfin k.rY k.DY) Cs (fr.fix j)
          (fun i => fr.val j (st.X j ω) (k.f i)) (fun i => fr.val j (st.Y j ω) (k.g i))
          (st.Z j ω k.s)) < δ := by
    intro k δ hδ
    by_contra h
    refine hcon ⟨k, δ, hδ, fun Cs => ?_⟩
    by_contra h'
    exact h ⟨Cs, (Ultrafilter.eventually_not.2 h').mono fun j hj => not_le.1 hj⟩
  obtain ⟨enc, henc⟩ := exists_injective_nat (EvChoice L l m)
  choose Cs hCs using fun k => hcon' k (1 / 4 / 2 ^ (enc k + 1)) (by positivity)
  obtain ⟨Γ, b, hbsum, hbev, hat⟩ :=
    exists_atom_system fr hκ h𝕄 hdp h𝒰 (η := 1 / 4) (by norm_num)
  choose F hF using fun k : EvChoice L l m => k.exists_formula (𝕄 := 𝕄) (pfin k.rX k.DX)
    (pfin k.rY k.DY) (Cs k) (I := Bool) (K := Bool × Bool) false true k.s
  have hFstage : ∀ (k : EvChoice L l m) (j : ℕ) (ω : st.Ω j),
      (F k).Realize ((fr.sys st.base).ev j ω) ↔
        k.holds (pfin k.rX k.DX) (pfin k.rY k.DY) (Cs k) (fr.fix j)
          (fun i => fr.val j (st.X j ω) (k.f i)) (fun i => fr.val j (st.Y j ω) (k.g i))
          (st.Z j ω k.s) := by
    intro k j ω
    rw [hF]
    have e1 : (fun t => (fr.sys st.base).ev j ω (fixedVar t)) = fr.fix j :=
      funext fun t => fr.ev_fixedVar st.base j ω t
    have e2 : (fun i => (fr.sys st.base).ev j ω (ptVar false (k.f i))) =
        fun i => fr.val j (st.X j ω) (k.f i) :=
      funext fun i => fr.ev_ptVar st.base j ω false (k.f i)
    have e3 : (fun i => (fr.sys st.base).ev j ω (ptVar true (k.g i))) =
        fun i => fr.val j (st.Y j ω) (k.g i) :=
      funext fun i => fr.ev_ptVar st.base j ω true (k.g i)
    rw [e1, e2, e3]
    rfl
  obtain ⟨σ, hσfam, hσ⟩ := (fr.sys st.base).exists_realize_likely h𝕄 hκ 𝒰
    (ι := EvChoice L l m ⊕ (Σ k, L.Formula (Fin l ⊕ Fin k)))
    (Sum.elim (fun k _ => (F k).not)
      fun i h => (Γ i h).relabel (Sum.elim fixedVar (wVar (false, false))))
    (Sum.elim (fun k => 1 / 4 / 2 ^ (enc k + 1)) b)
    (by
      rintro (k | i) H
      · refine (hCs k).mono fun j hj => le_of_lt (lt_of_le_of_lt ?_ hj)
        refine (cprob_mono (st.nonneg j) fun ω _ hω => ?_ : cprob (st.P j) _ ≤ _)
        obtain ⟨_, _, hh⟩ := hω
        have hh' : ¬ ((F k).not).Realize ((fr.sys st.base).ev j ω) := hh
        rw [Formula.realize_not, not_not, hFstage] at hh'
        exact hh'
      · refine (hbev i H).mono fun j hj => le_trans ?_ hj
        refine (cprob_mono (st.nonneg j) fun ω _ hω => ?_ : cprob (st.P j) _ ≤ _)
        obtain ⟨h, hh, hω⟩ := hω
        refine ⟨h, hh, fun hr => hω ?_⟩
        change ((Γ i h).relabel (Sum.elim fixedVar (wVar (false, false)))).Realize _
        rw [Formula.realize_relabel]
        convert hr using 1
        funext x
        rcases x with x | x
        · exact fr.ev_fixedVar st.base j ω x
        · rfl)
    (c := 1 / 2)
    (by
      intro I
      rw [← Finset.toLeft_disjSum_toRight (u := I), Finset.sum_disjSum]
      have h1 := RandSys.sum_div_two_pow_le_of_injective henc
        (by norm_num : (0 : ℝ) ≤ 1 / 4) I.toLeft
      have h2 := hbsum I.toRight
      simp only [Sum.elim_inl, Sum.elim_inr]
      linarith)
    (by norm_num)
  -- the models and the generically stable type
  have hmodM := fr.isModelSet_fixed st.base hσ
  have hmodX := fr.isModelSet_pt st.base hσ false
  have hmodY := fr.isModelSet_pt st.base hσ true
  obtain ⟨P, hPgs, hPu⟩ := fr.exists_gs_of_likely st.base hσ (false, false)
    (hat (fun t => σ (fixedVar t)) (fun c => σ (wVar (false, false) c)) fun i h => by
      have := hσfam (.inr i) h
      have h' : ((Γ i h).relabel (Sum.elim fixedVar (wVar (false, false)))).Realize σ := this
      rw [Formula.realize_relabel] at h'
      convert h' using 1
      funext x
      rcases x with x | x <;> rfl)
  have hPall : ∀ s : Bool × Bool, P.Realizes (fixedSet σ) fun c => σ (wVar s c) := fun s =>
    realizes_of_sameTypeOver hPu (sameTypeOver_of_forall fun n θ b hb =>
      fr.base_realize_iff h𝒰 hσ (false, false) s θ hb)
  have hpP : ∀ c : Fin l → 𝕄, P.Realizes (fixedSet σ) c → ∀ χ ∈ p, χ.Realize c := by
    intro c hc χ hχ
    have h1 := hPu.realize_iff (χ.relabel Sum.inl : L.Formula (Fin l ⊕ Empty)) Empty.elim
      fun i => i.elim
    have h2 := hc.realize_iff (χ.relabel Sum.inl : L.Formula (Fin l ⊕ Empty)) Empty.elim
      fun i => i.elim
    rw [Formula.realize_relabel, Sum.elim_comp_inl] at h1 h2
    exact h2.1 (h1.2 (fr.base_realize_p h𝒰 hσ hχ (false, false)))
  -- the witness that does not realize the type over the two larger models
  obtain ⟨s, hs1, hs2⟩ : ∃ s : Bool × Bool,
      (s.1 = true ↔ ¬ P.Contains φ fun c => σ (ptVar false (Term.var c))) ∧
      (s.2 = true ↔ ¬ P.Contains φ fun c => σ (ptVar true (Term.var c))) :=
    ⟨(decide _, decide _), decide_eq_true_iff, decide_eq_true_iff⟩
  have huX : ¬ P.Realizes (ptSet σ false) fun c => σ (wVar s c) := by
    intro h
    have h1 := h.realize_iff φ (fun c => σ (ptVar false (Term.var c)))
      fun i => ⟨Term.var i, rfl⟩
    rw [fr.base_realize_X hσ s, hs1] at h1
    exact iff_not_self h1
  have huY : ¬ P.Realizes (ptSet σ true) fun c => σ (wVar s c) := by
    intro h
    have h1 := h.realize_iff φ (fun c => σ (ptVar true (Term.var c)))
      fun i => ⟨Term.var i, rfl⟩
    rw [fr.base_realize_Y hσ s, hs2] at h1
    exact iff_not_self h1
  obtain ⟨δX, _, DX₀, dX₀, hdX₀, hnotX, hwitX⟩ := exists_formula_of_not_realizes hκ h𝕄 hdp
    (fixedSet_subset_ptSet σ false) (mk_ptSet_lt σ false hκ) hPgs
    (fun γ _ θ => hNIP γ (Fin l) θ) hpP (hPall s) huX
  obtain ⟨δY, _, DY₀, dY₀, hdY₀, hnotY, hwitY⟩ := exists_formula_of_not_realizes hκ h𝕄 hdp
    (fixedSet_subset_ptSet σ true) (mk_ptSet_lt σ true hκ) hPgs
    (fun γ _ θ => hNIP γ (Fin l) θ) hpP (hPall s) huY
  obtain ⟨rX, DX, dX', hdX', hDX⟩ := exists_fin_formula DX₀ dX₀
  obtain ⟨rY, DY, dY', hdY', hDY⟩ := exists_fin_formula DY₀ dY₀
  have hdXM : ∀ i, ∃ t : (opLang L l).Term Empty, σ (fixedVar t) = dX' i := fun i => by
    obtain ⟨i', hi'⟩ := hdX' i
    rw [hi']
    exact hdX₀ i'
  have hdYM : ∀ i, ∃ t : (opLang L l).Term Empty, σ (fixedVar t) = dY' i := fun i => by
    obtain ⟨i', hi'⟩ := hdY' i
    rw [hi']
    exact hdY₀ i'
  choose dX hdX using hdXM
  choose dY hdY using hdYM
  obtain ⟨cX, hcXN, hcXp, hcXD⟩ := hwitX (pfin rX DX) (hpfin rX DX)
  obtain ⟨cY, hcYN, hcYp, hcYD⟩ := hwitY (pfin rY DY) (hpfin rY DY)
  choose f hf using hcXN
  choose g hg using hcYN
  have e_dX : (fun i => σ (fixedVar (dX i))) = dX' := funext hdX
  have e_dY : (fun i => σ (fixedVar (dY i))) = dY' := funext hdY
  have e_f : (fun i => σ (ptVar false (f i))) = cX := funext hf
  have e_g : (fun i => σ (ptVar true (g i))) = cY := funext hg
  -- the event of this choice holds for the realization
  have hnot := hσfam (.inl ⟨s, rX, DX, dX, rY, DY, dY, f, g⟩) 0
  have hnot' : ¬ (F ⟨s, rX, DX, dX, rY, DY, dY, f, g⟩).Realize σ := hnot
  refine hnot' ((hF _ σ).2 ⟨?_, ?_, ?_, ?_, fun c _ => ⟨?_, ?_⟩⟩)
  · change DX.Realize (Sum.elim _ (Sum.elim (fun i => σ (ptVar false (f i)))
      fun i => σ (fixedVar (dX i))))
    rw [e_dX, e_f, hDX]
    exact hcXD
  · change DY.Realize (Sum.elim _ (Sum.elim (fun i => σ (ptVar true (g i)))
      fun i => σ (fixedVar (dY i))))
    rw [e_dY, e_g, hDY]
    exact hcYD
  · change ∀ χ ∈ pfin rX DX, χ.Realize fun i => σ (ptVar false (f i))
    rw [e_f]
    exact hcXp
  · change ∀ χ ∈ pfin rY DY, χ.Realize fun i => σ (ptVar true (g i))
    rw [e_g]
    exact hcYp
  · change ¬ DX.Realize (Sum.elim _ (Sum.elim (fun i => σ (fixedVar (c i)))
      fun i => σ (fixedVar (dX i))))
    rw [e_dX, hDX]
    have := (hPall s).realize_iff DX₀ (Sum.elim (fun i => σ (fixedVar (c i))) dX₀) (by
      rintro (i | i)
      · exact ⟨_, rfl⟩
      · exact hdX₀ i)
    rw [← this]
    exact hnotX _
  · change ¬ DY.Realize (Sum.elim _ (Sum.elim (fun i => σ (fixedVar (c i)))
      fun i => σ (fixedVar (dY i))))
    rw [e_dY, hDY]
    have := (hPall s).realize_iff DY₀ (Sum.elim (fun i => σ (fixedVar (c i))) dY₀) (by
      rintro (i | i)
      · exact ⟨_, rfl⟩
      · exact hdY₀ i)
    rw [← this]
    exact hnotY _

end P0158
