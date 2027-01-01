module

public import Formalized.P0158.ChainSc

/-!
# The two ends of the random walk are related by a formula

Let `k : P0158.EvChoice L l m` be a choice whose event has a probability of at least `δ > 0` at
almost all stages, for every finite set of tuples of fixed elements (see `P0158.exists_event`).
`P0158.exists_ends` says: for the random walk with `2 * m' + 2` members there are a formula
`θ(v; w, z)`, fixed elements `dθ` as parameters `z` and a number `γ > 0` such that, for every
finite set `Cs` of tuples of fixed elements, at almost all stages with probability at least `γ`

* `θ(Z'; Z, dθ)` is true, where `Z` is the witness of the first member and `Z'` the witness of the
  last member, and
* `θ(c; Z, dθ)` is false for all `c` in `Cs`.

This is the event `P0158.endRel`.

For the proof suppose that this is false for all `θ` and `dθ`. Then in the limit the witnesses of
all members realize generically stable types over the model `M` of the fixed elements, the events
of `k` hold for all members, and two neighbours are dependent, because they have a point in
common. Since the witnesses realize `p`, dependence is transitive, and the first and the last
witness are dependent. This gives a formula `θ`.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Filter Cardinal Finset FiniteEntropy

namespace P0158

variable {L : Language.{u, v}} {T : L.Theory} {𝕄 : Type (max u v)} [L.Structure 𝕄] {l m : ℕ}

/-- The relation between the two ends: `θ(z'; z, dθ)` is true, and `θ(c; z, dθ)` is false for all
`c` in `Cs`. -/
def endRel {r : ℕ} (θ : L.Formula (Fin l ⊕ (Fin l ⊕ Fin r))) (dθ : Fin r → (opLang L l).Term Empty)
    (Cs : Finset (Fin l → (opLang L l).Term Empty)) (fixv : (opLang L l).Term Empty → 𝕄)
    (zlast zfirst : Fin l → 𝕄) : Prop :=
  θ.Realize (Sum.elim zlast (Sum.elim zfirst fun i => fixv (dθ i))) ∧
  ∀ c ∈ Cs, ¬ θ.Realize (Sum.elim (fun i => fixv (c i)) (Sum.elim zfirst fun i => fixv (dθ i)))

/-- The relation between the two ends as a formula in the variables of a scenario. -/
theorem exists_endRel_formula {r : ℕ} (θ : L.Formula (Fin l ⊕ (Fin l ⊕ Fin r)))
    (dθ : Fin r → (opLang L l).Term Empty) (Cs : Finset (Fin l → (opLang L l).Term Empty))
    {I K : Type} (klast kfirst : K) :
    ∃ γ : L.Formula (Var L l m I K), ∀ σ : Var L l m I K → 𝕄, γ.Realize σ ↔
      endRel θ dθ Cs (fun t => σ (fixedVar t)) (fun c => σ (wVar klast c))
        (fun c => σ (wVar kfirst c)) := by
  classical
  obtain ⟨N, hN⟩ := exists_formula_forall_mem (𝕄 := 𝕄)
    (Cs.image fun c => ((θ.relabel (Sum.elim (fun i => fixedVar (c i))
      (Sum.elim (wVar kfirst) fun i => fixedVar (dθ i)))).not : L.Formula (Var L l m I K)))
  refine ⟨instW θ klast (Sum.elim (wVar kfirst) fun i => fixedVar (dθ i)) ⊓ N, fun σ => ?_⟩
  have e1 : (fun i => σ (Sum.elim (wVar kfirst) (fun i => fixedVar (dθ i)) i)) =
      Sum.elim (fun c => σ (wVar kfirst c)) fun i => σ (fixedVar (dθ i)) := by
    funext i
    rcases i with i | i <;> rfl
  have e2 : ∀ c : Fin l → (opLang L l).Term Empty,
      σ ∘ Sum.elim (fun i => fixedVar (c i)) (Sum.elim (wVar kfirst) fun i => fixedVar (dθ i)) =
      Sum.elim (fun i => σ (fixedVar (c i)))
        (Sum.elim (fun c => σ (wVar kfirst c)) fun i => σ (fixedVar (dθ i))) := by
    intro c
    funext i
    rcases i with i | i | i <;> rfl
  rw [Formula.realize_inf, realize_instW, hN, e1]
  refine and_congr Iff.rfl ⟨fun h c hc => ?_, fun h ψ hψ => ?_⟩
  · have := h _ (mem_image_of_mem _ hc)
    rw [Formula.realize_not, Formula.realize_relabel, e2] at this
    exact this
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hψ
    rw [Formula.realize_not, Formula.realize_relabel, e2]
    exact h c hc

/-- If a formula `D(w; c, d)` over a model `M` is false for a realization `u` of a definable
type over `M` and all `c` in `M`, then no instance `D(w; c, d)` belongs to the type. -/
theorem not_contains_of_forall_not_realize {M : Set 𝕄} [IsModelSet L M]
    {q : L.GlobalType 𝕄 (Fin l)} (hq : q.IsDefinableOver M) {r : ℕ}
    (D : L.Formula (Fin l ⊕ (Fin l ⊕ Fin r))) {d : Fin r → 𝕄} (hd : ∀ i, d i ∈ M)
    {u : Fin l → 𝕄} (hu : q.Realizes M u)
    (h : ∀ c : Fin l → 𝕄, (∀ i, c i ∈ M) → ¬ D.Realize (Sum.elim u (Sum.elim c d)))
    (c : Fin l → 𝕄) : ¬ q.Contains D (Sum.elim c d) := by
  intro hc
  obtain ⟨m', ψ, e, he, hψ⟩ := hq.exists_formula D
  have h1 := (hψ (Sum.elim c d)).1 hc
  obtain ⟨c', hc'M, hc'⟩ := IsModelSet.exists_realize (M := M)
    (ψ.relabel (Sum.elim (Sum.elim Sum.inl fun i => Sum.inr (Sum.inl i))
      fun i => Sum.inr (Sum.inr i)) : L.Formula (Fin l ⊕ (Fin r ⊕ Fin m')))
    (b := Sum.elim d e) (by
      rintro (i | i)
      · exact hd i
      · exact he i) (a := c) (by
      rw [Formula.realize_relabel]
      convert h1 using 1
      funext x
      rcases x with (x | x) | x <;> rfl)
  rw [Formula.realize_relabel] at hc'
  have h2 : ψ.Realize (Sum.elim (Sum.elim c' d) e) := by
    convert hc' using 1
    funext x
    rcases x with (x | x) | x <;> rfl
  have h3 := (hψ (Sum.elim c' d)).2 h2
  exact h c' hc'M ((hu.realize_iff D (Sum.elim c' d) (by
    rintro (i | i)
    · exact hc'M i
    · exact hd i)).1 h3)

/-- **A formula that shows dependence.** Let `q` be definable over the model `M`, and let `u`
realize `q` over `M`, but not over `M` and the tuple `u'`. Then there is a formula `θ(v; w, z)`
with parameters `d` in `M` such that `θ(u'; u, d)` is true and `θ(c; u, d)` is false for all
`c` in `M`. -/
theorem exists_theta {M : Set 𝕄} [IsModelSet L M] (hM : M.Nonempty)
    {q : L.GlobalType 𝕄 (Fin l)} (hq : q.IsDefinableOver M) {u u' : Fin l → 𝕄}
    (hu : q.Realizes M u) (hnot : ¬ q.Realizes (M ∪ Set.range u') u) :
    ∃ (r : ℕ) (θ : L.Formula (Fin l ⊕ (Fin l ⊕ Fin r))) (d : Fin r → 𝕄), (∀ i, d i ∈ M) ∧
      θ.Realize (Sum.elim u' (Sum.elim u d)) ∧
      ∀ c : Fin l → 𝕄, (∀ i, c i ∈ M) → ¬ θ.Realize (Sum.elim c (Sum.elim u d)) := by
  classical
  obtain ⟨ψ, hψc, hψr⟩ : ∃ ψ : L.Formula (Fin l ⊕ ↥(M ∪ Set.range u')),
      q.Contains ψ (fun c => (c : 𝕄)) ∧ ¬ ψ.Realize (Sum.elim u fun c => (c : 𝕄)) := by
    by_contra hcon
    exact hnot fun ψ hψ => by
      by_contra h
      exact hcon ⟨ψ, hψ, h⟩
  obtain ⟨n, χ, e, he, hχ⟩ := Formula.exists_fin_parameters ψ
  obtain ⟨m₀, hm₀⟩ := hM
  have hidx : ∀ i, e i ∉ M → ∃ c, u' c = e i := fun i hi => (he i).resolve_left hi
  choose idx hidx using hidx
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Fin l ⊕ Fin n,
      ∀ i, g i = if h : e i ∈ M then Sum.inr i else Sum.inl (idx i h) := ⟨_, fun _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin n → 𝕄, ∀ i, d i = if e i ∈ M then e i else m₀ :=
    ⟨_, fun _ => rfl⟩
  have hdM : ∀ i, d i ∈ M := fun i => by
    rw [hd]
    split_ifs with h
    · exact h
    · exact hm₀
  have hge : ∀ i, Sum.elim u' d (g i) = e i := fun i => by
    rw [hg]
    by_cases h : e i ∈ M
    · rw [dite_eq_left h, Sum.elim_inr, hd, ite_eq_left h]
    · rw [dite_eq_right h, Sum.elim_inl, hidx i h]
  have hρ : ∀ w : Fin l → 𝕄, (χ.relabel (Sum.map id g) :
      L.Formula (Fin l ⊕ (Fin l ⊕ Fin n))).Realize (Sum.elim w (Sum.elim u' d)) ↔
      χ.Realize (Sum.elim w e) := by
    intro w
    rw [Formula.realize_relabel]
    congr! 1
    funext x
    rcases x with x | x
    · rfl
    · exact hge x
  have hcont : q.Contains (χ.relabel (Sum.map id g) : L.Formula (Fin l ⊕ (Fin l ⊕ Fin n)))
      (Sum.elim u' d) :=
    (GlobalType.contains_congr fun a => (hρ a).trans (hχ a)).2 hψc
  have hnr : ¬ (χ.relabel (Sum.map id g) :
      L.Formula (Fin l ⊕ (Fin l ⊕ Fin n))).Realize (Sum.elim u (Sum.elim u' d)) := fun h =>
    hψr ((hχ u).1 ((hρ u).1 h))
  obtain ⟨m', ψd, e', he', hψd⟩ := hq.exists_formula
    (χ.relabel (Sum.map id g) : L.Formula (Fin l ⊕ (Fin l ⊕ Fin n)))
  obtain ⟨θ, hθ⟩ : ∃ θ : L.Formula (Fin l ⊕ (Fin l ⊕ Fin (n + m'))),
      ∀ (v w : Fin l → 𝕄) (z : Fin n → 𝕄) (z' : Fin m' → 𝕄),
        θ.Realize (Sum.elim v (Sum.elim w (Sum.elim z z' ∘ finSumFinEquiv.symm))) ↔
          ψd.Realize (Sum.elim (Sum.elim v z) z') ∧
          ¬ (χ.relabel (Sum.map id g) :
            L.Formula (Fin l ⊕ (Fin l ⊕ Fin n))).Realize (Sum.elim w (Sum.elim v z)) := by
    refine ⟨(ψd.relabel (Sum.elim (Sum.elim (fun v => Sum.inl v)
        fun i => Sum.inr (Sum.inr (finSumFinEquiv (Sum.inl i))))
        fun i => Sum.inr (Sum.inr (finSumFinEquiv (Sum.inr i))))) ⊓
      ((χ.relabel (Sum.map id g) : L.Formula (Fin l ⊕ (Fin l ⊕ Fin n))).relabel
        (Sum.elim (fun w => Sum.inr (Sum.inl w)) (Sum.elim (fun v => Sum.inl v)
          fun i => Sum.inr (Sum.inr (finSumFinEquiv (Sum.inl i)))))).not, fun v w z z' => ?_⟩
    rw [Formula.realize_inf, Formula.realize_not, Formula.realize_relabel,
      Formula.realize_relabel]
    refine and_congr ?_ (not_congr ?_)
    · congr! 1
      funext x
      rcases x with (x | x) | x <;> simp
    · congr! 1
      funext x
      rcases x with x | x | x <;> simp
  refine ⟨n + m', θ, Sum.elim d e' ∘ finSumFinEquiv.symm, fun i => ?_, ?_, fun c hc => ?_⟩
  · rcases h : finSumFinEquiv.symm i with x | x
    · simp only [Function.comp, h, Sum.elim_inl]
      exact hdM x
    · simp only [Function.comp, h, Sum.elim_inr]
      exact he' x
  · rw [hθ]
    exact ⟨(hψd _).1 hcont, hnr⟩
  · rw [hθ]
    rintro ⟨h1, h2⟩
    exact h2 ((hu.realize_iff _ (Sum.elim c d) (by
      rintro (i | i)
      · exact hc i
      · exact hdM i)).1 ((hψd _).2 h1))

variable [Nonempty 𝕄] [𝕄 ⊨ T] {κ : Cardinal.{max u v}} {p : Set (L.Formula (Fin l))}
  {φ : L.Formula (Fin l ⊕ Fin m)} {lam C : ℝ} {st : Stages (𝕄 := 𝕄) p φ lam C}
  [Countable L.Symbols]

/-- **The two ends of the random walk are related by a formula.** -/
theorem exists_ends (fr : Frame st) (hκ : ℵ₀ < κ) (h𝕄 : L.IsSaturated κ 𝕄)
    (hdp : T.DpRankLE p 1)
    (hNIP : ∀ (α β : Type) [Finite α] [Finite β] (θ : L.Formula (α ⊕ β)),
      ∃ n, ¬ θ.HasIndependencePropertyAt 𝕄 n)
    {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
    (pfin : ∀ r : ℕ, L.Formula (Fin l ⊕ (Fin l ⊕ Fin r)) → Finset (L.Formula (Fin l)))
    (hpfin : ∀ (r : ℕ) (D : L.Formula (Fin l ⊕ (Fin l ⊕ Fin r))) (A : Set 𝕄), #A < κ →
      ∀ d : Fin r → 𝕄, (∀ i, d i ∈ A) → ∀ q q' : L.GlobalType 𝕄 (Fin l),
      q.IsGenericallyStableOver A → q'.IsGenericallyStableOver A →
      (∀ c : Fin l → 𝕄, ¬ q.Contains D (Sum.elim c d)) →
      (∀ c : Fin l → 𝕄, ¬ q'.Contains D (Sum.elim c d)) →
      ∀ u u' : Fin l → 𝕄, q.Realizes A u → q'.Realizes (A ∪ Set.range u) u' →
      ∀ c : Fin l → 𝕄, (∀ χ ∈ pfin r D, χ.Realize c) → D.Realize (Sum.elim u (Sum.elim c d)) →
        ¬ D.Realize (Sum.elim u' (Sum.elim c d)))
    (k : EvChoice L l m) {δ : ℝ} (hδ : 0 < δ)
    (hk : ∀ Cs : Finset (Fin l → (opLang L l).Term Empty), ∀ᶠ j in (𝒰 : Filter ℕ),
      δ ≤ cprob (st.P j) (fun ω => k.holds (pfin k.rX k.DX) (pfin k.rY k.DY) Cs (fr.fix j)
        (fun i => fr.val j (st.X j ω) (k.f i)) (fun i => fr.val j (st.Y j ω) (k.g i))
        (st.Z j ω k.s)))
    (m' : ℕ) :
    ∃ (r : ℕ) (θ : L.Formula (Fin l ⊕ (Fin l ⊕ Fin r))) (dθ : Fin r → (opLang L l).Term Empty)
      (γ : ℝ), 0 < γ ∧ ∀ Cs : Finset (Fin l → (opLang L l).Term Empty),
        ∀ᶠ j in (𝒰 : Filter ℕ),
          γ ≤ cprob (Chain.weight (st.P j) (st.X j) (st.Y j) (2 * m' + 1)) (fun c =>
            endRel θ dθ Cs (fr.fix j)
              (st.Z j (Chain.coord (2 * m' + 1) (2 * m' + 1) c) k.s)
              (st.Z j (Chain.coord (2 * m' + 1) 0 c) k.s)) := by
  classical
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = 2 * m' := ⟨_, rfl⟩
  rw [← hN₀]
  -- the probability that the event holds for all members
  have hδ1 : δ ≤ 1 := by
    obtain ⟨j, hj⟩ := (hk ∅).exists
    exact hj.trans (cprob_le_one (st.nonneg j) (st.sum_one j) _)
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = δ ^ (2 * (m' + 1)) := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := hδ' ▸ pow_pos hδ _
  have hδ'1 : δ' ≤ 1 := hδ' ▸ pow_le_one₀ hδ.le hδ1
  by_contra hcon
  have hcon' : ∀ (κ' : Σ r : ℕ, L.Formula (Fin l ⊕ (Fin l ⊕ Fin r)) ×
      (Fin r → (opLang L l).Term Empty)) (γ : ℝ), 0 < γ →
      ∃ Cs : Finset (Fin l → (opLang L l).Term Empty), ∀ᶠ j in (𝒰 : Filter ℕ),
        cprob (Chain.weight (st.P j) (st.X j) (st.Y j) (N₀ + 1)) (fun c =>
          endRel κ'.2.1 κ'.2.2 Cs (fr.fix j) (st.Z j (Chain.coord (N₀ + 1) (N₀ + 1) c) k.s)
            (st.Z j (Chain.coord (N₀ + 1) 0 c) k.s)) < γ := by
    intro κ' γ hγ
    by_contra h
    refine hcon ⟨κ'.1, κ'.2.1, κ'.2.2, γ, hγ, fun Cs => ?_⟩
    by_contra h'
    exact h ⟨Cs, (Ultrafilter.eventually_not.2 h').mono fun j hj => not_le.1 hj⟩
  obtain ⟨enc, henc⟩ := exists_injective_nat (Σ r : ℕ, L.Formula (Fin l ⊕ (Fin l ⊕ Fin r)) ×
    (Fin r → (opLang L l).Term Empty))
  choose CsR hCsR using fun κ' => hcon' κ' (δ' / 4 / 2 ^ (enc κ' + 1)) (by positivity)
  obtain ⟨Γ, b, hbsum, hbev, hat⟩ := exists_atom_system fr hκ h𝕄 hdp h𝒰
    (η := δ' / 4 / ((N₀ + 1 : ℕ) + 1)) (by positivity)
  have hb0 : ∀ a, 0 ≤ b a := fun a => by
    obtain ⟨j, hj⟩ := (hbev a 0).exists
    exact (cprob_nonneg (st.nonneg j) _).trans hj
  obtain ⟨cenum, hcenum⟩ := exists_surjective_nat (Fin l → (opLang L l).Term Empty)
  -- the formulas
  choose RF hRF using fun κ' : Σ r : ℕ, L.Formula (Fin l ⊕ (Fin l ⊕ Fin r)) ×
      (Fin r → (opLang L l).Term Empty) =>
    exists_endRel_formula (𝕄 := 𝕄) (m := m) κ'.2.1 κ'.2.2 (CsR κ')
      (I := Fin (N₀ + 1 + 1) × Bool) (K := Fin (N₀ + 1 + 1) × Bool)
      (⟨N₀ + 1, Nat.lt_succ_self _⟩, true) (⟨0, Nat.succ_pos _⟩, true)
  choose HF hHF using fun (h : ℕ) (i : Fin (N₀ + 1 + 1)) =>
    k.exists_formula (𝕄 := 𝕄) (pfin k.rX k.DX) (pfin k.rY k.DY) ((range h).image cenum)
      (I := Fin (N₀ + 1 + 1) × Bool) (K := Fin (N₀ + 1 + 1) × Bool) (i, false) (i, true)
      (i, true)
  choose GF hGF using fun h : ℕ => exists_formula_forall_mem (𝕄 := 𝕄) (univ.image (HF h))
  have hRFstage : ∀ (κ' : Σ r : ℕ, L.Formula (Fin l ⊕ (Fin l ⊕ Fin r)) ×
      (Fin r → (opLang L l).Term Empty)) (j : ℕ) (c : Chain (st.Ω j) (N₀ + 1)),
      (RF κ').Realize ((fr.sys (st.chainSc (N₀ + 1) k.s)).ev j c) ↔
        endRel κ'.2.1 κ'.2.2 (CsR κ') (fr.fix j)
          (st.Z j (Chain.coord (N₀ + 1) (N₀ + 1) c) k.s)
          (st.Z j (Chain.coord (N₀ + 1) 0 c) k.s) := by
    intro κ' j c
    rw [hRF]
    have e1 : (fun t => (fr.sys (st.chainSc (N₀ + 1) k.s)).ev j c (fixedVar t)) = fr.fix j :=
      funext fun t => fr.ev_fixedVar (st.chainSc (N₀ + 1) k.s) j c t
    rw [e1]
    rfl
  have hHFstage : ∀ (h : ℕ) (i : Fin (N₀ + 1 + 1)) (j : ℕ) (c : Chain (st.Ω j) (N₀ + 1)),
      (HF h i).Realize ((fr.sys (st.chainSc (N₀ + 1) k.s)).ev j c) ↔
        k.holds (pfin k.rX k.DX) (pfin k.rY k.DY) ((range h).image cenum) (fr.fix j)
          (fun x => fr.val j (st.X j (Chain.coord (N₀ + 1) i c)) (k.f x))
          (fun x => fr.val j (st.Y j (Chain.coord (N₀ + 1) i c)) (k.g x))
          (st.Z j (Chain.coord (N₀ + 1) i c) k.s) := by
    intro h i j c
    rw [hHF]
    have e1 : (fun t => (fr.sys (st.chainSc (N₀ + 1) k.s)).ev j c (fixedVar t)) = fr.fix j :=
      funext fun t => fr.ev_fixedVar (st.chainSc (N₀ + 1) k.s) j c t
    have e2 : (fun x => (fr.sys (st.chainSc (N₀ + 1) k.s)).ev j c (ptVar (i, false) (k.f x))) =
        fun x => fr.val j (st.X j (Chain.coord (N₀ + 1) i c)) (k.f x) :=
      funext fun x => fr.ev_ptVar (st.chainSc (N₀ + 1) k.s) j c (i, false) (k.f x)
    have e3 : (fun x => (fr.sys (st.chainSc (N₀ + 1) k.s)).ev j c (ptVar (i, true) (k.g x))) =
        fun x => fr.val j (st.Y j (Chain.coord (N₀ + 1) i c)) (k.g x) :=
      funext fun x => fr.ev_ptVar (st.chainSc (N₀ + 1) k.s) j c (i, true) (k.g x)
    rw [e1, e2, e3]
    rfl
  obtain ⟨σ, hσfam, hσ⟩ := (fr.sys (st.chainSc (N₀ + 1) k.s)).exists_realize_likely h𝕄 hκ 𝒰
    (ι := (Σ r : ℕ, L.Formula (Fin l ⊕ (Fin l ⊕ Fin r)) × (Fin r → (opLang L l).Term Empty)) ⊕
      ((Fin (N₀ + 1 + 1) × (Σ k', L.Formula (Fin l ⊕ Fin k'))) ⊕ Unit))
    (Sum.elim (fun κ' _ => (RF κ').not) (Sum.elim
      (fun ia h => (Γ ia.2 h).relabel (Sum.elim fixedVar (wVar (ia.1, false))))
      fun _ h => GF h))
    (Sum.elim (fun κ' => δ' / 4 / 2 ^ (enc κ' + 1))
      (Sum.elim (fun ia => b ia.2) fun _ => 1 - δ'))
    (by
      rintro (κ' | ia | _) H
      · refine (hCsR κ').mono fun j hj => le_of_lt (lt_of_le_of_lt ?_ hj)
        refine (cprob_mono (Chain.weight_nonneg (st.nonneg j) _) fun c _ hc => ?_ :
          cprob (Chain.weight (st.P j) (st.X j) (st.Y j) (N₀ + 1)) _ ≤ _)
        obtain ⟨_, _, hh⟩ := hc
        have hh' : ¬ ((RF κ').not).Realize ((fr.sys (st.chainSc (N₀ + 1) k.s)).ev j c) := hh
        rw [Formula.realize_not, not_not, hRFstage] at hh'
        exact hh'
      · refine (hbev ia.2 H).mono fun j hj => le_trans ?_ hj
        have h1 : cprob (Chain.weight (st.P j) (st.X j) (st.Y j) (N₀ + 1)) (fun c => ∃ h ≤ H,
            ¬ ((Γ ia.2 h).relabel (Sum.elim fixedVar (wVar (ia.1, false)))).Realize
              ((fr.sys (st.chainSc (N₀ + 1) k.s)).ev j c)) ≤
            cprob (Chain.weight (st.P j) (st.X j) (st.Y j) (N₀ + 1)) (fun c =>
              (fun ω => ∃ h ≤ H, ¬ (Γ ia.2 h).Realize
                (Sum.elim (fr.fix j) (st.Z j ω (false, false))))
                (Chain.coord (N₀ + 1) ia.1 c)) :=
          cprob_mono (Chain.weight_nonneg (st.nonneg j) _) fun c _ hc => by
            obtain ⟨h, hh, hc⟩ := hc
            refine ⟨h, hh, fun hr => hc ?_⟩
            rw [Formula.realize_relabel]
            convert hr using 1
            funext x
            rcases x with x | x
            · exact fr.ev_fixedVar (st.chainSc (N₀ + 1) k.s) j c x
            · rfl
        exact h1.trans_eq (Chain.cprob_coord (X := st.X j) (Y := st.Y j) (st.nonneg j)
          (N₀ + 1) ia.1 fun ω => ∃ h ≤ H, ¬ (Γ ia.2 h).Realize
            (Sum.elim (fr.fix j) (st.Z j ω (false, false))))
      · filter_upwards [hk ((range H).image cenum)] with j hj
        have hall := Chain.pow_le_sum_weight_allIn (P := st.P j) (X := st.X j) (Y := st.Y j)
          (E := fun ω => k.holds (pfin k.rX k.DX) (pfin k.rY k.DY) ((range H).image cenum)
            (fr.fix j) (fun i => fr.val j (st.X j ω) (k.f i))
            (fun i => fr.val j (st.Y j ω) (k.g i)) (st.Z j ω k.s))
          (st.nonneg j) (st.sum_one j) m'
        rw [← hN₀] at hall
        have h2 : δ' ≤ cprob (Chain.weight (st.P j) (st.X j) (st.Y j) (N₀ + 1))
            (Chain.AllIn (fun ω => k.holds (pfin k.rX k.DX) (pfin k.rY k.DY)
              ((range H).image cenum) (fr.fix j) (fun i => fr.val j (st.X j ω) (k.f i))
              (fun i => fr.val j (st.Y j ω) (k.g i)) (st.Z j ω k.s)) (N₀ + 1)) := by
          rw [hδ']
          refine (pow_le_pow_left₀ hδ.le hj _).trans ?_
          rw [cprob_eq_prob, cprob_eq_prob]
          exact hall
        have h3 : cprob (Chain.weight (st.P j) (st.X j) (st.Y j) (N₀ + 1)) (fun c => ∃ h ≤ H,
            ¬ (GF h).Realize ((fr.sys (st.chainSc (N₀ + 1) k.s)).ev j c)) ≤
            cprob (Chain.weight (st.P j) (st.X j) (st.Y j) (N₀ + 1))
              (fun c => ¬ Chain.AllIn (fun ω => k.holds (pfin k.rX k.DX) (pfin k.rY k.DY)
                ((range H).image cenum) (fr.fix j) (fun i => fr.val j (st.X j ω) (k.f i))
                (fun i => fr.val j (st.Y j ω) (k.g i)) (st.Z j ω k.s)) (N₀ + 1) c) :=
          cprob_mono (Chain.weight_nonneg (st.nonneg j) _) fun c _ hc hallc => by
            obtain ⟨h, hh, hc⟩ := hc
            refine hc ((hGF h _).2 fun ψ hψ => ?_)
            obtain ⟨i, -, rfl⟩ := mem_image.1 hψ
            rw [hHFstage]
            exact EvChoice.holds_mono (image_subset_image (range_subset_range.2 hh))
              (Chain.AllIn.fromEnd _ _ c hallc)
        have h4 := cprob_add_cprob_not
          (Chain.sum_weight (X := st.X j) (Y := st.Y j) (st.nonneg j) (st.sum_one j) (N₀ + 1))
          (Chain.AllIn (fun ω => k.holds (pfin k.rX k.DX) (pfin k.rY k.DY)
            ((range H).image cenum) (fr.fix j) (fun i => fr.val j (st.X j ω) (k.f i))
            (fun i => fr.val j (st.Y j ω) (k.g i)) (st.Z j ω k.s)) (N₀ + 1))
        have h5 : cprob (Chain.weight (st.P j) (st.X j) (st.Y j) (N₀ + 1)) (fun c => ∃ h ≤ H,
            ¬ (GF h).Realize ((fr.sys (st.chainSc (N₀ + 1) k.s)).ev j c)) ≤ 1 - δ' := by
          linarith
        exact h5)
    (c := 1 - δ' / 2)
    (by
      intro I
      rw [← Finset.toLeft_disjSum_toRight (u := I), Finset.sum_disjSum]
      have hR : ∑ x ∈ I.toRight, Sum.elim (fun ia : Fin (N₀ + 1 + 1) ×
          (Σ k', L.Formula (Fin l ⊕ Fin k')) => b ia.2) (fun _ : Unit => 1 - δ') x ≤
          δ' / 4 + (1 - δ') := by
        rw [← Finset.toLeft_disjSum_toRight (u := I.toRight), Finset.sum_disjSum]
        simp only [Sum.elim_inl, Sum.elim_inr]
        have h2 := sum_snd_le hb0 hbsum I.toRight.toLeft
        have h2' : (((N₀ + 1 : ℕ) : ℝ) + 1) * (δ' / 4 / (((N₀ + 1 : ℕ) : ℝ) + 1)) = δ' / 4 := by
          field_simp
        have h3 : ∑ _x ∈ I.toRight.toRight, (1 - δ') ≤ 1 - δ' := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : (I.toRight.toRight.card : ℝ) ≤ 1 := by
            exact_mod_cast (card_le_univ _).trans (by simp)
          nlinarith
        linarith
      have h1 := RandSys.sum_div_two_pow_le_of_injective henc
        (by positivity : (0 : ℝ) ≤ δ' / 4) I.toLeft
      simp only [Sum.elim_inl, Sum.elim_inr] at hR ⊢
      linarith)
    (by linarith)
  -- the model of the fixed elements and the witnesses of the members
  have hmodM := fr.isModelSet_fixed (st.chainSc (N₀ + 1) k.s) hσ
  have hMlt := mk_fixedSet_lt σ hκ
  have hMne : (fixedSet σ).Nonempty := ⟨_, ⟨Classical.arbitrary _, rfl⟩⟩
  have hNIP' : ∀ (γ : Type) [Finite γ] (θ' : L.Formula (γ ⊕ Fin l)),
      ∃ n, ¬ θ'.HasIndependencePropertyAt 𝕄 n := fun γ _ θ' => hNIP γ (Fin l) θ'
  have hsame : ∀ i : Fin (N₀ + 1 + 1), L.SameTypeOver (fixedSet σ)
      (fun c => σ (wVar (i, false) c)) (fun c => σ (wVar (i, true) c)) := by
    intro i
    refine sameTypeOver_of_forall fun n θ' b hb => ?_
    choose ts hts using hb
    obtain rfl : b = fun x => σ (fixedVar (ts x)) := funext fun x => (hts x).symm
    rw [← realize_instW, ← realize_instW, ← Formula.realize_iff]
    refine hσ _ fun ε hε => ?_
    refine ((st.indist n θ' ε hε).filter_mono h𝒰).mono fun j hj => ?_
    refine le_trans ?_ (hj fun x => fr.fix j (ts x))
    have h1 : cprob (Chain.weight (st.P j) (st.X j) (st.Y j) (N₀ + 1)) (fun c =>
        ¬ ((instW θ' (i, false) fun x => fixedVar (ts x)).iff
          (instW θ' (i, true) fun x => fixedVar (ts x))).Realize
            ((fr.sys (st.chainSc (N₀ + 1) k.s)).ev j c)) ≤
        cprob (Chain.weight (st.P j) (st.X j) (st.Y j) (N₀ + 1)) (fun c =>
          (fun ω => ∃ s s', ¬ (θ'.Realize (Sum.elim (st.Z j ω s) fun x => fr.fix j (ts x)) ↔
            θ'.Realize (Sum.elim (st.Z j ω s') fun x => fr.fix j (ts x))))
            (Chain.coord (N₀ + 1) i c)) :=
      cprob_mono (Chain.weight_nonneg (st.nonneg j) _) fun c _ hc =>
        ⟨(false, false), k.s, fun hiff => hc (Formula.realize_iff.2
          (((fr.realize_instW_fixed (st.chainSc (N₀ + 1) k.s) j c θ' (i, false) ts).trans
            hiff).trans
            (fr.realize_instW_fixed (st.chainSc (N₀ + 1) k.s) j c θ' (i, true) ts).symm))⟩
    exact h1.trans_eq (Chain.cprob_coord (X := st.X j) (Y := st.Y j) (st.nonneg j)
      (N₀ + 1) i fun ω => ∃ s s',
        ¬ (θ'.Realize (Sum.elim (st.Z j ω s) fun x => fr.fix j (ts x)) ↔
          θ'.Realize (Sum.elim (st.Z j ω s') fun x => fr.fix j (ts x))))
  have hp_us : ∀ (i : Fin (N₀ + 1 + 1)) (χ : L.Formula (Fin l)), χ ∈ p →
      χ.Realize fun c => σ (wVar (i, true) c) := by
    intro i χ hχ
    have := fr.realize_of_eventually (st.chainSc (N₀ + 1) k.s) hσ
      (ψ := χ.relabel (wVar (i, true)))
      (((st.realize_p χ hχ).filter_mono h𝒰).mono fun j hj c => by
        rw [Formula.realize_relabel]
        exact hj (Chain.coord (N₀ + 1) i c) k.s)
    rwa [Formula.realize_relabel] at this
  have hgs : ∀ i : Fin (N₀ + 1 + 1), ∃ Pi : L.GlobalType 𝕄 (Fin l),
      Pi.IsGenericallyStableOver (fixedSet σ) ∧
      Pi.Realizes (fixedSet σ) fun c => σ (wVar (i, false) c) := fun i =>
    fr.exists_gs_of_likely (st.chainSc (N₀ + 1) k.s) hσ (i, false)
      (hat (fun t => σ (fixedVar t)) (fun c => σ (wVar (i, false) c)) fun a h => by
        have h' : ((Γ a h).relabel (Sum.elim fixedVar (wVar (i, false)))).Realize σ :=
          hσfam (.inr (.inl (i, a))) h
        rw [Formula.realize_relabel] at h'
        convert h' using 1
        funext x
        rcases x with x | x <;> rfl)
  choose Pg hPgs hPz using hgs
  have hPs : ∀ i, (Pg i).Realizes (fixedSet σ) fun c => σ (wVar (i, true) c) := fun i =>
    realizes_of_sameTypeOver (hPz i) (hsame i)
  -- the events of all members
  have hholds : ∀ (i : Fin (N₀ + 1 + 1)) (h : ℕ),
      k.holds (pfin k.rX k.DX) (pfin k.rY k.DY) ((range h).image cenum)
        (fun t => σ (fixedVar t)) (fun x => σ (ptVar (i, false) (k.f x)))
        (fun x => σ (ptVar (i, true) (k.g x))) (fun c => σ (wVar (i, true) c)) := fun i h =>
    (hHF h i σ).1 ((hGF h σ).1 (hσfam (.inr (.inr ())) h) _ (mem_image_of_mem _ (mem_univ i)))
  have hnotD : ∀ (i : Fin (N₀ + 1 + 1)) (c : Fin l → 𝕄), (∀ x, c x ∈ fixedSet σ) →
      ¬ k.DX.Realize (Sum.elim (fun c => σ (wVar (i, true) c))
        (Sum.elim c fun x => σ (fixedVar (k.dX x)))) ∧
      ¬ k.DY.Realize (Sum.elim (fun c => σ (wVar (i, true) c))
        (Sum.elim c fun x => σ (fixedVar (k.dY x)))) := by
    intro i c hc
    choose tc htc using hc
    obtain rfl : c = fun x => σ (fixedVar (tc x)) := funext fun x => (htc x).symm
    obtain ⟨h₀, rfl⟩ := hcenum tc
    exact (hholds i (h₀ + 1)).2.2.2.2 (cenum h₀)
      (mem_image_of_mem _ (mem_range.2 (Nat.lt_succ_self h₀)))
  have hncX : ∀ (i : Fin (N₀ + 1 + 1)) (c : Fin l → 𝕄),
      ¬ (Pg i).Contains k.DX (Sum.elim c fun x => σ (fixedVar (k.dX x))) := fun i =>
    not_contains_of_forall_not_realize (hPgs i).1 k.DX (fun x => ⟨_, rfl⟩) (hPs i)
      fun c hc => (hnotD i c hc).1
  have hncY : ∀ (i : Fin (N₀ + 1 + 1)) (c : Fin l → 𝕄),
      ¬ (Pg i).Contains k.DY (Sum.elim c fun x => σ (fixedVar (k.dY x))) := fun i =>
    not_contains_of_forall_not_realize (hPgs i).1 k.DY (fun x => ⟨_, rfl⟩) (hPs i)
      fun c hc => (hnotD i c hc).2
  -- two neighbours have a point in common
  have hlinkX : ∀ (i : ℕ) (hi : i < N₀ + 1), Even i → ∀ x : Fin l,
      σ (ptVar ((⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (N₀ + 1 + 1)), false) (k.f x)) =
        σ (ptVar ((⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (N₀ + 1 + 1)), false) (k.f x)) := by
    intro i hi hev x
    have := fr.realize_of_eventually_pos (st.chainSc (N₀ + 1) k.s) hσ
      (ψ := (Term.var (ptVar ((⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (N₀ + 1 + 1)), false)
          (k.f x))).equal
        (Term.var (ptVar ((⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (N₀ + 1 + 1)), false) (k.f x))))
      (Eventually.of_forall fun j c hc => by
        rw [Formula.realize_equal]
        have hl := Chain.link_coord (P := st.P j) (X := st.X j) (Y := st.Y j) (N₀ + 1) i hi c
          hc.ne'
        simp only [Chain.link, hev, ite_true] at hl
        exact (fr.ev_ptVar (st.chainSc (N₀ + 1) k.s) j c
            ((⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (N₀ + 1 + 1)), false) (k.f x)).trans
          ((congrArg (fun x' => fr.val j x' (k.f x)) (Sum.inl.inj hl)).trans
            (fr.ev_ptVar (st.chainSc (N₀ + 1) k.s) j c
              ((⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (N₀ + 1 + 1)), false) (k.f x)).symm))
    rwa [Formula.realize_equal] at this
  have hlinkY : ∀ (i : ℕ) (hi : i < N₀ + 1), ¬ Even i → ∀ x : Fin l,
      σ (ptVar ((⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (N₀ + 1 + 1)), true) (k.g x)) =
        σ (ptVar ((⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (N₀ + 1 + 1)), true) (k.g x)) := by
    intro i hi hev x
    have := fr.realize_of_eventually_pos (st.chainSc (N₀ + 1) k.s) hσ
      (ψ := (Term.var (ptVar ((⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (N₀ + 1 + 1)), true)
          (k.g x))).equal
        (Term.var (ptVar ((⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (N₀ + 1 + 1)), true) (k.g x))))
      (Eventually.of_forall fun j c hc => by
        rw [Formula.realize_equal]
        have hl := Chain.link_coord (P := st.P j) (X := st.X j) (Y := st.Y j) (N₀ + 1) i hi c
          hc.ne'
        simp only [Chain.link, hev, ite_false] at hl
        exact (fr.ev_ptVar (st.chainSc (N₀ + 1) k.s) j c
            ((⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (N₀ + 1 + 1)), true) (k.g x)).trans
          ((congrArg (fun x' => fr.val j x' (k.g x)) (Sum.inr.inj hl)).trans
            (fr.ev_ptVar (st.chainSc (N₀ + 1) k.s) j c
              ((⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (N₀ + 1 + 1)), true) (k.g x)).symm))
    rwa [Formula.realize_equal] at this
  -- two neighbours are dependent
  have hdep : ∀ (i : ℕ) (hi : i < N₀ + 1),
      ¬ (Pg ⟨i + 1, Nat.succ_lt_succ hi⟩).Realizes (fixedSet σ ∪ Set.range fun c =>
          σ (wVar ((⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (N₀ + 1 + 1)), true) c))
        (fun c => σ (wVar ((⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (N₀ + 1 + 1)), true) c)) := by
    intro i hi hreal
    by_cases hev : Even i
    · have h1 := hpfin k.rX k.DX (fixedSet σ) hMlt (fun x => σ (fixedVar (k.dX x)))
        (fun x => ⟨_, rfl⟩) (Pg ⟨i, Nat.lt_succ_of_lt hi⟩) (Pg ⟨i + 1, Nat.succ_lt_succ hi⟩)
        (hPgs _) (hPgs _) (hncX _) (hncX _) _ _ (hPs _) hreal
        (fun x => σ (ptVar ((⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (N₀ + 1 + 1)), false) (k.f x)))
        (hholds ⟨i, Nat.lt_succ_of_lt hi⟩ 0).2.2.1 (hholds ⟨i, Nat.lt_succ_of_lt hi⟩ 0).1
      have h2 := (hholds ⟨i + 1, Nat.succ_lt_succ hi⟩ 0).1
      have e : (fun x => σ (ptVar ((⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (N₀ + 1 + 1)), false)
          (k.f x))) =
          fun x => σ (ptVar ((⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (N₀ + 1 + 1)), false) (k.f x)) :=
        funext fun x => (hlinkX i hi hev x).symm
      rw [e] at h2
      exact h1 h2
    · have h1 := hpfin k.rY k.DY (fixedSet σ) hMlt (fun x => σ (fixedVar (k.dY x)))
        (fun x => ⟨_, rfl⟩) (Pg ⟨i, Nat.lt_succ_of_lt hi⟩) (Pg ⟨i + 1, Nat.succ_lt_succ hi⟩)
        (hPgs _) (hPgs _) (hncY _) (hncY _) _ _ (hPs _) hreal
        (fun x => σ (ptVar ((⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (N₀ + 1 + 1)), true) (k.g x)))
        (hholds ⟨i, Nat.lt_succ_of_lt hi⟩ 0).2.2.2.1 (hholds ⟨i, Nat.lt_succ_of_lt hi⟩ 0).2.1
      have h2 := (hholds ⟨i + 1, Nat.succ_lt_succ hi⟩ 0).2.1
      have e : (fun x => σ (ptVar ((⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (N₀ + 1 + 1)), true)
          (k.g x))) =
          fun x => σ (ptVar ((⟨i, Nat.lt_succ_of_lt hi⟩ : Fin (N₀ + 1 + 1)), true) (k.g x)) :=
        funext fun x => (hlinkY i hi hev x).symm
      rw [e] at h2
      exact h1 h2
  -- dependence is transitive
  have hind : ∀ (i : ℕ) (hi : i < N₀ + 1),
      ¬ (Pg ⟨i + 1, Nat.succ_lt_succ hi⟩).Realizes (fixedSet σ ∪ Set.range fun c =>
          σ (wVar ((⟨0, Nat.succ_pos _⟩ : Fin (N₀ + 1 + 1)), true) c))
        (fun c => σ (wVar ((⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (N₀ + 1 + 1)), true) c)) := by
    intro i
    induction i with
    | zero => exact fun hi => hdep 0 hi
    | succ i ih =>
      intro hi hreal
      have hi' : i < N₀ + 1 := Nat.lt_of_succ_lt hi
      rcases realizes_or_realizes_of_realizes hκ h𝕄 hdp
        (c := fun c => σ (wVar ((⟨i + 1, Nat.succ_lt_succ hi'⟩ : Fin (N₀ + 1 + 1)), true) c))
        (hp_us _) hMlt (hPgs ⟨i + 1 + 1, Nat.succ_lt_succ hi⟩) (hPgs ⟨0, Nat.succ_pos _⟩)
        hNIP' hreal (hPs ⟨0, Nat.succ_pos _⟩) with h | h
      · exact hdep (i + 1) hi h
      · exact ih hi' ((hPgs ⟨i + 1, Nat.succ_lt_succ hi'⟩).realizes_of_invariant h𝕄 hκ hMlt
          hNIP' (hPgs ⟨0, Nat.succ_pos _⟩).1.isInvariant (hPs ⟨i + 1, Nat.succ_lt_succ hi'⟩) h)
  have hlast := hind N₀ (Nat.lt_succ_self N₀)
  have hfinal : ¬ (Pg ⟨0, Nat.succ_pos _⟩).Realizes (fixedSet σ ∪ Set.range fun c =>
        σ (wVar ((⟨N₀ + 1, Nat.lt_succ_self _⟩ : Fin (N₀ + 1 + 1)), true) c))
      (fun c => σ (wVar ((⟨0, Nat.succ_pos _⟩ : Fin (N₀ + 1 + 1)), true) c)) := fun h =>
    hlast ((hPgs ⟨N₀ + 1, Nat.lt_succ_self _⟩).realizes_of_invariant h𝕄 hκ hMlt hNIP'
      (hPgs ⟨0, Nat.succ_pos _⟩).1.isInvariant (hPs ⟨N₀ + 1, Nat.lt_succ_self _⟩) h)
  -- a formula that shows the dependence of the two ends
  obtain ⟨r, θ, d, hd, hθ1, hθ2⟩ := exists_theta hMne (hPgs ⟨0, Nat.succ_pos _⟩).1
    (hPs ⟨0, Nat.succ_pos _⟩) hfinal
  choose dθ hdθ using hd
  obtain rfl : d = fun i => σ (fixedVar (dθ i)) := funext fun i => (hdθ i).symm
  have hnot : ¬ (RF ⟨r, θ, dθ⟩).Realize σ := hσfam (.inl ⟨r, θ, dθ⟩) 0
  exact hnot ((hRF ⟨r, θ, dθ⟩ σ).2 ⟨hθ1, fun c _ => hθ2 _ fun i => ⟨_, rfl⟩⟩)

end P0158
