module

public import Formalized.Common.AECChains
public import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# A chain in which a type forks at every step

This is the first part of the proof of Theorem 1.6 of the paper on P0083. Let `I` be an independence
relation on the models of cardinality `κ` of an abstract elementary class `K` such that Hypothesis
(H) holds, and let `μ` be an infinite cardinal less than the local character cardinal of `I`.

* `AEC.hasUniversalExtensions_of_universalOver`: every model of cardinality `κ` has a universal
  extension. By the choice of `μ` there is a universal chain, and by joint embedding and
  amalgamation its first members are universal extensions of all models.
* `AEC.IndependenceRelation.SatisfiesH.exists_steps`: in some model `N` there are an element `c` and
  strong substructures `P α ≤ Q α ≤ P β` for all `α < β < μ` such that `Q α` is universal over
  `P α`, the type of `c` over `Q α` does not fork over `P α`, and the type of `c` over `P (α + 1)`
  forks over `P α`.

For the second statement we begin with a continuous universal chain `(S i)_{i < θ}` of regular
length `θ ≥ μ` and an element `c` whose type over the union forks over every member. By local
character, there are `P ≤ Q` between `S i` and `S (i + 1)` such that `Q` is universal over `P` and
the type of `c` over `Q` does not fork over `P`. By universal continuity, the type of `c` over some
later member of the chain forks over `P`.
-/

@[expose] public section

open Cardinal Ordinal

universe u

namespace FirstOrder.Language.AEC

variable {L : Language.{u, u}} {K : L.AEC} {κ : Cardinal.{u}}

/-! ### Inclusions and universal extensions -/

section

variable {N : Type u} [L.Structure N] {S T U : L.Substructure N}

theorem isStrong_inclusion_iff (h : S ≤ T) :
    K.IsStrong (Substructure.inclusion h) ↔ K.Strong (S.comap T.subtype.toHom) := by
  have : (Substructure.inclusion h).toHom.range = S.comap T.subtype.toHom := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [IsStrong, this]

theorem isStrong_inclusion (h : S ≤ T) (hS : K.Strong S) (hT : K.Strong T) :
    K.IsStrong (Substructure.inclusion h) :=
  (isStrong_inclusion_iff h).2 (K.coherence h hS hT)

theorem UniversalOver.isStrong_inclusion (h : K.UniversalOver κ S T) :
    K.IsStrong (Substructure.inclusion h.1) :=
  (isStrong_inclusion_iff h.1).2 h.2.1

/-- A strong extension of a universal extension is a universal extension. -/
theorem UniversalOver.mono_right (h : K.UniversalOver κ S T) (hTU : T ≤ U) (hS : K.Strong S)
    (hT : K.Strong T) (hU : K.Strong U) (hcU : #U = κ) : K.UniversalOver κ S U := by
  refine ⟨h.1.trans hTU, K.coherence (h.1.trans hTU) hS hU, h.2.2.1, hcU, fun P f hf => ?_⟩
  obtain ⟨g, hg, hg'⟩ := h.2.2.2.2 P f hf
  exact ⟨(Substructure.inclusion hTU).comp g, (AEC.isStrong_inclusion hTU hT hU).comp hg, hg'⟩

/-- Suppose that the models of cardinality `κ` have amalgamation and joint embedding, and that there
are `S ≤ T ≤ U` such that `T` is universal over `S` and `U` is universal over `T`. Then every model
of cardinality `κ` has a universal extension: every model `M` has a strong embedding into `T`, and
`U` is universal over its image. -/
theorem hasUniversalExtensions_of_universalOver (hAP : K.Amalgamation κ)
    (hJEP : K.JointEmbedding κ) (h₁ : K.UniversalOver κ S T) (h₂ : K.UniversalOver κ T U) :
    K.HasUniversalExtensions κ := by
  intro M
  have hi₁ := h₁.isStrong_inclusion
  have hi₂ := h₂.isStrong_inclusion
  let M₀ : K.Model κ := ⟨S, hi₁.mem_left, h₁.2.2.1⟩
  let M₁ : K.Model κ := ⟨T, hi₁.mem_right, h₁.2.2.2.1⟩
  let M₂ : K.Model κ := ⟨U, hi₂.mem_right, h₂.2.2.2.1⟩
  obtain ⟨P, a, b, ha, hb⟩ := hJEP M M₀
  obtain ⟨g, hg, -⟩ := h₁.2.2.2.2 P b hb
  refine ⟨M₂, (Substructure.inclusion h₂.1).comp (g.comp a), hi₂.comp (hg.comp ha),
    fun Q f hf => ?_⟩
  obtain ⟨R, p, q, hp, hq, hpq⟩ := hAP M Q M₁ f (g.comp a) hf (hg.comp ha)
  obtain ⟨k, hk, hk'⟩ := h₂.2.2.2.2 R q hq
  exact ⟨k.comp p, hk.comp hp, fun m => Subtype.ext ((congrArg (fun r => (k r : N)) (hpq m)).trans
    (hk' _))⟩

theorem card_eq_of_le (hN : #N = κ) (h : S ≤ T) (hS : #S = κ) : #T = κ :=
  le_antisymm ((mk_set_le _).trans hN.le) (hS.symm.trans_le (mk_le_mk_of_subset h))

end

theorem IsUniversalChain.isTriple {N : K.Model κ} {γ : Ordinal.{u}}
    {S : Ordinal.{u} → L.Substructure N} (h : K.IsUniversalChain κ γ S) {α β : Ordinal.{u}}
    (hαβ : α ≤ β) (hβ : β < γ) : K.IsTriple κ (S α) (S β) :=
  ⟨N.card_eq, h.mono α β hαβ hβ, h.strong α (hαβ.trans_lt hβ), h.card_eq α (hαβ.trans_lt hβ),
    h.strong β hβ, h.card_eq β hβ⟩

theorem IsUniversalChain.isTriple_iSup {N : K.Model κ} {γ : Ordinal.{u}}
    {S : Ordinal.{u} → L.Substructure N} (h : K.IsUniversalChain κ γ S) {α : Ordinal.{u}}
    (hα : α < γ) : K.IsTriple κ (S α) (⨆ β : Set.Iio γ, S β) := by
  have h1 : S α ≤ ⨆ β : Set.Iio γ, S β := le_iSup (fun β : Set.Iio γ => S β) ⟨α, hα⟩
  exact ⟨N.card_eq, h1, h.strong α hα, h.card_eq α hα, strong_iSup_Iio (ne_bot_of_gt hα) h.mono
    h.strong, card_eq_of_le N.card_eq h1 (h.card_eq α hα)⟩

namespace IndependenceRelation

variable {I : K.IndependenceRelation κ}

/-- Let `T` be universal over `S`. By local character, there are `P ≤ Q` between `S` and `T` such
that `Q` is universal over `P` and the type of `c` over `Q` does not fork over `P`. -/
theorem exists_universalOver_indep (hκ : ℵ₀ ≤ κ) (hU : K.HasUniversalExtensions κ)
    {χ : Cardinal.{u}} (hχ : χ.IsRegular) (hχκ : χ ≤ κ) (hl : I.LocalCharacter χ) {N : K.Model κ}
    {S T : L.Substructure N} (h : K.UniversalOver κ S T) (hT : K.Strong T) (c : N) :
    ∃ P Q : L.Substructure N, S ≤ P ∧ Q ≤ T ∧ K.Strong P ∧ K.Strong Q ∧ K.UniversalOver κ P Q ∧
      I.Indep P Q c := by
  let M : K.Model κ := ⟨S, h.isStrong_inclusion.mem_left, h.2.2.1⟩
  obtain ⟨N', f, R, hR, -, hR0, -⟩ :=
    hU.exists_isLimitModelOver hκ M (δ := χ.ord) (by simpa using hχκ)
  have hf : K.IsStrong f := by
    rw [IsStrong, ← hR0]
    exact hR.strong 0 (by simp)
  obtain ⟨g, hg, hg'⟩ := h.2.2.2.2 N' f hf
  let k : N' ↪[L] N := T.subtype.comp g
  have hk : K.IsStrong k := (isStrong_subtype_iff.2 hT).comp hg
  have hR' := (hR.mono_length le_self_add).map hk
  obtain ⟨α, hα, hI⟩ := hl N _ c hR'
  have hα' : α + 1 < χ.ord := (isSuccLimit_ord hχ.aleph0_le).add_one_lt hα
  refine ⟨(R α).map k.toHom, (R (α + 1)).map k.toHom, fun x hx => ?_, ?_, hR'.strong α hα,
    hR'.strong _ hα', hR'.universal α hα', I.mono (hR'.isTriple_iSup hα)
      (hR'.isTriple (by simp) hα') (le_iSup (fun β : Set.Iio χ.ord => (R β).map k.toHom) ⟨_, hα'⟩)
      hI⟩
  · refine ⟨f ⟨x, hx⟩, hR.mono 0 α zero_le (hα.trans_le le_self_add) ?_, hg' ⟨x, hx⟩⟩
    rw [hR0]
    exact ⟨_, rfl⟩
  · rintro _ ⟨y, -, rfl⟩
    exact (g y).2

/-- Let `(S α)_{α < θ}` be a universal chain of regular length, and suppose that the type of `c`
over the union forks over every member. Let `Q` be universal over `P` and contained in `S (α + 1)`.
By universal continuity, the type of `c` over some later member of the chain forks over `P`. -/
theorem exists_not_indep (hc : I.UniversalContinuity) {θ : Cardinal.{u}} (hθ : θ.IsRegular)
    (hθκ : θ ≤ κ) {N : K.Model κ} {S : Ordinal.{u} → L.Substructure N} {c : N}
    (hS : K.IsUniversalChain κ θ.ord S)
    (hf : ∀ α < θ.ord, ¬ I.Indep (S α) (⨆ β : Set.Iio θ.ord, S β) c) {α : Ordinal.{u}}
    (hα : α < θ.ord) {P Q : L.Substructure N} (hPQ : K.UniversalOver κ P Q) (hP : K.Strong P)
    (hQ : K.Strong Q) (hQS : Q ≤ S (α + 1)) :
    ∃ β, α + 1 ≤ β ∧ β < θ.ord ∧ ¬ I.Indep P (S β) c := by
  by_contra! H
  have hl := isSuccLimit_ord hθ.aleph0_le
  have hα1 : α + 1 < θ.ord := hl.add_one_lt hα
  have hadd {γ : Ordinal.{u}} (hγ : γ < θ.ord) : α + γ < θ.ord :=
    isPrincipal_add_ord hθ.aleph0_le hα hγ
  have hPS {γ : Ordinal.{u}} (h0 : γ ≠ 0) (hγ : γ < θ.ord) : P ≤ S (α + γ) :=
    (hPQ.1.trans hQS).trans
      (hS.mono _ _ (by gcongr; exact Order.one_le_iff_ne_zero.2 h0) (hadd hγ))
  -- the chain that begins with `P`
  let R : Ordinal.{u} → L.Substructure N := fun γ => if γ = 0 then P else S (α + γ)
  have hR0 : R 0 = P := ite_eq_left rfl
  have hR1 {γ : Ordinal.{u}} (h : γ ≠ 0) : R γ = S (α + γ) := ite_eq_right h
  have hR2 (γ : Ordinal.{u}) : R (γ + 1) = S (α + γ + 1) := by rw [hR1 (by simp), add_assoc]
  have hR : K.IsUniversalChain κ θ.ord R := by
    refine ⟨fun γ hγ => ?_, fun γ hγ => ?_, fun γ γ' h hγ' => ?_, fun γ hγ => ?_⟩
    · rcases eq_or_ne γ 0 with rfl | h0
      · rwa [hR0]
      · rw [hR1 h0]
        exact hS.strong _ (hadd hγ)
    · rcases eq_or_ne γ 0 with rfl | h0
      · rw [hR0]
        exact hPQ.2.2.1
      · rw [hR1 h0]
        exact hS.card_eq _ (hadd hγ)
    · rcases eq_or_ne γ' 0 with rfl | h0'
      · rw [nonpos_iff_eq_zero.1 h]
      · rcases eq_or_ne γ 0 with rfl | h0
        · rw [hR0, hR1 h0']
          exact hPS h0' hγ'
        · rw [hR1 h0, hR1 h0']
          exact hS.mono _ _ (by gcongr) (hadd hγ')
    · rw [hR2]
      rcases eq_or_ne γ 0 with rfl | h0
      · rw [hR0, add_zero]
        exact hPQ.mono_right hQS hP hQ (hS.strong _ hα1) (hS.card_eq _ hα1)
      · rw [hR1 h0]
        exact hS.universal _ (by rw [add_assoc]; exact hadd hγ)
  have h1 (γ) (hγ : γ < θ.ord) : I.Indep (R 0) (R γ) c := by
    rcases eq_or_ne γ 0 with rfl | h0
    · have h2 := hl.add_one_lt hγ
      refine I.mono (hR.isTriple (zero_le (a := 0 + 1)) h2) (hR.isTriple le_rfl hγ)
        (hR.mono _ _ (by simp) h2) ?_
      rw [hR0, hR1 (by simp)]
      exact H _ (by simp) (hadd h2)
    · rw [hR0, hR1 h0]
      exact H _ (by gcongr; exact Order.one_le_iff_ne_zero.2 h0) (hadd hγ)
  have h2 := hc θ hθ hθκ N R c hR h1
  have h3 : ⨆ γ : Set.Iio θ.ord, R γ = ⨆ β : Set.Iio θ.ord, S β := by
    have h0 : θ.ord ≠ 0 := hl.ne_bot
    ext x
    rw [mem_iSup_Iio h0 hR.mono, mem_iSup_Iio h0 hS.mono]
    constructor
    · rintro ⟨γ, hγ, hx⟩
      rcases eq_or_ne γ 0 with rfl | h0
      · rw [hR0] at hx
        exact ⟨_, hα1, hQS (hPQ.1 hx)⟩
      · rw [hR1 h0] at hx
        exact ⟨_, hadd hγ, hx⟩
    · rintro ⟨β, hβ, hx⟩
      have hβ1 := hl.add_one_lt hβ
      refine ⟨β + 1, hβ1, ?_⟩
      rw [hR1 (by simp)]
      exact hS.mono β _ ((le_self_add (a := β) (b := 1)).trans le_add_self) (hadd hβ1) hx
  rw [h3, hR0] at h2
  have h4 := hS.isTriple_iSup hα1
  exact hf _ hα1 (I.base_mono ⟨N.card_eq, (hPQ.1.trans hQS).trans h4.le, hP, hPQ.2.2.1, h4.strong,
    h4.card_eq⟩ h4 (hPQ.1.trans hQS) h2)

/-- **A chain in which forking occurs at every step.** Suppose that Hypothesis (H) holds, and let
`μ` be an infinite cardinal less than the local character cardinal. In some model `N` there are an
element `c` and models `P α ≤ Q α ≤ P β` for all `α < β < μ` such that `Q α` is universal over
`P α`, the type of `c` over `Q α` does not fork over `P α`, and the type of `c` over `P (α + 1)`
forks over `P α`. -/
theorem SatisfiesH.exists_steps (hI : I.SatisfiesH) {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (h : μ < I.localCharacterCardinal) :
    K.HasUniversalExtensions κ ∧
      ∃ (N : K.Model κ) (c : N) (P Q : Ordinal.{u} → L.Substructure N),
        (∀ α < μ.ord, K.Strong (P α) ∧ K.Strong (Q α) ∧ K.UniversalOver κ (P α) (Q α) ∧
          I.Indep (P α) (Q α) c ∧ ¬ I.Indep (P α) (P (α + 1)) c) ∧
        ∀ α β, α < β → β < μ.ord → Q α ≤ P β := by
  have hspec := hI.localCharacterCardinal_spec
  have hκ : ℵ₀ ≤ κ := hspec.1.trans hspec.2.1
  have hμκ : μ ≤ κ := h.le.trans hspec.2.1
  -- a universal chain such that the type of `c` over its union forks over every member
  obtain ⟨θ, hθ, hμθ, hθκ, N, S, c, hS, hf⟩ : ∃ θ : Cardinal.{u}, θ.IsRegular ∧ μ ≤ θ ∧ θ ≤ κ ∧
      ∃ (N : K.Model κ) (S : Ordinal.{u} → L.Substructure N) (c : N),
        K.IsUniversalChain κ θ.ord S ∧
        ∀ α < θ.ord, ¬ I.Indep (S α) (⨆ β : Set.Iio θ.ord, S β) c := by
    by_contra! H
    exact h.not_ge (csInf_le' ⟨hμ, hμκ, fun θ hθ h1 h2 N S c hS _ => H θ hθ h1 h2 N S c hS⟩)
  have hl := isSuccLimit_ord hθ.aleph0_le
  have hU : K.HasUniversalExtensions κ := by
    have h0 : (0 : Ordinal.{u}) < θ.ord := hl.bot_lt
    have h1 := hl.add_one_lt h0
    exact hasUniversalExtensions_of_universalOver hI.amalgamation hI.jointEmbedding
      (hS.universal _ h1) (hS.universal _ (hl.add_one_lt h1))
  refine ⟨hU, N, c, ?_⟩
  obtain ⟨χ, hχ, hχκ, hloc⟩ := hI.localCharacter
  -- the models `P` and `Q` between `S α` and `S (α + 1)`, and a later member `S (J α)`
  have hstep (α : Ordinal.{u}) : ∃ (P Q : L.Substructure N) (β : Ordinal.{u}), α < θ.ord →
      S α ≤ P ∧ Q ≤ S (α + 1) ∧ K.Strong P ∧ K.Strong Q ∧ K.UniversalOver κ P Q ∧ I.Indep P Q c ∧
      α + 1 ≤ β ∧ β < θ.ord ∧ ¬ I.Indep P (S β) c := by
    by_cases hα : α < θ.ord
    swap
    · exact ⟨⊥, ⊥, 0, fun h => absurd h hα⟩
    have hα1 := hl.add_one_lt hα
    obtain ⟨P, Q, h1, h2, h3, h4, h5, h6⟩ := exists_universalOver_indep hκ hU hχ hχκ
      (hloc χ hχ le_rfl hχκ) (hS.universal α hα1) (hS.strong _ hα1) c
    obtain ⟨β, h7, h8, h9⟩ :=
      exists_not_indep hI.universalContinuity hθ hθκ hS hf hα h5 h3 h4 h2
    exact ⟨P, Q, β, fun _ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
  choose P Q J hPQ using hstep
  -- an increasing sequence of members of the chain
  obtain ⟨i, hi⟩ := Ordinal.exists_rec (C := fun _ => Ordinal.{u})
    (fun α f x => α < μ.ord → x < θ.ord ∧ ∀ β (hβ : β < α), J (f β hβ) ≤ x) (by
      intro α f hf
      by_cases hα : α < μ.ord
      swap
      · exact ⟨0, fun h => absurd h hα⟩
      let g : α.ToType → Ordinal.{u} := fun j => J (f j.toOrd j.toOrd.2)
      have hg (j) : g j < θ.ord :=
        (hPQ _ (hf _ j.toOrd.2 (lt_trans j.toOrd.2 hα)).1).2.2.2.2.2.2.2.1
      refine ⟨⨆ j, g j, fun _ => ⟨iSup_lt_of_lt_cof ?_ hg, fun β hβ => ?_⟩⟩
      · rw [hθ.cof_ord, mk_toType]
        exact (lt_ord.1 hα).trans_le hμθ
      · simpa [g] using Ordinal.le_iSup g (Ordinal.ToType.mk ⟨β, hβ⟩))
  have hi' {α} (hα : α < μ.ord) := hPQ (i α) (hi α hα).1
  have hlim := isSuccLimit_ord hμ
  refine ⟨fun α => P (i α), fun α => Q (i α), fun α hα => ?_, fun α β h hβ => ?_⟩
  · obtain ⟨-, -, h1, h2, h3, h4, -, h5, h6⟩ := hi' hα
    have hα1 := hlim.add_one_lt hα
    obtain ⟨h7, -, h8, -, h9, -⟩ := hi' hα1
    have h10 : S (J (i α)) ≤ P (i (α + 1)) :=
      (hS.mono _ _ ((hi _ hα1).2 α (by simp)) (hi _ hα1).1).trans h7
    refine ⟨h1, h2, h3, h4, fun H => h6 ?_⟩
    have h11 : P (i α) ≤ S (J (i α)) :=
      h3.1.trans ((hi' hα).2.1.trans (hS.mono _ _ (hi' hα).2.2.2.2.2.2.1 h5))
    exact I.mono ⟨N.card_eq, h11.trans h10, h1, h3.2.2.1, h8, h9.2.2.1⟩
      ⟨N.card_eq, h11, h1, h3.2.2.1, hS.strong _ h5, hS.card_eq _ h5⟩ h10 H
  · have hα := h.trans hβ
    exact (hi' hα).2.1.trans ((hS.mono _ _ ((hi' hα).2.2.2.2.2.2.1.trans ((hi β hβ).2 α h))
      (hi β hβ).1).trans (hi' hβ).1)

end IndependenceRelation

end FirstOrder.Language.AEC
