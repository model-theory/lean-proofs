module

public import Formalized.P0083.Tree

/-!
# The arithmetic of the local character cardinal

This is the last part of the proof of Theorem 1.6 of the paper on P0083
(`AEC.IndependenceRelation.SatisfiesH.power_eq_self`). Suppose that Hypothesis (H) holds for an
independence relation on the models of cardinality `κ`, and let `μ` be an infinite cardinal less
than the local character cardinal. Then `κ ^ μ = κ`.

Otherwise let `χ ≤ μ` be the least cardinal with `κ < κ ^ χ`. Then there are at most `κ` sequences
of length `α` of elements of a set `Λ` of cardinality `κ`, for every `α < χ`. So every sequence `s`
of length `α` has a number `e s < κ · χ`, such that `e s < e t` if `t` is longer than `s`, and
`e s ≠ e t` if `s ≠ t` have the same length. We apply the results of `Formalized.P0083.Tree` to the
chain `P α ≤ Q α ≤ P β` of `SatisfiesH.exists_steps` and to a continuous universal chain
`(R ξ)_{ξ ≤ κ · χ}` in a model `W`. For every sequence `η` of length `χ` we get a strong extension
of `W` and a strong embedding of `N` into it. Let `c_η` be the image of `c`.

Let `η ≠ η'`, and let `α` be minimal with `η α ≠ η' α`. We may assume that the number of the
restriction of `η` to `α + 1` is less than the number of the restriction of `η'`. Let `C` be the
image of `P (α + 1)` in `W` that belongs to `η`, and let `B ≤ C` be the image of `P α`, which is the
same for `η` and `η'`. Then the type of `c_η` over `C` forks over `B`, and the type of `c_η'` over
`C` does not fork over `B`, because `C` is contained in the image of `Q α` that belongs to `η'`. So
there are `κ ^ χ` types over `W`, in contradiction to stability.
-/

@[expose] public section

open Cardinal Ordinal

universe u

namespace FirstOrder.Language.AEC

variable {L : Language.{u, u}} {K : L.AEC} {κ : Cardinal.{u}}

theorem IsTriple.map {N V : Type u} [L.Structure N] [L.Structure V] {B M : L.Substructure N}
    (h : K.IsTriple κ B M) {k : N ↪[L] V} (hk : K.IsStrong k) (hV : #V = κ) :
    K.IsTriple κ (B.map k.toHom) (M.map k.toHom) where
  card_top := hV
  le := Substructure.monotone_map h.le
  strong_base := (strong_map_iff hk).2 h.strong_base
  card_base := (mk_congr (k.substructureEquivMap B).toEquiv).symm.trans h.card_base
  strong := (strong_map_iff hk).2 h.strong
  card_eq := (mk_congr (k.substructureEquivMap M).toEquiv).symm.trans h.card_eq

namespace IndependenceRelation

variable {I : K.IndependenceRelation κ}

/-- **Two branches have different types.** Let `P ≤ Q ≤ P'` be strong in `N`, and suppose that the
type of `c` over `Q` does not fork over `P` and that the type of `c` over `P'` forks over `P`. Let
`k` and `k'` be strong embeddings of `N` into strong extensions of `W`. On `P'` they come from maps
`f` and `f'` into `W` that agree on `P`, and `f [P'] ⊆ f' [Q]`. Then the images of `c` have
different types over `W`. -/
theorem not_sameType {N W V V' : K.Model κ} {P Q P' : L.Substructure N} (hP : K.Strong P)
    (hQ : K.Strong Q) (hP' : K.Strong P') (hcP : #P = κ) (hPQ : P ≤ Q) (hQP : Q ≤ P') {c : N}
    (hi : I.Indep P Q c) (hd : ¬ I.Indep P P' c) {f f' : N → W} (hf : K.IsStrongOn P' f)
    (hff' : ∀ p ∈ P, f p = f' p) (hfQ : ∀ p ∈ P', ∃ q ∈ Q, f' q = f p) {g : W ↪[L] V}
    {k : N ↪[L] V} {g' : W ↪[L] V'} {k' : N ↪[L] V'} (hg : K.IsStrong g) (hk : K.IsStrong k)
    (hg' : K.IsStrong g') (hk' : K.IsStrong k') (h : ∀ p ∈ P', k p = g (f p))
    (h' : ∀ p ∈ P', k' p = g' (f' p)) : ¬ K.SameType κ g (k c) g' (k' c) := by
  rintro ⟨U, a, b, ha, hb, hab, hc⟩
  have hcQ := card_eq_of_le N.card_eq hPQ hcP
  have hcP' := card_eq_of_le N.card_eq hQP hcQ
  have ht : K.IsTriple κ P P' := ⟨N.card_eq, hPQ.trans hQP, hP, hcP, hP', hcP'⟩
  have ht' : K.IsTriple κ P Q := ⟨N.card_eq, hPQ, hP, hcP, hQ, hcQ⟩
  obtain ⟨j, hj, hjf⟩ := hf
  -- the model `P'`, embedded by `f`, and its submodel `P`
  let M : K.Model κ := ⟨P', K.mem_coe_of_strong hP', hcP'⟩
  let B : L.Substructure M := P.comap P'.subtype.toHom
  have hB : K.Strong B := K.coherence ht.le hP hP'
  have hcB : #B = κ := Eq.trans (mk_congr (Equiv.subtypeSubtypeEquivSubtype
    (p := fun x => x ∈ P') (q := fun x => x ∈ P) fun h => ht.le h)) hcP
  have key := I.indep_iff_of_sameType (M := M) (hg.comp hj) (hg'.comp hj) hB hcB
    ⟨U, a, b, ha, hb, fun m => hab (j m), hc⟩
  -- the type of the first element forks
  have h1 : (B.map (g.comp j).toHom) = P.map k.toHom := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (h y y.2).trans (congrArg g (hjf y).symm)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, ht.le hy⟩, hy, (congrArg g (hjf ⟨y, ht.le hy⟩)).trans (h y (ht.le hy)).symm⟩
  have h2 : (g.comp j).toHom.range = P'.map k.toHom := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.2, (h y y.2).trans (congrArg g (hjf y).symm)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, (congrArg g (hjf ⟨y, hy⟩)).trans (h y hy).symm⟩
  rw [h1, h2, I.indep_map_iff k c hk V.card_eq ht] at key
  -- the type of the second element does not fork
  have h3 : (B.map (g'.comp j).toHom) = P.map k'.toHom := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (h' y y.2).trans (congrArg g' ((hjf y).trans (hff' y hy)).symm)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, ht.le hy⟩, hy, (congrArg g' ((hjf ⟨y, ht.le hy⟩).trans (hff' y hy))).trans
        (h' y (ht.le hy)).symm⟩
  have h4 : (g'.comp j).toHom.range ≤ Q.map k'.toHom := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨q, hq, hq'⟩ := hfQ y y.2
    exact ⟨q, hq, (h' q (hQP hq)).trans (congrArg g' (hq'.trans (hjf y).symm))⟩
  have ht2 := ht'.map hk' V'.card_eq
  have h5 : P.map k'.toHom ≤ (g'.comp j).toHom.range := by
    rw [← h3]
    rintro _ ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  refine hd (key.2 ?_)
  rw [h3]
  exact I.mono ht2 ⟨V'.card_eq, h5, ht2.strong_base, ht2.card_base, hg'.comp hj,
    (mk_congr (g'.comp j).equivRange.toEquiv).symm.trans hcP'⟩ h4
    ((I.indep_map_iff k' c hk' V'.card_eq ht').2 hi)

/-- If `χ` is the least cardinal with `κ < κ ^ χ`, then the sequences of length `α < χ` of elements
of a set of cardinality `κ` can be numbered by ordinals less than `κ`. -/
theorem exists_code {χ : Cardinal.{u}} (hmin : ∀ χ' < χ, κ ^ χ' ≤ κ) {Λ : Type u} (hΛ : #Λ = κ) :
    ∃ code : ∀ α : Ordinal.{u}, (α.ToType → Λ) → Ordinal.{u}, ∀ α < χ.ord,
      (∀ s, code α s < κ.ord) ∧ Function.Injective (code α) := by
  have h (α : Ordinal.{u}) : ∃ code : (α.ToType → Λ) → Ordinal.{u}, α < χ.ord →
      (∀ s, code s < κ.ord) ∧ Function.Injective code := by
    by_cases hα : α < χ.ord
    swap
    · exact ⟨fun _ => 0, fun h => absurd h hα⟩
    have h1 : #(α.ToType → Λ) ≤ #κ.ord.ToType := by
      rw [← power_def, hΛ, mk_toType, mk_toType, card_ord]
      exact hmin _ (lt_ord.1 hα)
    obtain ⟨j⟩ := h1
    refine ⟨fun s => (j s).toOrd, fun _ => ⟨fun s => (j s).toOrd.2, fun s s' h2 => j.injective ?_⟩⟩
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext h2)
  choose code hcode using h
  exact ⟨code, hcode⟩

/-- **Theorem 1.6 of the paper on P0083.** Suppose that the independence relation `I` satisfies
Hypothesis (H) on the models of cardinality `κ`, and let `μ` be an infinite cardinal less than its
local character cardinal. Then `κ ^ μ = κ`. -/
theorem SatisfiesH.power_eq_self (hI : I.SatisfiesH) {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (h : μ < I.localCharacterCardinal) : κ ^ μ = κ := by
  classical
  have hspec := hI.localCharacterCardinal_spec
  have hκ : ℵ₀ ≤ κ := hspec.1.trans hspec.2.1
  refine le_antisymm ?_ (self_le_power κ (one_le_aleph0.trans hμ))
  by_contra! H
  -- the least cardinal `χ` with `κ < κ ^ χ`
  obtain ⟨χ, hχ, hmin⟩ := Cardinal.lt_wf.has_min {χ : Cardinal.{u} | κ < κ ^ χ} ⟨μ, H⟩
  have hmin' (χ') (h1 : χ' < χ) : κ ^ χ' ≤ κ := not_lt.1 fun h2 => hmin χ' h2 h1
  have hχμ : χ ≤ μ := not_lt.1 fun h1 => hmin μ H h1
  have hχ0 : ℵ₀ ≤ χ := by
    by_contra! h1
    obtain ⟨n, rfl⟩ := lt_aleph0.1 h1
    exact (lt_of_lt_of_le hχ (power_nat_le hκ)).false
  have hχκ : χ ≤ κ := hχμ.trans (h.le.trans hspec.2.1)
  have hl := isSuccLimit_ord hχ0
  obtain ⟨hU, N, c, P, Q, hPQ, hQP⟩ := hI.exists_steps hχ0 (hχμ.trans_lt h)
  have hT : K.IsTower χ.ord P Q := ⟨fun α hα => (hPQ α hα).1, fun α hα => (hPQ α hα).2.1,
    fun α hα => (hPQ α hα).2.2.1, hQP⟩
  -- a universal chain of length `κ · χ` that begins with `P 0`
  have h0 : 0 < χ.ord := hl.bot_lt
  obtain ⟨W, f, R, hR, -, hR0, -⟩ := hU.exists_isLimitModelOver hκ
    ⟨P 0, K.mem_coe_of_strong (hT.strong_left 0 h0), hT.card_eq h0⟩ (δ := κ.ord * χ.ord) (by
      rw [card_mul, card_ord, card_ord]
      exact mul_le_of_le hκ le_rfl hχκ)
  have hfs : K.IsStrong f := by
    rw [IsStrong, ← hR0]
    exact hR.strong 0 (by simp)
  have : Nonempty W := by
    rw [← mk_ne_zero_iff, W.card_eq]
    exact (aleph0_pos.trans_le hκ).ne'
  obtain ⟨f₀, hf₀, hf₀'⟩ := hfs.exists_isStrongOn fun _ => Classical.arbitrary W
  obtain ⟨F, hF, hstage⟩ := hT.exists_tree hI.amalgamation hR hf₀ fun p hp => by
    rw [hf₀' ⟨p, hp⟩, hR0]
    exact ⟨_, rfl⟩
  -- the numbers of the sequences
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Type u, #Λ = κ := ⟨κ.out, κ.mk_out⟩
  have : Nonempty Λ := by
    rw [← mk_ne_zero_iff, hΛ]
    exact (aleph0_pos.trans_le hκ).ne'
  obtain ⟨code, hcode⟩ := exists_code hmin' hΛ
  let B := χ.ord.ToType → Λ
  let ext (η : B) (β : Ordinal.{u}) : Λ :=
    if hβ : β < χ.ord then η (Ordinal.ToType.mk ⟨β, hβ⟩) else Classical.arbitrary Λ
  let e (η : B) (α : Ordinal.{u}) : Ordinal.{u} :=
    κ.ord * α + code α fun i => ext η i.toOrd
  have he1 (η : B) (α) (hα : α < χ.ord) : e η α < κ.ord * (α + 1) := by
    rw [mul_add_one]
    exact (add_lt_add_iff_left _).2 ((hcode α hα).1 _)
  have he2 (η : B) (α) (hα : α < χ.ord) : e η α < κ.ord * χ.ord :=
    (he1 η α hα).trans_le (by gcongr; exact Order.add_one_le_of_lt hα)
  have he3 (η : B) (α β) (h1 : α < β) (h2 : β < χ.ord) : e η α < e η β :=
    (he1 η α (h1.trans h2)).trans_le (le_trans (by gcongr; exact Order.add_one_le_of_lt h1)
      le_self_add)
  have hst (η : B) := hstage (e η) (he2 η) (he3 η)
  -- the types of the branches
  have hbr (η : B) := hT.exists_branch hI.amalgamation h0.ne' (f := F (e η))
    (fun α hα => (hst η α hα).strong) fun α β h1 h2 p hp => (hst η β h2).eq α h1 p hp
  choose V g k hg hk hgk using hbr
  have key (η η' : B) (α) (hα : α + 1 < χ.ord) (h1 : ∀ β ≤ α, e η β = e η' β)
      (h2 : e η (α + 1) < e η' (α + 1)) : ¬ K.SameType κ (g η) (k η c) (g η') (k η' c) := by
    have hα' : α < χ.ord := lt_trans (by simp) hα
    have hlt : α < α + 1 := by simp
    refine not_sameType (hT.strong_left α hα') (hT.strong_right α hα') (hT.strong_left _ hα)
      (hT.card_eq hα') (hT.universal α hα').1 (hQP _ _ hlt hα) (hPQ α hα').2.2.2.1
      (hPQ α hα').2.2.2.2 (hst η _ hα).strong (f' := F (e η') (α + 1)) (fun p hp => ?_)
      (fun p hp => ?_) (hg η) (hk η) (hg η') (hk η') (hgk η _ hα) (hgk η' _ hα)
    · rw [(hst η _ hα).eq α hlt p hp, (hst η' _ hα).eq α hlt p hp, hF _ _ α h1]
    · exact (hst η' _ hα).exists_eq α rfl _ (hR.mono _ _ (Order.add_one_le_of_lt h2)
        ((he2 η' _ hα).trans (by simp)) ((hst η _ hα).mem p hp))
  let Φ (η : B) : K.GaloisType κ W := Quot.mk _ ⟨V η, g η, hg η, k η c⟩
  have hΦ : Function.Injective Φ := by
    intro η η' h1
    have h2 := (galoisType_mk_eq_iff hI.amalgamation).1 h1
    by_contra h3
    -- the first place where the sequences are different
    obtain ⟨α, hα, hmin⟩ := Ordinal.lt_wf.has_min {α : Ordinal.{u} | ext η α ≠ ext η' α} (by
      by_contra h4
      refine h3 (funext fun i => ?_)
      have h5 : ext η i.toOrd = ext η' i.toOrd := by
        by_contra h6
        exact h4 ⟨_, h6⟩
      have h6 (η : B) : ext η i.toOrd = η i := (dite_eq_left i.toOrd.2).trans (by simp)
      rwa [h6, h6] at h5)
    have hα' : α < χ.ord := by
      by_contra h4
      have h5 (η : B) : ext η α = Classical.arbitrary Λ := dite_eq_right h4
      exact hα ((h5 η).trans (h5 η').symm)
    have hα1 := hl.add_one_lt hα'
    have h4 (β) (hβ : β ≤ α) : e η β = e η' β := by
      have : (fun i : β.ToType => ext η i.toOrd) = fun i => ext η' i.toOrd := funext fun i => by
        by_contra h5
        exact hmin _ h5 (lt_of_lt_of_le i.toOrd.2 hβ)
      simp only [e, this]
    have h5 : e η (α + 1) ≠ e η' (α + 1) := fun h5 => hα (by
      have h6 := (hcode _ hα1).2 ((add_right_inj _).1 h5)
      simpa using congrFun h6 (Ordinal.ToType.mk ⟨α, by simp⟩))
    rcases lt_or_gt_of_ne h5 with h6 | h6
    · exact key η η' α hα1 h4 h6 h2
    · exact key η' η α hα1 (fun β hβ => (h4 β hβ).symm) h6 h2.symm
  -- there are too many types
  have h1 : Cardinal.lift.{u + 1} #B ≤ Cardinal.lift.{u + 1} κ := by
    rw [← mk_uLift]
    exact (mk_le_of_injective (f := fun η : ULift.{u + 1} B => Φ η.down)
      (hΦ.comp ULift.down_injective)).trans (hI.stable W)
  have h2 : #B = κ ^ χ := by rw [← power_def, hΛ, mk_toType, card_ord]
  rw [Cardinal.lift_le, h2] at h1
  exact (lt_of_lt_of_le hχ h1).false

end IndependenceRelation

end FirstOrder.Language.AEC
