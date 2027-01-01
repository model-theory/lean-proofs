module

public import Formalized.Common.AECSuperstable
public import Formalized.P0083.Independence

/-!
# P0083: forking and splitting along short chains

Let `δ` be a limit ordinal whose cardinality is at most the number of kinds. We find a continuous
universal chain `(S α)_{α ≤ δ}` and a type over `S δ` that forks over every `S α` with `α < δ`, and
that also splits over every `S α` with `α < δ` (`P0083.failure`). So local character fails for
chains of length `δ`, for the independence relation `P0083.indep Λ` and for non-splitting.

The chain is the one in the staged structure of `P0083.Limit`, and the type is that of a row that
selects a mark of stage `s` for every stage `s` in the chain.

* The type forks over the elements of stage less than `s`, because the row selects a mark of stage
  `s` (`P0083.not_indep_stageSet`).
* There is an automorphism of the elements of stage at most `s` that fixes all elements of stage
  less than `s`, and that exchanges a mark of stage `s` which the row selects and a mark of stage
  `s` which it does not select (`P0083.permHom`). So the type splits over the elements of stage
  less than `s` (`P0083.splits_stageSet`).
-/

@[expose] public noncomputable section

universe u

namespace P0083

open FirstOrder FirstOrder.Language Cardinal Ordinal

variable {Λ : Type u} [HasKinds Λ] [DecidableEq Λ]

section
variable {T : Type u} [LinearOrder T]

/-! ### Automorphisms of a part of the staged structure -/

section
variable {U : Set T} {hU : IsLowerSet U} (π : Equiv.Perm {a : T × Kind Λ × Λ // a.1 ∈ U})
  (h1 : ∀ a, (π a).1.1 = a.1.1) (h2 : ∀ a, (π a).1.2.1 = a.1.2.1)
  (h3 : ∀ x : StagedRow Λ T, x.stage ∈ U → ∀ a, (π a).1 ∈ x.sel ↔ a.1 ∈ x.sel)

/-- A permutation of the marks with stage in `U` that respects the stages, the kinds and the sets of
selected marks gives an automorphism of the elements with stage in `U`, which fixes all rows. -/
def permHom : Data.Hom (stagedSub (Λ := Λ) U hU) (stagedSub U hU) :=
  Data.Hom.ofPlain π.toEmbedding (.refl _)
    ⟨fun i => ⟨⟨i.1.stage, (π ⟨i.1.mark, hU i.1.mark_le i.2⟩).1, i.1.idx, i.1.supp, i.1.copy,
        (h1 _).trans_le i.1.mark_le, i.1.supp_le⟩, i.2⟩, by
      rintro ⟨⟨s, a, w, D, ξ, h, h'⟩, hi⟩ ⟨⟨s', a', w', D', ξ', k, k'⟩, hi'⟩ he
      simp only [Subtype.mk.injEq, StagedCol.mk.injEq] at he
      obtain ⟨rfl, he, rfl, rfl, rfl⟩ := he
      obtain rfl : a = a' := congrArg Subtype.val (π.injective (Subtype.ext he))
      rfl⟩
    h2 (fun _ => rfl) (fun _ => rfl)
    (fun x => by
      ext a
      constructor
      · intro ha
        refine ⟨π.symm a, ?_, π.apply_symm_apply a⟩
        have := h3 x.1 x.2 (π.symm a)
        rw [π.apply_symm_apply] at this
        exact this.1 ha
      · rintro ⟨b, hb, rfl⟩
        exact (h3 x.1 x.2 b).2 hb)
    (fun _ => Finset.map_refl.symm)

omit [DecidableEq Λ] in
theorem permHom_isPlain : (permHom (hU := hU) π h1 h2 h3).IsPlain := Data.Hom.ofPlain_isPlain ..

theorem permHom_surjective : Function.Surjective (permHom (hU := hU) π h1 h2 h3).toEmb := by
  refine Data.Hom.surjective_toEmb _ π.surjective Function.surjective_id fun i => ?_
  have h4 : (π.symm ⟨i.1.mark, hU i.1.mark_le i.2⟩).1.1 = i.1.mark.1 := by
    rw [← h1, π.apply_symm_apply]
  refine ⟨⟨⟨i.1.stage, (π.symm ⟨i.1.mark, hU i.1.mark_le i.2⟩).1, i.1.idx, i.1.supp, i.1.copy,
    h4.trans_le i.1.mark_le, i.1.supp_le⟩, i.2⟩, ?_⟩
  obtain ⟨⟨s, a, w, D, ξ, h, h'⟩, hi⟩ := i
  refine Subtype.ext ?_
  change (⟨s, (π (π.symm ⟨a, _⟩)).1, w, D, ξ, _, _⟩ : StagedCol Λ T) = _
  simp only [π.apply_symm_apply]

/-- The automorphism fixes all elements whose marks are fixed. -/
theorem permHom_apply_eq {s : T} (h : ∀ a, a.1.1 < s → π a = a) (y : (stagedSub (Λ := Λ) U hU).El)
    (hy : stageOf ((stagedHom U hU).toEmb y) < s) : (permHom π h1 h2 h3).toEmb y = y := by
  rcases y with a | x | i | ⟨x, a, k⟩
  · exact congrArg Data.El.mark (h a hy)
  · rfl
  · refine congrArg Data.El.col ?_
    obtain ⟨⟨t, a, w, D, ξ, h4, h5⟩, hi⟩ := i
    refine Subtype.ext ?_
    change (⟨t, (π ⟨a, _⟩).1, w, D, ξ, _, _⟩ : StagedCol Λ T) = _
    simp only [h ⟨a, hU h4 hi⟩ (h4.trans_lt hy)]
  · rw [(permHom_isPlain π h1 h2 h3).toEmb_rd]
    exact congrArg (fun b => Data.El.rd x b k) (h a ((le_max_right _ _).trans_lt hy))

end

/-! ### A row that selects a mark of stage `s` -/

variable [Infinite Λ] {s t : T} (hst : s < t) {x : StagedRow Λ T} (hx : x.stage = t)
include hst hx

/-- The type of a row of stage `t` over the elements of stage less than `t` forks over the elements
of stage less than `s`, if the row selects a mark of stage `s`. -/
theorem not_indep_stageSet {a : T × Kind Λ × Λ} (ha : a ∈ x.sel) (has : a.1 = s) :
    ¬ Indep (stageSet (Λ := Λ) (Set.Iio s) (IsLowerSet.Iio s))
      (stageSet (Set.Iio t) (IsLowerSet.Iio t)) (.row x) := by
  intro h
  have h1 : (Data.El.row x : (staged Λ T).El) ∉ stageSet (Set.Iio t) (IsLowerSet.Iio t) :=
    fun h1 => (mem_stageSet.1 h1).ne hx
  have h2 : (Data.El.mark a : (staged Λ T).El) ∈ stageSet (Set.Iio t) (IsLowerSet.Iio t) :=
    mem_stageSet.2 (has.trans_lt hst)
  have h3 := (sel_stageSet (U := Set.Iio t) (hU := IsLowerSet.Iio t) (x := x)
    (fun h => (Set.mem_Iio.1 h).ne hx) (has.trans_lt hst)).2 ha
  exact (mem_stageSet.1 ((h.2.1 (by simp)).2 h1 _ h2 a.2.1 (by simp) h3)).ne has

/-- The type of a row of stage `t` over the elements of stage less than `t` splits over the elements
of stage less than `s`, if the row selects one of two marks of stage `s` and of the same kind, but
not the other one. -/
theorem splits_stageSet (hΛ : #Λ ^ #(Kind Λ) = #Λ) (hT : #T ≤ #Λ)
    {ν : Kind Λ} {ξ ξ' : Λ} (h : (s, ν, ξ) ∈ x.sel) (h' : (s, ν, ξ') ∉ x.sel) :
    (aec Λ).Splits #Λ (stageSet (Λ := Λ) (Set.Iio s) (IsLowerSet.Iio s))
      (stageSet (Set.Iio t) (IsLowerSet.Iio t)) (.row x) := by
  classical
  let k := stagedHom (Λ := Λ) (Set.Iic s) (IsLowerSet.Iic s)
  let a : {a : T × Kind Λ × Λ // a.1 ∈ Set.Iic s} := ⟨(s, ν, ξ), le_rfl⟩
  let b : {a : T × Kind Λ × Λ // a.1 ∈ Set.Iic s} := ⟨(s, ν, ξ'), le_rfl⟩
  -- the automorphism that exchanges the two marks
  have hsel (y : StagedRow Λ T) (hy : y.stage ∈ Set.Iic s) (ζ : Λ) : (s, ν, ζ) ∉ y.sel :=
    fun h => (y.lt_stage _ h).not_ge hy
  have hswap (P : {a : T × Kind Λ × Λ // a.1 ∈ Set.Iic s} → Prop) (hab : P a ↔ P b) (c) :
      P (Equiv.swap a b c) ↔ P c := by
    rcases eq_or_ne c a with rfl | hca
    · rw [Equiv.swap_apply_left, hab]
    · rcases eq_or_ne c b with rfl | hcb
      · rw [Equiv.swap_apply_right, hab]
      · rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
  have hswap' {β : Type u} (f : {a : T × Kind Λ × Λ // a.1 ∈ Set.Iic s} → β) (hab : f a = f b)
      (c) : f (Equiv.swap a b c) = f c :=
    (hswap (fun d => f d = f c) (by rw [hab]) c).2 rfl
  let h₀ := permHom (hU := IsLowerSet.Iic s) (Equiv.swap a b) (hswap' (fun c => c.1.1) rfl)
    (hswap' (fun c => c.1.2.1) rfl) fun y hy =>
      hswap (fun c => c.1 ∈ y.sel) (iff_of_false (hsel y hy ξ) (hsel y hy ξ'))
  let τ := equivOfSurjective h₀.toEmb (permHom_surjective _ _ _ _)
  let e := k.toEmb.equivRange
  let σ := (e.comp τ).comp e.symm
  have hσ (z) : σ (e z) = e (τ z) := congrArg (fun y => e (τ y)) (e.symm_apply_apply z)
  have hU : Strong (stageSet (Λ := Λ) (Set.Iic s) (IsLowerSet.Iic s)) := strong_stageSet hΛ hT _ _
  have hUc := mk_stageSet (hU := IsLowerSet.Iic s) hΛ hT ⟨s, le_rfl⟩
  have hle := stageSet_mono (Λ := Λ) (hU := IsLowerSet.Iio s) (hU' := IsLowerSet.Iic s)
    Set.Iio_subset_Iic_self
  have hle' := stageSet_mono (Λ := Λ) (hU := IsLowerSet.Iic s) (hU' := IsLowerSet.Iio t)
    fun r (hr : r ≤ s) => hr.trans_lt hst
  refine ⟨stageSet (Set.Iic s) (IsLowerSet.Iic s), stageSet (Set.Iic s) (IsLowerSet.Iic s), σ,
    ⟨hle, hle', hU, hUc⟩, ⟨hle, hle', hU, hUc⟩, fun y hy => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := e.surjective y
    refine (congrArg Subtype.val (hσ z)).trans
      (congrArg (fun z => (e z : (staged Λ T).El)) ?_)
    refine permHom_apply_eq _ _ _ _ (fun c hc => ?_) z (mem_stageSet.1 hy)
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hc.ne (congrArg (fun d => d.1.1) h))
      fun h => hc.ne (congrArg (fun d => d.1.1) h)
  · rintro ⟨W, g₁, g₂, hg₁, hg₂, hz, hc⟩
    -- the images of the elements of stage at most `s`
    have hmap : (stageSet (Λ := Λ) (Set.Iic s) (IsLowerSet.Iic s)).map g₁.toHom =
        (stageSet (Set.Iic s) (IsLowerSet.Iic s)).map g₂.toHom := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, (σ ⟨y, hy⟩).2, (hz ⟨y, hy⟩).symm⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, (σ.symm ⟨y, hy⟩).2, (hz (σ.symm ⟨y, hy⟩)).trans
          (congrArg (fun z => g₂ z.1) (σ.apply_symm_apply ⟨y, hy⟩))⟩
    have hxs : x.stage ∉ Set.Iic s := fun h1 => (hst.trans_eq hx.symm).not_ge h1
    have h1 := (sel_map_iff g₁ hg₁ (by simp) (ν := ν) (by simp)).2
      ((sel_stageSet (hU := IsLowerSet.Iic s) hxs (a := (s, ν, ξ)) le_rfl).2 h)
    have h2 : g₁ (.mark (s, ν, ξ)) = g₂ (.mark (s, ν, ξ')) :=
      (hz (e (.mark a))).trans ((congrArg (fun z => g₂ z.1) (hσ (.mark a))).trans
        (congrArg (fun c => g₂ (k.toEmb (.mark c))) (Equiv.swap_apply_left a b)))
    rw [hmap, h2, hc, sel_map_iff g₂ hg₂ (by simp) (ν := ν) (by simp)] at h1
    exact h' ((sel_stageSet (hU := IsLowerSet.Iic s) hxs (a := (s, ν, ξ')) le_rfl).1 h1)

end

/-! ### The chain -/

/-- **Failure of local character.** Let `δ` be a limit ordinal whose cardinality is at most the
number of kinds. There are a continuous universal chain `(S α)_{α ≤ δ}` and a type over `S δ`, not
realized in `S δ`, that forks over `S α` and splits over `S α` for every `α < δ`. It is the type of
a row that selects a new mark in every member of the chain. -/
theorem failure [Infinite Λ] (hΛ : #Λ ^ #(Kind Λ) = #Λ) {δ : Ordinal.{u}}
    (hδ : Order.IsSuccLimit δ) (h : δ.card ≤ #(Kind Λ)) :
    ∃ (N : (aec Λ).Model #Λ) (S : Ordinal.{u} → (Lang Λ).Substructure N) (c : N),
      (aec Λ).IsUniversalChain #Λ (δ + 1) S ∧ AEC.IsContinuousChain (δ + 1) S ∧ c ∉ S δ ∧
      ∀ α < δ, ¬ Indep (S α) (S δ) c ∧ (aec Λ).Splits #Λ (S α) (S δ) c := by
  -- the stages are the ordinals less than or equal to `δ`
  let η : Ordinal.{u} := δ + 1
  have hδη : δ < η := by simp [η]
  have hω : ω ≤ δ := Ordinal.omega0_le_of_isSuccLimit hδ
  have h0 : ℵ₀ ≤ δ.card := by simpa using Ordinal.card_le_card hω
  have hηc : η.card = δ.card := by simp [η, Cardinal.add_one_eq h0]
  have hηk : η.card ≤ #(Kind Λ) := hηc.trans_le h
  have hη : η.card ≤ #Λ := hηk.trans (card_kind_lt hΛ).le
  have hT : #η.ToType ≤ #Λ := by simpa using hη
  have hadd {α : Ordinal.{u}} (hα : α < δ) : 1 + α < δ :=
    calc 1 + α < 1 + δ := by gcongr
      _ = δ := Ordinal.one_add_of_omega0_le hω
  have hchain : (aec Λ).IsUniversalChain #Λ (δ + 1) (stages Λ η) :=
    isUniversalChain_stages hΛ (by simp [η]) hη fun α hα =>
      (hadd (by simpa using hα)).trans hδη
  have hmem := (hchain.strong δ hδη).mem
  have hcard : #(staged Λ η.ToType).El = #Λ :=
    le_antisymm (mk_staged_le hΛ hT) ((hchain.card_eq δ hδη).ge.trans (mk_set_le _))
  -- a row of stage `δ` that selects a mark of every stage `s < δ`; the kind of the mark is `k s`
  obtain ⟨k⟩ : Nonempty (η.ToType ↪ Kind Λ) := by
    rw [← Cardinal.le_def]
    simpa using hηk
  obtain ⟨ξ, ξ', hξ⟩ := exists_pair_ne Λ
  let top : η.ToType := Ordinal.ToType.mk ⟨δ, hδη⟩
  let x : StagedRow Λ η.ToType :=
    { stage := top
      sel := {a | a.1 < top ∧ a.2.1 = k a.1 ∧ a.2.2 = ξ}
      copy := ξ
      injOn := by
        rintro ⟨s, ν, ζ⟩ ⟨-, h1, h2⟩ ⟨s', ν', ζ'⟩ ⟨-, h1', h2'⟩ (h3 : ν = ν')
        simp only at h1 h2 h1' h2'
        subst h3 h2 h2'
        rw [k.injective (h1.symm.trans h1')]
      lt_stage := fun a ha => ha.1 }
  refine ⟨⟨_, hmem, hcard⟩, stages Λ η, .row x, hchain, isContinuousChain_stages, fun h1 => ?_,
    fun α hα => ?_⟩
  · rw [stages_eq_stageSet hδη (Ordinal.one_add_of_omega0_le hω), mem_stageSet] at h1
    exact lt_irrefl top h1
  · rw [stages_eq_stageSet hδη (Ordinal.one_add_of_omega0_le hω),
      stages_eq_stageSet ((hadd hα).trans hδη) rfl]
    have hst : (Ordinal.ToType.mk ⟨1 + α, (hadd hα).trans hδη⟩ : η.ToType) < top :=
      Ordinal.ToType.mk.lt_iff_lt.2 (hadd hα)
    exact ⟨not_indep_stageSet hst rfl (a := (_, k _, ξ)) ⟨hst, rfl, rfl⟩ rfl,
      splits_stageSet hst rfl hΛ hT (ν := k _) (ξ := ξ) (ξ' := ξ') ⟨hst, rfl, rfl⟩
        fun h1 => hξ h1.2.2.symm⟩

end P0083
