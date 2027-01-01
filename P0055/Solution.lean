module

public import Formalized.P0055.Expansions
public import Formalized.P0055.Source

/-!
# A definably amenable NIP group that is not an extension of an fsg group by a dfg group: the proofs

The definitions come from `Formalized.Common.IndependenceProperty`, `Formalized.Common.Distal`,
`Formalized.Common.IctPattern`, `Formalized.Common.Monster`, `Formalized.P0055.CyclicStructure` and
`Formalized.P0055.Source`, that of saturated structures comes from TauCeti, and that of
indiscernible sequences from PaperLib. The comparison of the two files checks that they are the same
as those in `P0055.Challenge`. Only `P0055.SubgroupFsg` is defined here, word for word as there.

The first theorem is `P0055.isDistal_and_hasDpRank_cycLang`, and the second one is proved from
`P0055.expansion_without_dfg_fsg_subgroups`. There the definable groups are given in another way,
and the first two lemmas below translate the property of being an fsg group and the statement on all
definable subgroups. The other theorems follow from the first two, as in the paper.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language Set

namespace P0055

universe u v w w'

section

variable (L : Language.{u, v}) {U : Type w} [L.Structure U] {n : ℕ} {X : Set (Fin n → U)}

variable (X) [Group X]

variable {X} (H : Subgroup X) (κ : Cardinal.{w})

/-- The definable subgroup `H` of `X` is an **fsg group** (it has *finitely satisfiable generics*):
there are a global type `p` that contains the formula `x ∈ H` and a small elementary substructure
`M₀` of `U` such that for all `g ∈ H` the left translate `gp` is finitely satisfiable in `M₀`. This
means that every definable set `S ⊆ X` for which the formula `gx ∈ S` belongs to `p` contains a
tuple of elements of `M₀`. (E. Hrushovski, Y. Peterzil and A. Pillay, *Groups, measures, and the
NIP*, arXiv:math/0607442v1, Definition 4.1.) -/
def SubgroupFsg : Prop :=
  ∃ p : GlobalCompleteType L U n, p.Contains (Subtype.val '' (H : Set X)) ∧
    ∃ M₀ : L.ElementarySubstructure U, #M₀ < κ ∧
      ∀ g ∈ H, ∀ S : Set X, IsDefinableSubset L S →
        p.Contains (Subtype.val '' {x : X | x ∈ H ∧ g * x ∈ S}) →
          ∃ a ∈ S, ∀ i, (a : Fin n → U) i ∈ M₀

end

/-- If a definable subgroup of `X` is an fsg group as defined above, then its image in `Γ` is an fsg
group as defined in `Formalized.Common.DefinableGroup`. Here `f` is an isomorphism from `X` onto
`Γ`, and every tuple in `X` represents its image. -/
theorem isFsg_of_subgroupFsg {L : Language.{u, v}} {U : Type w} [L.Structure U] [Nonempty U]
    {κ : Cardinal.{w}} {Γ : Type w'} [Group Γ] {D : L.InterpGroup U Γ} [Group D.carrier]
    (f : D.carrier ≃* Γ) (hf : ∀ x : D.carrier, D.proj x = f x) {H : Subgroup D.carrier}
    {H' : Subgroup Γ} (hH' : D.IsDefinable (H' : Set Γ)) (hH : ∀ x, x ∈ H ↔ f x ∈ H')
    (h : SubgroupFsg L H κ) : (D.subgroup H' hH').IsFsg κ := by
  obtain ⟨p, hp, M₀, hM₀, h⟩ := h
  have hproj (x : D.carrier) (hx : x ∈ H) :
      (D.subgroup H' hH').proj (x : Fin D.n → U) = ⟨f x, (hH x).1 hx⟩ :=
    Subtype.ext ((InterpGroup.coe_proj_subgroup hH' ((hf x).symm ▸ (hH x).1 hx)).trans (hf x))
  have hcarrier (x : D.carrier) : (x : Fin D.n → U) ∈ (D.subgroup H' hH').carrier ↔ x ∈ H :=
    (and_iff_right x.2).trans ((hf x).symm ▸ (hH x).symm)
  refine typeFsg_iff.1 ⟨p, ?_, M₀, hM₀, fun g S hS hgS => ?_⟩
  · refine (congrArg p.Contains (Set.ext fun x => ⟨?_, fun hx => ?_⟩)).mp hp
    · rintro ⟨x, hx, rfl⟩
      exact (hcarrier x).2 hx
    · exact ⟨⟨x, hx.1⟩, (hcarrier ⟨x, hx.1⟩).1 hx, rfl⟩
  · have hg : f.symm g ∈ H := (hH _).2 (by rw [f.apply_symm_apply]; exact g.2)
    obtain ⟨a, haS, ha⟩ := h (f.symm g) hg (f ⁻¹' (Subtype.val '' S))
      ((isDefinableSubset_preimage_iff rfl f hf).2
        ((InterpGroup.isDefinable_subgroup_iff hH').1 hS)) (by
        refine (congrArg p.Contains (Set.ext fun x => ⟨?_, ?_⟩)).mp hgS
        · rintro ⟨hx, hx'⟩
          have hxH := (hcarrier ⟨x, hx.1⟩).1 hx
          refine ⟨⟨x, hx.1⟩, ⟨hxH, _, hx', ?_⟩, rfl⟩
          rw [Subgroup.coe_mul, hproj ⟨x, hx.1⟩ hxH, map_mul, f.apply_symm_apply]
        · rintro ⟨x, ⟨hxH, s, hs, hs'⟩, rfl⟩
          refine ⟨(hcarrier x).2 hxH, ?_⟩
          rw [hproj x hxH]
          convert hs
          exact Subtype.ext (by rw [hs', map_mul, f.apply_symm_apply]; rfl))
    obtain ⟨s, hs, hs'⟩ := haS
    have haH : a ∈ H := (hH a).2 (hs' ▸ s.2)
    refine ⟨(a : Fin D.n → U), (hcarrier a).2 haH, ha, ?_⟩
    rw [hproj a haH]
    convert hs
    exact hs'.symm

/-- If no nontrivial definable subgroup of an abelian definable group `Γ` is a dfg group or an fsg
group as defined in `Formalized.Common.DefinableGroup`, then the set of the tuples that represent
the elements of `Γ` is a group as in the second theorem. -/
theorem exists_commGroup_carrier {L : Language.{u, v}} {U : Type w} [L.Structure U] [Nonempty U]
    {κ : Cardinal.{w}} {Γ : Type w'} [CommGroup Γ] [Nontrivial Γ] (D : L.InterpGroup U Γ)
    (hD : D.IsDefinableGroup) (h : ∀ (H : Subgroup Γ) (hH : D.IsDefinable (H : Set Γ)), H ≠ ⊥ →
      ¬ (D.subgroup H hH).IsDfg κ ∧ ¬ (D.subgroup H hH).IsFsg κ) :
    ∃ _ : CommGroup D.carrier, (∀ x y : D.carrier, D.proj (x * y : D.carrier) =
        D.proj x * D.proj y) ∧
      Nontrivial D.carrier ∧ IsDefinableGroup L D.carrier ∧ IsDefinablyAmenable L D.carrier ∧
        ∀ H : Subgroup D.carrier, IsDefinableSubset L (H : Set D.carrier) → H ≠ ⊥ →
          ¬ SubgroupDfg L H κ ∧ ¬ SubgroupFsg L H κ := by
  -- The group structure on the set of tuples.
  let e : D.carrier ≃ Γ := Equiv.ofBijective (fun x => D.proj x)
    ⟨fun x y hxy => Subtype.ext (hD x.2 y.2 hxy), fun g =>
      let ⟨x, hx, h⟩ := D.surjOn (mem_univ g)
      ⟨⟨x, hx⟩, h⟩⟩
  let : CommGroup D.carrier := e.commGroup
  let f : D.carrier ≃* Γ := e.mulEquiv
  have hf (x : D.carrier) : D.proj x = f x := rfl
  refine ⟨inferInstance, fun x y => map_mul f x y, e.nontrivial,
    ⟨D.definable_carrier, (graph_eq f hf).symm ▸ D.definable_mul⟩,
    (isDefinablyAmenable_iff rfl f hf).2 D.definablyAmenable, fun H hH hne => ?_⟩
  have hH' (x : D.carrier) : x ∈ H ↔ f x ∈ H.map f.toMonoidHom := by simp
  have hHd : D.IsDefinable (H.map f.toMonoidHom : Set Γ) := by
    rw [← isDefinableSubset_preimage_iff rfl f hf]
    exact (congrArg _ (Set.ext hH')).mp hH
  obtain ⟨h₁, h₂⟩ := h _ hHd fun h => hne ((Subgroup.map_eq_bot_iff_of_injective H f.injective).1 h)
  exact ⟨fun h => h₁ ((subgroupDfg_iff rfl f hf hHd hH').1 h),
    fun h => h₂ (isFsg_of_subgroupFsg f hf hHd hH' h)⟩

/-- If the quotient of `X` by the trivial subgroup is an fsg group, then so is `X`. -/
theorem subgroupFsg_top_of_quotientFsg_bot {L : Language.{u, v}} {U : Type w} [L.Structure U]
    {n : ℕ} {X : Set (Fin n → U)} [Group X] {κ : Cardinal.{w}}
    (h : QuotientFsg L (⊥ : Subgroup X) κ) : SubgroupFsg L (⊤ : Subgroup X) κ := by
  obtain ⟨p, hp, M₀, hM₀, h⟩ := h
  refine ⟨p, by simpa using hp, M₀, hM₀, fun g _ S hS hgS => ?_⟩
  have hmem (x : X) : (x : X ⧸ (⊥ : Subgroup X)) ∈ (QuotientGroup.mk '' S : Set (X ⧸ _)) ↔
      x ∈ S := by
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, hxy⟩
    rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one] at hxy
    exact hxy ▸ hy
  obtain ⟨a, ha, haS⟩ := h g (QuotientGroup.mk '' S)
    ((congrArg (IsDefinableSubset L) (Set.ext hmem)).mpr hS) (by
      refine (congrArg p.Contains (congrArg _ (Set.ext fun x => ?_))).mp hgS
      exact (and_iff_right (Subgroup.mem_top x)).trans (hmem _).symm)
  exact ⟨a, (hmem a).1 haS, ha⟩

/-! ### The theorems -/

theorem isDistal_and_hasDpRank_two :
    (cycLang.completeTheory (ℚ × ℚ)).IsDistal ∧ (cycLang.completeTheory (ℚ × ℚ)).HasDpRank 2 :=
  isDistal_and_hasDpRank_cycLang

theorem expansion_group_without_dfg_fsg_subgroups {L : Language.{u, u}} [L.Structure (ℚ × ℚ)]
    (φ : cycLang →ᴸ L) [φ.IsExpansionOn (ℚ × ℚ)] {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hL : L.card < κ) {U : Type u} [L.Structure U] [Nonempty U] [U ⊨ L.completeTheory (ℚ × ℚ)]
    (hU : L.IsSaturated κ U) :
    ∃ (X : Set (Fin 1 → U)) (_ : CommGroup X), X = Set.univ ∧
      (∀ x y : X, (x * y : X).1 0 =
        Structure.funMap (φ.onFunction (CycFunc.add : cycLang.Functions 2)) ![x.1 0, y.1 0]) ∧
      Nontrivial X ∧ IsDefinableGroup L X ∧ IsDefinablyAmenable L X ∧
        ∀ H : Subgroup X, IsDefinableSubset L (H : Set X) → H ≠ ⊥ →
          ¬ SubgroupDfg L H κ ∧ ¬ SubgroupFsg L H κ := by
  obtain ⟨_, hmul, hadd, _, hdef, -, h⟩ :=
    expansion_without_dfg_fsg_subgroups (U := U) φ hκ (by simpa using hL) hU
  obtain ⟨i, hproj, h⟩ := exists_commGroup_carrier (selfGroup hmul) hdef h
  exact ⟨_, i, rfl, fun x y => (hproj x y).trans (hadd _ _), h⟩

/-- The language of the structure `(ℚ², +, <, C)` has three symbols. -/
instance : Countable cycLang.Symbols := by
  have : Function.Injective fun s : cycLang.Symbols => (match s with
      | .inl ⟨_, .add⟩ => 0
      | .inr ⟨_, .lt⟩ => 1
      | .inr ⟨_, .cyc⟩ => 2 : ℕ) := by
    rintro (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩) (⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩) h <;> first | rfl | cases h
  exact this.countable

theorem not_forall_isDistal_exists_dfg_subgroup_fsg_quotient {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card < κ → T.IsComplete → T.IsDistal →
      ∀ (U : Type) [L.Structure U] [Nonempty U] [U ⊨ T], L.IsMonster κ U →
        ∀ (n : ℕ) (X : Set (Fin n → U)) [Group X],
          IsDefinableGroup L X → IsDefinablyAmenable L X →
            ∃ H : Subgroup X, H.Normal ∧ IsDefinableSubset L (H : Set X) ∧
              SubgroupDfg L H κ ∧ QuotientFsg L H κ := by
  intro h
  have hT := completeTheory.isComplete cycLang (ℚ × ℚ)
  have hL : cycLang.card < κ := (mk_le_aleph0 (α := cycLang.Symbols)).trans_lt hκ
  obtain ⟨U, hU⟩ := hT.1.exists_isMonster κ
  obtain ⟨X, _, -, -, _, hdef, ham, hno⟩ :=
    expansion_group_without_dfg_fsg_subgroups (.id cycLang) hκ hL hU.isSaturated
  obtain ⟨H, _, hH, hdfg, hfsg⟩ :=
    h cycLang _ hL hT isDistal_and_hasDpRank_two.1 U hU 1 X hdef ham
  by_cases hbot : H = ⊥
  · subst hbot
    refine (hno ⊤ ?_ top_ne_bot).2 (subgroupFsg_top_of_quotientFsg_bot hfsg)
    simpa [IsDefinableSubset] using hdef.1
  · exact (hno H hH hbot).1 hdfg

theorem not_forall_exists_dfg_subgroup_fsg_quotient {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card < κ → T.IsComplete → T.IsNIP →
      ∀ (U : Type) [L.Structure U] [Nonempty U] [U ⊨ T], L.IsMonster κ U →
        ∀ (n : ℕ) (X : Set (Fin n → U)) [Group X],
          IsDefinableGroup L X → IsDefinablyAmenable L X →
            ∃ H : Subgroup X, H.Normal ∧ IsDefinableSubset L (H : Set X) ∧
              SubgroupDfg L H κ ∧ QuotientFsg L H κ :=
  fun h => not_forall_isDistal_exists_dfg_subgroup_fsg_quotient hκ
    fun L T hL hT hD => h L T hL hT hD.1

theorem exists_abelian_group_without_dfg_fsg_subgroups :
    ∃ (L : Language.{0, 0}) (T : L.Theory), Countable L.Symbols ∧ T.IsComplete ∧ T.IsNIP ∧
      ∀ κ : Cardinal.{0}, ℵ₀ < κ →
        ∀ (U : Type) [L.Structure U] [Nonempty U] [U ⊨ T], L.IsSaturated κ U →
          ∃ (X : Set (Fin 1 → U)) (_ : CommGroup X),
            Nontrivial X ∧ IsDefinableGroup L X ∧ IsDefinablyAmenable L X ∧
              ∀ H : Subgroup X, IsDefinableSubset L (H : Set X) → H ≠ ⊥ →
                ¬ SubgroupDfg L H κ ∧ ¬ SubgroupFsg L H κ := by
  refine ⟨cycLang, cycLang.completeTheory (ℚ × ℚ), inferInstance, completeTheory.isComplete _ _,
    isDistal_and_hasDpRank_two.1.1, fun κ hκ U _ _ _ hU => ?_⟩
  obtain ⟨X, i, -, -, h⟩ := expansion_group_without_dfg_fsg_subgroups (.id cycLang) hκ
    ((mk_le_aleph0 (α := cycLang.Symbols)).trans_lt hκ) hU
  exact ⟨X, i, h⟩

end P0055
