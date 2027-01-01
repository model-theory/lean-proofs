module

public import Formalized.P0045.Criterion
public import Formalized.P0045.Example
public import Formalized.P0045.NTP2
public import Mathlib.ModelTheory.Skolem
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# P0045: the coloured ultrametric spaces

The first example of the paper on P0045, *Invariant types with the same Morley sequences need not be
compatible in NTP₂ theories*, is the theory of the generic coloured ultrametric spaces. Here this is
the theory `P0045.T` of the spaces in `Formalized.P0045.Defs`. We prove Theorem 1.3 of the paper for
it.

* `P0045.main_ultrametric`: the theory `P0045.T` is complete and NTP₂, and every `κ`-saturated model
  of it, where `κ` is uncountable, has a countable elementary substructure `M` and two global types
  `p` and `q` in one variable with the properties (i), (ii) and (iii) of the theorem
  (`P0045.IsCounterexample`).

## The proof

Remove one point `z` from a countable elementary substructure of the saturated model, and call the
rest `M`. Both types are limits of heights of `M` along an ultrafilter on the set of the finite
subsets `F` of `M`. For every `F` we choose a height that is above all heights in `F` and such that
the balls of this height around the points of `F` are not red (`P0045.IsCofinal`). According to `p`
the ball around `z` is red, and according to `q` it is not. Morley sequences of both types over `M`
are descending sequences of heights above `M` at which no ball around a point of `M` is red, and all
sequences of this kind have the same type over `M` (`P0045.IsCofinal.isDescending`,
`P0045.IsDescending.sameTypeOver`). The point `z` can be approximated by points of `M`. So the
criterion in `Formalized.P0045.Criterion` applies. In it `ρ(y, x)` says that the ball of height `x`
around `y` is red, and `λ(x, e)` says that `x ≤ e` if `x` is a height.
-/

@[expose] public section

open Cardinal Filter FirstOrder FirstOrder.Language

namespace P0045

open Space

section Heights

variable {U : Type} [lang.Structure U]

/-- The red balls around the points of an elementary substructure. -/
theorem R_coe_iff (N : lang.ElementarySubstructure U) (u t : N) :
    (ofStructure N).R u t ↔ (ofStructure U).R u t :=
  relMap_R (X := U) (Subtype.val ∘ ![u, t])

/-- The balls of an elementary substructure. -/
theorem E_coe_iff (N : lang.ElementarySubstructure U) (t u v : N) :
    (ofStructure N).E t u v ↔ (ofStructure U).E t u v :=
  relMap_E (X := U) (Subtype.val ∘ ![t, u, v])

/-- Let the tuple `d` realize the restriction to `B` of the limit of the tuples `c i`. Then `d` has
a first-order property with parameters from `B` if and only if almost all tuples `c i` have it. -/
theorem iff_eventually_of_realizes [Nonempty U] {α ι : Type*} {𝒰 : Ultrafilter ι} {c : ι → α → U}
    {B : Set U} {d : α → U} (hd : (GlobalType.limit (L := lang) 𝒰 c).Realizes B d)
    {P : ∀ M : Theory.ModelType.{0, 0, 0} (∅ : lang.Theory), (α ⊕ B → M) → Prop}
    (hP : Elementary P) : P (.of ∅ U) (Sum.elim d fun x : B => (x : U)) ↔
      ∀ᶠ i in (𝒰 : Filter ι), P (.of ∅ U) (Sum.elim (c i) fun x : B => (x : U)) := by
  obtain ⟨φ, hφ⟩ := hP
  exact (hφ (.of ∅ U) _).symm.trans ((hd.realize_iff φ _ fun i => i.2).symm.trans
    (GlobalType.contains_limit.trans (eventually_congr (.of_forall fun i => hφ (.of ∅ U) _))))

/-- An ultrafilter on the finite subsets of `M` such that every element of `M` belongs to almost all
of them. -/
noncomputable def cofinalUltrafilter (M : Set U) : Ultrafilter (Finset M) := .of atTop

omit [lang.Structure U] in
/-- Every element of `M` belongs to almost all finite subsets of `M`. -/
theorem eventually_mem {M : Set U} (x : M) :
    ∀ᶠ F in (cofinalUltrafilter M : Filter (Finset M)), x ∈ F :=
  ((eventually_ge_atTop {x}).filter_mono (Ultrafilter.of_le _)).mono fun _ hF =>
    hF (Finset.mem_singleton_self x)

/-- The family of heights `t F` in `M`, for the finite subsets `F` of `M`, is **cofinal**: the
height `t F` is above all heights in `F`, and the balls of height `t F` around the points of `F` are
not red. -/
structure IsCofinal (M : Set U) (t : Finset M → U) : Prop where
  mem : ∀ F, t F ∈ M
  height : ∀ F, (ofStructure U).le (t F) (t F)
  above : ∀ (F : Finset M) (x : M), x ∈ F → (ofStructure U).le (x : U) x →
    ¬ (ofStructure U).le (t F) x
  not_R : ∀ (F : Finset M) (x : M), x ∈ F → ¬ (ofStructure U).R (x : U) (t F)

/-- The global type that is the limit of the heights `t F`. -/
noncomputable def heightType (M : Set U) (t : Finset M → U) : lang.GlobalType U (Fin 1) :=
  .limit (cofinalUltrafilter M) fun F _ => t F

/-- A Morley sequence of the limit of a cofinal family of heights is a descending sequence of
heights above all heights of `M`, and the balls of these heights around the points of `M` are not
red. -/
theorem IsCofinal.isDescending [Nonempty U] {M : Set U} {t : Finset M → U} (ht : IsCofinal M t)
    {a : ℕ → Fin 1 → U} (ha : (heightType M t).IsMorleySequence M a) :
    IsDescending (ofStructure U) M a := by
  have h (i : ℕ) (x : U) (hx : x ∈ M) (hx' : (ofStructure U).le x x) :
      ¬ (ofStructure U).le (a i 0) x := fun h => by
    have key := iff_eventually_of_realizes (ha i) (elementary_le (.inl 0) (.inr ⟨x, .inl hx⟩))
    obtain ⟨F, hF, hF'⟩ := ((key.1 h).and (eventually_mem ⟨x, hx⟩)).exists
    exact ht.above F ⟨x, hx⟩ hF' hx' hF
  refine ⟨fun i => ?_, h, fun i j hj hij => ?_, fun i x hx hR => ?_⟩
  · have key := iff_eventually_of_realizes (ha i) (elementary_le (.inl 0) (.inl 0))
    exact key.2 (.of_forall ht.height)
  · have key := iff_eventually_of_realizes (ha i)
      (elementary_le (.inr ⟨a j 0, .inr ⟨j, hj, 0, rfl⟩⟩) (.inl 0))
    obtain ⟨F, hF⟩ := (key.1 hij).exists
    exact h j (t F) (ht.mem F) (ht.height F) hF
  · have key := iff_eventually_of_realizes (ha i) (elementary_R (.inr ⟨x, .inl hx⟩) (.inl 0))
    obtain ⟨F, hF, hF'⟩ := ((key.1 hR).and (eventually_mem ⟨x, hx⟩)).exists
    exact ht.not_R F ⟨x, hx⟩ hF' hF

end Heights

/-- **The coloured ultrametric spaces.** Let `U` be a `κ`-saturated model of the theory `T` of the
generic coloured ultrametric spaces, where `κ` is uncountable. Then there are a countable elementary
substructure `M` of `U` and two global types that are a counterexample over `M`. -/
theorem exists_isCounterexample {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) (U : Type) [lang.Structure U]
    [Nonempty U] [U ⊨ T] (hUκ : lang.IsSaturated κ U) :
    ∃ (M : lang.ElementarySubstructure U) (p q : lang.GlobalType U (Fin 1)), Countable M ∧
      IsCounterexample M p q := by
  classical
  have hU := isSpace_of_model U
  have hU' := isGeneric_of_model U
  have := infinite_of_isGeneric hU'
  -- a countable elementary substructure `N` that contains a point `z`
  obtain ⟨z, hz⟩ := hU'.exists_point
  obtain ⟨N, hzN, hN⟩ := exists_elementarySubstructure_card_eq lang ({z} : Set U)
    (ℵ₀ : Cardinal.{0}) le_rfl (by simp) (by simpa using card_lang_le) (by simp)
  have : Countable N := by
    rw [← mk_le_aleph0_iff]
    simpa using hN.le
  have : Nonempty N := ⟨⟨z, hzN rfl⟩⟩
  have hNs := isSpace_of_model N
  have hNg := isGeneric_of_model N
  let z' : N := ⟨z, hzN rfl⟩
  have hz' : ¬ (ofStructure N).le z' z' := fun h => hz ((le_coe_iff N z' z').1 h)
  -- `M` consists of the other elements of `N`
  obtain ⟨M, hM⟩ := exists_elementarySubstructure_ne N hNs hNg hz'
  have hMN {x : U} : x ∈ M ↔ x ∈ N ∧ x ≠ z := by
    rw [← SetLike.mem_coe, hM]
    rfl
  have hMt (t : N) (ht : (ofStructure N).le t t) : (t : U) ∈ M :=
    hMN.2 ⟨t.2, fun h => hz (h ▸ (le_coe_iff N t t).1 ht)⟩
  have : Countable M :=
    ((Set.to_countable (N : Set U)).mono fun x hx => (hMN.1 hx).1).to_subtype
  have : Nonempty M := by
    obtain ⟨t, ht, -⟩ := hNg.exists_height_above ∅
    exact ⟨⟨t, hMt t ht⟩⟩
  -- a finite subset `F` of `M`, considered in `N`
  let i : M → N := fun x => ⟨x, (hMN.1 x.2).1⟩
  have hi (F : Finset M) : z' ∉ F.image i := fun h => by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
    exact (hMN.1 x.2).2 (congrArg Subtype.val hx)
  have hiF {F : Finset M} {x : M} (hx : x ∈ F) : i x ∈ F.image i := Finset.mem_image_of_mem i hx
  -- cofinal families of heights at which the ball around `z` is red, or not red
  have key (ε : Prop) : ∃ t : Finset M → U, IsCofinal (M : Set U) t ∧
      ∀ F, (ofStructure U).R z (t F) ↔ ε := by
    choose t ht ht₁ ht₂ ht₃ using fun F : Finset M =>
      hNs.exists_cofinal_height hNg hz' (F.image i) (hi F) ε
    refine ⟨fun F => t F, ⟨fun F => hMt _ (ht F), fun F => (le_coe_iff N _ _).1 (ht F),
      fun F x hx hx' h => ?_, fun F x hx h => ?_⟩, fun F => ?_⟩
    · exact ht₁ F (i x) (hiF hx) ((le_coe_iff N (i x) (i x)).2 hx') ((le_coe_iff N _ (i x)).2 h)
    · exact ht₂ F (i x) (hiF hx) ((R_coe_iff N (i x) _).2 h)
    · exact (R_coe_iff N z' (t F)).symm.trans (ht₃ F)
  obtain ⟨t, ht, htR⟩ := key True
  obtain ⟨s, hs, hsR⟩ := key False
  -- the formulas "the ball of height `x` around `y` is red" and "if `x` is a height, then `x ≤ e`"
  obtain ⟨ρ, hρ⟩ := elementary_R (0 : Fin 2) 1
  obtain ⟨lt, hlt⟩ := (elementary_le (0 : Fin 2) 0).imp (elementary_le (0 : Fin 2) 1)
  have hρ' (y x : U) : ρ.Realize ![y, x] ↔ (ofStructure U).R y x := hρ (.of ∅ U) _
  have hlt' (x e : U) : lt.Realize ![x, e] ↔
      ((ofStructure U).le x x → (ofStructure U).le x e) := hlt (.of ∅ U) _
  -- points `y F` in the same ball as `z` at heights `e F`
  choose y e hy he he' hE using fun F : Finset M => hNs.exists_cofinal_pair hNg hz' (F.image i)
  refine ⟨M, heightType M t, heightType M s, inferInstance,
    isCounterexample_of_near (ρ := ρ) (lt := lt) (z := z) hUκ hκ M
      (GlobalType.isFinitelySatisfiableIn_limit fun F _ => ht.mem F)
      (GlobalType.isFinitelySatisfiableIn_limit fun F _ => hs.mem F) (fun a b ha hb =>
        IsDescending.sameTypeOver hU hU' (exists_closed_subset M (isSpace_of_model M))
          (ht.isDescending ha) (hs.isDescending hb)) ?_ ?_ (l := atTop)
      (y := fun F => y F) (u := fun F => e F)
      (fun F => hMN.2 ⟨(y F).2, fun h => hy F (Subtype.ext h)⟩) (fun F => hMt _ (he F))
      (fun F x hx => ?_) fun c hc => ?_⟩
  · exact GlobalType.contains_limit.2 (.of_forall fun F =>
      (realize_relabel_cons _ _ _ _).2 ((hρ' z (t F)).2 ((htR F).2 trivial)))
  · intro h
    obtain ⟨F, hF⟩ := (GlobalType.contains_limit.1 h).exists
    exact (hsR F).1 ((hρ' z (s F)).1 ((realize_relabel_cons _ _ _ _).1 hF))
  · -- the balls of height `x ≤ e F` around `y F` and around `z` are the same
    have hE' : (ofStructure U).E (e F) (y F) z := (E_coe_iff N (e F) (y F) z').1 (hE F)
    have hx' := (hlt' x (e F)).1 hx
    rw [hρ', hρ']
    exact ⟨fun h => hU.R_congr (hU.E_mono (hx' (hU.R_height h)) hE') h,
      fun h => hU.R_congr (hU.E_symm (hU.E_mono (hx' (hU.R_height h)) hE')) h⟩
  · filter_upwards [eventually_ge_atTop {(⟨c, hc⟩ : M)}] with F hF
    have hcF : (⟨c, hc⟩ : M) ∈ F := hF (Finset.mem_singleton_self _)
    -- a height `c` of `M` lies below `e F`
    have hce (h : (ofStructure U).le c c) : (ofStructure U).le c (e F) := by
      refine (hU.total ((le_coe_iff N _ _).1 (he F)) h).resolve_left fun h' => ?_
      exact he' F (i ⟨c, hc⟩) (hiF hcF) ((le_coe_iff N (i ⟨c, hc⟩) (i ⟨c, hc⟩)).2 h)
        ((le_coe_iff N _ (i ⟨c, hc⟩)).2 h')
    refine ⟨(hlt' _ _).2 hce, fun x hx => (hlt' _ _).2 fun hx' => ?_⟩
    have hxc := (hlt' x c).1 hx hx'
    exact hU.trans hxc (hce (hU.right hxc))

/-- **Theorem 1.3 of the paper for the theory in (a).** The theory `P0045.T` of the generic coloured
ultrametric spaces is a complete NTP₂ theory in a countable language. Let `U` be a `κ`-saturated
model of this theory, where `κ` is an uncountable cardinal. Then there are a countable elementary
substructure `M` of `U` and two global types `p` and `q` in one variable with the following
properties. Both types are finitely satisfiable in `M`, and hence invariant over `M`. All Morley
sequences of `p` and of `q` over `M` have the same type over `M`. There are countable sets `B` and
`C` that contain `M` such that `B` is independent from `C` over `M`, but the restrictions of `p` to
`B` and of `q` to `C` have no common realization. Moreover, for no conjugate `B'` of `B` over `M`
the restrictions of `p` to `B'` and of `q` to `C` have a common realization that is independent from
`B' ∪ C` over `M`. -/
theorem main_ultrametric : lang.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNTP2 ∧
    ∀ (κ : Cardinal.{0}) (U : T.ModelType.{0, 0, 0}), ℵ₀ < κ → lang.IsSaturated κ U →
      ∃ (M : lang.ElementarySubstructure U) (p q : lang.GlobalType U (Fin 1)), Countable M ∧
        IsCounterexample M p q :=
  ⟨card_lang_le, isComplete_T, isNTP2_T, fun _ U hκ hU => exists_isCounterexample hκ U hU⟩

end P0045
