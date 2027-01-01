module

public import Formalized.P0041.Basic
public import Formalized.Common.Hyperimaginary.Orbits

/-!
# Supports of hyperimaginaries

We keep the assumptions of `Formalized.P0041.Basic`. Let `e` be a hyperimaginary. The groups
`Fix F B` consist of the automorphisms that fix the elements of `B` and preserve the positions.

* `P0041.map_eq_of_small`: if `e` has only a small number of conjugates under `Fix F B`, then
  `Fix F B` fixes `e`.
* `P0041.map_eq_of_inter`: if `Fix F S` and `Fix F Q` fix `e`, then so does `Fix F (S ∩ Q)`.
* `P0041.exists_support`: for each small set `A` of hyperimaginaries there is a small closed set `S`
  such that `Fix F S` fixes all members of `A` and every element of `S` has only finitely many
  conjugates over `A`.

The proofs use pairs of automorphisms `ρ`, `α` such that `ρ S` and `α S` are in a general position
over `B` (`P0041.IsFree`). Any two such pairs are conjugate.
-/

@[expose] public noncomputable section

namespace P0041

open Cardinal FirstOrder Language Rounded

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G} {𝕄 : Type 1} [R.lang.Structure 𝕄] {F : R.Frame 𝕄} {B C S Q : Set 𝕄}
  {σ τ ρ α ρ' α' : 𝕄 ≃[R.lang] 𝕄} {e : Hyperimaginary.{0, 0, 1, 0} R.lang 𝕄}

/-! ### Automorphisms that preserve the positions -/

theorem refl_mem_fix (F : R.Frame 𝕄) (B : Set 𝕄) : Language.Equiv.refl R.lang 𝕄 ∈ Fix F B :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem comp_mem_fix (hτ : τ ∈ Fix F B) (hσ : σ ∈ Fix F B) : τ.comp σ ∈ Fix F B :=
  ⟨fun x hx => by rw [Language.Equiv.comp_apply, hσ.1 x hx, hτ.1 x hx],
    fun x => by rw [Language.Equiv.comp_apply, hτ.2, hσ.2]⟩

theorem symm_mem_fix (hσ : σ ∈ Fix F B) : σ.symm ∈ Fix F B :=
  ⟨σ.symm_apply_eq_self hσ.1, fun x => by
    conv_rhs => rw [← σ.apply_symm_apply x, hσ.2]⟩

theorem fix_anti (h : B ⊆ C) : Fix F C ⊆ Fix F B := fun _ hσ =>
  ⟨fun x hx => hσ.1 x (h hx), hσ.2⟩

/-- If an automorphism preserves the position of one element, then it preserves all positions. -/
theorem IsBig.pos_eq (hF : IsBig F) {x₀ : 𝕄} (h : F.pos (σ x₀) = F.pos x₀) (x : 𝕄) :
    F.pos (σ x) = F.pos x := by
  obtain ⟨s, hs⟩ := hF.fits.exists_shift hF.conn σ
  have h₀ := hs x₀
  rw [h, left_eq_add] at h₀
  rw [hs, h₀, add_zero]

/-- If `Fix F S` fixes `e`, then two automorphisms that preserve the positions and agree on `S` have
the same effect on `e`. -/
theorem map_eq_map_of_eqOn (h : ∀ σ ∈ Fix F S, e.map σ = e) (hσ : ∀ x, F.pos (σ x) = F.pos x)
    (hτ : ∀ x, F.pos (τ x) = F.pos x) (hστ : ∀ x ∈ S, σ x = τ x) : e.map σ = e.map τ := by
  have h₁ : τ.symm.comp σ ∈ Fix F S := by
    refine ⟨fun x hx => ?_, fun x => ?_⟩
    · rw [Language.Equiv.comp_apply, hστ x hx, Language.Equiv.symm_apply_apply]
    · rw [Language.Equiv.comp_apply, ← hσ x, ← hτ (τ.symm (σ x)), Language.Equiv.apply_symm_apply]
  have h₂ := h _ h₁
  rw [← Hyperimaginary.map_map, Hyperimaginary.map_symm_eq_iff] at h₂
  exact h₂

/-! ### Free pairs -/

/-- The automorphisms `ρ` and `α` form a **free pair** on `S` over `B`: they fix `B` and preserve
the positions, the elements of `α S` that do not lie in `B` do not lie in `ρ S`, and the colours
between `ρ S` and `α S` are given by the chosen rounding. -/
structure IsFree (F : R.Frame 𝕄) (B S : Set 𝕄) (ρ α : 𝕄 ≃[R.lang] 𝕄) : Prop where
  left : ρ ∈ Fix F B
  right : α ∈ Fix F B
  ne : ∀ x ∈ S, x ∉ B → ∀ y ∈ S, ρ y ≠ α x
  col : ∀ x ∈ S, x ∉ B → ∀ y ∈ S, y ∉ B → ∀ k,
    F.col k (ρ y) (α x) = rd R k (F.pos x - F.pos y)

theorem IsFree.eq_iff (h : IsFree F B S ρ α) {x y : 𝕄} (hx : x ∈ S) (hy : y ∈ S) :
    ρ y = α x ↔ y = x ∧ x ∈ B := by
  by_cases hxB : x ∈ B
  · rw [h.right.1 x hxB, ← h.left.1 x hxB, ρ.injective.eq_iff, h.left.1 x hxB]
    exact (and_iff_left hxB).symm
  · exact iff_of_false (h.ne x hx hxB y hy) fun h' => hxB h'.2

/-- Any two free pairs on `S` over `B` are conjugate. -/
theorem IsFree.exists_conj [ProperSpace P] [Nonempty 𝕄] [𝕄 ⊨ R.theory] (hF : IsBig F)
    [Small.{0} S] (hS : F.Closed S) (h : IsFree F B S ρ α) (h' : IsFree F B S ρ' α') :
    ∃ g : 𝕄 ≃[R.lang] 𝕄, ∀ x ∈ S, g (ρ x) = ρ' x ∧ g (α x) = α' x := by
  have hc := F.comp_of_conn hF.conn
  have hmv (σ : 𝕄 ≃[R.lang] 𝕄) (n : ℕ) (x : 𝕄) : F.mv n (σ x) = σ (F.mv n x) :=
    ((hF.fits.embeds_equiv σ).mv n x).symm
  have hcol (σ : 𝕄 ≃[R.lang] 𝕄) (k : ℕ) (x y : 𝕄) : F.col k (σ x) (σ y) = F.col k x y :=
    (hF.fits.embeds_equiv σ).col k x y (hc x y)
  -- the colours between the two parts are the same for both pairs
  have key (k : ℕ) (x y : S) : F.col k (ρ' y) (α' x) = F.col k (ρ y) (α x) := by
    by_cases hx : (x : 𝕄) ∈ B
    · rw [h.right.1 x hx, h'.right.1 x hx, ← h.left.1 x hx, hcol, h.left.1 x hx]
      conv_lhs => rw [← h'.left.1 x hx, hcol]
    by_cases hy : (y : 𝕄) ∈ B
    · rw [h.left.1 y hy, h'.left.1 y hy, ← h.right.1 y hy, hcol, h.right.1 y hy]
      conv_lhs => rw [← h'.right.1 y hy, hcol]
    rw [h.col x x.2 hx y y.2 hy, h'.col x x.2 hx y y.2 hy]
  obtain ⟨g, hg⟩ := Rounding.Frame.Alike.exists_equiv hF.isMonster hF.fits
    (lift_mk_lt_lift_univ (S ⊕ S)) (F := F)
    (a := Sum.elim (fun x : S => ρ x) fun x : S => α x)
    (b := Sum.elim (fun x : S => ρ' x) fun x : S => α' x) <| by
      refine ⟨?_, ?_, fun i j => iff_of_true (hc _ _) (hc _ _), ?_⟩
      · rintro n (x | x)
        · exact ⟨.inl ⟨F.mv n x, hS n x x.2⟩, hmv ρ n x, hmv ρ' n x⟩
        · exact ⟨.inr ⟨F.mv n x, hS n x x.2⟩, hmv α n x, hmv α' n x⟩
      · rintro (x | x) (y | y)
        · exact ρ.injective.eq_iff.trans ρ'.injective.eq_iff.symm
        · exact (h.eq_iff y.2 x.2).trans (h'.eq_iff y.2 x.2).symm
        · exact eq_comm.trans (((h.eq_iff x.2 y.2).trans (h'.eq_iff x.2 y.2).symm).trans eq_comm)
        · exact α.injective.eq_iff.trans α'.injective.eq_iff.symm
      · rintro k (x | x) (y | y) -
        · exact (hcol ρ' k x y).trans (hcol ρ k x y).symm
        · exact key k y x
        · exact (F.col_symm k _ _ (hc _ _)).trans
            ((congrArg _ (key k x y)).trans (F.col_symm k _ _ (hc _ _)).symm)
        · exact (hcol α' k x y).trans (hcol α k x y).symm
  exact ⟨g, fun x hx => ⟨hg (.inl ⟨x, hx⟩), hg (.inr ⟨x, hx⟩)⟩⟩

/-- For a small family of automorphisms `ρ i` in `Fix F B` there is one `α` that forms a free pair
with all of them. -/
theorem exists_isFree [ProperSpace P] [Nonempty 𝕄] [𝕄 ⊨ R.theory] (hF : IsBig F) [Small.{0} S]
    (hB : F.Closed B) (hS : F.Closed S) (hBS : B ⊆ S) (hS₀ : S.Nonempty) {I : Type*} [Small.{0} I]
    (ρ : I → 𝕄 ≃[R.lang] 𝕄) (hρ : ∀ i, ρ i ∈ Fix F B) :
    ∃ α ∈ Fix F B, ∀ i, IsFree F B S (ρ i) α := by
  have hY : F.Closed (S ∪ ⋃ i, ρ i '' S) :=
    hS.union (.iUnion fun i => hS.image (hF.fits.embeds_equiv (ρ i)))
  obtain ⟨α, hα, hα', h⟩ := exists_free hF hB hY (hBS.trans Set.subset_union_left)
    (hS₀.mono Set.subset_union_left) 0 fun _ => rfl
  have hαB : α ∈ Fix F B := ⟨hα, fun x => by rw [hα', add_zero]⟩
  have hmem (i : I) (y : 𝕄) (hy : y ∈ S) : ρ i y ∈ S ∪ ⋃ i, ρ i '' S :=
    .inr (Set.mem_iUnion.2 ⟨i, y, hy, rfl⟩)
  refine ⟨α, hαB, fun i => ⟨hρ i, hαB, fun x hx hxB y hy hxy => ?_, fun x hx hxB y hy hyB k => ?_⟩⟩
  · exact (h x (.inl hx) hxB).1 (hxy ▸ hmem i y hy)
  · have hyB' : ρ i y ∉ B := fun h' => hyB <| by
      rwa [(ρ i).injective ((hρ i).1 _ h')] at h'
    rw [(h x (.inl hx) hxB).2 _ (hmem i y hy) hyB' k, add_zero, (hρ i).2]

/-! ### Hyperimaginaries with few conjugates -/

/-- **Small orbits are trivial.** If the hyperimaginary `e` has only a small number of conjugates
under the automorphisms that fix the small closed set `B` and preserve the positions, then all these
automorphisms fix `e`. -/
theorem map_eq_of_small [ProperSpace P] [Nonempty 𝕄] [𝕄 ⊨ R.theory] (hF : IsBig F) [Small.{0} B]
    (hB : F.Closed B) (h : Small.{0} {e' | ∃ σ ∈ Fix F B, e.map σ = e'}) :
    ∀ σ ∈ Fix F B, e.map σ = e := by
  -- a small closed set `S` that contains `B` and a representative of `e`
  let S : Set 𝕄 := B ∪ F.gen (insert (Classical.arbitrary 𝕄) (Set.range e.rep))
  have hS : F.Closed S := hB.union (F.closed_gen _)
  have hS₀ : S.Nonempty := ⟨_, .inr (F.subset_gen _ (Set.mem_insert _ _))⟩
  have he (i) : e.rep i ∈ S :=
    .inr (F.subset_gen _ (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
  choose ρ hρ hρe using fun o : {e' | ∃ σ ∈ Fix F B, e.map σ = e'} => o.2
  obtain ⟨α, hα, hαρ⟩ := exists_isFree hF hB hS Set.subset_union_left hS₀ ρ hρ
  -- the two members of a free pair have the same effect on `e`
  have key {ρ' α'} (h' : IsFree F B S ρ' α') : e.map ρ' = e.map α' := by
    let o : {e' | ∃ σ ∈ Fix F B, e.map σ = e'} := ⟨e.map α, α, hα, rfl⟩
    obtain ⟨g, hg⟩ := (hαρ o).exists_conj hF hS h'
    calc e.map ρ' = (e.map (ρ o)).map g := by
          rw [Hyperimaginary.map_map]
          exact Hyperimaginary.map_congr fun i => (hg _ (he i)).1.symm
      _ = (e.map α).map g := by rw [hρe]
      _ = e.map α' := by
          rw [Hyperimaginary.map_map]
          exact Hyperimaginary.map_congr fun i => (hg _ (he i)).2
  intro σ hσ
  obtain ⟨α', -, h'⟩ := exists_isFree hF hB hS Set.subset_union_left hS₀
    (fun b : Bool => if b then σ else Language.Equiv.refl R.lang 𝕄) fun b => by
      cases b
      exacts [refl_mem_fix F B, hσ]
  exact (key (h' true)).trans ((key (h' false)).symm.trans e.map_refl)

/-- **Intersections of supports.** If the automorphisms in `Fix F S` and those in `Fix F Q` fix `e`,
then so do the automorphisms in `Fix F (S ∩ Q)`. -/
theorem map_eq_of_inter [ProperSpace P] [Nonempty 𝕄] [𝕄 ⊨ R.theory] (hF : IsBig F) [Small.{0} S]
    [Small.{0} Q] (hS : F.Closed S) (hQ : F.Closed Q) (h₁ : ∀ σ ∈ Fix F S, e.map σ = e)
    (h₂ : ∀ σ ∈ Fix F Q, e.map σ = e) : ∀ σ ∈ Fix F (S ∩ Q), e.map σ = e := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rwa [Set.empty_inter]
  intro τ hτ
  -- `α` moves `S` away from itself over `Q`
  obtain ⟨α, hα, hα'⟩ := exists_isFree hF hQ (hS.union hQ) Set.subset_union_right ⟨x₀, .inl hx₀⟩
    (fun _ : Unit => Language.Equiv.refl R.lang 𝕄) fun _ => refl_mem_fix F Q
  have h₃ : IsFree F (S ∩ Q) S (Language.Equiv.refl R.lang 𝕄) α :=
    ⟨refl_mem_fix F _, fix_anti Set.inter_subset_right hα,
      fun x hx hxB y hy => (hα' ()).ne x (.inl hx) (fun h => hxB ⟨hx, h⟩) y (.inl hy),
      fun x hx hxB y hy hyB => (hα' ()).col x (.inl hx) (fun h => hxB ⟨hx, h⟩) y (.inl hy)
        fun h => hyB ⟨hy, h⟩⟩
  -- `β` moves `S` away from itself and from `τ S` over `S ∩ Q`
  obtain ⟨β, hβ, hβ'⟩ := exists_isFree hF (hS.inter hQ) hS Set.inter_subset_left ⟨x₀, hx₀⟩
    (fun b : Bool => if b then τ else Language.Equiv.refl R.lang 𝕄) fun b => by
      cases b
      exacts [refl_mem_fix F _, hτ]
  have h₄ : IsFree F (S ∩ Q) S (Language.Equiv.refl R.lang 𝕄) β := hβ' false
  have h₅ : IsFree F (S ∩ Q) S τ β := hβ' true
  have heβ : e.map β = e := by
    obtain ⟨g, hg⟩ := h₃.exists_conj hF hS h₄
    have hg₀ (x : 𝕄) (hx : x ∈ S) : g x = x := (hg x hx).1
    have hg' : g ∈ Fix F S := ⟨hg₀, hF.pos_eq (congrArg F.pos (hg₀ x₀ hx₀))⟩
    calc e.map β = e.map (g.comp α) := map_eq_map_of_eqOn h₁ hβ.2
          (fun x => by rw [Language.Equiv.comp_apply, hg'.2, hα.2]) fun x hx => (hg x hx).2.symm
      _ = e := by rw [← Hyperimaginary.map_map, h₂ α hα, h₁ g hg']
  obtain ⟨g, hg⟩ := h₄.exists_conj hF hS h₅
  have hg₀ (x : 𝕄) (hx : x ∈ S) : g x = τ x := (hg x hx).1
  have hg' : ∀ x, F.pos (g x) = F.pos x := hF.pos_eq (x₀ := x₀) (by rw [hg₀ x₀ hx₀, hτ.2])
  calc e.map τ = e.map g := map_eq_map_of_eqOn h₁ hτ.2 hg' fun x hx => (hg₀ x hx).symm
    _ = e.map (g.comp β) := by rw [← Hyperimaginary.map_map, heβ]
    _ = e.map β := map_eq_map_of_eqOn h₁
        (fun x => by rw [Language.Equiv.comp_apply, hg', hβ.2]) hβ.2 fun x hx => (hg x hx).2
    _ = e := heβ

/-- **Supports.** For each small set `A` of hyperimaginaries there is a small closed set `S` such
that the automorphisms that fix `S` and preserve the positions fix all members of `A`, and every
element of `S` has only finitely many conjugates over `A`. -/
theorem exists_support [ProperSpace P] [Nonempty 𝕄] [𝕄 ⊨ R.theory] (hF : IsBig F)
    (A : Set (Hyperimaginary.{0, 0, 1, 0} R.lang 𝕄)) [Small.{0} A] :
    ∃ S : Set 𝕄, Small.{0} S ∧ F.Closed S ∧ (∀ σ ∈ Fix F S, FixesAll σ A) ∧
      ∀ x ∈ S, {y | ∃ τ : 𝕄 ≃[R.lang] 𝕄, FixesAll τ A ∧ τ x = y}.Finite := by
  let S₀ : Set 𝕄 := F.gen (⋃ e : A, Set.range e.1.rep)
  have hS₀ : F.Closed S₀ := F.closed_gen _
  have h₁ (σ : 𝕄 ≃[R.lang] 𝕄) (hσ : σ ∈ Fix F S₀) : FixesAll σ A := fun e he => by
    conv_rhs => rw [← e.map_refl]
    exact Hyperimaginary.map_congr fun i =>
      hσ.1 _ (F.subset_gen _ (Set.mem_iUnion.2 ⟨⟨e, he⟩, Set.mem_range_self i⟩))
  obtain ⟨σ, hσ, hfin⟩ := hF.isMonster.exists_fixesAll_finite_orbit A S₀ S₀
  have h₂ (τ : 𝕄 ≃[R.lang] 𝕄) (hτ : τ ∈ Fix F (σ '' S₀)) : FixesAll τ A := fun e he => by
    have h₃ : e.map ((σ.symm.comp τ).comp σ) = e := by
      conv_rhs => rw [← e.map_refl]
      refine Hyperimaginary.map_congr fun i => ?_
      rw [Language.Equiv.comp_apply, Language.Equiv.comp_apply, hτ.1 _ ⟨_, F.subset_gen _
        (Set.mem_iUnion.2 ⟨⟨e, he⟩, Set.mem_range_self i⟩), rfl⟩, Language.Equiv.symm_apply_apply]
      rfl
    rwa [← Hyperimaginary.map_map, hσ e he, ← Hyperimaginary.map_map,
      Hyperimaginary.map_symm_eq_iff, hσ e he] at h₃
  refine ⟨S₀ ∩ σ '' S₀, inferInstance, hS₀.inter (hS₀.image (hF.fits.embeds_equiv σ)),
    fun τ hτ e he => map_eq_of_inter hF hS₀ (hS₀.image (hF.fits.embeds_equiv σ))
      (fun τ hτ => h₁ τ hτ e he) (fun τ hτ => h₂ τ hτ e he) τ hτ, ?_⟩
  rintro _ ⟨hx, p, hp, rfl⟩
  refine (hfin p hp hx).subset ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact ⟨τ.comp σ, hτ.comp hσ, Language.Equiv.comp_apply _ _ _⟩

end P0041
