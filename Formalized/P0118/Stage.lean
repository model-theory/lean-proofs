module

public import Formalized.P0118.Pieces

/-!
# P0118: one colour

Let `a` be a structure with a colouring `c` and an order, let `p` be a colour, and let `J` be a
buffer (`P0118.exists_buffer`) for the words of pieces for `p`. Suppose that the points near the
colour `p` are ordered as follows: first and last some points of a saturated set `C`, then in
between first a copy of `J`, then the other points, then another copy of `J`. This is a
`P0118.Stage`. Then Duplicator can go on for `k` rounds on the set of the points near `p` outside
`C` and on `J` (`P0118.Stage.game`). If two structures have such stages with the same `J`, and the
sets `C` are isomorphic, then Duplicator can go on for `k` rounds on the two sets of all points near
`p` (`P0118.game_of_stages`).
-/

@[expose] public section

namespace P0118

universe u v w z

variable {σ : ℕ → Type w}

variable {A B : Type u} {s D R : ℕ} {Ty : ∀ {A : Type u}, Str σ A → A → Prop} {p : Fin s}
  {J : OStr.{u} σ (Fin s → Fin (R + 2))}

/-- The order of the points near the colour `p`: outside the saturated set `C` there are first a
copy of `J` (the image of `f false`), then other points, and then another copy of `J` (the image of
`f true`). -/
structure Stage (R : ℕ) (Ty : ∀ {A : Type u}, Str σ A → A → Prop) (p : Fin s)
    (J : OStr.{u} σ (Fin s → Fin (R + 2))) (a : Str σ A) (c : A → Fin s) (key : A → ℕ)
    (C : Set A) (f : Bool → J.V → A) : Prop where
  sat : Sat a R c p C
  emb : ∀ e, Emb J (colStr a R c key) (f e)
  sat_range : ∀ e, Sat a R c p (Set.range (f e))
  reg : ∀ e v, f e v ∈ Reg a R c p
  notMem : ∀ e v, f e v ∉ C
  ne : ∀ v v', f false v ≠ f true v'
  low : ∀ v z, z ∉ C → z ∉ Set.range (f false) → key (f false v) < key z
  high : ∀ v z, z ∉ C → z ∉ Set.range (f true) → key z < key (f true v)
  ty : ∀ x, c x = p → x ∉ C → Ty a x

theorem Stage.game [Finite A] {k : ℕ} {a : Str σ A} {c : A → Fin s} {key : A → ℕ} {C : Set A}
    {f : Bool → J.V → A} (hc : Proper (gaif a) D c Set.univ) (hD : 2 * R + 1 ≤ D)
    (hkey : Function.Injective key) (h : Stage R Ty p J a c key C f)
    (hJ : ∀ M, Word D R Ty p M → Similar k ((J.sum M).sum J) J) :
    Game (Pos (colStr a R c key) J) {z | z ∈ Reg a R c p ∧ z ∉ C} Set.univ k ∅ := by
  let O : Set A := {z | (z ∈ Reg a R c p ∧ z ∉ C) ∧ z ∉ Set.range (f false) ∧
    z ∉ Set.range (f true)}
  have hsat : Sat a R c p O := (sat_reg.inter h.sat.compl).inter
    ((h.sat_range false).compl.inter (h.sat_range true).compl)
  have hM := hJ _ (word_part hc hD hkey (O := O) (fun z hz => hz.1.1) hsat
    fun x hx hxp => h.ty x hxp hx.1.2)
  let g : ((J.sum ((colStr a R c key).sub O)).sum J).V → A :=
    Sum.elim (Sum.elim (f false) Subtype.val) (f true)
  have hlow : ∀ v (o : O), key (f false v) < key o.1 := fun v o => h.low v o.1 o.2.1.2 o.2.2.1
  have hhigh : ∀ v (o : O), key o.1 < key (f true v) := fun v o => h.high v o.1 o.2.1.2 o.2.2.2
  have hlh : ∀ v v', key (f false v) < key (f true v') := fun v v' =>
    h.low v _ (h.notMem true v') (by rintro ⟨u, hu⟩; exact h.ne u v' hu)
  have hinj : Function.Injective g := by
    intro v v' hv
    have hk : key (g v) = key (g v') := congrArg key hv
    rcases v with (v | o) | v <;> rcases v' with (v' | o') | v'
    · exact congrArg (fun u => Sum.inl (Sum.inl u)) ((h.emb false).inj hv)
    · exact absurd hk (hlow v o').ne
    · exact absurd hk (hlh v v').ne
    · exact absurd hk (hlow v' o).ne'
    · exact congrArg (fun u => Sum.inl (Sum.inr u)) (Subtype.ext hv)
    · exact absurd hk (hhigh v' o).ne
    · exact absurd hk (hlh v' v).ne'
    · exact absurd hk (hhigh v o').ne'
    · exact congrArg Sum.inr ((h.emb true).inj hv)
  have hreg : ∀ v, g v ∈ Reg a R c p := by
    rintro ((v | o) | v)
    · exact h.reg false v
    · exact o.2.1.1
    · exact h.reg true v
  have hg : Emb ((J.sum ((colStr a R c key).sub O)).sum J) (colStr a R c key) g := by
    refine ⟨hinj, ?_, ?_, ?_⟩
    · rintro ((v | o) | v)
      · exact (h.emb false).lab_eq v
      · rfl
      · exact (h.emb true).lab_eq v
    · rintro ((v | o) | v) ((v' | o') | v')
      · exact Sum.lex_inl_inl.trans (Sum.lex_inl_inl.trans ((h.emb false).lt_iff v v'))
      · exact Sum.lex_inl_inl.trans (iff_of_true (Sum.Lex.sep _ _) (hlow v o'))
      · exact iff_of_true (Sum.Lex.sep _ _) (hlh v v')
      · exact Sum.lex_inl_inl.trans (iff_of_false Sum.lex_inr_inl (hlow v' o).not_gt)
      · exact Sum.lex_inl_inl.trans (Sum.lex_inr_inr.trans Iff.rfl)
      · exact iff_of_true (Sum.Lex.sep _ _) (hhigh v' o)
      · exact iff_of_false Sum.lex_inr_inl (hlh v' v).not_gt
      · exact iff_of_false Sum.lex_inr_inl (hhigh v o').not_gt
      · exact Sum.lex_inr_inr.trans ((h.emb true).lt_iff v v')
    · intro n r t
      constructor
      · rintro (⟨_, rfl, ⟨t, rfl, ht⟩ | ⟨t, rfl, ht⟩⟩ | ⟨t, rfl, ht⟩)
        · exact ((h.emb false).str_iff n r t).1 ht
        · exact ht
        · exact ((h.emb true).str_iff n r t).1 ht
      · intro ht
        have hall : ∀ Y : Set A, Sat a R c p Y → g (t 0) ∈ Y → ∀ j, g (t j) ∈ Y := fun Y hY h0 =>
          hY.mem_of_rel hc hD (t := fun i => g (t i)) ht (fun i => hreg (t i)) h0
        rcases h0 : t 0 with (v | o) | v
        · have key := hall _ (h.sat_range false) (by rw [h0]; exact ⟨v, rfl⟩)
          choose u hu using key
          obtain rfl : t = Sum.inl ∘ Sum.inl ∘ u := funext fun j => hinj (hu j).symm
          exact Or.inl ⟨_, rfl, Or.inl ⟨u, rfl, ((h.emb false).str_iff n r u).2 ht⟩⟩
        · have key := hall O hsat (by rw [h0]; exact o.2)
          have e : t = Sum.inl ∘ Sum.inr ∘ fun j => (⟨g (t j), key j⟩ : O) :=
            funext fun j => hinj rfl
          exact Or.inl ⟨_, e, Or.inr ⟨_, rfl, ht⟩⟩
        · have key := hall _ (h.sat_range true) (by rw [h0]; exact ⟨v, rfl⟩)
          choose u hu using key
          obtain rfl : t = Sum.inr ∘ u := funext fun j => hinj (hu j).symm
          exact Or.inr ⟨u, rfl, ((h.emb true).str_iff n r u).2 ht⟩
  have hrange : (Set.range g : Set (colStr a R c key).V) = {z | z ∈ Reg a R c p ∧ z ∉ C} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      refine ⟨hreg v, ?_⟩
      rcases v with (v | o) | v
      · exact h.notMem false v
      · exact o.2.1.2
      · exact h.notMem true v
    · rintro z hz
      by_cases h1 : z ∈ Set.range (f false)
      · obtain ⟨v, rfl⟩ := h1
        exact ⟨Sum.inl (Sum.inl v), rfl⟩
      · by_cases h2 : z ∈ Set.range (f true)
        · obtain ⟨v, rfl⟩ := h2
          exact ⟨Sum.inr v, rfl⟩
        · exact ⟨Sum.inl (Sum.inr ⟨z, hz, h1, h2⟩), rfl⟩
  have h1 := hg.game k
  rw [hrange] at h1
  have h2 := Game.swap (Q := Pos (colStr a R c key) _) (fun _ => Pos.swap) h1
  exact (Game.comp (O := Pos (colStr a R c key) J) (fun _ _ h h' => Pos.anti h h')
    (fun _ _ => Pos.comp) h2 hM).anti_pos (Set.empty_subset _)

/-! ### Two structures -/

/-- If a relation holds for a tuple of points near `p`, then either all of them or none of them
belong to a given saturated set. So a union of two partial isomorphisms, one on the saturated set
and one outside of it, preserves the relation. -/
theorem rel_union {a : Str σ A} {b : Str σ B} {c : A → Fin s}
    (hc : Proper (gaif a) D c Set.univ) (hD : 2 * R + 1 ≤ D) {C : Set A} (hC : Sat a R c p C)
    {S₁ S₂ : Set (A × B)} (hS₁ : PartialIso a b S₁) (hS₂ : PartialIso a b S₂)
    (h₁ : ∀ q ∈ S₁, q.1 ∈ Reg a R c p ∧ q.1 ∈ C) (h₂ : ∀ q ∈ S₂, q.1 ∈ Reg a R c p ∧ q.1 ∉ C)
    {n : ℕ} {r : σ (n + 1)} {x : Fin (n + 1) → A} {y : Fin (n + 1) → B}
    (hxy : ∀ i, (x i, y i) ∈ S₁ ∪ S₂) (hx : a _ r x) : b _ r y := by
  have hreg : ∀ i, x i ∈ Reg a R c p := fun i => (hxy i).elim (fun h => (h₁ _ h).1)
    fun h => (h₂ _ h).1
  rcases hxy 0 with h0 | h0
  · refine (hS₁.rel_iff r fun i => (hxy i).resolve_right fun h => (h₂ _ h).2 ?_).1 hx
    exact hC.mem_of_rel hc hD hx hreg (h₁ _ h0).2 i
  · refine (hS₂.rel_iff r fun i => (hxy i).resolve_left fun h => (h₂ _ h0).2 ?_).1 hx
    exact hC.mem_of_rel hc hD hx hreg (h₁ _ h).2 0

/-- Let two structures with colourings and orders have saturated sets `C` and `C'` such that
Duplicator can go on for `k` rounds on the points near `p` outside these sets, and let `S` be an
isomorphism of the parts of these sets near `p`. If corresponding points of `C` and `C'` are
compared in the same way with all points outside, then Duplicator can go on for `k` rounds on the
sets of all points near `p`. -/
theorem game_of_stages {k : ℕ} {a : Str σ A} {b : Str σ B} {c : A → Fin s} {c' : B → Fin s}
    {key : A → ℕ} {key' : B → ℕ} (hc : Proper (gaif a) D c Set.univ)
    (hc' : Proper (gaif b) D c' Set.univ) (hD : 2 * R + 1 ≤ D) {C : Set A} {C' : Set B}
    (hC : Sat a R c p C) (hC' : Sat b R c' p C')
    (hA : Game (Pos (colStr a R c key) J) {z | z ∈ Reg a R c p ∧ z ∉ C} Set.univ k ∅)
    (hB : Game (Pos (colStr b R c' key') J) {z | z ∈ Reg b R c' p ∧ z ∉ C'} Set.univ k ∅)
    {S : Set (A × B)} (hS : Pos (colStr a R c key) (colStr b R c' key') S)
    (hSC : ∀ z w, (z, w) ∈ S → (z ∈ C ↔ w ∈ C'))
    (hl : ∀ z ∈ C, z ∈ Reg a R c p → ∃ w, (z, w) ∈ S)
    (hr : ∀ w ∈ C', w ∈ Reg b R c' p → ∃ z, (z, w) ∈ S)
    (hcross : ∀ z w, (z, w) ∈ S → z ∈ C → ∀ q ∉ C, ∀ q' ∉ C',
      (key z < key q ↔ key' w < key' q') ∧ (key q < key z ↔ key' q' < key' w)) :
    Game (Pos (colStr a R c key) (colStr b R c' key')) (Reg a R c p) (Reg b R c' p) k ∅ := by
  have hreg : ∀ z w, (z, w) ∈ S → (z ∈ Reg a R c p ↔ w ∈ Reg b R c' p) := by
    intro z w h
    rw [← lab_le_iff_mem_reg, ← lab_le_iff_mem_reg]
    have := hS.lab_eq h
    change lab _ _ _ _ = lab _ _ _ _ at this
    rw [this]
  -- the two parts
  have h₂ : Game (Pos (colStr a R c key) (colStr b R c' key')) {z | z ∈ Reg a R c p ∧ z ∉ C}
      {z | z ∈ Reg b R c' p ∧ z ∉ C'} k ∅ :=
    (Game.comp (O := Pos (colStr a R c key) (colStr b R c' key'))
      (fun _ _ h h' => Pos.anti h h') (fun _ _ => Pos.comp) hA
      (Game.swap (Q := Pos J (colStr b R c' key')) (fun _ => Pos.swap) hB)).anti_pos
        (Set.empty_subset _)
  let T : Set (A × B) := {q | q ∈ S ∧ q.1 ∈ Reg a R c p ∧ q.1 ∈ C}
  have h₁ : Game (fun S₁ : Set (A × B) => S₁ ⊆ T) {z | z ∈ Reg a R c p ∧ z ∈ C}
      {z | z ∈ Reg b R c' p ∧ z ∈ C'} k ∅ := by
    refine Game.anti (fun _ _ h h' => h.trans h') (Set.empty_subset T)
      (Game.iso (P := fun S₁ : Set (A × B) => S₁ ⊆ T) subset_rfl ?_ ?_ k)
    · rintro z ⟨hz, hzC⟩
      obtain ⟨w, hw⟩ := hl z hzC hz
      exact ⟨w, ⟨(hreg z w hw).1 hz, (hSC z w hw).1 hzC⟩, hw, hz, hzC⟩
    · rintro w ⟨hw, hwC⟩
      obtain ⟨z, hz⟩ := hr w hwC hw
      exact ⟨z, ⟨(hreg z w hz).2 hw, (hSC z w hz).2 hwC⟩, hz, (hreg z w hz).2 hw,
        (hSC z w hz).2 hwC⟩
  have key : Game (Pos (colStr a R c key) (colStr b R c' key'))
      ({z | z ∈ Reg a R c p ∧ z ∈ C} ∪ {z | z ∈ Reg a R c p ∧ z ∉ C})
      ({z | z ∈ Reg b R c' p ∧ z ∈ C'} ∪ {z | z ∈ Reg b R c' p ∧ z ∉ C'}) k (∅ ∪ ∅) := by
    refine Game.union ?_ h₁ (Game.mem (by simp) h₂)
    rintro S₁ S₂ hS₁ ⟨hP, hS₂⟩
    have hP₁ : Pos (colStr a R c key) (colStr b R c' key') S₁ := hS.anti fun q hq => (hS₁ hq).1
    have hC₁ : ∀ q ∈ S₁, q.1 ∈ C ∧ q.2 ∈ C' := fun q hq =>
      ⟨(hS₁ hq).2.2, (hSC _ _ (hS₁ hq).1).1 (hS₁ hq).2.2⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rintro x y (h | h) x' y' (h' | h')
      · exact hP₁.iso.eq_iff h h'
      · exact iff_of_false (fun e => (hS₂ _ h').1.2 (e ▸ (hC₁ _ h).1))
          fun e => (hS₂ _ h').2.2 (e ▸ (hC₁ _ h).2)
      · exact iff_of_false (fun e => (hS₂ _ h).1.2 (e ▸ (hC₁ _ h').1))
          fun e => (hS₂ _ h).2.2 (e ▸ (hC₁ _ h').2)
      · exact hP.iso.eq_iff h h'
    · intro n r x y hxy
      constructor
      · exact rel_union hc hD hC hP₁.iso hP.iso (fun q hq => (hS₁ hq).2)
          (fun q hq => (hS₂ q hq).1) hxy
      · refine rel_union hc' hD hC' hP₁.iso.swap hP.iso.swap (fun q hq => ?_)
          (fun q hq => (hS₂ _ hq).2) fun i => ?_
        · exact ⟨(hreg _ _ (hS₁ hq).1).1 (hS₁ hq).2.1, (hC₁ _ hq).2⟩
        · exact hxy i
    · rintro x y (h | h)
      · exact hP₁.lab_eq h
      · exact hP.lab_eq h
    · rintro x y (h | h) x' y' (h' | h') hll
      · exact hP₁.lt_iff h h' hll
      · exact (hcross x y (hS₁ h).1 (hC₁ _ h).1 x' (hS₂ _ h').1.2 y' (hS₂ _ h').2.2).1
      · exact (hcross x' y' (hS₁ h').1 (hC₁ _ h').1 x (hS₂ _ h).1.2 y (hS₂ _ h).2.2).2
      · exact hP.lt_iff h h' hll
  have e₁ : {z | z ∈ Reg a R c p ∧ z ∈ C} ∪ {z | z ∈ Reg a R c p ∧ z ∉ C} = Reg a R c p := by
    ext z
    by_cases hz : z ∈ C <;> simp [hz]
  have e₂ : {z | z ∈ Reg b R c' p ∧ z ∈ C'} ∪ {z | z ∈ Reg b R c' p ∧ z ∉ C'} =
      Reg b R c' p := by
    ext z
    by_cases hz : z ∈ C' <;> simp [hz]
  exact key.cast e₁ e₂ (Set.union_empty _)

end P0118
