module

public import Formalized.P0111.IsoOn

/-!
# P0111: sets that are spanned by a finite set

The finite set `X` *spans* the finite set `X'` (`P0111.Str.Spans`) if `X ⊆ X'` and if no other set
between `X` and `X'` is closed in `X'`. If forced elements are added to `X` one at a time, then all
sets that arise in this way are spanned by `X`. So `X` lies in a finite closed subset of `V` if
there is a bound for the number of elements of the subsets of `V` that are spanned by `X`
(`P0111.Str.exists_closed_of_spans`).

Such a bound can be found in another structure, because the notion depends only on the levels and
on the incidences in `X'` (`P0111.Str.Spans.card_le`). For the union of two sets `A₁` and `A₂` we
will use a structure in which `A₁` and a copy of `A₂` have only a finite set in common, and in which
there are no other relations (`P0111.Str.exists_copies`).
-/

@[expose] public section

namespace P0111

open Finset

namespace Str

variable {Ω : Type*} {S : Str Ω} {X X' : Finset Ω}

/-- The set `X` **spans** the finite set `X'`: it is a subset of `X'`, and no other set between `X`
and `X'` is closed in `X'`. -/
def Spans (S : Str Ω) (X X' : Finset Ω) : Prop :=
  X ⊆ X' ∧ ∀ T ⊆ X', X ⊆ T → S.ClosedIn (X' : Set Ω) (T : Set Ω) → T = X'

theorem spans_self (S : Str Ω) (X : Finset Ω) : S.Spans X X :=
  ⟨subset_rfl, fun _ h₁ h₂ _ => h₁.antisymm h₂⟩

/-- A forced element can be added. -/
theorem Spans.insert [DecidableEq Ω] (h : S.Spans X X') {z : Ω} (hf : S.Forced X' z) :
    S.Spans X (insert z X') := by
  refine ⟨h.1.trans (subset_insert z X'), fun T hT hXT hTc => ?_⟩
  -- the trace of `T` on `X'` is closed in `X'`, so `X' ⊆ T`
  have h₁ : T ∩ X' = X' := by
    refine h.2 _ inter_subset_right (subset_inter hXT h.1) ?_
    rw [coe_inter]
    exact hTc.inter_right (coe_subset.2 (subset_insert z X'))
  have h₂ : X' ⊆ T := inter_eq_right.1 h₁
  -- the forced element belongs to `T`
  exact hT.antisymm (insert_subset
    (hTc.mem_of_forced (coe_subset.2 h₂) (mem_coe.2 (mem_insert_self z X')) hf) h₂)

/-- If the subsets of `V` that are spanned by `X` have at most `K` elements, then `X` lies in a
finite closed subset of `V`. -/
theorem exists_closed_of_spans {V : Set Ω} (hX : (X : Set Ω) ⊆ V) (K : ℕ)
    (h : ∀ X' : Finset Ω, (X' : Set Ω) ⊆ V → S.Spans X X' → #X' ≤ K) :
    ∃ Z : Finset Ω, X ⊆ Z ∧ S.ClosedIn V Z := by
  classical
  by_contra hcon
  -- otherwise we could go on adding forced elements
  have key : ∀ n, ∃ X' : Finset Ω, (X' : Set Ω) ⊆ V ∧ S.Spans X X' ∧ n ≤ #X' := by
    intro n
    induction n with
    | zero => exact ⟨X, hX, S.spans_self X, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨X', h₁, h₂, h₃⟩ := ih
      have h₄ : ¬ S.ClosedIn V X' := fun h₄ => hcon ⟨X', h₂.1, h₄⟩
      rw [closedIn_iff_not_forced h₁] at h₄
      push Not at h₄
      obtain ⟨z, hz, hz', hf⟩ := h₄
      refine ⟨Insert.insert z X', ?_, h₂.insert hf, ?_⟩
      · rw [coe_insert]
        exact Set.insert_subset hz h₁
      · rw [card_insert_of_notMem hz']
        exact Nat.succ_le_succ h₃
  obtain ⟨X', h₁, h₂, h₃⟩ := key (K + 1)
  exact absurd (h X' h₁ h₂) (by omega)

/-- Let `X` span `X'`, and let `j` be an injective map from `X'` into a subset `V'` of another
structure that preserves levels and incidences. If the finite closed subset `H` of `V'` contains the
image of `X`, then it contains the image of `X'`, and so `X'` has at most as many elements as
`H`. -/
theorem Spans.card_le {Ω' : Type*} (h : S.Spans X X') {S' : Str Ω'} {V' : Set Ω'} {j : Ω → Ω'}
    (hj : Set.InjOn j X') (hjV : ∀ z ∈ X', j z ∈ V') (hlev : ∀ z ∈ X', S'.lev (j z) = S.lev z)
    (hI : ∀ x ∈ X', ∀ l ∈ X', S.I x l → S'.I (j x) (j l)) {H : Finset Ω'} (hH : S'.ClosedIn V' H)
    (hX : ∀ x ∈ X, j x ∈ H) : #X' ≤ #H := by
  classical
  -- the elements whose image lies in `H` form a closed subset of `X'`
  have hT : X'.filter (fun z => j z ∈ H) = X' := by
    refine h.2 _ (filter_subset _ _) (fun x hx => mem_filter.2 ⟨h.1 hx, hX x hx⟩) ?_
    refine ⟨coe_subset.2 (filter_subset _ _), fun l hl hl' T hT hTl => ?_, fun x hx hx' F hF => ?_⟩
    · have hT' : ∀ x ∈ T, x ∈ X' ∧ j x ∈ H := fun x hx => mem_filter.1 (hT hx)
      have := hH.line (j l) (hjV l hl) (fun h' => hl' (mem_coe.2 (mem_filter.2 ⟨hl, h'⟩)))
        (T.image j) (by
          rw [coe_image]
          rintro _ ⟨x, hx, rfl⟩
          exact (hT' x hx).2)
        (by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
          exact hI x (hT' x hx).1 l hl (hTl x hx))
      rwa [card_image_of_injOn (hj.mono fun x hx => (hT' x hx).1), hlev l hl] at this
    · have hF' : ∀ l ∈ F, l ∈ X' ∧ j l ∈ H := fun l hl => mem_filter.1 (hF hl)
      have := hH.point (j x) (hjV x hx) (fun h' => hx' (mem_coe.2 (mem_filter.2 ⟨hx, h'⟩)))
        (F.image j) (by
          rw [coe_image]
          rintro _ ⟨l, hl, rfl⟩
          exact (hF' l hl).2)
      refine le_trans ?_ this
      rw [load, load, sum_image (hj.mono fun l hl => (hF' l hl).1)]
      refine sum_le_sum fun l hl => ?_
      by_cases hi : S.I x l
      · rw [inc_eq hi, inc_eq (hI x hx l (hF' l hl).1 hi), hlev l (hF' l hl).1]
      · rw [inc_eq_zero hi]
        exact S'.inc_nonneg _ _
  rw [← hT]
  exact card_le_card_of_injOn j (fun z hz => (mem_filter.1 hz).2)
    (hj.mono (coe_subset.2 (filter_subset _ _)))

/-! ### Two sets with a small intersection -/

section Copies

variable {C₀ : Set Ω}

open scoped Classical in
/-- The map from `A₂` into the structure in which `A₁` and a copy of `A₂` have only the elements of
`C₀` in common. -/
noncomputable def copyMap (C₀ : Set Ω) (z : Ω) : Ω ⊕ Ω := if z ∈ C₀ then .inl z else .inr z

theorem copyMap_of_mem {z : Ω} (hz : z ∈ C₀) : copyMap C₀ z = .inl z := ite_eq_left hz

theorem copyMap_of_notMem {z : Ω} (hz : z ∉ C₀) : copyMap C₀ z = .inr z := ite_eq_right hz

theorem elim_copyMap (C₀ : Set Ω) (z : Ω) : Sum.elim id id (copyMap C₀ z) = z := by
  by_cases hz : z ∈ C₀
  · rw [copyMap_of_mem hz, Sum.elim_inl, id]
  · rw [copyMap_of_notMem hz, Sum.elim_inr, id]

/-- The images of `A₁` and `A₂` have only the elements of `C₀` in common. -/
theorem inl_image_inter_copyMap_image {A₁ A₂ : Set Ω} (h₁ : C₀ ⊆ A₁) (h₂ : C₀ ⊆ A₂) :
    Sum.inl '' A₁ ∩ copyMap C₀ '' A₂ = Sum.inl '' C₀ := by
  refine Set.Subset.antisymm ?_ fun x hx => ⟨Set.image_mono h₁ hx, ?_⟩
  · rintro _ ⟨⟨x, _, rfl⟩, ⟨y, _, hy⟩⟩
    by_cases hy' : y ∈ C₀
    · rw [copyMap_of_mem hy'] at hy
      exact ⟨y, hy', hy⟩
    · rw [copyMap_of_notMem hy'] at hy
      cases hy
  · obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, h₂ hz, copyMap_of_mem hz⟩

/-- The set `A₁` and a copy of `A₂` that has only the elements of `C₀` in common with `A₁` are parts
of one structure on `Ω ⊕ Ω`, which has no other relations. -/
theorem exists_copies (S : Str Ω) (A₁ A₂ C₀ : Set Ω) : ∃ S' : Str (Ω ⊕ Ω),
    IsoOn S S' Sum.inl A₁ ∧ IsoOn S S' (copyMap C₀) A₂ ∧
    (∀ x y, S'.I x y → (x ∈ Sum.inl '' A₁ ∧ y ∈ Sum.inl '' A₁) ∨
      (x ∈ copyMap C₀ '' A₂ ∧ y ∈ copyMap C₀ '' A₂)) ∧
    ∀ x y, S'.R x y → (x ∈ Sum.inl '' A₁ ∧ y ∈ Sum.inl '' A₁) ∨
      (x ∈ copyMap C₀ '' A₂ ∧ y ∈ copyMap C₀ '' A₂) := by
  let V : Bool → Set Ω := fun r => r.rec A₂ A₁
  let g : Bool → Ω → Ω ⊕ Ω := fun r => r.rec (copyMap C₀) Sum.inl
  -- common elements of the images come from the same element
  have hg : ∀ r t y y', g r y = g t y' → y = y' := by
    have : ∀ r y, Sum.elim id id (g r y) = y := by
      rintro (_ | _) y
      exacts [elim_copyMap C₀ y, rfl]
    intro r t y y' h
    rw [← this r y, h, this t y']
  obtain ⟨S', h₁, h₂, h₃⟩ := exists_glue (fun _ => S) V g (fun r y _ z _ h => hg r r y z h)
    (fun r t y _ y' _ h => by rw [hg r t y y' h])
    (fun r t y _ z _ y' _ z' _ h h' hi => by rwa [← hg r t y y' h, ← hg r t z z' h'])
    (fun r t y _ z _ y' _ z' _ h h' hi => by rwa [← hg r t y y' h, ← hg r t z z' h'])
  refine ⟨S', h₁ true, h₁ false, fun x y h => ?_, fun x y h => ?_⟩
  · obtain ⟨_ | _, h⟩ := h₂ x y h
    exacts [.inr h, .inl h]
  · obtain ⟨_ | _, h⟩ := h₃ x y h
    exacts [.inr h, .inl h]

end Copies

end Str

end P0111
