module

public import Formalized.Common.Rounded.Diagram
public import Formalized.Common.Rounded.Glue
public import Formalized.Common.TreeProperty

/-!
# The theory of rounded structures is simple

Let `R` be a rounding with a proper space of positions, for example the rounding of a line or of a
circle. This file proves that the theory `R.theory` of rounded structures (see
`Formalized.Common.Rounded.Theory`) is simple: no formula has the tree property. The proof is direct
and does not use the general theory of forking.

* `Rounded.Rounding.Frame.exists_glue_copies`, `Rounded.Rounding.Frame.exists_glue_row`: many copies
  of one part of a frame are glued to one copy of another part.
* `Rounded.Rounding.isSimple_theory`: the theory of rounded structures is simple.

The idea of the proof is as follows. If `φ(x; y)` has the tree property, then there are a model, a
number `k` and tuples `f 0, f 1, …` such that no `k` of the formulas `φ(x; f l)` have a common
solution, but `φ(x; f 0)` has a solution `a`. We can also assume that all pairs `(f l, f l')` with
`l < l'` have the same type, and that there is a tuple `e` that has the same type over `a` as `f 0`
and over which all `f l` have the same type
(`FirstOrder.Language.Theory.HasTreeProperty.exists_row`). Because of `e`, all `f l` have the same
points in common with `a`, and the same positions wherever they are in a component with points of
`a`. So the model embeds into a rounded structure with a copy `x` of `a` that has the same colours
with every `f l` as `a` has with `f 0`. This structure embeds into another model. There `x` is a
solution of all formulas `φ(x; f l)`, because types are determined by diagrams
(`Formalized.Common.Rounded.Diagram`). So any `k` of these formulas have a common solution in the
first model, too. This is a contradiction.
-/

@[expose] public noncomputable section

universe u

namespace Rounded

open FirstOrder Language

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G}

namespace Rounding.Frame

/-! ### Gluing of copies -/

/-- **Gluing of copies.** Let `A` and `B` be closed sets in a frame `F` on `N`. Suppose that `B` has
copies in `N`, given by embeddings `g l : B → N`, which are disjoint in the sense that a common
point of two copies comes from one point of `B`. Suppose further that `g l` fixes the points of
`A ∩ B`, and that it keeps the component and the position of every point of `B` whose component
contains a point of `A`.

Then `F` extends to a frame `D` on the union of `N` and a second copy of the complement of `B`, and
there is a map `j` such that for every `l` the map that is `j` on `A` and `g l` on `B` is an
embedding of `A ∪ B` into `D`. -/
theorem exists_glue_copies {N : Type u} (F : R.Frame N) {Λ : Type*} {A B : Set N}
    (hA : F.Closed A) (hB : F.Closed B) (g : Λ → B → N) (hg : ∀ l, (F.on hB).Embeds F (g l))
    (hinj : ∀ l l' x y, g l x = g l' y → x = y) (hfix : ∀ l (x : B), x.1 ∈ A → g l x = x)
    (hpos : ∀ l, ∀ x ∈ A, ∀ y : B, F.comp x y → F.comp x (g l y) ∧ F.pos (g l y) = F.pos y) :
    ∃ (D : R.Frame (N ⊕ {z // z ∉ B})) (j : N → N ⊕ {z // z ∉ B}), F.Embeds D .inl ∧
      ∀ l, ∃ ϑ : ↥(A ∪ B) → N ⊕ {z // z ∉ B}, (F.on (hA.union hB)).Embeds D ϑ ∧
        (∀ x, x.1 ∈ A → ϑ x = j x) ∧ ∀ (x) (hx : x.1 ∈ B), ϑ x = .inl (g l ⟨x, hx⟩) := by
  classical
  -- the points outside `B` get a second copy
  let Z : Type u := N ⊕ {z // z ∉ B}
  let π : Z → N := Sum.elim id Subtype.val
  let j : N → Z := fun x => if h : x ∈ B then .inl x else .inr ⟨x, h⟩
  have hjB {x : N} (hx : x ∈ B) : j x = .inl x := dite_eq_left hx
  have hjA (z : {z // z ∉ B}) : j z = .inr z := dite_eq_right z.2
  have hπj (x : N) : π (j x) = x := by
    by_cases h : x ∈ B
    exacts [congrArg π (hjB h), congrArg π (hjA ⟨x, h⟩)]
  let mv : ℕ → Z → Z := fun n => Sum.elim (fun x => .inl (F.mv n x)) fun z => j (F.mv n z)
  have hπ (n : ℕ) (x : Z) : π (mv n x) = F.mv n (π x) := by
    obtain x | z := x
    exacts [rfl, hπj _]
  have hπfix (n : ℕ) (x : Z) (h : F.mv n (π x) = π x) : mv n x = x := by
    obtain x | z := x
    exacts [congrArg Sum.inl h, (congrArg j h).trans (hjA z)]
  -- the second copy of a component that contains no point of `B` is a new component, except in the
  -- case that there is only one component
  let new : Z → Prop := Sum.elim (fun _ => False) fun z => ¬R.conn ∧ ∀ y : B, ¬F.comp z y
  let comp : Z → Z → Prop := fun x y => F.comp (π x) (π y) ∧ (new x ↔ new y)
  have hsymm {x y : Z} (h : comp x y) : comp y x := ⟨F.comp_equiv.symm h.1, h.2.symm⟩
  -- the copies of `A ∪ B`
  let ϑ : Λ → ↥(A ∪ B) → Z := fun l x => if h : x.1 ∈ B then .inl (g l ⟨x, h⟩) else .inr ⟨x, h⟩
  have hϑB (l : Λ) (x : ↥(A ∪ B)) (h : x.1 ∈ B) : ϑ l x = .inl (g l ⟨x, h⟩) := dite_eq_left h
  have hϑ (l : Λ) (x : ↥(A ∪ B)) : (∃ h : x.1 ∈ B, ϑ l x = .inl (g l ⟨x, h⟩)) ∨
      ∃ h : x.1 ∉ B, x.1 ∈ A ∧ ϑ l x = .inr ⟨x, h⟩ := by
    by_cases h : x.1 ∈ B
    exacts [.inl ⟨h, hϑB l x h⟩, .inr ⟨h, x.2.resolve_right h, dite_eq_right h⟩]
  have hϑA (l : Λ) (x : ↥(A ∪ B)) (hx : x.1 ∈ A) : ϑ l x = j x := by
    by_cases h : x.1 ∈ B
    · rw [hϑB l x h, hfix l _ hx, hjB h]
    · exact (dite_eq_right h).trans (hjA ⟨x, h⟩).symm
  have hϑmv (l : Λ) (n : ℕ) (x : ↥(A ∪ B)) :
      ϑ l ⟨F.mv n x, hA.union hB n x x.2⟩ = mv n (ϑ l x) := by
    obtain ⟨hx, ex⟩ | ⟨_, hx, ex⟩ := hϑ l x <;> rw [ex]
    · exact (hϑB l _ (hB n x hx)).trans (congrArg Sum.inl ((hg l).mv n ⟨x, hx⟩))
    · exact hϑA l _ (hA n x hx)
  -- the distance of a point of `A` and a point of a copy of `B`
  have hmix (l : Λ) (x : {z // z ∉ B}) (hx : x.1 ∈ A) (y : B) :
      comp (.inr x) (.inl (g l y)) ↔ F.comp x y := by
    refine ⟨fun ⟨h, h'⟩ => ?_, fun h => ⟨(hpos l x hx y h).1, fun h' => h'.2 y h, False.elim⟩⟩
    by_cases hc : R.conn
    · exact F.comp_of_conn hc _ _
    · obtain ⟨z, hz⟩ : ∃ z : B, F.comp x z := by
        by_contra! h''
        exact h'.1 ⟨hc, h''⟩
      exact F.comp_equiv.trans hz (((hg l).comp z y).1
        (F.comp_equiv.trans (F.comp_equiv.symm (hpos l x hx z hz).1) h))
  have hϑcomp (l : Λ) (x y : ↥(A ∪ B)) : comp (ϑ l x) (ϑ l y) ↔ F.comp x y := by
    obtain ⟨hx, ex⟩ | ⟨hx, hx', ex⟩ := hϑ l x <;> obtain ⟨hy, ey⟩ | ⟨hy, hy', ey⟩ := hϑ l y <;>
      rw [ex, ey]
    · exact (and_iff_left Iff.rfl).trans ((hg l).comp ⟨x, hx⟩ ⟨y, hy⟩)
    · exact ⟨fun h => F.comp_equiv.symm ((hmix l ⟨y, hy⟩ hy' ⟨x, hx⟩).1 (hsymm h)),
        fun h => hsymm ((hmix l ⟨y, hy⟩ hy' ⟨x, hx⟩).2 (F.comp_equiv.symm h))⟩
    · exact hmix l ⟨x, hx⟩ hx' ⟨y, hy⟩
    · exact ⟨And.left, fun h => ⟨h, and_congr_right fun _ => forall_congr' fun z =>
        not_congr ⟨F.comp_equiv.trans (F.comp_equiv.symm h), F.comp_equiv.trans h⟩⟩⟩
  have hϑpos (l : Λ) (x y : ↥(A ∪ B)) (h : F.comp x y) :
      F.pos (π (ϑ l y)) - F.pos (π (ϑ l x)) = F.pos y - F.pos x := by
    obtain ⟨hx, ex⟩ | ⟨hx, hx', ex⟩ := hϑ l x <;> obtain ⟨hy, ey⟩ | ⟨hy, hy', ey⟩ := hϑ l y <;>
      rw [ex, ey]
    · exact (hg l).pos_sub (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) h
    · exact congrArg (F.pos y - ·) (hpos l y hy' ⟨x, hx⟩ (F.comp_equiv.symm h)).2
    · exact congrArg (· - F.pos x) (hpos l x hx' ⟨y, hy⟩ h).2
    · rfl
  have hϑinj (l l' : Λ) (x y : ↥(A ∪ B)) (h : ϑ l x = ϑ l' y) : x = y := by
    obtain ⟨hx, ex⟩ | ⟨hx, -, ex⟩ := hϑ l x <;> obtain ⟨hy, ey⟩ | ⟨hy, -, ey⟩ := hϑ l' y <;>
      rw [ex, ey] at h
    · exact Subtype.ext (Subtype.mk.inj (hinj l l' _ _ (Sum.inl_injective h)))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact Subtype.ext (Subtype.mk.inj (Sum.inr_injective h))
  -- a common point of `N` and a copy of `A ∪ B` lies in the copy of `B`
  have hinl (l : Λ) (x : ↥(A ∪ B)) (y : N) (h : .inl y = ϑ l x) :
      ∃ hx : x.1 ∈ B, y = g l ⟨x, hx⟩ := by
    obtain ⟨hx, ex⟩ | ⟨hx, -, ex⟩ := hϑ l x <;> rw [ex] at h
    exacts [⟨hx, Sum.inl_injective h⟩, (Sum.inl_ne_inr h).elim]
  have hcross (l : Λ) (x y : ↥(A ∪ B)) (x' y' : N) (hx' : .inl x' = ϑ l x)
      (hy' : .inl y' = ϑ l y) :
      (F.comp x' y' ↔ F.comp x y) ∧ (F.comp x y → ∀ k, F.col k x' y' = F.col k x y) := by
    obtain ⟨hx, rfl⟩ := hinl l x x' hx'
    obtain ⟨hy, rfl⟩ := hinl l y y' hy'
    exact ⟨(hg l).comp ⟨x, hx⟩ ⟨y, hy⟩, fun h k => (hg l).col k ⟨x, hx⟩ ⟨y, hy⟩ h⟩
  let N' : Option Λ → Type u := fun o => o.elim N fun _ => ↥(A ∪ B)
  let F' : ∀ o, R.Frame (N' o)
    | none => F
    | some _ => F.on (hA.union hB)
  let i' : ∀ o, N' o → Z
    | none => .inl
    | some l => ϑ l
  obtain ⟨D, -, -, -, hD⟩ := R.exists_glue F' i' mv comp (F.pos ∘ π)
    ⟨fun _ => ⟨F.comp_equiv.refl _, Iff.rfl⟩, hsymm,
      fun h h' => ⟨F.comp_equiv.trans h.1 h'.1, h.2.trans h'.2⟩⟩
    (fun hc x y => by
      have key (x : Z) : ¬new x := by
        obtain x | z := x
        exacts [id, fun h => h.1 hc]
      exact ⟨F.comp_of_conn hc _ _, iff_of_false (key x) (key y)⟩)
    (F.acyclic.of_map π hπ hπfix)
    (fun n m x h hne => F.index_inj n m (π x) (by rw [← hπ, ← hπ, h]) fun e => hne (hπfix n x e))
    (fun
      | none => Sum.inl_injective
      | some l => hϑinj l l)
    (fun
      | none => fun _ _ => rfl
      | some l => hϑmv l)
    (fun
      | none => fun _ _ => and_iff_left Iff.rfl
      | some l => hϑcomp l)
    (fun
      | none => fun _ _ _ => rfl
      | some l => hϑpos l)
    (fun
      | none, none => fun x y x' y' hx hy _ k => by
        rw [show x = x' from Sum.inl_injective hx, show y = y' from Sum.inl_injective hy]
      | none, some l => fun x y x' y' hx hy h =>
        have := hcross l x' y' x y hx hy
        this.2 (this.1.1 h)
      | some l, none => fun x y x' y' hx hy h k =>
        ((hcross l x y x' y' hx.symm hy.symm).2 h k).symm
      | some l, some l' => fun x y x' y' hx hy _ k => by
        rw [show x = x' from hϑinj l l' x x' hx, show y = y' from hϑinj l l' y y' hy])
  exact ⟨D, j, hD none, fun l => ⟨ϑ l, hD (some l), hϑA l, hϑB l⟩⟩

/-- **Gluing along a row.** Suppose that `(a, e)` and `(a, f 0)` have the same diagram, that all
`f l` have the same diagram over `e`, and that all pairs `(f l, f l')` with `l < l'` have the same
diagram. Then the frame embeds into a frame with a tuple `x` such that all `(x, f l)` have the same
diagram as `(a, f 0)`. -/
theorem exists_glue_row {N : Type u} {F : R.Frame N} {α β : Type*} {a : α → N} {e : β → N}
    {f : ℕ → β → N} (h₁ : F.SameDiagram F (Sum.elim a e) (Sum.elim a (f 0)))
    (h₂ : ∀ l, F.SameDiagram F (Sum.elim (f l) e) (Sum.elim (f 0) e))
    (h₃ : ∀ l l', l < l' → F.SameDiagram F (Sum.elim (f l) (f l')) (Sum.elim (f 0) (f 1))) :
    ∃ (Z : Type u) (D : R.Frame Z) (i : N → Z) (x : α → Z), F.Embeds D i ∧
      ∀ l, F.SameDiagram D (Sum.elim a (f 0)) (Sum.elim x (i ∘ f l)) := by
  have h₀ (l : ℕ) : F.SameDiagram F (f 0) (f l) := ((h₂ l).comp_right Sum.inl).symm
  -- a common point of the copies number `l` and `l'` comes from one point
  have hlt {l l' : ℕ} (hl : l < l') {p q : List ℕ × β} (h : F.at (f l) p = F.at (f l') q) :
      F.at (f 0) p = F.at (f 0) q := by
    have key {m m' : ℕ} (hm : m < m') :
        F.at (f m) p = F.at (f m') q ↔ F.at (f 0) p = F.at (f 1) q :=
      (h₃ m m' hm).eq_iff (p.1, .inl p.2) (q.1, .inr q.2)
    have h01 := (key hl).1 h
    exact ((h₀ 1).eq_iff p q).2
      (((key one_lt_two).2 h01).trans (((key two_pos).2 h01).symm.trans h01))
  choose g hg hgf using fun l => (h₀ l).exists_embeds
  have key := F.exists_glue_copies (F.closed_range_at a) (F.closed_range_at (f 0)) g hg ?_ ?_ ?_
  · obtain ⟨D, j, hi, hϑ⟩ := key
    refine ⟨_, D, .inl, j ∘ a, hi, fun l => ?_⟩
    obtain ⟨ϑ, h, hA, hB⟩ := hϑ l
    let v : α ⊕ β → ↥(Set.range (F.at a) ∪ Set.range (F.at (f 0))) :=
      Sum.elim (fun s => ⟨a s, .inl ⟨([], s), rfl⟩⟩) fun s => ⟨f 0 s, .inr ⟨([], s), rfl⟩⟩
    have := ((F.on_embeds _).sameDiagram v).symm.trans (h.sameDiagram v)
    rwa [show Subtype.val ∘ v = Sum.elim a (f 0) by ext (s | s) <;> rfl,
      show ϑ ∘ v = Sum.elim (j ∘ a) (.inl ∘ f l) from funext <| Sum.rec
        (fun s => hA _ ⟨([], s), rfl⟩)
        fun s => (hB _ ⟨([], s), rfl⟩).trans (congrArg Sum.inl (hgf l ([], s)))] at this
  · rintro l l' ⟨_, p, rfl⟩ ⟨_, q, rfl⟩ h
    rw [hgf, hgf] at h
    obtain hl | rfl | hl := lt_trichotomy l l'
    exacts [Subtype.ext (hlt hl h), Subtype.ext (((h₀ l).eq_iff p q).2 h),
      Subtype.ext (hlt hl h.symm).symm]
  · rintro l ⟨_, q, rfl⟩ ⟨p, hp : F.at a p = F.at (f 0) q⟩
    -- the point is also in the closure of `e`
    have h : F.at a p = F.at e q := (h₁.eq_iff (p.1, .inl p.2) (q.1, .inr q.2)).2 hp
    have h' : F.at (f l) q = F.at e q :=
      ((h₂ l).eq_iff (q.1, .inl q.2) (q.1, .inr q.2)).2 (hp.symm.trans h)
    exact (hgf l q).trans (h'.trans (h.symm.trans hp))
  · rintro l _ ⟨p, rfl⟩ ⟨_, q, rfl⟩ (h : F.comp (F.at a p) (F.at (f 0) q))
    -- there is a point of the closure of `e` in the same component
    have h' : F.comp (F.at a p) (F.at e q) := (h₁.comp_iff (p.1, .inl p.2) (q.1, .inr q.2)).2 h
    have h'' : F.comp (F.at e q) (F.at (f l) q) :=
      ((h₂ l).comp_iff (q.1, .inr q.2) (q.1, .inl q.2)).2
        (F.comp_equiv.trans (F.comp_equiv.symm h') h)
    rw [hgf]
    exact ⟨F.comp_equiv.trans h' h'', (sub_left_inj.1
      ((h₂ l).pos_sub (p := (q.1, .inr q.2)) (q := (q.1, .inl q.2)) h'')).symm⟩

end Rounding.Frame

/-! ### Simplicity -/

/-- **The theory of rounded structures is simple**: no formula has the tree property. -/
theorem Rounding.isSimple_theory [ProperSpace P] (R : Rounding P G) : R.theory.IsSimple := by
  classical
  intro m n φ h
  obtain ⟨N, _, _, _, k, a, e, f, ha, hk, h₁, h₂, h₃⟩ := h.exists_row
  obtain ⟨F, hF⟩ := R.isRounded_of_model N
  obtain ⟨Z, D, i, x, hi, hx⟩ := Frame.exists_glue_row (hF.sameDiagram hF h₁)
    (fun l => hF.sameDiagram hF (h₂ l)) fun l l' hl => hF.sameDiagram hF (h₃ l l' hl)
  -- a model `V` that contains the glued structure
  let := D.toStructure
  have : Nonempty Z := ‹Nonempty N›.map i
  obtain ⟨V, _, _, _, ⟨j⟩⟩ := D.isRounded_toStructure.exists_model
  obtain ⟨E, hE⟩ := R.isRounded_of_model V
  have hj : D.Embeds E j := Frame.embeds_of_embedding D.fits_toStructure hE j
  -- all formulas `φ(x; f l)` are true in `V`
  have hV (l : ℕ) : φ.Realize (Sum.elim (j ∘ x) (j ∘ i ∘ f l)) := by
    rw [← Sum.comp_elim]
    exact (((hx l).trans (hj.sameDiagram _)).sameType hF hE φ).1 ha
  -- so any `k` of them have a common solution in `N`
  have hN : R.lang.SameType (fun s : ℕ × Fin n => j (i (f s.1 s.2))) fun s => f s.1 s.2 :=
    (((hj.trans hi).sameDiagram _).sameType hF hE).symm
  let r (l : ℕ) : Fin m ⊕ Fin n → (ℕ × Fin n) ⊕ Fin m := Sum.elim .inr fun s => .inl (l, s)
  obtain ⟨y, hy⟩ := hN.exists_forall_realize_sumElim
    ((Finset.range k).image fun l => φ.relabel (r l)) (x := j ∘ x) (by
      simp only [Finset.forall_mem_image, Formula.realize_relabel]
      intro l _
      convert hV l using 1
      ext (s | s) <;> rfl)
  refine hk (Finset.range k) (Finset.card_range k) ⟨y, fun l hl => ?_⟩
  have := hy _ (Finset.mem_image_of_mem _ hl)
  rw [Formula.realize_relabel] at this
  convert this using 1
  ext (s | s) <;> rfl

end Rounded
