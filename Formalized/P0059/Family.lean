module

public import Formalized.Common.Rounded.SameDiagram

/-!
# Families of frames

Let `R` be a rounding: a group of positions with colours for every precision (see
`Formalized.Common.Rounded.Basic`). In a frame every element of a set `M` has a position, and the
colours are the rounded differences of the positions (`Formalized.Common.Rounded.Frame`). Here
every element `p` of `M` is also used as a *parameter*, and every parameter has its own frame on
`M`, the *chart* of `p`. So the components, the positions and the colours depend on `p`. Only the
functions `mv n` are the same for all charts. This is a *family of frames* on `M`.

* `P0059.Family`: the definition. `P0059.Family.trivial`: there is a family on every set.
* `P0059.Family.Embeds`: embeddings of families. `P0059.Family.comap`, `P0059.Family.on`: the
  restriction of a family to a subset that is closed under the functions.
* `P0059.Family.at`: the points that are obtained from a tuple by words of functions.
* `P0059.Family.SameDiagram`: two tuples have the same diagram if `v i ↦ v' i` extends to an
  isomorphism between the closed sets that they generate.
-/

@[expose] public noncomputable section

namespace P0059

open Rounded

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G}

/-- A **family of frames** on a set `M`: for every parameter `p` in `M` a frame `chart p` on `M`.
All these frames have the same functions `mv n`, but the components, the positions and the colours
depend on `p`. -/
structure Family (R : Rounding P G) (M : Type*) where
  /-- The functions. There is an arrow of index `n` from `x` to `mv n x` if `mv n x ≠ x`. -/
  mv : ℕ → M → M
  /-- The frame that belongs to a parameter. -/
  chart : M → R.Frame M
  /-- All frames have the same functions. -/
  chart_mv : ∀ p, (chart p).mv = mv

/-- The point that is obtained from the member number `p.2` of the tuple `v` by the word `p.1`. -/
def Family.at {α M : Type*} (F : Family R M) (v : α → M) (p : List ℕ × α) : M :=
  run F.mv p.1 (v p.2)

namespace Family

variable {α β M M' M'' X Y Z : Type*}

/-- There is a family on every set: without arrows, with one component for every parameter, and with
all colours equal to `0`. -/
def trivial (R : Rounding P G) (M : Type*) : Family R M where
  mv _ x := x
  chart _ := R.trivialFrame M
  chart_mv _ := rfl

/-- There is no directed cycle of arrows. -/
theorem acyclic (F : Family R M) : Acyclic F.mv := fun n w x h => by
  rw [← F.chart_mv x] at h ⊢
  exact (F.chart x).acyclic n w x h

/-- There is at most one arrow from `x` to `y`. -/
theorem index_inj (F : Family R M) (n m : ℕ) (x : M) (h : F.mv n x = F.mv m x)
    (hx : F.mv n x ≠ x) : n = m := by
  rw [← F.chart_mv x] at h hx
  exact (F.chart x).index_inj n m x h hx

/-! ### Words -/

/-- The points that are obtained from a tuple do not depend on the chart. -/
theorem chart_at (F : Family R M) (r : M) (v : α → M) : (F.chart r).at v = F.at v := by
  funext p
  unfold Rounding.Frame.at Family.at
  rw [F.chart_mv]

@[simp] theorem at_nil (F : Family R M) (v : α → M) (i : α) : F.at v ([], i) = v i := rfl

/-- One more letter at the end of the word. -/
theorem at_append (F : Family R M) (v : α → M) (p : List ℕ × α) (n : ℕ) :
    F.at v (p.1 ++ [n], p.2) = F.mv n (F.at v p) :=
  run_append _ _ _

theorem at_comp (F : Family R M) (v : α → M) (f : β → α) (p : List ℕ × β) :
    F.at (v ∘ f) p = F.at v (p.1, f p.2) := rfl

@[simp] theorem at_sumElim_inl (F : Family R M) (v : α → M) (w : β → M) (u : List ℕ) (i : α) :
    F.at (Sum.elim v w) (u, .inl i) = F.at v (u, i) := rfl

@[simp] theorem at_sumElim_inr (F : Family R M) (v : α → M) (w : β → M) (u : List ℕ) (i : β) :
    F.at (Sum.elim v w) (u, .inr i) = F.at w (u, i) := rfl

/-! ### Embeddings and restrictions -/

/-- The map `i` embeds the family `F` into the family `F'`: it respects the functions, and it embeds
the chart of every parameter `p` into the chart of `i p`. -/
structure Embeds (F : Family R X) (F' : Family R Y) (i : X → Y) : Prop where
  injective : Function.Injective i
  mv : ∀ n x, i (F.mv n x) = F'.mv n (i x)
  chart : ∀ p, (F.chart p).Embeds (F'.chart (i p)) i

/-- A map is an embedding if it embeds the chart of every parameter. -/
theorem Embeds.of_chart {F : Family R X} {F' : Family R Y} {i : X → Y}
    (h : ∀ p, (F.chart p).Embeds (F'.chart (i p)) i) : F.Embeds F' i where
  injective x _ e := (h x).injective e
  mv n x := by
    have := (h x).mv n x
    rwa [F.chart_mv, F'.chart_mv] at this
  chart := h

theorem Embeds.refl (F : Family R X) : F.Embeds F id :=
  .of_chart fun _ => .refl _

theorem Embeds.trans {F : Family R X} {F' : Family R Y} {F'' : Family R Z} {i : X → Y} {j : Y → Z}
    (hj : F'.Embeds F'' j) (hi : F.Embeds F' i) : F.Embeds F'' (j ∘ i) :=
  .of_chart fun p => (hj.chart (i p)).trans (hi.chart p)

/-- An embedding commutes with words. -/
theorem Embeds.at_comp {F : Family R X} {F' : Family R Y} {i : X → Y} (h : F.Embeds F' i)
    (v : α → X) (p : List ℕ × α) : F'.at (i ∘ v) p = i (F.at v p) :=
  (run_comm h.mv _ _).symm

/-- The restriction of a family along an injective map that commutes with the functions. -/
def comap (F : Family R X) (f : Y → X) (hf : Function.Injective f) (mvY : ℕ → Y → Y)
    (h : ∀ n y, f (mvY n y) = F.mv n (f y)) : Family R Y where
  mv := mvY
  chart p := (F.chart (f p)).comap f hf mvY fun n y => by rw [F.chart_mv, h]
  chart_mv _ := rfl

theorem comap_embeds (F : Family R X) (f : Y → X) (hf : Function.Injective f) (mvY : ℕ → Y → Y)
    (h : ∀ n y, f (mvY n y) = F.mv n (f y)) : (F.comap f hf mvY h).Embeds F f :=
  .of_chart fun p => (F.chart (f p)).comap_embeds f hf mvY fun n y => by rw [F.chart_mv, h]

/-! ### Closed sets -/

/-- The set `S` is closed under the functions of the family. -/
def Closed (F : Family R X) (S : Set X) : Prop := ∀ n, ∀ x ∈ S, F.mv n x ∈ S

theorem Closed.union {F : Family R X} {S T : Set X} (hS : F.Closed S) (hT : F.Closed T) :
    F.Closed (S ∪ T) :=
  fun n x hx => hx.imp (hS n x) (hT n x)

theorem Closed.inter {F : Family R X} {S T : Set X} (hS : F.Closed S) (hT : F.Closed T) :
    F.Closed (S ∩ T) :=
  fun n x hx => ⟨hS n x hx.1, hT n x hx.2⟩

/-- A word of functions does not lead out of a closed set. -/
theorem Closed.run_mem {F : Family R X} {S : Set X} (hS : F.Closed S) (u : List ℕ) {x : X}
    (hx : x ∈ S) : run F.mv u x ∈ S := by
  induction u generalizing x with
  | nil => exact hx
  | cons n u ih => exact ih (hS n x hx)

/-- The points that are obtained from a tuple by words of functions form a closed set. -/
theorem closed_range_at (F : Family R X) (v : α → X) : F.Closed (Set.range (F.at v)) := by
  rintro n _ ⟨p, rfl⟩
  exact ⟨(p.1 ++ [n], p.2), F.at_append v p n⟩

/-- The family on a closed set. -/
def on (F : Family R X) {S : Set X} (hS : F.Closed S) : Family R S :=
  F.comap (↑) Subtype.val_injective (fun n x => ⟨F.mv n x, hS n x x.2⟩) fun _ _ => rfl

/-- The inclusion of a closed set is an embedding. -/
theorem on_embeds (F : Family R X) {S : Set X} (hS : F.Closed S) : (F.on hS).Embeds F (↑) :=
  F.comap_embeds _ _ _ _

/-! ### Tuples with the same diagram -/

/-- Two tuples `v` and `v'` in two families **have the same diagram** if for every point `r` that is
obtained from `v` they have the same diagram with respect to the chart of `r` and the chart of the
corresponding point that is obtained from `v'`. In other words, `v i ↦ v' i` extends to an
isomorphism between the families that are generated by the two tuples. -/
def SameDiagram (F : Family R M) (F' : Family R M') (v : α → M) (v' : α → M') : Prop :=
  ∀ r : List ℕ × α, (F.chart (F.at v r)).SameDiagram (F'.chart (F'.at v' r)) v v'

namespace SameDiagram

variable {F : Family R M} {F' : Family R M'} {F'' : Family R M''} {v : α → M} {v' : α → M'}
  {v'' : α → M''}

theorem eq_iff (h : F.SameDiagram F' v v') (p q : List ℕ × α) :
    F.at v p = F.at v q ↔ F'.at v' p = F'.at v' q := by
  simpa only [chart_at] using (h p).eq_iff p q

theorem comp_iff (h : F.SameDiagram F' v v') (r p q : List ℕ × α) :
    (F.chart (F.at v r)).comp (F.at v p) (F.at v q) ↔
      (F'.chart (F'.at v' r)).comp (F'.at v' p) (F'.at v' q) := by
  simpa only [chart_at] using (h r).comp_iff p q

theorem col_eq (h : F.SameDiagram F' v v') {r p q : List ℕ × α}
    (hpq : (F.chart (F.at v r)).comp (F.at v p) (F.at v q)) (k : ℕ) :
    (F'.chart (F'.at v' r)).col k (F'.at v' p) (F'.at v' q) =
      (F.chart (F.at v r)).col k (F.at v p) (F.at v q) := by
  have := (h r).col_eq p q
  simp only [chart_at] at this
  exact this hpq k

/-- The differences of the positions inside a component are the same, too. -/
theorem pos_sub (h : F.SameDiagram F' v v') {r p q : List ℕ × α}
    (hpq : (F.chart (F.at v r)).comp (F.at v p) (F.at v q)) :
    (F'.chart (F'.at v' r)).pos (F'.at v' q) - (F'.chart (F'.at v' r)).pos (F'.at v' p) =
      (F.chart (F.at v r)).pos (F.at v q) - (F.chart (F.at v r)).pos (F.at v p) :=
  Rounding.Frame.pos_sub_eq hpq ((h.comp_iff r p q).1 hpq) (h.col_eq hpq)

/-- A way to prove that two tuples have the same diagram. -/
theorem of_forall (heq : ∀ p q : List ℕ × α, F.at v p = F.at v q ↔ F'.at v' p = F'.at v' q)
    (hcomp : ∀ r p q : List ℕ × α, (F.chart (F.at v r)).comp (F.at v p) (F.at v q) ↔
      (F'.chart (F'.at v' r)).comp (F'.at v' p) (F'.at v' q))
    (hcol : ∀ r p q : List ℕ × α, (F.chart (F.at v r)).comp (F.at v p) (F.at v q) → ∀ k,
      (F'.chart (F'.at v' r)).col k (F'.at v' p) (F'.at v' q) =
        (F.chart (F.at v r)).col k (F.at v p) (F.at v q)) : F.SameDiagram F' v v' := fun r =>
  ⟨by simpa only [chart_at] using heq, by simpa only [chart_at] using hcomp r,
    by simpa only [chart_at] using hcol r⟩

theorem symm (h : F.SameDiagram F' v v') : F'.SameDiagram F v' v := fun r => (h r).symm

theorem trans (h : F.SameDiagram F' v v') (h' : F'.SameDiagram F'' v' v'') :
    F.SameDiagram F'' v v'' :=
  fun r => (h r).trans (h' r)

/-- Tuples with the same diagram still have the same diagram after both are reindexed. -/
theorem comp_right (h : F.SameDiagram F' v v') (f : β → α) : F.SameDiagram F' (v ∘ f) (v' ∘ f) :=
  fun r => (h (r.1, f r.2)).comp_right f

/-- If two tuples have the same diagram, then the family that is generated by the first one embeds
into the family of the second one. -/
theorem exists_embeds (h : F.SameDiagram F' v v') :
    ∃ g : Set.range (F.at v) → M', (F.on (F.closed_range_at v)).Embeds F' g ∧
      ∀ p, g ⟨F.at v p, p, rfl⟩ = F'.at v' p := by
  let g : Set.range (F.at v) → M' := fun x => F'.at v' x.2.choose
  have hg (p : List ℕ × α) : g ⟨F.at v p, p, rfl⟩ = F'.at v' p :=
    (h.eq_iff _ _).1 (⟨F.at v p, p, rfl⟩ : Set.range (F.at v)).2.choose_spec
  have hinj : Function.Injective g := by
    rintro ⟨_, p, rfl⟩ ⟨_, q, rfl⟩ e
    rw [hg, hg] at e
    exact Subtype.ext ((h.eq_iff p q).2 e)
  have hmv : ∀ n x, g ((F.on (F.closed_range_at v)).mv n x) = F'.mv n (g x) := by
    rintro n ⟨_, p, rfl⟩
    rw [hg, ← F'.at_append, ← hg]
    exact congrArg g (Subtype.ext (F.at_append v p n).symm)
  refine ⟨g, ⟨hinj, hmv, ?_⟩, hg⟩
  rintro ⟨_, r, rfl⟩
  refine ⟨hinj, fun n x => by rw [F'.chart_mv]; exact hmv n x, ?_, ?_⟩
  · rintro ⟨_, p, rfl⟩ ⟨_, q, rfl⟩
    rw [hg, hg, hg]
    exact (h.comp_iff r p q).symm
  · rintro k ⟨_, p, rfl⟩ ⟨_, q, rfl⟩ hpq
    rw [hg, hg, hg]
    exact h.col_eq hpq k

end SameDiagram

/-- An embedding preserves the diagram of a tuple. -/
theorem Embeds.sameDiagram {F : Family R M} {F' : Family R M'} {i : M → M'} (h : F.Embeds F' i)
    (v : α → M) : F.SameDiagram F' v (i ∘ v) := fun r => by
  rw [h.at_comp]
  exact (h.chart _).sameDiagram v

end Family

end P0059
