module

public import Formalized.Common.SOPOne
public import Formalized.P0059.Glue
public import Formalized.P0059.Theory

/-!
# The theory of existentially closed families is NSOP₁

`P0059.theory` is the theory of the existentially closed families of frames on the line
(`Formalized.P0059.Structure`). We show that no formula has the property SOP₁ in a model of it.

Suppose that `φ(x; y)` has the property SOP₁. The tree contains a tuple `a` and rows `(c i, d i)`,
where `i` is a natural number, with the following properties
(`FirstOrder.Language.Theory.HasSOPOne.exists_rows`): `a` satisfies all `φ(x; c i)`; no tuple
satisfies both `φ(x; d i)` and `φ(x; c j)` if `i < j`; the rows are indiscernible over `a`; and
`c i` and `d i` have the same type over the earlier rows. We extend the family by a tuple `x` such
that `(x, d 1)` has the same type as `(a, c 1)` and `(x, c 2)` has the same type as `(a, c 2)`. Then
`x` satisfies `φ(x; d 1)` and `φ(x; c 2)`, a contradiction.

* `P0059.Family.sameDist_rows`: in the chart of a common point of all rows, the tuples `(a, c 1)`
  and `(a, d 1)` have the same components and the same differences of positions.
* `P0059.Family.exists_glue_rows`: the construction of `x`.
* `P0059.isNSOP1_theory`: the theory is NSOP₁.
-/

@[expose] public noncomputable section

universe w

open Rounded

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G}

namespace Rounded.Rounding.Frame

variable {M M' : Type*} {F : R.Frame M} {F' : R.Frame M'} {x y : M} {x' y' : M'}

/-- The pair `(x, y)` in one frame and the pair `(x', y')` in another one **have the same distance**
if both are in one component, with the same difference of positions, or neither is in one component.
-/
def SameDist (F : R.Frame M) (F' : R.Frame M') (x y : M) (x' y' : M') : Prop :=
  (F.comp x y ↔ F'.comp x' y') ∧ (F.comp x y → F'.pos y' - F'.pos x' = F.pos y - F.pos x)

theorem SameDist.refl (F : R.Frame M) (x y : M) : F.SameDist F x y x y := ⟨Iff.rfl, fun _ => rfl⟩

theorem SameDist.swap (h : F.SameDist F' x y x' y') : F.SameDist F' y x y' x' :=
  have hF := F.comp_equiv
  have hF' := F'.comp_equiv
  ⟨⟨fun e => hF'.symm (h.1.1 (hF.symm e)), fun e => hF.symm (h.1.2 (hF'.symm e))⟩,
    fun e => by rw [← neg_sub, h.2 (hF.symm e), neg_sub]⟩

end Rounded.Rounding.Frame

namespace P0059

open FirstOrder Language Structure

namespace Family

/-- If two tuples have the same diagram, then corresponding pairs of points have the same distance
in corresponding charts. -/
theorem SameDiagram.sameDist {α M M' : Type*} {F : Family R M} {F' : Family R M'} {v : α → M}
    {v' : α → M'} (h : F.SameDiagram F' v v') (r p q : List ℕ × α) :
    (F.chart (F.at v r)).SameDist (F'.chart (F'.at v' r)) (F.at v p) (F.at v q) (F'.at v' p)
      (F'.at v' q) :=
  ⟨h.comp_iff r p q, h.pos_sub⟩

/-- A map is an embedding if it preserves the diagram of the tuple of all points. -/
theorem SameDiagram.embeds {M M' : Type*} {F : Family R M} {F' : Family R M'} {i : M → M'}
    (h : F.SameDiagram F' id i) : F.Embeds F' i := by
  have hinj : Function.Injective i := fun x y e => (h.eq_iff ([], x) ([], y)).2 e
  have hmv (n : ℕ) (x : M) : i (F.mv n x) = F'.mv n (i x) :=
    (h.eq_iff ([], F.mv n x) ([n], x)).1 rfl
  exact .of_chart fun p => ⟨hinj, fun n x => by rw [F.chart_mv, F'.chart_mv, hmv],
    fun x y => (h.comp_iff ([], p) ([], x) ([], y)).symm,
    fun k x y hxy => h.col_eq (r := ([], p)) (p := ([], x)) (q := ([], y)) hxy k⟩

/-- Suppose that `(a, c₁)` and `(a', d₁)` have the same diagram over the row `(c₀, d₀)`, and that
the rows `(c₁, d₁)` and `(c₀, d₀)` have the same diagram over `a`. Let `e` be a point that is
obtained from `c₀` and from `c₁` in the same way. Then in the chart of `e` corresponding pairs of
points of `(a, c₁)` and of `(a, d₁)` have the same distance. (Their colours can be different.) -/
theorem sameDist_rows {α β N : Type*} {F : Family R N} {a a' : α → N} {c₀ c₁ d₀ d₁ : β → N}
    (hrow : F.SameDiagram F (Sum.elim (Sum.elim a c₁) (Sum.elim c₀ d₀))
      (Sum.elim (Sum.elim a' d₁) (Sum.elim c₀ d₀)))
    (hone : F.SameDiagram F (Sum.elim a (Sum.elim c₁ d₁)) (Sum.elim a (Sum.elim c₀ d₀)))
    {e : N} {o : List ℕ × β} (h₀ : F.at c₀ o = e) (h₁ : F.at c₁ o = e) (p q : List ℕ × (α ⊕ β)) :
    (F.chart e).SameDist (F.chart e) (F.at (Sum.elim a c₁) p) (F.at (Sum.elim a c₁) q)
      (F.at (Sum.elim a d₁) p) (F.at (Sum.elim a d₁) q) := by
  have hE := (F.chart e).comp_equiv
  -- the rows have the same distances from `a`
  have ha (s : List ℕ × α) (t : List ℕ × (β ⊕ β)) : (F.chart e).SameDist (F.chart e)
      (F.at a s) (F.at (Sum.elim c₁ d₁) t) (F.at a s) (F.at (Sum.elim c₀ d₀) t) := by
    have : (F.chart (F.at c₁ o)).SameDist (F.chart (F.at c₀ o)) (F.at a s)
        (F.at (Sum.elim c₁ d₁) t) (F.at a s) (F.at (Sum.elim c₀ d₀) t) :=
      hone.sameDist (o.1, .inr (.inl o.2)) (s.1, .inl s.2) (t.1, .inr t.2)
    rwa [h₀, h₁] at this
  -- the tuples `c₁` and `d₁` have the same distances from the row `(c₀, d₀)`
  have hcd (s : List ℕ × β) (t : List ℕ × (β ⊕ β)) : (F.chart e).SameDist (F.chart e)
      (F.at c₁ s) (F.at (Sum.elim c₀ d₀) t) (F.at d₁ s) (F.at (Sum.elim c₀ d₀) t) := by
    have : (F.chart (F.at c₀ o)).SameDist (F.chart (F.at c₀ o)) (F.at c₁ s)
        (F.at (Sum.elim c₀ d₀) t) (F.at d₁ s) (F.at (Sum.elim c₀ d₀) t) :=
      hrow.sameDist (o.1, .inr (.inl o.2)) (s.1, .inl (.inr s.2)) (t.1, .inr t.2)
    rwa [h₀] at this
  -- so a point of `c₁` in the component of a point of `a` has the same position as the
  -- corresponding point of `c₀`, and this is also the position of the corresponding point of `d₁`
  have hac (s : List ℕ × α) (t : List ℕ × β) : (F.chart e).SameDist (F.chart e)
      (F.at a s) (F.at c₁ t) (F.at a s) (F.at d₁ t) := by
    have hc := ha s (t.1, .inl t.2)
    have hd := ha s (t.1, .inr t.2)
    have hc' := hcd t (t.1, .inl t.2)
    have hd' := hcd t (t.1, .inr t.2)
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · have h' := hc.1.1 h
      exact hE.trans h' (hE.symm (hc'.1.1 (hE.trans (hE.symm h) h')))
    · have h' := hd.1.1 h
      exact hE.trans h' (hE.symm (hd'.1.2 (hE.trans (hE.symm h) h')))
    · have h' := hc'.2 (hE.trans (hE.symm h) (hc.1.1 h))
      rw [sub_right_inj] at h'
      rw [h']
  obtain ⟨u, s | t⟩ := p <;> obtain ⟨u', s' | t'⟩ := q
  · exact .refl (F.chart e) (F.at a (u, s)) (F.at a (u', s'))
  · exact hac (u, s) (u', t')
  · exact (hac (u', s') (u, t)).swap
  · have : (F.chart (F.at c₀ o)).SameDist (F.chart (F.at c₀ o)) (F.at c₁ (u, t))
        (F.at c₁ (u', t')) (F.at d₁ (u, t)) (F.at d₁ (u', t')) :=
      hrow.sameDist (o.1, .inr (.inl o.2)) (u, .inl (.inr t)) (u', .inl (.inr t'))
    rwa [h₀] at this

/-- **Gluing along the rows of a tree for SOP₁.** Let `a`, `a'` be tuples and `(c i, d i)` rows of
tuples in a family such that

* `(a, c 1)` and `(a', d 1)` have the same diagram over the row `(c 0, d 0)`;
* all rows `(c i, d i)` have the same diagram over `a`;
* all triples `(c i, d i, c j)` with `i < j` have the same diagram.

Then the family embeds into a family with a tuple `x` such that `(x, d 1)` has the same diagram as
`(a, c 1)` and `(x, c 2)` has the same diagram as `(a, c 2)`.

In the proof every point outside the common part of all `c i` gets a second copy, and `x` is the
copy of `a`. The chart of every parameter is described by a map back to the given family. -/
theorem exists_glue_rows {α β N : Type w} (F : Family R N) {a a' : α → N} {c d : ℕ → β → N}
    (hrow : F.SameDiagram F (Sum.elim (Sum.elim a (c 1)) (Sum.elim (c 0) (d 0)))
      (Sum.elim (Sum.elim a' (d 1)) (Sum.elim (c 0) (d 0))))
    (hone : ∀ i j, F.SameDiagram F (Sum.elim a (Sum.elim (c i) (d i)))
      (Sum.elim a (Sum.elim (c j) (d j))))
    (htwo : ∀ i j i' j', i < j → i' < j' → F.SameDiagram F
      (Sum.elim (Sum.elim (c i) (d i)) (c j)) (Sum.elim (Sum.elim (c i') (d i')) (c j'))) :
    ∃ (Z : Type w) (E : Family R Z) (j : N → Z) (x : α → Z), F.Embeds E j ∧
      F.SameDiagram E (Sum.elim a (c 1)) (Sum.elim x (j ∘ d 1)) ∧
      F.SameDiagram E (Sum.elim a (c 2)) (Sum.elim x (j ∘ c 2)) := by
  classical
  -- the common part: the points that are obtained from all `c i` in the same way
  let C : Set N := {e | ∃ q, ∀ i, F.at (c i) q = e}
  have hCmv : F.Closed C := by
    rintro n e ⟨q, hq⟩
    exact ⟨(q.1 ++ [n], q.2), fun i => (F.at_append _ _ _).trans (congrArg _ (hq i))⟩
  -- such a point is obtained from `d 1` in the same way, too
  have hCd {q : List ℕ × β} {e : N} (h : ∀ i, F.at (c i) q = e) : F.at (d 1) q = e :=
    ((hrow.eq_iff (q.1, .inl (.inr q.2)) (q.1, .inr (.inl q.2))).1
      ((h 1).trans (h 0).symm)).trans (h 0)
  have hdC {p : List ℕ × β} (h : F.at (d 1) p ∈ C) : F.at (c 1) p = F.at (d 1) p := by
    obtain ⟨q, hq⟩ := h
    exact ((hrow.eq_iff (p.1, .inl (.inr p.2)) (q.1, .inr (.inl q.2))).2 (hq 0).symm).trans (hq 0)
  -- the common points of `a` and `c i`, and those of `d 1` and `c 2`, lie in the common part
  have hac {i : ℕ} {p : List ℕ × α} {q : List ℕ × β} (h : F.at a p = F.at (c i) q) (j : ℕ) :
      F.at (c j) q = F.at a p :=
    (((hone i j).eq_iff (p.1, .inl p.2) (q.1, .inr (.inl q.2))).1 h).symm
  have hdc {p q : List ℕ × β} (h : F.at (d 1) p = F.at (c 2) q) : F.at (d 1) p ∈ C := by
    have h₃ : F.at (d 1) p = F.at (c 3) q :=
      ((htwo 1 2 1 3 (by omega) (by omega)).eq_iff (p.1, .inl (.inr p.2)) (q.1, .inr q.2)).1 h
    have key (j : ℕ) (hj : 0 < j) : F.at (c 0) q = F.at (c j) q :=
      ((htwo 2 3 0 j (by omega) hj).eq_iff (q.1, .inl (.inl q.2)) (q.1, .inr q.2)).1
        (h.symm.trans h₃)
    refine ⟨q, fun i => ?_⟩
    rw [h, ← key 2 two_pos]
    obtain rfl | hi := i.eq_zero_or_pos
    exacts [rfl, (key i hi).symm]
  -- every point outside the common part gets a second copy
  let Z : Type w := N ⊕ {e // e ∉ C}
  let π : Z → N := Sum.elim id Subtype.val
  let new : N → Z := fun e => if h : e ∈ C then .inl e else .inr ⟨e, h⟩
  have hnew {e : N} (h : e ∈ C) : new e = .inl e := dite_eq_left h
  have hnew' (e : {e // e ∉ C}) : new e = .inr e := dite_eq_right e.2
  have hπnew (e : N) : π (new e) = e := by
    by_cases h : e ∈ C
    exacts [congrArg π (hnew h), congrArg π (hnew' ⟨e, h⟩)]
  have hnewl {e y : N} (h : new e = .inl y) : e ∈ C ∧ e = y := by
    by_cases he : e ∈ C
    · exact ⟨he, Sum.inl_injective ((hnew he).symm.trans h)⟩
    · exact (Sum.inr_ne_inl ((hnew' ⟨e, he⟩).symm.trans h)).elim
  let mv : ℕ → Z → Z := fun n => Sum.elim (fun y => .inl (F.mv n y)) fun e => new (F.mv n e)
  have hπmv (n : ℕ) (z : Z) : π (mv n z) = F.mv n (π z) := by
    obtain y | e := z
    exacts [rfl, hπnew _]
  have hπfix (n : ℕ) (z : Z) (h : F.mv n (π z) = π z) : mv n z = z := by
    obtain y | e := z
    exacts [congrArg Sum.inl h, (congrArg new h).trans (hnew' e)]
  have hnewmv (n : ℕ) (e : N) : new (F.mv n e) = mv n (new e) := by
    by_cases h : e ∈ C
    · rw [hnew h, hnew (hCmv n e h)]
      rfl
    · exact congrArg (mv n) (hnew' ⟨e, h⟩).symm
  have hinl (u : List ℕ) (y : N) : run mv u (.inl y) = .inl (run F.mv u y) :=
    (run_comm (π := (Sum.inl : N → Z)) (mv' := mv) (fun _ _ => rfl) u y).symm
  have hrun (u : List ℕ) (e : N) : run mv u (new e) = new (run F.mv u e) :=
    (run_comm hnewmv u e).symm
  -- besides `π`, there are two maps back to `N`; the map `g` replaces the points of `d 1` by the
  -- corresponding points of `c 1`
  let g : Z → N := Sum.elim
    (fun y => if h : ∃ q, F.at (d 1) q = y then F.at (c 1) h.choose else y) Subtype.val
  have hgd (q : List ℕ × β) : g (.inl (F.at (d 1) q)) = F.at (c 1) q := by
    have h : ∃ q', F.at (d 1) q' = F.at (d 1) q := ⟨q, rfl⟩
    exact (dite_eq_left h).trans
      ((hrow.eq_iff (_, .inl (.inr _)) (q.1, .inl (.inr q.2))).2 h.choose_spec)
  have hgC {e : N} (h : e ∈ C) : g (.inl e) = e := by
    obtain ⟨q, hq⟩ := h
    have := hgd q
    rwa [hCd hq, hq 1] at this
  have hgnew (e : N) : g (new e) = e := by
    by_cases h : e ∈ C
    exacts [(congrArg g (hnew h)).trans (hgC h), congrArg g (hnew' ⟨e, h⟩)]
  have hgc (q : List ℕ × β) : g (.inl (F.at (c 2) q)) = F.at (c 2) q := by
    by_cases h : ∃ p, F.at (d 1) p = F.at (c 2) q
    · obtain ⟨p, hp⟩ := h
      exact hgC (hp ▸ hdc hp)
    · exact dite_eq_right h
  -- the map `ρ` replaces the new copies of the points of `a` by the corresponding points of `a'`
  let ρ : Z → N := Sum.elim id fun e => if h : ∃ p, F.at a p = e then F.at a' h.choose else e
  have hρnew (p : List ℕ × α) : ρ (new (F.at a p)) = F.at a' p := by
    by_cases h : F.at a p ∈ C
    · rw [hnew h]
      obtain ⟨q, hq⟩ := h
      exact (((hrow.eq_iff (p.1, .inl (.inl p.2)) (q.1, .inr (.inl q.2))).1 (hq 0).symm).trans
        (hq 0)).symm
    · rw [hnew' ⟨_, h⟩]
      have h' : ∃ p', F.at a p' = F.at a p := ⟨p, rfl⟩
      exact (dite_eq_left h').trans
        ((hrow.eq_iff (_, .inl (.inl _)) (p.1, .inl (.inl p.2))).1 h'.choose_spec)
  -- the tuple `z b` consists of the new copy of `a` and of the tuple `b` in `N`; for `b = d 1` it
  -- is a copy of `(a, c 1)`, and for `b = c 2` it is a copy of `(a, c 2)`
  let z : (β → N) → α ⊕ β → Z := fun b => Sum.elim (new ∘ a) (.inl ∘ b)
  have hz (f : Z → N) {a₀ : α → N} {b b₀ : β → N} (h : ∀ s, f (new (F.at a s)) = F.at a₀ s)
      (h' : ∀ t, f (.inl (F.at b t)) = F.at b₀ t) (p : List ℕ × (α ⊕ β)) :
      f (run mv p.1 (z b p.2)) = F.at (Sum.elim a₀ b₀) p := by
    obtain ⟨u, s | t⟩ := p
    exacts [(congrArg f (hrun u (a s))).trans (h (u, s)),
      (congrArg f (hinl u (b t))).trans (h' (u, t))]
  have hπ₁ := hz π (b := d 1) (fun _ => hπnew _) fun _ => rfl
  have hπ₂ := hz π (b := c 2) (fun _ => hπnew _) fun _ => rfl
  have hπ₃ (p : List ℕ × N) : π (run mv p.1 (.inl p.2)) = F.at id p := congrArg π (hinl _ _)
  have hg₁ := hz g (fun _ => hgnew _) hgd
  have hg₂ := hz g (fun _ => hgnew _) hgc
  have hρ₁ := hz ρ (b := d 1) hρnew fun _ => rfl
  -- a point of a copy that lies in `N`
  have hl₁ {p : List ℕ × (α ⊕ β)} {y : N} (h : run mv p.1 (z (d 1) p.2) = .inl y) :
      ∃ t, y = F.at (d 1) t ∧ F.at (Sum.elim a (c 1)) p = F.at (c 1) t := by
    obtain ⟨u, s | t⟩ := p
    · obtain ⟨⟨q, hq⟩, rfl⟩ := hnewl ((hrun u (a s)).symm.trans h)
      exact ⟨q, (hCd hq).symm, (hq 1).symm⟩
    · exact ⟨(u, t), Sum.inl_injective (h.symm.trans (hinl u (d 1 t))), rfl⟩
  have hl₂ {p : List ℕ × (α ⊕ β)} {q : List ℕ × β}
      (h : run mv p.1 (z (c 2) p.2) = .inl (F.at (d 1) q)) : F.at (d 1) q ∈ C := by
    obtain ⟨u, s | t⟩ := p
    · obtain ⟨h, h'⟩ := hnewl ((hrun u (a s)).symm.trans h)
      exact h' ▸ h
    · exact hdc (q := (u, t)) (Sum.inl_injective (h.symm.trans (hinl u (c 2 t))))
  -- the chart of a new point is described by `g`, that of a point of `d 1` outside the common part
  -- by `ρ`, and that of any other point of `N` by `π`
  let m : Z → Z → N := Sum.elim
    (fun y => if (∃ q, F.at (d 1) q = y) ∧ y ∉ C then ρ else π) fun _ => g
  have hdist₁ (r p q : List ℕ × (α ⊕ β)) :
      (F.chart (F.at (Sum.elim a (c 1)) r)).SameDist (F.chart (π (run mv r.1 (z (d 1) r.2))))
        (F.at (Sum.elim a (c 1)) p) (F.at (Sum.elim a (c 1)) q)
        (m (run mv r.1 (z (d 1) r.2)) (run mv p.1 (z (d 1) p.2)))
        (m (run mv r.1 (z (d 1) r.2)) (run mv q.1 (z (d 1) q.2))) := by
    rcases hr : run mv r.1 (z (d 1) r.2) with y | e
    · obtain ⟨t, rfl, ht⟩ := hl₁ hr
      rw [ht]
      by_cases hy : F.at (d 1) t ∈ C
      · rw [show m (.inl (F.at (d 1) t)) = π from ite_eq_right fun h => h.2 hy, hπ₁, hπ₁, hdC hy]
        obtain ⟨o, ho⟩ := hy
        exact sameDist_rows hrow (hone 1 0) (ho 0) (ho 1) p q
      · rw [show m (.inl (F.at (d 1) t)) = ρ from ite_eq_left ⟨⟨t, rfl⟩, hy⟩, hρ₁, hρ₁]
        exact hrow.sameDist (t.1, .inl (.inr t.2)) (p.1, .inl p.2) (q.1, .inl q.2)
    · rw [show F.at (Sum.elim a (c 1)) r = e from (hg₁ r).symm.trans (congrArg g hr),
        show m (.inr e) = g from rfl, hg₁, hg₁]
      exact .refl (F.chart e) _ _
  have hdist₂ (r p q : List ℕ × (α ⊕ β)) :
      (F.chart (F.at (Sum.elim a (c 2)) r)).SameDist (F.chart (π (run mv r.1 (z (c 2) r.2))))
        (F.at (Sum.elim a (c 2)) p) (F.at (Sum.elim a (c 2)) q)
        (m (run mv r.1 (z (c 2) r.2)) (run mv p.1 (z (c 2) p.2)))
        (m (run mv r.1 (z (c 2) r.2)) (run mv q.1 (z (c 2) q.2))) := by
    rcases hr : run mv r.1 (z (c 2) r.2) with y | e
    · rw [show F.at (Sum.elim a (c 2)) r = y from (hπ₂ r).symm.trans (congrArg π hr),
        show m (.inl y) = π from ite_eq_right fun ⟨⟨q, hq⟩, hy⟩ => hy (hq ▸ hl₂ (hq ▸ hr)),
        hπ₂, hπ₂]
      exact .refl (F.chart y) _ _
    · rw [show F.at (Sum.elim a (c 2)) r = e from (hg₂ r).symm.trans (congrArg g hr),
        show m (.inr e) = g from rfl, hg₂, hg₂]
      exact .refl (F.chart e) _ _
  have hdist₃ (r p q : List ℕ × N) :
      (F.chart (F.at id r)).SameDist (F.chart (π (run mv r.1 (.inl r.2)))) (F.at id p) (F.at id q)
        (m (run mv r.1 (.inl r.2)) (run mv p.1 (.inl p.2)))
        (m (run mv r.1 (.inl r.2)) (run mv q.1 (.inl q.2))) := by
    have hm (y x : N) : m (.inl y) (.inl x) = x := by
      change (if _ then ρ else π) (.inl x) = x
      split_ifs <;> rfl
    rw [hinl, hinl, hinl, hm, hm]
    exact .refl _ _ _
  -- the coincidences in the copies are those of the tuples
  have heq {b b' : β → N} (f : Z → N)
      (hf : ∀ p : List ℕ × (α ⊕ β), f (run mv p.1 (z b' p.2)) = F.at (Sum.elim a b) p)
      (h : ∀ s t, F.at a s = F.at b t → F.at a s ∈ C ∧ F.at b' t = F.at a s)
      (h' : ∀ t t', F.at b t = F.at b t' → F.at b' t = F.at b' t') (p q : List ℕ × (α ⊕ β)) :
      F.at (Sum.elim a b) p = F.at (Sum.elim a b) q ↔
        run mv p.1 (z b' p.2) = run mv q.1 (z b' q.2) := by
    refine ⟨fun hpq => ?_, fun e => (hf p).symm.trans ((congrArg f e).trans (hf q))⟩
    have key (s : List ℕ × α) (t : List ℕ × β) (e : F.at a s = F.at b t) :
        run mv s.1 (new (a s.2)) = run mv t.1 (.inl (b' t.2)) := by
      rw [hrun, hinl]
      exact (hnew (h s t e).1).trans (congrArg Sum.inl (h s t e).2.symm)
    obtain ⟨u, s | t⟩ := p <;> obtain ⟨u', s' | t'⟩ := q
    · exact (hrun u (a s)).trans ((congrArg new hpq).trans (hrun u' (a s')).symm)
    · exact key (u, s) (u', t') hpq
    · exact (key (u', s') (u, t) hpq.symm).symm
    · exact (hinl u (b' t)).trans ((congrArg Sum.inl (h' (u, t) (u', t') hpq)).trans
        (hinl u' (b' t')).symm)
  have heq₃ (p q : List ℕ × N) :
      F.at id p = F.at id q ↔ run mv p.1 (.inl p.2) = run mv q.1 (.inl q.2) := by
    rw [hinl, hinl]
    exact Sum.inl_injective.eq_iff.symm
  -- the colours of the common points of `N` and of the copy of `(a, c 1)`
  have hcross {r p q : List ℕ × N} {r' p' q' : List ℕ × (α ⊕ β)}
      (hr : run mv r.1 (.inl r.2) = run mv r'.1 (z (d 1) r'.2))
      (hp : run mv p.1 (.inl p.2) = run mv p'.1 (z (d 1) p'.2))
      (hq : run mv q.1 (.inl q.2) = run mv q'.1 (z (d 1) q'.2)) :
      ((F.chart (F.at (Sum.elim a (c 1)) r')).comp
          (F.at (Sum.elim a (c 1)) p') (F.at (Sum.elim a (c 1)) q') ↔
        (F.chart (F.at id r)).comp (F.at id p) (F.at id q)) ∧
      ((F.chart (F.at (Sum.elim a (c 1)) r')).comp
          (F.at (Sum.elim a (c 1)) p') (F.at (Sum.elim a (c 1)) q') → ∀ k,
        (F.chart (F.at id r)).col k (F.at id p) (F.at id q) =
          (F.chart (F.at (Sum.elim a (c 1)) r')).col k
            (F.at (Sum.elim a (c 1)) p') (F.at (Sum.elim a (c 1)) q')) := by
    obtain ⟨r₁, hr, hr'⟩ := hl₁ (hr.symm.trans (hinl _ _))
    obtain ⟨p₁, hp, hp'⟩ := hl₁ (hp.symm.trans (hinl _ _))
    obtain ⟨q₁, hq, hq'⟩ := hl₁ (hq.symm.trans (hinl _ _))
    rw [show F.at id r = _ from hr, hr', show F.at id p = _ from hp, hp',
      show F.at id q = _ from hq, hq']
    exact ⟨hrow.comp_iff (r₁.1, .inl (.inr r₁.2)) (p₁.1, .inl (.inr p₁.2)) (q₁.1, .inl (.inr q₁.2)),
      hrow.col_eq (r := (r₁.1, .inl (.inr r₁.2))) (p := (p₁.1, .inl (.inr p₁.2)))
        (q := (q₁.1, .inl (.inr q₁.2)))⟩
  -- the three pieces: `N` and the copies of `(a, c 1)` and `(a, c 2)`
  let v' : ∀ o : Option Bool, (o.elim N fun _ => α ⊕ β) → N
    | none => id
    | some false => Sum.elim a (c 1)
    | some true => Sum.elim a (c 2)
  let z' : ∀ o : Option Bool, (o.elim N fun _ => α ⊕ β) → Z
    | none => .inl
    | some false => z (d 1)
    | some true => z (c 2)
  have hdist : ∀ l r p q, (F.chart (F.at (v' l) r)).SameDist
      (F.chart (π (run mv r.1 (z' l r.2)))) (F.at (v' l) p) (F.at (v' l) q)
      (m (run mv r.1 (z' l r.2)) (run mv p.1 (z' l p.2)))
      (m (run mv r.1 (z' l r.2)) (run mv q.1 (z' l q.2)))
    | none => hdist₃
    | some false => hdist₁
    | some true => hdist₂
  have key := exists_glue_tuples (fun _ => F) v' z' mv (F.acyclic.of_map π hπmv hπfix)
    (fun n m z h hne => F.index_inj n m (π z) (by rw [← hπmv, ← hπmv, h])
      fun e => hne (hπfix n z e))
    (fun ζ z z' => (F.chart (π ζ)).comp (m ζ z) (m ζ z')) (fun ζ z => (F.chart (π ζ)).pos (m ζ z))
    (fun ζ => (F.chart (π ζ)).comp_equiv.comap (m ζ))
    (fun h ζ z z' => (F.chart (π ζ)).comp_of_conn h _ _) ?_
    (fun l r p q => (hdist l r p q).1.symm) (fun l r p q => (hdist l r p q).2) ?_
  · obtain ⟨E, -, hE⟩ := key
    exact ⟨Z, E, .inl, new ∘ a, (hE none).embeds, hE (some false), hE (some true)⟩
  · rintro (_ | _ | _)
    · exact heq₃
    · exact heq g hg₁ (fun s t h => ⟨⟨t, hac h⟩, hCd (hac h)⟩)
        fun t t' => (hrow.eq_iff (t.1, .inl (.inr t.2)) (t'.1, .inl (.inr t'.2))).1
    · exact heq g hg₂ (fun s t h => ⟨⟨t, hac h⟩, h.symm⟩) fun _ _ => id
  · intro l l' r p q r' p' q' hr hp hq h k
    -- if one map back to `N` gives back the points of both pieces, then there is nothing to show
    have hsame (f : Z → N) (hf : ∀ p, f (run mv p.1 (z' l p.2)) = F.at (v' l) p)
        (hf' : ∀ p, f (run mv p.1 (z' l' p.2)) = F.at (v' l') p) :
        (F.chart (F.at (v' l) r)).col k (F.at (v' l) p) (F.at (v' l) q) =
          (F.chart (F.at (v' l') r')).col k (F.at (v' l') p') (F.at (v' l') q') := by
      rw [← hf, ← hf, ← hf, ← hf', ← hf', ← hf', hr, hp, hq]
    match l, l' with
    | none, none => exact hsame π hπ₃ hπ₃
    | none, some false => exact (hcross hr hp hq).2 ((hcross hr hp hq).1.2 h) k
    | none, some true => exact hsame π hπ₃ hπ₂
    | some false, none => exact ((hcross hr.symm hp.symm hq.symm).2 h k).symm
    | some false, some false => exact hsame g hg₁ hg₁
    | some false, some true => exact hsame g hg₁ hg₂
    | some true, none => exact hsame π hπ₂ hπ₃
    | some true, some false => exact hsame g hg₂ hg₁
    | some true, some true => exact hsame g hg₂ hg₂

end Family

/-- **The theory of the existentially closed families is NSOP₁.** -/
theorem isNSOP1_theory : theory.IsNSOP1 := by
  classical
  rintro m n φ h
  obtain ⟨N, _, _, _, a, a', c, d, hφ, hinc, hrow, hind⟩ := h.exists_rows
  obtain ⟨F, hF⟩ := isFamily_of_model N
  have h₁ : F.SameDiagram F (Sum.elim (Sum.elim a (c 1)) (Sum.elim (c 0) (d 0)))
      (Sum.elim (Sum.elim (a' 1) (d 1)) (Sum.elim (c 0) (d 0))) := by
    convert ((hF.sameDiagram hF (hrow 1)).comp_right (Sum.elim .inl fun x => .inr (0, x))).symm
      using 1 <;> ext (_ | _ | _) <;> rfl
  have h₂ (i j : ℕ) : F.SameDiagram F (Sum.elim a (Sum.elim (c i) (d i)))
      (Sum.elim a (Sum.elim (c j) (d j))) := by
    convert (hF.sameDiagram hF (hind 1 (fun _ => i) (fun _ => j) (Subsingleton.strictMono _)
      (Subsingleton.strictMono _))).comp_right (Sum.map id fun x => (0, x))
      using 1 <;> ext (_ | _ | _) <;> rfl
  have h₃ (i j i' j' : ℕ) (hij : i < j) (hij' : i' < j') : F.SameDiagram F
      (Sum.elim (Sum.elim (c i) (d i)) (c j)) (Sum.elim (Sum.elim (c i') (d i')) (c j')) := by
    have hmono {i j : ℕ} (h : i < j) : StrictMono ![i, j] :=
      Fin.strictMono_iff_lt_succ.2 (by simpa using h)
    convert (hF.sameDiagram hF (hind 2 _ _ (hmono hij) (hmono hij'))).comp_right
      (Sum.elim (fun x => .inr (0, x)) fun t => .inr (1, .inl t))
      using 1 <;> ext ((_ | _) | _) <;> rfl
  obtain ⟨Z, E, j, x, hj, hx₁, hx₂⟩ := F.exists_glue_rows h₁ h₂ h₃
  -- the glued family is embedded into the family of a model `M`
  have : Nonempty Z := ‹Nonempty N›.map j
  obtain ⟨M, _, _, _, E', i, hE', hi⟩ := E.exists_model_embeds
  have hx₁' := ((hx₁.trans (hi.sameDiagram _)).sameType hF hE' φ).1 (hφ 1)
  have hx₂' := ((hx₂.trans (hi.sameDiagram _)).sameType hF hE' φ).1 (hφ 2)
  have key := ((hi.trans hj).sameDiagram (Sum.elim (d 1) (c 2))).sameType hF hE'
  rw [Sum.comp_elim] at hx₁' hx₂' key
  -- in `M` the two formulas have the common solution `x`, so they have one in `N`, too
  have hψ {M : Type} [(lang line).Structure M] (b : Fin n ⊕ Fin n → M) (y : Fin m → M)
      (ι : Fin n → Fin n ⊕ Fin n) : (φ.relabel (Sum.elim .inr (.inl ∘ ι))).Realize (Sum.elim b y) ↔
        φ.Realize (Sum.elim y (b ∘ ι)) := by
    rw [Formula.realize_relabel]
    exact iff_of_eq (congrArg _ (by ext (_ | _) <;> rfl))
  obtain ⟨y, hy⟩ := key.symm.exists_forall_realize_sumElim
    {φ.relabel (Sum.elim .inr (.inl ∘ .inl)), φ.relabel (Sum.elim .inr (.inl ∘ .inr))}
    (x := i ∘ x) (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, hψ]
      exact ⟨hx₁', hx₂'⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, hψ] at hy
  exact hinc 1 2 one_lt_two ⟨y, hy⟩

end P0059
