module

public import Formalized.Common.Rounded.Extension
public import Formalized.Common.Rounded.Structure

/-!
# What a formula sees of a rounded structure

Let `R` be a rounding (see `Formalized.Common.Rounded.Basic`). This file connects the first-order
language `R.lang` with the extension of frames by new points in
`Formalized.Common.Rounded.Extension`. Its main result is that the class of rounded structures has
the local extension property. This is the main condition for the existence of a model completion in
`Formalized.Common.ModelCompanion`.

All function symbols of the language are unary. So a term is a variable to which a word of function
symbols is applied, and we work with pairs `(u, i)` of a word `u` and a variable `i` instead of
terms.

* `Rounded.Rounding.Frame.at`, `Rounded.Rounding.wordTerm`, `Rounded.Rounding.exists_wordTerm_eq`:
  the value of such a pair, the term that belongs to it, and the fact that every term is of this
  form.
* `Rounded.Rounding.Frame.SameView`: two tuples look the same, as far as finitely many words and the
  colours up to a finite precision are concerned.
* `Rounded.Rounding.exists_view`: tuples that look the same satisfy the same quantifier-free
  formulas. How much has to agree depends only on the formula, not on the structures.
* `Rounded.Rounding.Frame.Fits.exists_finset_sameView`: conversely, finitely many quantifier-free
  formulas suffice to say that a tuple looks like a given one.
* `Rounded.Rounding.Frame.Copies.sameView`, `Rounded.Rounding.Frame.exists_copies_of_sameView`: the
  relation between tuples that look the same and copies of finite parts of a frame.
* `Rounded.Rounding.localExtensionProperty_isRounded`: the local extension property.
-/

@[expose] public noncomputable section

universe w w'

namespace Rounded

open FirstOrder Language Structure

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G} {α : Type*}

/-! ### Terms are words -/

/-- The value of the variable `p.2`, moved along the word `p.1`. -/
def Rounding.Frame.at {M : Type*} (F : R.Frame M) (v : α → M) (p : List ℕ × α) : M :=
  run F.mv p.1 (v p.2)

/-- The term for the variable `p.2`, moved along the word `p.1`. -/
def Rounding.wordTerm (R : Rounding P G) (p : List ℕ × α) : R.lang.Term α :=
  p.1.foldl (fun t n => (R.moveSymb n).apply₁ t) (Term.var p.2)

/-- The value of the term that belongs to a word and a variable. -/
theorem Rounding.Frame.Fits.realize_wordTerm {M : Type*} [R.lang.Structure M] {F : R.Frame M}
    (hF : F.Fits) (p : List ℕ × α) (v : α → M) : (R.wordTerm p).realize v = F.at v p := by
  obtain ⟨w, i⟩ := p
  have key (w : List ℕ) (t : R.lang.Term α) :
      (w.foldl (fun t n => (R.moveSymb n).apply₁ t) t).realize v = run F.mv w (t.realize v) := by
    induction w generalizing t with
    | nil => rfl
    | cons n w ih => rw [List.foldl_cons, ih, hF.realize_move, run_cons]
  exact key w (Term.var i)

/-- All function symbols are unary, and so every term is a variable that is moved along a word. -/
theorem Rounding.exists_wordTerm_eq (t : R.lang.Term α) : ∃ p : List ℕ × α, R.wordTerm p = t := by
  induction t with
  | var i => exact ⟨([], i), rfl⟩
  | func f ts ih =>
    match f, ts, ih with
    | .move n, ts, ih =>
      obtain ⟨⟨w, i⟩, h⟩ := ih 0
      refine ⟨(w ++ [n], i), ?_⟩
      have : R.wordTerm (w ++ [n], i) = (R.moveSymb n).apply₁ (R.wordTerm (w, i)) := by
        simp only [wordTerm, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [this, h]
      exact congrArg (Term.func (R.moveSymb n)) (funext fun j => by rw [Fin.eq_zero j]; rfl)

/-! ### What a formula sees -/

/-- The tuples `v` and `v'` look the same, as far as the finitely many points `F.at v p` with
`p ∈ Θ` and the colours of precision at most `K` are concerned. Points from different components may
correspond to points of one component whose distance is more than about `H`. -/
structure Rounding.Frame.SameView {M M' : Type*} (F : R.Frame M) (F' : R.Frame M')
    (Θ : Finset (List ℕ × α)) (K : ℕ) (H : ℝ) (v : α → M) (v' : α → M') : Prop where
  eq_iff : ∀ p ∈ Θ, ∀ q ∈ Θ, (F.at v p = F.at v q ↔ F'.at v' p = F'.at v' q)
  near : ∀ p ∈ Θ, ∀ q ∈ Θ, F.comp (F.at v p) (F.at v q) → F'.comp (F'.at v' p) (F'.at v' q) ∧
    ∀ k ≤ K, F'.col k (F'.at v' p) (F'.at v' q) = F.col k (F.at v p) (F.at v q)
  far : ∀ p ∈ Θ, ∀ q ∈ Θ, ¬F.comp (F.at v p) (F.at v q) → F'.comp (F'.at v' p) (F'.at v' q) →
    H < ‖R.val 0 (F'.col 0 (F'.at v' p) (F'.at v' q))‖

/-- Every tuple looks like itself. -/
theorem Rounding.Frame.SameView.refl {M : Type*} (F : R.Frame M) (Θ : Finset (List ℕ × α)) (K : ℕ)
    (H : ℝ) (v : α → M) : F.SameView F Θ K H v v where
  eq_iff _ _ _ _ := Iff.rfl
  near _ _ _ _ h := ⟨h, fun _ _ => rfl⟩
  far _ _ _ _ h h' := (h h').elim

/-- Tuples that look the same also look the same if less is taken into account. -/
theorem Rounding.Frame.SameView.mono {M M' : Type*} {F : R.Frame M} {F' : R.Frame M'}
    {Θ Θ' : Finset (List ℕ × α)} {K K' : ℕ} {H H' : ℝ} {v : α → M} {v' : α → M'} (hΘ : Θ ⊆ Θ')
    (hK : K ≤ K') (hH : H ≤ H') (h : F.SameView F' Θ' K' H' v v') : F.SameView F' Θ K H v v' where
  eq_iff p hp q hq := h.eq_iff p (hΘ hp) q (hΘ hq)
  near p hp q hq hpq :=
    (h.near p (hΘ hp) q (hΘ hq) hpq).imp_right fun h k hk => h k (hk.trans hK)
  far p hp q hq hpq hpq' := hH.trans_lt (h.far p (hΘ hp) q (hΘ hq) hpq hpq')

/-- The colours of a pair of precisions `k` and `l` stand for positions whose norms differ by at
most `3 / 2 * rad k + 3 / 2 * rad l`. -/
theorem Rounding.Frame.norm_val_col_le {M : Type*} (F : R.Frame M) {x y : M} (h : F.comp x y)
    (k l : ℕ) :
    ‖R.val k (F.col k x y)‖ ≤ ‖R.val l (F.col l x y)‖ + 3 / 2 * rad k + 3 / 2 * rad l := by
  have h₁ := F.err_three k h
  have h₂ := F.err_three l h
  have h₃ := norm_sub_le (R.val l (F.col l x y) + (F.pos y - F.pos x - R.val l (F.col l x y)))
    (F.pos y - F.pos x - R.val k (F.col k x y))
  have h₄ := norm_add_le (R.val l (F.col l x y)) (F.pos y - F.pos x - R.val l (F.col l x y))
  rw [show R.val l (F.col l x y) + (F.pos y - F.pos x - R.val l (F.col l x y)) -
    (F.pos y - F.pos x - R.val k (F.col k x y)) = R.val k (F.col k x y) by abel] at h₃
  linarith

/-- The meaning of an atomic formula for a colour, if its terms are written as words. -/
theorem Rounding.Frame.Fits.realize_colour_words {M : Type*} [R.lang.Structure M] {F : R.Frame M}
    (hF : F.Fits) {k : ℕ} {g : G k} {ts : Fin 2 → R.lang.Term (α ⊕ Fin 0)} {p q : List ℕ × α}
    (hp : ts 0 = R.wordTerm (p.1, Sum.inl p.2)) (hq : ts 1 = R.wordTerm (q.1, Sum.inl q.2))
    (v : α → M) : Formula.Realize ((R.colourSymb k g).boundedFormula ts) v ↔
      F.comp (F.at v p) (F.at v q) ∧ F.col k (F.at v p) (F.at v q) = g := by
  refine (hF.relMap_colour k g _).trans ?_
  rw [hp, hq, hF.realize_wordTerm, hF.realize_wordTerm]
  rfl

/-- **A quantifier-free formula sees only a finite part of a structure, up to a finite precision.**
The finite set `Θ` and the bounds `K` and `H` depend only on the formula. -/
theorem Rounding.exists_view {φ : R.lang.Formula α} (hφ : φ.IsQF) :
    ∃ (Θ : Finset (List ℕ × α)) (K : ℕ) (H : ℝ), ∀ {M : Type w} {M' : Type w'}
      [R.lang.Structure M] [R.lang.Structure M'] (F : R.Frame M) (F' : R.Frame M'),
      F.Fits → F'.Fits → ∀ (v : α → M) (v' : α → M'), F.SameView F' Θ K H v v' →
        (φ.Realize v ↔ φ.Realize v') := by
  classical
  -- a term in the variables `α ⊕ Fin 0` is a word applied to a variable from `α`
  have hword (t : R.lang.Term (α ⊕ Fin 0)) :
      ∃ p : List ℕ × α, t = R.wordTerm (p.1, Sum.inl p.2) := by
    obtain ⟨⟨u, i | i⟩, rfl⟩ := R.exists_wordTerm_eq t
    exacts [⟨(u, i), rfl⟩, i.elim0]
  induction hφ with
  | falsum => exact ⟨∅, 0, 0, fun _ _ _ _ _ _ _ => Iff.rfl⟩
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      obtain ⟨p, rfl⟩ := hword t₁
      obtain ⟨q, rfl⟩ := hword t₂
      refine ⟨{p, q}, 0, 0, fun F F' hF hF' v v' h => ?_⟩
      rw [Formula.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
        BoundedFormula.realize_bdEqual, hF.realize_wordTerm, hF.realize_wordTerm,
        hF'.realize_wordTerm, hF'.realize_wordTerm]
      exact h.eq_iff p (by simp) q (by simp)
    | rel r ts =>
      match r, ts with
      | .colour k g, ts =>
        obtain ⟨p, hp⟩ := hword (ts 0)
        obtain ⟨q, hq⟩ := hword (ts 1)
        refine ⟨{p, q}, k, ‖R.val k g‖ + 1, fun F F' hF hF' v v' h => ?_⟩
        refine (hF.realize_colour_words hp hq v).trans
          (.trans ?_ (hF'.realize_colour_words hp hq v').symm)
        by_cases hpq : F.comp (F.at v p) (F.at v q)
        · obtain ⟨h₁, h₂⟩ := h.near p (by simp) q (by simp) hpq
          rw [h₂ k le_rfl]
          exact and_congr_left fun _ => iff_of_true hpq h₁
        · refine iff_of_false (fun h' => hpq h'.1) fun h' => ?_
          have h₁ := h.far p (by simp) q (by simp) hpq h'.1
          have h₂ := F'.norm_val_col_le h'.1 0 k
          have h₃ := rad_antitone (Nat.zero_le k)
          rw [h'.2] at h₂
          rw [rad_zero] at h₂ h₃
          linarith
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨Θ₁, K₁, H₁, h₁⟩ := ih₁
    obtain ⟨Θ₂, K₂, H₂, h₂⟩ := ih₂
    refine ⟨Θ₁ ∪ Θ₂, max K₁ K₂, max H₁ H₂, fun F F' hF hF' v v' h => ?_⟩
    exact imp_congr
      (h₁ F F' hF hF' v v' (h.mono Finset.subset_union_left (le_max_left _ _) (le_max_left _ _)))
      (h₂ F F' hF hF' v v' (h.mono Finset.subset_union_right (le_max_right _ _) (le_max_right _ _)))

/-- Finitely many quantifier-free formulas together see only a finite part of a structure. -/
theorem Rounding.exists_view_finset (Φ : Finset (R.lang.Formula α)) (hΦ : ∀ φ ∈ Φ, φ.IsQF) :
    ∃ (Θ : Finset (List ℕ × α)) (K : ℕ) (H : ℝ), ∀ {M : Type w} {M' : Type w'}
      [R.lang.Structure M] [R.lang.Structure M'] (F : R.Frame M) (F' : R.Frame M'),
      F.Fits → F'.Fits → ∀ (v : α → M) (v' : α → M'), F.SameView F' Θ K H v v' →
        ∀ φ ∈ Φ, (φ.Realize v ↔ φ.Realize v') := by
  classical
  induction Φ using Finset.induction_on with
  | empty => exact ⟨∅, 0, 0, fun _ _ _ _ _ _ _ φ h => absurd h (Finset.notMem_empty φ)⟩
  | insert φ Φ _ ih =>
    obtain ⟨Θ₁, K₁, H₁, h₁⟩ := R.exists_view.{w, w'} (hΦ φ (Finset.mem_insert_self _ _))
    obtain ⟨Θ₂, K₂, H₂, h₂⟩ := ih fun ψ hψ => hΦ ψ (Finset.mem_insert_of_mem hψ)
    refine ⟨Θ₁ ∪ Θ₂, max K₁ K₂, max H₁ H₂, fun F F' hF hF' v v' h ψ hψ => ?_⟩
    rcases Finset.mem_insert.1 hψ with rfl | hψ
    · exact h₁ F F' hF hF' v v'
        (h.mono Finset.subset_union_left (le_max_left _ _) (le_max_left _ _))
    · exact h₂ F F' hF hF' v v'
        (h.mono Finset.subset_union_right (le_max_right _ _) (le_max_right _ _)) ψ hψ

/-- **A view is expressed by finitely many formulas.** This is a converse of
`Rounded.Rounding.exists_view`: if two tuples satisfy the same formulas from a suitable finite set
`Ψ` of quantifier-free formulas, then they look the same, as far as `Θ`, `K` and `H` are
concerned. -/
theorem Rounding.Frame.Fits.exists_finset_sameView {N : Type*} [R.lang.Structure N] {F : R.Frame N}
    (hF : F.Fits) (v : α → N) (Θ : Finset (List ℕ × α)) (K : ℕ) (H : ℝ) :
    ∃ Ψ : Finset (R.lang.Formula α), (∀ ψ ∈ Ψ, ψ.IsQF) ∧ ∀ {M : Type w} [R.lang.Structure M]
      {E : R.Frame M}, E.Fits → ∀ v' : α → M, (∀ ψ ∈ Ψ, (ψ.Realize v' ↔ ψ.Realize v)) →
        F.SameView E Θ K H v v' := by
  classical
  let eqs : Finset (R.lang.Formula α) :=
    (Θ ×ˢ Θ).image fun q => (R.wordTerm q.1).equal (R.wordTerm q.2)
  let cols : Finset (R.lang.Formula α) :=
    (Finset.range (K + 1) ×ˢ Θ ×ˢ Θ).image fun q =>
      (R.colourSymb q.1 (F.col q.1 (F.at v q.2.1) (F.at v q.2.2))).formula₂
        (R.wordTerm q.2.1) (R.wordTerm q.2.2)
  let balls : Finset (R.lang.Formula α) :=
    ((R.finite_ball 0 H).toFinset ×ˢ Θ ×ˢ Θ).image fun q =>
      (R.colourSymb 0 q.1).formula₂ (R.wordTerm q.2.1) (R.wordTerm q.2.2)
  refine ⟨eqs ∪ cols ∪ balls, ?_, fun {M _ E} hE v' h => ⟨?_, ?_, ?_⟩⟩
  · intro ψ hψ
    simp only [eqs, cols, balls, Finset.mem_union, Finset.mem_image] at hψ
    obtain (⟨q, -, rfl⟩ | ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩ := hψ
    exacts [(BoundedFormula.IsAtomic.equal _ _).isQF, (BoundedFormula.IsAtomic.rel _ _).isQF,
      (BoundedFormula.IsAtomic.rel _ _).isQF]
  · intro p hp q hq
    have := h ((R.wordTerm p).equal (R.wordTerm q)) (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(p, q), Finset.mk_mem_product hp hq, rfl⟩)))
    rw [Formula.realize_equal, Formula.realize_equal, hF.realize_wordTerm, hF.realize_wordTerm,
      hE.realize_wordTerm, hE.realize_wordTerm] at this
    exact this.symm
  · intro p hp q hq hpq
    have key : ∀ k ≤ K, E.comp (E.at v' p) (E.at v' q) ∧
        E.col k (E.at v' p) (E.at v' q) = F.col k (F.at v p) (F.at v q) := fun k hk => by
      have := h ((R.colourSymb k (F.col k (F.at v p) (F.at v q))).formula₂ (R.wordTerm p)
        (R.wordTerm q)) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
          ⟨(k, p, q), Finset.mk_mem_product (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
            (Finset.mk_mem_product hp hq), rfl⟩)))
      rw [hF.realize_colour, hE.realize_colour, hF.realize_wordTerm, hF.realize_wordTerm,
        hE.realize_wordTerm, hE.realize_wordTerm] at this
      exact this.2 ⟨hpq, rfl⟩
    exact ⟨(key 0 (Nat.zero_le K)).1, fun k hk => (key k hk).2⟩
  · intro p hp q hq hpq hpq'
    by_contra! hH
    have := h ((R.colourSymb 0 (E.col 0 (E.at v' p) (E.at v' q))).formula₂ (R.wordTerm p)
      (R.wordTerm q)) (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(E.col 0 (E.at v' p) (E.at v' q), p, q), Finset.mk_mem_product
          ((R.finite_ball 0 H).mem_toFinset.2 hH) (Finset.mk_mem_product hp hq), rfl⟩))
    rw [hF.realize_colour, hE.realize_colour, hF.realize_wordTerm, hF.realize_wordTerm,
      hE.realize_wordTerm, hE.realize_wordTerm] at this
    exact hpq (this.1 ⟨hpq', rfl⟩).1

/-! ### Copies and views -/

section Copies

variable {N : Type*} {F : R.Frame N}

/-- One more letter at the end of the word. -/
theorem Rounding.Frame.at_append {M : Type*} (F : R.Frame M) (v : α → M) (p : List ℕ × α) (n : ℕ) :
    F.at v (p.1 ++ [n], p.2) = F.mv n (F.at v p) :=
  run_append _ _ _

/-- A copy respects words that stay in the finite set `X`. -/
theorem Rounding.Frame.Copies.run_eq {M : Type*} {E : R.Frame M} {J : Finset ℕ} {K : ℕ} {H : ℝ}
    {X : Finset N} {h : N → M} (hc : F.Copies E J K H X h) {u : List ℕ} {x : N}
    (hu : ∀ n ∈ u, n ∈ J) (hx : ∀ u', u' <+: u → run F.mv u' x ∈ X) :
    run E.mv u (h x) = h (run F.mv u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons n u ih =>
    have h₁ : F.mv n x ∈ X := hx [n] (by simp)
    rw [run_cons, run_cons, hc.mv n (hu n (by simp)) x (hx [] List.nil_prefix) h₁]
    exact ih (fun m hm => hu m (List.mem_cons_of_mem _ hm)) fun u' hu' =>
      hx (n :: u') ((List.prefix_cons_inj n).2 hu')

/-- If `h` copies all points that occur in the words from `Θ`, then the image of a tuple under `h`
looks like the tuple itself. -/
theorem Rounding.Frame.Copies.sameView {M : Type*} {E : R.Frame M} {J : Finset ℕ} {K : ℕ} {H : ℝ}
    {X : Finset N} {h : N → M} (hc : F.Copies E J K H X h) {Θ : Finset (List ℕ × α)} {v : α → N}
    (hJ : ∀ p ∈ Θ, ∀ n ∈ p.1, n ∈ J)
    (hX : ∀ p ∈ Θ, ∀ u, u <+: p.1 → run F.mv u (v p.2) ∈ X) :
    F.SameView E Θ K H v (h ∘ v) := by
  have hat : ∀ p ∈ Θ, E.at (h ∘ v) p = h (F.at v p) := fun p hp => hc.run_eq (hJ p hp) (hX p hp)
  have hmem : ∀ p ∈ Θ, F.at v p ∈ X := fun p hp => hX p hp _ List.prefix_rfl
  refine ⟨fun p hp q hq => ?_, fun p hp q hq hpq => ?_, fun p hp q hq hpq hpq' => ?_⟩
  · rw [hat p hp, hat q hq]
    exact (hc.injOn.eq_iff (hmem p hp) (hmem q hq)).symm
  · rw [hat p hp, hat q hq]
    exact hc.near _ (hmem p hp) _ (hmem q hq) hpq
  · rw [hat p hp, hat q hq] at hpq' ⊢
    exact hc.far _ (hmem p hp) _ (hmem q hq) hpq hpq'

/-- Let `X` be a finite set of points in the substructure that is generated by the finite tuple `a`,
and suppose that `X` contains `a`. If a tuple `a'` in another frame looks like `a`, as far as a
suitable finite set of words is concerned, then there is a copy of `X` that maps `a` to `a'`. -/
theorem Rounding.Frame.exists_copies_of_sameView [Finite α] (F : R.Frame N) (a : α → N)
    {X : Finset N} (haX : ∀ i, a i ∈ X) (hX : ∀ o ∈ X, ∃ p : List ℕ × α, F.at a p = o)
    (J : Finset ℕ) : ∃ Θ : Finset (List ℕ × α), ∀ {M : Type w} [Nonempty M] {E : R.Frame M} {K : ℕ}
      {H : ℝ} {a' : α → M}, F.SameView E Θ K H a a' →
        ∃ h : N → M, h ∘ a = a' ∧ F.Copies E J K H X h := by
  classical
  have := Fintype.ofFinite α
  choose p hp using hX
  let Θ₁ : Finset (List ℕ × α) := X.attach.image fun o => p o.1 o.2
  let Θ₂ : Finset (List ℕ × α) := Finset.univ.image fun i => ([], i)
  let Θ₃ : Finset (List ℕ × α) :=
    (J ×ˢ X.attach).image fun q => ((p q.2.1 q.2.2).1 ++ [q.1], (p q.2.1 q.2.2).2)
  have h₁ : ∀ o (ho : o ∈ X), p o ho ∈ Θ₁ ∪ Θ₂ ∪ Θ₃ := fun o ho =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨⟨o, ho⟩, Finset.mem_attach _ _, rfl⟩))
  have h₂ : ∀ i, ([], i) ∈ Θ₁ ∪ Θ₂ ∪ Θ₃ := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩))
  have h₃ : ∀ n ∈ J, ∀ o (ho : o ∈ X), ((p o ho).1 ++ [n], (p o ho).2) ∈ Θ₁ ∪ Θ₂ ∪ Θ₃ :=
    fun n hn o ho => Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(n, ⟨o, ho⟩), Finset.mk_mem_product hn (Finset.mem_attach _ _), rfl⟩)
  refine ⟨Θ₁ ∪ Θ₂ ∪ Θ₃, fun {M _ E K H a'} hs => ?_⟩
  let h : N → M := fun o => if ho : o ∈ X then E.at a' (p o ho) else Classical.arbitrary M
  have hh (o : N) (ho : o ∈ X) : h o = E.at a' (p o ho) := dite_eq_left ho
  refine ⟨h, funext fun i => ?_, ⟨fun u hu w hw e => ?_, fun n hn u hu hu' => ?_,
    fun u hu w hw huw => ?_, fun u hu w hw huw huw' => ?_⟩⟩
  · exact (hh _ (haX i)).trans ((hs.eq_iff _ (h₁ _ (haX i)) _ (h₂ i)).1 (hp _ (haX i)))
  · rw [hh u hu, hh w hw] at e
    have := (hs.eq_iff _ (h₁ u hu) _ (h₁ w hw)).2 e
    rwa [hp, hp] at this
  · rw [hh u hu, hh _ hu', ← E.at_append]
    exact (hs.eq_iff _ (h₃ n hn u hu) _ (h₁ _ hu')).1 (by rw [F.at_append, hp, hp])
  · have := hs.near _ (h₁ u hu) _ (h₁ w hw)
    rw [hp, hp] at this
    rw [hh u hu, hh w hw]
    exact this huw
  · have := hs.far _ (h₁ u hu) _ (h₁ w hw)
    rw [hp, hp] at this
    rw [hh u hu, hh w hw] at huw' ⊢
    exact this huw huw'

end Copies

/-! ### The local extension property -/

/-- **The rounded structures have the local extension property.** Let a finite tuple `a` and an
element `b` of a rounded structure `N` satisfy a quantifier-free formula `φ (x, y)`. Then there is a
quantifier-free formula `γ (x)` that holds at `a` and has the following property: if `γ` holds at a
tuple `a'` of a rounded structure `M`, then `M` has a rounded extension with an element `b'` such
that `φ (a', b')` holds. -/
theorem Rounding.localExtensionProperty_isRounded (R : Rounding P G) :
    LocalExtensionProperty fun (M : Type) [R.lang.Structure M] => R.IsRounded M := by
  classical
  refine .of_finset fun k Φ hΦ N _ ⟨F, hF⟩ a b => ?_
  let v : Fin k ⊕ Fin 1 → N := Sum.elim a fun _ => b
  -- the finite part `X` of `N` that the formulas see
  obtain ⟨Θ, K, H, hΘ⟩ := R.exists_view_finset.{0, 0} Φ fun θ hθ => (hΦ θ hθ).isQF
  let J : Finset ℕ := Θ.biUnion fun p => p.1.toFinset
  let X : Finset N := (Θ.biUnion fun p => p.1.inits.toFinset.image fun u => run F.mv u (v p.2)) ∪
    Finset.univ.image v
  have hJ : ∀ p ∈ Θ, ∀ n ∈ p.1, n ∈ J := fun p hp n hn =>
    Finset.mem_biUnion.2 ⟨p, hp, List.mem_toFinset.2 hn⟩
  have hX : ∀ p ∈ Θ, ∀ u, u <+: p.1 → run F.mv u (v p.2) ∈ X := fun p hp u hu =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2
      ⟨u, List.mem_toFinset.2 ((List.mem_inits _ _).2 hu), rfl⟩⟩)
  have hvX : ∀ i, v i ∈ X := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ i))
  -- the points of `X` in the substructure that is generated by `a`
  let X₀ : Finset N := X.filter fun o => ∃ p : List ℕ × Fin k, F.at a p = o
  have haX₀ : ∀ j, a j ∈ X₀ := fun j => Finset.mem_filter.2 ⟨hvX (.inl j), ([], j), rfl⟩
  have hX₀ : ∀ u ∈ X₀, ∀ n, F.mv n u ∈ X → F.mv n u ∈ X₀ := by
    intro u hu n hn
    obtain ⟨-, p, rfl⟩ := Finset.mem_filter.1 hu
    exact Finset.mem_filter.2 ⟨hn, _, F.at_append a p n⟩
  obtain ⟨K', H', hext⟩ := F.exists_extend X₀ X (Finset.filter_subset _ _) hX₀ J K H
  -- the formulas which say that `a'` looks like `a`
  obtain ⟨Θ₀, hΘ₀⟩ := F.exists_copies_of_sameView a haX₀ (fun o ho => (Finset.mem_filter.1 ho).2) J
  obtain ⟨Ψ, hΨ, hs⟩ := hF.exists_finset_sameView a Θ₀ K' H'
  refine ⟨Ψ, hΨ, fun M _ _ ⟨E, hE⟩ a' ha' => ?_⟩
  obtain ⟨h, rfl, hc⟩ := hΘ₀ (hs hE a' ha')
  obtain ⟨M', E', i, h', hi, hh, hc'⟩ := hext E h hc
  let _ := E'.toStructure
  have hE' : E'.Fits := E'.fits_toStructure
  refine ⟨M', E'.toStructure, hi.toEmbedding hE hE', h' b, ⟨E', hE'⟩, fun θ hθ => ?_⟩
  have hv : (Sum.elim (i ∘ h ∘ a) fun _ => h' b) = h' ∘ v := by
    funext j
    rcases j with j | j
    exacts [(hh _ (haX₀ j)).symm, rfl]
  rw [Rounding.Frame.Embeds.coe_toEmbedding, hv]
  exact (hΘ F E' hF hE' v (h' ∘ v) (hc'.sameView hJ hX) θ hθ).symm

end Rounded
