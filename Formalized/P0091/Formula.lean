module

public import Formalized.P0091.Extension
public import Formalized.P0091.Structure

/-!
# What a formula sees of a structure

This file connects the first-order language `P0091.lang` with the extension of frames by new points
in `Formalized.P0091.Extension`. Its main result is that the class of rounded structures has the
local extension property. This is the main condition for the existence of a model completion in
`Formalized.Common.ModelCompanion`.

All function symbols of the language are unary. So a term is a variable to which a word of function
symbols is applied, and we work with pairs `(u, i)` of a word `u` and a variable `i` instead of
terms.

* `P0091.Labelling.at`, `P0091.wordTerm`, `P0091.exists_wordTerm_eq`: the value of such a pair, the
  term that belongs to it, and the fact that every term is of this form.
* `P0091.Labelling.SameView`: two tuples look the same, as far as finitely many words and the labels
  up to a finite precision are concerned.
* `P0091.exists_view`: tuples that look the same satisfy the same quantifier-free formulas. How much
  has to agree depends only on the formula, not on the structures.
* `P0091.Labelling.Fits.exists_finset_sameView`: conversely, finitely many quantifier-free formulas
  suffice to say that a tuple looks like a given one.
* `P0091.Labelling.Copies.sameView`, `P0091.Labelling.exists_copies_of_sameView`: the relation
  between tuples that look the same and copies of finite parts.
* `P0091.localExtensionProperty_isRounded`: the local extension property.
-/

@[expose] public noncomputable section

universe w w'

namespace P0091

open FirstOrder Language Structure Function Rounded

variable {α : Type*}

/-! ### Terms are words -/

/-- The value of the variable `p.2`, moved along the word `p.1`. -/
def Labelling.at {M : Type*} (B : Labelling M) (v : α → M) (p : List ℕ × α) : M :=
  run B.mv p.1 (v p.2)

/-- The term for the variable `p.2`, moved along the word `p.1`. -/
def wordTerm (p : List ℕ × α) : lang.Term α :=
  p.1.foldl (fun t n => (moveSymb n).apply₁ t) (Term.var p.2)

/-- The value of the term that belongs to a word and a variable. -/
theorem Labelling.Fits.realize_wordTerm {M : Type*} [lang.Structure M] {B : Labelling M}
    (hB : B.Fits) (p : List ℕ × α) (v : α → M) : (wordTerm p).realize v = B.at v p := by
  obtain ⟨w, i⟩ := p
  have key (w : List ℕ) (t : lang.Term α) :
      (w.foldl (fun t n => (moveSymb n).apply₁ t) t).realize v = run B.mv w (t.realize v) := by
    induction w generalizing t with
    | nil => rfl
    | cons n w ih => rw [List.foldl_cons, ih, hB.realize_move, run_cons]
  exact key w (Term.var i)

/-- All function symbols are unary, and so every term is a variable that is moved along a word. -/
theorem exists_wordTerm_eq (t : lang.Term α) : ∃ p : List ℕ × α, wordTerm p = t := by
  induction t with
  | var i => exact ⟨([], i), rfl⟩
  | func f ts ih =>
    match f, ts, ih with
    | .move n, ts, ih =>
      obtain ⟨⟨w, i⟩, h⟩ := ih 0
      refine ⟨(w ++ [n], i), ?_⟩
      have : wordTerm (w ++ [n], i) = (moveSymb n).apply₁ (wordTerm (w, i)) := by
        simp only [wordTerm, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [this, h]
      exact congrArg (Term.func (moveSymb n)) (funext fun j => by rw [Fin.eq_zero j]; rfl)

/-- One more letter at the end of the word. -/
theorem Labelling.at_append {M : Type*} (B : Labelling M) (v : α → M) (p : List ℕ × α) (n : ℕ) :
    B.at v (p.1 ++ [n], p.2) = B.mv n (B.at v p) :=
  run_append _ _ _

/-- Embeddings respect the values of words. -/
theorem Labelling.Embeds.map_at {M M' : Type*} {B : Labelling M} {B' : Labelling M'} {i : M → M'}
    (h : B.Embeds B' i) (v : α → M) (p : List ℕ × α) : i (B.at v p) = B'.at (i ∘ v) p :=
  run_comm h.mv p.1 (v p.2)

/-! ### What a formula sees -/

/-- The tuples `v` and `v'` look the same, as far as the finitely many points `B.at v p` with
`p ∈ Θ` and the labels of precision at most `K` are concerned. -/
structure Labelling.SameView {M M' : Type*} (B : Labelling M) (B' : Labelling M')
    (Θ : Finset (List ℕ × α)) (K : ℕ) (v : α → M) (v' : α → M') : Prop where
  eq_iff : ∀ p ∈ Θ, ∀ q ∈ Θ, (B.at v p = B.at v q ↔ B'.at v' p = B'.at v' q)
  lab : ∀ k ≤ K, ∀ {l : ℕ} (e : Fin (l + 2) → List ℕ × α), (∀ i, e i ∈ Θ) →
    B'.lab k (B'.at v' ∘ e) = B.lab k (B.at v ∘ e)

/-- Tuples that look the same also look the same if less is taken into account. -/
theorem Labelling.SameView.mono {M M' : Type*} {B : Labelling M} {B' : Labelling M'}
    {Θ Θ' : Finset (List ℕ × α)} {K K' : ℕ} {v : α → M} {v' : α → M'} (hΘ : Θ ⊆ Θ') (hK : K ≤ K')
    (h : B.SameView B' Θ' K' v v') : B.SameView B' Θ K v v' where
  eq_iff p hp q hq := h.eq_iff p (hΘ hp) q (hΘ hq)
  lab k hk _ e he := h.lab k (hk.trans hK) e fun i => hΘ (he i)

/-- The meaning of an atomic formula for a label, if its terms are written as words. -/
theorem Labelling.Fits.realize_label_words {M : Type*} [lang.Structure M] {B : Labelling M}
    (hB : B.Fits) {k l : ℕ} {c : Label k} (e : Fin (l + 2) → List ℕ × α) (v : α → M) :
    Formula.Realize ((labelSymb l c).boundedFormula fun i =>
      wordTerm ((e i).1, Sum.inl (e i).2)) v ↔ B.lab k (B.at v ∘ e) = c := by
  refine (hB.relMap_label l c _).trans (Eq.congr_left (congrArg _ (funext fun i => ?_)))
  rw [hB.realize_wordTerm]
  rfl

/-- **A quantifier-free formula sees only a finite part of a structure, up to a finite precision.**
The finite set `Θ` and the bound `K` depend only on the formula. -/
theorem exists_view {φ : lang.Formula α} (hφ : φ.IsQF) :
    ∃ (Θ : Finset (List ℕ × α)) (K : ℕ), ∀ {M : Type w} {M' : Type w'}
      [lang.Structure M] [lang.Structure M'] (B : Labelling M) (B' : Labelling M'),
      B.Fits → B'.Fits → ∀ (v : α → M) (v' : α → M'), B.SameView B' Θ K v v' →
        (φ.Realize v ↔ φ.Realize v') := by
  classical
  -- a term in the variables `α ⊕ Fin 0` is a word applied to a variable from `α`
  have hword (t : lang.Term (α ⊕ Fin 0)) : ∃ p : List ℕ × α, t = wordTerm (p.1, Sum.inl p.2) := by
    obtain ⟨⟨u, i | i⟩, rfl⟩ := exists_wordTerm_eq t
    exacts [⟨(u, i), rfl⟩, i.elim0]
  induction hφ with
  | falsum => exact ⟨∅, 0, fun _ _ _ _ _ _ _ => Iff.rfl⟩
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      obtain ⟨p, rfl⟩ := hword t₁
      obtain ⟨q, rfl⟩ := hword t₂
      refine ⟨{p, q}, 0, fun B B' hB hB' v v' h => ?_⟩
      rw [Formula.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
        BoundedFormula.realize_bdEqual, hB.realize_wordTerm, hB.realize_wordTerm,
        hB'.realize_wordTerm, hB'.realize_wordTerm]
      exact h.eq_iff p (by simp) q (by simp)
    | rel r ts =>
      match r, ts with
      | .label k l c, ts =>
        choose e he using fun i => hword (ts i)
        obtain rfl : ts = fun i => wordTerm ((e i).1, Sum.inl (e i).2) := funext he
        refine ⟨Finset.univ.image e, k, fun B B' hB hB' v v' h => ?_⟩
        refine (hB.realize_label_words e v).trans (.trans ?_ (hB'.realize_label_words e v').symm)
        rw [h.lab k le_rfl e fun i => Finset.mem_image_of_mem e (Finset.mem_univ i)]
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨Θ₁, K₁, h₁⟩ := ih₁
    obtain ⟨Θ₂, K₂, h₂⟩ := ih₂
    refine ⟨Θ₁ ∪ Θ₂, max K₁ K₂, fun B B' hB hB' v v' h => ?_⟩
    exact imp_congr
      (h₁ B B' hB hB' v v' (h.mono Finset.subset_union_left (le_max_left _ _)))
      (h₂ B B' hB hB' v v' (h.mono Finset.subset_union_right (le_max_right _ _)))

/-- Finitely many quantifier-free formulas together see only a finite part of a structure. -/
theorem exists_view_finset (Φ : Finset (lang.Formula α)) (hΦ : ∀ φ ∈ Φ, φ.IsQF) :
    ∃ (Θ : Finset (List ℕ × α)) (K : ℕ), ∀ {M : Type w} {M' : Type w'}
      [lang.Structure M] [lang.Structure M'] (B : Labelling M) (B' : Labelling M'),
      B.Fits → B'.Fits → ∀ (v : α → M) (v' : α → M'), B.SameView B' Θ K v v' →
        ∀ φ ∈ Φ, (φ.Realize v ↔ φ.Realize v') := by
  classical
  induction Φ using Finset.induction_on with
  | empty => exact ⟨∅, 0, fun _ _ _ _ _ _ _ φ h => absurd h (Finset.notMem_empty φ)⟩
  | insert φ Φ _ ih =>
    obtain ⟨Θ₁, K₁, h₁⟩ := exists_view.{w, w'} (hΦ φ (Finset.mem_insert_self _ _))
    obtain ⟨Θ₂, K₂, h₂⟩ := ih fun ψ hψ => hΦ ψ (Finset.mem_insert_of_mem hψ)
    refine ⟨Θ₁ ∪ Θ₂, max K₁ K₂, fun B B' hB hB' v v' h ψ hψ => ?_⟩
    rcases Finset.mem_insert.1 hψ with rfl | hψ
    · exact h₁ B B' hB hB' v v' (h.mono Finset.subset_union_left (le_max_left _ _))
    · exact h₂ B B' hB hB' v v' (h.mono Finset.subset_union_right (le_max_right _ _)) ψ hψ

/-- **A view is expressed by finitely many formulas.** This is a converse of `P0091.exists_view`: if
two tuples satisfy the same formulas from a suitable finite set `Ψ` of quantifier-free formulas,
then they look the same, as far as `Θ` and `K` are concerned. Only tuples of length at most
`Θ.card` matter: in a longer tuple, some point occurs twice, and so its labels are `0`. -/
theorem Labelling.Fits.exists_finset_sameView {N : Type*} [lang.Structure N] {F : Frame N}
    (hF : F.toLabelling.Fits) (v : α → N) (Θ : Finset (List ℕ × α)) (K : ℕ) :
    ∃ Ψ : Finset (lang.Formula α), (∀ ψ ∈ Ψ, ψ.IsQF) ∧ ∀ {M : Type w} [lang.Structure M]
      {E : Frame M}, E.toLabelling.Fits → ∀ v' : α → M,
        (∀ ψ ∈ Ψ, (ψ.Realize v' ↔ ψ.Realize v)) → F.SameView E.toLabelling Θ K v v' := by
  classical
  let eqs : Finset (lang.Formula α) :=
    (Θ ×ˢ Θ).image fun q => (wordTerm q.1).equal (wordTerm q.2)
  let labs : Finset (lang.Formula α) :=
    Finset.univ.image fun q : Σ (_ : Fin (K + 1)) (l : Fin Θ.card), Fin (l + 2) → Θ =>
      (labelSymb q.2.1 (F.lab q.1 (F.at v ∘ fun i => (q.2.2 i : List ℕ × α)))).formula
        fun i => wordTerm (q.2.2 i : List ℕ × α)
  refine ⟨eqs ∪ labs, ?_, fun {M _ E} hE v' h => ⟨fun p hp q hq => ?_, fun k hk l e he => ?_⟩⟩
  · intro ψ hψ
    simp only [eqs, labs, Finset.mem_union, Finset.mem_image] at hψ
    obtain ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩ := hψ
    exacts [(BoundedFormula.IsAtomic.equal _ _).isQF, (BoundedFormula.IsAtomic.rel _ _).isQF]
  · have := h ((wordTerm p).equal (wordTerm q)) (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨(p, q), Finset.mk_mem_product hp hq, rfl⟩))
    rw [Formula.realize_equal, Formula.realize_equal, hF.realize_wordTerm, hF.realize_wordTerm,
      hE.realize_wordTerm, hE.realize_wordTerm] at this
    exact this.symm
  · by_cases hl : l < Θ.card
    · have := h _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨l, hl⟩, fun i => ⟨e i, he i⟩⟩, Finset.mem_univ _, rfl⟩))
      rw [hE.realize_label, hF.realize_label] at this
      simp only [hE.realize_wordTerm, hF.realize_wordTerm] at this
      exact this.2 rfl
    · -- the tuple is so long that some point occurs twice
      have hne : ¬ Injective e := fun hinj => by
        have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Θ) e (fun i _ => he i)
          hinj.injOn
        rw [Finset.card_fin] at this
        omega
      rw [E.lab_eq_zero k _ fun h' => hne h'.of_comp, F.lab_eq_zero k _ fun h' => hne h'.of_comp]

/-! ### Copies and views -/

section Copies

variable {N : Type*} {A : Labelling N}

/-- A copy respects words that stay in the finite set `X`. -/
theorem Labelling.Copies.run_eq {M : Type*} {B : Labelling M} {J : Finset ℕ} {K : ℕ}
    {X : Finset N} {h : N → M} (hc : A.Copies B J K X h) {u : List ℕ} {x : N}
    (hu : ∀ n ∈ u, n ∈ J) (hx : ∀ u', u' <+: u → run A.mv u' x ∈ X) :
    run B.mv u (h x) = h (run A.mv u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons n u ih =>
    have h₁ : A.mv n x ∈ X := hx [n] (by simp)
    rw [run_cons, run_cons, hc.mv n (hu n (by simp)) x (hx [] List.nil_prefix) h₁]
    exact ih (fun m hm => hu m (List.mem_cons_of_mem _ hm)) fun u' hu' =>
      hx (n :: u') ((List.prefix_cons_inj n).2 hu')

/-- If `h` copies all points that occur in the words from `Θ`, then the image of a tuple under `h`
looks like the tuple itself. -/
theorem Labelling.Copies.sameView {M : Type*} {B : Labelling M} {J : Finset ℕ} {K : ℕ}
    {X : Finset N} {h : N → M} (hc : A.Copies B J K X h) {Θ : Finset (List ℕ × α)} {v : α → N}
    (hJ : ∀ p ∈ Θ, ∀ n ∈ p.1, n ∈ J)
    (hX : ∀ p ∈ Θ, ∀ u, u <+: p.1 → run A.mv u (v p.2) ∈ X) : A.SameView B Θ K v (h ∘ v) := by
  have hat : ∀ p ∈ Θ, B.at (h ∘ v) p = h (A.at v p) := fun p hp => hc.run_eq (hJ p hp) (hX p hp)
  have hmem : ∀ p ∈ Θ, A.at v p ∈ X := fun p hp => hX p hp _ List.prefix_rfl
  refine ⟨fun p hp q hq => ?_, fun k hk l e he => ?_⟩
  · rw [hat p hp, hat q hq]
    exact (hc.injOn.eq_iff (hmem p hp) (hmem q hq)).symm
  · rw [show B.at (h ∘ v) ∘ e = h ∘ A.at v ∘ e from funext fun i => hat _ (he i)]
    exact hc.lab k hk _ fun i => hmem _ (he i)

/-- Let `X` be a finite set of points in the substructure that is generated by the finite tuple `a`,
and suppose that `X` contains `a`. If a tuple `a'` in another labelling looks like `a`, as far as a
suitable finite set of words is concerned, then there is a copy of `X` that maps `a` to `a'`. -/
theorem Labelling.exists_copies_of_sameView [Finite α] (A : Labelling N) (a : α → N)
    {X : Finset N} (haX : ∀ i, a i ∈ X) (hX : ∀ o ∈ X, ∃ p : List ℕ × α, A.at a p = o)
    (J : Finset ℕ) : ∃ Θ : Finset (List ℕ × α), ∀ {M : Type w} [Nonempty M] {B : Labelling M}
      {K : ℕ} {a' : α → M}, A.SameView B Θ K a a' →
        ∃ h : N → M, h ∘ a = a' ∧ A.Copies B J K X h := by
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
  refine ⟨Θ₁ ∪ Θ₂ ∪ Θ₃, fun {M _ B K a'} hs => ?_⟩
  let h : N → M := fun o => if ho : o ∈ X then B.at a' (p o ho) else Classical.arbitrary M
  have hh (o : N) (ho : o ∈ X) : h o = B.at a' (p o ho) := dite_eq_left ho
  refine ⟨h, funext fun i => ?_, ⟨fun u hu w hw e => ?_, fun n hn u hu hu' => ?_,
    fun k hk l e he => ?_⟩⟩
  · exact (hh _ (haX i)).trans ((hs.eq_iff _ (h₁ _ (haX i)) _ (h₂ i)).1 (hp _ (haX i)))
  · rw [hh u hu, hh w hw] at e
    have := (hs.eq_iff _ (h₁ u hu) _ (h₁ w hw)).2 e
    rwa [hp, hp] at this
  · rw [hh u hu, hh _ hu', ← B.at_append]
    exact (hs.eq_iff _ (h₃ n hn u hu) _ (h₁ _ hu')).1 (by rw [A.at_append, hp, hp])
  · have := hs.lab k hk (fun i => p (e i) (he i)) fun i => h₁ _ (he i)
    rw [show A.at a ∘ (fun i => p (e i) (he i)) = e from funext fun i => hp _ (he i)] at this
    rw [← this]
    exact congrArg _ (funext fun i => hh _ (he i))

end Copies

/-! ### The local extension property -/

/-- **The rounded structures have the local extension property.** Let a finite tuple `a` and an
element `b` of a rounded structure `N` satisfy a quantifier-free formula `φ (x, y)`. Then there is a
quantifier-free formula `γ (x)` that holds at `a` and has the following property: if `γ` holds at a
tuple `a'` of a rounded structure `M`, then `M` has a rounded extension with an element `b'` such
that `φ (a', b')` holds. -/
theorem localExtensionProperty_isRounded :
    LocalExtensionProperty fun (M : Type) [lang.Structure M] => IsRounded M := by
  classical
  refine .of_finset fun k Φ hΦ N _ ⟨F, hF⟩ a b => ?_
  let v : Fin k ⊕ Fin 1 → N := Sum.elim a fun _ => b
  -- the finite part `X` of `N` that the formulas see
  obtain ⟨Θ, K, hΘ⟩ := exists_view_finset.{0, 0} Φ fun θ hθ => (hΦ θ hθ).isQF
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
  obtain ⟨K', hext⟩ := F.exists_extend.{0} X₀ X (Finset.filter_subset _ _) hX₀ J K
  -- the formulas which say that `a'` looks like `a`
  obtain ⟨Θ₀, hΘ₀⟩ := F.exists_copies_of_sameView.{0} a haX₀
    (fun o ho => (Finset.mem_filter.1 ho).2) J
  obtain ⟨Ψ, hΨ, hs⟩ := hF.exists_finset_sameView.{0} a Θ₀ K'
  refine ⟨Ψ, hΨ, fun M _ _ ⟨E, hE⟩ a' ha' => ?_⟩
  obtain ⟨h, rfl, hc⟩ := hΘ₀ (hs hE a' ha')
  obtain ⟨M', E', i, h', hi, hh, hc'⟩ := hext E h hc
  let _ := E'.toLabelling.toStructure
  have hE' : E'.toLabelling.Fits := E'.toLabelling.fits_toStructure
  refine ⟨M', E'.toLabelling.toStructure, hi.toEmbedding hE hE', h' b, ⟨E', hE'⟩, fun θ hθ => ?_⟩
  have hv : (Sum.elim (i ∘ h ∘ a) fun _ => h' b) = h' ∘ v := by
    funext j
    rcases j with j | j
    exacts [(hh _ (haX₀ j)).symm, rfl]
  rw [Labelling.Embeds.coe_toEmbedding, hv]
  exact (hΘ F.toLabelling E'.toLabelling hF hE' v (h' ∘ v) (hc'.sameView hJ hX) θ hθ).symm

end P0091
