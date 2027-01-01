module

public import Formalized.Common.IndependenceProperty
public import Formalized.Common.Forking
public import Formalized.Common.Rounded.Line
public import Formalized.Common.Rounded.NIP
public import Formalized.Common.Rounded.Simple
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# P0042: a simple theory without dependent dividing

A complete theory `T` has *dependent dividing* if the following holds for all models `M ≼ N` of `T`
and every type `p(x)` over `N` that divides over `M`: there are a formula `φ(x; y)` without the
independence property and a tuple `c` from `N` such that `φ(x; c)` belongs to `p` and divides over
`M`. This notion is due to A. Chernikov (*Theories without the tree property of the second kind*,
Ann. Pure Appl. Logic 165 (2014), Definition 4.13). Chernikov proved that every theory with
dependent dividing is NTP₂ and asked whether, conversely, every NTP₂ theory has dependent dividing.

The answer is no. It follows from a theorem of J. Freitag and S. Mutchnik and a remark of Chernikov;
see the last section. This file has another proof (`P0042.not_forall_isNTP2_hasDependentDividing`).
There is even a simple theory without dependent dividing
(`P0042.exists_isSimple_not_hasDependentDividing`).

## The notions in Lean

* `P0042.HasDependentDividing`: dependent dividing. The models `M` and `N` are elementary
  substructures of a third model `U`, and `p` is the type over `N` of a tuple from `U`. As a test of
  the definition, `P0042.hasDependentDividing_of_isNIP` says that every theory without the
  independence property has dependent dividing.
* `FirstOrder.Language.Formula.Divides`: the formula `φ(x; c)` divides over `M` if for some `k`
  there are, in an elementary extension, infinitely many tuples `c₀, c₁, …` with the type of `c`
  over `M` such that no `k` of the formulas `φ(x; cᵢ)` have a common solution. This is equivalent to
  the definition by indiscernible sequences.
* `FirstOrder.Language.TypeDivides`: a type divides over `M` if it contains a formula that divides
  over `M`.
* `FirstOrder.Language.Theory.HasIndependenceProperty`, `FirstOrder.Language.Theory.IsSimple`,
  `FirstOrder.Language.Theory.IsNTP2`: the independence property of a formula, simple theories and
  NTP₂ theories. These are the usual definitions by configurations of tuples in models of `T`.
* `P0042.HasIndependencePropertyOver`: the independence property of a formula whose parameters are
  in a given model.

## Main results

* `P0042.exists_two_types`: for every model `M` of the theory `Rounded.line.theory` there are an
  elementary extension `N` of `M` and two types over `N` such that one of them divides over `M` and
  the other one does not, although they contain the same instances of formulas without the
  independence property. These formulas may even have parameters in `M`.
* `P0042.not_hasDependentDividing`: so this theory does not have dependent dividing.
* `P0042.exists_isSimple_not_hasDependentDividing`,
  `P0042.not_forall_isNTP2_hasDependentDividing`: the answer to the question.

## The proof

The counterexample is `T = Rounded.line.theory`, the theory of *rounded distances on the line*. No
theorem about forking is used.

In a model of `T` the points are divided into components. In every component the points have
positions on the real line. The language does not contain the positions. It only contains, for every
`k`, the difference of the positions of two points of one component, rounded to a multiple of
`2 * rad k` with a small error, where `rad k = 1 / 2 ^ (k + 5)`. This is the *colour* of precision
`k` of the two points. The language also has unary functions. The proof makes no use of them: all
points that we add are fixed by all functions. The theory `T` is the model completion of the theory
of all such structures (`Formalized.Common.Rounded.Theory`). It is complete, has quantifier
elimination and is simple (`Rounded.Rounding.isSimple_theory`).

Given a model `M` of `T`, we add points `b₀, b₁, …` in new components, one in each, and extend the
result to a model `N`. Then we add a point `a` to the component of `b₀`, with the same position as
`b₀`, and a point `a'` in a component of its own.

* The type of `a` over `N` divides over `M`: it says that `a` and `b₀` are in one component and have
  the colour `0`, the points `bᵢ` have the same type over `M`, and they are in different components.
* The type of `a'` over `N` does not divide over any set (`P0042.not_typeDivides_of_isolated`).
* Let `φ(x; c)` be a formula with `c` from `N` that does not have the independence property. Then it
  is true for both points `a` and `a'` or for none of them
  (`Rounded.Rounding.Frame.realize_iff_of_not_hasPattern`). To see this, consider the truth value of
  `φ(x; c)` at a new point in the component of `b₀` that is fixed by all functions. It does not
  depend on the colours of this point, because the colours of one point to several copies of `N` can
  be chosen independently (`Rounded.Rounding.Frame.exists_shatter`). So it depends only on the
  position. It is a locally constant function of the position, because a formula sees only finitely
  many colours. So it is constant, because the line is connected. But a point that is very far away
  from `b₀` looks like the point `a'`, as far as one formula can see.

## The results of Freitag and Mutchnik and of Chernikov, and the proof here

J. Freitag and S. Mutchnik, *A counterexample to the stable forking conjecture*, arXiv:2609.00436
(2026), constructed a simple theory without stable forking. By a remark of Chernikov, a simple
theory has dependent dividing if and only if it has stable forking. So the theory of Freitag and
Mutchnik does not have dependent dividing. The note *Dependent dividing and stable forking in simple
theories*, <https://model-theory.github.io/notes/N007/>, explains this. It proves the remark, and it
shows that dependent dividing fails over every model of this theory (Theorem 1.3).

**The example here is another one.** The theory of Freitag and Mutchnik comes from modules over a
skew field. Here it is replaced by the theory of rounded distances on the line. Both examples give
the same answer, and `P0042.exists_two_types` says for the second one what Theorem 1.3 of the note
says for the first one, where `a'` is called `a*`. But one property is lost. Freitag and Mutchnik
proved that their theory is supersimple. The theory here is simple but not supersimple. The
functions can map one point `a` to infinitely many points that lie in different components and are
fixed by all functions. Then the type of `a` over the set `B` of these points forks over every
finite subset of `B` (`P0042.exists_forall_finite_typeForks`).

The reason for the change is the length of the proof. The note quotes the properties of the theory
of Freitag and Mutchnik, the basic theorems on forking in simple theories, and a theorem of Shelah
on the strict order property. It also extracts an indiscernible sequence with the Erdős–Rado
theorem. All this would have to be formalized first. For the theory here everything is proved
directly from the definitions.

The remark of Chernikov is not needed here and is not formalized.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

namespace P0042

open FirstOrder Language Rounded Rounded.Rounding Rounded.Rounding.Frame

/-- The complete theory `T` has **dependent dividing** if the following holds for all models `M ≼ N`
of `T` and every complete type `p(x)` over `N`, in finitely many variables, that divides over `M`:
there are a formula `φ(x; y)` without the independence property and a tuple `c` from `N` such that
`φ(x; c)` belongs to `p` and divides over `M`.

The models `M` and `N` are elementary substructures of a third model `U`, and `p` is the type over
`N` of a tuple `a` from `U`. This covers all types, because every complete type over `N` is realized
in an elementary extension of `N`. -/
def HasDependentDividing {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∀ (U : Type (max u v)) [L.Structure U] [Nonempty U] [U ⊨ T] (M N : L.ElementarySubstructure U),
    (M : Set U) ⊆ N → ∀ (m : ℕ) (a : Fin m → U), L.TypeDivides a (N : Set U) (M : Set U) →
      ∃ (n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (c : Fin n → U),
        ¬ T.HasIndependenceProperty φ ∧ (∀ i, c i ∈ N) ∧ φ.Realize (Sum.elim a c) ∧
          φ.Divides c (M : Set U)

/-- Every theory without the independence property has dependent dividing, because any formula that
divides will do. -/
theorem hasDependentDividing_of_isNIP {L : Language.{u, v}} {T : L.Theory} (h : T.IsNIP) :
    HasDependentDividing T :=
  fun _ _ _ _ _ _ _ m _ ⟨n, φ, c, hc, hφ, hdiv⟩ => ⟨n, φ, c, h m n φ, hc, hφ, hdiv⟩

/-- The formula `φ(x; y, d)`, with parameters `d` from the structure `M`, has the **independence
property**: for every `n` there are tuples `b₁, …, bₙ` in an elementary extension of `M` such that
every set of indices is of the form `{i | φ(a; bᵢ, d)}` for some tuple `a`. -/
def HasIndependencePropertyOver {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {γ : Type u₃}
    {M : Type w} [L.Structure M] (φ : L.Formula (α ⊕ (β ⊕ γ))) (d : γ → M) : Prop :=
  ∀ n : ℕ, ∃ (V : Type (max u v w)) (_ : L.Structure V) (e : M ↪ₑ[L] V) (b : Fin n → β → V),
    ∀ I : Set (Fin n), ∃ a : α → V, ∀ i,
      φ.Realize (Sum.elim a (Sum.elim (b i) (e ∘ d))) ↔ i ∈ I

variable {P : Type} [NormedAddCommGroup P] [ProperSpace P] {G : ℕ → Type}
  [∀ k, AddCommGroup (G k)] {R : Rounding P G}

/-- **The type of an isolated point does not divide.** Suppose that structures may have several
components. Let `t` be a point of a model that is fixed by all functions and is not in the component
of any point that the functions produce from `B`. Then the type of `t` over `B` does not divide over
any set. For if `t` satisfies `φ(x; c)` and the tuples `c₀, c₁, …` have the same type as `c`, then a
new isolated point satisfies all formulas `φ(x; cₗ)`. -/
theorem not_typeDivides_of_isolated (hR : ¬R.conn) {U : Type w} [R.lang.Structure U] [Nonempty U]
    [U ⊨ R.theory] {E : R.Frame U} (hE : E.Fits) {t : U} (ht : ∀ n, E.mv n t = t) {B : Set U}
    (hB : ∀ y ∈ B, ∀ u, ¬E.comp t (run E.mv u y)) (C : Set U) :
    ¬ R.lang.TypeDivides (fun _ : Fin 1 => t) B C := by
  classical
  rintro ⟨n, φ, c, hc, hφ, N, _, e, k, c', hc', hk⟩
  have : Nonempty N := .map e ‹_›
  have : N ⊨ R.theory := (e.theory_model_iff _).1 ‹_›
  -- add an isolated point `t'` to the structure `N` that contains the tuples `c'`
  obtain ⟨F, hF⟩ := R.isRounded_of_model N
  obtain ⟨D, hD, hDmv, hDcomp⟩ := exists_isolated hR F Unit
  obtain ⟨W, _, _, _, E', i, hE', hi⟩ := D.exists_model_embeds
  let t' : W := i (.inr ())
  let j : N ↪ₑ[R.lang] W := (hi.trans hD).toElementaryEmbedding hF hE'
  have hj : ⇑j = i ∘ Sum.inl := (hi.trans hD).coe_toElementaryEmbedding hF hE'
  have ht' (n : ℕ) : E'.mv n t' = t' := by rw [← hi.mv, hDmv]
  have key (l : ℕ) : φ.Realize (Sum.elim (fun _ => t') (j ∘ c' l)) := by
    have hv : R.lang.SameType c (j ∘ c' l) := (e.sameType c).trans <|
      SameType.trans (fun χ => ((hc' l).realize_formula_iff χ).symm) (j.sameType (c' l))
    refine (hE.sameType_of_isolated hE' ht ht' (fun p => hB _ (hc p.2) p.1) (fun p => ?_) hv φ).1 hφ
    rw [hj, (hi.trans hD).at_comp]
    exact fun h => Sum.inl_ne_inr ((hDcomp _ _).1 ((hi.comp _ _).1 h))
  -- so `k` of the formulas have a common solution in `W`, and then also in `N`
  obtain ⟨y, hy⟩ := (j.sameType id).symm.exists_forall_realize_sumElim
    ((Finset.range k).image fun l => φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ c' l)))
    (x := fun _ : Fin 1 => t') (by
      intro χ hχ
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hχ
      rw [Formula.realize_relabel]
      convert key l using 1
      exact funext fun z => by rcases z with z | z <;> rfl)
  refine hk (Finset.range k) (Finset.card_range k) ⟨y, fun l hl => ?_⟩
  have h := hy _ (Finset.mem_image_of_mem _ hl)
  rw [Formula.realize_relabel] at h
  convert h using 1
  exact funext fun z => by rcases z with z | z <;> rfl

/-- If the quantifier-free formula `ψ(x; c, d)` has a pattern whose copies agree on the submodel
`M`, and if `d` is in `M`, then every formula that is equivalent to `ψ` has the independence
property over `M`, with the parameters `d`. -/
theorem hasIndependencePropertyOver_of_hasPattern {M N : Type w} [R.lang.Structure M] [Nonempty M]
    [M ⊨ R.theory] {F₀ : R.Frame M} (hF₀ : F₀.Fits) {F : R.Frame N} {i : M → N}
    (hi : F₀.Embeds F i) {β : Type u₂} {γ : Type u₃} {φ ψ : R.lang.Formula (Fin 1 ⊕ (β ⊕ γ))}
    (hψ : ψ.IsQF) (hφψ : φ ⇔[R.theory] ψ) {c : β → N} {d : γ → M}
    (h : F.HasPattern (Set.range i) ψ (Sum.elim c (i ∘ d)) ℕ) :
    HasIndependencePropertyOver φ d := by
  obtain ⟨Z, D, a, b, hb, hB, hD⟩ := h
  have : Nonempty Z := ⟨a ∅⟩
  obtain ⟨V, _, _, _, E, j, hE, hj⟩ := D.exists_model_embeds
  have he := (hj.trans (hb 0)).trans hi
  refine fun n => ⟨V, inferInstance, he.toElementaryEmbedding hF₀ hE, fun l => j ∘ b l ∘ c,
    fun I => ⟨fun _ => j (a (Fin.val '' I)), fun l => ?_⟩⟩
  have hv : Sum.elim (fun _ : Fin 1 => j (a (Fin.val '' I))) (Sum.elim (j ∘ b l ∘ c)
      (((j ∘ b 0) ∘ i) ∘ d)) =
      j ∘ Sum.elim (fun _ => a (Fin.val '' I)) (b l ∘ Sum.elim c (i ∘ d)) := by
    funext x
    rcases x with x | x | x
    · rfl
    · rfl
    · exact congrArg j (hB _ ⟨d x, rfl⟩ _ _)
  have h₁ : φ.Realize (j ∘ Sum.elim (fun _ => a (Fin.val '' I)) (b l ∘ Sum.elim c (i ∘ d))) ↔
      ψ.Realize (j ∘ Sum.elim (fun _ => a (Fin.val '' I)) (b l ∘ Sum.elim c (i ∘ d))) :=
    hφψ.realize_iff
  rw [he.coe_toElementaryEmbedding, hv, h₁, ← hE.frameRealize_iff, hj.realize_iff hψ, hD]
  exact Fin.val_injective.mem_set_image

/-- **The construction.** Let `T` be the theory of rounded distances on the line. For every model
`M` of `T` there are a model `U`, an elementary embedding of `M` into `U`, an elementary
substructure `N` of `U` that contains the image of `M`, and elements `a` and `a'` of `U` such that
the type of `a` over `N` divides over `M` and the type of `a'` over `N` does not, although `a` and
`a'` satisfy the same instances over `N` of formulas without the independence property. These
formulas may even have parameters `d` in `M`. -/
theorem exists_two_types (M : Type w) [line.lang.Structure M] [Nonempty M] [M ⊨ line.theory] :
    ∃ (U : Type w) (_ : line.lang.Structure U) (i : M ↪ₑ[line.lang] U)
      (N : line.lang.ElementarySubstructure U) (a a' : U), Set.range i ⊆ N ∧
        line.lang.TypeDivides (fun _ : Fin 1 => a) (N : Set U) (Set.range i) ∧
        ¬ line.lang.TypeDivides (fun _ : Fin 1 => a') (N : Set U) (Set.range i) ∧
        ∀ (β : Type u₂) (γ : Type u₃) (φ : line.lang.Formula (Fin 1 ⊕ (β ⊕ γ))) (c : β → U)
          (d : γ → M), (∀ y, c y ∈ N) → ¬ HasIndependencePropertyOver φ d →
            (φ.Realize (Sum.elim (fun _ => a) (Sum.elim c (i ∘ d))) ↔
              φ.Realize (Sum.elim (fun _ => a') (Sum.elim c (i ∘ d)))) := by
  have hR : ¬line.conn := id
  -- a model `N` that contains `M` and isolated points `b 0, b 1, …`
  obtain ⟨F₀, hF₀⟩ := line.isRounded_of_model M
  obtain ⟨E₁, hE₁, hmv₁, hcomp₁⟩ := exists_isolated hR F₀ ℕ
  obtain ⟨N, _, _, _, F, i₁, hF, hi₁⟩ := E₁.exists_model_embeds
  let i₀ : M → N := i₁ ∘ Sum.inl
  have hi₀ : F₀.Embeds F i₀ := hi₁.trans hE₁
  let b (n : ℕ) : N := i₁ (.inr n)
  have hmvb (n m : ℕ) : F.mv n (b m) = b m := by rw [← hi₁.mv, hmv₁]
  have hbM (n : ℕ) (x : M) : ¬F.comp (b n) (i₀ x) := fun h =>
    Sum.inl_ne_inr ((hcomp₁ _ _).1 ((hi₁.comp _ _).1 h))
  have hbb {n m : ℕ} (h : F.comp (b n) (b m)) : m = n :=
    Sum.inr.inj ((hcomp₁ _ _).1 ((hi₁.comp _ _).1 h))
  -- a point without arrows with the same position as `b 0` in the same component, and an isolated
  -- point
  obtain ⟨E₂, hE₂, hcol₂⟩ := F.exists_isOnePoint (Q := F.comp (b 0))
    (fun x y hx => ⟨F.comp_equiv.trans (F.comp_equiv.symm hx), F.comp_equiv.trans hx⟩)
    (fun h => (hR h).elim) (F.pos (b 0)) (fun k x => k = 0 ∧ x = b 0) (fun _ _ => 0) (by
      rintro k x ⟨rfl, rfl⟩ -
      simpa using (rad_pos 0).le)
  obtain ⟨E₃, hE₃, hmv₃, hcomp₃⟩ := exists_isolated hR E₂ Unit
  obtain ⟨U, _, _, _, E, i₃, hE, hi₃⟩ := E₃.exists_model_embeds
  have h₂ : E₂.Embeds E (i₃ ∘ Sum.inl) := hi₃.trans hE₃
  let j : N → U := (i₃ ∘ Sum.inl) ∘ some
  have hj : F.Embeds E j := h₂.trans hE₂.embeds
  have hi : F₀.Embeds E (j ∘ i₀) := hj.trans hi₀
  let a : U := i₃ (.inl none)
  let a' : U := i₃ (.inr ())
  have hN : ((hj.toElementaryEmbedding hF hE).elementaryRange : Set U) = Set.range j := by
    rw [ElementaryEmbedding.coe_elementaryRange, hj.coe_toElementaryEmbedding]
  refine ⟨U, inferInstance, hi.toElementaryEmbedding hF₀ hE,
    (hj.toElementaryEmbedding hF hE).elementaryRange, a, a', ?_⟩
  rw [hN, hi.coe_toElementaryEmbedding]
  have hφ₀ (x y : U) : ((line.colourSymb 0 0).formula₂ (.var (.inl 0)) (.var (.inr 0))).Realize
      (Sum.elim (fun _ : Fin 1 => x) fun _ : Fin 1 => y) ↔ E.comp x y ∧ E.col 0 x y = 0 :=
    hE.realize_colour _ _ _
  refine ⟨Set.range_comp_subset_range _ _, ?_, ?_, fun β γ φ c d hc hφ => ?_⟩
  · -- the point `a` has the distance `0` to `b 0`, up to rounding, and this divides over `M`
    refine ⟨1, (line.colourSymb 0 0).formula₂ (.var (.inl 0)) (.var (.inr 0)), fun _ => j (b 0),
      fun _ => ⟨b 0, rfl⟩, (hφ₀ _ _).2 ?_, U, inferInstance, .refl _ U, 2, fun n _ => j (b n),
      fun n => ?_, ?_⟩
    · have h : E₂.comp none (some (b 0)) := (hE₂.comp_none _).2 (F.comp_equiv.refl _)
      exact ⟨(h₂.comp _ _).2 h, (h₂.col 0 _ _ h).trans (hcol₂ 0 _ ⟨rfl, rfl⟩)⟩
    · have hb (m l : ℕ) : E.mv l (j (b m)) = j (b m) := by rw [← hj.mv, hmvb]
      have hbM' (m : ℕ) (p : List ℕ × (⇑(ElementaryEmbedding.refl line.lang U) ''
          Set.range (j ∘ i₀))) : ¬E.comp (j (b m)) (E.at (↑) p) := by
        obtain ⟨u, -, -, ⟨x, rfl⟩, rfl⟩ := p
        intro h
        change E.comp (j (b m)) (run E.mv u ((j ∘ i₀) x)) at h
        rw [← run_comm hi.mv u x] at h
        exact hbM m _ ((hj.comp _ _).1 h)
      exact hE.sameType_of_isolated hE (hb n) (hb 0) (hbM' n) (hbM' 0) (.refl _)
    · rintro s hs ⟨x, hx⟩
      obtain ⟨n, m, hnm, rfl⟩ := Finset.card_eq_two.1 hs
      have hx' (l : ℕ) (hl : l ∈ ({n, m} : Finset ℕ)) : E.comp (x 0) (j (b l)) :=
        ((hE.realize_colour _ _ _).1 (hx l hl)).1
      exact hnm (hbb ((hj.comp _ _).1 (E.comp_equiv.trans
        (E.comp_equiv.symm (hx' m (by simp))) (hx' n (by simp)))))
  · -- the point `a'` is isolated
    refine not_typeDivides_of_isolated hR hE (fun n => ?_) ?_ _
    · rw [← hi₃.mv, hmv₃]
    · rintro _ ⟨x, rfl⟩ u h
      rw [← run_comm hj.mv u x] at h
      exact Sum.inl_ne_inr ((hcomp₃ _ _).1 ((hi₃.comp _ _).1 h))
  · -- a formula that distinguishes `a` and `a'` has the independence property
    have hc' (y : β) : c y ∈ Set.range j := hN ▸ hc y
    choose c₀ hc₀ using hc'
    obtain rfl : j ∘ c₀ = c := funext hc₀
    obtain ⟨ψ, hψ, hφψ⟩ :=
      (line.hasQuantifierElimination_theory.isQFEquivalent φ).exists_representative
    let c₁ : β ⊕ γ → N := Sum.elim c₀ (i₀ ∘ d)
    -- the frame on `N` and the isolated point
    let f (o : Option N) : Option N ⊕ Unit := o.elim (.inr ()) fun x => .inl (some x)
    have hf : Function.Injective f := by
      rintro (_ | x) (_ | y) h
      · rfl
      · exact (Sum.inr_ne_inl h).elim
      · exact (Sum.inl_ne_inr h).elim
      · exact Sum.inl.inj h
    have h₃ : F.Embeds E₃ (Sum.inl ∘ some) := hE₃.trans hE₂.embeds
    have hfmv (n : ℕ) (o : Option N) : f (o.map (F.mv n)) = E₃.mv n (f o) := by
      cases o with
      | none => exact (hmv₃ n ()).symm
      | some x => exact h₃.mv n x
    have key := realize_iff_of_not_hasPattern (E' := E₃.comap f hf _ hfmv)
      (NormedField.exists_lt_norm ℝ) hE₂.embeds hE₂.mv_none
      ⟨Option.some_injective _, fun _ _ => rfl, h₃.comp, h₃.col⟩ (fun _ => rfl)
      (fun _ h => Sum.inl_ne_inr ((hcomp₃ _ _).1 h)) (B := Set.range i₀)
      (by rintro n _ ⟨x, rfl⟩; exact ⟨F₀.mv n x, hi₀.mv n x⟩)
      (by rintro _ ⟨x, rfl⟩ h; exact hbM 0 x ((hE₂.comp_none _).1 h)) hψ (c := c₁)
      (mt (hasIndependencePropertyOver_of_hasPattern hF₀ hi₀ hψ hφψ) hφ)
    have tr {D : line.Frame (Option N)} {g : Option N → U} (hg : D.Embeds E g)
        (hs : g ∘ some = j) :
        φ.Realize (Sum.elim (fun _ => g none) (Sum.elim (j ∘ c₀) ((j ∘ i₀) ∘ d))) ↔
          D.Realize ψ (Sum.elim (fun _ => none) (some ∘ c₁)) := by
      have hv : Sum.elim (fun _ : Fin 1 => g none) (Sum.elim (j ∘ c₀) ((j ∘ i₀) ∘ d)) =
          g ∘ Sum.elim (fun _ => none) (some ∘ c₁) := by
        rw [← hs]
        funext x
        rcases x with x | x | x <;> rfl
      have h : φ.Realize (g ∘ Sum.elim (fun _ => none) (some ∘ c₁)) ↔
          Formula.Realize ψ (g ∘ Sum.elim (fun _ => none) (some ∘ c₁)) := hφψ.realize_iff
      rw [hv, h, ← hE.frameRealize_iff, hg.realize_iff hψ]
    exact (tr h₂ rfl).trans (key.trans (tr (hi₃.trans (E₃.comap_embeds f hf _ hfmv)) rfl).symm)

/-! ### The answer to the question -/

/-- A formula `φ(x; y)` without parameters that has the independence property over a model of the
theory `T` has the independence property in `T`. -/
theorem HasIndependencePropertyOver.hasIndependenceProperty {L : Language.{0, 0}} {T : L.Theory}
    {M : Type} [L.Structure M] [Nonempty M] [M ⊨ T] {α β γ : Type} {φ : L.Formula (α ⊕ β)}
    {d : γ → M} (h : HasIndependencePropertyOver (φ.relabel (Sum.map id Sum.inl)) d) :
    T.HasIndependenceProperty φ := by
  intro n
  obtain ⟨V, _, e, b, hb⟩ := h n
  refine ⟨V, inferInstance, .map e ‹_›, (e.theory_model_iff T).1 ‹_›, b, fun I => ?_⟩
  obtain ⟨a, ha⟩ := hb I
  refine ⟨a, fun i => ?_⟩
  rw [← ha i, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, Sum.elim_comp_inl]

/-- **The theory of rounded distances on the line does not have dependent dividing.** -/
theorem not_hasDependentDividing : ¬ HasDependentDividing line.theory := by
  intro h
  obtain ⟨M, _, _, _⟩ := line.exists_infinite_model
  obtain ⟨U, _, i, N, a, a', hMN, ha, ha', hiff⟩ := exists_two_types.{0, 0, 0} M
  have : Nonempty U := ⟨a⟩
  have : U ⊨ line.theory := (i.theory_model_iff _).1 ‹_›
  obtain ⟨n, φ, c, hφ, hc, hac, hdiv⟩ := h U i.elementaryRange N hMN 1 (fun _ => a) ha
  refine ha' ⟨n, φ, c, hc, ?_, hdiv⟩
  have := hiff (Fin n) Empty (φ.relabel (Sum.map id Sum.inl)) c Empty.elim hc
    (mt HasIndependencePropertyOver.hasIndependenceProperty hφ)
  rw [Formula.realize_relabel, Formula.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_map,
    Function.comp_id, Function.comp_id, Sum.elim_comp_inl] at this
  exact this.1 hac

/-- **A simple theory without dependent dividing.** There is a complete theory that is simple and
does not have dependent dividing. -/
theorem exists_isSimple_not_hasDependentDividing :
    ∃ (L : Language.{0, 0}) (T : L.Theory),
      T.IsComplete ∧ T.IsSimple ∧ ¬ HasDependentDividing T :=
  ⟨line.lang, line.theory, line.isComplete_theory, line.isSimple_theory, not_hasDependentDividing⟩

/-- **Answer to Chernikov's question.** Not every NTP₂ theory has dependent dividing. -/
theorem not_forall_isNTP2_hasDependentDividing :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsNTP2 → HasDependentDividing T :=
  fun h =>
    let ⟨L, T, h₁, h₂, h₃⟩ := exists_isSimple_not_hasDependentDividing
    h₃ (h L T h₁ h₂.isNTP2)

/-! ### The theory is not supersimple -/

/-- **The theory of rounded distances on the line is not supersimple.** In a supersimple theory the
type of a finite tuple over a set `B` does not fork over some finite subset of `B`. But here there
are a model, a point `a` and a set `B` such that the type of `a` over `B` forks over every finite
subset `A` of `B`.

The functions map `a` to infinitely many points `b₀, b₁, …` that are fixed by all functions and lie
in different components, and `B` is the set of these points. Almost all of them are outside of `A`,
and those have the same type over `A`. If `bₙ` is one of them, then the formula which says that the
function of index `n` maps `x` to `bₙ` divides over `A`, because it maps `x` to only one point. -/
theorem exists_forall_finite_typeForks :
    ∃ (M : Type) (_ : line.lang.Structure M) (_ : Nonempty M) (_ : M ⊨ line.theory) (a : M)
      (B : Set M), ∀ A ⊆ B, A.Finite → line.lang.TypeForks (fun _ : Fin 1 => a) B A := by
  have hR : ¬line.conn := id
  -- isolated points, and a further point that the function of index `n` maps to the `n`-th of them
  obtain ⟨E₁, -, hmv₁, hcomp₁⟩ := exists_isolated hR (line.trivialFrame Empty) ℕ
  obtain ⟨E₂, hmv₂, hE₂, -⟩ := E₁.exists_addPoint (fun n => some (.inr n))
    (fun _ _ _ h h' => Sum.inr.inj (Option.some.inj (h.trans h'.symm))) (fun _ => False)
    (fun _ _ => False.elim) (fun h => (hR h).elim) 0 (fun _ _ => False) (fun _ _ => 0)
    (fun _ _ => False.elim) (fun _ _ _ => False.elim) fun _ _ _ _ _ _ => False.elim
  obtain ⟨M, _, _, _, E, i, hE, hi⟩ := E₂.exists_model_embeds
  let b (n : ℕ) : M := i (some (.inr n))
  have ha (n : ℕ) : E.mv n (i none) = b n := by rw [← hi.mv, hmv₂]; rfl
  have hb (n l : ℕ) : E.mv l (b n) = b n := by rw [← hi.mv, ← hE₂.mv, hmv₁]
  have hbb (n m : ℕ) : E.comp (b n) (b m) ↔ m = n := by
    rw [hi.comp, hE₂.comp, hcomp₁, Sum.inr.injEq]
  have hinj : Function.Injective b :=
    hi.injective.comp ((Option.some_injective _).comp Sum.inr_injective)
  refine ⟨M, inferInstance, inferInstance, inferInstance, i none, Set.range b, fun A hAB hA => ?_⟩
  -- all points `b n` with `n > m` are outside of `A`, and so they have the same type over `A`
  obtain ⟨m, hm⟩ := (hA.preimage hinj.injOn).bddAbove
  have hbA (n : ℕ) (p : List ℕ × (⇑(ElementaryEmbedding.refl line.lang M) '' A)) :
      ¬E.comp (b (m + 1 + n)) (E.at (↑) p) := by
    obtain ⟨u, _, x, hx, rfl⟩ := p
    obtain ⟨l, rfl⟩ := hAB hx
    have hl : l ≤ m := hm hx
    change ¬E.comp _ (run E.mv u (b l))
    rw [run_eq_self (hb l), hbb]
    omega
  refine ⟨1, ((line.moveSymb (m + 1)).apply₁ (.var (.inl 0))).equal (.var (.inr 0)),
    fun _ => b (m + 1), fun _ => ⟨_, rfl⟩, ?_, Formula.Divides.forks ⟨M, inferInstance, .refl _ M,
      2, fun n _ => b (m + 1 + n), fun n => hE.sameType_of_isolated hE (hb _) (hb _) (hbA n)
        (hbA 0) (.refl _), ?_⟩⟩
  · rw [Formula.realize_equal, hE.realize_move]
    exact ha _
  · rintro s hs ⟨x, hx⟩
    obtain ⟨n, n', hne, rfl⟩ := Finset.card_eq_two.1 hs
    have hx' (l : ℕ) (hl : l ∈ ({n, n'} : Finset ℕ)) : E.mv (m + 1) (x 0) = b (m + 1 + l) := by
      have := hx l hl
      rwa [Formula.realize_equal, hE.realize_move] at this
    have := hinj ((hx' n (by simp)).symm.trans (hx' n' (by simp)))
    omega

end P0042
