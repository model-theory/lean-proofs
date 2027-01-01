module

public import Formalized.Common.KimForking
public import Formalized.P0059.OnePoint
import Formalized.Common.Monster.Size
import Formalized.P0059.Stable

/-!
# The theory does not have stable Kim-forking over models

Let `𝕄` be a `κ`-saturated model of the theory of Problem P0059, for an uncountable cardinal `κ`,
let `M` be an elementary submodel with fewer than `κ` elements, and let `p` be an element of `M`.
We find three points `a`, `a'` and `b` that are not moved by any function:

* `b` is isolated from `M`, and `a'` is isolated from `M` and `b`;
* `a` lies in the component of `b` in the chart of `p`, at the same position, and it is isolated in
  all other charts.

The formula `θ(x; b, p)` which says that `x` and `b` lie in one component of the chart of `p` and
that the difference of their positions is rounded to `0` is true for `a`. It Kim-divides over `M`,
because the members of a Morley sequence lie in different components. So the type of `a` over
`M ∪ {b}` Kim-forks over `M`. The type of `a'` does not, since it is contained in a global type that
is invariant over `M`. But `a` and `a'` satisfy the same instances over `M ∪ {b}` of stable formulas
with parameters in `M` (`P0059.realize_iff_of_isStableAt`). So no stable formula witnesses that the
type of `a` Kim-forks (`P0059.exists_points`, `P0059.not_hasStableKimForkingIn`).
-/

@[expose] public section

universe w

namespace P0059

open Cardinal Rounded Rounding FirstOrder Language

variable {𝕄 : Type w} [(lang line).Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ theory] {F : Family line 𝕄}

/-- An embedding of families is elementary. -/
noncomputable def Family.Embeds.toElementaryEmbedding {N : Type w} [(lang line).Structure N]
    [Nonempty N] [N ⊨ theory] {E : Family line N} {i : 𝕄 → N} (h : F.Embeds E i) (hF : F.Fits)
    (hE : E.Fits) : 𝕄 ↪ₑ[lang line] N :=
  ⟨i, fun _ φ x => ((h.sameDiagram x).sameType hF hE φ).symm⟩

/-- **The types of tuples in a family that extends the model.** Every tuple `v` in the extension `E`
gives a global type. A formula belongs to this type if and only if an equivalent formula without
quantifiers is true in `E`. -/
theorem exists_globalType (hF : F.Fits) {E : Family line (Option 𝕄)} (hE : F.Embeds E some) :
    ∃ r : ∀ (k : ℕ), (Fin k → Option 𝕄) → (lang line).GlobalType 𝕄 (Fin k),
      (∀ (k : ℕ) (v : Fin k → Option 𝕄) {β : Type} (φ ψ : (lang line).Formula (Fin k ⊕ β)),
        ψ.IsQF → (φ ⇔[theory] ψ) → ∀ b : β → 𝕄,
          (r k v).Contains φ b ↔ E.Realize ψ (Sum.elim v (some ∘ b))) ∧
      (∀ (k : ℕ) (v : Fin k → Option 𝕄) (A : Set 𝕄),
        (∀ (n : ℕ) (c c' : Fin n → 𝕄), (lang line).SameTypeOver A c c' →
          E.SameDiagram E (Sum.elim v (some ∘ c)) (Sum.elim v (some ∘ c'))) →
            (r k v).IsInvariant A) ∧
      ∀ (k l : ℕ) (v : Fin k → Option 𝕄) (f : Fin l → Fin k) (A : Set 𝕄) (x : Fin k → 𝕄),
        (r k v).Realizes A x → (r l (v ∘ f)).Realizes A (x ∘ f) := by
  obtain ⟨N, _, _, _, D, i, hD, hi⟩ := E.exists_model_embeds
  let e : 𝕄 ↪ₑ[lang line] N := (hi.trans hE).toElementaryEmbedding hF hD
  have he : ⇑e = i ∘ some := rfl
  refine ⟨fun _ v => .ofElementaryEmbedding e (i ∘ v), fun _ v {β} φ ψ hψ hφψ b => ?_,
    fun _ v A hA n φ c c' hcc' => ?_, fun k l v f A x hx φ hφ => ?_⟩
  · have h₁ : φ.Realize (Sum.elim (i ∘ v) (e ∘ b)) ↔ ψ.Realize (Sum.elim (i ∘ v) (e ∘ b)) :=
      hφψ.realize_iff
    rw [GlobalType.contains_ofElementaryEmbedding, h₁, ← hD.familyRealize_iff,
      ← hi.realize_iff hψ, Sum.comp_elim, he]
    rfl
  · rw [GlobalType.contains_ofElementaryEmbedding, GlobalType.contains_ofElementaryEmbedding]
    have := ((hi.sameDiagram _).symm.trans ((hA n c c' hcc').trans (hi.sameDiagram _))).sameType
      hD hD φ
    rwa [Sum.comp_elim, Sum.comp_elim] at this
  · rw [GlobalType.contains_ofElementaryEmbedding] at hφ
    have := hx (φ.relabel (Sum.map f id)) (by
      rw [GlobalType.contains_ofElementaryEmbedding, Formula.realize_relabel, Sum.elim_comp_map]
      exact hφ)
    rwa [Formula.realize_relabel, Sum.elim_comp_map] at this

/-- The formula `θ(x; y, z)` which says that `x` and `y` lie in one component of the chart of `z`
and that the difference of their positions is rounded to `0`. -/
noncomputable def near : (lang line).Formula (Fin 1 ⊕ Fin 2) :=
  Family.colourFormula 0 (0 : ℤ) (Term.var (.inr 1)) (Term.var (.inl 0)) (Term.var (.inr 0))

/-- **Stable formulas do not see Kim-forking.** Let `𝕄` be a `κ`-saturated model of the theory, for
an uncountable cardinal `κ`. For every elementary submodel `M` with fewer than `κ` elements there
are elements `a`, `a'` and `b` of `𝕄`, written as tuples of length one, with the following
properties.

* The type of `a` over `M ∪ {b}` Kim-forks over `M`.
* The type of `a'` over `M ∪ {b}` does not Kim-fork over `M`.
* If `φ(x; y, c)` is a stable formula with parameters `c` from `M`, and `d` is a tuple from
  `M ∪ {b}`, then `φ(a; d, c)` is true if and only if `φ(a'; d, c)` is true. -/
theorem exists_points {κ : Cardinal.{w}} (h𝕄 : (lang line).IsSaturated κ 𝕄) (hκ : ℵ₀ < κ)
    (M : (lang line).ElementarySubstructure 𝕄) (hM : #M < κ) :
    ∃ a a' b : Fin 1 → 𝕄, (lang line).TypeKimForks a (M ∪ Set.range b) M ∧
      ¬(lang line).TypeKimForks a' (M ∪ Set.range b) M ∧
      ∀ (n l : ℕ) (φ : (lang line).Formula (Fin 1 ⊕ (Fin n ⊕ Fin l))) (d : Fin n → 𝕄)
        (c : Fin l → 𝕄), (∀ i, d i ∈ (M ∪ Set.range b : Set 𝕄)) → (∀ i, c i ∈ M) →
          φ.IsStableAt c → (φ.Realize (Sum.elim a (Sum.elim d c)) ↔
            φ.Realize (Sum.elim a' (Sum.elim d c))) := by
  obtain ⟨F, hF⟩ := isFamily_of_model 𝕄
  have hMcl : F.Closed (M : Set 𝕄) := fun n u hu => by
    have := M.toSubstructure.fun_mem (moveSymb line n) (fun _ => u) fun _ => hu
    rwa [hF.funMap_move] at this
  obtain ⟨p, hp⟩ : (M : Set 𝕄).Nonempty := Set.nonempty_coe_sort.1 (inferInstanceAs (Nonempty M))
  -- the global types of an isolated point, and of a pair that consists of this point and `p`
  have hiso := F.isOnePoint_isoFrame p
  have h₀ := Family.withPoint_embeds hiso
  obtain ⟨r, hr, hinv, hcomp⟩ := exists_globalType hF h₀
  let p₀ := r 1 fun _ => none
  let q₀ := r 2 ![none, some p]
  have hfree (n : ℕ) (c c' : Fin n → 𝕄) (hcc' : (lang line).SameTypeOver (M : Set 𝕄) c c') :
      (F.withPoint p (F.isoFrame p) (F.pointMove_eq hiso)).SameDiagram
        (F.withPoint p (F.isoFrame p) (F.pointMove_eq hiso))
        (Sum.elim (fun _ : Fin 1 => none) (some ∘ Sum.elim (fun _ : Fin 1 => p) c))
        (Sum.elim (fun _ : Fin 1 => none) (some ∘ Sum.elim (fun _ : Fin 1 => p) c')) := by
    refine (Family.withPoint_isFree hiso _).sameDiagram (Family.withPoint_isFree hiso _) ?_
    have h₁ : (lang line).SameType (Sum.elim (fun _ : Fin 1 => p) c)
        (Sum.elim (fun _ : Fin 1 => p) c') := by
      have := SameType.comp hcc' (Sum.elim (fun _ : Fin 1 => .inr ⟨p, hp⟩) Sum.inl)
      rwa [Sum.comp_elim, Sum.comp_elim, Sum.elim_comp_inl, Sum.elim_comp_inl] at this
    exact (h₀.sameDiagram _).symm.trans ((hF.sameDiagram hF h₁).trans (h₀.sameDiagram _))
  have hp₀ : p₀.IsInvariant M := hinv _ _ _ fun n c c' hcc' => by
    have := (hfree n c c' hcc').comp_right (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
    convert this using 1 <;> (funext x; rcases x with x | x <;> rfl)
  have hq₀ : q₀.IsInvariant M := hinv _ _ _ fun n c c' hcc' => by
    have := (hfree n c c' hcc').comp_right
      (Sum.elim ![.inl 0, .inr (.inl 0)] (Sum.inr ∘ Sum.inr))
    convert this using 1 <;>
      (funext x; rcases x with x | x <;> [(fin_cases x <;> rfl); rfl])
  -- a Morley sequence of the second type; the second entry of each member is `p`
  obtain ⟨s, hs⟩ := q₀.exists_isMorleySequence h𝕄 hκ hM
  have hM₀ : q₀.Realizes M (s 0) := (hs 0).mono Set.subset_union_left
  have hsp (i : ℕ) : s i 1 = p := by
    let χ : (lang line).Formula (Fin 2 ⊕ Unit) := (Term.var (.inl 1)).equal (Term.var (.inr ()))
    have h₁ : q₀.Contains χ fun _ => p := by
      refine (hr 2 _ χ χ (BoundedFormula.IsAtomic.equal _ _).isQF (Theory.Iff.refl _) _).2 ?_
      let _ := (F.withPoint p (F.isoFrame p) (F.pointMove_eq hiso)).toStructure
      exact (Formula.realize_equal ..).2 rfl
    have := ((hs i).realize_iff χ (fun _ => p) fun _ => .inl hp).1 h₁
    exact (Formula.realize_equal ..).1 this
  let b : Fin 1 → 𝕄 := s 0 ∘ ![0]
  let a' : Fin 1 → 𝕄 := s 1 ∘ ![0]
  have hb : p₀.Realizes M b := by
    have := hcomp 2 1 _ ![0] _ _ hM₀
    rwa [show (![none, some p] ∘ ![0] : Fin 1 → Option 𝕄) = fun _ => none from
      funext fun x => by fin_cases x; rfl] at this
  have ha' : p₀.Realizes (M ∪ Set.range b) a' := by
    have hsub : (M ∪ Set.range b : Set 𝕄) ⊆ M ∪ {x | ∃ j < 1, ∃ k, x = s j k} :=
      Set.union_subset_union_right _ (by rintro _ ⟨k, rfl⟩; exact ⟨0, one_pos, _, rfl⟩)
    have := hcomp 2 1 _ ![0] _ _ ((hs 1).mono hsub)
    rwa [show (![none, some p] ∘ ![0] : Fin 1 → Option 𝕄) = fun _ => none from
      funext fun x => by fin_cases x; rfl] at this
  -- a realization of the first type over a set is isolated from this set in the chart of `p`
  have far {A : Set 𝕄} {x : Fin 1 → 𝕄} (hx : p₀.Realizes A x) (hpA : p ∈ A) {u : 𝕄} (hu : u ∈ A) :
      ¬(F.chart p).comp (x 0) u := by
    intro hxu
    let χ : (lang line).Formula (Fin 1 ⊕ Fin 2) := Family.colourFormula 0
      ((F.chart p).col 0 (x 0) u) (Term.var (.inr 0)) (Term.var (.inl 0)) (Term.var (.inr 1))
    have hχ : χ.IsQF := (Family.isAtomic_colourFormula _ _ _ _ _).isQF
    have h₁ := (hx.realize_iff χ ![p, u] fun i => by fin_cases i <;> assumption).2
      ((hF.realize_colour _ _ _ _).2 ⟨hxu, rfl⟩)
    rw [hr 1 _ χ χ hχ (Theory.Iff.refl _)] at h₁
    let _ := (F.withPoint p (F.isoFrame p) (F.pointMove_eq hiso)).toStructure
    have h₂ := ((Family.fits_toStructure _).realize_colour _ _ _ _).1 h₁
    have h₃ : ((F.withPoint p (F.isoFrame p) (F.pointMove_eq hiso)).chart (some p)).comp none
      (some u) := h₂.1
    rw [Family.withPoint_chart_self] at h₃
    exact (hiso.comp_none u).1 h₃
  -- the type of a point with the position of `b`, and its realization `a`
  obtain ⟨D₁, h₁, hcol⟩ := (F.chart p).exists_isOnePoint (Q := (F.chart p).comp (b 0))
    (fun x y hx => ⟨(F.chart p).comp_equiv.trans ((F.chart p).comp_equiv.symm hx),
      (F.chart p).comp_equiv.trans hx⟩)
    (fun h => h.elim) ((F.chart p).pos (b 0)) (fun _ u => u = b 0) (fun _ _ => 0)
    (by rintro k _ rfl -; simp [(rad_pos k).le])
  obtain ⟨r₁, hr₁, -⟩ := exists_globalType hF (Family.withPoint_embeds h₁)
  let p₁ := r₁ 1 fun _ => none
  have hsmall : #(M ∪ Set.range b : Set 𝕄) < κ := (mk_union_le _ _).trans_lt
    (add_lt_of_lt hκ.le hM ((Set.countable_range b).le_aleph0.trans_lt hκ))
  obtain ⟨a, ha⟩ := p₁.exists_realizes h𝕄 hκ.le (lift_mk_lt_of_finite hκ.le) hsmall
  refine ⟨a, a', b, ?_, ?_, fun n l φ d c hd hc hφ => ?_⟩
  · -- the formula `θ(x; b, p)` is true for `a`
    have hθ : near.Realize (Sum.elim a (s 0)) := by
      have hmem (i : Fin 2) : s 0 i ∈ (M ∪ Set.range b : Set 𝕄) := by
        fin_cases i
        · exact .inr ⟨0, rfl⟩
        · exact .inl ((hsp 0).symm ▸ hp)
      refine (ha.realize_iff near (s 0) hmem).1 ((hr₁ 1 _ near near
        (Family.isAtomic_colourFormula _ _ _ _ _).isQF (Theory.Iff.refl _) _).2 ?_)
      let _ := (F.withPoint p D₁ (F.pointMove_eq h₁)).toStructure
      refine ((Family.fits_toStructure _).realize_colour _ _ _ _).2 ?_
      change ((F.withPoint p D₁ (F.pointMove_eq h₁)).chart (some (s 0 1))).comp none
        (some (s 0 0)) ∧ ((F.withPoint p D₁ (F.pointMove_eq h₁)).chart (some (s 0 1))).col 0 none
          (some (s 0 0)) = 0
      rw [hsp, Family.withPoint_chart_self]
      exact ⟨(h₁.comp_none _).2 ((F.chart p).comp_equiv.refl _), hcol 0 _ rfl⟩
    -- and it Kim-divides over `M`
    have hdiv : near.KimDivides (s 0) (M : Set 𝕄) := by
      refine ⟨q₀, hq₀, hM₀, s, hs, ?_⟩
      rintro ⟨x, hx⟩
      have hx' (i : ℕ) : (F.chart p).comp (x 0) (s i 0) := by
        have := ((hF.realize_colour _ _ _ _).1 (hx i)).1
        change (F.chart (s i 1)).comp (x 0) (s i 0) at this
        rwa [hsp] at this
      exact far ha' (.inl hp) (.inr ⟨0, rfl⟩)
        ((F.chart p).comp_equiv.trans ((F.chart p).comp_equiv.symm (hx' 1)) (hx' 0))
    refine hdiv.kimForks.typeKimForks (fun i => ?_) hθ
    fin_cases i
    · exact .inr ⟨0, rfl⟩
    · exact .inl ((hsp 0).symm ▸ hp)
  · -- the type of `a'` is contained in an invariant type
    rintro ⟨n, φ, d, hd, hφ, hfork⟩
    exact hp₀.not_kimForks h𝕄 hκ ((ha'.realize_iff φ d hd).2 hφ) hfork
  · -- a stable formula belongs to both types or to neither
    obtain ⟨ψ, hψ, hφψ⟩ :=
      (hasQuantifierElimination_theory.isQFEquivalent φ).exists_representative
    have hdc (i : Fin n ⊕ Fin l) : Sum.elim d c i ∈ (M ∪ Set.range b : Set 𝕄) := by
      rcases i with i | i
      exacts [hd i, .inl (hc i)]
    rw [← ha.realize_iff φ _ hdc, ← ha'.realize_iff φ _ hdc, hr₁ 1 _ φ ψ hψ hφψ,
      hr 1 _ φ ψ hψ hφψ]
    exact realize_iff_of_isStableAt h𝕄 hκ hF hMcl hp h₁ hiso (fun u hu => far hb hp hu) hψ hφψ hφ hc

/-- **No monster model of the theory has stable Kim-forking over models.** It is enough that the
model is `κ`-saturated. -/
theorem not_hasStableKimForkingIn {κ : Cardinal.{w}} (hκ : ℵ₀ < κ)
    (h𝕄 : (lang line).IsSaturated κ 𝕄) : ¬(lang line).HasStableKimForkingIn 𝕄 κ := by
  intro h
  -- an elementary submodel with at most countably many elements
  have hL : lift.{w} (lang line).card < lift.{0} κ :=
    (lift_le_aleph0.2 (mk_le_aleph0 (α := (lang line).Symbols))).trans_lt (by rwa [lift_id'.{0, w}])
  obtain ⟨M, -, hM⟩ := h𝕄.exists_elementarySubstructure hκ hL (A := (∅ : Set 𝕄))
    (by simpa using aleph0_pos.trans hκ)
  obtain ⟨a, a', b, ha, ha', hst⟩ := exists_points h𝕄 hκ M hM
  have hsmall : #(M ∪ Set.range b : Set 𝕄) < κ := (mk_union_le _ _).trans_lt
    (add_lt_of_lt hκ.le hM ((Set.countable_range b).le_aleph0.trans_lt hκ))
  obtain ⟨n, l, φ, d, c, hd, hc, hφ, had, hfork⟩ := h M _ Set.subset_union_left hsmall 1 a ha
  refine ha' (hfork.typeKimForks (fun i => ?_) ((hst n l φ d c hd hc hφ).1 had))
  rcases i with i | i
  exacts [hd i, .inl (hc i)]

end P0059
