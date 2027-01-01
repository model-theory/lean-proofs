module

public import Formalized.Common.KimForking
public import Formalized.P0059.OnePoint
public import Formalized.P0059.Stack
import Formalized.Common.Rounded.NIP
import Formalized.P0059.Copies
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Stable formulas do not see components

Let `M` be a small closed set in a saturated model `𝕄` of the theory of Problem P0059, and let `p`
be a point of `M`. We compare two kinds of new points that are not moved by any function: points
that are isolated in all charts, and points that lie in a component of the chart of `p` without
points of `M`, and are isolated in all other charts. The result is that a stable formula
`φ(x; y, c)` with parameters `c` from `M` does not distinguish them
(`P0059.realize_iff_of_isStableAt`).

* If `φ(x; d, c)` depended on the colours of the new point in the chart of `p`, for one position of
  this point, then there would be copies `dⱼ` of `d` over `M` and points `aᵣ` such that
  `φ(aᵣ; dⱼ, c)` is true if and only if `r < j`. So `φ(x; y, c)` would not be stable
  (`P0059.realize_imp_of_isStableAt`).
* So the truth value of `φ(x; d, c)` is a locally constant function of the position, and hence it is
  constant.
* If the new point is far away from all points that occur in the formula, then it looks like an
  isolated point.

The proof for one frame instead of a family is in `Formalized.Common.Rounded.NIP`.
-/

@[expose] public noncomputable section

universe w

namespace P0059

open Cardinal Rounded Rounding FirstOrder Language Filter Topology

/-! ### Positions in a stack without a shift -/

section Stack

variable {N : Type*} {F : Family line N} {S : Set N} {D : Family line (Stack S)}

/-- In a stack without a shift, the differences of the positions are those of `F`. -/
theorem IsStack.pos_sub (hD : IsStack F 0 D) {p : N} (hp : p ∈ S) {z w : Stack S} (hz : z.base ∉ S)
    (hw : w.base ∉ S) (h : (F.chart p).comp z.base w.base) (j : ℕ) :
    (D.chart (layer S j p)).pos w - (D.chart (layer S j p)).pos z =
      (F.chart p).pos w.base - (F.chart p).pos z.base := by
  have hlayer (z : Stack S) : layer S z.idx z.base = z := by
    refine Stack.ext rfl ?_
    by_cases hz : z.base ∈ S
    · rw [z.idx_eq hz]
      exact ite_eq_left hz
    · exact layer_idx _ hz
  have hp' (i : ℕ) : layer S i p = layer S j p := layer_eq _ _ hp
  -- two points of different copies
  have key {z w : Stack S} (hz : z.base ∉ S) (hw : w.base ∉ S)
      (h : (F.chart p).comp z.base w.base) (hzw : z.idx < w.idx) :
      (D.chart (layer S j p)).pos w - (D.chart (layer S j p)).pos z =
        (F.chart p).pos w.base - (F.chart p).pos z.base := by
    have hc := (hD.comp_iff p hp j z w).2 h
    refine eq_of_forall_norm_sub_le (C := 3 / 2)
      (fun k => (D.chart (layer S j p)).err_three k hc) fun k => ?_
    have := hD.col_eq p hp _ hz _ hw z.idx j w.idx k hzw h
    rw [hlayer, hlayer, mul_zero, ite_self, add_zero] at this
    rw [this]
    exact (norm_sub_roundUp_le k _).trans (by linarith [rad_pos k])
  rcases lt_trichotomy z.idx w.idx with hzw | hzw | hzw
  · exact key hz hw h hzw
  · have := ((hD.embeds z.idx).chart p).pos_sub h
    rwa [hlayer, hzw, hlayer, hp'] at this
  · have := key hw hz ((F.chart p).comp_equiv.symm h) hzw
    linarith

end Stack

/-! ### Comparing new points -/

section Compare

variable {N N₁ : Type*} {F : Family line N} {F₁ : Family line N₁} {i : N → N₁}

/-- An embedding extends to the new points if the new points have the same component and the same
colours. -/
theorem isOnePoint_embeds {C : line.Frame N} {C₁ : line.Frame N₁} (hi : C.Embeds C₁ i)
    {Q : N → Prop} {Q₁ : N₁ → Prop} {q q₁ : ℝ} {D : line.Frame (Option N)}
    {D₁ : line.Frame (Option N₁)} (h : C.IsOnePoint Q q D) (h₁ : C₁.IsOnePoint Q₁ q₁ D₁)
    (hQ : ∀ x, Q₁ (i x) ↔ Q x)
    (hcol : ∀ k x, Q x → D₁.col k none (some (i x)) = D.col k none (some x)) :
    D.Embeds D₁ (Option.map i) where
  injective := Option.map_injective hi.injective
  mv n x := by
    rcases x with _ | x
    · rw [h.mv_none, Option.map_none, h₁.mv_none]
    · rw [← h.embeds.mv, Option.map_some, Option.map_some, ← h₁.embeds.mv, hi.mv]
  comp x y := by
    rcases x with _ | x <;> rcases y with _ | y
    · exact iff_of_true (D₁.comp_equiv.refl _) (D.comp_equiv.refl _)
    · rw [Option.map_none, Option.map_some, h₁.comp_none, h.comp_none, hQ]
    · rw [Option.map_none, Option.map_some,
        show D₁.comp (some (i x)) none ↔ D₁.comp none (some (i x)) from
          ⟨D₁.comp_equiv.symm, D₁.comp_equiv.symm⟩,
        show D.comp (some x) none ↔ D.comp none (some x) from
          ⟨D.comp_equiv.symm, D.comp_equiv.symm⟩, h₁.comp_none, h.comp_none, hQ]
    · rw [Option.map_some, Option.map_some, h₁.embeds.comp, h.embeds.comp, hi.comp]
  col k x y hxy := by
    rcases x with _ | x <;> rcases y with _ | y
    · rw [D₁.col_self, D.col_self]
    · exact hcol k y ((h.comp_none y).1 hxy)
    · have hxy' := D.comp_equiv.symm hxy
      have hQx := (h.comp_none x).1 hxy'
      rw [Option.map_none, Option.map_some, D.col_symm k _ _ hxy', ← hcol k x hQx]
      exact D₁.col_symm k _ _ ((h₁.comp_none _).2 ((hQ x).2 hQx))
    · rw [h.embeds.comp] at hxy
      rw [Option.map_some, Option.map_some, h₁.embeds.col k _ _ ((hi.comp x y).2 hxy),
        h.embeds.col k _ _ hxy, hi.col k _ _ hxy]

/-- The same for families with a new point. -/
theorem Family.Embeds.withPoint (hi : F.Embeds F₁ i) {p : N} {D : line.Frame (Option N)}
    {D₁ : line.Frame (Option N₁)} (hD : D.mv = F.pointMove) (hD₁ : D₁.mv = F₁.pointMove)
    (h : D.Embeds D₁ (Option.map i)) :
    (F.withPoint p D hD).Embeds (F₁.withPoint (i p) D₁ hD₁) (Option.map i) := .of_chart fun r => by
  rcases r with _ | r
  · refine ⟨Option.map_injective hi.injective, fun n x => ?_, fun x y => ?_, fun _ _ _ _ => rfl⟩
    · change Option.map i (Option.map (F.mv n) x) = Option.map (F₁.mv n) (Option.map i x)
      rw [Option.map_map, Option.map_map]
      exact congrArg (Option.map · x) (funext fun x => hi.mv n x)
    · exact (withPoint_chart_none hD₁).trans
        ((Option.map_injective hi.injective).eq_iff.trans (withPoint_chart_none hD).symm)
  · rw [Option.map_some]
    by_cases hr : r = p
    · subst hr
      rw [withPoint_chart_self, withPoint_chart_self]
      exact h
    · rw [withPoint_chart_of_ne _ hr, withPoint_chart_of_ne _ (hi.injective.ne hr)]
      exact isOnePoint_embeds (hi.chart r) (F.isOnePoint_isoFrame r) (F₁.isOnePoint_isoFrame (i r))
        (fun _ => Iff.rfl) fun _ _ h => h.elim

/-- Every pair of points looks like itself. -/
theorem samePair_refl (C : line.Frame N) (K : ℕ) (H : ℝ) (x y : N) : C.SamePair C K H x y x y := by
  by_cases h : C.comp x y
  · exact .inl ⟨h, h, fun _ _ => rfl⟩
  · exact .inr ⟨fun h' => (h h').elim, fun h' => (h h').elim⟩

/-- Two new points look the same if they look the same in the chart of `p`. -/
theorem Family.withPoint_sameView {p : N} {Q Q' : N → Prop} {q q' : ℝ}
    {D D' : line.Frame (Option N)} (h : (F.chart p).IsOnePoint Q q D)
    (h' : (F.chart p).IsOnePoint Q' q' D') {ι β : Type*} {c : β → N}
    {Θ : Finset (List ℕ × (ι ⊕ β))} {K : ℕ} {H : ℝ}
    (hΘ : ∀ u y, (u, Sum.inr y) ∈ Θ →
      D.SamePair D' K H none (some (F.at c (u, y))) none (some (F.at c (u, y)))) :
    (F.withPoint p D (F.pointMove_eq h)).SameView (F.withPoint p D' (F.pointMove_eq h')) Θ K H
      (Sum.elim (fun _ => none) (some ∘ c)) (Sum.elim (fun _ => none) (some ∘ c)) where
  eq_iff _ _ _ _ := Iff.rfl
  pair := by
    set E := F.withPoint p D (F.pointMove_eq h)
    set E' := F.withPoint p D' (F.pointMove_eq h')
    have hE (u : List ℕ) (i : ι) :
        E.at (Sum.elim (fun _ : ι => none) (some ∘ c)) (u, .inl i) = none :=
      run_eq_self (withPoint_mv_none _) u
    have hE₁ (u : List ℕ) (y : β) : E.at (Sum.elim (fun _ : ι => none) (some ∘ c)) (u, .inr y) =
        some (F.at c (u, y)) := (withPoint_embeds h).at_comp c (u, y)
    have hE' (u : List ℕ) (i : ι) :
        E'.at (Sum.elim (fun _ : ι => none) (some ∘ c)) (u, .inl i) = none :=
      run_eq_self (withPoint_mv_none _) u
    have hE₁' (u : List ℕ) (y : β) : E'.at (Sum.elim (fun _ : ι => none) (some ∘ c)) (u, .inr y) =
        some (F.at c (u, y)) := (withPoint_embeds h').at_comp c (u, y)
    rintro ⟨w, j | z⟩ hr x hx y hy
    · rw [hE, hE']
      exact samePair_refl (E.chart none) K H _ _
    · rw [hE₁, hE₁']
      by_cases hp : F.at c (w, z) = p
      · rw [hp, withPoint_chart_self, withPoint_chart_self]
        obtain ⟨u, i | x⟩ := x <;> obtain ⟨u', i' | y⟩ := y
        · rw [hE, hE, hE', hE']
          exact .inl ⟨D.comp_equiv.refl _, D'.comp_equiv.refl _, fun k _ => by
            rw [D.col_self, D'.col_self]⟩
        · rw [hE, hE₁, hE', hE₁']
          exact hΘ u' y hy
        · rw [hE, hE₁, hE', hE₁']
          exact (hΘ u x hx).swap
        · rw [hE₁, hE₁, hE₁', hE₁']
          by_cases hc : (F.chart p).comp (F.at c (u, x)) (F.at c (u', y))
          · refine .inl ⟨(h.embeds.comp _ _).2 hc, (h'.embeds.comp _ _).2 hc, fun k _ => ?_⟩
            rw [h.embeds.col k _ _ hc, h'.embeds.col k _ _ hc]
          · exact .inr ⟨fun h₁ => (hc ((h.embeds.comp _ _).1 h₁)).elim,
              fun h₁ => (hc ((h'.embeds.comp _ _).1 h₁)).elim⟩
      · rw [withPoint_chart_of_ne _ hp, withPoint_chart_of_ne _ hp]
        exact samePair_refl _ K H _ _

end Compare

/-! ### Stable formulas -/

section Models

variable {𝕄 : Type w} [(lang line).Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ theory] {F : Family line 𝕄}
  {κ : Cardinal.{w}} {M : Set 𝕄} {p : 𝕄} {Q : 𝕄 → Prop} {q q' : ℝ}
  {D D' : line.Frame (Option 𝕄)} {n l : ℕ} {φ ψ : (lang line).Formula (Fin 1 ⊕ (Fin n ⊕ Fin l))}
  {d : Fin n → 𝕄} {c : Fin l → 𝕄}

/-- **The truth of a stable formula does not depend on the colours.** Let two new points have the
same position in the same component of the chart of `p`. This component contains no point of the
closed set `M`. If the stable formula `φ(x; d, c)`, with `c` from `M`, is true for the first new
point, then it is true for the second one. -/
theorem realize_imp_of_isStableAt (h𝕄 : (lang line).IsSaturated κ 𝕄) (hκ : ℵ₀ < κ) (hF : F.Fits)
    (hM : F.Closed M) (hp : p ∈ M) (h : (F.chart p).IsOnePoint Q q D)
    (h' : (F.chart p).IsOnePoint Q q D') (hQ : ∀ u ∈ M, ¬Q u) (hψ : ψ.IsQF) (hφψ : φ ⇔[theory] ψ)
    (hφ : φ.IsStableAt c) (hc : ∀ i, c i ∈ M)
    (ht : (F.withPoint p D (F.pointMove_eq h)).Realize ψ
      (Sum.elim (fun _ => none) (some ∘ Sum.elim d c))) :
    (F.withPoint p D' (F.pointMove_eq h')).Realize ψ
      (Sum.elim (fun _ => none) (some ∘ Sum.elim d c)) := by
  classical
  by_contra ht'
  -- the stack of copies of `𝕄` over `M`, without a shift
  obtain ⟨D₀, hD₀⟩ := exists_isStack F hM 0
  have : Nonempty (Stack M) := ⟨layer M 0 (Classical.arbitrary 𝕄)⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, ∀ z : Stack M, Q z.base →
      (D₀.chart (layer M 0 p)).pos z = (F.chart p).pos z.base + t₀ := by
    by_cases hne : ∃ u, Q u
    · obtain ⟨u, hu⟩ := hne
      refine ⟨(D₀.chart (layer M 0 p)).pos (layer M 0 u) - (F.chart p).pos u, fun z hz => ?_⟩
      have := hD₀.pos_sub hp (z := layer M 0 u) (w := z) (fun hu' => hQ u hu' hu)
        (fun hz' => hQ _ hz' hz) ((h.iff_comp u z.base hu).1 hz) 0
      rw [layer_base] at this
      linarith
    · exact ⟨0, fun z hz => (hne ⟨_, hz⟩).elim⟩
  have hQ₀ (z w : Stack M) (hz : Q z.base) :
      Q w.base ↔ (D₀.chart (layer M 0 p)).comp z w := by
    rw [hD₀.comp_iff p hp 0]
    exact h.iff_comp _ _ hz
  -- for every set `J` of copies a new point that has the colours of `D` exactly for these copies
  have hG (J : Set ℕ) := (D₀.chart (layer M 0 p)).exists_isOnePoint (Q := fun z => Q z.base) hQ₀
    False.elim (q + t₀) (fun _ _ => True)
    (fun k z => if z.idx ∈ J then D.col k none (some z.base) else D'.col k none (some z.base))
    fun k z _ hz => by
      rw [ht₀ z hz, add_sub_add_right_eq_sub]
      split_ifs
      · exact h.norm_le k hz
      · exact h'.norm_le k hz
  choose G hG hcol using hG
  let W (J : Set ℕ) := D₀.withPoint (layer M 0 p) (G J) (D₀.pointMove_eq (hG J))
  have hW (J : Set ℕ) (j : ℕ) : (W J).Realize ψ (Sum.elim (fun _ => none)
      (some ∘ layer M j ∘ Sum.elim d c)) ↔ j ∈ J := by
    have hv : (Sum.elim (fun _ => none) (some ∘ layer M j ∘ Sum.elim d c) :
        Fin 1 ⊕ (Fin n ⊕ Fin l) → Option (Stack M)) =
          Option.map (layer M j) ∘ Sum.elim (fun _ => none) (some ∘ Sum.elim d c) := by
      funext x
      rcases x with x | x <;> rfl
    have hp' : layer M 0 p = layer M j p := layer_eq _ _ hp
    have hG' := hG J
    have hcol' := hcol J
    rw [hv]
    by_cases hj : j ∈ J
    · refine iff_of_true ?_ hj
      have he : D.Embeds (G J) (Option.map (layer M j)) := by
        have hj' := (hD₀.embeds j).chart p
        rw [← hp'] at hj'
        refine isOnePoint_embeds hj' h (hG J) (fun _ => Iff.rfl) fun k x hx => ?_
        rw [hcol J k _ trivial, layer_idx j fun hx' => hQ x hx' hx, ite_eq_left hj]
        rfl
      have := (hD₀.embeds j).withPoint (p := p) (F.pointMove_eq h)
        (D₁ := G J) (D₀.pointMove_eq (hG J)) he
      simp only [← hp'] at this
      exact (this.realize_iff hψ _).2 ht
    · refine iff_of_false ?_ hj
      have he : D'.Embeds (G J) (Option.map (layer M j)) := by
        have hj' := (hD₀.embeds j).chart p
        rw [← hp'] at hj'
        refine isOnePoint_embeds hj' h' (hG J) (fun _ => Iff.rfl) fun k x hx => ?_
        rw [hcol J k _ trivial, layer_idx j fun hx' => hQ x hx' hx, ite_eq_right hj]
        rfl
      have := (hD₀.embeds j).withPoint (p := p) (F.pointMove_eq h')
        (D₁ := G J) (D₀.pointMove_eq (hG J)) he
      simp only [← hp'] at this
      exact fun h₁ => ht' ((this.realize_iff hψ _).1 h₁)
  -- the copies of `d` in `𝕄`
  obtain ⟨V₀, _, _, _, E₀, i₀, hE₀, hi₀⟩ := D₀.exists_model_embeds
  let T : Fin l ⊕ ℕ × Fin n → Stack M := Sum.elim (layer M 0 ∘ c) fun x => layer M x.1 (d x.2)
  have hc₀ : (lang line).SameType (i₀ ∘ layer M 0 ∘ c) c :=
    (((hi₀.trans (hD₀.embeds 0)).sameDiagram c).sameType hF hE₀).symm
  obtain ⟨d', hd'⟩ := h𝕄.exists_sameType_sumElim hκ.le (lift_mk_lt_of_finite hκ.le)
    (lift_mk_lt_of_countable hκ) hc₀ fun x : ℕ × Fin n => i₀ (layer M x.1 (d x.2))
  have hT : (lang line).SameType (i₀ ∘ T) (Sum.elim c d') := by
    rwa [show i₀ ∘ T = Sum.elim (i₀ ∘ layer M 0 ∘ c) fun x => i₀ (layer M x.1 (d x.2)) from
      Sum.comp_elim ..]
  -- the new points in `𝕄`
  have key (r : ℕ) : ∃ a : Fin 1 → 𝕄, ∀ j,
      φ.Realize (Sum.elim a (Sum.elim (fun k => d' (j, k)) c)) ↔ r < j := by
    obtain ⟨V, _, _, _, E, i, hE, hi⟩ := (W (Set.Ioi r)).exists_model_embeds
    have h₁ : (lang line).SameType (i ∘ some ∘ T) (Sum.elim c d') :=
      (((hi.trans (Family.withPoint_embeds (hG _))).sameDiagram T).symm.trans
        (hi₀.sameDiagram T)).sameType hE hE₀ |>.trans hT
    obtain ⟨a, ha⟩ := h𝕄.exists_sameType_sumElim hκ.le
      (lift_mk_lt_of_countable (ι := Fin l ⊕ ℕ × Fin n) hκ) (lift_mk_lt_of_finite hκ.le) h₁
      fun _ : Fin 1 => i none
    refine ⟨a, fun j => ?_⟩
    have h₂ := ha (φ.relabel (Sum.elim Sum.inr
      (Sum.elim (fun k => .inl (.inr (j, k))) fun k => .inl (.inl k))))
    rw [Formula.realize_relabel, Formula.realize_relabel] at h₂
    have e₁ : Sum.elim a (Sum.elim (fun k => d' (j, k)) c) =
        Sum.elim (Sum.elim c d') a ∘ Sum.elim Sum.inr
          (Sum.elim (fun k => .inl (.inr (j, k))) fun k => .inl (.inl k)) := by
      funext x
      rcases x with x | x | x <;> rfl
    have e₂ : Sum.elim (i ∘ some ∘ T) (fun _ : Fin 1 => i none) ∘ Sum.elim Sum.inr
          (Sum.elim (fun k => .inl (.inr (j, k))) fun k => .inl (.inl k)) =
        i ∘ Sum.elim (fun _ => none) (some ∘ layer M j ∘ Sum.elim d c) := by
      funext x
      rcases x with x | x | x
      · rfl
      · rfl
      · exact congrArg (i ∘ some) (layer_eq 0 j (hc x))
    have h₃ : φ.Realize (i ∘ Sum.elim (fun _ => none) (some ∘ layer M j ∘ Sum.elim d c)) ↔
        ψ.Realize (i ∘ Sum.elim (fun _ => none) (some ∘ layer M j ∘ Sum.elim d c)) :=
      hφψ.realize_iff
    rw [e₁, ← h₂, e₂, h₃, ← hE.familyRealize_iff, hi.realize_iff hψ, hW]
    exact Set.mem_Ioi
  choose a ha using key
  exact hφ ⟨a, fun j k => d' (j, k), ha⟩

/-- Only finitely many points are used by a finite set of words and variables. -/
theorem exists_finite_forall_at_mem {N : Type*} (F : Family line N) {ι β : Type*} (v : β → N)
    (Θ : Finset (List ℕ × (ι ⊕ β))) :
    ∃ X : Set N, X.Finite ∧ ∀ u y, (u, Sum.inr y) ∈ Θ → F.at v (u, y) ∈ X := by
  have hi : Function.Injective fun q : List ℕ × β => (q.1, (Sum.inr q.2 : ι ⊕ β)) := by
    rintro ⟨u, y⟩ ⟨u', y'⟩ h
    simpa using h
  exact ⟨_, (Θ.finite_toSet.preimage hi.injOn).image (F.at v), fun u y h =>
    Set.mem_image_of_mem (F.at v) (x := (u, y)) h⟩

/-- **Stable formulas do not see the component of a new point.** In the chart of `p`, let one new
point lie in a component without points of the closed set `M`, and let another new point be
isolated. Then a stable formula `φ(x; d, c)`, with `c` from `M`, is true for both of them or for
neither. -/
theorem realize_iff_of_isStableAt (h𝕄 : (lang line).IsSaturated κ 𝕄) (hκ : ℵ₀ < κ) (hF : F.Fits)
    (hM : F.Closed M) (hp : p ∈ M) (h : (F.chart p).IsOnePoint Q q D)
    (h' : (F.chart p).IsOnePoint (fun _ => False) q' D') (hQ : ∀ u ∈ M, ¬Q u) (hψ : ψ.IsQF)
    (hφψ : φ ⇔[theory] ψ) (hφ : φ.IsStableAt c) (hc : ∀ i, c i ∈ M) :
    (F.withPoint p D (F.pointMove_eq h)).Realize ψ
        (Sum.elim (fun _ => none) (some ∘ Sum.elim d c)) ↔
      (F.withPoint p D' (F.pointMove_eq h')).Realize ψ
        (Sum.elim (fun _ => none) (some ∘ Sum.elim d c)) := by
  -- for every position choose a new point
  have hex (r : ℝ) : ∃ E, (F.chart p).IsOnePoint Q r E :=
    let ⟨E, hE, _⟩ := (F.chart p).exists_isOnePoint h.iff_comp h.of_conn r (fun _ _ => False)
      (fun _ _ => 0) fun _ _ hf => hf.elim
    ⟨E, hE⟩
  choose E hE using hex
  have hcolours {r : ℝ} {E₁ E₂ : line.Frame (Option 𝕄)} (h₁ : (F.chart p).IsOnePoint Q r E₁)
      (h₂ : (F.chart p).IsOnePoint Q r E₂) :
      (F.withPoint p E₁ (F.pointMove_eq h₁)).Realize ψ
          (Sum.elim (fun _ => none) (some ∘ Sum.elim d c)) ↔
        (F.withPoint p E₂ (F.pointMove_eq h₂)).Realize ψ
          (Sum.elim (fun _ => none) (some ∘ Sum.elim d c)) :=
    ⟨realize_imp_of_isStableAt h𝕄 hκ hF hM hp h₁ h₂ hQ hψ hφψ hφ hc,
      realize_imp_of_isStableAt h𝕄 hκ hF hM hp h₂ h₁ hQ hψ hφψ hφ hc⟩
  obtain ⟨Θ, K, H, hΘ⟩ := Family.exists_forall_realize_iff.{w, w} hψ
  obtain ⟨X, hX, hXΘ⟩ := exists_finite_forall_at_mem F (Sum.elim d c) Θ
  -- the truth value is a locally constant function of the position
  have key : IsLocallyConstant fun r => (F.withPoint p (E r) (F.pointMove_eq (hE r))).Realize ψ
      (Sum.elim (fun _ => none) (some ∘ Sum.elim d c)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun r₀ => ?_
    have hev : ∀ᶠ r in 𝓝 r₀, ∀ x ∈ X, ∀ k ∈ Set.Iic K, ∀ g : ℤ,
        ‖(F.chart p).pos x - r - line.val k g‖ ≤ rad k →
          ‖(F.chart p).pos x - r₀ - line.val k g‖ ≤ rad k :=
      (eventually_all_finite hX).2 fun x _ => (eventually_all_finite (Set.finite_Iic K)).2
        fun k _ => line.eventually_norm_le k ((F.chart p).pos x) r₀
    filter_upwards [hev] with r hr
    obtain ⟨E', hE', hcol⟩ := (F.chart p).exists_isOnePoint h.iff_comp h.of_conn r₀
      (fun k x => k ≤ K ∧ x ∈ X) (fun k x => (E r).col k none (some x))
      fun k x hx hQx => hr x hx.2 k hx.1 _ ((hE r).norm_le k hQx)
    refine propext ((hΘ _ _ _ _ (Family.withPoint_sameView (hE r) hE' fun u y hy => ?_)).trans
      (hcolours hE' (hE r₀)))
    by_cases hQy : Q (F.at (Sum.elim d c) (u, y))
    · exact .inl ⟨((hE r).comp_none _).2 hQy, (hE'.comp_none _).2 hQy, fun k hk =>
        (hcol k _ ⟨hk, hXΘ u y hy⟩).symm⟩
    · exact .inr ⟨fun hcomp => (hQy (((hE r).comp_none _).1 hcomp)).elim,
        fun hcomp => (hQy ((hE'.comp_none _).1 hcomp)).elim⟩
  -- far away the new point looks isolated
  obtain ⟨C, hC⟩ := (hX.image fun x => ‖(F.chart p).pos x‖).bddAbove
  obtain ⟨r, hr⟩ : ∃ r : ℝ, C + H + 1 < ‖r‖ := ⟨|C + H + 1| + 1, by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith [le_abs_self (C + H + 1)]⟩
  refine (hcolours h (hE q)).trans ((iff_of_eq (key.apply_eq_of_preconnectedSpace q r)).trans
    (hΘ _ _ _ _ (Family.withPoint_sameView (hE r) h' fun u y hy => .inr ⟨fun hcomp => ?_,
      fun hcomp => ((h'.comp_none _).1 hcomp).elim⟩)))
  have h₁ := (hE r).norm_le 0 (((hE r).comp_none _).1 hcomp)
  have h₂ : ‖(F.chart p).pos (F.at (Sum.elim d c) (u, y))‖ ≤ C :=
    hC (Set.mem_image_of_mem _ (hXΘ u y hy))
  generalize F.at (Sum.elim d c) (u, y) = x at h₁ h₂ ⊢
  generalize line.val 0 ((E r).col 0 none (some x)) = e at h₁ ⊢
  have h₃ := norm_sub_le ((F.chart p).pos x - ((F.chart p).pos x - r - e)) e
  have h₄ := norm_sub_le ((F.chart p).pos x) ((F.chart p).pos x - r - e)
  rw [show (F.chart p).pos x - ((F.chart p).pos x - r - e) - e = r by abel] at h₃
  rw [rad_zero] at h₁
  linarith

end Models

end P0059
