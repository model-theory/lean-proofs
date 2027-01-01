module

public import Formalized.Common.Rounded.OnePoint
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Formulas that see a point without arrows have the independence property

Let `F` be a frame on `N`, and add one new point `t` without arrows. This file is about the
quantifier-free formulas `ψ(x; c)`, with a tuple `c` from `N`, that are true for `t`. Suppose that
structures may have several components, and that the group of positions is connected and unbounded,
for example the line. The main result is `Rounded.Rounding.Frame.realize_iff_of_not_hasPattern`: if
`ψ` distinguishes the point `t` from an isolated point, then `ψ` has the independence property.

The proof has three steps.

* `Rounded.Rounding.Frame.exists_shatter`: if `t₀` and `t₁` have the same position in the same
  component and differ only in their colours, then there are copies of `N`, and for every set `J` of
  copies a point that looks like `t₁` for the copies in `J` and like `t₀` for the other copies.
* If no such pattern exists for `ψ`, then the truth of `ψ` does not depend on the colours. So it
  depends only on the position of `t`, and it is a locally constant function of this position,
  because a formula sees only finitely many colours. As the group of positions is connected, the
  position does not matter either.
* If `t` is far away from all points that occur in the formula, then it looks like an isolated
  point.
-/

@[expose] public noncomputable section

universe w

namespace Rounded

open FirstOrder Language Filter Topology

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G}

namespace Rounding.Frame

section Shatter

variable {N : Type*} {F : R.Frame N} {Q : N → Prop} {p : P} {E₀ E₁ : R.Frame (Option N)}

/-- **Shattering.** Let `E₀` and `E₁` arise from `F` by a new point without arrows with the same
position in the same component `Q`. The colours of the new point may be different. Let `B` be a set
of points of `N` that is closed under the functions and does not meet `Q`. Then there are copies
`b j` of `N` in a frame `D`, for `j ∈ I`, that agree on `B`, and for every set `J ⊆ I` a point `a J`
such that `a J` and the copy `b j` together look like `E₁` if `j ∈ J`, and like `E₀` if `j ∉ J`. -/
theorem exists_shatter (h₀ : F.IsOnePoint Q p E₀) (h₁ : F.IsOnePoint Q p E₁) {B : Set N}
    (hB : ∀ n, ∀ u ∈ B, F.mv n u ∈ B) (hBQ : ∀ u ∈ B, ¬Q u) (I : Type*) :
    ∃ (D : R.Frame ((N × Option I) ⊕ Set I)) (a : Set I → (N × Option I) ⊕ Set I)
      (b : I → N → (N × Option I) ⊕ Set I), (∀ u ∈ B, ∀ j j', b j u = b j' u) ∧
        ∀ (J : Set I) (j : I), (j ∈ J → E₁.Embeds D fun o => o.elim (a J) (b j)) ∧
          (j ∉ J → E₀.Embeds D fun o => o.elim (a J) (b j)) := by
  classical
  -- the frame that belongs to the pair of `J` and `j`
  let f (l : Set I × I) : R.Frame (Option N) := if l.2 ∈ l.1 then E₁ else E₀
  have hf (l : Set I × I) : F.IsOnePoint Q p (f l) := by
    unfold f
    split_ifs <;> assumption
  -- the copies of `N` and the new points; the index `none` is used for the points of `B`
  let i (l : Set I × I) (o : Option N) : (N × Option I) ⊕ Set I :=
    o.elim (.inr l.1) fun u => .inl (u, if u ∈ B then none else some l.2)
  let π : (N × Option I) ⊕ Set I → Option N := Sum.elim (fun z => some z.1) fun _ => none
  have hπ (l : Set I × I) (o : Option N) : π (i l o) = o := by cases o <;> rfl
  let mv (n : ℕ) : (N × Option I) ⊕ Set I → (N × Option I) ⊕ Set I :=
    Sum.map (fun z => (F.mv n z.1, if F.mv n z.1 ∈ B ∧ z.1 ∉ B then none else z.2)) id
  have hmv (n : ℕ) (z : (N × Option I) ⊕ Set I) : π (mv n z) = E₀.mv n (π z) := by
    rcases z with z | J
    · exact h₀.embeds.mv n z.1
    · exact (h₀.mv_none n).symm
  have hfix (n : ℕ) (z : (N × Option I) ⊕ Set I) (h : E₀.mv n (π z) = π z) : mv n z = z := by
    rcases z with ⟨u, o⟩ | J
    · have hu : F.mv n u = u := Option.some.inj ((h₀.embeds.mv n u).trans h)
      simp only [mv, Sum.map_inl, hu, and_not_self_iff, ite_false]
    · rfl
  obtain ⟨D, -, -, -, hD⟩ := R.exists_glue f i mv (fun x y => E₀.comp (π x) (π y))
    (fun z => E₀.pos (π z)) (E₀.comp_equiv.comap π) (fun hc _ _ => E₀.comp_of_conn hc _ _)
    (E₀.acyclic.of_map π hmv hfix)
    (fun n m z h hne => E₀.index_inj n m (π z) (by rw [← hmv, ← hmv, h]) fun e => hne (hfix n z e))
    (fun l x y h => by rw [← hπ l x, ← hπ l y, h])
    (by
      rintro l n (_ | u)
      · rw [(hf l).mv_none]
        rfl
      · rw [← (hf l).embeds.mv]
        refine congrArg Sum.inl (Prod.ext rfl ?_)
        by_cases hu : u ∈ B
        · simp [hu, hB n u hu]
        · by_cases hu' : F.mv n u ∈ B <;> simp [hu, hu'])
    (by
      intro l x y
      rw [hπ, hπ]
      rcases x with _ | u <;> rcases y with _ | u'
      · exact iff_of_true (E₀.comp_equiv.refl _) ((f l).comp_equiv.refl _)
      · rw [h₀.comp_none, (hf l).comp_none]
      · have hs (E : R.Frame (Option N)) : E.comp (some u) none ↔ E.comp none (some u) :=
          ⟨E.comp_equiv.symm, E.comp_equiv.symm⟩
        rw [hs, hs, h₀.comp_none, (hf l).comp_none]
      · rw [h₀.embeds.comp, (hf l).embeds.comp])
    (by
      intro l x y _
      rw [hπ, hπ]
      rcases x with _ | u <;> rcases y with _ | u' <;>
        simp only [h₀.pos_none, h₀.pos_some, (hf l).pos_none, (hf l).pos_some])
    (by
      intro l l' x y x' y' hx hy hxy k
      obtain rfl : x = x' := by rw [← hπ l x, hx, hπ]
      obtain rfl : y = y' := by rw [← hπ l y, hy, hπ]
      -- the pair of the new point and a point of its component determines the piece
      have key (u : N) (hu : Q u) (h₁ : i l none = i l' none) (h₂ : i l (some u) = i l' (some u)) :
          l = l' := by
        have huB : u ∉ B := fun h => hBQ u h hu
        refine Prod.ext (Sum.inr.inj h₁) ?_
        simpa [i, huB] using h₂
      rcases x with _ | u <;> rcases y with _ | u'
      · rw [(f l).col_self, (f l').col_self]
      · rw [key u' (((hf l).comp_none u').1 hxy) hx hy]
      · rw [key u (((hf l).comp_none u).1 ((f l).comp_equiv.symm hxy)) hy hx]
      · rw [(hf l).embeds.comp] at hxy
        rw [(hf l).embeds.col k _ _ hxy, (hf l').embeds.col k _ _ hxy])
  refine ⟨D, Sum.inr, fun j u => .inl (u, if u ∈ B then none else some j), fun u hu j j' => ?_,
    fun J j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [hu, ite_true]
  · have := hD (J, j)
    rwa [show f (J, j) = E₁ from ite_eq_left h] at this
  · have := hD (J, j)
    rwa [show f (J, j) = E₀ from ite_eq_right h] at this

end Shatter

/-! ### Formulas without a pattern -/

variable {N : Type w} {F : R.Frame N} {β : Type*}

/-- The formula `ψ(x; c)`, with parameters `c` from `N`, has the independence property with the
index set `I`, in a strong form: there are copies `b j` of the frame `F`, for `j ∈ I`, in a frame
`D` that agree on the set `B`, and for every set `J ⊆ I` a point `a J` that satisfies `ψ(x; b j c)`
exactly for `j ∈ J`. -/
def HasPattern (F : R.Frame N) (B : Set N) (ψ : R.lang.Formula (Fin 1 ⊕ β)) (c : β → N)
    (I : Type) : Prop :=
  ∃ (Z : Type w) (D : R.Frame Z) (a : Set I → Z) (b : I → N → Z), (∀ j, F.Embeds D (b j)) ∧
    (∀ u ∈ B, ∀ j j', b j u = b j' u) ∧
      ∀ J j, D.Realize ψ (Sum.elim (fun _ => a J) (b j ∘ c)) ↔ j ∈ J

section NoPattern

variable {Q : N → Prop} {p p' : P} {E E' : R.Frame (Option N)} {B : Set N}
  {ψ : R.lang.Formula (Fin 1 ⊕ β)} {c : β → N} {I : Type}

/-- If `ψ(x; c)` has no pattern, then its truth at a new point without arrows does not depend on the
colours of this point. -/
theorem IsOnePoint.realize_iff (h : F.IsOnePoint Q p E) (h' : F.IsOnePoint Q p E')
    (hB : ∀ n, ∀ u ∈ B, F.mv n u ∈ B) (hBQ : ∀ u ∈ B, ¬Q u) (hψ : ψ.IsQF)
    (hc : ¬F.HasPattern B ψ c I) :
    E.Realize ψ (Sum.elim (fun _ => none) (some ∘ c)) ↔
      E'.Realize ψ (Sum.elim (fun _ => none) (some ∘ c)) := by
  have key {E₀ E₁ : R.Frame (Option N)} (h₀ : F.IsOnePoint Q p E₀) (h₁ : F.IsOnePoint Q p E₁)
      (ht₁ : E₁.Realize ψ (Sum.elim (fun _ => none) (some ∘ c))) :
      E₀.Realize ψ (Sum.elim (fun _ => none) (some ∘ c)) := by
    by_contra ht₀
    obtain ⟨D, a, b, hb, hD⟩ := exists_shatter h₀ h₁ hB hBQ I
    refine hc ⟨_, D, a, b, fun j => ((hD Set.univ j).1 trivial).trans h₁.embeds, hb,
      fun J j => ?_⟩
    have hv : Sum.elim (fun _ : Fin 1 => a J) (b j ∘ c) =
        (fun o : Option N => o.elim (a J) (b j)) ∘ Sum.elim (fun _ => none) (some ∘ c) := by
      funext x
      rcases x with x | x <;> rfl
    rw [hv]
    by_cases hj : j ∈ J
    · rw [((hD J j).1 hj).realize_iff hψ]
      exact iff_of_true ht₁ hj
    · rw [((hD J j).2 hj).realize_iff hψ]
      exact iff_of_false ht₀ hj
  exact ⟨key h' h, key h h'⟩

/-- Only finitely many points of `F` are used by a finite set of words and variables. -/
theorem exists_finite_forall_at_mem {ι : Type*} (F : R.Frame N) (c : β → N)
    (Θ : Finset (List ℕ × (ι ⊕ β))) :
    ∃ X : Set N, X.Finite ∧ ∀ u y, (u, Sum.inr y) ∈ Θ → F.at c (u, y) ∈ X := by
  have hi : Function.Injective fun q : List ℕ × β => (q.1, (Sum.inr q.2 : ι ⊕ β)) := by
    rintro ⟨u, y⟩ ⟨u', y'⟩ h
    simpa using h
  exact ⟨_, (Θ.finite_toSet.preimage hi.injOn).image (F.at c), fun u y h =>
    Set.mem_image_of_mem (F.at c) (x := (u, y)) h⟩

/-- Let `p` be close to `p₀`. Then every colour of precision `k` that may be used for the difference
of `s` and `p` may also be used for the difference of `s` and `p₀`. -/
theorem _root_.Rounded.Rounding.eventually_norm_le (R : Rounding P G) (k : ℕ) (s p₀ : P) :
    ∀ᶠ p in 𝓝 p₀, ∀ g : G k, ‖s - p - R.val k g‖ ≤ rad k → ‖s - p₀ - R.val k g‖ ≤ rad k := by
  -- the condition for a colour `g` is closed, and only finitely many colours matter
  have h₁ : ∀ᶠ p in 𝓝 p₀, ∀ g ∈ {g : G k | ‖R.val k g‖ ≤ ‖s - p₀‖ + 1 + rad k},
      ‖s - p - R.val k g‖ ≤ rad k → ‖s - p₀ - R.val k g‖ ≤ rad k := by
    refine (eventually_all_finite (R.finite_ball k _)).2 fun g _ => ?_
    by_cases hg : ‖s - p₀ - R.val k g‖ ≤ rad k
    · exact .of_forall fun _ _ => hg
    · have hcont : Continuous fun p => ‖s - p - R.val k g‖ := by fun_prop
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds (not_le.1 hg))] with p hp h
      exact absurd h (not_le.2 hp)
  filter_upwards [h₁, Metric.ball_mem_nhds p₀ one_pos] with p hp hp' g hg
  refine hp g ?_ hg
  rw [mem_ball_iff_norm] at hp'
  have h₂ : ‖s - p₀ - (p - p₀) - (s - p - R.val k g)‖ ≤ ‖s - p₀‖ + 1 + rad k := by
    linarith [norm_sub_le (s - p₀ - (p - p₀)) (s - p - R.val k g), norm_sub_le (s - p₀) (p - p₀)]
  rwa [show s - p₀ - (p - p₀) - (s - p - R.val k g) = R.val k g by abel] at h₂

/-- If `ψ(x; c)` has no pattern and the group of positions is connected, then the truth of `ψ(x; c)`
at a new point without arrows does not depend on the position of this point in its component. -/
theorem IsOnePoint.realize_iff_of_preconnectedSpace [PreconnectedSpace P]
    (h : F.IsOnePoint Q p E) (h' : F.IsOnePoint Q p' E') (hB : ∀ n, ∀ u ∈ B, F.mv n u ∈ B)
    (hBQ : ∀ u ∈ B, ¬Q u) (hψ : ψ.IsQF) (hc : ¬F.HasPattern B ψ c I) :
    E.Realize ψ (Sum.elim (fun _ => none) (some ∘ c)) ↔
      E'.Realize ψ (Sum.elim (fun _ => none) (some ∘ c)) := by
  have hex (q : P) : ∃ D, F.IsOnePoint Q q D :=
    let ⟨D, hD, _⟩ := F.exists_isOnePoint h.iff_comp h.of_conn q (fun _ _ => False) (fun _ _ => 0)
      fun _ _ hf => hf.elim
    ⟨D, hD⟩
  choose D hD using hex
  have key : IsLocallyConstant fun q =>
      (D q).Realize ψ (Sum.elim (fun _ => none) (some ∘ c)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun p₀ => ?_
    obtain ⟨Θ, K, H, hΘ⟩ := exists_forall_realize_iff.{w, w} hψ
    obtain ⟨X, hX, hXΘ⟩ := F.exists_finite_forall_at_mem c Θ
    have hev : ∀ᶠ q in 𝓝 p₀, ∀ x ∈ X, ∀ k ∈ Set.Iic K, ∀ g : G k,
        ‖F.pos x - q - R.val k g‖ ≤ rad k → ‖F.pos x - p₀ - R.val k g‖ ≤ rad k :=
      (eventually_all_finite hX).2 fun x _ => (eventually_all_finite (Set.finite_Iic K)).2
        fun k _ => R.eventually_norm_le k (F.pos x) p₀
    filter_upwards [hev] with q hq
    -- a new point at `p₀` with the colours of the new point at `q`, as far as `ψ` can see them
    obtain ⟨D', hD', hcol⟩ := F.exists_isOnePoint h.iff_comp h.of_conn p₀
      (fun k x => k ≤ K ∧ x ∈ X) (fun k x => (D q).col k none (some x))
      fun k x hx hQx => hq x hx.2 k hx.1 _ ((hD q).norm_le k hQx)
    refine propext ((hΘ (D q) D' _ _ ?_).trans (hD'.realize_iff (hD p₀) hB hBQ hψ hc))
    refine .addPoint (hD q).mv_none hD'.mv_none ((hD q).embeds.sameView hD'.embeds c)
      ((hD q).at_ne_none c) (hD'.at_ne_none c) (fun u y hu hcomp => ?_)
      fun u y _ hcomp hcomp' => ?_
    · rw [(hD q).embeds.at_comp] at hcomp ⊢
      rw [hD'.embeds.at_comp]
      exact ⟨(hD'.comp_none _).2 (((hD q).comp_none _).1 hcomp),
        fun k hk => hcol k _ ⟨hk, hXΘ u y hu⟩⟩
    · rw [(hD q).embeds.at_comp, (hD q).comp_none] at hcomp
      rw [hD'.embeds.at_comp, hD'.comp_none] at hcomp'
      exact (hcomp hcomp').elim
  exact ((h.realize_iff (hD p) hB hBQ hψ hc).trans
    (iff_of_eq (key.apply_eq_of_preconnectedSpace p p'))).trans
      ((hD p').realize_iff h' hB hBQ hψ hc)

/-- If the positions are unbounded, then a new point that is far away looks like an isolated point,
as far as the quantifier-free formula `ψ(x; c)` is concerned. -/
theorem IsOnePoint.exists_realize_iff_of_isolated (hP : ∀ r : ℝ, ∃ p : P, r < ‖p‖)
    (h : F.IsOnePoint Q p E) (hE' : F.Embeds E' some) (ht' : ∀ n, E'.mv n none = none)
    (hiso : ∀ u, ¬E'.comp none (some u)) (hψ : ψ.IsQF) (c : β → N) :
    ∃ q D, F.IsOnePoint Q q D ∧ (D.Realize ψ (Sum.elim (fun _ => none) (some ∘ c)) ↔
      E'.Realize ψ (Sum.elim (fun _ => none) (some ∘ c))) := by
  obtain ⟨Θ, K, H, hΘ⟩ := exists_forall_realize_iff.{w, w} hψ
  obtain ⟨X, hX, hXΘ⟩ := F.exists_finite_forall_at_mem c Θ
  obtain ⟨C, hC⟩ := (hX.image fun x => ‖F.pos x‖).bddAbove
  obtain ⟨q, hq⟩ := hP (C + H + 1)
  obtain ⟨D, hD, -⟩ := F.exists_isOnePoint h.iff_comp h.of_conn q (fun _ _ => False) (fun _ _ => 0)
    fun _ _ hf => hf.elim
  refine ⟨q, D, hD, (hΘ E' D _ _ (.addPoint ht' hD.mv_none (hE'.sameView hD.embeds c)
    (fun y => ?_) (hD.at_ne_none c) (fun u y _ hcomp => ?_) fun u y hu _ hcomp => ?_)).symm⟩
  · rw [hE'.at_comp]
    exact Option.some_ne_none _
  · rw [hE'.at_comp] at hcomp
    exact (hiso _ hcomp).elim
  · rw [hD.embeds.at_comp] at hcomp ⊢
    have h₁ := hD.norm_le 0 ((hD.comp_none _).1 hcomp)
    have h₂ : ‖F.pos (F.at c (u, y))‖ ≤ C := hC (Set.mem_image_of_mem _ (hXΘ u y hu))
    generalize F.at c (u, y) = x at h₁ h₂ ⊢
    generalize R.val 0 (D.col 0 none (some x)) = e at h₁ ⊢
    have h₃ := norm_sub_le (F.pos x - (F.pos x - q - e)) e
    have h₄ := norm_sub_le (F.pos x) (F.pos x - q - e)
    rw [show F.pos x - (F.pos x - q - e) - e = q by abel] at h₃
    rw [rad_zero] at h₁
    linarith

end NoPattern

/-- **A formula without the independence property does not see a point without arrows.** Suppose
that the group of positions is connected and unbounded. Let `E` and `E'` be extensions of the frame
`F` by one point without arrows, and let the new point of `E'` be isolated. Let `B` be a set of
points that is closed under the functions and does not meet the component of the new point of `E`.
If the quantifier-free formula `ψ(x; c)` is true for only one of the two points, then it has the
independence property, with copies of `F` that agree on `B`. -/
theorem realize_iff_of_not_hasPattern [PreconnectedSpace P] (hP : ∀ r : ℝ, ∃ p : P, r < ‖p‖)
    {E E' : R.Frame (Option N)} (hE : F.Embeds E some) (ht : ∀ n, E.mv n none = none)
    (hE' : F.Embeds E' some) (ht' : ∀ n, E'.mv n none = none)
    (hiso : ∀ u, ¬E'.comp none (some u)) {B : Set N} (hB : ∀ n, ∀ u ∈ B, F.mv n u ∈ B)
    (hBE : ∀ u ∈ B, ¬E.comp none (some u)) {ψ : R.lang.Formula (Fin 1 ⊕ β)} (hψ : ψ.IsQF)
    {c : β → N} {I : Type} (hc : ¬F.HasPattern B ψ c I) :
    E.Realize ψ (Sum.elim (fun _ => none) (some ∘ c)) ↔
      E'.Realize ψ (Sum.elim (fun _ => none) (some ∘ c)) := by
  -- the positions of `F` and `E` may differ by a translation in every component
  let F' : R.Frame N := E.comap some (Option.some_injective N) F.mv hE.mv
  have h : F'.IsOnePoint (fun u => E.comp none (some u)) (E.pos none) E :=
    ⟨E.comap_embeds _ _ _ _, ht, fun _ => Iff.rfl, rfl, fun _ => rfl⟩
  have hF : F.Embeds F' id := ⟨Function.injective_id, fun _ _ => rfl, hE.comp, hE.col⟩
  have hF' : F'.Embeds E' some := ⟨Option.some_injective N, hE'.mv,
    fun x y => (hE'.comp x y).trans (hE.comp x y).symm, fun k x y hxy =>
      have hxy' : F.comp x y := (hE.comp x y).1 hxy
      (hE'.col k x y hxy').trans (hE.col k x y hxy').symm⟩
  have hc' : ¬F'.HasPattern B ψ c I := fun ⟨Z, D, a, b, hb, h₁, h₂⟩ =>
    hc ⟨Z, D, a, b, fun j => (hb j).trans hF, h₁, h₂⟩
  obtain ⟨q, D, hD, hiff⟩ := h.exists_realize_iff_of_isolated hP hF' ht' hiso hψ c
  exact (h.realize_iff_of_preconnectedSpace hD hB hBE hψ hc').trans hiff

end Rounding.Frame

end Rounded
