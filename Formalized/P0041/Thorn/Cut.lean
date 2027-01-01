module

public import Formalized.Common.Rounded.Diagram
public import Formalized.Common.Rounded.OnePoint
import Formalized.Common.Rounded.NIP
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Cutting off a part of a frame

Let `E` be a frame on a set `N` (see `Formalized.Common.Rounded.Frame`) that splits into two closed
parts, `W` and the union of a set `D ⊆ W` with the complement of `W`. A point outside of `W` is
*loose* if its component contains no point of `D`. This file is about the quantifier-free formulas
`χ(x; c)`, with a tuple `c` from `W`, that are true for a tuple `a` from the second part. Suppose
that structures may have several components, and that the group of positions is connected and
unbounded, for example the line. The main result is
`Rounded.Rounding.Frame.Splits.realize_iff_cut`: if the truth of `χ(a; c)` changes when the loose
points are cut off from `W`, that is, when they get components of their own, then `χ(x; c)` has a
pattern over `D` (`Rounded.Rounding.Frame.HasPatternOver`). This means that there are copies of `W`
which agree on `D`, and for every set of copies a solution of exactly the corresponding copies of
the formula `χ(x; c)`.

If the complement of `W` is one point without arrows, this is the main result of
`Formalized.Common.Rounded.NIP`. The proof has the same three steps.

* `Rounded.Rounding.Frame.Splits.exists_shatter`: if two frames differ from `E` only in the colours
  between the loose points and `W`, then there are copies of `W` that agree on `D`, and for every
  set `J` of copies a copy of the second part that is placed as in the one frame for the copies in
  `J` and as in the other frame for the other copies.
* If there is no such pattern for `χ`, then the truth of `χ` does not depend on these colours. So it
  depends only on the position of the loose points. If all of them are translated by `s`
  (`Rounded.Rounding.Frame.IsShift`), then the truth of `χ` is a locally constant function of `s`,
  because a formula sees only finitely many colours. As the group of positions is connected, the
  function is constant.
* If the loose points are far away from `W`, then they look as if they were cut off.
-/

@[expose] public noncomputable section

universe w

namespace Rounded

open FirstOrder Language Filter Topology

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G}

namespace Rounding.Frame

/-! ### Shifting a set of points -/

section Shift

variable {N : Type*} {E E₀ E₁ : R.Frame N} {S : Set N} {s : P}

/-- The frame `E'` arises from the frame `E` on the same set by a translation of the points of `S`
by `s`. The colours between the points of `S` and the other points may be different. All other
colours, the functions and the components are the same. -/
structure IsShift (E : R.Frame N) (S : Set N) (s : P) (E' : R.Frame N) : Prop where
  mv : E'.mv = E.mv
  comp : E'.comp = E.comp
  pos_of_mem : ∀ x ∈ S, E'.pos x = E.pos x + s
  pos_of_notMem : ∀ x ∉ S, E'.pos x = E.pos x
  col : ∀ k x y, (x ∈ S ↔ y ∈ S) → E'.col k x y = E.col k x y

/-- Let `S` be a set of points such that no arrow inside a component joins a point of `S` to a point
outside of `S`. Then the points of `S` can be translated by any `s`. The colours between the points
of `S` and the other points can be prescribed, if their errors are not too large. -/
theorem exists_isShift (E : R.Frame N) {S : Set N}
    (hS : ∀ n x, E.comp x (E.mv n x) → (x ∈ S ↔ E.mv n x ∈ S)) (s : P) (pre : ℕ → N → N → Prop)
    (c : ∀ k, N → N → G k) (err : ∀ k x y, pre k x y → x ∈ S → y ∉ S → E.comp x y →
      ‖E.pos y - (E.pos x + s) - R.val k (c k x y)‖ ≤ rad k) :
    ∃ E', E.IsShift S s E' ∧ ∀ k x y, pre k x y → x ∈ S → y ∉ S → E'.col k x y = c k x y := by
  classical
  let pos : N → P := fun x => if x ∈ S then E.pos x + s else E.pos x
  have hpos {x : N} (hx : x ∈ S) : pos x = E.pos x + s := ite_eq_left hx
  have hpos' {x : N} (hx : x ∉ S) : pos x = E.pos x := ite_eq_right hx
  have hsub {x y : N} (h : x ∈ S ↔ y ∈ S) : pos y - pos x = E.pos y - E.pos x := by
    by_cases hx : x ∈ S
    · rw [hpos hx, hpos (h.1 hx), add_sub_add_right_eq_sub]
    · rw [hpos' hx, hpos' (mt h.2 hx)]
  let col : ∀ k, N → N → G k := fun k x y =>
    if (x ∈ S ↔ y ∈ S) then E.col k x y else if x ∈ S then c k x y else -c k y x
  have hcol {k : ℕ} {x y : N} (h : x ∈ S ↔ y ∈ S) : col k x y = E.col k x y := ite_eq_left h
  have hcol₁ {k : ℕ} {x y : N} (hx : x ∈ S) (hy : y ∉ S) : col k x y = c k x y := by
    simp [col, hx, hy]
  have hcol₂ {k : ℕ} {x y : N} (hx : x ∉ S) (hy : y ∈ S) : col k x y = -c k y x := by
    simp [col, hx, hy]
  let D : R.PreFrame N :=
    { mv := E.mv
      comp := E.comp
      pos := pos
      col := col
      pre := fun k x y => (x ∈ S ↔ y ∈ S) ∨ (x ∈ S ∧ y ∉ S ∧ pre k x y) ∨
        (x ∉ S ∧ y ∈ S ∧ pre k y x)
      comp_equiv := E.comp_equiv
      comp_of_conn := E.comp_of_conn
      acyclic := E.acyclic
      index_inj := E.index_inj
      pre_self := fun _ _ => .inl Iff.rfl
      pre_symm := by tauto
      col_self := fun k x => (hcol Iff.rfl).trans (E.col_self k x)
      col_symm := by
        rintro k x y (h | ⟨hx, hy, -⟩ | ⟨hx, hy, -⟩) hxy
        · rw [hcol h, hcol h.symm, E.col_symm k x y hxy]
        · rw [hcol₁ hx hy, hcol₂ hy hx]
        · rw [hcol₂ hx hy, hcol₁ hy hx, neg_neg]
      err := by
        rintro k x y (h | ⟨hx, hy, hp⟩ | ⟨hx, hy, hp⟩) hxy hne hn hn'
        · rw [hcol h, hsub h]
          exact E.err k x y hxy hne hn hn'
        · rw [hcol₁ hx hy, hpos hx, hpos' hy]
          exact err k x y hp hx hy hxy
        · rw [hcol₂ hx hy, hpos' hx, hpos hy, ← norm_neg]
          refine le_of_eq_of_le (congrArg _ ?_) (err k y x hp hy hx (E.comp_equiv.symm hxy))
          rw [map_neg]
          abel
      err_arrow := by
        rintro k n x - hx hne
        rw [hcol (hS n x hx), hsub (hS n x hx)]
        exact E.err_arrow k n x hx hne
      pair := by
        rintro n k m l x - - hn hm hn' hm'
        have h := (hS n x hn).symm.trans (hS m x hm)
        rw [hcol (hS n x hn), hcol (hS m x hm), hcol h]
        exact ⟨.inl h, E.pair n k m l x hn hm hn' hm'⟩ }
  exact ⟨D.toFrame, ⟨rfl, rfl, fun x hx => hpos hx, fun x hx => hpos' hx,
    fun k x y h => (D.toFrame_col (.inl h)).trans (hcol h)⟩,
    fun k x y hp hx hy => (D.toFrame_col (.inr (.inl ⟨hx, hy, hp⟩))).trans (hcol₁ hx hy)⟩

/-- Every frame arises from itself by the translation by `0`. -/
theorem IsShift.refl (E : R.Frame N) (S : Set N) : E.IsShift S 0 E :=
  ⟨rfl, rfl, fun _ _ => (add_zero _).symm, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- A translation does not change the points that are obtained from a tuple. -/
theorem IsShift.at_eq (h : E.IsShift S s E₁) {γ : Type*} (v : γ → N) (p : List ℕ × γ) :
    E₁.at v p = E.at v p := by
  rw [Frame.at, h.mv, Frame.at]

/-- The errors of the colours between the points of `S` and the other points. -/
theorem IsShift.norm_le (h : E.IsShift S s E₁)
    (hS : ∀ n x, E.comp x (E.mv n x) → (x ∈ S ↔ E.mv n x ∈ S)) (k : ℕ) {x y : N} (hx : x ∈ S)
    (hy : y ∉ S) (hxy : E.comp x y) :
    ‖E.pos y - (E.pos x + s) - R.val k (E₁.col k x y)‖ ≤ rad k := by
  rw [← h.pos_of_mem x hx, ← h.pos_of_notMem y hy]
  refine E₁.err k x y (h.comp ▸ hxy) (fun e => hy (e ▸ hx)) (fun n e => ?_) fun n e => ?_
  · rw [h.mv] at e
    subst e
    exact hy ((hS n x hxy).1 hx)
  · rw [h.mv] at e
    subst e
    exact hy ((hS n y (E.comp_equiv.symm hxy)).2 hx)

/-- The frame `E`, where the points of `S` are cut off from the other points: they are not in the
same component any more. -/
def cut (E : R.Frame N) (hR : ¬R.conn) (S : Set N) : R.Frame N where
  mv := E.mv
  comp x y := E.comp x y ∧ (x ∈ S ↔ y ∈ S)
  pos := E.pos
  col := E.col
  comp_equiv := ⟨fun _ => ⟨E.comp_equiv.refl _, Iff.rfl⟩,
    fun h => ⟨E.comp_equiv.symm h.1, h.2.symm⟩,
    fun h h' => ⟨E.comp_equiv.trans h.1 h'.1, h.2.trans h'.2⟩⟩
  comp_of_conn hc := (hR hc).elim
  acyclic := E.acyclic
  index_inj := E.index_inj
  col_self := E.col_self
  col_symm k x y h := E.col_symm k x y h.1
  err k x y h := E.err k x y h.1
  err_arrow k n x h := E.err_arrow k n x h.1
  pair n k m l x h h' := E.pair n k m l x h.1 h'.1

end Shift

/-! ### Two parts of a frame -/

section Parts

variable {N : Type*} {E E₀ E₁ : R.Frame N} {W D : Set N} {s : P}

/-- The frame `E` consists of two closed parts, `W` and the union of `D` with the complement of `W`.
Their intersection is the closed set `D`. -/
structure Splits (E : R.Frame N) (W D : Set N) : Prop where
  subset : D ⊆ W
  closed : E.Closed W
  closed_base : E.Closed D
  closed_compl : E.Closed (Wᶜ ∪ D)

/-- The points outside of `W` whose component contains no point of `D`. -/
def loose (E : R.Frame N) (W D : Set N) : Set N := {x | x ∉ W ∧ ∀ u ∈ D, ¬E.comp x u}

/-- Outside of `W`, the loose points form a union of components. -/
theorem mem_loose_iff {x y : N} (hx : x ∉ W) (hy : y ∉ W) (h : E.comp x y) :
    x ∈ E.loose W D ↔ y ∈ E.loose W D :=
  ⟨fun h' => ⟨hy, fun u hu hyu => h'.2 u hu (E.comp_equiv.trans h hyu)⟩,
    fun h' => ⟨hx, fun u hu hxu => h'.2 u hu (E.comp_equiv.trans (E.comp_equiv.symm h) hxu)⟩⟩

/-- No arrow inside a component joins a loose point to a point that is not loose. -/
theorem Splits.mem_loose_iff (h : E.Splits W D) (n : ℕ) (x : N) (hx : E.comp x (E.mv n x)) :
    x ∈ E.loose W D ↔ E.mv n x ∈ E.loose W D := by
  by_cases hxW : x ∈ W
  · exact iff_of_false (fun h' => h'.1 hxW) fun h' => h'.1 (h.closed n x hxW)
  · rcases h.closed_compl n x (.inl hxW) with hy | hy
    · exact Frame.mem_loose_iff hxW hy hx
    · exact iff_of_false (fun h' => h'.2 _ hy hx) fun h' => h'.1 (h.subset hy)

open Classical in
/-- **Shattering.** Let `E` split into the parts `W` and `Wᶜ ∪ D`, and let `E₀` and `E₁` arise from
`E` by the same translation of the loose points; only the colours between loose points and points of
`W` may be different. Then there is a frame with copies of `W`, indexed by `j ∈ I`, and copies of
the other part, indexed by the sets `J ⊆ I`, all with the same points of `D`, such that the copies
with the indices `J` and `j` together look like `E₁` if `j ∈ J`, and like `E₀` if `j ∉ J`. -/
theorem Splits.exists_shatter (h : E.Splits W D) (h₀ : E.IsShift (E.loose W D) s E₀)
    (h₁ : E.IsShift (E.loose W D) s E₁) (I : Type*) :
    ∃ F : R.Frame (N × Option (I ⊕ Set I)), ∀ (J : Set I) (j : I),
      (if j ∈ J then E₁ else E₀).Embeds F fun u =>
        (u, if u ∈ D then none else if u ∈ W then some (.inl j) else some (.inr J)) := by
  -- the frame that belongs to the pair of `J` and `j`
  let f (l : Set I × I) : R.Frame N := if l.2 ∈ l.1 then E₁ else E₀
  have hf (l : Set I × I) : E.IsShift (E.loose W D) s (f l) := by
    unfold f
    split_ifs <;> assumption
  have hpos (l : Set I × I) (x : N) : (f l).pos x = E₀.pos x := by
    by_cases hx : x ∈ E.loose W D
    · rw [(hf l).pos_of_mem x hx, h₀.pos_of_mem x hx]
    · rw [(hf l).pos_of_notMem x hx, h₀.pos_of_notMem x hx]
  let i (l : Set I × I) (u : N) : N × Option (I ⊕ Set I) :=
    (u, if u ∈ D then none else if u ∈ W then some (.inl l.2) else some (.inr l.1))
  let mv (n : ℕ) (z : N × Option (I ⊕ Set I)) : N × Option (I ⊕ Set I) :=
    (E.mv n z.1, if E.mv n z.1 ∈ D ∧ z.1 ∉ D then none else z.2)
  have hfix (n : ℕ) (z : N × Option (I ⊕ Set I)) (hz : E.mv n z.1 = z.1) : mv n z = z := by
    refine Prod.ext hz ?_
    simp only [mv, hz, and_not_self_iff, ite_false]
  obtain ⟨F, -, -, -, hF⟩ := R.exists_glue f i mv (fun x y => E.comp x.1 y.1)
    (fun z => E₀.pos z.1) (E.comp_equiv.comap Prod.fst) (fun hc _ _ => E.comp_of_conn hc _ _)
    (E.acyclic.of_map Prod.fst (fun _ _ => rfl) hfix)
    (fun n m z e hne => E.index_inj n m z.1 (congrArg Prod.fst e) fun e' => hne (hfix n z e'))
    (fun l x y e => congrArg Prod.fst e)
    (by
      intro l n u
      rw [(hf l).mv]
      refine Prod.ext rfl ?_
      by_cases hu : u ∈ D
      · simp [i, mv, hu, h.closed_base n u hu]
      by_cases hu' : E.mv n u ∈ D
      · simp [i, mv, hu, hu']
      by_cases huW : u ∈ W
      · simp [i, mv, hu, hu', huW, h.closed n u huW]
      · have : E.mv n u ∉ W := (h.closed_compl n u (.inl huW)).resolve_right hu'
        simp [i, mv, hu, hu', huW, this])
    (fun l x y => by rw [(hf l).comp])
    (fun l x y _ => by rw [hpos, hpos])
    (by
      intro l l' x y x' y' hx hy hxy k
      obtain rfl : x = x' := congrArg Prod.fst hx
      obtain rfl : y = y' := congrArg Prod.fst hy
      rw [(hf l).comp] at hxy
      by_cases hS : x ∈ E.loose W D ↔ y ∈ E.loose W D
      · rw [(hf l).col k x y hS, (hf l').col k x y hS]
      -- the pair of a loose point and a point of `W` determines the piece
      have key {x y : N} (hx' : x ∈ E.loose W D) (hy' : y ∉ E.loose W D) (hxy : E.comp x y)
          (hx : i l x = i l' x) (hy : i l y = i l' y) : l = l' := by
        have hxD : x ∉ D := fun h' => hx'.1 (h.subset h')
        have hyW : y ∈ W := by_contra fun hyW => hy' ((Frame.mem_loose_iff hx'.1 hyW hxy).1 hx')
        have hyD : y ∉ D := fun h' => hx'.2 y h' hxy
        refine Prod.ext ?_ ?_
        · simpa [i, hx'.1, hxD] using hx
        · simpa [i, hyW, hyD] using hy
      by_cases hx' : x ∈ E.loose W D
      · rw [key hx' (fun hy' => hS (iff_of_true hx' hy')) hxy hx hy]
      · have hy' : y ∈ E.loose W D := by_contra fun hy' => hS (iff_of_false hx' hy')
        rw [key hy' hx' (E.comp_equiv.symm hxy) hy hx])
  exact ⟨F, fun J j => hF (J, j)⟩

end Parts

/-! ### Formulas that see the loose points -/

section Pattern

variable {N : Type w} {E E₀ E₁ : R.Frame N} {W D : Set N} {s s' : P} {α β : Type*}

/-- Let `W` be a closed set of points of the frame `E`, and let `D ⊆ W`. The formula `χ(x; c)`, with
parameters `c` from `W`, has a **pattern** over `D` with the index set `I`: in some frame there are
copies `b j` of `W`, for `j ∈ I`, that agree on `D`, and for every set `J ⊆ I` there is a tuple
`a J` that satisfies `χ(x; b j c)` exactly for `j ∈ J`. -/
def HasPatternOver (E : R.Frame N) (hW : E.Closed W) (D : Set N) (χ : R.lang.Formula (α ⊕ β))
    (c : β → W) (I : Type) : Prop :=
  ∃ (Z : Type w) (F : R.Frame Z) (a : Set I → α → Z) (b : I → W → Z),
    (∀ j, (E.on hW).Embeds F (b j)) ∧ (∀ u : W, (u : N) ∈ D → ∀ j j', b j u = b j' u) ∧
      ∀ J j, F.Realize χ (Sum.elim (a J) (b j ∘ c)) ↔ j ∈ J

/-- A translation of loose points does not change the frame on `W`. -/
theorem IsShift.on_embeds (h : E.IsShift (E.loose W D) s E₁) (hW : E.Closed W) :
    (E.on hW).Embeds E₁ (↑) where
  injective := Subtype.val_injective
  mv n x := by rw [h.mv]; rfl
  comp x y := by rw [h.comp]; rfl
  col k x y _ := h.col k x y (iff_of_false (fun h' => h'.1 x.2) fun h' => h'.1 y.2)

variable {χ : R.lang.Formula (α ⊕ β)} {a : α → N} {c : β → W} {I : Type}

/-- If `χ(x; c)` has no pattern, then its truth does not depend on the colours between the loose
points and the points of `W`. -/
theorem Splits.realize_iff_of_isShift (h : E.Splits W D) (h₀ : E.IsShift (E.loose W D) s E₀)
    (h₁ : E.IsShift (E.loose W D) s E₁) (hχ : χ.IsQF) (ha : ∀ i, a i ∈ Wᶜ ∪ D)
    (hc : ¬E.HasPatternOver h.closed D χ c I) :
    E₀.Realize χ (Sum.elim a ((↑) ∘ c)) ↔ E₁.Realize χ (Sum.elim a ((↑) ∘ c)) := by
  classical
  have key {E₀ E₁ : R.Frame N} (h₀ : E.IsShift (E.loose W D) s E₀)
      (h₁ : E.IsShift (E.loose W D) s E₁) (ht₁ : E₁.Realize χ (Sum.elim a ((↑) ∘ c))) :
      E₀.Realize χ (Sum.elim a ((↑) ∘ c)) := by
    by_contra ht₀
    obtain ⟨F, hF⟩ := h.exists_shatter h₀ h₁ I
    let b (j : I) (u : W) : N × Option (I ⊕ Set I) :=
      (u, if (u : N) ∈ D then none else some (.inl j))
    have hb (J : Set I) (j : I) (u : W) : ((u : N), if (u : N) ∈ D then none else
        if (u : N) ∈ W then some (Sum.inl j) else some (Sum.inr J)) = b j u := by
      simp [b]
    refine hc ⟨_, F, fun J i => (a i, if a i ∈ D then none else some (.inr J)), b, fun j => ?_,
      fun u hu j j' => by simp [b, hu], fun J j => ?_⟩
    · have := (hF Set.univ j).trans (by simpa using h₁.on_embeds h.closed)
      convert this using 1
      exact funext fun u => (hb Set.univ j u).symm
    · have hv : Sum.elim (fun i => (a i, if a i ∈ D then none else some (.inr J))) (b j ∘ c) =
          (fun u : N => (u, if u ∈ D then none else if u ∈ W then some (Sum.inl j) else
            some (Sum.inr J))) ∘ Sum.elim a ((↑) ∘ c) := by
        funext x
        rcases x with i | y
        · refine Prod.ext rfl ?_
          by_cases hi : a i ∈ D
          · simp [hi]
          · have hi' : a i ∉ W := (ha i).resolve_right hi
            simp [hi, hi']
        · exact (hb J j (c y)).symm
      rw [hv, (hF J j).realize_iff hχ]
      by_cases hj : j ∈ J
      · simp only [hj, ite_true, ht₁]
      · simp only [hj, ite_false, ht₀]
  exact ⟨key h₁ h₀, key h₀ h₁⟩

/-- Two frames on one set with the same functions, seen from one tuple. -/
theorem sameView_of_mv_eq {N : Type*} {F F' : R.Frame N} (hmv : F'.mv = F.mv) {γ : Type*}
    {Θ : Finset (List ℕ × γ)} {K : ℕ} {H : ℝ} {v : γ → N}
    (near : ∀ p ∈ Θ, ∀ q ∈ Θ, F.comp (F.at v p) (F.at v q) → F'.comp (F.at v p) (F.at v q) ∧
      ∀ k ≤ K, F'.col k (F.at v p) (F.at v q) = F.col k (F.at v p) (F.at v q))
    (far : ∀ p ∈ Θ, ∀ q ∈ Θ, ¬F.comp (F.at v p) (F.at v q) → F'.comp (F.at v p) (F.at v q) →
      H < ‖R.val 0 (F'.col 0 (F.at v p) (F.at v q))‖) : F.SameView F' Θ K H v v := by
  have h (p : List ℕ × γ) : F'.at v p = F.at v p := by rw [Frame.at, hmv, Frame.at]
  exact ⟨fun p _ q _ => by rw [h, h], fun p hp q hq => by rw [h, h]; exact near p hp q hq,
    fun p hp q hq => by rw [h, h]; exact far p hp q hq⟩

/-- If `χ(x; c)` has no pattern and the group of positions is connected, then its truth does not
depend on the position of the loose points. -/
theorem Splits.realize_iff_of_preconnectedSpace [PreconnectedSpace P] (h : E.Splits W D)
    (h₀ : E.IsShift (E.loose W D) s E₀) (h₁ : E.IsShift (E.loose W D) s' E₁) (hχ : χ.IsQF)
    (ha : ∀ i, a i ∈ Wᶜ ∪ D) (hc : ¬E.HasPatternOver h.closed D χ c I) :
    E₀.Realize χ (Sum.elim a ((↑) ∘ c)) ↔ E₁.Realize χ (Sum.elim a ((↑) ∘ c)) := by
  have hS := h.mem_loose_iff
  have hex (q : P) : ∃ F, E.IsShift (E.loose W D) q F :=
    let ⟨F, hF, _⟩ := E.exists_isShift hS q (fun _ _ _ => False) (fun _ _ _ => 0)
      fun _ _ _ hf => hf.elim
    ⟨F, hF⟩
  choose F hF using hex
  have key : IsLocallyConstant fun q => (F q).Realize χ (Sum.elim a ((↑) ∘ c)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun p₀ => ?_
    obtain ⟨Θ, K, H, hΘ⟩ := exists_forall_realize_iff.{w, w} hχ
    let v : α ⊕ β → N := Sum.elim a ((↑) ∘ c)
    have hX : (E.at v '' Θ).Finite := Θ.finite_toSet.image _
    have hev : ∀ᶠ q in 𝓝 p₀, ∀ x ∈ E.at v '' Θ, ∀ y ∈ E.at v '' Θ, ∀ k ∈ Set.Iic K, ∀ g : G k,
        ‖E.pos y - E.pos x - q - R.val k g‖ ≤ rad k →
          ‖E.pos y - E.pos x - p₀ - R.val k g‖ ≤ rad k :=
      (eventually_all_finite hX).2 fun x _ => (eventually_all_finite hX).2 fun y _ =>
        (eventually_all_finite (Set.finite_Iic K)).2 fun k _ => R.eventually_norm_le k _ p₀
    filter_upwards [hev] with q hq
    -- the loose points at `p₀` with the colours that they have at `q`, as far as `χ` can see them
    obtain ⟨F', hF', hcol⟩ := E.exists_isShift hS p₀
      (fun k x y => k ≤ K ∧ x ∈ E.at v '' Θ ∧ y ∈ E.at v '' Θ) (fun k x y => (F q).col k x y)
      fun k x y hp hx hy hxy => by
        have := (hF q).norm_le hS k hx hy hxy
        rw [← sub_sub] at this ⊢
        exact hq x hp.2.1 y hp.2.2 k hp.1 _ this
    refine propext ((hΘ (F q) F' v v (sameView_of_mv_eq (hF'.mv.trans (hF q).mv.symm)
      (fun p hp p' hp' hpp' => ?_) fun p hp p' hp' hpp' hpp'' => ?_)).trans
        (h.realize_iff_of_isShift hF' (hF p₀) hχ ha hc))
    · rw [(hF q).at_eq, (hF q).at_eq] at hpp' ⊢
      rw [(hF q).comp] at hpp'
      rw [hF'.comp]
      refine ⟨hpp', fun k hk => ?_⟩
      have hx : E.at v p ∈ E.at v '' Θ := ⟨p, hp, rfl⟩
      have hy : E.at v p' ∈ E.at v '' Θ := ⟨p', hp', rfl⟩
      generalize E.at v p = x at *
      generalize E.at v p' = y at *
      by_cases hx' : x ∈ E.loose W D <;> by_cases hy' : y ∈ E.loose W D
      · rw [hF'.col k x y (iff_of_true hx' hy'), (hF q).col k x y (iff_of_true hx' hy')]
      · exact hcol k x y ⟨hk, hx, hy⟩ hx' hy'
      · have hyx := E.comp_equiv.symm hpp'
        rw [F'.col_symm k y x (hF'.comp ▸ hyx), (F q).col_symm k y x ((hF q).comp ▸ hyx),
          hcol k y x ⟨hk, hy, hx⟩ hy' hx']
      · rw [hF'.col k x y (iff_of_false hx' hy'), (hF q).col k x y (iff_of_false hx' hy')]
    · rw [(hF q).comp] at hpp'
      rw [hF'.comp] at hpp''
      exact (hpp' hpp'').elim
  exact ((h.realize_iff_of_isShift h₀ (hF s) hχ ha hc).trans
    (iff_of_eq (key.apply_eq_of_preconnectedSpace s s'))).trans
      (h.realize_iff_of_isShift (hF s') h₁ hχ ha hc)

/-- If the points of `S` are translated far away from the other points, then they look as if they
were cut off, as far as the quantifier-free formula `χ` is concerned. -/
theorem exists_realize_iff_cut (hR : ¬R.conn) (hP : ∀ r : ℝ, ∃ p : P, r < ‖p‖) (E : R.Frame N)
    {S : Set N} (hS : ∀ n x, E.comp x (E.mv n x) → (x ∈ S ↔ E.mv n x ∈ S)) {γ : Type*}
    {χ : R.lang.Formula γ} (hχ : χ.IsQF) (v : γ → N) :
    ∃ q F, E.IsShift S q F ∧ (F.Realize χ v ↔ (E.cut hR S).Realize χ v) := by
  obtain ⟨Θ, K, H, hΘ⟩ := exists_forall_realize_iff.{w, w} hχ
  have hX : (E.at v '' Θ).Finite := Θ.finite_toSet.image _
  obtain ⟨C, hC⟩ := ((hX.prod hX).image fun z => ‖E.pos z.2 - E.pos z.1‖).bddAbove
  obtain ⟨q, hq⟩ := hP (C + H + 1)
  obtain ⟨F, hF, -⟩ := E.exists_isShift hS q (fun _ _ _ => False) (fun _ _ _ => 0)
    fun _ _ _ hf => hf.elim
  refine ⟨q, F, hF, (hΘ (E.cut hR S) F v v (sameView_of_mv_eq (F := E.cut hR S) hF.mv
    (fun p hp p' hp' h => ?_) fun p hp p' hp' h h' => ?_)).symm⟩
  · exact ⟨hF.comp ▸ h.1, fun k _ => hF.col k _ _ h.2⟩
  · rw [hF.comp] at h'
    change H < ‖R.val 0 (F.col 0 (E.at v p) (E.at v p'))‖
    have hx : E.at v p ∈ E.at v '' Θ := ⟨p, hp, rfl⟩
    have hy : E.at v p' ∈ E.at v '' Θ := ⟨p', hp', rfl⟩
    replace h : ¬(E.at v p ∈ S ↔ E.at v p' ∈ S) := fun e => h ⟨h', e⟩
    change E.comp (E.at v p) (E.at v p') at h'
    generalize E.at v p = x at *
    generalize E.at v p' = y at *
    have key {x y : N} (hx : x ∈ E.at v '' Θ) (hy : y ∈ E.at v '' Θ) (hxS : x ∈ S) (hyS : y ∉ S)
        (hxy : E.comp x y) : H < ‖R.val 0 (F.col 0 x y)‖ := by
      have h₁ := hF.norm_le hS 0 hxS hyS hxy
      have h₂ : ‖E.pos y - E.pos x‖ ≤ C := hC ⟨(x, y), ⟨hx, hy⟩, rfl⟩
      generalize R.val 0 (F.col 0 x y) = e at h₁ ⊢
      have h₃ := norm_sub_le (E.pos y - E.pos x - (E.pos y - (E.pos x + q) - e)) e
      have h₄ := norm_sub_le (E.pos y - E.pos x) (E.pos y - (E.pos x + q) - e)
      rw [show E.pos y - E.pos x - (E.pos y - (E.pos x + q) - e) - e = q by abel] at h₃
      rw [rad_zero] at h₁
      linarith
    by_cases hxS : x ∈ S
    · exact key hx hy hxS (fun hyS => h (iff_of_true hxS hyS)) h'
    · have hyS : y ∈ S := by_contra fun hyS => h (iff_of_false hxS hyS)
      have hyx := E.comp_equiv.symm h'
      have := key hy hx hyS hxS hyx
      rwa [F.col_symm 0 y x (hF.comp ▸ hyx), map_neg, norm_neg]

/-- **A formula without a pattern does not see the loose points.** Suppose that the group of
positions is connected and unbounded, and that structures may have several components. Let the frame
`E` split into the parts `W` and `Wᶜ ∪ D`, let `a` be a tuple from the second part and `c` a tuple
from `W`. If the quantifier-free formula `χ(x; c)` has no pattern over `D`, then its truth at `a`
does not change when the loose points are cut off from `W`. -/
theorem Splits.realize_iff_cut [PreconnectedSpace P] (hR : ¬R.conn)
    (hP : ∀ r : ℝ, ∃ p : P, r < ‖p‖) (h : E.Splits W D) (hχ : χ.IsQF) (ha : ∀ i, a i ∈ Wᶜ ∪ D)
    (hc : ¬E.HasPatternOver h.closed D χ c I) :
    E.Realize χ (Sum.elim a ((↑) ∘ c)) ↔
      (E.cut hR (E.loose W D)).Realize χ (Sum.elim a ((↑) ∘ c)) := by
  obtain ⟨q, F, hF, hiff⟩ := E.exists_realize_iff_cut hR hP h.mem_loose_iff hχ
    (Sum.elim a ((↑) ∘ c))
  exact (h.realize_iff_of_preconnectedSpace (.refl E _) hF hχ ha hc).trans hiff

end Pattern

end Rounding.Frame

end Rounded
