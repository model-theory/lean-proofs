module

public import Formalized.P0059.Theory

/-!
# Stacks of copies of a family

Let `F` be a family of frames on the line, on the set `N`, and let `S` be a closed subset of `N`. A
*stack* consists of countably many copies of `N` that have exactly the points of `S` in common. It
is again a family of frames. Here we have a choice: in the chart of a point of `S`, the copy with
the number `i` can be shifted by `i * s`, where `s` is a fixed real number. The stacks are used in
`Formalized.P0059.Copies`.

* `P0059.roundUp`: the colour that belongs to a difference of positions. It does not change if the
  difference becomes a little larger (`P0059.eventually_roundUp_add`).
* `P0059.Stack`, `P0059.layer`: the points of a stack, and the copies of `N` in it.
* `P0059.exists_stackFrame`: the construction of one chart of a stack.
* `P0059.IsStack`, `P0059.exists_isStack`: the stack as a family of frames.
-/

@[expose] public noncomputable section

namespace P0059

open Rounded FirstOrder Language Filter Topology

/-! ### Rounding that is continuous from the right -/

/-- The colour of precision `k` whose value is closest to `t`. If there are two of them, it is the
larger one. So the function is continuous from the right. -/
def roundUp (k : ℕ) (t : ℝ) : ℤ := round (t / (2 * rad k))

/-- The value of the colour differs from `t` by at most `rad k`. -/
theorem norm_sub_roundUp_le (k : ℕ) (t : ℝ) : ‖t - line.val k (roundUp k t)‖ ≤ rad k := by
  have hk := rad_pos k
  have h := abs_sub_round (t / (2 * rad k))
  have hs : t - round (t / (2 * rad k)) * (2 * rad k) =
      (t / (2 * rad k) - round (t / (2 * rad k))) * (2 * rad k) := by
    field_simp
  rw [line_val, Real.norm_eq_abs, roundUp, hs, abs_mul, abs_of_pos (by positivity : 0 < 2 * rad k)]
  nlinarith

/-- A sufficiently small shift to the right does not change the colour. -/
theorem eventually_roundUp_add (k : ℕ) (t : ℝ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), roundUp k (t + s) = roundUp k t := by
  have hk := rad_pos k
  have h₁ := Int.lt_floor_add_one (t / (2 * rad k) + 1 / 2)
  have h₂ := Int.floor_le (t / (2 * rad k) + 1 / 2)
  have h₃ : 0 < (⌊t / (2 * rad k) + 1 / 2⌋ + 1 - (t / (2 * rad k) + 1 / 2)) * (2 * rad k) :=
    mul_pos (by linarith) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT h₃] with s hs
  have h₄ : 0 < s / (2 * rad k) := div_pos hs.1 (by positivity)
  have h₅ : s / (2 * rad k) < ⌊t / (2 * rad k) + 1 / 2⌋ + 1 - (t / (2 * rad k) + 1 / 2) :=
    (div_lt_iff₀ (by positivity)).2 hs.2
  rw [roundUp, roundUp, round_eq, round_eq, add_div, Int.floor_eq_iff]
  constructor <;> linarith

/-- The value of the colour of a large number is large. -/
theorem lt_norm_roundUp {H t : ℝ} (h : H + 1 < t) : H < ‖line.val 0 (roundUp 0 t)‖ := by
  have h₁ := norm_sub_roundUp_le 0 t
  have h₂ := norm_sub_norm_le t (line.val 0 (roundUp 0 t))
  have h₃ := le_abs_self t
  rw [rad_zero] at h₁
  rw [Real.norm_eq_abs t] at h₂
  linarith

/-! ### The points of a stack -/

section Stack

variable {N : Type*} {S : Set N}

/-- The points of the **stack** of copies of `N` over `S`: the copies are numbered by natural
numbers, and they have exactly the points of `S` in common. A point consists of a point `base` of
`N` and of the number `idx` of the copy. For the points of `S` this number is `0`. -/
@[ext] structure Stack (S : Set N) where
  /-- The point of `N`. -/
  base : N
  /-- The number of the copy. -/
  idx : ℕ
  idx_eq : base ∈ S → idx = 0

open Classical in
/-- The point `x` in the copy of `N` with the number `i`. -/
def layer (S : Set N) (i : ℕ) (x : N) : Stack S where
  base := x
  idx := if x ∈ S then 0 else i
  idx_eq h := ite_eq_left h

@[simp] theorem layer_base (i : ℕ) (x : N) : (layer S i x).base = x := rfl

theorem layer_idx (i : ℕ) {x : N} (hx : x ∉ S) : (layer S i x).idx = i := ite_eq_right hx

theorem layer_injective (i : ℕ) : Function.Injective (layer S i) := fun _ _ h =>
  congrArg Stack.base h

/-- The points of `S` belong to all copies. -/
theorem layer_eq (i l : ℕ) {x : N} (hx : x ∈ S) : layer S i x = layer S l x :=
  Stack.ext rfl ((ite_eq_left hx).trans (ite_eq_left hx).symm)

/-- The two points belong to a common copy of `N`. -/
def Stack.Common (z w : Stack S) : Prop := z.base ∈ S ∨ w.base ∈ S ∨ z.idx = w.idx

theorem Stack.Common.symm {z w : Stack S} (h : z.Common w) : w.Common z := by
  rcases h with h | h | h
  exacts [.inr (.inl h), .inl h, .inr (.inr h.symm)]

/-- Two points of a common copy are equal if they stand for the same point of `N`. -/
theorem Stack.Common.ext {z w : Stack S} (h : z.Common w) (e : z.base = w.base) : z = w := by
  refine Stack.ext e ?_
  by_cases hz : z.base ∈ S
  · rw [z.idx_eq hz, w.idx_eq (e ▸ hz)]
  · exact (h.resolve_left hz).resolve_left (e ▸ hz)

theorem common_layer (i : ℕ) (x y : N) : (layer S i x).Common (layer S i y) := by
  by_cases hx : x ∈ S
  · exact .inl hx
  by_cases hy : y ∈ S
  · exact .inr (.inl hy)
  · exact .inr (.inr ((layer_idx i hx).trans (layer_idx i hy).symm))

/-- The functions on the stack: every copy is closed under them. -/
def stackMove (S : Set N) (mv : ℕ → N → N) (n : ℕ) (z : Stack S) : Stack S :=
  layer S z.idx (mv n z.base)

/-- If `S` is closed, then the copies of `N` are embedded. -/
theorem layer_move {mv : ℕ → N → N} (hS : ∀ n, ∀ x ∈ S, mv n x ∈ S) (i n : ℕ) (x : N) :
    layer S i (mv n x) = stackMove S mv n (layer S i x) := by
  by_cases hx : x ∈ S
  · exact layer_eq _ _ (hS n x hx)
  · rw [stackMove, layer_idx i hx, layer_base]

/-! ### One chart of a stack -/

/-- **The frame on a stack.** Let `C` be a frame on `N` in which `S` is closed. Components and
positions on the stack are given. If two different points of one copy are in one component, then
they are so in `C`, with the same difference of the positions. Then there is a frame on the stack in
which the functions act on every copy as in `C`. It has the given components and, inside of every
copy, the colours of `C`. Between two copies the colours are the rounded differences of the given
positions. All conditions of a frame follow from those for `C`, because every arrow stays in its
copy. -/
theorem exists_stackFrame (C : line.Frame N) (hS : C.Closed S) {comp : Stack S → Stack S → Prop}
    {pos : Stack S → ℝ} (hcomp : Equivalence comp)
    (h : ∀ z w, comp z w → z.Common w →
      z = w ∨ C.comp z.base w.base ∧ pos w - pos z = C.pos w.base - C.pos z.base) :
    ∃ D : line.Frame (Stack S), D.mv = stackMove S C.mv ∧ D.comp = comp ∧
      (∀ k z w, z.Common w → D.col k z w = C.col k z.base w.base) ∧
      ∀ k z w, ¬z.Common w → z.idx < w.idx → D.col k z w = roundUp k (pos w - pos z) := by
  classical
  let c (k : ℕ) (z w : Stack S) : ℤ :=
    if z.Common w then C.col k z.base w.base
    else if z.idx < w.idx then roundUp k (pos w - pos z) else -roundUp k (pos z - pos w)
  have hc₁ {k : ℕ} {z w : Stack S} (hc : z.Common w) : c k z w = C.col k z.base w.base :=
    ite_eq_left hc
  have hc₂ {k : ℕ} {z w : Stack S} (hc : ¬z.Common w) (hl : z.idx < w.idx) :
      c k z w = roundUp k (pos w - pos z) := (ite_eq_right hc).trans (ite_eq_left hl)
  have hc₃ {k : ℕ} {z w : Stack S} (hc : ¬z.Common w) (hl : w.idx < z.idx) :
      c k z w = -roundUp k (pos z - pos w) := (ite_eq_right hc).trans (ite_eq_right hl.not_gt)
  -- arrows of the stack are arrows of `C`
  have hmove {n : ℕ} {z w : Stack S} (hc : z.Common w) (e : C.mv n z.base = w.base) :
      stackMove S C.mv n z = w := by
    refine Stack.Common.ext ?_ e
    by_cases hw : w.base ∈ S
    · exact .inr (.inl hw)
    · have hz : z.base ∉ S := fun hz => hw (e ▸ hS n _ hz)
      exact .inr (.inr ((layer_idx _ (by rwa [e])).trans ((hc.resolve_left hz).resolve_left hw)))
  have hfix {n : ℕ} {z : Stack S} (e : C.mv n z.base = z.base) : stackMove S C.mv n z = z :=
    hmove (.inr (.inr rfl)) e
  have harr (n : ℕ) (z : Stack S) : z.Common (stackMove S C.mv n z) := by
    by_cases hz : C.mv n z.base ∈ S
    · exact .inr (.inl hz)
    · exact .inr (.inr (layer_idx _ hz).symm)
  have key {n : ℕ} {z : Stack S} (hz : comp z (stackMove S C.mv n z))
      (hne : stackMove S C.mv n z ≠ z) : C.comp z.base (C.mv n z.base) ∧
        pos (stackMove S C.mv n z) - pos z = C.pos (C.mv n z.base) - C.pos z.base :=
    (h _ _ hz (harr n z)).resolve_left hne.symm
  let D : line.Frame (Stack S) :=
    { mv := stackMove S C.mv
      comp := comp
      pos := pos
      col := c
      comp_equiv := hcomp
      comp_of_conn := False.elim
      acyclic := C.acyclic.of_map Stack.base (fun _ _ => rfl) fun _ _ => hfix
      index_inj := fun n m z e hne =>
        C.index_inj n m z.base (congrArg Stack.base e) fun e' => hne (hfix e')
      col_self := fun k z => (hc₁ (.inr (.inr rfl))).trans (C.col_self k _)
      col_symm := fun k z w hzw => by
        by_cases hc : z.Common w
        · rw [hc₁ hc, hc₁ hc.symm]
          rcases h z w hzw hc with rfl | ⟨h₁, -⟩
          · rw [C.col_self, neg_zero]
          · exact C.col_symm k _ _ h₁
        · have hc' : ¬w.Common z := fun h' => hc h'.symm
          rcases lt_or_gt_of_ne (fun e => hc (.inr (.inr e)) : z.idx ≠ w.idx) with hl | hl
          · rw [hc₂ hc hl, hc₃ hc' hl]
          · rw [hc₃ hc hl, hc₂ hc' hl, neg_neg]
      err := fun k z w hzw hne hz hw => by
        by_cases hc : z.Common w
        · obtain ⟨h₁, h₂⟩ := (h z w hzw hc).resolve_left hne
          rw [hc₁ hc, h₂]
          exact C.err k _ _ h₁ (fun e => hne (hc.ext e)) (fun n e => hz n (hmove hc e))
            fun n e => hw n (hmove hc.symm e)
        · rcases lt_or_gt_of_ne (fun e => hc (.inr (.inr e)) : z.idx ≠ w.idx) with hl | hl
          · rw [hc₂ hc hl]
            exact norm_sub_roundUp_le k _
          · rw [hc₃ hc hl, map_neg, ← norm_neg]
            refine le_of_eq_of_le (congrArg _ ?_) (norm_sub_roundUp_le k (pos z - pos w))
            abel
      err_arrow := fun k n z hz hne => by
        obtain ⟨h₁, h₂⟩ := key hz hne
        rw [hc₁ (harr n z), h₂]
        exact C.err_arrow k n z.base h₁ fun e => hne (hfix e)
      pair := fun n k m l z hn hm hne hne' => by
        have hnm : (stackMove S C.mv n z).Common (stackMove S C.mv m z) := common_layer _ _ _
        rw [hc₁ (harr n z), hc₁ (harr m z), hc₁ hnm]
        exact C.pair n k m l z.base (key hn hne).1 (key hm hne').1 (fun e => hne (hfix e))
          fun e => hne' (hfix e) }
  exact ⟨D, rfl, rfl, fun _ _ _ => hc₁, fun _ _ _ => hc₂⟩

/-! ### The stack as a family of frames -/

/-- The point `x` is *tight* in the frame `C`: its component contains a point of `S`. -/
def Tight (C : line.Frame N) (S : Set N) (x : N) : Prop := ∃ q ∈ S, C.comp x q

theorem tight_iff {C : line.Frame N} {x y : N} (h : C.comp x y) : Tight C S x ↔ Tight C S y :=
  ⟨fun ⟨q, hq, h'⟩ => ⟨q, hq, C.comp_equiv.trans (C.comp_equiv.symm h) h'⟩,
    fun ⟨q, hq, h'⟩ => ⟨q, hq, C.comp_equiv.trans h h'⟩⟩

open Classical in
/-- **The stack of copies of a family.** The family `D` on the stack of copies of `N` over `S`
comes from the family `F` on `N`, with the shift `s`:

* All copies of `N` are embedded.
* In the chart of a point of `S`, two points of the stack are in one component if they are so in
  `N`. The copy with the number `i` is shifted by `i * s`, except for the components that contain a
  point of `S`, which cannot be shifted.
* In the chart of a point outside of `S`, all points of the other copies are isolated. -/
structure IsStack (F : Family line N) (s : ℝ) (D : Family line (Stack S)) : Prop where
  embeds : ∀ i, F.Embeds D (layer S i)
  comp_iff : ∀ p ∈ S, ∀ i z w, (D.chart (layer S i p)).comp z w ↔ (F.chart p).comp z.base w.base
  col_eq : ∀ p ∈ S, ∀ x ∉ S, ∀ y ∉ S, ∀ i j l k, i < l → (F.chart p).comp x y →
    (D.chart (layer S j p)).col k (layer S i x) (layer S l y) = roundUp k
      ((F.chart p).pos y - (F.chart p).pos x + if Tight (F.chart p) S x then 0 else (l - i) * s)
  isolated : ∀ p ∉ S, ∀ y ∉ S, ∀ i l z, i ≠ l → (D.chart (layer S i p)).comp z (layer S l y) →
    z = layer S l y

/-- **Stacks exist**, for every closed set and every shift. -/
theorem exists_isStack (F : Family line N) (hS : F.Closed S) (s : ℝ) :
    ∃ D : Family line (Stack S), IsStack F s D := by
  classical
  have key (ζ : Stack S) : ∃ D : line.Frame (Stack S), D.mv = stackMove S F.mv ∧
      (∀ i p, layer S i p = ζ → (F.chart p).Embeds D (layer S i)) ∧
      (ζ.base ∈ S → (∀ z w, D.comp z w ↔ (F.chart ζ.base).comp z.base w.base) ∧
        ∀ x ∉ S, ∀ y ∉ S, ∀ i l k, i < l → (F.chart ζ.base).comp x y →
          D.col k (layer S i x) (layer S l y) = roundUp k
            ((F.chart ζ.base).pos y - (F.chart ζ.base).pos x +
              if Tight (F.chart ζ.base) S x then 0 else (l - i) * s)) ∧
      (ζ.base ∉ S → ∀ y ∉ S, ∀ l z, ζ.idx ≠ l → D.comp z (layer S l y) → z = layer S l y) := by
    have hS' : (F.chart ζ.base).Closed S := fun n x hx => by
      rw [F.chart_mv]
      exact hS n x hx
    let C := F.chart ζ.base
    by_cases hζ : ζ.base ∈ S
    · -- the parameter belongs to all copies
      let pos (z : Stack S) : ℝ := C.pos z.base + if Tight C S z.base then 0 else z.idx * s
      have hpos {z w : Stack S} (h : C.comp z.base w.base) :
          pos w - pos z = C.pos w.base - C.pos z.base +
            if Tight C S z.base then 0 else (w.idx - z.idx) * s := by
        have ht := tight_iff (S := S) h
        by_cases hz : Tight C S z.base
        · simp only [pos, ite_eq_left hz, ite_eq_left (ht.1 hz)]
          ring
        · simp only [pos, ite_eq_right hz, ite_eq_right (fun h' => hz (ht.2 h'))]
          ring
      obtain ⟨D, hD, hcomp, hcol, hcol'⟩ := exists_stackFrame C hS'
        (comp := fun z w => C.comp z.base w.base) (pos := pos)
        ⟨fun _ => C.comp_equiv.refl _, C.comp_equiv.symm, C.comp_equiv.trans⟩
        (fun z w hzw hc => .inr ⟨hzw, by
          rw [hpos hzw]
          split_ifs with ht
          · rw [add_zero]
          · have hz : z.base ∉ S := fun hz => ht ⟨_, hz, C.comp_equiv.refl _⟩
            have hw : w.base ∉ S := fun hw => ht ⟨_, hw, hzw⟩
            rw [(hc.resolve_left hz).resolve_left hw, sub_self, zero_mul, add_zero]⟩)
      refine ⟨D, by rw [hD, F.chart_mv], ?_, fun _ => ⟨fun z w => by rw [hcomp], ?_⟩,
        fun h => (h hζ).elim⟩
      · rintro i p rfl
        refine ⟨layer_injective i, fun n x => ?_, fun x y => by rw [hcomp]; rfl,
          fun k x y _ => hcol k _ _ (common_layer i x y)⟩
        rw [hD]
        exact layer_move hS' i n x
      · intro x hx y hy i l k hil hxy
        have hc : ¬(layer S i x).Common (layer S l y) := by
          rintro (h | h | h)
          exacts [hx h, hy h, hil.ne ((layer_idx i hx).symm.trans (h.trans (layer_idx l hy)))]
        rw [hcol' k _ _ hc (by rwa [layer_idx i hx, layer_idx l hy]), hpos hxy, layer_idx i hx,
          layer_idx l hy]
        rfl
    · -- the parameter belongs to only one copy, and the points of the others are isolated
      let In (z : Stack S) : Prop := z.base ∈ S ∨ z.idx = ζ.idx
      obtain ⟨D, hD, hcomp, hcol, -⟩ := exists_stackFrame C hS'
        (comp := fun z w => z = w ∨ (In z ∧ In w) ∧ C.comp z.base w.base)
        (pos := fun z => C.pos z.base)
        ⟨fun _ => .inl rfl, fun h => h.imp Eq.symm fun h => ⟨h.1.symm, C.comp_equiv.symm h.2⟩, by
          rintro x y z (rfl | h) (rfl | h')
          exacts [.inl rfl, .inr h', .inr h,
            .inr ⟨⟨h.1.1, h'.1.2⟩, C.comp_equiv.trans h.2 h'.2⟩]⟩
        (fun z w hzw _ => hzw.imp id fun h => ⟨h.2, rfl⟩)
      refine ⟨D, by rw [hD, F.chart_mv], ?_, fun h => (hζ h).elim, fun _ y hy l z hl hz => ?_⟩
      · rintro i p rfl
        have hIn (x : N) : In (layer S i x) := by
          by_cases hx : x ∈ S
          · exact .inl hx
          · exact .inr ((layer_idx i hx).trans (layer_idx i hζ).symm)
        refine ⟨layer_injective i, fun n x => ?_, fun x y => ?_,
          fun k x y _ => hcol k _ _ (common_layer i x y)⟩
        · rw [hD]
          exact layer_move hS' i n x
        · rw [hcomp]
          refine ⟨?_, fun h => .inr ⟨⟨hIn x, hIn y⟩, h⟩⟩
          rintro (e | ⟨-, h⟩)
          · rw [layer_injective i e]
            exact (F.chart p).comp_equiv.refl y
          · exact h
      · rw [hcomp] at hz
        rcases hz with h | ⟨⟨-, h | h⟩, -⟩
        exacts [h, (hy h).elim, (hl (h.symm.trans (layer_idx l hy))).elim]
  choose D hD h₁ h₂ h₃ using key
  refine ⟨⟨stackMove S F.mv, D, hD⟩, fun i => .of_chart fun p => h₁ (layer S i p) i p rfl,
    fun p hp i => (h₂ (layer S i p) hp).1, fun p hp x hx y hy i j l k => ?_,
    fun p hp y hy i l z hil => h₃ (layer S i p) hp y hy l z (by rwa [layer_idx i hp])⟩
  exact (h₂ (layer S j p) hp).2 x hx y hy i l k

end Stack

end P0059
