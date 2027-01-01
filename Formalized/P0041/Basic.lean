module

public import Formalized.Common.Hyperimaginary
public import Formalized.Common.Rounded.Monster
import Formalized.Common.Rounded.Glue

/-!
# Free extensions

Let `R` be a rounding with only one component, for example the circle, and let `𝕄` be a monster
model of the theory of rounded structures, with a frame `F` (see
`Formalized.Common.Rounded.Monster`). A set is called small if it is in bijection with a type in
`Type`.

* `P0041.IsBig`: these assumptions.
* `P0041.Fix`: the automorphisms that fix a given set and preserve the positions.
* `P0041.exists_free`: a small closed set can be moved away from itself over a closed subset such
  that all new colours are given by a fixed rounding of the differences of the positions. This
  follows from the lemma on gluing in Section 2 of the paper.
-/

@[expose] public noncomputable section

namespace P0041

open Cardinal FirstOrder Language Rounded

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G} {𝕄 : Type 1} [R.lang.Structure 𝕄]

/-- The standing assumptions on a model with the frame `F`: there is only one component, and the
structure is a monster model. -/
structure IsBig (F : R.Frame 𝕄) : Prop where
  conn : R.conn
  fits : F.Fits
  isMonster : R.lang.IsMonster univ.{0, 1} 𝕄

/-- The automorphisms that fix all elements of `B` and preserve the position of every element. If
`B` is not empty, then the second condition follows from the first one. -/
def Fix (F : R.Frame 𝕄) (B : Set 𝕄) : Set (𝕄 ≃[R.lang] 𝕄) :=
  {σ | (∀ x ∈ B, σ x = x) ∧ ∀ x, F.pos (σ x) = F.pos x}

/-- We choose a colour of every precision for every position. -/
def rd (R : Rounding P G) (k : ℕ) (p : P) : G k := (R.exists_round k p).choose

/-- The error of the chosen colour is at most `rad k`. -/
theorem norm_sub_rd_le (R : Rounding P G) (k : ℕ) (p : P) : ‖p - R.val k (rd R k p)‖ ≤ rad k :=
  (R.exists_round k p).choose_spec

/-- In a frame the colours of pairs that do not occur in the conditions on arrows may be replaced by
other rounded differences of positions. Here `q x y` says that the colours of the pair `(x, y)` are
replaced. -/
theorem exists_recolour {Z : Type*} (E : R.Frame Z) (q : Z → Z → Prop) (hq : ∀ x y, q x y → q y x)
    (c : ∀ k, Z → Z → G k) (hc : ∀ k x y, q x y → c k y x = -c k x y)
    (hc' : ∀ k x y, q x y → ‖E.pos y - E.pos x - R.val k (c k x y)‖ ≤ rad k)
    (h₁ : ∀ x, ¬q x x) (h₂ : ∀ n x, ¬q x (E.mv n x)) (h₃ : ∀ n m x, ¬q (E.mv n x) (E.mv m x)) :
    ∃ E' : R.Frame Z, E'.mv = E.mv ∧ E'.comp = E.comp ∧ E'.pos = E.pos ∧
      (∀ k x y, q x y → E'.col k x y = c k x y) ∧
      ∀ k x y, ¬q x y → E'.col k x y = E.col k x y := by
  classical
  have h (k x y) (h : ¬q x y) : (if q x y then c k x y else E.col k x y) = E.col k x y :=
    ite_eq_right h
  exact ⟨{ E with
    col := fun k x y => if q x y then c k x y else E.col k x y
    col_self := fun k x => (h k x x (h₁ x)).trans (E.col_self k x)
    col_symm := fun k x y hxy => by
      by_cases hq' : q x y
      · rw [ite_eq_left (hq x y hq'), ite_eq_left hq', hc k x y hq']
      · rw [h k x y hq', h k y x fun h' => hq' (hq y x h'), E.col_symm k x y hxy]
    err := fun k x y hxy hne hx hy => by
      by_cases hq' : q x y
      · rw [ite_eq_left hq']
        exact hc' k x y hq'
      · rw [h k x y hq']
        exact E.err k x y hxy hne hx hy
    err_arrow := fun k n x hx hne => by
      rw [h k _ _ (h₂ n x)]
      exact E.err_arrow k n x hx hne
    pair := fun n k m l x hn hm hn' hm' => by
      rw [h k _ _ (h₂ n x), h l _ _ (h₂ m x), h _ _ _ (h₃ n m x)]
      exact E.pair n k m l x hn hm hn' hm' }, rfl, rfl, rfl, fun _ _ _ hq' => ite_eq_left hq',
    fun k x y hq' => h k x y hq'⟩

/-- **Free extensions.** Let `B ⊆ Y` be closed, let `Y` be small and not empty, and let `s` be a
position, where `s = 0` if `B` is not empty. Some automorphism `τ` fixes the elements of `B`,
translates the positions by `s`, and moves every element of `Y` that does not lie in `B` out of `Y`,
such that the colours between old and new elements are given by the chosen rounding. -/
theorem exists_free [ProperSpace P] [Nonempty 𝕄] [𝕄 ⊨ R.theory] {F : R.Frame 𝕄} (hF : IsBig F)
    {B Y : Set 𝕄} [Small.{0} Y] (hB : F.Closed B) (hY : F.Closed Y) (hBY : B ⊆ Y)
    (hY₀ : Y.Nonempty) (s : P) (hs : B.Nonempty → s = 0) :
    ∃ τ : 𝕄 ≃[R.lang] 𝕄, (∀ x ∈ B, τ x = x) ∧ (∀ x, F.pos (τ x) = F.pos x + s) ∧
      ∀ x ∈ Y, x ∉ B → τ x ∉ Y ∧
        ∀ y ∈ Y, y ∉ B → ∀ k, F.col k y (τ x) = rd R k (F.pos x + s - F.pos y) := by
  classical
  -- a frame `E` on `Y × Bool` that contains two copies of `Y` with the common part `B`
  let D : R.Frame Y := F.on hY
  have hDmv (n : ℕ) (y : Y) : (D.mv n y : 𝕄) = F.mv n y := rfl
  let i : Bool → Y → Y × Bool := fun l y => (y, l && decide ((y : 𝕄) ∉ B))
  let mv : ℕ → Y × Bool → Y × Bool := fun n z =>
    (D.mv n z.1, z.2 && decide ¬((D.mv n z.1 : 𝕄) ∈ B ∧ (z.1 : 𝕄) ∉ B))
  let pos : Y × Bool → P := fun z => F.pos z.1 + if z.2 then s else 0
  have hfix (n : ℕ) (z : Y × Bool) (h : D.mv n z.1 = z.1) : mv n z = z :=
    Prod.ext h (by simp [mv, h])
  have hmv (l : Bool) (n : ℕ) (x : Y) : i l (D.mv n x) = mv n (i l x) := by
    refine Prod.ext rfl ?_
    by_cases hx : (x : 𝕄) ∈ B
    · have : (D.mv n x : 𝕄) ∈ B := hB n x hx
      simp [i, mv, hx, this]
    · simp [i, mv, hx]
  have hpos (l : Bool) (x y : Y) : pos (i l y) - pos (i l x) = D.pos y - D.pos x := by
    rcases B.eq_empty_or_nonempty with hB₀ | hB₀
    · simp only [pos, i, hB₀, Set.mem_empty_iff_false, not_false_eq_true, decide_true,
        Bool.and_true, add_sub_add_right_eq_sub]
      rfl
    · simp only [pos, hs hB₀, ite_self, add_zero]
      rfl
  obtain ⟨E₀, hmv₀, hcomp₀, hpos₀, hE₀⟩ := R.exists_glue (Λ := Bool) (N := fun _ => Y)
    (fun _ => D) i mv (fun _ _ => True) pos
    ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩ (fun _ _ _ => trivial)
    (D.acyclic.of_map Prod.fst (fun _ _ => rfl) hfix)
    (fun n m z h hne => D.index_inj n m z.1 (congrArg Prod.fst h) fun e => hne (hfix n z e))
    (fun l x y h => congrArg Prod.fst h) hmv
    (fun l x y => iff_of_true trivial (F.comp_of_conn hF.conn _ _))
    (fun l x y _ => hpos l x y) fun l l' x y x' y' h h' _ k => by
      obtain rfl : x = x' := congrArg Prod.fst h
      obtain rfl : y = y' := congrArg Prod.fst h'
      rfl
  -- the colours between the two copies are changed to the chosen ones
  let q : Y × Bool → Y × Bool → Prop := fun z z' => z.2 ≠ z'.2 ∧ (z.1 : 𝕄) ∉ B ∧ (z'.1 : 𝕄) ∉ B
  let c : ∀ k, Y × Bool → Y × Bool → G k := fun k z z' =>
    if z.2 then -rd R k (pos z - pos z') else rd R k (pos z' - pos z)
  have hmvq (n : ℕ) (z : Y × Bool) (h : ((mv n z).1 : 𝕄) ∉ B) : (mv n z).2 = z.2 := by
    have h' : (D.mv n z.1 : 𝕄) ∉ B := h
    simp [mv, h']
  obtain ⟨E, hEmv, hEcomp, hEpos, hEq, hEq'⟩ := exists_recolour E₀ q
    (fun z z' h => ⟨h.1.symm, h.2.2, h.2.1⟩) c
    (by
      rintro k ⟨y, b⟩ ⟨y', b'⟩ ⟨h, -⟩
      cases b <;> cases b' <;> simp_all [c])
    (by
      rintro k ⟨y, b⟩ ⟨y', b'⟩ -
      rw [hpos₀]
      cases b
      · exact norm_sub_rd_le R k _
      · have := norm_sub_rd_le R k (pos (y, true) - pos (y', b'))
        rw [← norm_neg] at this
        refine le_of_eq_of_le (congrArg _ ?_) this
        simp only [c, ite_true, map_neg]
        abel)
    (fun z h => h.1 rfl)
    (fun n z h => h.1 (by rw [hmv₀] at h ⊢; exact (hmvq n z h.2.2).symm))
    fun n m z h => h.1 (by rw [hmv₀] at h ⊢; rw [hmvq n z h.2.1, hmvq m z h.2.2])
  have hE (l : Bool) : D.Embeds E (i l) := by
    refine ⟨(hE₀ l).injective, fun n x => ?_, fun x y => ?_, fun k x y hxy => ?_⟩
    · rw [hEmv]
      exact (hE₀ l).mv n x
    · rw [hEcomp]
      exact (hE₀ l).comp x y
    · refine (hEq' k _ _ fun h => h.1 ?_).trans ((hE₀ l).col k x y hxy)
      simp [i, h.2.1, h.2.2]
  -- `E` embeds into the monster model over the first copy
  have hκ : ℵ₀ ≤ univ.{0, 1} := aleph0_lt_univ.le
  obtain ⟨j, hj, hj'⟩ := Rounding.Frame.exists_embeds hF.isMonster.isSaturated hκ hF.fits E
    (lift_mk_lt_lift_univ (Y × Bool)) (lift_mk_lt_lift_univ Y)
    ((hE false).alike (F.on_embeds hY))
  -- the two copies are conjugate
  obtain ⟨τ, hτ⟩ := ((F.on_embeds hY).alike (hj.trans (hE true))).exists_equiv hF.isMonster hF.fits
    (lift_mk_lt_lift_univ Y)
  have hi (x : Y) (hx : (x : 𝕄) ∈ B) : i true x = i false x := by simp [i, hx]
  have hi' (x : Y) (hx : (x : 𝕄) ∉ B) : i true x = (x, true) := by simp [i, hx]
  have hτB (x : 𝕄) (hx : x ∈ B) : τ x = x := by
    have := hτ ⟨x, hBY hx⟩
    rw [Function.comp_apply, hi _ hx, hj'] at this
    exact this
  refine ⟨τ, hτB, ?_, fun x hx hxB => ⟨fun hxY => ?_, fun y hy hyB k => ?_⟩⟩
  · obtain ⟨t, ht⟩ := hF.fits.exists_shift hF.conn τ
    obtain ⟨y, hy⟩ := hY₀
    suffices t = s by rwa [this] at ht
    by_cases hyB : y ∈ B
    · rw [hs ⟨y, hyB⟩]
      have := ht y
      rw [hτB y hyB] at this
      exact left_eq_add.1 this
    · have h₁ := hj.pos_sub (x := i false ⟨y, hy⟩) (y := i true ⟨y, hy⟩)
        (by rw [hEcomp, hcomp₀]; trivial)
      have h₂ := ht y
      have h₃ := hτ ⟨y, hy⟩
      rw [Function.comp_apply] at h₃
      rw [hj', ← h₃, h₂, add_sub_cancel_left, hEpos, hpos₀, hi' ⟨y, hy⟩ hyB] at h₁
      simpa [pos, i] using h₁
  · have h₁ := hτ ⟨x, hx⟩
    rw [Function.comp_apply, hi' ⟨x, hx⟩ hxB] at h₁
    have h₂ : j (⟨x, hx⟩, true) = j (i false ⟨τ x, hxY⟩) := by rw [hj', ← h₁]
    exact Bool.noConfusion (congrArg Prod.snd (hj.injective h₂))
  · have h₁ := hτ ⟨x, hx⟩
    rw [Function.comp_apply, hi' ⟨x, hx⟩ hxB] at h₁
    have h₂ : F.col k y (τ x) = E.col k (i false ⟨y, hy⟩) (⟨x, hx⟩, true) := by
      rw [← hj.col k _ _ (by rw [hEcomp, hcomp₀]; trivial), hj', ← h₁]
    rw [h₂, hEq k _ _ ⟨by simp [i], hyB, hxB⟩]
    simp [c, i, pos]

end P0041
