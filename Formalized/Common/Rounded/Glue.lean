module

public import Formalized.Common.Rounded.Frame

/-!
# Gluing of frames

Let `R` be a rounding, and let frames `F l` on sets `N l` be given (see
`Formalized.Common.Rounded.Frame`). We want to find a frame on a set `Z` that contains all of them.
The pieces `N l` are mapped to `Z` by injective maps, and their images may overlap.

* `Rounded.Rounding.exists_glue`: let functions, components and positions on `Z` be given that
  restrict to those of `F l` on every piece, where the positions may be translated in every
  component. If any two pieces have the same colours on their common pairs, then there is a frame on
  `Z` with the given functions, components and positions that contains all pieces.

The conditions on the colours are inherited from the pieces, because every arrow of `Z` that begins
in a piece stays in this piece. The colours of the pairs that do not lie in one piece are rounded
differences of positions. It is not required that the pieces cover `Z`.
-/

@[expose] public noncomputable section

namespace Rounded

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]

/-- **Gluing of frames.** Frames `F l` on the sets `N l` are glued along injective maps
`i l : N l → Z`. The functions `mv`, the components `comp` and the positions `pos` on `Z` are given.
On every piece they are those of `F l`, where the positions may be translated in every component.
Any two pieces have the same colours on their common pairs. Then there is a frame on `Z` with these
functions, components and positions such that all maps `i l` are embeddings. -/
theorem Rounding.exists_glue (R : Rounding P G) {Λ Z : Type*} {N : Λ → Type*}
    (F : ∀ l, R.Frame (N l)) (i : ∀ l, N l → Z)
    (mv : ℕ → Z → Z) (comp : Z → Z → Prop) (pos : Z → P)
    (comp_equiv : Equivalence comp) (comp_of_conn : R.conn → ∀ x y, comp x y)
    (acyclic : Acyclic mv) (index_inj : ∀ n m x, mv n x = mv m x → mv n x ≠ x → n = m)
    (hi : ∀ l, Function.Injective (i l)) (hmv : ∀ l n x, i l ((F l).mv n x) = mv n (i l x))
    (hcomp : ∀ l x y, comp (i l x) (i l y) ↔ (F l).comp x y)
    (hpos : ∀ l x y, (F l).comp x y → pos (i l y) - pos (i l x) = (F l).pos y - (F l).pos x)
    (hcol : ∀ l l' x y x' y', i l x = i l' x' → i l y = i l' y' → (F l).comp x y →
      ∀ k, (F l).col k x y = (F l').col k x' y') :
    ∃ E : R.Frame Z, E.mv = mv ∧ E.comp = comp ∧ E.pos = pos ∧ ∀ l, (F l).Embeds E (i l) := by
  -- the colours of the pairs that lie in a piece
  have h (k : ℕ) (x y : Z) : ∃ g : G k, (∀ l x' y', i l x' = x → i l y' = y → (F l).comp x' y' →
      g = (F l).col k x' y') ∧ (x = y → g = 0) := by
    by_cases h : ∃ (l : Λ) (x' y' : N l), i l x' = x ∧ i l y' = y ∧ (F l).comp x' y'
    · obtain ⟨l, x', y', rfl, rfl, hxy⟩ := h
      refine ⟨(F l).col k x' y', fun l' x'' y'' hx hy _ =>
        hcol l l' x' y' x'' y'' hx.symm hy.symm hxy k, fun e => ?_⟩
      rw [hi l e, (F l).col_self]
    · exact ⟨0, fun l x' y' hx hy hxy => (h ⟨l, x', y', hx, hy, hxy⟩).elim, fun _ => rfl⟩
  choose c hc hc₀ using h
  have key {l : Λ} {x y : N l} (k : ℕ) (hxy : (F l).comp x y) :
      c k (i l x) (i l y) = (F l).col k x y := hc k _ _ l x y rfl rfl hxy
  let D : R.PreFrame Z :=
    { mv := mv
      comp := comp
      pos := pos
      col := c
      pre := fun _ x y => x = y ∨ ∃ (l : Λ) (x' y' : N l), i l x' = x ∧ i l y' = y
      comp_equiv := comp_equiv
      comp_of_conn := comp_of_conn
      acyclic := acyclic
      index_inj := index_inj
      pre_self := fun _ _ => .inl rfl
      pre_symm := fun _ _ _ => .imp Eq.symm fun ⟨l, x, y, hx, hy⟩ => ⟨l, y, x, hy, hx⟩
      col_self := fun k x => hc₀ k x x rfl
      col_symm := by
        rintro k _ _ (rfl | ⟨l, x, y, rfl, rfl⟩) h
        · rw [hc₀ k _ _ rfl, neg_zero]
        · rw [hcomp] at h
          rw [key k h, key k ((F l).comp_equiv.symm h), (F l).col_symm k x y h]
      err := by
        rintro k _ _ (rfl | ⟨l, x, y, rfl, rfl⟩) h hne hx hy
        · exact (hne rfl).elim
        · rw [hcomp] at h
          rw [key k h, hpos l x y h]
          exact (F l).err k x y h (fun e => hne (congrArg (i l) e))
            (fun n e => hx n (by rw [← hmv, e])) fun n e => hy n (by rw [← hmv, e])
      err_arrow := by
        rintro k n _ (e | ⟨l, x, y, rfl, -⟩) h hne
        · exact (hne e.symm).elim
        · rw [← hmv] at h hne ⊢
          rw [hcomp] at h
          rw [key k h, hpos l _ _ h]
          exact (F l).err_arrow k n x h fun e => hne (congrArg (i l) e)
      pair := by
        rintro n k m k' _ (e | ⟨l, x, y, rfl, -⟩) - hn hm hn' hm'
        · exact (hn' e.symm).elim
        · rw [← hmv] at hn hm hn' hm' ⊢
          rw [← hmv]
          rw [hcomp] at hn hm
          refine ⟨.inr ⟨l, _, _, rfl, rfl⟩, ?_⟩
          rw [key k hn, key k' hm, key _ ((F l).comp_equiv.trans ((F l).comp_equiv.symm hn) hm)]
          exact (F l).pair n k m k' x hn hm (fun e => hn' (congrArg (i l) e))
            fun e => hm' (congrArg (i l) e) }
  exact ⟨D.toFrame, rfl, rfl, rfl, fun l => ⟨hi l, hmv l, hcomp l, fun k x y hxy =>
    (D.toFrame_col (.inr ⟨l, x, y, rfl, rfl⟩)).trans (key k hxy)⟩⟩

end Rounded
