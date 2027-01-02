module

public import Formalized.P0107.Action

/-!
# Finite-flip torsors and eventual equality

A basepoint determines the entire labelled board from a single sequence of
marks. Moving the basepoint toggles the finite set labelling that move.
-/

@[expose] public section

set_option maxHeartbeats 2000000

open Transfer Transfer.Normal Transfer.Relational
open scoped symmDiff Classical

namespace P0107

variable {M N : Board} {g h : Flip} {a b x y z : ℕ}

private theorem target_unique (hm : Valid M) (p : move M g x y) (q : move M g x z) :
    y = z :=
  (hm.zero _ _ _ (hm.triangle _ _ _ _ _ p q)).mp (symmDiff_self _)

private theorem label_unique (hm : Valid M) (p : move M g x y) (q : move M h x y) :
    g = h :=
  symmDiff_eq_bot.mp ((hm.zero _ _ _ (hm.triangle _ _ _ _ _ p q)).mpr rfl)

/-- The sequence seen from a basepoint. The existential test uses no choice
of an enumeration of the board. -/
private noncomputable def marks (M : Board) (x : ℕ) : Bits :=
  fun i => decide (∃ y, move M (idx i) x y ∧ bit M x y)

private theorem marks_measurable (x : ℕ) :
    Measurable (fun c : Code Rel => marks (read c) x) := by
  apply Measurable.of_eval
  intro i
  refine (measurable_of_countable (fun p : Prop => decide p)).comp ?_
  exact Measurable.exists fun y => Measurable.and
    (read_measurable.eval.eval.eval) (read_measurable.eval.eval.eval)

private theorem marked (hm : Valid M) (p : move M g x y) :
    marks M x (idx.symm g) = true ↔ bit M x y := by
  rw [marks, idx.apply_symm_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨z,q,hz⟩
    rwa [target_unique hm p q]
  · intro h
    exact ⟨y,p,h⟩

private theorem marks_shift (hm : Valid M) (p : move M h x z) :
    marks M z = toggle h (marks M x) := by
  funext i
  obtain ⟨g,rfl⟩ := idx.symm.surjective i
  obtain ⟨y,q⟩ := hm.total g x
  obtain ⟨w,r⟩ := hm.total g z
  apply Bool.eq_iff_iff.mpr
  rw [marked hm r, hm.shift _ _ _ _ _ _ q p r, ← marked hm q]
  by_cases hp : idx.symm g ∈ h <;> simp [toggle,hp]

/-- Every basepoint gives a labelling of the vertices by finite sets. -/
private theorem coordinates (hm : Valid M) (a : ℕ) :
    ∃ r : ℕ ≃ Flip, ∀ x, move M (r x) a x := by
  choose r p using hm.reach a
  have inj : Function.Injective r := by
    intro y z h
    exact target_unique hm (p y) (h.symm ▸ p z)
  have surj : Function.Surjective r := by
    intro g
    obtain ⟨x,h⟩ := hm.total g a
    exact ⟨x,label_unique hm (p x) h⟩
  exact ⟨Equiv.ofBijective r ⟨inj,surj⟩, p⟩

private theorem holds_pair (M : Board) (r : Rel 2) (t : Fin 2 → ℕ) :
    M 2 r t ↔ M 2 r ![t 0,t 1] := by
  have h : t = ![t 0,t 1] := funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  exact iff_of_eq (congrArg (M 2 r) h)

/-- Equal pointed sequences give an explicit isomorphism by matching the
coordinate systems. -/
private theorem pointed_iso (hm : Valid M) (hn : Valid N)
    (hp : marks M a = marks N b) : ∃ e : ℕ ≃ ℕ, Preserves M N e := by
  obtain ⟨r,hr⟩ := coordinates hm a
  obtain ⟨s,hs⟩ := coordinates hn b
  let e := r.trans s.symm
  have eqv (x : ℕ) : move N (r x) b (e x) := by
    simpa only [e,Equiv.trans_apply,Equiv.apply_symm_apply] using hs (e x)
  have marks_eq (x : ℕ) : marks M x = marks N (e x) := by
    rw [marks_shift hm (hr x), marks_shift hn (eqv x), hp]
  refine ⟨e, ?_⟩
  intro n R t
  cases R with
  | edge g =>
    rw [holds_pair M, holds_pair N]
    change move M g (t 0) (t 1) ↔ move N g (e (t 0)) (e (t 1))
    have p := hm.triangle _ _ _ _ _ (hr (t 0)) (hr (t 1))
    have q := hn.triangle _ _ _ _ _ (eqv (t 0)) (eqv (t 1))
    exact ⟨fun h => label_unique hm p h ▸ q, fun h => label_unique hn q h ▸ p⟩
  | mark =>
    rw [holds_pair M, holds_pair N]
    change bit M (t 0) (t 1) ↔ bit N (e (t 0)) (e (t 1))
    have p := hm.triangle _ _ _ _ _ (hr (t 0)) (hr (t 1))
    have q := hn.triangle _ _ _ _ _ (eqv (t 0)) (eqv (t 1))
    rw [← marked hm p, ← marked hn q, marks_eq]

private theorem iso_iff_marks (hm : Valid M) (hn : Valid N) (a b : ℕ) :
    (∃ e : ℕ ≃ ℕ, Preserves M N e) ↔ Agree (marks M a) (marks N b) := by
  constructor
  · rintro ⟨e,he⟩
    have eq : marks M a = marks N (e a) := by
      funext i
      obtain ⟨g,rfl⟩ := idx.symm.surjective i
      obtain ⟨x,hx⟩ := hm.total g a
      have hy : move N g (e a) (e x) :=
        (holds_pair N _ _).mp ((he _ _ _).mp hx)
      apply Bool.eq_iff_iff.mpr
      rw [marked hm hx, marked hn hy]
      exact (he 2 .mark ![a,x]).trans (holds_pair N _ _)
    obtain ⟨g,hg⟩ := hn.reach (e a) b
    exact (agree_iff_toggle _ _).mpr ⟨g, (marks_shift hn hg).trans (congrArg _ eq.symm)⟩
  · intro h
    obtain ⟨g,hg⟩ := (agree_iff_toggle _ _).mp h
    obtain ⟨x,hx⟩ := hm.total g a
    exact pointed_iso hm hn ((marks_shift hm hx).trans hg.symm)

private def labelled (u : Bits) : Board :=
  fun _ r => match r with
  | .edge g => fun t => idx (t 0) ∆ idx (t 1) = g
  | .mark => fun t => toggle (idx (t 0)) u (idx.symm (idx (t 0) ∆ idx (t 1))) = true

private theorem labelled_valid (u : Bits) : Valid (labelled u) where
  total g x := by
    refine ⟨idx.symm (idx x ∆ g), ?_⟩
    change idx x ∆ idx (idx.symm (idx x ∆ g)) = g
    rw [idx.apply_symm_apply, symmDiff_symmDiff_cancel_left]
  reach x y := ⟨idx x ∆ idx y,rfl⟩
  zero g x y p := by
    change idx x ∆ idx y = g at p
    rw [← p]
    exact symmDiff_eq_bot.trans idx.injective.eq_iff
  triangle g h x y z p q := by
    change idx x ∆ idx y = g at p
    change idx x ∆ idx z = h at q
    change idx y ∆ idx z = g ∆ h
    rw [← p, ← q, symmDiff_comm (idx x) (idx y), symmDiff_assoc,
      symmDiff_symmDiff_cancel_left]
  shift g h x y z w p q s := by
    change idx x ∆ idx y = g at p
    change idx x ∆ idx z = h at q
    change idx z ∆ idx w = g at s
    have hz : idx z = h ∆ idx x := by
      rw [← q, symmDiff_comm _ (idx x), symmDiff_symmDiff_cancel_left]
    change toggle (idx z) u (idx.symm (idx z ∆ idx w)) = true ↔
      if idx.symm g ∈ h then ¬ toggle (idx x) u (idx.symm (idx x ∆ idx y)) = true
      else toggle (idx x) u (idx.symm (idx x ∆ idx y)) = true
    rw [p,s,hz,toggle_add]
    by_cases hg : idx.symm g ∈ h <;> simp [toggle,hg]

private theorem labelled_marks (u : Bits) (x : ℕ) :
    marks (labelled u) x = toggle (idx x) u := by
  funext i
  obtain ⟨g,rfl⟩ := idx.symm.surjective i
  obtain ⟨y,p⟩ := (labelled_valid u).total g x
  apply Bool.eq_iff_iff.mpr
  rw [marked (labelled_valid u) p]
  change idx x ∆ idx y = g at p
  change toggle (idx x) u (idx.symm (idx x ∆ idx y)) = true ↔ _
  rw [p]

/-- A Borel code of the labelled model. -/
private noncomputable def code (u : Bits) : Code Rel :=
  fun ⟨⟨n,r⟩,t⟩ => decide (labelled u n r t)

private theorem read_code (u : Bits) : read (code u) = labelled u := by
  funext n r t
  exact propext decide_eq_true_iff

private theorem code_borel : Measurable code := by
  apply Measurable.of_eval
  rintro ⟨⟨n,r⟩,t⟩
  refine (measurable_of_countable (fun p : Prop => decide p)).comp ?_
  cases r with
  | edge g => exact measurable_const
  | mark =>
    exact (((measurable_toggle (idx (t 0))).eval (a := idx.symm (idx (t 0) ∆ idx (t 1)))).eq
      (measurable_const (a := true)))

/-- Reading at zero admits a Borel right inverse. Consequently the code
space and eventual equality admit reductions in both directions. -/
theorem valid_section (σ : Formula Rel 0)
    (hσ : ∀ c : Code Rel, c ∈ models σ ↔ Valid (read c)) :
    ∃ f : models σ → Bits, Measurable f ∧
      (∀ x y, (iso σ).r x y ↔ Agree (f x) (f y)) ∧
      ∃ j : Bits → models σ, Measurable j ∧ ∀ y, f (j y) = y := by
  have mem (u : Bits) : code u ∈ models σ := by
    rw [hσ,read_code]
    exact labelled_valid u
  let j : Bits → models σ := fun y => ⟨code (toggle (idx 0) y), mem _⟩
  refine ⟨fun x => marks (read x.val) 0, (marks_measurable 0).comp measurable_subtypeVal,
    fun x y => iso_iff_marks ((hσ _).mp x.property) ((hσ _).mp y.property) 0 0, j, ?_, ?_⟩
  · exact (code_borel.comp (measurable_toggle (idx 0))).subtype_mk
  · intro y
    change marks (read (code (toggle (idx 0) y))) 0 = y
    rw [read_code, labelled_marks, ← toggle_add, symmDiff_self]
    exact toggle_empty _

theorem valid_reduction (σ : Formula Rel 0)
    (hσ : ∀ c : Code Rel, c ∈ models σ ↔ Valid (read c)) :
    ∃ f : models σ → Bits, Measurable f ∧
      (∀ x y, (iso σ).r x y ↔ Agree (f x) (f y)) ∧
      (∀ y, ∃ x, Agree (f x) y) := by
  obtain ⟨f,hf,he,j,_,hj⟩ := valid_section σ hσ
  exact ⟨f,hf,he, fun y => ⟨j y, (hj y).symm ▸ agree_equivalence.refl y⟩⟩

end P0107
