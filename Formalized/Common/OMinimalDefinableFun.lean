module

public import Formalized.Common.OMinimalReal

/-!
# Substitutions and least values in o-minimal structures on the real field

Let `D` be an o-minimal structure on the real field, in the sense of `Real.OMinimalStructure`. This
file has some rules that show that functions `ℝ ^ n → ℝ` are definable in `D`.

## Main results

* `isDefinableFun_append`, `isDefinableFun_snoc`: the coordinates of `(P y, Q y)` are definable
  functions of `y` if the coordinates of `P` and `Q` are. Together with `IsDefinableFun.comp_univ`
  and `isDefinable_preimage` this allows us to substitute definable functions for variables.
* `isDefinableFun_ite`: functions that are defined by cases.
* `isDefinableFun_dist`: the distance of two points, with respect to the maximum norm.
* `isDefinableFun_of_isLeast`: the function `g w = min_{w'} f (w, w')`, if all these least values
  exist.

We also show how the maps `splitLeft` and `splitRight`, which cut a tuple into two parts, behave if
we change one coordinate of the first part or append a coordinate to the second part.
-/

@[expose] public section

namespace Real.OMinimalStructure

open Set

variable {D : OMinimalStructure} {d m n M N : ℕ}

/-! ### Substitutions -/

/-- If the coordinates of `P` and `Q` are definable functions of `y`, then so are the coordinates of
`(P y, Q y)`. -/
theorem isDefinableFun_append {P : (Fin M → ℝ) → Fin N → ℝ} {Q : (Fin M → ℝ) → Fin n → ℝ}
    (hP : ∀ i, D.IsDefinableFun univ fun y ↦ P y i)
    (hQ : ∀ i, D.IsDefinableFun univ fun y ↦ Q y i) (i : Fin (N + n)) :
    D.IsDefinableFun univ fun y ↦ Fin.append (P y) (Q y) i := by
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simpa only [Fin.append_left] using hP j
  · simpa only [Fin.append_right] using hQ j

/-- If the coordinates of `P` and the function `q` are definable functions of `y`, then so are the
coordinates of `(P y, q y)`. -/
theorem isDefinableFun_snoc {P : (Fin M → ℝ) → Fin N → ℝ} {q : (Fin M → ℝ) → ℝ}
    (hP : ∀ i, D.IsDefinableFun univ fun y ↦ P y i) (hq : D.IsDefinableFun univ q)
    (i : Fin (N + 1)) :
    D.IsDefinableFun univ fun y ↦ (Fin.snoc (P y) (q y) : Fin (N + 1) → ℝ) i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.snoc_last] using hq
  · simpa only [Fin.snoc_castSucc] using hP j

/-! ### Definable functions -/

/-- Functions that are defined by cases are definable. -/
theorem isDefinableFun_ite {p : (Fin N → ℝ) → Prop} [DecidablePred p] {f g : (Fin N → ℝ) → ℝ}
    (hf : D.IsDefinableFun {x | p x} f) (hg : D.IsDefinableFun univ g) :
    D.IsDefinableFun univ fun x ↦ if p x then f x else g x := by
  rw [← union_univ {x | p x}]
  exact hf.glue hg (fun x hx ↦ by simp [show p x from hx])
    fun x hx ↦ by simp [show ¬ p x from hx.2]

/-- The distance of two points, with respect to the maximum norm, is definable. -/
theorem isDefinableFun_dist {P Q : (Fin M → ℝ) → Fin d → ℝ}
    (hP : ∀ i, D.IsDefinableFun univ fun y ↦ P y i)
    (hQ : ∀ i, D.IsDefinableFun univ fun y ↦ Q y i) :
    D.IsDefinableFun univ fun y ↦ dist (P y) (Q y) := by
  have h : D.IsDefinableFun univ fun z : Fin (d + d) → ℝ ↦ dist (splitLeft z) (splitRight z) := by
    rw [isDefinableFun_univ_iff]
    refine ((IsDefinable.dist_le D d).sdiff (IsDefinable.dist_lt D d)).of_eq ?_
    ext z
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt, ← le_antisymm_iff]
    exact eq_comm
  simpa only [splitLeft_append, splitRight_append] using
    h.comp_univ (isDefinableFun_append hP hQ)

/-- The least values `g w` of a definable function on the sets `{w} × ℝ ^ n` form a definable
function. -/
theorem isDefinableFun_of_isLeast {f : (Fin (N + n) → ℝ) → ℝ} (hf : D.IsDefinableFun univ f)
    {g : (Fin N → ℝ) → ℝ} (hg : ∀ w, IsLeast (range fun w' ↦ f (Fin.append w w')) (g w)) :
    D.IsDefinableFun univ g := by
  rw [isDefinableFun_univ_iff]
  have h1 : D.IsDefinableFun univ fun u : Fin (N + 1 + n) → ℝ ↦
      f (Fin.append (Fin.init (splitLeft u)) (splitRight u)) :=
    hf.comp_univ (isDefinableFun_append (fun i ↦ isDefinableFun_apply D _)
      fun i ↦ isDefinableFun_apply D _)
  have h2 : D.IsDefinableFun univ fun u : Fin (N + 1 + n) → ℝ ↦ splitLeft u (Fin.last N) :=
    isDefinableFun_apply D _
  refine ((isDefinable_setOf_eq h2 h1).exists_append.inter
    (isDefinable_setOf_le h2 h1).forall_append).of_eq ?_
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, splitLeft_append, splitRight_append]
  constructor
  · rintro ⟨⟨w', h⟩, h'⟩
    refine le_antisymm ?_ (h ▸ (hg (Fin.init z)).2 ⟨w', rfl⟩)
    obtain ⟨w'', hw''⟩ := (hg (Fin.init z)).1
    exact (h' w'').trans_eq hw''
  · intro h
    obtain ⟨w', hw'⟩ := (hg (Fin.init z)).1
    exact ⟨⟨w', h.trans hw'.symm⟩, fun w'' ↦ h.trans_le ((hg (Fin.init z)).2 ⟨w'', rfl⟩)⟩

/-! ### Cutting tuples into two parts -/

theorem splitLeft_update (z : Fin (m + d) → ℝ) (i : Fin m) (t : ℝ) :
    splitLeft (Function.update z (Fin.castAdd d i) t) = Function.update (splitLeft z) i t :=
  Function.update_comp_eq_of_injective z (Fin.castAdd_injective m d) i t

theorem splitRight_update (z : Fin (m + d) → ℝ) (i : Fin m) (t : ℝ) :
    splitRight (Function.update z (Fin.castAdd d i) t) = splitRight z := by
  ext j
  refine Function.update_of_ne (fun h ↦ ?_) _ _
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  omega

theorem splitLeft_snoc_succ (z : Fin (m + d) → ℝ) (t : ℝ) :
    splitLeft (p := m) (n := d + 1) (Fin.snoc z t : Fin (m + d + 1) → ℝ) = splitLeft z :=
  funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) t z (Fin.castAdd d i)

theorem splitRight_snoc_succ (z : Fin (m + d) → ℝ) (t : ℝ) :
    splitRight (p := m) (n := d + 1) (Fin.snoc z t : Fin (m + d + 1) → ℝ) =
      Fin.snoc (splitRight z) t := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    exact Fin.snoc_last (α := fun _ ↦ ℝ) t z
  · rw [Fin.snoc_castSucc]
    exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) t z (Fin.natAdd m j)

end Real.OMinimalStructure
