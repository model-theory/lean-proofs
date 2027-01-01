module

public import Formalized.P0118.Locality
public import Mathlib.Order.Lattice.Nat

/-!
# P0118: colourings and labels

Let `G` be a finite graph in which every vertex has at most `d` neighbours.

* `P0118.Proper G D c X`: two different points of the set `X` at distance at most `D` have different
  colours. With more than `(d + 1) ^ D` colours, every such partial colouring can be extended to the
  whole graph (`P0118.Proper.exists_extend`).
* `P0118.lab G R c x`: the *label* of the point `x`. It consists of the distances of `x` to the
  colour classes, where all distances larger than `R` are replaced by `R + 1`.
-/

@[expose] public section

namespace P0118

universe u v w

variable {A : Type u} {B : Type v} {G : SimpleGraph A} {G' : SimpleGraph B} {s : ℕ}

/-! ### Colourings -/

/-- Two different points of `X` at distance at most `D` have different colours. -/
def Proper (G : SimpleGraph A) (D : ℕ) (c : A → Fin s) (X : Set A) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, Near G D x y → c x = c y → x = y

/-- A partial colouring in which points of the same colour are far apart can be extended to all
points, if there are enough colours. -/
theorem Proper.exists_extend [Finite A] {d D : ℕ} (hd : ∀ x, (G.neighborSet x).ncard ≤ d)
    (hs : (d + 1) ^ D < s) {c₀ : A → Fin s} {X : Set A} (h₀ : Proper G D c₀ X) :
    ∃ c : A → Fin s, Proper G D c Set.univ ∧ ∀ x ∈ X, c x = c₀ x := by
  classical
  have := Fintype.ofFinite A
  suffices h : ∀ T : Finset A, ∃ c : A → Fin s, Proper G D c (X ∪ T) ∧ ∀ x ∈ X, c x = c₀ x by
    obtain ⟨c, hc, hcX⟩ := h Finset.univ
    exact ⟨c, by simpa using hc, hcX⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨c₀, by simpa using h₀, fun _ _ => rfl⟩
  | insert a T ha ih =>
    obtain ⟨c, hc, hcX⟩ := ih
    by_cases haX : a ∈ X
    · refine ⟨c, ?_, hcX⟩
      rwa [Finset.coe_insert, Set.union_insert, Set.insert_eq_of_mem (Or.inl haX)]
    · obtain ⟨q, hq⟩ : ∃ q, q ∉ c '' {y | Near G D a y} := by
        by_contra! hall
        have h1 : (c '' {y | Near G D a y}).ncard = s := by
          rw [Set.eq_univ_of_forall hall, Set.ncard_univ, Nat.card_eq_fintype_card,
            Fintype.card_fin]
        have h2 := (Set.ncard_image_le (f := c) (Set.toFinite {y | Near G D a y})).trans
          (ncard_ball_le hd D a)
        omega
      have hq : ∀ y, Near G D a y → c y ≠ q := fun y hy hyq => hq ⟨y, hy, hyq⟩
      refine ⟨Function.update c a q, ?_, fun x hx => ?_⟩
      · rw [Finset.coe_insert, Set.union_insert]
        rintro x hx y hy hxy hcxy
        by_cases hxa : x = a <;> by_cases hya : y = a
        · rw [hxa, hya]
        · subst hxa
          rw [Function.update_self, Function.update_of_ne hya] at hcxy
          exact absurd hcxy.symm (hq y hxy)
        · subst hya
          rw [Function.update_self, Function.update_of_ne hxa] at hcxy
          exact absurd hcxy (hq x hxy.symm)
        · rw [Function.update_of_ne hxa, Function.update_of_ne hya] at hcxy
          exact hc x (hx.resolve_left hxa) y (hy.resolve_left hya) hxy hcxy
      · rw [Function.update_of_ne (fun h : x = a => haX (h ▸ hx))]
        exact hcX x hx

/-! ### Labels -/

theorem labelSet_nonempty (G : SimpleGraph A) (R : ℕ) (c : A → Fin s) (x : A) (p : Fin s) :
    {r | r = R + 1 ∨ ∃ y, Near G r x y ∧ c y = p}.Nonempty :=
  ⟨R + 1, Or.inl rfl⟩

/-- The label of a point `x`: for every colour `p` the distance of `x` to the points of colour `p`,
where distances larger than `R` are replaced by `R + 1`. -/
noncomputable def lab (G : SimpleGraph A) (R : ℕ) (c : A → Fin s) (x : A) : Fin s → Fin (R + 2) :=
  fun p => ⟨sInf {r | r = R + 1 ∨ ∃ y, Near G r x y ∧ c y = p},
    Nat.lt_succ_of_le (Nat.sInf_le (Or.inl rfl))⟩

variable {R : ℕ} {c : A → Fin s} {c' : B → Fin s}

theorem lab_le_iff {r : ℕ} (hr : r ≤ R) {x : A} {p : Fin s} :
    (lab G R c x p : ℕ) ≤ r ↔ ∃ y, Near G r x y ∧ c y = p := by
  constructor
  · intro h
    change sInf _ ≤ r at h
    rcases Nat.sInf_mem (labelSet_nonempty G R c x p) with h' | ⟨y, hy, hp⟩
    · omega
    · exact ⟨y, hy.mono h, hp⟩
  · intro h
    exact Nat.sInf_le (Or.inr h)

theorem lab_self (G : SimpleGraph A) (R : ℕ) (c : A → Fin s) (x : A) :
    (lab G R c x (c x) : ℕ) = 0 :=
  Nat.le_zero.1 ((lab_le_iff (Nat.zero_le R)).2 ⟨x, Near.refl G 0 x, rfl⟩)

/-- Two points have the same label if the same colours occur at the same distances. -/
theorem lab_congr {x : A} {y : B}
    (h : ∀ r ≤ R, ∀ p, (∃ x', Near G r x x' ∧ c x' = p) ↔ ∃ y', Near G' r y y' ∧ c' y' = p) :
    lab G R c x = lab G' R c' y := by
  funext p
  have key : ∀ r ≤ R, ((lab G R c x p : ℕ) ≤ r ↔ (lab G' R c' y p : ℕ) ≤ r) := fun r hr => by
    rw [lab_le_iff hr, lab_le_iff hr, h r hr p]
  have h1 := (lab G R c x p).isLt
  have h2 := (lab G' R c' y p).isLt
  apply Fin.ext
  by_cases h3 : (lab G R c x p : ℕ) ≤ R
  · have h4 := (key _ h3).1 le_rfl
    have h5 := (key _ (h4.trans h3)).2 le_rfl
    omega
  · have h4 : ¬ (lab G' R c' y p : ℕ) ≤ R := fun h => h3 ((key R le_rfl).2 h)
    omega

/-- Along an edge every entry of the label changes by at most one. -/
theorem lab_le_lab_add_one {x y : A} (h : Near G 1 x y) (p : Fin s) :
    (lab G R c y p : ℕ) ≤ lab G R c x p + 1 := by
  by_cases hx : (lab G R c x p : ℕ) + 1 ≤ R
  · obtain ⟨z, hz, hp⟩ := (lab_le_iff (x := x) (p := p) (r := lab G R c x p) (by omega)).1 le_rfl
    exact (lab_le_iff hx).2 ⟨z, h.symm.trans (by omega) hz, hp⟩
  · have := (lab G R c y p).isLt
    omega

end P0118
