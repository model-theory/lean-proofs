module

public import Formalized.P0154.Tests

/-!
# Realizing selectors and twists by injective polymorphisms

On a finite subset of a power, the color rule is prescribed when every projection is
injective on the subset. Assign a default color in all other cases. Universality realizes
the resulting coloring by an injection. The list and triangle laws imply preservation of
all basic relations.
-/

@[expose] public section

namespace P0154

open Function Finset FirstOrder.Language.Structure

noncomputable section

/-- The control of the third block of a triangle. -/
def third (e : Edge) (b c : Bool) := if e.1 = e.2 then b else b ^^ c

/-- A rule for the action of a polymorphism on colors. The control depends only on the
input controls and respects triangles. These controls also select one data coordinate. -/
structure Rule (k : ℕ) where
  /-- Action on the control bits. -/
  ctrl : Edge → (Fin k → Bool) → Bool
  /-- Which data bit to keep. -/
  index : Edge → (Fin k → Bool) → Fin k
  /-- Compatibility with the triangle relations. -/
  law : ∀ e (b c : Fin k → Bool),
    ctrl e (fun i => third e (b i) (c i)) =
      third e (ctrl (e.1, e.1) b) (ctrl (e.2, e.2) c)

namespace Rule

variable {k : ℕ} (R : Rule k)

include R in
/-- Indexing a data bit requires positive arity. -/
theorem pos : 0 < k := by
  exact Nat.zero_lt_of_lt (R.index (0, 0) (fun _ => false)).isLt

/-- Apply a rule to both components of the colors. -/
def run (e : Edge) (v : Fin k → Color) : Color :=
  (R.ctrl e (fun i => (v i).1), (v (R.index e (fun i => (v i).1))).2)

/-- A coloring of a finite power specifying the desired action. -/
def onPower (s : Finset (Inputs k)) : Color :=
  if ∀ i : Fin k, (s.image (fun z => z i)).card = s.card then
    R.run (edge s.card) (fun i => q (s.image (fun z => z i)))
  else (false, false)

/-- A realization is an embedding of the prescribed coloring. -/
def Realized (f : Inputs k → ℕ) : Prop := Coloring.Embeds R.onPower q f

variable {R} {f : Inputs k → ℕ}

/-- On a family of injective inputs, the rule determines the entire output color. -/
theorem Realized.color (h : R.Realized f) {α : Type} (s : Finset α) (hs : s.Nonempty)
    (x : Fin k → α → ℕ) (hx : ∀ i, Injective (x i)) :
    q (s.image (fun a => f (fun i => x i a))) =
      R.run (edge s.card) (fun i => q (s.image (x i))) := by
  let t : α → Inputs k := fun a i => x i a
  have ht : Injective t := fun a b eq => hx ⟨0, R.pos⟩ (congrFun eq _)
  have eq : ∀ i : Fin k, (s.image t).image (fun z => z i) = s.image (x i) := by
    intro i
    rw [image_image]
    rfl
  have full : ∀ i : Fin k, ((s.image t).image (fun z => z i)).card = (s.image t).card := by
    intro i
    rw [eq, card_image_of_injective s (hx i), card_image_of_injective s ht]
  change q (s.image (f ∘ t)) = _
  rw [← image_image, ← h.2 _ (hs.image t), onPower, ite_eq_left full]
  simp only [eq, card_image_of_injective s ht]

/-- The corresponding statement for blocks of a fixed length. -/
theorem Realized.blocks (h : R.Realized f) {e : Edge} (x : Fin k → Block e)
    (hx : ∀ i, Injective (x i)) :
    Injective (act f x) ∧ paint (act f x) = R.run e (fun i => paint (x i)) := by
  have : NeZero (arity e) := ⟨Nat.succ_ne_zero _⟩
  constructor
  · intro a b eq
    exact hx ⟨0, R.pos⟩ (congrFun (h.1 eq) _)
  · simpa only [card_univ, Fintype.card_fin, edge_arity] using!
      h.color univ univ_nonempty x hx

/-- Preservation of list tests. -/
theorem Realized.rows (h : R.Realized f) {e : Edge} {m : ℕ} {S : Set (Fin m → Bool)}
    (x : Fin k → Fin m → Block e) (hx : ∀ i, Rows S (x i)) :
    Rows S (fun a => act f (fun i => x i a)) := by
  have ha (a : Fin m) := h.blocks (fun i => x i a) (fun i => (hx i).1 a)
  let b (a : Fin m) : Fin k → Bool := fun i => (paint (x i a)).1
  have he (a c : Fin m) : b a = b c := funext fun i => (hx i).2.1 a c
  refine ⟨fun a => (ha a).1, fun a c => ?_, ?_⟩
  · rw [(ha a).2, (ha c).2]
    exact congrArg (R.ctrl e) (he a c)
  · obtain ⟨j, hj⟩ : ∃ j : Fin k, ∀ a : Fin m, R.index e (b a) = j := by
      cases isEmpty_or_nonempty (Fin m) with
      | inl h0 => exact ⟨⟨0, R.pos⟩, fun a => h0.elim a⟩
      | inr h1 =>
        obtain ⟨c⟩ := h1
        exact ⟨_, fun a => congrArg (R.index e) (he a c)⟩
    have hd (a : Fin m) : (paint (act f (fun i => x i a))).2 = (paint (x j a)).2 := by
      rw [(ha a).2]
      change (paint (x (R.index e (b a)) a)).2 = _
      rw [hj]
    simp only [hd]
    exact (hx j).2.2

/-- Preservation of triangle tests. -/
theorem Realized.triangle (h : R.Realized f) (e : Edge)
    (x : Fin k → Block (e.1, e.1)) (y : Fin k → Block (e.2, e.2)) (z : Fin k → Block e)
    (hx : ∀ i, Triangle e (x i) (y i) (z i)) :
    Triangle e (act f x) (act f y) (act f z) := by
  obtain ⟨h₁, c₁⟩ := h.blocks x (fun i => (hx i).1)
  obtain ⟨h₂, c₂⟩ := h.blocks y (fun i => (hx i).2.1)
  obtain ⟨h₃, c₃⟩ := h.blocks z (fun i => (hx i).2.2.1)
  refine ⟨h₁, h₂, h₃, ?_⟩
  rw [c₁, c₂, c₃]
  have eq : (fun i => (paint (z i)).1) =
      (fun i => third e (paint (x i)).1 (paint (y i)).1) :=
    funext fun i => (hx i).2.2.2
  change R.ctrl e (fun i => (paint (z i)).1) = _
  rw [eq]
  exact R.law e (fun i => (paint (x i)).1) (fun i => (paint (y i)).1)

/-- Every rule is realized by an injective polymorphism. -/
theorem exists_pol (R : Rule k) : ∃ f : Pol lang k, R.Realized f.val := by
  obtain ⟨f, hf⟩ := rich.universal R.onPower
  have h : R.Realized f := hf
  refine ⟨⟨f, R.pos, ?_⟩, h⟩
  intro n r t ht
  rcases r with ⟨e, m, S, j⟩ | ⟨e, a, b, c⟩
  · exact h.rows (e := e) (S := S) (fun i y z => t (j y z) i) ht
  · exact h.triangle e (fun i z => t (a z) i) (fun i z => t (b z) i)
      (fun i z => t (c z) i) ht

/-- A unary twist keeps all data bits. -/
def shift (c : ℕ → Bool) : Rule 1 where
  ctrl e x := x 0 ^^ twist c e
  index _ _ := 0
  law := by
    intro e b d
    by_cases he : e.1 = e.2
    · simp [third, twist, he]
    · simp [third, twist, he, Bool.xor_left_comm, Bool.xor_comm]

/-- A binary switch looks at the first control, takes one data bit, and clears control. -/
def switch : Rule 2 where
  ctrl _ _ := false
  index _ b := if b 0 then 1 else 0
  law := by
    intro e b d
    simp [third]

/-- The arbitrary colors chosen away from injective projections also have zero control. -/
theorem switch_zero {g : Inputs 2 → ℕ} (h : switch.Realized g) (s : Finset (Inputs 2))
    (hs : s.Nonempty) : (q (s.image g)).1 = false := by
  rw [← h.2 s hs, onPower]
  split <;> rfl

end Rule

end

end P0154
