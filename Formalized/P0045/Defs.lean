module

public import Mathlib.Data.Set.Finite.Basic

/-!
# P0045: coloured ultrametric spaces, definitions

A coloured ultrametric space consists of a linear order of *heights* and a set of *points*. Any two
different points `u` and `v` separate at a height `δ(u, v)`, and `δ` is an ultrametric, where larger
heights mean closer points. For every height `t`, two points lie in the same *ball of height `t`* if
`t < δ(u, v)`. Every ball is either red or not red.

Here such a space is given by relations on one set `X` that contains the heights and the points.
There are three relations: the order of the heights, the relation that two points lie in the same
ball of height `t`, and the relation that the ball of height `t` around a point is red. The height
`δ(u, v)` is an element of the space that is determined by these relations (`P0045.Space.IsSep`).

* `P0045.Space`, `P0045.Space.IsSpace`: the relations, and the axioms of coloured ultrametric
  spaces.
* `P0045.Space.IsGeneric`: the extension axioms, which say that heights and points with all
  consistent finite prescriptions exist.
* `P0045.Space.PIso`, `P0045.Space.Coloured`: finite partial isomorphisms between two spaces, and
  those that preserve the colours.
-/

@[expose] public section

namespace P0045

/-- The relations of a **coloured ultrametric space**. Every element is a height or a point; the
heights are the elements `t` with `t ≤ t`. -/
structure Space (X : Type*) where
  /-- `le s t`: the heights `s` and `t` satisfy `s ≤ t`. -/
  le : X → X → Prop
  /-- `E t u v`: the points `u` and `v` lie in the same ball of height `t`. -/
  E : X → X → X → Prop
  /-- `R u t`: the ball of height `t` around the point `u` is red. -/
  R : X → X → Prop

namespace Space

variable {X Y : Type*}

/-- `d` is the height at which the points `u` and `v` separate: they lie in the same ball of
height `t` if and only if `t < d`. -/
def IsSep (A : Space X) (d u v : X) : Prop :=
  A.le d d ∧ ∀ t, A.le t t → (A.E t u v ↔ ¬ A.le d t)

/-- The axioms of coloured ultrametric spaces. -/
structure IsSpace (A : Space X) : Prop where
  left {s t} : A.le s t → A.le s s
  right {s t} : A.le s t → A.le t t
  antisymm {s t} : A.le s t → A.le t s → s = t
  trans {r s t} : A.le r s → A.le s t → A.le r t
  total {s t} : A.le s s → A.le t t → A.le s t ∨ A.le t s
  E_height {t u v} : A.E t u v → A.le t t
  E_point {t u v} : A.E t u v → ¬ A.le u u
  E_refl {t u} : A.le t t → ¬ A.le u u → A.E t u u
  E_symm {t u v} : A.E t u v → A.E t v u
  E_trans {t u v w} : A.E t u v → A.E t v w → A.E t u w
  sep {u v} : ¬ A.le u u → ¬ A.le v v → u ≠ v → ∃ d, A.IsSep d u v
  R_point {u t} : A.R u t → ¬ A.le u u
  R_height {u t} : A.R u t → A.le t t
  R_congr {t u v} : A.E t u v → A.R u t → A.R v t

/-- The extension axioms. `exists_height`: if every point of `P` is separated from every point of
`Q` by a height in `Λ₁`, then there is a new height above `Λ₁` and below `Λ₂` at which the balls
around the points of `P` are red and those around the points of `Q` are not. `exists_near`: there is
a new point `w` with `δ(w, a) ≥ s`, not closer than `s` to the elements of `F`, with prescribed
colours at finitely many heights `≥ s`. -/
structure IsGeneric (A : Space X) : Prop where
  exists_point : ∃ u, ¬ A.le u u
  exists_height : ∀ Λ₁ Λ₂ P Q : Set X, Λ₁.Finite → Λ₂.Finite → P.Finite → Q.Finite →
    (∀ s ∈ Λ₁, A.le s s) → (∀ s ∈ Λ₂, A.le s s) → (∀ s ∈ Λ₁, ∀ t ∈ Λ₂, ¬ A.le t s) →
    (∀ p ∈ P, ¬ A.le p p) → (∀ p ∈ P, ∀ q ∈ Q, ∃ s ∈ Λ₁, ¬ A.E s p q) →
    ∃ t, A.le t t ∧ (∀ s ∈ Λ₁, ¬ A.le t s) ∧ (∀ s ∈ Λ₂, ¬ A.le s t) ∧ (∀ p ∈ P, A.R p t) ∧
      ∀ q ∈ Q, ¬ A.R q t
  exists_near : ∀ a s, ¬ A.le a a → A.le s s → ∀ F H₁ H₂ : Set X, F.Finite → H₁.Finite →
    H₂.Finite → (∀ t ∈ H₁, A.le s t) → (∀ t ∈ H₂, A.le s t) → Disjoint H₁ H₂ →
    ∃ w, ¬ A.le w w ∧ (∀ t, A.le t t → ¬ A.le s t → A.E t w a) ∧ (∀ v ∈ F, ¬ A.E s w v) ∧
      (∀ t ∈ H₁, A.R w t) ∧ ∀ t ∈ H₂, ¬ A.R w t

/-- The set `V` contains the separating height of any two of its points. -/
def Closed (A : Space X) (V : Set X) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, ¬ A.le u u → ¬ A.le v v → u ≠ v → ∃ d ∈ V, A.IsSep d u v

/-- A finite partial isomorphism, given by its graph. Colours are not mentioned. -/
structure PIso (A : Space X) (B : Space Y) (G : Set (X × Y)) : Prop where
  finite : G.Finite
  eq_iff : ∀ p ∈ G, ∀ q ∈ G, (p.1 = q.1 ↔ p.2 = q.2)
  le_iff : ∀ p ∈ G, ∀ q ∈ G, (A.le p.1 q.1 ↔ B.le p.2 q.2)
  E_iff : ∀ p ∈ G, ∀ q ∈ G, ∀ r ∈ G, (A.E p.1 q.1 r.1 ↔ B.E p.2 q.2 r.2)
  sep : ∀ p ∈ G, ∀ q ∈ G, ¬ A.le p.1 p.1 → ¬ A.le q.1 q.1 → p.1 ≠ q.1 →
    ∃ d ∈ G, A.IsSep d.1 p.1 q.1 ∧ B.IsSep d.2 p.2 q.2

/-- The partial isomorphism preserves colours. -/
def Coloured (A : Space X) (B : Space Y) (G : Set (X × Y)) : Prop :=
  ∀ p ∈ G, ∀ q ∈ G, (A.R p.1 q.1 ↔ B.R p.2 q.2)

end Space

end P0045
