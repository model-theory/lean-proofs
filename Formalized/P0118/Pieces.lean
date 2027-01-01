module

public import Formalized.P0118.Sum
public import Mathlib.Basic.Finite.Sum

/-!
# P0118: the points near one colour class

Let `a` be a structure with a colouring `c` in which two different points at distance at most `D`
have different colours, and let `p` be a colour. We write `Reg a R c p` for the set of all points at
distance at most `R` from a point of colour `p`. If `D ≥ 2 R + 1`, this set is the disjoint union of
the balls of radius `R` around the points of colour `p`, and no relation holds between elements of
different balls. We call these balls the *pieces* for `p`, and a set is *saturated* (`P0118.Sat`) if
it contains a piece as soon as it contains a point of the piece.

`P0118.Word` is the class of all finite disjoint unions of labelled pieces whose centres have a
certain property, with a linear order of the elements. This class is closed under sums
(`P0118.Word.sum`), and it contains all saturated sets of a coloured structure with an order
(`P0118.word_part`).
-/

@[expose] public section

namespace P0118

universe u v w

variable {σ : ℕ → Type w} {A : Type u} {B : Type v} {s : ℕ}

/-- The labelled structure with an order that belongs to a structure `a` with a colouring `c`. The
order is given by a map `key` to the natural numbers, which will be injective. -/
noncomputable def colStr (a : Str σ A) (R : ℕ) (c : A → Fin s) (key : A → ℕ) :
    OStr.{u} σ (Fin s → Fin (R + 2)) where
  V := A
  str := a
  lab := lab (gaif a) R c
  lt x y := key x < key y

/-- The set of the points at distance at most `R` from a point of colour `p`. -/
def Reg (a : Str σ A) (R : ℕ) (c : A → Fin s) (p : Fin s) : Set A :=
  {z | ∃ x, c x = p ∧ Near (gaif a) R x z}

/-- The set `Y` contains with a point of a piece for `p` the whole piece. -/
def Sat (a : Str σ A) (R : ℕ) (c : A → Fin s) (p : Fin s) (Y : Set A) : Prop :=
  ∀ x, c x = p → ∀ z ∈ Y, Near (gaif a) R x z → ∀ z', Near (gaif a) R x z' → z' ∈ Y

section

variable {a : Str σ A} {R : ℕ} {c : A → Fin s} {p : Fin s}

theorem lab_le_iff_mem_reg {z : A} : (lab (gaif a) R c z p : ℕ) ≤ R ↔ z ∈ Reg a R c p := by
  rw [lab_le_iff le_rfl]
  exact exists_congr fun x => by rw [and_comm, Near.comm]

theorem Sat.compl {Y : Set A} (h : Sat a R c p Y) : Sat a R c p Yᶜ :=
  fun x hx z hz hxz z' hxz' hz' => hz (h x hx z' hz' hxz' z hxz)

theorem Sat.inter {Y Z : Set A} (hY : Sat a R c p Y) (hZ : Sat a R c p Z) :
    Sat a R c p (Y ∩ Z) :=
  fun x hx z hz hxz z' hxz' => ⟨hY x hx z hz.1 hxz z' hxz', hZ x hx z hz.2 hxz z' hxz'⟩

theorem sat_reg : Sat a R c p (Reg a R c p) :=
  fun x hx _ _ _ _ hxz' => ⟨x, hx, hxz'⟩

variable {D : ℕ} (hc : Proper (gaif a) D c Set.univ) (hD : 2 * R + 1 ≤ D)

include hc hD

/-- The centres of two pieces are equal if a point of the first one is equal or adjacent to a point
of the second one. -/
theorem centre_unique {x x' z z' : A} (hx : c x = p) (hx' : c x' = p)
    (hz : Near (gaif a) R x z) (hz' : Near (gaif a) R x' z') (h : Near (gaif a) 1 z z') : x = x' :=
  hc x trivial x' trivial
    ((hz.trans (t := R + 1) le_rfl h).trans (by omega) hz'.symm) (hx.trans hx'.symm)

/-- If a relation holds for a tuple of points of `Reg a R c p`, then a saturated set that contains
one of them contains all. -/
theorem Sat.mem_of_rel {Y : Set A} (hY : Sat a R c p Y) {n : ℕ} {r : σ n} {t : Fin n → A}
    (ht : a n r t) (hreg : ∀ i, t i ∈ Reg a R c p) {i : Fin n} (hi : t i ∈ Y) (j : Fin n) :
    t j ∈ Y := by
  obtain ⟨x, hx, hxi⟩ := hreg i
  obtain ⟨x', hx', hxj⟩ := hreg j
  obtain rfl := centre_unique hc hD hx hx' hxi hxj (near_of_rel ht i j)
  exact hY x hx _ hi hxi _ hxj

end

/-! ### Words -/

/-- The set `T` of pairs is an isomorphism, for the relations and the labels, of the set `P` of
elements of `X` and the piece with centre `x` in the coloured structure `a`. -/
structure IsPiece (D R : ℕ) (X : OStr.{u} σ (Fin s → Fin (R + 2))) (P : Set X.V) (a : Str σ A)
    (c : A → Fin s) (x : A) (T : Set (X.V × A)) : Prop where
  proper : Proper (gaif a) D c Set.univ
  iso : PartialIso X.str a T
  lab_eq : ∀ ⦃v z⦄, (v, z) ∈ T → X.lab v = lab (gaif a) R c z
  mem : ∀ ⦃v z⦄, (v, z) ∈ T → v ∈ P ∧ Near (gaif a) R x z
  left : ∀ v ∈ P, ∃ z, (v, z) ∈ T
  right : ∀ z, Near (gaif a) R x z → ∃ v, (v, z) ∈ T

/-- `X` is a finite disjoint union of labelled pieces for the colour `p`, with a linear order of all
elements. The map `π` gives the piece of every element. No relation holds between different pieces.
Each of them is isomorphic, with its labels, to a piece for `p` in some coloured structure, and the
centre of that piece has the property `Ty`. -/
def Word (D R : ℕ) (Ty : ∀ {A : Type u}, Str σ A → A → Prop) (p : Fin s)
    (X : OStr.{u} σ (Fin s → Fin (R + 2))) : Prop :=
  Finite X.V ∧ (∃ key : X.V → ℕ, Function.Injective key ∧ ∀ v v', X.lt v v' ↔ key v < key v') ∧
  ∃ (I : Type u) (_ : Finite I) (π : X.V → I),
    (∀ (n : ℕ) (r : σ (n + 1)) (t : Fin (n + 1) → X.V), X.str _ r t → ∀ i j, π (t i) = π (t j)) ∧
    ∀ i, ∃ (A : Type u) (a : Str σ A) (c : A → Fin s) (x : A) (T : Set (X.V × A)),
      c x = p ∧ Ty a x ∧ IsPiece D R X {v | π v = i} a c x T

theorem Word.sum {D R : ℕ} {Ty : ∀ {A : Type u}, Str σ A → A → Prop} {p : Fin s}
    {X Y : OStr.{u} σ (Fin s → Fin (R + 2))} (hX : Word D R Ty p X) (hY : Word D R Ty p Y) :
    Word D R Ty p (X.sum Y) := by
  obtain ⟨hfX, ⟨k₁, hk₁, hlt₁⟩, I₁, hI₁, π₁, hπ₁, h₁⟩ := hX
  obtain ⟨hfY, ⟨k₂, hk₂, hlt₂⟩, I₂, hI₂, π₂, hπ₂, h₂⟩ := hY
  refine ⟨inferInstanceAs (Finite (X.V ⊕ Y.V)), ?_, I₁ ⊕ I₂, inferInstance, Sum.map π₁ π₂, ?_, ?_⟩
  · obtain ⟨N, hN⟩ : ∃ N, ∀ v, k₁ v < N := by
      obtain ⟨N, hN⟩ := (Set.finite_range k₁).bddAbove
      exact ⟨N + 1, fun v => Nat.lt_succ_of_le (hN ⟨v, rfl⟩)⟩
    refine ⟨Sum.elim k₁ fun v => N + k₂ v, ?_, ?_⟩
    · rintro (v | v) (v' | v') h
      · exact congrArg Sum.inl (hk₁ h)
      · have := hN v
        simp only [Sum.elim_inl, Sum.elim_inr] at h
        omega
      · have := hN v'
        simp only [Sum.elim_inl, Sum.elim_inr] at h
        omega
      · exact congrArg Sum.inr (hk₂ (Nat.add_left_cancel h))
    · rintro (v | v) (v' | v')
      · exact Sum.lex_inl_inl.trans (hlt₁ v v')
      · exact iff_of_true (Sum.Lex.sep _ _) ((hN v).trans_le (Nat.le_add_right _ _))
      · refine iff_of_false Sum.lex_inr_inl ?_
        have := hN v'
        simp only [Sum.elim_inl, Sum.elim_inr]
        omega
      · refine Sum.lex_inr_inr.trans ((hlt₂ v v').trans ?_)
        simp
  · rintro n r t (⟨t, rfl, ht⟩ | ⟨t, rfl, ht⟩) i j
    · exact congrArg Sum.inl (hπ₁ n r t ht i j)
    · exact congrArg Sum.inr (hπ₂ n r t ht i j)
  · rintro (i | i)
    · obtain ⟨A, a, c, x, T, hx, hty, hT⟩ := h₁ i
      refine ⟨A, a, c, x, {q | ∃ v, q.1 = Sum.inl v ∧ (v, q.2) ∈ T}, hx, hty, hT.proper,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rintro _ z ⟨v, rfl, h⟩ _ z' ⟨v', rfl, h'⟩
        exact Sum.inl_injective.eq_iff.trans (hT.iso.eq_iff h h')
      · intro n r t z h
        choose v hv hvz using h
        obtain rfl : t = Sum.inl ∘ v := funext hv
        refine Iff.trans ⟨?_, fun h => Or.inl ⟨v, rfl, h⟩⟩ (hT.iso.rel_iff r hvz)
        rintro (⟨t, h, ht⟩ | ⟨t, h, -⟩)
        · obtain rfl : v = t := Sum.inl_injective.comp_left h
          exact ht
        · exact absurd (congrFun h 0) Sum.inl_ne_inr
      · rintro _ z ⟨v, rfl, h⟩
        exact hT.lab_eq h
      · rintro _ z ⟨v, rfl, h⟩
        exact ⟨congrArg Sum.inl (hT.mem h).1, (hT.mem h).2⟩
      · rintro (v | v) hv
        · obtain ⟨z, hz⟩ := hT.left v (Sum.inl_injective hv)
          exact ⟨z, v, rfl, hz⟩
        · exact absurd hv.symm Sum.inl_ne_inr
      · intro z hz
        obtain ⟨v, hv⟩ := hT.right z hz
        exact ⟨Sum.inl v, v, rfl, hv⟩
    · obtain ⟨A, a, c, x, T, hx, hty, hT⟩ := h₂ i
      refine ⟨A, a, c, x, {q | ∃ v, q.1 = Sum.inr v ∧ (v, q.2) ∈ T}, hx, hty, hT.proper,
        ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · rintro _ z ⟨v, rfl, h⟩ _ z' ⟨v', rfl, h'⟩
        exact Sum.inr_injective.eq_iff.trans (hT.iso.eq_iff h h')
      · intro n r t z h
        choose v hv hvz using h
        obtain rfl : t = Sum.inr ∘ v := funext hv
        refine Iff.trans ⟨?_, fun h => Or.inr ⟨v, rfl, h⟩⟩ (hT.iso.rel_iff r hvz)
        rintro (⟨t, h, -⟩ | ⟨t, h, ht⟩)
        · exact absurd (congrFun h 0) Sum.inr_ne_inl
        · obtain rfl : v = t := Sum.inr_injective.comp_left h
          exact ht
      · rintro _ z ⟨v, rfl, h⟩
        exact hT.lab_eq h
      · rintro _ z ⟨v, rfl, h⟩
        exact ⟨congrArg Sum.inr (hT.mem h).1, (hT.mem h).2⟩
      · rintro (v | v) hv
        · exact absurd hv Sum.inl_ne_inr
        · obtain ⟨z, hz⟩ := hT.left v (Sum.inr_injective hv)
          exact ⟨z, v, rfl, hz⟩
      · intro z hz
        obtain ⟨v, hv⟩ := hT.right z hz
        exact ⟨Sum.inr v, v, rfl, hv⟩

/-- The part of a labelled structure with an order that belongs to a set `O` of elements. -/
def OStr.sub {Λ : Type v} (X : OStr.{u} σ Λ) (O : Set X.V) : OStr.{u} σ Λ where
  V := O
  str n r t := X.str n r fun i => (t i).1
  lab x := X.lab x.1
  lt x y := X.lt x.1 y.1

/-- A word without elements. -/
theorem exists_word (D R : ℕ) (Ty : ∀ {A : Type u}, Str σ A → A → Prop) (p : Fin s) :
    ∃ X, Word D R Ty p X :=
  ⟨⟨PEmpty, fun _ _ _ => False, PEmpty.elim, fun _ _ => False⟩, inferInstance,
    ⟨PEmpty.elim, fun x => x.elim, fun x => x.elim⟩, PEmpty, inferInstance, id,
    fun _ _ _ h => h.elim, fun i => i.elim⟩

/-- A saturated set of points near the colour `p` in a finite coloured structure with an order is a
word. -/
theorem word_part [Finite A] {a : Str σ A} {D R : ℕ} {c : A → Fin s} {p : Fin s}
    {Ty : ∀ {A : Type u}, Str σ A → A → Prop} (hc : Proper (gaif a) D c Set.univ)
    (hD : 2 * R + 1 ≤ D) {key : A → ℕ} (hkey : Function.Injective key) {O : Set A}
    (hO : O ⊆ Reg a R c p) (hsat : Sat a R c p O) (hty : ∀ x ∈ O, c x = p → Ty a x) :
    Word D R Ty p ((colStr a R c key).sub O) := by
  have hcentre : ∀ z : O, ∃ x : {x // x ∈ O ∧ c x = p}, Near (gaif a) R x.1 z.1 := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hx, hxz⟩ := hO hz
    exact ⟨⟨x, hsat x hx z hz hxz x (Near.refl _ _ _), hx⟩, hxz⟩
  choose π hπ using hcentre
  have huniq : ∀ (z z' : O), Near (gaif a) 1 z.1 z'.1 → π z = π z' := fun z z' h =>
    Subtype.ext (centre_unique hc hD (π z).2.2 (π z').2.2 (hπ z) (hπ z') h)
  refine ⟨inferInstanceAs (Finite O), ⟨fun v => key v.1, hkey.comp Subtype.val_injective,
    fun _ _ => Iff.rfl⟩, {x // x ∈ O ∧ c x = p}, inferInstance, π,
    fun n r t ht i j => huniq _ _ (near_of_rel (a := a) (t := fun i => (t i).1) ht i j), ?_⟩
  rintro ⟨x, hxO, hx⟩
  refine ⟨A, a, c, x, {q | q.1.1 = q.2 ∧ Near (gaif a) R x q.2}, hx, hty x hxO hx, hc,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro v z hv v' z' hv'
    obtain rfl : v.1 = z := hv.1
    obtain rfl : v'.1 = z' := hv'.1
    exact Subtype.ext_iff
  · intro n r t z h
    obtain rfl : (fun i => (t i).1) = z := funext fun i => (h i).1
    exact Iff.rfl
  · intro v z hv
    obtain rfl : v.1 = z := hv.1
    rfl
  · intro v z hv
    obtain rfl : v.1 = z := hv.1
    exact ⟨Subtype.ext (centre_unique hc hD (π v).2.2 hx (hπ v) hv.2 (Near.refl _ _ _)), hv.2⟩
  · intro v hv
    have h := hπ v
    rw [show π v = ⟨x, hxO, hx⟩ from hv] at h
    exact ⟨v.1, rfl, h⟩
  · intro z hz
    exact ⟨⟨z, hsat x hx x hxO (Near.refl _ _ _) z hz⟩, rfl, hz⟩

end P0118
