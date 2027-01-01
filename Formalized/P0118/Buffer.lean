module

public import Formalized.P0118.Logic
public import Formalized.P0118.Power
public import Mathlib.Data.Fintype.Lattice

/-!
# P0118: buffers

Let `U` be a class of structures with labels and orders that is closed under sums. Then there is a
structure `J` in `U`, a *buffer*, such that Duplicator can go on for `k` rounds on `J + M + J` and
`J`, for every structure `M` in `U` (`P0118.exists_buffer`). So nobody can see in `k` rounds what
has been put between two copies of `J`.

The classes of the equivalence relation `P0118.Similar k` form a finite semigroup `K` with the sum
as multiplication. By `P0118.Similar.pow_succ` the powers of every element are constant from some
exponent on. In such a semigroup there is an element `e` with `e x e = e` for all `x`
(`P0118.exists_absorbing`): take `y` such that the right ideal `y K` has as few elements as
possible, and an idempotent power of an element of this ideal.
-/

@[expose] public section

namespace P0118

universe u v w z

/-! ### Finite semigroups in which the powers become constant -/

/-- The power `x ^ (n + 1)` in a semigroup. -/
def npow {K : Type u} [Mul K] (x : K) : ℕ → K
  | 0 => x
  | n + 1 => npow x n * x

/-- In a finite semigroup in which the powers of every element are constant from some exponent on
there is an element `e` with `e x e = e` for all `x`. -/
theorem exists_absorbing {K : Type u} [Semigroup K] [Finite K] [Nonempty K]
    (hK : ∀ x : K, ∃ n, npow x (n + 1) = npow x n) : ∃ e : K, ∀ x, e * x * e = e := by
  -- a right ideal `y K` with the smallest number of elements
  obtain ⟨y, hy⟩ := Finite.exists_min fun y : K => (Set.range (y * ·)).ncard
  have hmin : ∀ u ∈ Set.range (y * ·), Set.range (u * ·) = Set.range (y * ·) := by
    rintro _ ⟨z, rfl⟩
    refine Set.eq_of_subset_of_ncard_le ?_ (hy _) (Set.toFinite _)
    rintro _ ⟨x, rfl⟩
    exact ⟨z * x, (mul_assoc _ _ _).symm⟩
  have hpow : ∀ u ∈ Set.range (y * ·), ∀ n, npow u n ∈ Set.range (y * ·) := by
    intro u hu n
    induction n with
    | zero => exact hu
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      exact ⟨z * u, by simp only at hz ⊢; rw [npow, ← hz, mul_assoc]⟩
  -- an idempotent in this ideal
  obtain ⟨n, hn⟩ := hK (y * y)
  have he : npow (y * y) n * npow (y * y) n = npow (y * y) n := by
    have key : ∀ j, npow (y * y) n * npow (y * y) j = npow (y * y) n := by
      intro j
      induction j with
      | zero => exact hn
      | succ j ih =>
        rw [npow, ← mul_assoc, ih]
        exact hn
    exact key n
  have heR : npow (y * y) n ∈ Set.range (y * ·) := hpow _ ⟨y, rfl⟩ n
  generalize npow (y * y) n = e at he heR
  refine ⟨e, fun x => ?_⟩
  have hzR : e * x * e ∈ Set.range (y * ·) := by
    obtain ⟨z, rfl⟩ := heR
    exact ⟨z * x * (y * z), by simp only [mul_assoc]⟩
  have hze : e * x * e * e = e * x * e := by rw [mul_assoc, he]
  generalize e * x * e = t at hzR hze
  obtain ⟨m, hm⟩ := hK t
  have hcomm : ∀ j, t * npow t j = npow t (j + 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [npow, ← mul_assoc, ih]
      rfl
  obtain ⟨w, hw⟩ : e ∈ Set.range (npow t m * ·) := by
    rw [hmin _ (hpow t hzR m)]
    exact heR
  simp only at hw
  calc t = t * e := hze.symm
    _ = t * npow t m * w := by rw [← hw, mul_assoc]
    _ = e := by rw [hcomm, hm, hw]

/-! ### Finitely many classes -/

/-- The relation symbols for structures with labels and an order: besides the symbols in `σ` there
is a symbol with one argument for every label, and a symbol with two arguments for the order. -/
inductive OSym (σ : ℕ → Type w) (Λ : Type z) : ℕ → Type (max w z)
  | rel {n : ℕ} (r : σ n) : OSym σ Λ n
  | lab (l : Λ) : OSym σ Λ 1
  | lt : OSym σ Λ 2

instance {σ : ℕ → Type w} {Λ : Type z} [Finite (Σ n, σ n)] [Finite Λ] :
    Finite (Σ n, OSym σ Λ n) := by
  let f : (Σ n, σ n) ⊕ (Λ ⊕ Unit) → Σ n, OSym σ Λ n
    | .inl r => ⟨r.1, .rel r.2⟩
    | .inr (.inl l) => ⟨1, .lab l⟩
    | .inr (.inr _) => ⟨2, .lt⟩
  refine Finite.of_surjective f ?_
  rintro ⟨n, r | l | _⟩
  · exact ⟨.inl ⟨n, r⟩, rfl⟩
  · exact ⟨.inr (.inl l), rfl⟩
  · exact ⟨.inr (.inr ()), rfl⟩

variable {σ : ℕ → Type w} {Λ : Type z}

/-- A structure with labels and an order as a structure with more relations. -/
def OStr.toStr (X : OStr.{u} σ Λ) : Str (OSym σ Λ) X.V
  | _, .rel r, t => X.str _ r t
  | _, .lab l, t => X.lab (t 0) = l
  | _, .lt, t => X.lt (t 0) (t 1)

theorem pos_of_fullIso {X : OStr.{u} σ Λ} {Y : OStr.{v} σ Λ} {S : Set (X.V × Y.V)}
    (h : FullIso X.toStr Y.toStr S) : Pos X Y S where
  iso :=
    { eq_iff := h.1.eq_iff
      rel_iff := fun _ r _ _ hxy => h.1.rel_iff (.rel r) hxy }
  lab_eq x y hxy := (h.1.rel_iff (.lab (Y.lab y)) (x := ![x]) (y := ![y])
    (fun i => by simpa using hxy)).2 rfl
  lt_iff x y hxy x' y' hxy' _ := h.1.rel_iff .lt (x := ![x, x']) (y := ![y, y'])
    (by simp [Fin.forall_fin_two, hxy, hxy'])

theorem Similar.exists_types [Finite (Σ n, σ n)] [Finite Λ] (k : ℕ) :
    ∃ (T : Type (max w z)) (_ : Finite T) (ty : OStr.{u} σ Λ → T),
      ∀ X Y, ty X = ty Y → Similar k X Y := by
  obtain ⟨T, hT, ty, h⟩ := P0118.exists_types.{max w z, u} (OSym σ Λ) k 0
  refine ⟨T, hT, fun X => ty X.toStr Fin.elim0, fun X Y hXY => ?_⟩
  exact (Game.weaken (fun _ => pos_of_fullIso) ((h _ _ _ _).1 hXY)).anti_pos (Set.empty_subset _)

/-! ### Buffers -/

/-- **Buffers.** Let `U` be a class of structures with labels and orders that is closed under sums.
There is a structure `J` in `U` such that for every `M` in `U` Duplicator can go on for `k` rounds
on `J + M + J` and `J`. -/
theorem exists_buffer [Finite (Σ n, σ n)] [Finite Λ] (k : ℕ) (U : OStr.{u} σ Λ → Prop)
    (hU : ∀ X Y, U X → U Y → U (X.sum Y)) (hne : ∃ X, U X) :
    ∃ J, U J ∧ ∀ M, U M → Similar k ((J.sum M).sum J) J := by
  let st : Setoid {X : OStr.{u} σ Λ // U X} :=
    ⟨fun X Y => Similar k X.1 Y.1, ⟨fun _ => Similar.refl _, Similar.symm, Similar.trans⟩⟩
  let mul : Quotient st → Quotient st → Quotient st :=
    Quotient.map₂ (fun X Y => ⟨X.1.sum Y.1, hU _ _ X.2 Y.2⟩) fun _ _ h _ _ h' => Similar.sum h h'
  let _ : Semigroup (Quotient st) :=
    { mul := mul
      mul_assoc := by
        rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩
        exact Quotient.sound (Similar.sum_assoc X.1 Y.1 Z.1) }
  have : Nonempty (Quotient st) := hne.elim fun X hX => ⟨⟦⟨X, hX⟩⟧⟩
  have : Finite (Quotient st) := by
    obtain ⟨T, _, ty, h⟩ := Similar.exists_types.{u} (σ := σ) (Λ := Λ) k
    refine Finite.of_injective (fun q : Quotient st => ty q.out.1) fun q q' hq => ?_
    have h1 : q.out ≈ q'.out := h _ _ hq
    rw [← q.out_eq, ← q'.out_eq]
    exact Quotient.sound h1
  have hpow : ∀ X (hX : U X) n, ∃ h : U (X.pow n),
      npow (⟦⟨X, hX⟩⟧ : Quotient st) n = ⟦⟨X.pow n, h⟩⟧ := by
    intro X hX n
    induction n with
    | zero => exact ⟨hX, rfl⟩
    | succ n ih =>
      obtain ⟨h, h'⟩ := ih
      refine ⟨hU _ _ h hX, ?_⟩
      rw [npow, h']
      rfl
  obtain ⟨⟨J, hJ⟩, he⟩ := exists_absorbing (K := Quotient st) (by
    rintro ⟨X, hX⟩
    refine ⟨2 ^ k, ?_⟩
    obtain ⟨h1, h1'⟩ := hpow X hX (2 ^ k + 1)
    obtain ⟨h2, h2'⟩ := hpow X hX (2 ^ k)
    change npow (⟦⟨X, hX⟩⟧ : Quotient st) _ = npow ⟦⟨X, hX⟩⟧ _
    rw [h1', h2']
    exact Quotient.sound (Similar.pow_succ X le_rfl).symm)
  exact ⟨J, hJ, fun M hM => Quotient.exact (he ⟦⟨M, hM⟩⟧)⟩

end P0118
