module

public import Formalized.P0118.Defs
public import Formalized.P0118.Game
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum

/-!
# P0118: games and first-order formulas

Let `L` be a language with only relation symbols, and let `M` and `N` be `L`-structures. This file
proves the two halves of the theorem of Ehrenfeucht and Fraïssé.

* If Duplicator can go on for `k` rounds, then corresponding tuples satisfy the same formulas of
  quantifier rank at most `k` (`P0118.realize_iff_of_game`).
* If `L` has finitely many symbols, then there are finitely many formulas of quantifier rank at most
  `k` such that Duplicator can go on for `k` rounds as soon as two tuples satisfy the same of these
  formulas (`P0118.exists_formulas`).

It follows that there are only finitely many types of elements with respect to the game with `k`
rounds (`P0118.exists_types`).
-/

@[expose] public section

namespace P0118

open FirstOrder Language Structure

universe u v w w'

variable {L : Language.{u, v}} {M : Type w} {N : Type w'}

/-- The relations of an `L`-structure. -/
def relStr (L : Language.{u, v}) (M : Type w) [L.Structure M] : Str L.Relations M :=
  fun _ R x => RelMap R x

theorem exists_eq_var [L.IsRelational] {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) :
    ∃ i, t = .var (.inr i) := by
  cases t with
  | var i =>
    cases i with
    | inl e => exact e.elim
    | inr i => exact ⟨i, rfl⟩
  | func f _ => exact isEmptyElim f

section

variable [L.Structure M] [L.Structure N]

/-- If Duplicator can go on for `k` rounds, then corresponding tuples satisfy the same formulas of
quantifier rank at most `k`. -/
theorem realize_iff_of_game [L.IsRelational] {n : ℕ} (φ : L.BoundedFormula Empty n) :
    ∀ {k : ℕ} {S : Set (M × N)} {x : Fin n → M} {y : Fin n → N}, quantifierRank φ ≤ k →
      (∀ i, (x i, y i) ∈ S) →
      Game (FullIso (relStr L M) (relStr L N)) Set.univ Set.univ k S →
      (φ.Realize default x ↔ φ.Realize default y) := by
  induction φ with
  | falsum => intro k S x y _ _ _; exact Iff.rfl
  | equal t₁ t₂ =>
    intro k S x y _ hxy h
    obtain ⟨i, rfl⟩ := exists_eq_var t₁
    obtain ⟨j, rfl⟩ := exists_eq_var t₂
    exact h.pos.1.eq_iff (hxy i) (hxy j)
  | @rel n l R ts =>
    intro k S x y _ hxy h
    choose i hi using fun j => exists_eq_var (ts j)
    obtain rfl : ts = fun j => .var (.inr (i j)) := funext hi
    cases l with
    | zero => exact h.pos.2 R _ _
    | succ l => exact h.pos.1.rel_iff R fun j => hxy (i j)
  | imp φ ψ ihφ ihψ =>
    intro k S x y hk hxy h
    exact imp_congr (ihφ ((le_max_left _ _).trans hk) hxy h)
      (ihψ ((le_max_right _ _).trans hk) hxy h)
  | @all n φ ih =>
    intro k S x y hk hxy h
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_add_of_le' (by
      simp only [quantifierRank] at hk; omega)
    have hk' : quantifierRank φ ≤ k := by simp only [quantifierRank] at hk; omega
    have key : ∀ u v, Game (FullIso (relStr L M) (relStr L N)) Set.univ Set.univ k
        (insert (u, v) S) → (φ.Realize default (Fin.snoc x u : Fin (n + 1) → M) ↔
          φ.Realize default (Fin.snoc y v : Fin (n + 1) → N)) := by
      intro u v huv
      refine ih hk' (fun i => ?_) huv
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simpa using Or.inr (hxy i)
    simp only [BoundedFormula.realize_all]
    constructor
    · intro hx v
      obtain ⟨u, -, huv⟩ := h.2.2 v (Set.mem_univ v)
      exact (key u v huv).1 (hx u)
    · intro hy u
      obtain ⟨v, -, huv⟩ := h.2.1 u (Set.mem_univ u)
      exact (key u v huv).2 (hy v)

end

/-! ### Finitely many formulas -/

theorem quantifierRank_not {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) :
    quantifierRank φ.not = quantifierRank φ :=
  max_eq_left (Nat.zero_le _)

theorem quantifierRank_inf {α : Type w} {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    quantifierRank (φ ⊓ ψ) = max (quantifierRank φ) (quantifierRank ψ) := by
  change quantifierRank (φ.imp ψ.not).not = _
  rw [quantifierRank_not, quantifierRank, quantifierRank_not]

theorem quantifierRank_ex {α : Type w} {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    quantifierRank φ.ex = quantifierRank φ + 1 := by
  change quantifierRank φ.not.all.not = _
  rw [quantifierRank_not, quantifierRank, quantifierRank_not]

theorem quantifierRank_iInf_le {α : Type w} {n k : ℕ} {ι : Type w'} [Finite ι]
    (f : ι → L.BoundedFormula α n) (hf : ∀ i, quantifierRank (f i) ≤ k) :
    quantifierRank (BoundedFormula.iInf f) ≤ k := by
  have key : ∀ l : List ι, quantifierRank ((l.map f).foldr (· ⊓ ·) ⊤) ≤ k := by
    intro l
    induction l with
    | nil => exact Nat.zero_le _
    | cons i l ih =>
      rw [List.map_cons, List.foldr_cons, quantifierRank_inf]
      exact max_le (hf i) ih
  exact key _

/-- The atomic formulas in the variables `x₀, …, xₙ₋₁`. -/
def atom (L : Language.{u, v}) (n : ℕ) :
    (Fin n × Fin n) ⊕ (Σ R : (Σ m, L.Relations m), (Fin R.1 → Fin n)) → L.BoundedFormula Empty n
  | .inl p => .equal (.var (.inr p.1)) (.var (.inr p.2))
  | .inr p => .rel p.1.2 fun l => .var (.inr (p.2 l))

open Classical in
/-- The formula which says that there is an element such that the formulas `φ i` with `i ∈ I`, and
only these, are true of the longer tuple. -/
noncomputable def extFormula {ι : Type w} [Finite ι] {n : ℕ}
    (φ : ι → L.BoundedFormula Empty (n + 1)) (I : Set ι) : L.BoundedFormula Empty n :=
  (BoundedFormula.iInf fun i => if i ∈ I then φ i else (φ i).not).ex

theorem quantifierRank_extFormula_le {ι : Type w} [Finite ι] {n k : ℕ}
    {φ : ι → L.BoundedFormula Empty (n + 1)} (hφ : ∀ i, quantifierRank (φ i) ≤ k) (I : Set ι) :
    quantifierRank (extFormula φ I) ≤ k + 1 := by
  rw [extFormula, quantifierRank_ex]
  refine Nat.succ_le_succ (quantifierRank_iInf_le _ fun i => ?_)
  split
  · exact hφ i
  · rw [quantifierRank_not]
    exact hφ i

theorem realize_extFormula [L.Structure M] {ι : Type w'} [Finite ι] {n : ℕ}
    (φ : ι → L.BoundedFormula Empty (n + 1)) (I : Set ι) (x : Fin n → M) :
    (extFormula φ I).Realize default x ↔
      ∃ u, ∀ i, i ∈ I ↔ (φ i).Realize default (Fin.snoc x u : Fin (n + 1) → M) := by
  simp only [extFormula, BoundedFormula.realize_ex, BoundedFormula.realize_iInf]
  refine exists_congr fun u => forall_congr' fun i => ?_
  by_cases hi : i ∈ I <;> simp [hi]

section

variable [L.Structure M] [L.Structure N]

theorem fullIso_of_atom {n : ℕ} {x : Fin n → M} {y : Fin n → N}
    (h : ∀ i, (atom L n i).Realize default x ↔ (atom L n i).Realize default y) :
    FullIso (relStr L M) (relStr L N) (Set.range fun i => (x i, y i)) := by
  have hrel : ∀ (m : ℕ) (R : L.Relations m) (x' : Fin m → M) (y' : Fin m → N),
      (∀ i, (x' i, y' i) ∈ Set.range fun i => (x i, y i)) → (RelMap R x' ↔ RelMap R y') := by
    intro m R x' y' hxy
    choose f hf using hxy
    obtain rfl : x' = fun i => x (f i) := funext fun i => (congrArg Prod.fst (hf i)).symm
    obtain rfl : y' = fun i => y (f i) := funext fun i => (congrArg Prod.snd (hf i)).symm
    exact h (.inr ⟨⟨m, R⟩, f⟩)
  refine ⟨⟨?_, fun n r x' y' hxy => hrel _ r x' y' hxy⟩, fun r x' y' => hrel 0 r x' y' nofun⟩
  rintro _ _ ⟨i, hi⟩ _ _ ⟨j, hj⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
  exact h (.inl (i, j))

end

/-- There are finitely many formulas of quantifier rank at most `k` such that Duplicator can go on
for `k` rounds as soon as two tuples satisfy the same of these formulas. -/
theorem exists_formulas (L : Language.{u, v}) [Finite (Σ n, L.Relations n)] :
    ∀ k n : ℕ, ∃ (ι : Type v) (_ : Finite ι) (φ : ι → L.BoundedFormula Empty n),
      (∀ i, quantifierRank (φ i) ≤ k) ∧
      ∀ (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] (x : Fin n → M) (y : Fin n → N),
        (∀ i, (φ i).Realize default x ↔ (φ i).Realize default y) →
        Game (FullIso (relStr L M) (relStr L N)) Set.univ Set.univ k
          (Set.range fun i => (x i, y i)) := by
  intro k
  induction k with
  | zero =>
    intro n
    refine ⟨_, inferInstance, atom L n, ?_, fun M N _ _ x y h => fullIso_of_atom h⟩
    rintro (_ | _) <;> exact le_rfl
  | succ k ih =>
    intro n
    obtain ⟨ι, _, φ, hφ, h⟩ := ih (n + 1)
    refine ⟨((Fin n × Fin n) ⊕ (Σ R : (Σ m, L.Relations m), (Fin R.1 → Fin n))) ⊕ Set ι,
      inferInstance, Sum.elim (atom L n) (extFormula φ), ?_, fun M N _ _ x y hxy => ?_⟩
    · rintro ((_ | _) | I)
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact quantifierRank_extFormula_le hφ I
    · have hsub : ∀ u v, insert (u, v) (Set.range fun i => (x i, y i)) ⊆
          Set.range fun i : Fin (n + 1) =>
            ((Fin.snoc x u : Fin (n + 1) → M) i, (Fin.snoc y v : Fin (n + 1) → N) i) := by
        rintro u v p (rfl | ⟨i, rfl⟩)
        · exact ⟨Fin.last n, by simp⟩
        · exact ⟨i.castSucc, by simp⟩
      refine ⟨fullIso_of_atom fun i => hxy (.inl i), fun u _ => ?_, fun v _ => ?_⟩
      · let I : Set ι := {i | (φ i).Realize default (Fin.snoc x u : Fin (n + 1) → M)}
        obtain ⟨v, hv⟩ := (realize_extFormula φ I y).1 ((hxy (.inr I)).1
          ((realize_extFormula φ I x).2 ⟨u, fun i => Iff.rfl⟩))
        exact ⟨v, trivial, (h M N _ _ hv).anti_fullIso (hsub u v)⟩
      · let I : Set ι := {i | (φ i).Realize default (Fin.snoc y v : Fin (n + 1) → N)}
        obtain ⟨u, hu⟩ := (realize_extFormula φ I x).1 ((hxy (.inr I)).2
          ((realize_extFormula φ I y).2 ⟨v, fun i => Iff.rfl⟩))
        exact ⟨u, trivial, (h M N _ _ fun i => (hu i).symm).anti_fullIso (hsub u v)⟩

/-! ### Types with respect to the game -/

/-- The language with the relation symbols `σ`. -/
def lang (σ : ℕ → Type v) : Language.{0, v} := ⟨fun _ => Empty, σ⟩

instance (σ : ℕ → Type v) : (lang σ).IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- A structure for the relation symbols `σ` as a first-order structure. -/
@[instance_reducible]
def toStructure {σ : ℕ → Type v} (a : Str σ M) : (lang σ).Structure M where
  funMap f := f.elim
  RelMap r x := a _ r x

/-- For every number `k` of rounds there is a finite set `T` of types such that every `n`-tuple in a
structure with the relation symbols `σ` has a type in `T`, and two tuples have the same type if and
only if Duplicator can go on for `k` rounds from the position that consists of these tuples. -/
theorem exists_types (σ : ℕ → Type v) [Finite (Σ n, σ n)] (k n : ℕ) :
    ∃ (T : Type v) (_ : Finite T) (ty : ∀ {A : Type w}, Str σ A → (Fin n → A) → T),
      ∀ {A B : Type w} (a : Str σ A) (b : Str σ B) (x : Fin n → A) (y : Fin n → B),
        ty a x = ty b y ↔
          Game (FullIso a b) Set.univ Set.univ k (Set.range fun i => (x i, y i)) := by
  have : Finite (Σ n, (lang σ).Relations n) := inferInstanceAs (Finite (Σ n, σ n))
  obtain ⟨ι, _, φ, hφ, h⟩ := exists_formulas.{0, v, w, w} (lang σ) k n
  refine ⟨Set ι, inferInstance, fun {A} a x => {i | @BoundedFormula.Realize _ A (toStructure a) _ _
    (φ i) default x}, fun {A B} a b x y => ⟨fun hxy => ?_, fun hxy => ?_⟩⟩
  · let := toStructure a
    let := toStructure b
    exact h A B x y fun i => Set.ext_iff.1 hxy i
  · let := toStructure a
    let := toStructure b
    ext i
    exact realize_iff_of_game (φ i) (hφ i) (fun j => Set.mem_range_self j) hxy

end P0118
