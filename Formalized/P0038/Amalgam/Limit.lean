module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Limits of sequences of groups and of division rings

* `P0038.exists_ring_limit`: the direct limit of a sequence of division rings, described by its
  properties.
* `P0038.exists_group_limit`: the direct limit of a sequence of groups with injective homomorphisms.
* `P0038.exists_ringHom_of_directed`: compatible homomorphisms from the members of an increasing
  sequence of division subrings have a common extension to the union.
-/

@[expose] public section

namespace P0038

/-- The direct limit of a sequence of division rings. -/
theorem exists_ring_limit {R : ℕ → Type} [∀ n, DivisionRing (R n)]
    (k : ∀ n m : ℕ, n ≤ m → R n →+* R m) (h₁ : ∀ n x, k n n le_rfl x = x)
    (h₂ : ∀ n m l (h : n ≤ m) (h' : m ≤ l) x, k m l h' (k n m h x) = k n l (h.trans h') x) :
    ∃ (L : Type) (_ : DivisionRing L) (f : ∀ n, R n →+* L),
      (∀ n m h x, f m (k n m h x) = f n x) ∧ ∀ x, ∃ n y, f n y = x := by
  have : DirectedSystem R (k · · ·) := ⟨fun n x => h₁ n x, fun n m l h h' x => h₂ l m n h h' x⟩
  refine ⟨DirectLimit R k, inferInstance, fun n =>
    { toFun := fun x => ⟦⟨n, x⟩⟧
      map_one' := (DirectLimit.one_def n).symm
      map_mul' := fun x y => (DirectLimit.mul_def n x y).symm
      map_zero' := (DirectLimit.zero_def n).symm
      map_add' := fun x y => (DirectLimit.add_def n x y).symm }, fun n m h x => ?_, fun x => ?_⟩
  · exact DirectLimit.mk_apply n m x h
  · obtain ⟨n, y, rfl⟩ := DirectLimit.exists_eq_mk _ x
    exact ⟨n, y, rfl⟩

/-- The direct limit of a sequence of groups with injective homomorphisms. -/
theorem exists_group_limit {Gn : ℕ → Type} [∀ n, Group (Gn n)]
    (i : ∀ n m : ℕ, n ≤ m → Gn n →* Gn m) (hi : ∀ n m h, Function.Injective (i n m h))
    (h₁ : ∀ n x, i n n le_rfl x = x)
    (h₂ : ∀ n m l (h : n ≤ m) (h' : m ≤ l) x, i m l h' (i n m h x) = i n l (h.trans h') x) :
    ∃ (G : Type) (_ : Group G) (s : ∀ n, Gn n →* G), (∀ n, Function.Injective (s n)) ∧
      (∀ n m h x, s m (i n m h x) = s n x) ∧ ∀ x, ∃ n y, s n y = x := by
  have : DirectedSystem Gn (i · · ·) := ⟨fun n x => h₁ n x, fun n m l h h' x => h₂ l m n h h' x⟩
  refine ⟨DirectLimit Gn i, inferInstance, fun n =>
    { toFun := fun x => ⟦⟨n, x⟩⟧
      map_one' := (DirectLimit.one_def n).symm
      map_mul' := fun x y => (DirectLimit.mul_def n x y).symm }, fun n => ?_, fun n m h x => ?_,
    fun x => ?_⟩
  · exact DirectLimit.mk_injective _ hi n
  · exact DirectLimit.mk_apply n m x h
  · obtain ⟨n, y, rfl⟩ := DirectLimit.exists_eq_mk _ x
    exact ⟨n, y, rfl⟩

/-- Let the division subring `S` be the union of the increasing sequence of division subrings `T n`.
Compatible homomorphisms on the `T n` have a common extension to `S`. -/
theorem exists_ringHom_of_directed {L L' : Type*} [DivisionRing L] [DivisionRing L']
    {S : Subfield L} (T : ℕ → Subfield L) (hT : ∀ n m, n ≤ m → T n ≤ T m) (hTS : ∀ n, T n ≤ S)
    (hS : ∀ x ∈ S, ∃ n, x ∈ T n) (f : ∀ n, T n →+* L')
    (hf : ∀ n m (h : n ≤ m) x, f m (Subfield.inclusion (hT n m h) x) = f n x) :
    ∃ ε : S →+* L', ∀ n x, ε (Subfield.inclusion (hTS n) x) = f n x := by
  choose N hN using fun x : S => hS x x.2
  let ε (x : S) : L' := f (N x) ⟨x, hN x⟩
  have key (x : S) (n : ℕ) (hx : (x : L) ∈ T n) : ε x = f n ⟨x, hx⟩ :=
    (hf (N x) (max (N x) n) (le_max_left _ _) ⟨x, hN x⟩).symm.trans
      (hf n (max (N x) n) (le_max_right _ _) ⟨x, hx⟩)
  have key₂ (x y : S) : ∃ n, (x : L) ∈ T n ∧ (y : L) ∈ T n :=
    ⟨max (N x) (N y), hT _ _ (le_max_left _ _) (hN x), hT _ _ (le_max_right _ _) (hN y)⟩
  refine ⟨
    { toFun := ε
      map_one' := (key 1 0 (one_mem _)).trans (map_one (f 0))
      map_zero' := (key 0 0 (zero_mem _)).trans (map_zero (f 0))
      map_mul' := fun x y => ?_
      map_add' := fun x y => ?_ }, fun n x => key _ n x.2⟩
  · obtain ⟨n, hx, hy⟩ := key₂ x y
    rw [key x n hx, key y n hy, key (x * y) n (mul_mem hx hy), ← map_mul]
    rfl
  · obtain ⟨n, hx, hy⟩ := key₂ x y
    rw [key x n hx, key y n hy, key (x + y) n (add_mem hx hy), ← map_add]
    rfl

end P0038
