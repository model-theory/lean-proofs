module

public import Formalized.Common.OMinimalEulerSort
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cauchy's theorem for definable groups in o-minimal structures

Let `G` be a definable group in an o-minimal expansion of a dense linear order. If a prime number
`p` divides the Euler characteristic of `G`, then `G` has an element of order `p`
(`FirstOrder.Language.exists_orderOf_eq_of_dvd_euler`). This is a theorem of Strzebonski. The proof
is McKay's proof of Cauchy's theorem for finite groups: the cyclic group of order `p` acts on the
set of all `p`-tuples of elements of `G` with product `1` by rotation, and the fixed points are the
constant tuples.

The class `FirstOrder.Language.DefinableMul` says that the multiplication of a group is definable.
With it, the tactic `fun_prop` knows that products, inverses and powers of definable maps are
definable.

## References

* A. Strzebonski, *Euler characteristic in semialgebraic and other o-minimal groups*, Journal of
  Pure and Applied Algebra 96 (1994), 173–201.
* J. H. McKay, *Another proof of Cauchy's group theorem*, American Mathematical Monthly 66 (1959),
  119.
-/

@[expose] public section

open Set

universe w

namespace FirstOrder.Language

section Mul

variable (L : Language) (M : Type*) [L.Structure M]

/-- The multiplication of the group is definable. -/
class DefinableMul (G : Type*) [Group G] [PlotSpace L M G] : Prop where
  definable_mul : L.DefinableOver (univ : Set M) fun p : G × G => p.1 * p.2

variable {L M} {X G : Type*} [PlotSpace L M X] [Group G] [PlotSpace L M G] [DefinableMul L M G]

namespace DefinableOver

@[fun_prop]
theorem mul_group {f g : X → G} (hf : L.DefinableOver (univ : Set M) f)
    (hg : L.DefinableOver (univ : Set M) g) : L.DefinableOver (univ : Set M) fun x => f x * g x :=
  DefinableMul.definable_mul.comp (hf.prodMk hg)

@[fun_prop]
theorem inv_group [IsSort L M G] {f : X → G} (hf : L.DefinableOver (univ : Set M) f) :
    L.DefinableOver (univ : Set M) fun x => (f x)⁻¹ := by
  refine .of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp
    (?_ : L.DefinableOver (univ : Set M) fun p : X × G => f p.1 * p.2 = 1))
  · exact inv_eq_iff_mul_eq_one.symm
  · exact .eq_sort (.mul_group (hf.comp .fst) .snd) (.const_sort 1)

@[fun_prop]
theorem pow_group [IsSort L M G] {f : X → G} (hf : L.DefinableOver (univ : Set M) f) (n : ℕ) :
    L.DefinableOver (univ : Set M) fun x => f x ^ n := by
  induction n with
  | zero => simpa using DefinableOver.const_sort (1 : G)
  | succ n ih => simpa only [pow_succ] using ih.mul_group hf

/-- Products of finitely many definable maps are definable. -/
theorem prod_ofFn [IsSort L M G] {n : ℕ} {f : X → Fin n → G}
    (hf : L.DefinableOver (univ : Set M) f) :
    L.DefinableOver (univ : Set M) fun x => (List.ofFn (f x)).prod := by
  induction n with
  | zero => simpa using DefinableOver.const_sort (1 : G)
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact .mul_group (.comp (.apply 0) hf) (ih (.pi fun i => .comp (.apply i.succ) hf))

end DefinableOver

end Mul

/-! ### The rotation of tuples -/

section Rotation

variable {G : Type*} {p : ℕ} [NeZero p]

/-- The cyclic group of order `p` acts on `p`-tuples by rotation. -/
@[reducible] def rotationAction (G : Type*) (p : ℕ) [NeZero p] :
    MulAction (Multiplicative (Fin p)) (Fin p → G) where
  smul g x i := x (i + g.toAdd)
  one_smul x := funext fun i => congrArg x (add_zero i)
  mul_smul g h x := funext fun i => congrArg x (add_assoc i g.toAdd h.toAdd).symm

variable [Group G]

/-- The set of all `p`-tuples with product `1` is invariant under rotation. -/
theorem prod_ofFn_rotation {x : Fin p → G} (hx : (List.ofFn x).prod = 1) (k : Fin p) :
    (List.ofFn fun i => x (i + k)).prod = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  -- Rotation by one step.
  have h₁ {x : Fin (n + 1) → G} (hx : (List.ofFn x).prod = 1) :
      (List.ofFn fun i => x (i + 1)).prod = 1 := by
    rw [List.ofFn_succ, List.prod_cons] at hx
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      Fin.last_add_one, ← mul_eq_one_comm]
    simpa only [Fin.coeSucc_eq_succ] using hx
  induction k using Fin.induction with
  | zero => simpa using hx
  | succ k ih =>
    have h₂ := h₁ ih
    simpa only [← Fin.coeSucc_eq_succ, add_assoc, add_comm (1 : Fin (n + 1))] using h₂

end Rotation

variable {L : Language} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {G : Type w} [Group G] [PlotSpace L M G] [IsSort L M G] [HasCoordinates L M G]
  [DefinableMul L M G]

/-- **Cauchy's theorem for definable groups.** If a prime number `p` divides the Euler
characteristic of a definable group, then the group has an element of order `p`. -/
theorem exists_orderOf_eq_of_dvd_euler {p : ℕ} [hp : Fact p.Prime]
    (h : (p : ℤ) ∣ L.euler M (univ : Set G)) : ∃ x : G, orderOf x = p := by
  by_contra! hno
  have hone (x : G) (hx : x ^ p = 1) : x = 1 := by
    by_contra hx'
    exact hno x (orderOf_eq_prime hx hx')
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let X : Set (Fin p → G) := {x | (List.ofFn x).prod = 1}
  have hX : L.IsDefinableSetOver (univ : Set M) X :=
    .eq_sort (DefinableOver.prod_ofFn .id) (.const_sort 1)
  -- The Euler characteristic of the set of all tuples with product `1`.
  have hXe : (p : ℤ) ∣ L.euler M X := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
    have h₁ : X = (fun y : Fin n → G => (Fin.cons (List.ofFn y).prod⁻¹ y : Fin (n + 1) → G)) ''
        univ := by
      ext x
      simp only [X, mem_ofPred_eq, List.ofFn_succ, List.prod_cons, image_univ, mem_range]
      constructor
      · intro hx
        refine ⟨Fin.tail x, ?_⟩
        rw [show (List.ofFn (Fin.tail x)).prod⁻¹ = x 0 from inv_eq_of_mul_eq_one_left hx]
        exact Fin.cons_self_tail x
      · rintro ⟨y, rfl⟩
        simp
    rw [h₁, euler_image (.finCons (.inv_group (.prod_ofFn .id)) .id) isDefinableSetOver_univ
      fun y _ y' _ h => (Fin.cons_inj.1 h).2, euler_univ_pi]
    refine dvd_pow h fun hn => ?_
    subst hn
    exact hp.out.one_lt.ne' rfl
  have h₁ : L.IsDefinableSetOver (univ : Set M) ({1} : Set (Fin p → G)) :=
    .eq_sort .id (.const_sort 1)
  have h₂ : L.IsDefinableSetOver (univ : Set M) (X \ {1}) := hX.and h₁.not
  -- The rotation acts freely on the set without the constant tuple `1`.
  let act := rotationAction G p
  have hinv (g : Multiplicative (Fin p)) (x : Fin p → G) (hx : x ∈ X \ {1}) : g • x ∈ X \ {1} := by
    refine ⟨prod_ofFn_rotation hx.1 _, fun h => hx.2 (funext fun i => ?_)⟩
    have h₃ := congrFun (show g • x = 1 from h) (i - g.toAdd)
    exact (congrArg x (sub_add_cancel i g.toAdd)).symm.trans h₃
  have hfree (x : Fin p → G) (hx : x ∈ X \ {1}) (g : Multiplicative (Fin p)) (hg : g • x = x) :
      g = 1 := by
    by_contra hg'
    have h₃ (i : Fin p) : x (i + g.toAdd) = x i := congrFun hg i
    have h₄ (k : ℕ) : x (k • g.toAdd) = x 0 := by
      induction k with
      | zero => rw [zero_smul]
      | succ k ih => rw [succ_nsmul, h₃, ih]
    have h₅ : x = fun _ => x 0 := by
      ext i
      obtain ⟨k, hk⟩ := (mem_multiples_of_prime_card (Nat.card_fin p) hg' (g' := i))
      rw [← hk]
      exact h₄ k
    refine hx.2 (h₅.trans (funext fun _ => hone _ ?_))
    have h₆ : (List.ofFn x).prod = 1 := hx.1
    rw [h₅, List.ofFn_const, List.prod_replicate] at h₆
    exact h₆
  have h₃ := card_dvd_euler_preimage (L := L) (M := M) (f := fun x : Fin p → G => x) .id
    (A := X \ {1}) h₂ (e := 1) one_ne_zero (fun z _ => euler_singleton z)
    (P := Multiplicative (Fin p)) (fun g => .pi fun i => .apply (i + g.toAdd)) hinv hfree
  have h₄ : X = X \ {1} ∪ {1} := by
    rw [sdiff_union_self, eq_comm, union_eq_left, singleton_subset_iff]
    change (List.ofFn fun _ : Fin p => (1 : G)).prod = 1
    rw [List.ofFn_const, List.prod_replicate, one_pow]
  rw [h₄, euler_union h₂ h₁ disjoint_sdiff_left, euler_singleton] at hXe
  have h₅ : (Nat.card (Multiplicative (Fin p)) : ℤ) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fin]
  rw [h₅] at h₃
  have h₆ : (p : ℤ) ∣ 1 := (dvd_add_right h₃).1 hXe
  exact hp.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h₆)

end FirstOrder.Language
