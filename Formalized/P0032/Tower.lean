module

public import Formalized.P0032.Stage
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# P0032: towers of stages and their limits

This file corresponds to Step 1 in the proof of Proposition 6.1 of the paper, together with
Lemma 4.1. A tower is a sequence of stages `S₀, S₁, …` such that `Sₙ` has level `n` and `Sₙ₊₁`
extends `Sₙ`, and such that the submodels of the stages exhaust the model `M`.

* `P0032.exists_limit`: automorphisms that agree on the submodels have a limit.
* `P0032.IsTower.exists_prod`: the infinite products of generators, one for every level. In the
  paper they are the images of elements of the group `D`.
* `P0032.IsTower.exists_value`: the limit of the automorphisms `B(Zₙ)⁻¹ A(Zₙ)` is a product of two
  commutators, and it acts trivially on every set with fewer than continuum many elements on which
  the group `T ∩ G_a` acts trivially.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinal commutatorElement

namespace P0032

universe u

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! ### Limits of automorphisms -/

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- Let `C₀ ⊆ C₁ ⊆ …` be sets that exhaust `M`, and let `Fₙ` be an automorphism that maps `Cₙ` onto
itself such that `Fₙ₊₁` and `Fₙ` agree on `Cₙ`. Then some automorphism agrees with `Fₙ` on `Cₙ` for
all `n`. -/
theorem exists_limit {C : ℕ → Set M} (hC : Monotone C) (hCM : ∀ x, ∃ n, x ∈ C n) {F : ℕ → aut M}
    (hF : ∀ n, Preserves (C n) (F n))
    (hFF : ∀ n, ∀ t ∈ C n, (F (n + 1) : Equiv.Perm M) t = (F n : Equiv.Perm M) t) :
    ∃ G : aut M, ∀ n, ∀ t ∈ C n, (G : Equiv.Perm M) t = (F n : Equiv.Perm M) t := by
  have h₁ {n m : ℕ} (hnm : n ≤ m) : ∀ t ∈ C n,
      (F m : Equiv.Perm M) t = (F n : Equiv.Perm M) t := by
    induction hnm with
    | refl => exact fun _ _ ↦ rfl
    | step hm ih => exact fun t ht ↦ (hFF _ t (hC hm ht)).trans (ih t ht)
  have hinv (n : ℕ) {t : M} (ht : t ∈ C n) : (F n : Equiv.Perm M)⁻¹ t ∈ C n :=
    ((hF n).inv t).mpr ht
  have h₂ {n m : ℕ} (hnm : n ≤ m) (t : M) (ht : t ∈ C n) :
      (F m : Equiv.Perm M)⁻¹ t = (F n : Equiv.Perm M)⁻¹ t := by
    rw [Equiv.Perm.inv_eq_iff_eq, h₁ hnm _ (hinv n ht)]
    simp
  choose n hn using hCM
  have h₃ {k : ℕ} {t : M} (ht : t ∈ C k) :
      (F (n t) : Equiv.Perm M) t = (F k : Equiv.Perm M) t := by
    rcases le_total (n t) k with h | h
    exacts [(h₁ h t (hn t)).symm, h₁ h t ht]
  have h₄ {k : ℕ} {t : M} (ht : t ∈ C k) :
      (F (n t) : Equiv.Perm M)⁻¹ t = (F k : Equiv.Perm M)⁻¹ t := by
    rcases le_total (n t) k with h | h
    exacts [(h₂ h t (hn t)).symm, h₂ h t ht]
  let G : Equiv.Perm M :=
    { toFun := fun t ↦ (F (n t) : Equiv.Perm M) t
      invFun := fun t ↦ (F (n t) : Equiv.Perm M)⁻¹ t
      left_inv := fun t ↦ by
        change (F (n ((F (n t) : Equiv.Perm M) t)) : Equiv.Perm M)⁻¹
          ((F (n t) : Equiv.Perm M) t) = t
        rw [h₄ ((hF (n t) t).mpr (hn t))]
        simp
      right_inv := fun t ↦ by
        change (F (n ((F (n t) : Equiv.Perm M)⁻¹ t)) : Equiv.Perm M)
          ((F (n t) : Equiv.Perm M)⁻¹ t) = t
        rw [h₃ (hinv (n t) (hn t))]
        simp }
  have hG (x y : M) : ∃ k, x ∈ C k ∧ y ∈ C k ∧ x + y ∈ C k ∧ x * y ∈ C k := by
    let k := max (max (n x) (n y)) (max (n (x + y)) (n (x * y)))
    exact ⟨k, hC (by omega) (hn x), hC (by omega) (hn y), hC (by omega) (hn (x + y)),
      hC (by omega) (hn (x * y))⟩
  refine ⟨⟨G, fun x y ↦ ?_, fun x y ↦ ?_⟩, fun k t ht ↦ h₃ ht⟩
  · obtain ⟨k, hx, hy, hxy, -⟩ := hG x y
    change (F _ : Equiv.Perm M) _ = (F _ : Equiv.Perm M) _ + (F _ : Equiv.Perm M) _
    rw [h₃ hx, h₃ hy, h₃ hxy]
    exact (F k).2.1 x y
  · obtain ⟨k, hx, hy, -, hxy⟩ := hG x y
    change (F _ : Equiv.Perm M) _ = (F _ : Equiv.Perm M) _ * (F _ : Equiv.Perm M) _
    rw [h₃ hx, h₃ hy, h₃ hxy]
    exact (F k).2.2 x y

/-! ### Towers -/

/-- A sequence of stages of the levels `0, 1, 2, …` that extend each other. The submodel of the
first stage contains `a`, and the submodels of all stages exhaust `M`. -/
structure IsTower (S : ℕ → StageData M) (a : M) : Prop where
  isStage (n : ℕ) : IsStage (S n) n
  extends_succ (n : ℕ) : Extends (S n) (S (n + 1)) n
  mem_carrier : a ∈ (S 0).carrier
  exists_mem (x : M) : ∃ n, x ∈ (S n).carrier

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- Automorphisms that agree on a set have the same products there. -/
theorem prodUpTo_apply_congr {C : Set M} {h h' : ℕ → aut M} (hh : ∀ i, Preserves C (h i))
    (hh' : ∀ i, ∀ t ∈ C, (h' i : Equiv.Perm M) t = (h i : Equiv.Perm M) t) (k : ℕ) :
    ∀ t ∈ C, ((prodUpTo h' k : aut M) : Equiv.Perm M) t =
      ((prodUpTo h k : aut M) : Equiv.Perm M) t := by
  induction k with
  | zero => exact fun _ _ ↦ rfl
  | succ k ih =>
    intro t ht
    rw [prodUpTo_succ, prodUpTo_succ]
    change ((prodUpTo h' k : aut M) : Equiv.Perm M) ((h' k : Equiv.Perm M) t) =
      ((prodUpTo h k : aut M) : Equiv.Perm M) ((h k : Equiv.Perm M) t)
    rw [hh' k t ht]
    exact ih _ ((hh k t).mpr ht)

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem prodUpTo_apply_eq_self {h : ℕ → aut M} {t : M} {k : ℕ}
    (hh : ∀ i < k, (h i : Equiv.Perm M) t = t) :
    ((prodUpTo h k : aut M) : Equiv.Perm M) t = t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prodUpTo_succ]
    change ((prodUpTo h k : aut M) : Equiv.Perm M) ((h k : Equiv.Perm M) t) = t
    rw [hh k (by omega)]
    exact ih fun i hi ↦ hh i (by omega)

namespace IsTower

variable {S : ℕ → StageData M} {a : M}

theorem monotone (hS : IsTower S a) : Monotone fun n ↦ (S n).carrier :=
  monotone_nat_of_le_succ fun n ↦ (hS.extends_succ n).carrier_subset

/-- **Infinite products.** For every level `i` let a generator `g i` be given. Then the product of
the generators for all `i` with the property `P`, with respect to one of the two actions, is an
automorphism of `M`. -/
theorem exists_prod (hS : IsTower S a) (A : Bool) (g : ∀ i, Gen i) (P : ℕ → Prop)
    [DecidablePred P] : ∃ G : stab ({a} : Set M), ∀ n, ∀ t ∈ (S n).carrier,
      (G : Equiv.Perm M) t ∈ (S n).carrier ∧ (G : Equiv.Perm M) t =
        ((prodUpTo (fun i ↦ if P i then (S n).act A i (g i) else 1) n : aut M) :
          Equiv.Perm M) t := by
  have hpres (n i : ℕ) : Preserves (S n).carrier (if P i then (S n).act A i (g i) else 1) := by
    split_ifs
    exacts [(S n).preserves_act A i (g i), .one]
  suffices h : ∃ G : aut M, ∀ n, ∀ t ∈ (S n).carrier, (G : Equiv.Perm M) t =
      ((prodUpTo (fun i ↦ if P i then (S n).act A i (g i) else 1) n : aut M) :
        Equiv.Perm M) t by
    obtain ⟨G, hG⟩ := h
    refine ⟨⟨G, mem_stab_iff.mpr ⟨G.2, fun i hi ↦ ?_⟩⟩, fun n t ht ↦ ⟨?_, hG n t ht⟩⟩
    · rw [Set.mem_singleton_iff.mp hi]
      exact hG 0 a hS.mem_carrier
    · change (G : Equiv.Perm M) t ∈ _
      rw [hG n t ht]
      exact (Preserves.prodUpTo (hpres n) n t).mpr ht
  refine exists_limit hS.monotone hS.exists_mem (fun n ↦ .prodUpTo (hpres n) n) fun n t ht ↦ ?_
  rw [prodUpTo_succ]
  -- the new generator fixes `t`
  have h₁ : ((if P n then (S (n + 1)).act A n (g n) else 1 : aut M) : Equiv.Perm M) t = t := by
    split_ifs
    · rw [(hS.extends_succ n).act_apply A n (g n) ht, (hS.isStage n).act_of_le A le_rfl]
      rfl
    · rfl
  refine (congrArg _ h₁).trans (prodUpTo_apply_congr (hpres n) (fun i t ht ↦ ?_) n t ht)
  split_ifs
  exacts [(hS.extends_succ n).act_apply A i (g i) ht, rfl]

theorem depth_eq (hS : IsTower S a) {i n : ℕ} (hi : i < n) :
    (S n).depth i = (S (i + 1)).depth i := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact ((hS.extends_succ n).depth_eq hn).trans ih

/-- Finitely many nonstandard elements have a common nonstandard lower bound. -/
theorem _root_.P0032.exists_nonstandard_le {d : ℕ → M} (hd : ∀ i, IsNonstandardElement (d i))
    (m : ℕ) : ∃ e, IsNonstandardElement e ∧ ∀ i ≤ m, e ≤ d i := by
  induction m with
  | zero => exact ⟨d 0, hd 0, fun i hi ↦ by rw [Nat.le_zero.mp hi]⟩
  | succ m ih =>
    obtain ⟨e, he, hed⟩ := ih
    refine ⟨min e (d (m + 1)), ?_, fun i hi ↦ ?_⟩
    · rcases min_choice e (d (m + 1)) with h | h <;> rw [h]
      exacts [he, hd _]
    · rcases Nat.le_succ_iff.mp hi with hi | rfl
      exacts [(min_le_left _ _).trans (hed i hi), min_le_right _ _]

/-- **The elements `p_σ`, `q_σ` and `Z`** in the proof of Lemma 4.1 of the paper, for one of the two
actions. The automorphism `Z` is the limit of the automorphisms `A(Zₙ)`. It is the commutator of
`p_σ` and `q_σ` for all infinite sequences `σ`, and for `σ ≠ τ` the commutator of `p_σ` and `q_τ`
belongs to the group `T`. -/
theorem exists_commutators (hS : IsTower S a) (A : Bool) :
    ∃ (Z : stab ({a} : Set M)) (p q : (ℕ → Bool) → stab ({a} : Set M)),
      (∀ n, ∀ t ∈ (S n).carrier, (Z : Equiv.Perm M) t ∈ (S n).carrier ∧
        (Z : Equiv.Perm M) t = ((centre ((S n).act A) n : aut M) : Equiv.Perm M) t) ∧
      (∀ σ, p σ * q σ = q σ * p σ * Z) ∧
      ∀ σ τ, σ ≠ τ → ∃ t : stab ({a} : Set M), GermTrivial (t : Equiv.Perm M) ∧
        p σ * q τ = q τ * p σ * t := by
  choose p hp using fun σ : ℕ → Bool ↦
    hS.exists_prod A (fun i ↦ .p (restrict σ i)) fun _ ↦ True
  choose q hq using fun τ : ℕ → Bool ↦
    hS.exists_prod A (fun i ↦ .q (restrict τ i)) fun _ ↦ True
  choose T hT using fun σ τ : ℕ → Bool ↦
    hS.exists_prod A (fun _ ↦ .z) fun i ↦ restrict σ i = restrict τ i
  obtain ⟨Z, hZ⟩ := hS.exists_prod A (fun _ ↦ .z) fun _ ↦ True
  simp only [ite_true] at hp hq hZ
  -- the relation for elements that have the right limits
  have key (σ τ : ℕ → Bool) (t : stab ({a} : Set M)) (ht : ∀ n, ∀ y ∈ (S n).carrier,
      (t : Equiv.Perm M) y ∈ (S n).carrier ∧ (t : Equiv.Perm M) y =
        ((prodUpTo (fun i ↦ if restrict σ i = restrict τ i then (S n).act A i .z else 1) n :
          aut M) : Equiv.Perm M) y) : p σ * q τ = q τ * p σ * t := by
    refine Subtype.ext (Equiv.ext fun y ↦ ?_)
    obtain ⟨n, hy⟩ := hS.exists_mem y
    have h₁ := congrArg (fun h : aut M ↦ (h : Equiv.Perm M) y)
      (((hS.isStage n).isHeisenberg A).prod_p_mul_prod_q σ τ n)
    change (p σ : Equiv.Perm M) ((q τ : Equiv.Perm M) y) =
      (q τ : Equiv.Perm M) ((p σ : Equiv.Perm M) ((t : Equiv.Perm M) y))
    rw [(hp σ n _ (hq τ n y hy).1).2, (hq τ n y hy).2,
      (hq τ n _ (hp σ n _ (ht n y hy).1).1).2, (hp σ n _ (ht n y hy).1).2, (ht n y hy).2]
    exact h₁
  refine ⟨Z, p, q, hZ, fun σ ↦ key σ σ Z (by simpa using hZ),
    fun σ τ hστ ↦ ⟨T σ τ, ?_, key σ τ _ (hT σ τ)⟩⟩
  -- the commutator of `p_σ` and `q_τ` fixes all elements up to a nonstandard element
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hστ
  obtain ⟨e, he, hed⟩ := exists_nonstandard_le (d := fun i ↦ (S (i + 1)).depth i)
    (fun i ↦ (hS.isStage (i + 1)).depth_nonstandard (Nat.lt_succ_self i)) m
  refine ⟨e, he, mem_stab_iff.mpr ⟨(T σ τ).2.1, fun t ht ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := hS.exists_mem t
  rw [(hT σ τ n t hn).2]
  refine prodUpTo_apply_eq_self fun i hi ↦ ?_
  split_ifs with h
  · have him : i ≤ m := by
      by_contra hcon
      exact hm (restrict_eq_iff.mp h m (by omega))
    refine apply_of_mem_stab ((hS.isStage n).fixes A hi .z) ?_
    rw [hS.depth_eq hi]
    exact ht.trans (hed i him)
  · rfl

/-- **The limit of the automorphisms of a tower.** It agrees with `B(Zₙ)⁻¹ A(Zₙ)` on the submodel of
the stage `Sₙ`, and it is the product of two commutators. If the group `G_a` acts on a set `X` with
fewer than continuum many elements, and if the group `T ∩ G_a` acts trivially, then this limit acts
trivially. -/
theorem exists_value (hS : IsTower S a) : ∃ q : stab ({a} : Set M),
    (∀ n, ∀ t ∈ (S n).carrier,
      (q : Equiv.Perm M) t = ((S n).value n : Equiv.Perm M) t) ∧
    (∃ g₁ h₁ g₂ h₂ : stab ({a} : Set M), q = ⁅g₁, h₁⁆ * ⁅g₂, h₂⁆) ∧
    ∀ {X : Type u} [MulAction (stab ({a} : Set M)) X], #X < 𝔠 →
      (∀ t : stab ({a} : Set M), GermTrivial (t : Equiv.Perm M) → ∀ x : X, t • x = x) →
        ∀ x : X, q • x = x := by
  obtain ⟨Z, p, q, hZ, hZc, hZt⟩ := hS.exists_commutators true
  obtain ⟨Z', p', q', hZ', hZc', hZt'⟩ := hS.exists_commutators false
  refine ⟨Z'⁻¹ * Z, fun n t ht ↦ ?_, ?_, fun {X} _ hX hT x ↦ ?_⟩
  · change (Z' : Equiv.Perm M)⁻¹ ((Z : Equiv.Perm M) t) =
      ((centre ((S n).act false) n : aut M) : Equiv.Perm M)⁻¹
        (((centre ((S n).act true) n : aut M) : Equiv.Perm M) t)
    set y := ((centre ((S n).act false) n : aut M) : Equiv.Perm M)⁻¹
        (((centre ((S n).act true) n : aut M) : Equiv.Perm M) t) with hy
    have hyC : y ∈ (S n).carrier := ((S n).preserves_value n t).mpr ht
    rw [(hZ n t ht).2, Equiv.Perm.inv_eq_iff_eq, (hZ' n y hyC).2, hy]
    simp
  · -- the elements `Z` and `Z'` are commutators
    let σ : ℕ → Bool := fun _ ↦ true
    refine ⟨(q' σ)⁻¹, (p' σ)⁻¹, (p σ)⁻¹, (q σ)⁻¹, ?_⟩
    have h₁ : Z = (q σ * p σ)⁻¹ * (p σ * q σ) := by rw [hZc, inv_mul_cancel_left]
    have h₂ : Z' = (q' σ * p' σ)⁻¹ * (p' σ * q' σ) := by rw [hZc', inv_mul_cancel_left]
    rw [h₁, h₂, commutatorElement_def, commutatorElement_def]
    group
  · have h₁ := smul_eq_of_commutator hX p q hZc
      (fun σ τ hστ ↦ (hZt σ τ hστ).imp fun t ht ↦ ⟨hT t ht.1, ht.2⟩)
    have h₂ := smul_eq_of_commutator hX p' q' hZc'
      (fun σ τ hστ ↦ (hZt' σ τ hστ).imp fun t ht ↦ ⟨hT t ht.1, ht.2⟩)
    rw [mul_smul, h₁, inv_smul_eq_iff, h₂]

end IsTower

end P0032
