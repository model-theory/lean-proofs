module

public import Formalized.P0032.Extension
public import Formalized.P0032.Tower

/-!
# P0032: actions on small sets are determined by germs

This file contains Theorem 1.4 of the paper (`P0032.smul_eq_of_germTrivial`): let the stabilizer
`G_a` of an element `a` act on a set `X` with fewer than continuum many elements. If all
automorphisms in `G_a` that fix all elements up to some nonstandard element act trivially on `X`,
then `G_a` acts trivially on `X`. It also contains Corollary 1.5: every element of `G_a` is a
product of four commutators (`P0032.exists_eq_mul_commutators`).

By Proposition 6.1 of the paper every element `g` of `G_a` is a product `q q'⁻¹` in which `q` and
`q'` are limits of the automorphisms `B(Zₙ)⁻¹ A(Zₙ)` of a tower of stages. For a given `g` we
construct the two towers at the same time, as in Step 2 of the proof there
(`P0032.exists_two_towers`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinal commutatorElement

namespace P0032

universe u

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The state after `n` steps of the construction of two towers: two stages of level `n`, and an
automorphism `h` that agrees with the automorphism of the first stage on its submodel, such that
`g⁻¹ h` agrees with the automorphism of the second stage on its submodel. -/
structure IsPair (g : aut M) (n : ℕ) (S S' : StageData M) (h : aut M) : Prop where
  isStage : IsStage S n
  isStage' : IsStage S' n
  apply_eq {t : M} (ht : t ∈ S.carrier) :
    (h : Equiv.Perm M) t = (S.value n : Equiv.Perm M) t
  apply_eq' {t : M} (ht : t ∈ S'.carrier) :
    ((g⁻¹ * h : aut M) : Equiv.Perm M) t = (S'.value n : Equiv.Perm M) t

variable [Countable M]

omit [Countable M] in
/-- Automorphisms that agree at the code of a stage agree on its submodel. -/
theorem IsStage.eqOn_carrier {S : StageData M} {n : ℕ} (hS : IsStage S n) {h h' : aut M}
    (hh : (h : Equiv.Perm M) S.code = (h' : Equiv.Perm M) S.code) {t : M} (ht : t ∈ S.carrier) :
    (h : Equiv.Perm M) t = (h' : Equiv.Perm M) t :=
  aut_eqOn_scl h.2 h'.2 (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx, hh]) t
    (hS.carrier_subset_scl ht)

/-- One step of the construction of the two towers. We extend the first stage by the code of the
second one and by the element `x`, and then the second stage by the code of the new first one. -/
theorem IsPair.exists_next (hM : RecursivelySaturated ℒₒᵣ M) {g : aut M} {n : ℕ}
    {S S' : StageData M} {h : aut M} (H : IsPair g n S S' h) (x : M) :
    ∃ (S₁ S₁' : StageData M) (h₁ : aut M), IsPair g (n + 1) S₁ S₁' h₁ ∧ Extends S S₁ n ∧
      Extends S' S₁' n ∧ x ∈ S₁.carrier ∧ x ∈ S₁'.carrier := by
  obtain ⟨S₁, hS₁, hSS₁, hxS₁, hval⟩ :=
    exists_extends hM H.isStage (fun _ ht ↦ H.apply_eq ht) ⟪S'.code, x⟫
  rw [aut_pair (S₁.value (n + 1)).2, aut_pair h.2] at hval
  obtain ⟨hcode, -⟩ := pair_ext_iff.mp hval
  have hx : x ∈ S₁.carrier := by
    have := DefFun.mem_scl (X := Set.range S₁.word) (f := fun v : Fin 1 → M ↦ π₂ (v 0))
      (by show_definable) (b := ![⟪S'.code, x⟫]) fun j ↦ by
        rw [Subsingleton.elim j 0]
        exact hxS₁
    exact pi₂_pair S'.code x ▸ this
  -- the second stage
  have hg {t : M} (ht : t ∈ S'.carrier) :
      ((g⁻¹ * S₁.value (n + 1) : aut M) : Equiv.Perm M) t =
        (S'.value n : Equiv.Perm M) t := by
    rw [← H.apply_eq' ht]
    exact congrArg ((g⁻¹ : aut M) : Equiv.Perm M) (H.isStage'.eqOn_carrier hcode ht)
  obtain ⟨S₁', hS₁', hSS₁', hcS₁', hval'⟩ :=
    exists_extends hM H.isStage' (fun _ ht ↦ hg ht) S₁.code
  have hsub : S₁.carrier ⊆ S₁'.carrier :=
    hS₁.carrier_subset_scl.trans (scl_mono (Set.singleton_subset_iff.mpr hcS₁'))
  refine ⟨S₁, S₁', g * S₁'.value (n + 1), ⟨hS₁, hS₁', fun ht ↦ hS₁.eqOn_carrier ?_ ht,
    fun ht ↦ ?_⟩, hSS₁, hSS₁', hx, hsub hx⟩
  · change (g : Equiv.Perm M) ((S₁'.value (n + 1) : Equiv.Perm M) S₁.code) = _
    rw [hval']
    change (g : Equiv.Perm M) ((g : Equiv.Perm M)⁻¹ _) = _
    simp
  · rw [inv_mul_cancel_left]

/-- **Two towers.** Every element `g` of `G_a` is the quotient of the limits of two towers. -/
theorem exists_two_towers (hM : RecursivelySaturated ℒₒᵣ M) (a : M) (g : stab ({a} : Set M)) :
    ∃ S S' : ℕ → StageData M, IsTower S a ∧ IsTower S' a ∧
      ∀ t, ∃ n, t ∈ (S n).carrier ∧ t ∈ (S' n).carrier ∧ ((S n).value n : Equiv.Perm M) t =
        (g : Equiv.Perm M) (((S' n).value n : Equiv.Perm M) t) := by
  have : Nonempty M := ⟨0⟩
  obtain ⟨en, hen⟩ := exists_surjective_nat M
  let g' : aut M := ⟨g, g.2.1⟩
  have hga : (g' : Equiv.Perm M) a = a := apply_of_mem_stab g.2 rfl
  -- the states of the construction
  let State (n : ℕ) := {p : StageData M × StageData M × aut M // IsPair g' n p.1 p.2.1 p.2.2}
  obtain ⟨S₀, hS₀, -, hC₀⟩ := exists_isStage_zero hM a
  have hstart : IsPair g' 0 S₀ S₀ 1 := by
    have hv (t : M) : (S₀.value 0 : Equiv.Perm M) t = t := by simp [StageData.value, centre]
    refine ⟨hS₀, hS₀, fun {t} _ ↦ (hv t).symm, fun {t} ht ↦ (?_ : _ = t).trans (hv t).symm⟩
    refine aut_eqOn_scl (X := {a}) (g'⁻¹ * 1).2 (aut M).one_mem (fun x hx ↦ ?_) t (hC₀ ▸ ht)
    rw [Set.mem_singleton_iff.mp hx]
    change (g' : Equiv.Perm M)⁻¹ a = a
    rw [Equiv.Perm.inv_eq_iff_eq, hga]
  choose! S₁ S₁' h₁ hpair hS₁ hS₁' hx hx' using
    fun (n : ℕ) (p : State n) ↦ p.2.exists_next hM (en n)
  let p (n : ℕ) : State n := Nat.rec ⟨(S₀, S₀, 1), hstart⟩
    (fun n p ↦ ⟨(S₁ n p, S₁' n p, h₁ n p), hpair n p⟩) n
  have hmono : IsTower (fun n ↦ (p n).1.1) a := ⟨fun n ↦ (p n).2.isStage, fun n ↦ hS₁ n (p n),
    hC₀ ▸ subset_scl _ rfl, fun x ↦ by
      obtain ⟨n, rfl⟩ := hen x
      exact ⟨n + 1, hx n (p n)⟩⟩
  have hmono' : IsTower (fun n ↦ (p n).1.2.1) a := ⟨fun n ↦ (p n).2.isStage',
    fun n ↦ hS₁' n (p n), hC₀ ▸ subset_scl _ rfl, fun x ↦ by
      obtain ⟨n, rfl⟩ := hen x
      exact ⟨n + 1, hx' n (p n)⟩⟩
  refine ⟨_, _, hmono, hmono', fun t ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hen t
  refine ⟨n + 1, hx n (p n), hx' n (p n), ?_⟩
  have h₂ := (p (n + 1)).2.apply_eq (hx n (p n))
  have h₃ := (p (n + 1)).2.apply_eq' (hx' n (p n))
  refine h₂.symm.trans (Eq.trans ?_ (congrArg (g : Equiv.Perm M) h₃))
  change _ = (g : Equiv.Perm M) ((g : Equiv.Perm M)⁻¹ _)
  simp

/-- Every element of `G_a` is the quotient of two products of two commutators that act trivially on
every small set on which the group `T ∩ G_a` acts trivially. -/
theorem exists_eq_mul_inv (hM : RecursivelySaturated ℒₒᵣ M) (a : M) (g : stab ({a} : Set M)) :
    ∃ q q' : stab ({a} : Set M), g = q * q'⁻¹ ∧
      (∃ g₁ h₁ g₂ h₂ : stab ({a} : Set M), q = ⁅g₁, h₁⁆ * ⁅g₂, h₂⁆) ∧
      (∃ g₁ h₁ g₂ h₂ : stab ({a} : Set M), q' = ⁅g₁, h₁⁆ * ⁅g₂, h₂⁆) ∧
      (∀ {X : Type u} [MulAction (stab ({a} : Set M)) X], #X < 𝔠 →
        (∀ t : stab ({a} : Set M), GermTrivial (t : Equiv.Perm M) → ∀ x : X, t • x = x) →
          ∀ x : X, q • x = x) ∧
      ∀ {X : Type u} [MulAction (stab ({a} : Set M)) X], #X < 𝔠 →
        (∀ t : stab ({a} : Set M), GermTrivial (t : Equiv.Perm M) → ∀ x : X, t • x = x) →
          ∀ x : X, q' • x = x := by
  obtain ⟨S, S', hS, hS', h⟩ := exists_two_towers hM a g
  obtain ⟨q, hq, hqc, hqX⟩ := hS.exists_value.{u}
  obtain ⟨q', hq', hqc', hqX'⟩ := hS'.exists_value.{u}
  refine ⟨q, q', eq_mul_inv_of_mul_eq (Subtype.ext (Equiv.ext fun t ↦ ?_)), hqc, hqc', hqX, hqX'⟩
  obtain ⟨n, ht, ht', hn⟩ := h t
  change (g : Equiv.Perm M) ((q' : Equiv.Perm M) t) = (q : Equiv.Perm M) t
  rw [hq n t ht, hq' n t ht', hn]

/-- **Theorem 1.4 of the paper.** Let the group `G_a` act on a set `X` with fewer than continuum
many elements. If the group `T ∩ G_a` acts trivially on `X`, then `G_a` acts trivially on `X`. -/
theorem smul_eq_of_germTrivial (hM : RecursivelySaturated ℒₒᵣ M) (a : M) {X : Type*}
    [MulAction (stab ({a} : Set M)) X] (hX : #X < 𝔠) (hT : ∀ t : stab ({a} : Set M),
      GermTrivial (t : Equiv.Perm M) → ∀ x : X, t • x = x) (g : stab ({a} : Set M)) (x : X) :
    g • x = x := by
  obtain ⟨q, q', rfl, -, -, hq, hq'⟩ := exists_eq_mul_inv hM a g
  rw [mul_smul, hq hX hT, inv_smul_eq_iff, hq' hX hT]

/-- **Corollary 1.5 of the paper.** Every element of `G_a` is a product of four commutators in
`G_a`. -/
theorem exists_eq_mul_commutators (hM : RecursivelySaturated ℒₒᵣ M) (a : M)
    (g : stab ({a} : Set M)) : ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ : stab ({a} : Set M),
      g = ⁅g₁, h₁⁆ * ⁅g₂, h₂⁆ * ⁅g₃, h₃⁆ * ⁅g₄, h₄⁆ := by
  obtain ⟨q, q', rfl, ⟨g₁, h₁, g₂, h₂, rfl⟩, ⟨g₃, h₃, g₄, h₄, rfl⟩, -, -⟩ :=
    exists_eq_mul_inv.{0} hM a g
  refine ⟨g₁, h₁, g₂, h₂, h₄, g₄, h₃, g₃, ?_⟩
  rw [mul_inv_rev, commutatorElement_inv, commutatorElement_inv, mul_assoc]
  group

end P0032
