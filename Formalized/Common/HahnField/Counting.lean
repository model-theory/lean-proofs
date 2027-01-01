module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring

/-!
# A counting lemma for group actions

Let a group `Z` act on a set and let `x i` be finitely many points whose orbits are finite and have
the same number `n` of elements. If a point `a i • x i` is given in every orbit and there are at
least `k * n` indices `i`, then some element `z` of `Z` satisfies `z • x i = a i • x i` for at least
`k` of them (`HahnField.exists_le_card_smul_eq`). This is a count in the orbit of the tuple of all
`x i`.

The proof that the theory of `F⟦Γ⟧` is NTP₂ (`Formalized.Common.HahnField.NTP2`) uses the following
consequence (`HahnField.exists_mul_smul_eq`). If `s` fixes the point `b` and commutes with all
powers of `g` up to elements of a group `Z` that is normalized by `g`, then a product `s * z` with
`z ∈ Z` fixes many of the points `g ^ j • b`, provided that the orbit of `b` under `Z` is finite.
There `s` is a lift of the Frobenius automorphism, `g` is the shift of an indiscernible sequence,
and the group `Z` consists of the automorphisms that act trivially on the residue field.
-/

@[expose] public section

open Finset MulAction

namespace HahnField

/-- **The counting lemma.** Let `x i` be finitely many points whose orbits under the group `Z` are
finite and have the same number `n` of elements, and let `a i` be elements of `Z`. If there are at
least `k * n` indices, then some `z` in `Z` satisfies `z • x i = a i • x i` for at least `k` indices
`i`. -/
theorem exists_le_card_smul_eq {Z X ι : Type*} [Group Z] [MulAction Z X] [Fintype ι]
    [DecidableEq X] (x : ι → X) (a : ι → Z) {n k : ℕ} (hn₀ : 0 < n)
    (hfin : ∀ i, (orbit Z (x i)).Finite) (hn : ∀ i, (orbit Z (x i)).ncard = n)
    (h : k * n ≤ Fintype.card ι) :
    ∃ z : Z, k ≤ #{i | z • x i = a i • x i} := by
  classical
  have hR : (orbit Z x).Finite := by
    refine (Set.Finite.pi' hfin).subset ?_
    rintro _ ⟨z, rfl⟩ i
    exact ⟨z, rfl⟩
  have hmem {r : ι → X} : r ∈ hR.toFinset ↔ r ∈ orbit Z x := hR.mem_toFinset
  -- all fibres of the projection to the coordinate `i` have the same number of elements
  have hfib (i : ι) (z : Z) :
      #{r ∈ hR.toFinset | r i = z • x i} = #{r ∈ hR.toFinset | r i = x i} := by
    refine card_nbij' (z⁻¹ • ·) (z • ·) ?_ ?_ (fun r _ => smul_inv_smul z r)
      (fun r _ => inv_smul_smul z r)
    · intro r hr
      simp only [coe_filter, Set.mem_ofPred_eq, hmem] at hr ⊢
      exact ⟨mapsTo_smul_orbit _ _ hr.1, by rw [Pi.smul_apply, hr.2, inv_smul_smul]⟩
    · intro r hr
      simp only [coe_filter, Set.mem_ofPred_eq, hmem] at hr ⊢
      exact ⟨mapsTo_smul_orbit _ _ hr.1, by rw [Pi.smul_apply, hr.2]⟩
  have hcard (i : ι) : #hR.toFinset = n * #{r ∈ hR.toFinset | r i = a i • x i} := by
    rw [card_eq_sum_card_fiberwise (f := fun r => r i) (t := (hfin i).toFinset)]
    · rw [sum_congr rfl (g := fun _ => #{r ∈ hR.toFinset | r i = a i • x i}), sum_const,
        ← Set.ncard_eq_toFinset_card _ (hfin i), hn, smul_eq_mul]
      intro y hy
      obtain ⟨z, rfl⟩ := (hfin i).mem_toFinset.1 hy
      change #{r ∈ hR.toFinset | r i = z • x i} = _
      rw [hfib, hfib]
    · intro r hr
      obtain ⟨z, rfl⟩ := hmem.1 hr
      exact (hfin i).mem_toFinset.2 ⟨z, rfl⟩
  -- double counting
  obtain ⟨r, hr, hk⟩ : ∃ r ∈ hR.toFinset, k ≤ #{i | r i = a i • x i} := by
    refine exists_le_of_sum_le (f := fun _ => k) ⟨x, hmem.2 (mem_orbit_self x)⟩ ?_
    have h₁ : ∑ r ∈ hR.toFinset, #{i | r i = a i • x i} =
        ∑ i, #{r ∈ hR.toFinset | r i = a i • x i} := by
      simp_rw [card_filter]
      exact sum_comm
    rw [h₁, sum_const, smul_eq_mul]
    refine Nat.le_of_mul_le_mul_left ?_ hn₀
    calc n * (#hR.toFinset * k) = (k * n) * #hR.toFinset := by ring
      _ ≤ Fintype.card ι * #hR.toFinset := Nat.mul_le_mul_right _ h
      _ = n * ∑ i, #{r ∈ hR.toFinset | r i = a i • x i} := by
        rw [mul_sum, sum_congr rfl fun i _ => (hcard i).symm, sum_const, smul_eq_mul, card_univ]
  obtain ⟨z, rfl⟩ := hmem.1 hr
  exact ⟨z, hk⟩

/-- Let the group `G` act on `X`, let `Z` be a subgroup of `G` that is normalized by `g`, and let
`s` be an element of `G` that commutes with all powers of `g` modulo `Z`. Suppose that `s` fixes the
point `b` and that the orbit of `b` under `Z` is finite. Then for every `k` there is an element `z`
of `Z` such that `s * z` fixes `k` of the points `g ^ j • b`, where `j` is an integer. -/
theorem exists_mul_smul_eq {G X : Type*} [Group G] [MulAction G X] (Z : Subgroup G) {s g : G}
    {b : X} (hb : s • b = b) (hs : ∀ j : ℤ, s⁻¹ * (g ^ j * s * g ^ (-j)) ∈ Z)
    (hg : ∀ z, g * z * g⁻¹ ∈ Z ↔ z ∈ Z) (hfin : (orbit Z b).Finite) (k : ℕ) :
    ∃ z ∈ Z, ∃ J : Finset ℤ, J.card = k ∧ ∀ j ∈ J, (s * z) • (g ^ j • b) = g ^ j • b := by
  classical
  have hg' (j : ℤ) (z : G) : g ^ j * z * (g ^ j)⁻¹ ∈ Z ↔ z ∈ Z :=
    (Subgroup.mem_normalizer_iff.1 (zpow_mem (Subgroup.mem_normalizer_iff.2 fun z => (hg z).symm)
      j) z).symm
  -- `g ^ j` maps the orbit of `b` onto the orbit of `g ^ j • b`
  have horb (j : ℤ) : orbit Z (g ^ j • b) = (g ^ j • ·) '' orbit Z b := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨_, ⟨⟨(g ^ j)⁻¹ * z * g ^ j, ?_⟩, rfl⟩, ?_⟩
      · rw [← hg' j]
        simp [mul_assoc]
      · simp [Subgroup.smul_def, smul_smul, mul_assoc]
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨⟨g ^ j * z * (g ^ j)⁻¹, (hg' j _).2 z.2⟩, ?_⟩
      simp [Subgroup.smul_def, smul_smul, mul_assoc]
  have hinj (j : ℤ) : Function.Injective fun y : X => g ^ j • y := MulAction.injective _
  obtain ⟨z, hz⟩ := exists_le_card_smul_eq (Z := Z) (ι := Fin (k * (orbit Z b).ncard))
    (fun i => g ^ (i : ℤ) • b) (fun i => ⟨_, hs i⟩) (n := (orbit Z b).ncard) (k := k)
    ((Set.ncard_pos hfin).2 ⟨b, mem_orbit_self b⟩)
    (fun i => by rw [horb]; exact hfin.image _)
    (fun i => by rw [horb, Set.ncard_image_of_injective _ (hinj _)]) (by simp)
  obtain ⟨J, hJ, hJk⟩ := exists_subset_card_eq hz
  refine ⟨z, z.2, J.map ⟨fun i : Fin _ => ((i : ℕ) : ℤ), fun i j h =>
    Fin.ext (Int.natCast_inj.1 h)⟩, by rw [card_map, hJk], ?_⟩
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
  have h₁ : (z : G) • g ^ ((i : ℕ) : ℤ) • b =
      (s⁻¹ * (g ^ ((i : ℕ) : ℤ) * s * g ^ (-((i : ℕ) : ℤ)))) • g ^ ((i : ℕ) : ℤ) • b :=
    (mem_filter.1 (hJ hi)).2
  change (s * z) • g ^ ((i : ℕ) : ℤ) • b = g ^ ((i : ℕ) : ℤ) • b
  rw [mul_smul, h₁, mul_smul s⁻¹, smul_inv_smul, smul_smul, zpow_neg, inv_mul_cancel_right,
    mul_smul, hb]

end HahnField
